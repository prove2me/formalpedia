-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065362
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:00:14.885489+00:00
-- url     : https://prove2.me/submissions/08ef065a-9ba2-4cbe-bf9f-50b5f2a06990

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065362. Every even n in
[50000270000000, 50000280000000) is p + q with p an odd prime <= 5569 and q a prime certified by Pocklington's
criterion (frame `RSFrame`, kernel-checked by `decide +kernel`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace RSFrame

/-! ## Modular powering

`pw6 p a e` is left-to-right base-256 powering with six 8-bit windows, written out (no recursion)
so the kernel evaluates it as a fixed tree of GMP `pow`/`mul`/`mod` steps. `pw` is the recursive
form used only in the proofs; `pw6 p a e = pw p a e 6 1` holds by `rfl`. -/

def pw (p a e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => pw p a e i (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255))) p)

def pw6 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul
    (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 40) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 32) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 24) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw6_eq (p a e : ℕ) : pw6 p a e = pw p a e 6 1 := rfl

/-- three windows, for exponents below `2 ^ 24` -/
def pw3 (p a e : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow 1 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 16) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 8) 255))) p) 256)
    (Nat.pow a (Nat.land (Nat.shiftRight e 0) 255))) p

theorem pw3_eq (p a e : ℕ) : pw3 p a e = pw p a e 3 1 := rfl

theorem digit_eq (e i : ℕ) :
    Nat.land (Nat.shiftRight e (Nat.mul 8 i)) 255 = e / 256 ^ i % 256 := by
  have h1 : Nat.shiftRight e (Nat.mul 8 i) = e / 256 ^ i := by
    have := Nat.shiftRight_eq_div_pow e (8 * i)
    rw [pow_mul] at this
    exact this
  rw [h1]
  exact Nat.and_two_pow_sub_one_eq_mod (e / 256 ^ i) 8

theorem pw_spec (p a e : ℕ) :
    ∀ n acc, pw p a e n acc ≡ acc ^ (256 ^ n) * a ^ (e % 256 ^ n) [MOD p] := by
  intro n
  induction n with
  | zero =>
    intro acc
    show acc ≡ acc ^ (256 ^ 0) * a ^ (e % 256 ^ 0) [MOD p]
    rw [pow_zero, pow_one, Nat.mod_one, pow_zero, mul_one]
  | succ n ih =>
    intro acc
    have hd := digit_eq e n
    have h := ih ((acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p)
    show pw p a e n (Nat.mod (Nat.mul (Nat.pow acc 256)
      (Nat.pow a (Nat.land (Nat.shiftRight e (Nat.mul 8 n)) 255))) p) ≡ _ [MOD p]
    rw [hd]
    refine h.trans ?_
    have h2 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) % p ≡ acc ^ 256 * a ^ (e / 256 ^ n % 256) [MOD p] :=
      Nat.mod_modEq _ _
    refine (Nat.ModEq.mul_right _ (Nat.ModEq.pow _ h2)).trans ?_
    rw [Nat.mod_pow_succ]
    have e1 : (acc ^ 256 * a ^ (e / 256 ^ n % 256)) ^ 256 ^ n * a ^ (e % 256 ^ n) =
        acc ^ 256 ^ (n + 1) * a ^ (e % 256 ^ n + 256 ^ n * (e / 256 ^ n % 256)) := by
      ring
    exact congrArg (· % p) e1

theorem pw_pow (p a e n : ℕ) (he : e < 256 ^ n) : pw p a e n 1 ≡ a ^ e [MOD p] := by
  have h := pw_spec p a e n 1
  rw [one_pow, one_mul, Nat.mod_eq_of_lt he] at h
  exact h

theorem e48 : (256 : ℕ) ^ 6 = 281474976710656 := by norm_num

theorem pw6_pow (p a e : ℕ) (he : e < 281474976710656) : pw6 p a e ≡ a ^ e [MOD p] := by
  rw [pw6_eq]
  exact pw_pow p a e 6 (by rw [e48]; exact he)

theorem e24 : (256 : ℕ) ^ 3 = 16777216 := by norm_num

theorem pw3_pow (p a e : ℕ) (he : e < 16777216) : pw3 p a e ≡ a ^ e [MOD p] := by
  rw [pw3_eq]
  exact pw_pow p a e 3 (by rw [e24]; exact he)

/-! ## Pocklington's criterion (the frame's primality theorem)

If `N = R * F + 1` with `R ≥ 1`, `N < (F + 1) ^ 2`, `(a ^ R) ^ F ≡ 1 (mod N)` and, for every prime
`f ∣ F`, `(a ^ R) ^ (F / f) - 1` is a unit mod `N`, then `N` is prime: `b = a ^ R` has order exactly
`F` modulo every prime factor `p` of `N`, so `F ∣ p - 1`, `p > F` and `p ^ 2 > N`. -/

theorem pock (N F R a : ℕ) (hR0 : 0 < R) (hR : R * F + 1 = N) (hlt : N < (F + 1) * (F + 1))
    (h1 : (a ^ R) ^ F ≡ 1 [MOD N])
    (h2 : ∀ f : ℕ, f.Prime → f ∣ F → ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD N] ∧ Nat.Coprime (z + N - 1) N) :
    N.Prime := by
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · subst h; simp at hR; omega
    · exact h
  have hN1 : N ≠ 1 := by
    have : 0 < R * F := Nat.mul_pos hR0 hF
    omega
  have hpp : N.minFac.Prime := Nat.minFac_prime hN1
  set p := N.minFac with hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hcast : ∀ x y : ℕ, x ≡ y [MOD N] → ((x : ℕ) : ZMod p) = ((y : ℕ) : ZMod p) := by
    intro x y h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 (h.of_dvd hpN)
  have hbF : (((a ^ R : ℕ) : ZMod p)) ^ F = 1 := by
    have := hcast _ _ h1
    push_cast at this ⊢
    exact this
  have hN0 : ((N : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpN
  have hdiv : ∀ f : ℕ, f.Prime → f ∣ F → (((a ^ R : ℕ) : ZMod p)) ^ (F / f) ≠ 1 := by
    intro f hf hfF hb1
    obtain ⟨z, hz, hc⟩ := h2 f hf hfF
    have hz' : ((z : ℕ) : ZMod p) = (((a ^ R : ℕ) : ZMod p)) ^ (F / f) := by
      rw [hcast _ _ hz]
      push_cast
      rfl
    have hle : 1 ≤ z + N := by omega
    have hzero : ((z + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hz', hb1, hN0]
      ring
    have hpz : p ∣ z + N - 1 := (ZMod.natCast_eq_zero_iff _ _).1 hzero
    have hg := Nat.dvd_gcd hpz hpN
    rw [Nat.Coprime] at hc
    rw [hc] at hg
    exact hpp.one_lt.ne' (Nat.dvd_one.1 hg)
  have hord : orderOf (((a ^ R : ℕ) : ZMod p)) = F := orderOf_eq_of_pow_and_pow_div_prime hF hbF hdiv
  have hb0 : (((a ^ R : ℕ) : ZMod p)) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hbF
    exact zero_ne_one hbF
  have hdvd := ZMod.orderOf_dvd_card_sub_one hb0
  rw [hord] at hdvd
  have hp2 := hpp.two_le
  have hle : F ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  rw [← hp, pow_two] at hsq
  have : (F + 1) * (F + 1) ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## Primality of the factors: one gcd against a factorial -/

/-- a number in `[2, B]` coprime to `k!` is prime when `B < (k + 1) ^ 2` -/
theorem prime_of_coprime_fact (k B q : ℕ) (hB : B < (k + 1) * (k + 1)) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q (Nat.factorial k) = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ k := by
    by_contra hc'
    have h1 : k + 1 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hdF : q.minFac ∣ Nat.factorial k := Nat.dvd_factorial hmp.pos hk
  have hd : q.minFac ∣ Nat.gcd q (Nat.factorial k) := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  have := hmp.two_le
  omega

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by simpa using h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (by simpa using hb) h

/-- the top pool: the product of the primes up to `31622`, as a literal. Nothing assumes what it
is: `PR_ok` checks in the kernel that every `i ∈ [2, 31622]` shares a factor with it. -/
def PR : ℕ := 0x6ce42a43cfcb5915ed5583ea973f79a6af8a6528fc818d18ce8d97a69d0a0e84219237c85ef5d8d76579a89867a4e60cf55a2b2516f8462409a633cb30cabbb812eb9925498a32ece37b5f0d7c8d0235e1c5ce3cb03bd56256e5670e74e39a709ca8552931e2b38aa979414c2508fc6bf6797ca039610d4a49e14f49de52d67fdc1cca2a62ab285a3df0a7605c82a6df785ebbbc1bba8b062b469c4c4fb0734f9a414cb09e5f721b4859550d54f4f62439c4321cd03152ca6c49d284ffe0934639126f90de99e61091502c7120f4e5aac6cf34304ffd6406ec387fd3b00f432b64d9aeebc733147f1aa8932b9f885eb990ac7f6c0554ad4d6b26b220194fe9db16e832a9ca35a68403968df0225c60e41b0c6c1635acf176a8a24fe86f9c1286692a0ee45e61a5d802ef4d4918c5fc945a797a1dfa232a7e27d35de1b0b537592c1b99a0e0cfbb4c51f5916b1c63f1c074e6c7fcb58f998c16d5b0a5497d655099463b456622365bb7aa90799fc15a9f40bd526682e7f15c83262b5a696ce2995277e7d08f8070c02ac5f8a9961343be897e774c33da8d2e92ace0704c15afe251898b5bd2e01d23e5998d88cebcbd355b36ed4bd846eb95ce6f2c329326857215d43b98d076b0750bc0bf9ae88786d02c4635be59d85a48f72adb37fbec94a56a9d80d908a3dedc91e101a488e2caf0754a15e37a8fc26d0e6a571e99e61885ed61854f00e485b6629a5b67b4195d3e2c0448f20a50f2ac6d2044cb53ca645289c4ef21dca8cbccd44d85c08ba0efd83200b547bfcb9f5fed2f8d96d965fca0c882ec9087219becf5484fbc32a4a7d282f020530e5579f8a1ea6d27b599bdae9dca19f4e0d76df7a47fda87e9f3b9462ac109050b05dc30c62970345ea959021d7a76a177f54305e37a5630a7d596ae63901b2230d88ef890307b4f690a98965a0bc1d34c5c92c300802b5eb096598c3c8cd36d16ef11e81dc23e1d2fed2c18234190bc31203a2b932af9cba237c2dca1b304c89971a65547038a44da5852914f4c3478083b78a73f85071961701c019a700cdb022bda90a22b93d1316d3e7a733ee285a2c972557d5d6ca3d9b86c7138056e33f2ec6efee41a5e6b1427899e3dca6b1d9415781fdb2092dedd7695102a38cc52a202230b2c792d27bf65c646f67e9a4c82cf46db4625ff8f1469ac2518db8f5e4a37f20c3cc993e04b8357ad0349b177e8306cad7e396c3b9b5fd9bf495cedf18e90679b36bde60a2cd1b17e8ccf1037236eec86a8c18cb46a835792ed8dbc794c19e0cec08de7dd5a4bbc357ee474b1a08462478128c06400e3eb6c0981b12652c28dcd1b6778dc509d75da49654e3a36493c5c5a47793b0a1156f28d887f2e004fa4fb1a9ac4d8b818ab6102d57b6d6f8724ed123a97a862df0f4ddaec862f3a1c47bbce430729e4e0d848ab212daee2d8f22eaa3efbeb171d601d08d67e822d9db128429e6302684036244b841016ab6a1b912452d84edea230c201d9ffdde3b3e1078774e835a93fa5e039e5981380fe37e1b54c6f8a3ad47efbcb6963be5936a1513b15dd24d0d047c2d5c53f88799a9aae02e167aa3117f2cbcaa76031ec75ee4b415965282caeb7dfb83970dd30006b7ee4a1619fc18526ab3347fcedfaae32b3d56dbb2c62f15efc275e1f9fba32fe85e8a30f3d35b65732fd58531f98a9810f357b8392e8935af8c41adf6d711241defddd595934237f14524895fcc96131820ff03794880b5d02d7743099df39736bbc0b09a368bb6dc6f3a9d56259a354eded3c69e1b0ea12a494e3675e0767e985b77d3cc3cfb6473d479a9f7655503774e376cb0487c25fd733fed6cefcf9635d4d36e60307ebc2c1421ce2bb6e66c09128b0215ce5f9c3b682d37bb487079a268c93227d95bf8ccacc025e3dd14e3e6189eafa963053505da95f77e4404f234938114e90e87fee6ab52202101edc78bf33d58a68e3e1ae21140251c9968c1582bcd145e5a0a0dc06a0b51588d4b19dc0f26e9c34d3acc80152e2362a3c72a72a62a07ad3f7c3a5fa28a6a6db6fcbd45002a0c72bcf0be38b50016e4cda04907a9ed0b4fd7832c463b165483c49ce5f092e89122c6111aa04bdd068324b5565501b34ecabf8a8c11aca9ad01740d3071ac4726d4d51bee7ce217984ac44957fc2d68fe83e80696b5cd98ad187f2aabf2be6de83572d2fd7d1f9145cec8b05fe027c008156111ded4bc850e797a5880abed4176f5d6f607ffc8bccf32287cdbcd55ec7f9f3be5da8723aa148b139d8bd417fee1d83da2fa443f9c058e3cab15f044a08ede9bbac8690bd5e98a884c2fdf28a1f7c036416fd74fd64552900f0f622bf31938e2b0208fc317c6d96df7243557671a986c623eed86537396625e8130e5a7f40cfe2b9bb5562e76f0620f584f6b38d435243998b5e28b3fd30bdc5541d88b5efb7b8e43a855dc318cbf6f000a8c92b37a803a1bd29c402b08b3242d4fc3784f4ad1c18b0f1c37bd3e3c8b9fc549409c074313237ef6435797910de927f432e101ace8308a54ce2ca1296836d8e3f45f159fbff6753e9911a96c7d220496776c99418b82b3e4597659013a8ef16adfa8dda265d55da9977c10cbab15d40e3e31771826b71991d1cc02e6f6480497102abf298c0421de6cce8c541be3bd9e1e52ad7e1b6928537bb261074558bc893024439bad0de3b1795e609e3e42e5f4ef269f69a67824dedf4b43d3696c31837552cecc52b989c47c4a0b1cb1854a83a3ea74f19de449afd36df6b81f3146142b33e84c91139c1b46a2e135d89da7ee5c0e902b273afea5d3deed91233e932531d809cd60bdc5f8edc9c2d15ae6573e7177dd9ec9fd41e1577db6d9a653a43bda59aa9c827cf4e80d0cb04bc22df1d3d172fc71e46b70677f85b114238293a3f01e3422715af69c7374a3e7af5e1a3fcd4f76c41ba361badf0598dd315461bcd2cdeb532738ef835cdcfd2ed2261f093e95f0d1b9b0a2b8fa19e710549ee77d2dbe16a8728e2bd9d875063728ad39ccbe8551ca004fd8ff44d1a855bb07ca758cae807a8cfb50f5eb59fe5db0eb7374e713adb765cbbb12f2b26745c05090fe70e06c092219a1de27ebd7561a6796b27afad76597982df2d775e8ef355f05f744767ed52ce1f2ff94d17a885d87e7e6135857b62b1e3ccf009d52d0e4ba26fa2749ed3cad2b792b63d5b0f9f1cca8859c6daa12bc05896db47d8e33c2a22136a408e26707c126fb6f8a8a8caa97f916743e37bcc76be0168f4490d54951cecc2bb7f91cc3c8f0d0103c32617301752c41a95eab255b1bf4feb77e3e45c8e8b76ac3a87ca91b023b2d1b43d79787e9d83eb797811e81a6c4039d4a119bc58057a177676f35461d39e2f2afb27f399179e80b70d8422b80f8e145ba81d20d5a76b711d55d0380d77568f1bbd45c3a4b885ad96f109b1e2ac3d813b97985f60f38f2fca8edac44df73099417d9cfb1210933cfabbb2fa8932b1bc766292814bf2f80656e367739aa9872ecdbdc0308b181897c470ee926b6ead918db968eb2e3aaa24ee4e54ecd9abee71d94b8d0ce03739e197bd45bea25a92c3eda792afbe8716898843db662a59edefc2ffef39d6baa3feeb6319991bf33dc32f0b8c6e1fa6de240fb2671c001fcd5408b82cf543771cbdba6703a7472b6c7a7a5d18e983a91a0517c781758bad8536957da3129be70a29d6760635da83796f2064d3b078c7827ade2e0d6ea92118dd3cb01693d632cc530a3dcf54ae392c24df2abe4c013c6c08f2dc7b4f1a50c4784133ca2093520a5a16e559a125b0660f8b47b456a68d1ee040d869d938c312b60139dd28d435bc03ad4822030a58219a6b89dd5b138acfa3f3920e59fd2a374fe38b7bb749c0563cce5bb65851f418eaad7a0688c7770648693108951f2235c5dcfcecb2f9ecb0a206768640aabd866589f9ea63fbd47d9b0da24a161db9a8bdbbf5823ec46a951a5896764ee6e42beafebb8fa3b4a569ab87ec145af5b3108274eb27092516e5154d6e355482d0e5c9ed862835ea17947d9e00daf01c33b03614ece95c844d559a30dfa24e126248c70bff241e28a3508c3cfb8855bfc7a20cdfe499541ddc86bfa27a72f08d4d31783969463588e6b179dbf81100793016f6e947901631ff56be5c115df3071073b5d9d74d75c06482c3af2ec0a198ef8779fb75155d68041bccd3011c8fb624a29e002582502a9ea1ac55962395dae660594eef7894ad4c7c5591f27c8d1b15cca8c0907ee13265575169a2371733eeef84e003418d30e545e4877a4ecd9bcb9190e5d85daa592d627b6b04bb0d317a68d11f0e6088a65f2d612b39d26439db8c25a7bc844901fd687c29f513baa20643f3423ba0b0ebaded772f1ab8dec94c92802fb2e480bc3a9200b735126cb60184157e9646bd88610a39d8a8ffb4ada694e387987670c3018c4517f6f2d44cabe0a33d0431b5996e385318d4aaa14fa2b53eb21cf40a598464a5a2d1504aebf68fcd11d9e0123f92edfe80720c16c0f7333924d036cba49abc8f80626670d2e26b0e3e094aa1dcf98dd1c443e697ef1a2debe6c03eb358d5d937de74ce8f052f297594db5516a24ae8e41f6d01dc1338e3fb3e090255a86cf3ee5c2c1879ad3e5ca9ab035a1127b41ddc166cb984c18672aab755a26cd4d9487ea0025e2effecfb310e68d8051ea6a88bbf1ee78fb489216a94dafb2b9436abd9dfc2b961819bbf55b66a55500b34413b06ce843c9fde04e0ccffa580150c3c7309f240dc50bdc7d323f0c6d21f942070812eb319705aa9d2be0d8aa7c009a0823c8b4be5ec105e951ca0fdfcb4bd15a4a98829ba3aed86c379f108f7e7db16f43e3aa5679dbb08ffa3850e31e26a35798f735963a5e180228e57c7890d347f3e7f332c2e6c358de62ad06b2e7f99fc5370749f3b87e230db43ee8deaafa5ea7fff503a2e6a58356fa765b34aa65562e48f86da87a1fff194f4e57a633ac0884dd6c92a292323888e522a49126bc1795f653db625ec2e3b4284526079508e9b67be8a950b5312b9237c274be40af49aa2fa033dc86cc92e8fc3b11807de26044595152ec592343106cf1d02d7ae2190b3769aab8755929111a1217e70626a3c9efc5535c837a619ba0e428bcae3c5780eb7df70a869eed9c2d5fe07833651a8b7aff57431be20d3c46943a90fde0bf6210a01196736cf3bc0ac99fa868b934bc4ef5163ca58d5a4258bb9d5eb95cc1636fa8feb6f0255a980227871fd86abec56e800273bbd2f52e0337a912aa91b875b2c94a95c75699c11c44fdac1661ba25b89373847820815a7664f7a21b76d5d64460f5f5c8d6ac9a7251f30107a4b68be085163fe26b547e929447e494616489d32561312bcccf588680a8c765a5bd94929364576ad34e76a165119de9b04a13232c81e18928696a0999998e16440cbc32b4df811cb954f1d33ceeee83a4b868e498855d2f56e8ff90caa48a1a292dec941ecc74513861bfb83384c69127e377c948315dded0b60840e3c4a76b2c60389d10ec014e1ccc7f3b03e9f30be5698ebe1f6110a6c70af8b0ed6fddfcc93ae68b784919eb64628051903039c6f1a95f6e1610b49151cb9278e9023ae492b9d9f881bc17a4d0c5419bff35b6af57151c61db52917437d6550cb286eecf58b9ed8a16b834731f6c343ddc6422301275759e3f836fb471c2d66e84afe9f951a6357f876a692b3af71270506c062baf5f962891c25bff1d2b7b05f44b535a7c3fc7d1ea8aa1ecb47e8d920b16bfcf5158a77d243a667845ae174788970ba4d16ad3b9755a8caa98d78cd47810cbd5199476308f20f05b37bf2b0f576d247cc547e4aa883296715d55a175a6fbeae05333b838fd3be26fca3dffca3e103afbba8661ff9c4167d553e9461dee62d5612e7c3d3e74063b09b186d63b87c9eb72c9940a37b705cf31acbe1b837ba26377ccceda022c855e4b9694e3be8286c5a0da559e8993af1c9cc815c5e0a15cada0333a064b6829bc9bfd97825c9516e8454aadc1cff002848022a255cf835773512943168bbb1811889dc80e8e7a01d55ea25da2aebea5bb2d919f190e6ad7fb60afd51a8409aa17e5a2444c349bab06d0c57f2f19fb16f4198f97f08bdce69f5b038952fe00e3a8226a6d5e7df22814b173b80d8f90e9babd770bde879902851a8bf15d732d85671779eb298531df8be3ca2e114e6a424556283e67fc983c703fce1fc064a7577c48fe06b26d3f693a5cb3d338791e0b41d3d2d1d8dace9f31bc8144460782b7f57ca53b89236d8b46f2b6953a34098f5e3365b02316d0a101687d9bdc000f93a1ec4d4af40ad5537d8cb3bf73ec18c8159926a068a825c07f8b1f10e10b0514fb92fb7773dbe4f2c7969dc81afff9dd2126a9e74c2059c0ed6e5a3942c8a585463047bd78a03908174642b0effeb3f9936ae869e9645cc3b2da0165a72ab2288a8b6dbb5f72782bff941a3bbb294291c8c2443b8a8576b141013dd48015a673894c4e48532a5f8a07f2375ced245fe077a1c353b071427c84d1dc4ad0464622b94e1af3b12d1ef5b8f3531a684038aa15ac1efc98d5441ff47c5c7abe52192bccab58fa62508437a9dbf550a587f8aaa6d854a9908593237c105d495664f96c161224a910a2ec24169df83e26fcae91bd0b50b52edb4a84b1ab3b67986bdfbce11edee540a5ff295f7bff09ef5e99546ccc972368d36223b8f936f2c21e582baf09df318848137c34a0a590008373f3fb87d6002a77dbc28c1f589752106f18b668aa6abce3b26f17902931030d25f468b7f03e9bee0fb2d80c8df12abc808a035db4bfe02a4963469c90ebfddaa12694cfff73cc776613e2beecaf9f53531498fba9d49d6c6c4c0460704fe177f3f7f4bfd680b210ac44187cda2e8629d353b1d733acf0831f8ce5775ed105324d4c147b1a662ab800faf8f069662973c1de38102bd4abdcbdac72816140668e11d2bb0034e0eb667608a9f150c9289c58098f62ccca7d282a7c45b01b3c27532240ea85ccb169db684eead97a655c4fe9ba160fd4a04413b293dfda94460a5c1b44901e34d51afbd7ba092bc7c1d522f78593c7bce83ad7f9b2a415e0e5b5a563b8abb5f5fe51418eaa4456fb2cdefca0e2fe7753e39776c50e80b03f9cc2b69f3bb9014b00d67fc6b9e3443a8b2f9464550c58aea7e9cc358ef1ef5456c38bdacc4309b47c23558335283105d8c4c728ada3443858a58567d2acd302f80994ca4a79142f82cb0c4d792a611858d2db6da9529870ccbf8a7a6ed627f8c64fff70c0da5a4d7cd1b455bca555f7dfe91c37f038f7a8c8955c5865e5a4c602aeadbf816156fb7fbb7486a0abeee092cdf7e7d1b2c42416e83e27d29dd396531104dc9902b7ab22cffc29743a6846e19c53336eff93c0a4761e1bf7ae6b36f731de8b67883a8e719f38757f5b66db5f268eaeaddd5b94eb83037774431cda571153c202fc61f222ace984e52083f0a7b2fd40528401e3f37e9a5a63f9d2ea0c774f6d96dd68979bdb3c03e7f195589160892b97cb899e48f1acfb002fee57e19cb3a68971d5d94c5ea0a86ee8ee8560efe9bc9b0ac0b7fd02dd115139a34e621f39947f1d68d7d04353700e04fec8883ee377588079b6a1b9cc50b2902ad548954c80e60fd700a8aa53cf1e0034cf2752f6de95ba26ffcb721629c2e454e3930ae6d9a46b83df9e403a1566363b4e6aa33f6ecb97e1b21f92367ac539f9a428f3ee8a178d8419d409e73c1aa4754649d7a57869c3254464e47345959a8dcba02d12120b937b8671188853756049ab5a0b5f29662aef9cf2cbe0ee8143f902ac46b236d6a52bb05c690a7127d9c685880c209c53985efa942b4a7dc2909b04f4dc0681d48848efb6f82c24aa97a4cad5ff68aeaea6abb1203889b5c2d90369e028f13d7fdd27bb53347ee458ac5e1d5979538c1d1e970b8c033a5b1935fef72

/-- `allg P a n d`: every `i ∈ (a, a + n]` has `gcd i P ≠ 1` (binary split; `d` is fuel) -/
def allg (P a n : ℕ) : ℕ → Bool
  | 0 => false
  | d + 1 => cond (Nat.ble n 1) (cond (Nat.beq n 0) true (!(Nat.beq (Nat.gcd (a + 1) P) 1)))
      (allg P a (n / 2) d && allg P (a + n / 2) (n - n / 2) d)

theorem allg_sound : ∀ (d P a n : ℕ), allg P a n d = true →
    ∀ i, a < i → i ≤ a + n → Nat.gcd i P ≠ 1 := by
  intro d
  induction d with
  | zero => intro P a n h; simp [allg] at h
  | succ d ih =>
    intro P a n h i h1 h2
    simp only [allg] at h
    cases hb : Nat.ble n 1
    · rw [hb, cond_false, Bool.and_eq_true] at h
      by_cases hi : i ≤ a + n / 2
      · exact ih P a (n / 2) h.1 i h1 hi
      · exact ih P (a + n / 2) (n - n / 2) h.2 i (by omega) (by omega)
    · have hn := Nat.le_of_ble_eq_true hb
      rw [hb, cond_true] at h
      cases hz : Nat.beq n 0
      · rw [hz, cond_false] at h
        have hn0 : n ≠ 0 := by
          intro h0
          rw [h0] at hz
          exact absurd hz (by decide)
        have hi : i = a + 1 := by omega
        rw [hi]
        intro hg
        rw [hg] at h
        exact absurd h (by decide)
      · have := Nat.eq_of_beq_eq_true hz
        omega

/-- every `i ∈ [2, 31622]` shares a factor with `PR` -/
theorem PR_ok : allg PR 1 31621 20 = true := by decide +kernel

/-- a number in `[2, B]` coprime to `PR` is prime when `B < 31623 ^ 2` -/
theorem prime_of_coprime_PR (B q : ℕ) (hB : B < 31623 * 31623) (h2 : 2 ≤ q) (hq : q ≤ B)
    (hc : Nat.gcd q PR = 1) : q.Prime := by
  by_contra hnp
  have hq1 : q ≠ 1 := by omega
  have hmp := Nat.minFac_prime hq1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hsq' : q.minFac * q.minFac ≤ q := by rw [← pow_two]; exact hsq
  have hk : q.minFac ≤ 31622 := by
    by_contra hc'
    have h1 : 31623 ≤ q.minFac := by omega
    have h3 := le_trans (Nat.mul_le_mul h1 h1) hsq'
    omega
  have hm2 := hmp.two_le
  have hg := allg_sound 20 PR 1 31621 PR_ok q.minFac (by omega) (by omega)
  have hdF : q.minFac ∣ PR := by
    rcases Nat.coprime_or_dvd_of_prime hmp PR with h | h
    · exact absurd h hg
    · exact h
  have hd : q.minFac ∣ Nat.gcd q PR := Nat.dvd_gcd (Nat.minFac_dvd q) hdF
  rw [hc] at hd
  have := Nat.le_of_dvd one_pos hd
  omega

/-- the factor pools: `k!` with `k` below the tier and `(k + 1) ^ 2` above it, then `PR` -/
def fpool (f : ℕ) : ℕ :=
  cond (Nat.blt f 9) (Nat.factorial 2) (cond (Nat.blt f 81) (Nat.factorial 8)
    (cond (Nat.blt f 6561) (Nat.factorial 80) (cond (Nat.blt f 31684) (Nat.factorial 177) PR)))

/-- `f` is prime: `f = 2`, or `2 ≤ f < 31623 ^ 2` and `f` is coprime to its tier's pool -/
def fOK (f : ℕ) : Bool :=
  Nat.beq f 2 || (Nat.ble 2 f && Nat.ble f 1000014128 && Nat.beq (Nat.gcd f (fpool f)) 1)

theorem fOK_prime (f : ℕ) (h : fOK f = true) : f.Prime := by
  unfold fOK at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Nat.prime_two
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    unfold fpool at h3'
    by_cases c1 : f < 9
    · rw [blt_t c1, cond_true] at h3'
      exact prime_of_coprime_fact 2 8 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c1, cond_false] at h3'
    by_cases c2 : f < 81
    · rw [blt_t c2, cond_true] at h3'
      exact prime_of_coprime_fact 8 80 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c2, cond_false] at h3'
    by_cases c3 : f < 6561
    · rw [blt_t c3, cond_true] at h3'
      exact prime_of_coprime_fact 80 6560 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c3, cond_false] at h3'
    by_cases c4 : f < 31684
    · rw [blt_t c4, cond_true] at h3'
      exact prime_of_coprime_fact 177 31683 f (by norm_num) h1' (by omega) h3'
    rw [blt_f c4, cond_false] at h3'
    exact prime_of_coprime_PR 1000014128 f (by norm_num) h1' h2' h3'

/-! ## The certificate of one prime `q`

A record gives `a`, `R` and the explicit prime powers `f_i ^ e_i`; then `F = (q - 1) / R` and the last
prime `fr = F / ∏ f_i ^ e_i`. -/

def prodP : List (ℕ × ℕ) → ℕ
  | [] => 1
  | pr :: l => Nat.mul (Nat.pow pr.1 pr.2) (prodP l)

theorem prime_dvd_prodP (f : ℕ) (hf : f.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ pr ∈ l, pr.1.Prime) → f ∣ prodP l → ∃ pr ∈ l, f = pr.1 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [prodP] at h
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hf.two_le; omega)
  | cons pr l ih =>
    intro hl h
    simp only [prodP] at h
    show _
    rcases (Nat.Prime.dvd_mul hf).1 h with h' | h'
    · have hp1 := hl pr (List.mem_cons_self ..)
      have := (Nat.prime_dvd_prime_iff_eq hf hp1).1 (hf.dvd_of_dvd_pow h')
      exact ⟨pr, List.mem_cons_self .., this⟩
    · obtain ⟨pr', hm, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h'
      exact ⟨pr', List.mem_cons_of_mem _ hm, he⟩

def zOK (q y F f : ℕ) : Bool := Nat.beq (Nat.gcd (Nat.sub (Nat.add (pw6 q y (Nat.div F f)) q) 1) q) 1

def certOK (q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 R && Nat.blt R 16777216 && Nat.blt q 281474976710656 &&
    Nat.beq (Nat.add (Nat.mul R (Nat.div (Nat.sub q 1) R)) 1) q &&
    Nat.beq (Nat.mul (prodP ps) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps))) (Nat.div (Nat.sub q 1) R) &&
    Nat.blt q (Nat.mul (Nat.add (Nat.div (Nat.sub q 1) R) 1) (Nat.add (Nat.div (Nat.sub q 1) R) 1)) &&
    fOK (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) && ps.all (fun pr => fOK pr.1) &&
    Nat.beq (pw6 q (pw3 q a R) (Nat.div (Nat.sub q 1) R)) 1 &&
    zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) (Nat.div (Nat.div (Nat.sub q 1) R) (prodP ps)) &&
    ps.all (fun pr => zOK q (pw3 q a R) (Nat.div (Nat.sub q 1) R) pr.1)

theorem certOK_prime (q a R : ℕ) (ps : List (ℕ × ℕ)) (h : certOK q a R ps = true) : q.Prime := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, hR24⟩, hq48⟩, hRF⟩, hPF⟩, hlt⟩, hfr⟩, hfs⟩, h1⟩, hzr⟩, hzs⟩ := h
  set F := Nat.div (Nat.sub q 1) R with hFdef
  set P := prodP ps with hPdef
  set fr := Nat.div F P with hfrdef
  set y := pw3 q a R with hydef
  have hR' : 0 < R := Nat.le_of_ble_eq_true hR
  have hq' : q < 281474976710656 := Nat.le_of_ble_eq_true hq48
  have hRF' : R * F + 1 = q := Nat.eq_of_beq_eq_true hRF
  have hPF' : P * fr = F := Nat.eq_of_beq_eq_true hPF
  have hlt' : q < (F + 1) * (F + 1) := Nat.le_of_ble_eq_true hlt
  have hfrp : fr.Prime := fOK_prime fr hfr
  have hpsp : ∀ pr ∈ ps, pr.1.Prime := fun pr hm => fOK_prime pr.1 (hfs pr hm)
  have hF1 : 1 ≤ F := by
    by_contra hc
    have hF0 : F = 0 := by omega
    rw [hF0] at hRF' hlt'
    omega
  have hRq : R < 281474976710656 := by
    have : R ≤ R * F := Nat.le_mul_of_pos_right R hF1
    omega
  have hFq : F < 281474976710656 := by
    have : F ≤ R * F := Nat.le_mul_of_pos_left F hR'
    omega
  have hy : y ≡ a ^ R [MOD q] := pw3_pow q a R (Nat.le_of_ble_eq_true hR24)
  have hpow : ∀ e : ℕ, e < 281474976710656 → pw6 q y e ≡ (a ^ R) ^ e [MOD q] := by
    intro e he
    exact (pw6_pow q y e he).trans (Nat.ModEq.pow _ hy)
  apply pock q F R a hR' hRF' hlt'
  · have := hpow F hFq
    rw [Nat.eq_of_beq_eq_true h1] at this
    exact this.symm
  · intro f hf hfF
    have hFf : F / f < 281474976710656 := lt_of_le_of_lt (Nat.div_le_self _ _) hFq
    have key : ∀ g, zOK q y F g = true → g = f →
        ∃ z, z ≡ (a ^ R) ^ (F / f) [MOD q] ∧ Nat.Coprime (z + q - 1) q := by
      intro g hg hgf
      subst hgf
      exact ⟨pw6 q y (F / g), hpow _ hFf, Nat.eq_of_beq_eq_true hg⟩
    rw [← hPF'] at hfF
    rcases (Nat.Prime.dvd_mul hf).1 hfF with h' | h'
    · obtain ⟨pr, hm, he⟩ := prime_dvd_prodP f hf ps hpsp h'
      exact key pr.1 (hzs pr hm) he.symm
    · exact key fr hzr ((Nat.prime_dvd_prime_iff_eq hf hfrp).1 h').symm

/-! ## Small primes `3 ≤ p ≤ 5569`: the bit mask `SPM` -/

def spOK (i : ℕ) : Bool := Nat.ble 3 i && Nat.ble i 5569 && fOK i

theorem spOK_prime (i : ℕ) (h : spOK i = true) : i.Prime ∧ i ≤ 5569 := by
  simp only [spOK, Bool.and_eq_true] at h
  exact ⟨fOK_prime i h.2, Nat.le_of_ble_eq_true h.1.2⟩

def mkSPM : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => mkSPM i (cond (spOK i) (acc ||| 2 ^ i) acc)

theorem mkSPM_bit : ∀ (n acc j : ℕ), (mkSPM n acc).testBit j = true →
    acc.testBit j = true ∨ spOK j = true := by
  intro n
  induction n with
  | zero => intro acc j h; exact Or.inl h
  | succ n ih =>
    intro acc j h
    simp only [mkSPM] at h
    rcases ih _ j h with h' | h'
    · cases hs : spOK n
      · rw [hs, cond_false] at h'
        exact Or.inl h'
      · rw [hs, cond_true] at h'
        rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at h'
        rcases h' with h'' | h''
        · exact Or.inl h''
        · have : n = j := of_decide_eq_true h''
          subst this
          exact Or.inr hs
    · exact Or.inr h'

/-- the odd primes up to `5569`, shifted down by `3`: bit `i` stands for `p = i + 3` (a literal;
`SPM3_eq` computes it once in the kernel) -/
def SPM3 : ℕ := 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004500100010410104410004014010014010504500410010100000514404000400004100014000500500110014110410500000010014500000404404100110400510000004000500400004110010400404400110100500000014104400100100404104010100004410104400100014414004010004404014010510104510410114010004004404000500100000414110100400010000004410100104400104100104414410004110504000014004410404500010114000404110000010000404014414000500100514004100400100500410114410104000014000500004104004014510400100010100100400510400010410404014004014400000510400004010504504400110110104410010100100104514010010510104510004010000404104000000010500114414114000100400414104400404104010100500000410404104510000414014010500504400410104110004104404010110000114400114400100514014004010004404410110410100404010104400504114010014410504100414104010400014004110110100114404110500500404404110410104500410004510004014414104100504510010014500504110414014110004514404110510504114414114515

theorem SPM3_eq : mkSPM 5570 0 >>> 3 = SPM3 := by decide +kernel

theorem SPM3_bit (i : ℕ) (h : SPM3.testBit i = true) : (i + 3).Prime ∧ i + 3 ≤ 5569 := by
  rw [← SPM3_eq] at h
  rw [Nat.testBit_shiftRight] at h
  rcases mkSPM_bit 5570 0 (3 + i) h with h' | h'
  · simp at h'
  · rw [Nat.add_comm]
    exact spOK_prime _ h'

/-! ## Even-position masks -/

def ev : ℕ → ℕ
  | 0 => 1
  | j + 1 => let e := ev j; e ||| (e <<< 2 ^ (j + 1))

theorem ev_bit : ∀ j i : ℕ, i < 2 ^ (j + 1) → i % 2 = 0 → (ev j).testBit i = true := by
  intro j
  induction j with
  | zero =>
    intro i h1 h2
    have : i = 0 := by omega
    subst this
    rfl
  | succ j ih =>
    intro i h1 h2
    simp only [ev]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
    by_cases hi : i < 2 ^ (j + 1)
    · exact Or.inl (ih i hi h2)
    · right
      have hp : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
      have hev : 2 ^ (j + 1) % 2 = 0 := by
        rw [pow_succ]; simp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, ih _ (by omega) (by omega)⟩

/-- the even positions `0, 2, ..., 32766` -/
def EV : ℕ := ev 14

/-- the even positions in `[lo, d)` (for `d ≤ 32768`) -/
def emask (d lo : ℕ) : ℕ := ((EV % 2 ^ d) >>> lo) <<< lo

theorem emask_bit (d lo i : ℕ) (hd : d ≤ 32768) (h1 : lo ≤ i) (h2 : i < d) (h3 : i % 2 = 0) :
    (emask d lo).testBit i = true := by
  unfold emask
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have hEV : EV.testBit i = true := by
    unfold EV
    exact ev_bit 14 i (by norm_num; omega) h3
  have : lo + (i - lo) = i := by omega
  rw [this, hEV]
  simp [h1, h2]

theorem land_bit (M E i : ℕ) (h : Nat.beq (Nat.land M E) E = true) (hE : E.testBit i = true) :
    M.testBit i = true := by
  have h' : M &&& E = E := Nat.eq_of_beq_eq_true h
  have := congrArg (fun x => x.testBit i) h'
  simp only [Nat.testBit_and, hE, Bool.and_true] at this
  exact this

/-! ## The coverage walk

`Cov n`: the even number `n` is `p + q` with `p` an odd prime `≤ 5569` and `q` prime.
State `(pos, M)`: every even `n ∈ [start, pos)` is covered, and bit `i` of `M` means `pos + i` is
covered. A record proves the prime `q = pos + d - 3`, checks that the even positions of `[pos, pos + d)`
at or above `start` are covered by `M`, and moves to `pos + d = q + 3`, adding `q + p` for all `p`. -/

def Cov (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ≤ 5569 ∧ p ≤ n ∧ (n - p).Prime

def Inv (start pos M : ℕ) : Prop :=
  (∀ n, start ≤ n → n < pos → n % 2 = 0 → Cov n) ∧ (∀ i, M.testBit i = true → Cov (pos + i)) ∧
    pos % 2 = 0

def stepOK (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  Nat.ble 3 (Nat.add pos d) && Nat.ble d 32768 &&
    Nat.beq (Nat.land M (emask d (Nat.sub start pos))) (emask d (Nat.sub start pos)) &&
    Nat.beq (Nat.mod q 2) 1 && certOK q a R ps

theorem step_sound (start pos M d q a R : ℕ) (ps : List (ℕ × ℕ))
    (hq : q = Nat.sub (Nat.add pos d) 3)
    (h : stepOK start pos M d q a R ps = true) (hI : Inv start pos M) :
    Inv start (Nat.add pos d) (Nat.lor (Nat.shiftRight M d) SPM3) := by
  simp only [stepOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h3, hd⟩, hm⟩, hodd⟩, hc⟩ := h
  have h3' := Nat.le_of_ble_eq_true h3
  have hd' := Nat.le_of_ble_eq_true hd
  have hodd' : q % 2 = 1 := Nat.eq_of_beq_eq_true hodd
  have hqp : q.Prime := certOK_prime q a R ps hc
  have hq' : q = pos + d - 3 := hq
  obtain ⟨hI1, hI2, hI3⟩ := hI
  refine ⟨?_, ?_, ?_⟩
  · intro n hn1 hn2 hn3
    by_cases hn : n < pos
    · exact hI1 n hn1 hn hn3
    · have hb := emask_bit d (Nat.sub start pos) (n - pos) hd'
        (by show start - pos ≤ n - pos; omega) (by show n - pos < d; change n < pos + d at hn2; omega)
        (by omega)
      have := hI2 (n - pos) (land_bit M _ _ hm hb)
      have e : pos + (n - pos) = n := by omega
      rw [e] at this
      exact this
  · intro i hi
    have e1 : Nat.lor (Nat.shiftRight M d) SPM3 = (M >>> d) ||| SPM3 := rfl
    rw [e1, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hi
    rcases hi with hi | hi
    · have := hI2 (d + i) hi
      have e : pos + (d + i) = Nat.add pos d + i := by show _ = pos + d + i; omega
      rw [e] at this
      exact this
    · obtain ⟨hp, hp5⟩ := SPM3_bit i hi
      refine ⟨i + 3, hp, hp5, ?_, ?_⟩
      · show i + 3 ≤ pos + d + i; omega
      · have e : Nat.add pos d + i - (i + 3) = q := by show pos + d + i - (i + 3) = q; omega
        rw [e]
        exact hqp
  · show (pos + d) % 2 = 0
    omega

def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, G => (Nat.land G 8388607, Nat.land (Nat.shiftRight G 23) 31) ::
      pairs k (Nat.shiftRight G 28)

/-- the walk over packed record groups (`G ≤ 1` ends a group; a record is `d` (14 bits), `a - 2`
(1 bit), `k` (2 bits), `R` (23 bits), then `k` pairs `(f, e)` of 23 + 5 bits); `f` is fuel -/
def seg (start pe Me : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | pos, M, [], _ => Nat.beq pos pe && Nat.beq M Me
  | _, _, _ :: _, 0 => false
  | pos, M, G :: l, f + 1 =>
    cond (Nat.ble G 1) (seg start pe Me pos M l f)
      (stepOK start pos M (Nat.land G 16383) (Nat.sub (Nat.add pos (Nat.land G 16383)) 3)
          (Nat.add 2 (Nat.land (Nat.shiftRight G 14) 1)) (Nat.land (Nat.shiftRight G 17) 8388607)
          (pairs (Nat.land (Nat.shiftRight G 15) 3) (Nat.shiftRight G 40)) &&
        seg start pe Me (Nat.add pos (Nat.land G 16383))
          (Nat.lor (Nat.shiftRight M (Nat.land G 16383)) SPM3)
          (Nat.shiftRight (Nat.shiftRight G 40) (Nat.mul 28 (Nat.land (Nat.shiftRight G 15) 3)) :: l) f)

theorem seg_sound (start pe Me : ℕ) :
    ∀ (f pos M : ℕ) (l : List ℕ), seg start pe Me pos M l f = true → Inv start pos M →
      Inv start pe Me := by
  intro f
  induction f with
  | zero =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l => simp [seg] at h
  | succ f ih =>
    intro pos M l h hI
    cases l with
    | nil =>
      simp only [seg, Bool.and_eq_true] at h
      rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
      exact hI
    | cons G l =>
      simp only [seg] at h
      cases hG : Nat.ble G 1
      · rw [hG, cond_false, Bool.and_eq_true] at h
        exact ih _ _ _ h.2 (step_sound start pos M _ _ _ _ _ rfl h.1 hI)
      · rw [hG, cond_true] at h
        exact ih _ _ _ h hI

/-- the end check: the even positions of `[pos, end)` at or above `start` are covered by `M` -/
def finOK (start fin pos M : ℕ) : Bool :=
  Nat.ble pos fin && Nat.ble (Nat.sub fin pos) 32768 &&
    Nat.beq (Nat.land M (emask (Nat.sub fin pos) (Nat.sub start pos))) (emask (Nat.sub fin pos) (Nat.sub start pos))

theorem fin_sound (start fin pos M : ℕ) (h : finOK start fin pos M = true) (hI : Inv start pos M) :
    ∀ n, start ≤ n → n < fin → n % 2 = 0 → Cov n := by
  simp only [finOK, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hm⟩ := h
  have h1' := Nat.le_of_ble_eq_true h1
  have h2' := Nat.le_of_ble_eq_true h2
  obtain ⟨hI1, hI2, hI3⟩ := hI
  intro n hn1 hn2 hn3
  by_cases hn : n < pos
  · exact hI1 n hn1 hn hn3
  · have hb := emask_bit (Nat.sub fin pos) (Nat.sub start pos) (n - pos) h2'
      (by show start - pos ≤ n - pos; omega) (by show n - pos < fin - pos; omega) (by omega)
    have := hI2 (n - pos) (land_bit M _ _ hm hb)
    have e : pos + (n - pos) = n := by omega
    rw [e] at this
    exact this

theorem inv_init (start pos : ℕ) (h : pos ≤ start) (h2 : pos % 2 = 0) : Inv start pos 0 :=
  ⟨fun n h1 h3 _ => by omega, fun i hi => by simp at hi, h2⟩

/-! ## From coverage to the block statement -/

theorem block_of_cov (X Y : ℕ)
    (hcov : ∀ n, X * 1000000 ≤ n → n < Y * 1000000 → n % 2 = 0 → Cov n)
    (b : Nat) (hb : b < 400000001) (hlo : X <= b) (hhi : b < Y) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  intro n hn
  have hn' : n ∈ (Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n) := hn
  rw [Finset.mem_filter, Finset.mem_Icc] at hn'
  obtain ⟨⟨h1, h2⟩, he⟩ := hn'
  have hb1 : b * 1000000 ≤ n := le_trans (le_max_right _ _) h1
  have hb2 : n ≤ (b + 1) * 1000000 - 1 := le_trans h2 (min_le_right _ _)
  have hn2 : n % 2 = 0 := Nat.even_iff.mp he
  have hX : X * 1000000 ≤ n := le_trans (Nat.mul_le_mul_right _ hlo) hb1
  have hY : n < Y * 1000000 := by
    have : (b + 1) * 1000000 ≤ Y * 1000000 := Nat.mul_le_mul_right _ hhi
    clear h1 h2 he hn hcov
    omega
  obtain ⟨p, hp, hp5, hpn, hq⟩ := hcov n hX hY hn2
  have hsum : n = p + (n - p) := by clear h1 h2 he hn hcov; omega
  have hlow : b * 1000000 - 5569 ≤ n - p := by clear h1 h2 he hn hcov; omega
  refine ⟨p, ?_, n - p, ?_, hsum⟩
  · show p ∈ (Finset.Icc 2 5569).filter Nat.Prime
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp5⟩, hp⟩
  · show n - p ∈ GoldbachSieve.survivors (b * 1000000 - 5569)
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000
    unfold GoldbachSieve.survivors
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨max_le hq.two_le hlow, le_trans (Nat.sub_le n p) h2⟩, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hrd
    rw [Finset.mem_filter] at hr
    exact hrd.2 ((Nat.prime_dvd_prime_iff_eq hr.2 hq).1 hrd.1)

end RSFrame
namespace RSData

def D0 : List Nat := [
  0x800a61006bd080087c7c60003c08332ef0001d880060800a5700ffec80042404a4001a0802d1f0008e0808a080445100241c803c08002ddcd22fc802a26b4800088086357b0000f0802c7a81c800fa2b11e402b20800083106d4080424c19f400260841adf0001f0802a01f1bc008a039fe80172081cb23000d8c839c081f4350000e48020080b2c7000f34801818896c000424b5d40012022fb0007a08013ed07238c806c36937c005808003f105e9a48006080040900e0b88068035968000c080040f0051e0803c080df55002f08801c2d68d0003eac8a3c0016080130d3ce29880380802921003de880340803db500a05080a4abe6080018386f6800c0083ca330002f880120bf05b9000004800c08200b30002bc80362a9550001208025130013fc802a08002b32aff388040120b28000622209c00fe65c47000b808002f901ab20809e0804b07001b4494f6,
  0x9357b40068049cc4000c080300d001a5c820808008e105cafc81b20804c0d029c6080b85f6430003e1c6e6400ba08005d503854080660802753000cd4806c08003a12411fc803c59e3cc003a0d5450000c065a180048019f38002408000c5237540804a0214dc00300800fd30023b4801e0803f8b027b50808e0495b40080084dadd0000dc807ca193c4004a08071e1003e38800a3e9fdc00480bb31400e40809739005874856a03cc480024080004308000d343d461001e088c1f500003c803c1353e400180801de10016d4801a081c9c7000118802a080042700b5ac802a080094f05b2a080060800905002404803008000498c0d44805a08006f757908080360804d59003ea4803c0800e21038c2c80a6080025f01d6d0818808002090a5dc08052080644f0014c4800c08002331a0f1c802c06a7ec002a08240d90002f8807c0806b950002a0804209d404005a095f88001e04d094001e,
  0xba7c00004acc668009208083a700562c800414e8b4002c080a82b0001e4804208247010000b080241a1058007043bfd8005c083856900031080049a0f08000208004450145dc800a0800233007350802c080836f0044a880880800b110044e880140809271008a20807cc9f0d8010a01facc000a08002dd069000802a080655f004884804408023830006a48156081116d000808834e080024102689c81120800be108dbe880260802fd102e5048028080065b11fcc4801e08000e30f5460802688b2440004080205f004dc480c6a947000020080035f006bc0800a08000bf026b5c80481b75540050080f0cb00013480ee08000710800139754b6100300800049080006583a541006208269bf000d24809a08012c1002898804e080001d33642c807208031ed024468801a0802089127474803a08037ab00a0e08072080169f000aa480de080063d44fb8081e82782900010a13eb0000e0801b73062d44803a08002bd03a2008032080095f001d7480d0,
  0x8001af0800565010be5000c0801597014a6c800608052430173d0800c0800977023208809808041ab0006288034038d0000ae049e0c0164082bc51000874855e080ddfb0001a080b808006fd0681908048034ce0002408077ef007a588012080008303cd8c801e608238005c9cd240007808000ef37d11080b4069ed8001808254cf0000e8807e0800be1001b94801602dbd00008080008b63f10080281b7bf00012235fa4007e094e90000808000670bd68080300806b39011620806c08016bd006cc880a2085bcff00015480284e465c002608012af0071188034ca2600000808007130977b080181c9f40000a63dadc008461bdec00900800ac1001f8c801813fd7c009608de92f00001880300802485001ab880542938e00024be246805e8a2b47800660800cfb00255c80f801b35c00060800c9d02b9c08060099880000abf4b34001408920ad00002c8042,
  0x8082810003708058d33260003c083a62b0000a88066039b34001408b78ab00001480540803ebd00988c80309a7c8c003c08160f10020248030080910300d034800c0410bc005a0d5e180024059980009008001c10526a081008162a000fe0804b3100523c80947f13f4028412409c00360801ab100464880460829c5f0001bc802a0800049080009d0c6c790048080001f08000470de6d900140800259007ff08028080d9730003608002234eec0082228948003808304af0004d880ae0801cf302d6c4804e080013902baf083b808000e3010800803cd0cc38003618690c001a01e7780162081c6a3000c5c80360805f1100054881560800805010dbc818008007c94ac4748034114a2c0030080e035000114801e07e348000204da1c0016080016f08002b30846d9000208c054100002c802408007e103e8dc800a03f6d8001808107ab0005b880142b68e000640803f3d048c7880300329b80012,
  0x8ab14f000020800a1a196c003c62301c01340800443004e9480e41ad4fc003408250090001ec800c1d6ae4001a0197300064b21538004809bf8800120800035100003d15093d00082dd0c40072080071f01ba408094080134308e1e8802a0299c400f208005270045a083600801bc5005da0809c0800e7135765880282650f800720ca86c006e0801d1b04ec388028060d98001e27552c000608015670f93c0800608000c53d0a048012080413b001d7080c2400124016e0800a8513999080dc0819e8b00055880d84004b8000e08033f10021c4802401f69c004e05c1580028080048b0dc7888246b06154001a34a19802aa08001c9096a74806c08047dd01728c80080800d1330817c80060729d0004602fd9c00b0081614004608022b7000ac880900800c1101cff8800e37cffc0034571b9c00860b6e28008a080187f000a0c8012,
  0x1a1e900004acb5880012080fa970001ec806c3398ac02160801a6b031fe080e01da3a0013c080142f003d9881681963f8000e080281300196c803608033b9004a30800c10c988007c0800bb704d70082a001be4000ea20a44400320b3a70f0000088024082773f000140801e02092c003a080062b047850808c0ea1480018052bb8001c08001eb033270804408089ff001c78802a17d89c0076d36128000e04201c00640818b270001d48102080215901716080aa030034008a0800a9f05f288800a415614000e390c28008a06c19c01fe08005655484b88070080195100472881e20e641c036601cc18009608023ad0d0ae480040800aab0ac44c800608001bb08003f5009af90018059f58000ca92540002a08052c90284f4801a0804cfd0009b880044c341001140800ce313eaf880243f8ac00006113e74002c080592100d544801e,
  0x4d0120000c113648006c08043e70005508022080052717c8ec800e098d70001e18c41c0028c1eedc0038a4812c003c080486b002c6c80420801835001f188046085d82f00003c8026080f409001100811a3f72bc00de080543b00943080a20335d4007608002bdab7e608074080089bb35ec8826408012d10086b080a808000e51440a083f60c41b4003a080009503a98080120800239011c04802a223a5800120804bad004bcc801e081e149000588805408001c90138008012464394001808013ed20304c801e01a250005608011f500206c80120800bdd003fa080406a93e00006080ca070003cc824e0801337001ef880ba0802b2700c91c800aa442100038165f80003a08003fb23595c8018080018d01412480264033f0000408d86a10000188054080177b00de60808c09fab800041e5f40000c080b5af000678801a35159c000a0b0220003008003b30084008098,
  0x802f1103b51c800402b164001818faa400123fad40002a81705c00de0813099000270801a0800a1300ca1c832e0800119066f6082a8020450000a080003d05b70480380cc95c000ac555a8000882c6b800421d86b4002e02a468000c0801f4900147080800800985009470807c08007610072a8801a08969a7000064800407af4c005a02ed58004a0513dc001629e1b8002a5c66640092080296907223080ac08000fb01cdb8800e1a8bec00180806cf5003bbc80b80803cf1054bc480980802a2f0009a4806a080164500331882641a90700408aa742000380806f1101cbb080b20801087183d44801a263fd8006a08018f509db8480025d7f4000c4080013902adf8801808312230003788044080011916490080124bc074000a1a1168000e01e824001c122b2c0020080f30500202c807e05ee28000a0805c77008e148002,
  0x7ba200000c368fe8004808012af09f1f8807e0b6f940066080016106375080320b554c005a88a408003c0800175080017b009e010030022e20015605668c000a090de0002608013ff002a94804e4b5be80072081c58b000484808208021410295b08122027dac00340805e0d0004bc801a0292700034156b58002a0815b290026f480623446f000120800f07001e14801e01e41000120800a8b3715fc80520727680054081b26b0011a0807825f0b00030081f58f00039084f4682a6800820805a2902b41c80540359ac000808002a1014b64803c04285400460b31d800300800aed1837388020033848004ca9eff0003825a8400018549c70009a040794003808012b5000c4c801030f75c003c0800a6109125480867f7a28000c0800d3f004b5080407c95900086083d4b1000074816e0227080096,
  0x80116f0d410c80020888e00028081967b000ab080f00800eed0c4cb08102082feb700030c80a404b434022c080025902529c8144400f5c001a080062f3baa10801e0e3abc002a01ab00005802e3b0000e0800313008a04807c0801d75001ac4808608c8f0035a0869bc500008c80181904a4001808004c1374cfc800c0a78b4002a081cdc5000470801c0800f0d04dc88804e08018d1021b7c800608076b7000270802c080067f0043188118bf3d480054082e60f000420804203aaf40048080b23f0076d4803e4f2e900058080221b02b7a08068080e329005f30800a081f65b0000cc804a0804357041068804c02d6300060081a0ff0000f08068082b26b000940808a08004b10097b481509038bc016004347c006e080019108001a504b5510036080065b00272c803a080136d070a1080480803ea100ba0080ea01b54c01b80809809000964824a08283b50001c8807404ccc0000a080422f0102fc8096,
  0x800f170ed4cc805a08009776bfad0802a0514ac033441fde400620800c410140f0816c08000c108001610af45900624f96040336081b569000368803a03347400086bf29c000c08037f70006c480580d42740012a2a158003e1a84d40022183d08002c08797b300016080400982e000380585d000b434b3e80022d432ec00808523ac003a08007c30053d0808408097370056b880840802e3901fb0080fc0801e2b15cbe8800601cdf400aa08009550025a88438060dd800b29d442400240800fbb24414c80060801391243d808020081a9030001c0802e080217300b7cc804808001a343b4bc809e9698c8001804475801e626182c011a0808d5f00d5e8800c08001af1e68f0805808004e10800593006ea100d2778e540008080098500182c8006080043f0039a0804008013df0c8a60801808016d30313b080840806d73001758801817017800243906300006,
  0xea060003e05b4fc002a02dad000a008059f50061b080c208014e7003cec8144080139100230c804808004c108008dd0030ed002208433ab0000908048080010f0b23e0800c0801fbb00310880082cab78000a129e0400aa0800d2d0630b08054868b88009a08037750164dc805c08006d90062d48138080475d03fa6480b208031f700caf8804e0800301065c9480320800b9909c7a8802a08192d30000dc80700802531008cac805cc3d1cc013e077f0000b2080a6730006548084080052f0334ec802a03b94000a406575800100800c0b008cb88042d8ec9402b208274c70000f082d2100f64002e08000c1167370802c080468b0018f880240804e3700437080700800371278a30801808002c50131408018b4d950007a08001a50cc77c801c02a7a4000208007730271a0803a43f734004ac38eb800063342a400ac030e1c004e08000c7028ae8805c080179b001ae08016057b4c0008,
  0x16b4d8000c08129d300017080221ad7bc005c037a14003c08001af0137cc8162788cd80108074a3800f4080008908001af1c3c8100060f9cfc00c8227f3c00060807f8700036880040800b5d0068708048b7b4c001f4080025f09ab288432081f9f90007ac80422cef70001608000e34c70648006080006d849fd8800609d373100000c80380c443c00640c7704000201e9700046d4985c0012080158f047f40802008583e10002008058080007f08004bd034e910036178ac400060802c0f0006188002329194002e0d6a580092b1548c0082050a9000a80800b8d4d370080420800f53016a7c803202eb380084265250000a059f4c02dc080217d03a3bc81162439e8001c02e1a0002a08002f901a25c80202471a40076080013d080032b0299a1014c06117800a01b57180062627e9c003a01f6b0011a091104001e,
  0x802f050036c4804e08000df08001150fcf51004808763cf0001408018086b1c10000d080240281180040095bf80036080c4eb000534801e08021c1019c20804a310b94004808011270f7c04801808007c302929c822c0801537004af48072049e90001808007bbbd50a0801221689400020800eb703e608804218b8b4000680da58003609e5cc001851d25c000611cf80009612ad8c008403037c004e081faab00007080d2080040910f4fc8022080268f001e188174082b3190002a082ac0726d80098dc2328033408153af0004b0802c0801a4d000c988046072954004e0800265030a5080500863cc10000b081023a5a0c001c080dea10005ac80240a4c9af00000c80320800cb50015988022080055d01761c800e5b2dd8002408072f50049408048080021dc23b70803608022310228a4806c09853b900001c800c080391d0057ac803c080011505bab480467a3d900036086a6eb0000fc800e,
  0x8007c90069dc807c080040903d9ec802601e350002841c10000c6257ed400127d74b0005c0800dbd2d68d88016080132d00dc448002080743f0008f8802808000b3080016702d3a9006e05aa4c0058022e2401e608000430c93c0805aa51164005c32d5d4005a92ffe002be080e2570004dc811401b1e401ce08018c700bc20803a158004006e09e9f00022045ce400620a0118003408056e7000f60802008001fd47e8a0802e08000e90d94f4800e021178004647d7d4000e087ea970000408034031f3800180801b23000df880c64c5fe40008105cd4004008010fd003894824c0800d3d01509c8014080019109affc80ee08095cf00285080360802b330be68c841a0801d410037b080e4080024b00c4388014094b2b9000020803008005c9005f008016078ccc00380271cc002408563c0018c864c400181bd274000c26756c009c,
  0x2b4ac004408030e503dcac80ac2a143400e401e65403ce080022d08003a902de9100b8317e2000c20801dd7000de4803008017e1000e7480820800191080047f015979002a08000d31b156c800222012000b4080071f003388801c08005a73632408012c130a400181b407400080811731002a5c800c0802c5909ff5c800a01b8100006080090510a07c80140a236404320801cc9002ac8800a08014e70013448018b0a4bc000e08016ed001c18806a02c37c00140811081000a0c806403095400420b61f0009c0802e0100070880020800bdd17ae548052161d300008084656d00010080340837c9f000288804273a154004a08001990a32808012080c93d0012bc823808000c10800167077de5001408dc603000014803002a0dc00280802a1d001b9c8002037ff0007008005cb003c90800c9e1a98005054fde801900819bb50001f881e80805ea50002c8802a51f7cc00a03fd9bc00b0,
  0x800167047310801208162170016a481a4098ed4029408029750660cc809608008150332d0801a086acf900007480060800713093df0800c0800059203fd8802a02cf5c0018358c3c002e1014a8002c0ec14000c4080011b080025107e229009c080017b00e100814a9cd2cc0008080034711472480060750500072080334702f95c80180802fc00ee162ba000780800af100159080980800a99a38c4080ac0800493005598800624acd4000c037b0c000809fbb400188951e40060080024b009754835405785c01060801f4b05b7d0814001a050009625f304010243fea000160e3a84000681b208000e086081d00022c800407f68c00201a0c0c005404357400045419a40068080955f00031c800a084c81d000030806c2bc4880050080280d0023c88166da7864008c0803dcf00064c800401cbfc00260800607002a808016,
  0xa45bc03c8081df810001cc80ae08004634eea68806c142ea0002e20649c005605b988000408044830007b0809c06271800260806a750018d4805208006a1b1f888800608025f9028dac803608001fd0634b08038080012509790080180803341000ef0804ecd246c018c04fa6c01600804133007fbc800c0800d21048a5c802a081ab6f000330801808004ff01ecc080420337bc004e087b2890001208032742d84001014873400c801fc94020a08000c1a0043881ce08a27f700001c80dc0805171000714803001bd8c006208000a34a6600806601bc4c001c080431f02778c8086080010d05d7d0800c0804369000c28805a0800259021d94803a080489b00687080300802911002490810e087e9bb0000b480b608006cd70da5880d00702d800bcab05b0006a0819a27001a94800e080606b024dc0800a08003cb0448148050be983400524f5498004e082eebb0002dc80780c12540066,
  0x2cad800809ef57800840801567074720818408009710585a884282905e8001209692ad000014803408119e10003b4804e02ec20000e09d09ff00001c805a3e4490002408000c76f678880285d6c18003288ac0c001c09fb7c00c008018b31511ac800c04b87c006e08003fb098c08801c0804031000a50800e42da840022080006508000e306b5510002080328d0198d4800c37b22400283bbecc000c08ef773000054800e080028300a250818c08034130095c88532080007106b34c801a080049d0148c08004080069d00e898801a8565ec000a0800955039d50802a1dc94c000c036e7c001a08051230037f0800a08016f708657480120803d790073088002080035514f99c80ac080ca7500678c802608004e11d8f30804602f364020c521ec4006a3664380008080dd5f00404880280933a800140807c31011150802a0801229001e8c80161bd7700128080b71d003ee0805e,
  0x802c350036c0820405f148009c08000f1c38400800e36fa34004c09fcd7b00000c80140859fc001c080a93100b9f4807a138c08002811c2980014c64e800082080bf0b00093c800e0801fe7021ce080060c622c009a080092f008e20800208005ad3c58ac807008018f51ca5ec80381306cc00ae049c10008a22f45c007c0a9b5401ac08032d1002f8c81fc085d04015e080024b0800293010109001275acb400060801d210392c8800a1b765c0062ac633000280b37000056080357d00da24800625efc8006a7b7a64006ecaabe80076080118d003684803c080009d080026b0259750006045e580092841afc0040080a5cb0009fc80a4083ffe9000094804008226250002dc805c8cb90c007c020d2400c256675800060800b9b3744048070076b2400189525b401e00824ac900072c800e035e900028d48bc0000c,
  0x8004b1009fac81420800fe9002fa08030d26fc0008a2d201c007aa9d2b80064352bf0013208080e700504c8066080008b020940816277145c0086080139f002fb080460800b4706366c800608000df08002a501ec7900320800d8b008ddc801e08350f9000058803c08195850005c0807e9ea0d4002a34c27000e408001c12dc508809008e02804329e0a8c005a08002950b7fd0801008862ab000030805408016cf00a008801ed7aad4011c0827ef500070c800a0835bdb00012080060a5da4004a080159b10150080e249cbb4001e080004f080022302e50100360a69bc009601f2180026082cc8d0004c480180806f85012af4802408004072a42d48022d12260001808001cd06345080cc08057770043c8801e046ca400740806f3d0003f480280809cd9000984806691174800325d893c007c1f797c004a1f992801420ca83c045e08019c7084488807c0802f09086eb08078,
  0x2571000142820580066086fc8f0000348012c18ba8003c0807dcb0071c08004080017b402cd8801e307bb4006008000ef160ddc80020dab7800841589300030080085d4d1ef0819202161402d408000c10402fc812225f7c0000a08071c900c90c800c035a0c006c0801ecb055194800e08012791f9ae08034a48ba800600800133142e18800c0817b8500012080f6080110b0510e4808c0859ef100003480a20f7d7800ca0800a6702df8480303cf7bc002a099e70000c0222a8001a066b0c0064080009d08001c104464d000e080055700ae2080226f7f1400b608008cb00b3b080ee7cddcc00e0082d8e9000094806611f858006c05071000467378bc000c0835e2500060c8014080030109a75c801008000490452048068080058109c10480b2080118316665080ce0344ec019c0800125ce94248048088c6ed0000248048c3113400602963dc005c,
  0x1f9dc006c08001990473848040a059fc003037a5140030080148d00b3ac80560800617010598806c0805f95026f00800a62db7c001204792800900b7a6800ea0800419062e8c80ea080001749bc0081202b41c00300063840007e0810c67002484801ac05f3000ac07d3280030080023b0614b8807a13951c000a0d6f50000208000f10ea1ac8006080db670042408016080031d080032b02685d00ce0801fbb00248880060838f170003a480fa0815f91000588801408096c1000670804c0800083a15c98805c0800107056980801e08004c7007acc804c0821d330009b4808c125e54002408031ed01ceec801c086175d0000e4800822bd340070080c6130064d480320800925d65040842409236ef000018805a0da3c40380080b70d00434c8052080003d08000a317d7210048083d6e700009080b008003a11fc790800a150d8c000c570c240008729b3c004664ef180002042d24000a,
  0x1e5c8000a1c42ec0032143de00058b67ff00078080175d000d80800e080363100d0548048100c5400940a9be400fc081cd2d0002f482ac080042503050480c20808f3f00a388806c08005cf06e00080760802fe700108c800c080025f44e5e480e0080045d2b38d483f6164210000c35fb88000a081101d0006548054080030508006d300848500120800083044dd88044080033d1f2430802a14e00400241068ec0016080144d001d8880120800bb90016ec802408008f503b16c80560801aad0043d08028080085110b8a0804409f8c800100801c33062448804a08017e90e51fc80ba080061106175080eabd747403880800e750038348062080011503c5788048a2de28002a13538c001002b5fc0090080ecf5000da480320800e270059c080240800e5d00a028800415ba9000a4080413300069880040801de10323a0804e01f20c002a030e70002a08000c7022d648056590150014a,
  0x80561502cfec802208009d90081c0801e01ac7c000e057638006437cfe000748c5a48003608003371bb7c4801e08007cf007a908034081c14d00034880a808001df080033b00dd290002080254b01c00c800c59e77400067739f00054020d9800129e73d400180291a4002803be1400783b0c1c000e0800f5b042cf8802404c070000a0803a2b003e4c803c0800359006354801813f9a4009808017410d159c80300811cf900014c844e080011b01123880c00806dcf0004688218080055d0d992881bc08003d7627e80801058dee0003e0803e5705fec4801c6a44e4002007952c003c080783500094c8004081dc8d0000e4802408000f101665c8066230328000208726ad0000f4805e4e2328001808004eb027708802608da92d000014800a06349801580801e490549f881180865e670000488180080095f06829880b0254dc800420ef89400220f28800074,
  0x5a3df000521331ac007a080160f06c0288010080077982009880840379b0003608006490c3a4480ba04dc1000500803c650009b08160080009508001330338d1011011b510019e0839c130006dc802806f3e4000c080999b00120c8062047458000a026cc4005417402400260800b933a44e0839604d08c00de0804d2f027998803c0800083027880805e099ab6900000c807808007d301184480260801d5d00ea988012080412100805c80120801f0d004cc0801608002bd73c7c4803008019b100906c803c322dc4001a0801c190049a8803c0a685a3000010814a403324002e051360004808005f304d6108024080020900bf888084080a6ff006cc08048084d09f000030800691e2ac002a0e1e10002c04d938002ea5cd8c007201a778031208014a116d0dc81e01e5244003e08017270033e880520fd014001e030978008a0805c3901968c806e080041b15e3188102,
  0x760e740006080d4f9007e68806608014b7005f0c802e0804625026b2080ce7d27fc0144084b1e70003bc8658080016fb05fbc8002663d58004017bb18002a0800aab00d23c802001ba0c00480522d4004c08001b101f824801e086b8bd0000f0804808031ed00a800802602227c0034b57db40008825adc003c56fe3c006c080236b02c744802e080157f03c2708044cf3e080010080221b0234a88056081a705001334804c080127111187c80120cdf8000546962280024080326b000f90800e0800337005674801608000611b991880080ac9b3100000880beab16bc009814371c0172094e4801dc08121570034d080660800b232120d480fc70b2d4002808016cf27e1fc820c08113cf000d4c819e04d668001208007bb035d2c80820a7b20000c0800fa1005d78804408000430800095135c4100160d650c001e080637d005688800c0804c33011dc08018020af00050,
  0x803ec5008970800c0800b7b004f988024080201102fa30801417efa8000a08000c5080018506a5cd00200800b1500263c80123007f0003c01b328007879434801080800d030d98e8806a080003b299a3c80680b90fc02b68c8cf8000c080035f0278d080fc3ef08802c402cf10034808000bf29f7c0803e0800301034edc800a08481000600907b0001e080025f04eeac8002080006102c6f0802a080022d080040f00e135000608028d5002e30800c02d20800303c035800100b914800320ba1cc0006093449500002880121b223c0036331dd8003a0801a7d05c18480020e5540004e0800eb1001d74800c0803ba500304c80480da3e40036080036d01d770805e08149db000ef480ba112da000320804c570010dc8070172dac0044aceb0c007e08077350070288042080083f07cf4c80361b7e38003a081395d000b348024b1633c00ba0707b80032,
  0x3699dc001e0800ec30025a0817e0a14cc0044080d8d7003d6c803c0a1bac00280801a2f000dbc801e13d38800060819d8700009c802c08058b500f6dc8012a7edb0000a07bc3c0050022f4c001e08006fd0028a0803a0814b330000fc8048080042dcb6a24806c080009d2f1cfc80060815b330002b881280803661005de8802a307ff400f60800089080013301a5890018216ce800460f27b400080800d2d00bc5c80340801ba704055480600aa5ec00de080033701c90882b4566750033608006b904b38c80ae0806b9f004468800a09585c000c303fcc00541070f4002408003f50051cc80500801e0701f3248004080283f0007d480301897a400620800e57084b208058080204700c4b0805c4526a800e408012b9105530811808000b318b10080960801d5315b5ec802498274c0006080026900ac80801e04590c000e0807d1b00b488800601d024000a08002ef061698800c,
  0x24aa3c00120803607007760804008001c1007fe08006080a099003a5c8030080011b01305c80cc02bc2c008a0801b4f0246a880c608004b1008bbc80540820ed9000114801a0800257181c60813601d85c009608005290061c8811a22859400440d221402d6080264b0005e080f02363c00058c4e5d00026a8b9d4002827180c00de0642d800027c7b0c020e4600c8000c1bf780003203a1bc00280800acf0492fc800808d849f000014801808011d704e244800401fe0c0078b7759c00aa03f8c001380ccbf000a01e3750002a2a9dbc00062959b00038b4754000040bde28005a1eacd4000c08004277b85a4802a08085db0014b880264344dc00e808000a71321ec81923b7498006208000e50126648030080b50f000b5480160804f19007e48810215345c01160800bfb024ed882be11542c00c0,
  0x80b08700019880020801dd7050b9480180883e5b00001c809a1000025764ca0830e08033f1017eac802805cba400066cd6f800080808ef70001a8801e0802665000bbc802205d0d800440318d0001e0801d6319d2b480163ba228005c08000e909ceb08018080079f005c0080520800b934a487c802c0805c890012c480be08003f108008dd004159000e08071ad0003dc80880212f400cc0727ec003e0800853c19dc8809a0800551a791cc801407fe94009008000df0d9174803408022ed0026ac8062080009d0800151404e6100a6b5b30c008608005ab0571d883549e8ea002dc08007d30aacc8800c080425504af50803a020dcc003007e324007801e294002a03af380008c157780046080258d000ec4800c03477c0002cc3b000018854e30003c01bb6800040800cb9067830803008002870c5fd0803c0802b130072d88036a8d47c013a2bd2b800e8080004f5475188002,
  0x9f3490003018937000286cbd600090080155f019ec080124314e40068bf3df4005801e894003c05286c000c080041b7c50e4802404275c001276326000200820ed30000a0803408002930ab67880bc543580004608017e90447b48018081fbaf0001148024d81ddc001808000674069d48012367ae8003c08001df03a7d0802a080021d0069fc803614a3f0003208004810048048052b7694800cc11bfb00294080034703214881bc082b9bd0006f08032050c3c004608017a5041c40801a081be530005d4801c080316101ee1c802408016eb00a32c80aa08043bd000ef88090090087700005881c80800a85030b18802e08008cb02076c8164080146f0f2b84800a0780f00032082c20d00058c803a09ad88000208018a71b7b8c8036075e3800223d1e5c000c0df2b4002a488aa8006225e70c003608006cd4e88a88114160a80019c,
  0x3e9480012080179f059ccc80285d7adc01562a9348002601b0bc0018080064100d7d480c6dbcc10000a0b433c016a0800a9902d9b8800408631270000c080565fd554001e08159950001d88040d0744800025a8ad4004e0315f8004658d4fc00905b1c1c0386159980000a0d8dbc00540801e17109e0c803c677c64007a080220902b4a880120800edb139814800c1dd4f4004e080146b054f808126078344016008278d7000ccc812608300d10000a881621a0c040030085ebe300003c8012239ca00014037a480006080015b88d0148004080022d039b94801e08001a5015ac8800e0b9e84003099ff5c00342439e4005c2838ac00541230dc008ed4677800c8365e48007016fcf8005c097fa0021008001850160c083c07ec7400174080097100236880060808a4f000794801e,
  0x75c9940016080c937000840804a120634005e0816b7d0027f08008080010108ba60801e0c934c001208000e505720080404dc28000247fba38000e080161900359c8078064a6c000a0815be10004f8802a6a9e0c003208167390012e0801e0802573021c948024175b4c0030095144010808070f9014b3c8070086627700014482fc08010690ab79c82320aacd0010e0801e2b060edc8018b04864002408001a5039864804810a484003893779c0024080a0fd000db48006d90378002a2a909400661eeb58006a1e585c00441fb08c00e243f098006e080062b00829c801e23d6d0006c0804bbf00c928807e080015d065e24806408000c10ccdd480a2756930006e080efc3004ccc809a133e0002e808039a700075082fa1f82040072080bdb3000738802c080069d4c0300800a080392f0011c4800e080183b00d0f0802a8f606c0012,
  0x8000df0aa3888024080664d002bb080a208013d900120c82427ed10800b80815ac3000d3880200819ecb000d788094072390008a08114c10043bc808c059074000a0d97100002080d01300388c80120800053080007f757cb9001608058a900c6cc80d2080011b0b791883c83e17780108055c88001e080335f000914800608047dd000370801c37a508002038b148000408002814b90f080420805eb7010fa48162080078bd6ac588068a71848002a0800761c95fa4801c08001910097bc8006080539500de60802408001f703b8f880780458580026080009d08dadc800a06670800540814ab3000ae0804e08035b7042f54803002fcac00844a45ac00320800cb37d1838802808de2800080801d7b0007b88010037bd800a8080015108001af078a0901ce080ae710012b483a808001c9036f9c80a2084c31900028880322d266c000a0816211000300820a08003770d932c803c898a04003209897570000108012,
  0x400440000e08013bb001a8c808e0441d8000c090db5b000030804e07317c00120830700002bd97dc007620a3c000140dcef80162082ebd10000d480ac455c94009c080da15005e7480140b0fa401020800823049c48800a080210d000b3480240755dc002c04426c02860800b115b72f8806c08000d3285c0080480801835000cf0806204168400ee07521001f461f058003620f6bc00300800ddb0025fc81860800059560050811e08096c1004d6480781a9b8c000e02eda80028265b18000608829eb000114800608009e33524a080260e45bc001c08027e300495c8032080100f00de088126085fc290000c4801e080246b0148d0804e08002ef0a58b4802a0809517002f00824407cd880018094dd03000018804a08013271b760c802403e1640006197560003a080294700417c8042189df8001a0eeacc00120802a8b00247080dc,
  0x24a1f400202f6a3400040800ceb00195c80380800bcf0bb09480281e882c006c0800d8b0021cc801a0808cb1000d88802208001251c503c800e08084650015e8804e08018df0062d481800ba55770000048096080004708006b906ac01000a080134500557480180b0b14003208ac969000038801008079a30004f880860570f400220801c09001d2881340800c7313bc8080946dd95800380802ed3059a08807217aacc0006080028153ebf880cc02ec60021c081a857000aa8808208008bd025b9c800684bb68003c0885d0300012080780f01b00026081723d001f34803401d1240024187cd4000208008f5009cb081cc080cd67000f18811609223f900001480300d9c340096083d3450000e080a67e04a4009c0c2ed4001e080adc3002b20800c01bee8012208182b7000df4804c0809e2d00cf848002031bc8005418b60001fe08000c5016ce482162481b8004611463c0006,
  0x8004d50c7ed0800c0802ea3019e88802208003df003e4c80081da8b4001e030d48002a49033c000408000e503e31c80060795c0001e081e0cb000984803008188ef001f74802a0802af1005f7080320801529013cdc80f008057890002a4807c05e7ac0068080427d00b074835208017ff00576080b019cb400064295578000e03c824002a08046c90163b8824c32c570019608003730b3dcc820c184244005208019c70023b880320832a7900079c8010080c06d003e1c806208001eb34a540801008190070017a0801801dbb000060e2fd400500840e1d0000ac803a02943000b40809301003b28800208000670800943027c7500120803f4100b6c0804201d55400061fa3300028039660001808002bdaf731080020ff3ac016c080074f03c39c802c08047bf00862c802808032a701422c800c08001af08001eb05256d00c608003f500a1e881460800a970377748346984d50019808119890038408102,
  0x26958002abbb66c005c01a2dc000603c9b000de040c34000c080115f06e374800aa01958004a05bf34005208000950a23f0820c080460101584880360809b63000544802a02b7c8003c0c5440006c0804dfb00120882da04944c005630fc38000a0446040024387da4003e080010d0e0ff0822e08005d1124454800c0818ded00167c80a80308cc00720806c65007f88800a06384c00781db314002608005170091e8801c08012d1003480803611dedc003608029d7000be880240383a000320544dc00100335f4000c080035971f9ac801a082930900017080048c85a800d4274fa000b40806917001d1882a6084297700023c800a099ed27000018801a083150d0007c480ea01e11001540349f801a4022f20000c5cba28000e5c5d5c001008005cf0029ac8006080059f54eac08030084872d00006080c8,
  0x50e30001666dc44003e04fca800e450f50000940804dc90008b8800e3e707c002a24465800820dddfc0036080099b7194a880ec0800977002960805808006116e49308030c0c6f0008602ae8c006c0203e400160801cc903b700800e0801a17034e8c800c084d3d5000064805e09ba9001160803c35000d24816e08026c303c338811e110f64002c076a240040340794002008006cda0976c803a0801db70366c0805008002f90c7a20814a0801a2d00485c808408018e5009a8481004fe87c03aa408370008808002c5015960800e05696c002a05b4f0001808001b7770c00802213350c003605ffd0001208d2ac0078080006d02673c805a08003cb00d72881740b2fe000f80801e8f010db08018088888b000080802e080106900317480180801979012474802601ebc8002801f9f801ce0802593009fcc808a08a02a70000188030,
  0x80221b036fbc803c03016c002808039bf00063c8020257164001c08050c900060c80148de09c00900801ad5000bb4800a081780300019880080810ccd0004888018080016700fd88803c08001016139f0802212e40c0032080c23f0091888010a6ba6800364df2a40050080028302cb6c807e455aa0000408018d1000948801803b058004408194570000a080f008030670350c0805a9b85d4004008003fd470664809208086750002a881120800b9b02a78c845e0801511000e1880946c6060004a08017950af04c801c038b8c0056c76178000c0800493004ab080e408025cf020408809c0a516630000108090210c10016c0f6e58000608142190003b480360800a7f0265e08006080071f00c114802a2bbd800044088f09b000038802e08024050081b4801a0807e35005848800c086963700007080d00800c5b001590818608166190000b483ea0284d00044080b3c500732880180833180054,
  0x803bd10387e880120c24a40010081a53300162c8014d66edc0004ab8bec00500806bbf0002b4801e9cbf6800400800e2101b018803caf137000500763f000a001b150004466e888000a086b22b00003c801208002c528b5d0800e080081501e61c80ac080012506cb648056080253d0505f080b23981b40092559cd8032a0803367001d84812a5451c0033e82d7a4003acb2230003e01e92c0042ab15b00108080d8110007408006080034700608c80400800709046f2c803822057c009c09be0ab00001c8004081e691000b4c802c05a9940016080022d021780803c0801d2300454880240803bb7002940801e08001916bfe2c802c0800599006424807c08001df01004480024d4b30004008000b50cfab0803c081fc4f0000a8801e48695405fa080004f169b48821008002830379688210080029508005990064c90032080006d0800161081395000c080031d02db24800608a7975000040801e,
  0x801fb511ae708020a519d0007e0801ce110331c81620309b006d6082ea030006b480261bcfc8000c122d400018080335b012350802a080474d000424803a08009c704d628802c08000bf0133908082039114001406161c00061110b8000a0803eff001bb4803c0a368c005c889ba4000a080003b04db208020063760003a0800071ba24e480082220dc002a080298700101880160451740006a69110004a1a062c00160800abd00c93080080815c00028058d10001e08044bd001f5c803c08004c7093da4804e030a20003227590c008408006a35edb94802e080009708000c73d8e890084080359b027510805a106ddc000c0802ff500e7b4804e080393d0621d8805a9a10dc012c72ec64065608c91e10000708028a708e0005c90a6480006090bea500001480540268340022023130001808001851a5500802008094670094408024,
  0x1ee8c800ba0813537001cd4800e0800527c02828802e080018d08003a900a5b50012080738d003ee8802c1b73a0000a1e0ccc006c221a3c000c423324010470c69c000c0800805036ab480100800c315d915c8018b73bc4001e0aa430006c068d18008c2be3400084092d680024187310002808009ef0018608054a224d804740800ddb0c04b08162080374502da4480860800a67049640801008626bd000060801a17ab0c00b20801a7b00640881ec0805d55005bb0801e06e454001864767c00320201e0002408202bb0000b8803a08030d7001e84802609ec7800720834e7f0000ac801e08038e1014bd880300801e9500a948802e099921700000c803808781070000bc801208f1a51000038800c091256d00001080040819f15000108805008001a50aeea8800c0800dff00a3708040080106903f2d0802601a33c00460800013080006588ca29001e088d4030000cc8062082984f0002088034,
  0x453b1000080803413002360806a083e49d00006c800c41ee0c006e16ffa8003c0d5160004e0379cc004022ce6c0084080549d002ebc8008173ddc002808001c92857a48008a3288400542d6b0c0262052c200432b8832400420808be1009be880440800bf513d590801635cc4c0032080007f04f1e0803608045ad0406cc8066081e701000e38800c2b6e10000c080b7cb0068088076aa74440042020d48001408011a70c1d60805208031c7001464803204a588004e08027770099a4805208074a70173b8807a08011c300121c8076081966f000438800c0c2ca00044080327b000578801c08000898ba0a0809008010af07494081fa08001c900acac847406e75c002a080048104ed90803601f844001e088cef7000128804c049e300014952e280016087e71f000024800608045c70003308042080101f005e1480a808037f100bc64800c0d0734001e,
  0x8002dd0bbb9c80260800b23a6b62080d00800277011a00803e02ac4c004e21c9c800ac08001fd2471108200d4be1000642d75d8020616d99c03a0126a8c002408067bd009a2c807202001000060807d9f009144801e20269800500800e7d2778e8802812f3a800120807c810011c4806e080092506b6f8800c08002f901880080061d095c003008130e10002b4801e205628000c08000251778c081023204f4005a0870680106274854000ea22120003c16ee68004622892400140816ba10009ac814a1062a0002e080022d27f204800c0801d7d00c03c804e02af3001080801e0b143b80846a075e9c007e423b5001600dad3000420803f0d000f0c800e0801f9d07a630802e08016af003294807a6bf300001c246d98000608005db18dbb480621410f8006c0901a0001c51e14800600800761003738803c,
  0x8044450009b0801c26b668001a43d95c0042082d2a10000a08018080752500f130800a082ba6900033c800608001cf20625080720600840032a7c0c8001008000c148307880120809037000624800c081567f0000b480aa10a1080076080089b4a1a7480201180dc001608001010800649019bc1001e082cd6d0001ec80480cd04400148d68a400f4080e08f0002dc800c0805e310107ac804e08012bf0012f080540806a8d00100880b0237d18006a080ed55001f44805408003fb01c6bc85e215f8b8001808004c707ebb880380395780042080042d08004930058850034080031d18909c803c0800fd3517e3c800c0801edd02dfe48024080b0bf0031ec80bc2ae5840016080045d023be0805a09ea84004808074b7000234803e08001cf00a660807208059ed0005cc802a21eb48003c0801e2b00cc10801e08000c524db64807808009057d986c805464ab0c00360802ff909755080060800a99034aa480060800c61715c288016,
  0x7bf2401be0937221000038807e09e84c001c080ee7b0002f480120808a49000e108002391b4400de0801e13025bb0807c08024df00ea188002660e2c003a080067f022e6080240800bcf002fe8802c08aecdf000040806608008dd3efabc800a0a4a60001e14823c001e0801835001338808a0a3082100000c801e0806a3d001638804a08031ed00202c8082080a475000a80830e0485d404fc0707c400120800dbd002bc880540317a00042080cab5002a548020080321d023294806c230efc002e052ae8000805ef580046081649b000174800c08029ed0011f480624e34100066080067f025f24800a2fdab0004208ecec000e08038c905561080180830cc1000880802408618800ea0220e4001810f954004e3a5638000a043b8400320801b830038e080340804c0101ae38806643cadc000e0826aeb000070802a08041bf00ebb485ac0827dbb000314826a,
  0x80008b02fee88052080035f0053348030953664001a0e9fb0002808566570000c08072080051b058c74802a080316d02adc8806227fcbc000a080e2fd00633080320803f79000db4808e0800455077010803c080008903f408811c0800ed12e5580810c08006bb05a828820a08039230009fc82d608107290018d8803e11a7cc00ac0805c0901ec8480a40800493530bac80340821f7100030c808c0800373005dac80ae080055707aab080cc0d8e4800165bd13c000e050330001c080e7fb000c78807e0801795005ed48002411c980018080059f0dcd6880466c7fd400142fee44003a0805dfd01bcc080500806fe301916080a201e6bc002e08002cf1aa9008054025c6800620800b5d1f7f74801c08005bf19ef9c802002b93400dc08023b107b99c80564c5f5800422161c402260808f69002dd8806c0800565532fb0801a084736b000454805408030850029ec8042af795000c00800139080036d04001102e6,
  0x292000072080014b08002bd047f0d00cc072bd400ee1523b8011c968f50002e080065b02d21c8068469a440082080004708001910732c1017c03f92801b60321ac0006141a70003608001df080035900a5ad004c2e3b6c006e0807163000310804601c3d400380263840004080020b08002a505b3bd0024080149f2ddc74801e08002b3009798800e4d357c0006080890b0122c0807e080169300391c801c080b1bf00305480380801fa501943c8028089037900002481d6077ea0010c08005db08ca4881880800137082ef880420269bc001c032dcc005408085a300156c8062080008b061f30800408797c30000a8801808adc8001e080052900a2cc80540806e170003cc80600803fe90008c48006154d88001a452c5c0022080298f0037b080860a4f8c037202300000c009bd80003002e9a0001e07e0a4001c08004cf4bd52480060602a000261406740006,
  0x800a3900210c833602b5a800b4099450000608001df0c135c803e080594b004e98803002c938014e083f6c700005482d0080158f000aa48038080293f009f048034080109d4bac44806e08000bf04283881080dc9280028c712980038080139f005758801208035a10006ac801008005d540cf44802608040f700087880060802965021604801e080051500967080188e646000662fbea40022081cabd0012f0801a0803bd7009ee48082080f86f0057488062082bd0f00055c809c08054df00d74482680800ffb007e0c814409887400480800083080038f04a75500140262b40012052a6800280800095084c48801a109c040118080229d000d148152080075502e67080d8080129701d3e0803c08007cd14afe8808408002dd006fe0800408008532097a88024080ed5b005550803c25e88802ee08046a90062ac80203f2b0c0058080541300dc8c802a40f3980030481db8000c080052782e54080060d24d4001a,
  0x13082400260805c750093e880a20801cc9001f4c81208fc0cc002a0800d2d01d0208018152c3000543dc378000608063410025cc804002b20c000208001af0421788012082af5b000124801c0803a5b000fb480ae08061ff018900806e0e7f74002e080302909445880205ea2480006080a0e500019c801608040df009330803008000a704f590803c080120d003288801a0800301009c74807c108ec4030608000bf9267c080d8086309b00003082dc08007eb02a828833c080075700246080240800a21005298803834fc88000c080416b008e108006090f841000034800402600400200aef1c001809ad99b00001c802208001af00cd38804255ec0c000e160d980096611464002a0cc658007608004c108006d30064a5009808092c50006d480249fbd3400180b7a3c003c08008db824084801c08049b501326c800208090e900022080060b174c004607ec4800680ecee8006a,
  0x800a8b0071f4801e026d7800563d8c5c00905c0f2c04aa0875faf0000e8802410e3a000706ab6c0007a080a279001084801e0806f6100061080580800463122be0802a0800d1302015480240393cc00421a2140000e01c54c000a080169707e7b0803c080268f000a988048080006108000d34b4c6900c6080a46900044480020f9178000a08010210389dc8012503040000201eb54000a08002dd011d78801201ca04002a032eb000de0830f7d000114805c0801073065e7c8358ce75ac01020f08b8000608010f132adec8080080810d00023c805831941c002a0813735000fd880c60da91c030c1a72dc0050181b2c00120808a190019d0800602c08c0022d4d6c000d4081c86100011880645be4b0002c080006708003350cafe900600392d80012030754004006f6b4001408070ff002dc4803008006b9002f4480ee03141000f6,
  0x80cf790019fc80461a5db8001a099be4700001c8010080157f00afbc804a039640004c08007c3004a58800608000b5080016106372d00180800e1700a9a4800e08004a90af31081440800c5f150e68809c0803d9d00125080d854136001c8080005906757082c4080296f023c9880042eac40002a08156250017c4803608001396de1808122021424002e08001c901776080260813bd100257c807001bda400bac91440002c080cb9f0009e88028080031d08005cb0083e9001a09043d100001480160800cbb0047e880120812701001dc48090080280d00897c803608001df08004bd014149001e08003c729b8cc803c389f1c0086984cf8015c01d0b00162899854003608654fb0001a0807c6ae948008408001990d266080240800a81039cd8801e080673701cf5c800c080074b02033480420800287012540805469fbe8005c21d76000040f2898006037bbe8007809b847300001880060436d400260b7b500046,
  0x800841001f608012111c8c003a08ab42700001880ba0cdd94033008025bd002cc4805030f3f40048961c9c0010080213500156c80140869ddb00002c811a140438005e080005307c8fc80060802ff500e100801e04ed2c002a0993f0016a080cb5900038c82622ddb180086628a3c003408004bd0e388c801408010fd003afc800406873c005034dcec00060a60180052080041b323b2c801e0800ce528c9c880e60821c8300020c809c088612f00005c8022080085307092080b697cf9c003c082694100005c80602c37c40276080014b080028300d43100e401bd18007c0800c0b50de708078080bea9000360801208199370004ec806c08020630251dc80783d227c0048cdd994000802125c0010080007102fb74804a67cca000889afc50017a080715f000cfc80780a66c3500000c80960522c0007e0801b5500f15c8164083655900007c80120800aa9001ee880d2,
  0x978cc000e08016090011d880ac048e40003601e804006288fcf0004608008151311248038085706500013c8006abc4180030035498003a9c4b5400620800049080020b03883100640803a3101468882fa0803139010f2c8306199ff80008080122b0011188034037d1000540c658800328603fc0042097e200006055604001e08004e101d6c8800c080f5d100074080163518c4000e080da510029d8804808019150c870880663d538c00f033da8c009c07f844004c09a9a40008080269f0198948030080061f0204f480720801d5306fbd8809610e2740006080483d00b860801c08001eb02bc08800c0802e2d006f90801808016cf014e20801e7cbd1400561c2b18000c0805e4902b22080700800f7f11fe808072080011b08001af06159d006008062dd0009fc804e0228c0006c0800dff006e2881520801777001f84802208001cd08007ed00b8810020080136d1738c08030,
  0x809241000e408068080061f0035b0800c021688001e58ff84004808004b100c28480160800d55038ee0801a0800e8f0220c480a808002dd007f7c803c0290fc009a081460300057080500dcbd0000c03fe18001c080021dc1b840803c0b1e2800022217f400240804393000794800408003a105c04c801e1edab802d8080015b08001bb166be9039a2fdc8401501ef5dc002a08000350865e080020800af13028b4803c080cc4d007484802e0f46c800300258d8001808016bd0100c8805a196d1c01fe080098fd85ef8802608353e10000dc8004236cdc000e0805c470234b880060801619006ddc801208004a900e0f8803002a8c800843d13c0008808000535124f080680818d31000160810620db9403142dfafc00f608112130001c0805e0800c250b90c481924ca8e00026d894f4002a0800397080042d013e4100046b53f800200455d8001e08009f532ce7c8004,
  0x7607400f21e7670021a240f6c010a0e2e08011e1091f400aa080032b01bd2880460801ff3002f9480180802c9f004b9c808c080101f00179c803a3b6790015605877c01d60802ce900ff088004165ff0002c029558001ed051fc002a37d8a80028026f5800b0122618002813d9b800020f7e94001c072024003008002ab00ce4c80500820a55000284800a379f68005630231400764e79e0009c08090b90003a880503456c8003402e4a007ec97a2f800504ede88000c080344500073080dc080028d04a08880300d8ca80050936c38000a14352c003208023350009e08022a4691c00140800d4f001b64800a02a2a0001a02ba2c003c0801849001c04801608f688005008097cd000208803c0803d030016d08018080454901e3808040080015d02f400800e038ec40052,
  0x80006b03435080501ec0d000180963c4300002080301cff4000d224d5d40028165d74003008005ab0516e4800c08036e90028bc807e0802e25003948801408009e306f250806a02dcfc007208003df061db880200379880004080040f22ee108044080aef5000328801008005bf139cf8802a080082708abc480125ce4d0010831278000a808000b3080010d0add91007808001390201c08456b3ec8c030ea9a848001608006d300e82c801acdfd48004e1598740048a5d0fc000465f9c4000e08013670020388016080090700210c80020807cf700f068800c38318000902b1ae0002e080060d0134dc80140fbdd4001e08015c118df6080900800209068a8080289554d0002c0887a8d000098808e59454c003808c858b0000648004019ddc0030027dd4000801cdcc002208235f300009080720803be1000aa480240800515003924808c07cec4007c,
  0x88244d00001c80ac1301dc0026080002b080010fce4801002808006657c8cf0806008060530044108006048e04039208014e7001fc0819e081873700016c80100803f670052d480c60a684800c00ccca8001a08106d9000244807c02bc74004e01aeb000480837847000300809e059f5c00fc08037070638ec801c0875c1300009c80328c7dd0008e080154903a26c8024080060705fdfc805a05b6f80018091f08003610000250e4654800208001a3009cb880dc080004908001f70ea2410032070d8c003c08000fb0284ec801ec1383801240801b730284a080e40800c83023e38804a0800f9510423c81780f12fc0018080230b00825c8030080257303945c80269cba08000408009850493b0801808002a108007c90093010098080092b0090b0803a08000b31f989c80020800305051fb8809008032350027f881c808010c9260bd8842c4c477000481273c0000c075e98000a33ca8c0006080368b000768800c,
  0x800d03096560804c080207703d15881f4057b200334b7b0880050080067911ba48807c1e1620004e3000003b9fc7c803e08665630001588006040d44001608196ab00063080142e3ca800480802ac50036288022083214900006c802c65c7ac002e087120001e02679c002a08001cd9aad30802c0393e8002e080405d0238d4800c096005500000c804e03013800ea0350f4008608017091e29a880344fc0e0002c08023ef000d78802808000f1017b6880aa08003970128ec801e25cd480064144d2000e00b9060011a080011508004ff00e11500e84364f4017c0812f77000b44811a0800209034c7082e249f5ec008a6616d8016808004a309a588801645c81c0020d2617c001005cdb40008080139300269c80060800b4700182080580800d01014790803008215170000f080181e6060007eb910cc000c306d2c00300500640044,
  0x8004ff00d65c800e0800665005e0082ee0800f0706c3bc80c4089ae7d00005484aa0800a213b2a2880249a05000020081e8170001408046080467f00909c8036080020b0800481009109007408079f3000fa0807008051e300f6008024a148b800020800e3b00652c805408002c51a6cbc801008007eb03c6cc8086074f20001e402d0c0010aab55400300470dc000e08017bf039a4880600801115002d68801610746c009042fb64003c325cd40026080782500f59880660802ccb0190fc80ea08004bd00314881c208013f9009b9c83a8350b34013e09dbe8f000008801221e4a400ac0b3e14005a08013ff05faa8804e08000b5149f4c8008080012502bc1c80101024d400544337ac002a132bd0005407ee880096813cb40024080eb9d004704802a08fa04900006080606973e000360277ec006e080474d0006c8806c080402100050080180802a2f0010f0803649247c0042,
  0x82f7310009b480625f8de000f0080061f006040817e01a4e4006003770401ee0802ff5015548832a0801d5d15be8480a027cccc002603cb1800044119c0001208006d9a6865480b40804ce101983c80d416c444000a26c808009003d12800480c47e800aa08839c0036260bb8009062ecb800040800d4f00a0e0801208000970435e4802a080017b08004cf00bda90050126d7800480823ccf0000b8803c03ed40006c08008ef002df8803a28eb640480080059f0099cc825a087574500004080e22a55bc003008017b3004a648002080262901d7688046080357100189c804408016e100d97c800c0800371010cfc8012080030508005cf00a599000c7c12d0001603e39400de062d48001a08003fb03387480a208000d30df91080885fb1400006083eec00080800d850e556480060800cbb005818801e03a31c005408177b50003648010203fac003c,
  0x677f400360462d8006c3a5cf0002a080502900057c80380df6840042080097700b8b8803c08041bf007430803c0801b7308c1f880360842ceb00043c800c0808c6f000adc801c08143630028bc8002080062301c4f8801c0805dc100060080020ed4f4008a9682e8002a0f20e4001208029870020f0800c2000005c29d68836004bc28003001aee8000abe155c000808005e702605c802202133000245d5688006e1ce45400840800e4b46018480a801dbdc054408000c707ad248074430b14001c08006230ad604800243a518001c0800b290015f0800c0841f80038066c880034080645d000a80802a04b7d400606b90f4000206be28003a080004914706c80200333d40006080026b0683d8805267faac017468712c0132080c0d9003ac8802c0800397033a608078cc45b0001c084488d0000788002080006556a8a48028,
  0x801843011334800e08006655206d880a2080413b004a2480a2080038f019430802808000b5080015d021421025497a468040608121930003248192b1460800269098bc00600b872400120d19a8002a0800e590a7e9480123e3fe000963ea014000a0815c310013e080240802eb7034b1880480804c3300052880360806c6701ce0c804208000c7080022d10ba090050020b48000408000671e8a90803836d300009008000e56641e080100805777016440810eb2049401b61520280140080102b0039c88054199690001c080031301c638802c4f7980005808070570019b08044080c6b9007a0882342abfe000122fe9c4004e08007c9a506e080301d60c000460660540032371930036c08009250025b880040804b4902a4b0803834fb8000040254e80024080079f64c7d0805a07b60c0030080011bb4423c804e4cab8001ce81cf3c022808038e3000fcc8090,
  0x63b15000be03702c01020804eb50097b082d808002bd7c11e0811201c80c0078b73624000608005770648c08008098918b00001080ae08006470093ac800c06884c007873fc0c0010031254006c0800125080013d016fed003208016f9007d30807208069df0003bc802808000bf08005a7021e7d006c0818efb000fb4808608000d3080010d159569005e4b20ac007e080030108003b90096610018089ee45000030803e08019c70a2b5c801c0800c890034ec86e628c570001c08018fd00c97880380810a0f0002d8804608015050021cc8006080167500de908038081aa5300014080ae5968dc000608001df29240880369b456c00180b06d40036072190000a01c9ec00925e44880010566c2800680800d87005be8802e93e49c00900800061c7e6b4801a041138001c080025f0180c0803c388db800440801f970071c0802a0862119000134800a08001c9019d28807a0800115053224801208b4ca10000408016,
  0x800e9b00183c8026080455302df28801e07835c027a08011d71a467881c2198294008a046d10006e408cd4006408004c7080078b002fad0002080d8bf000fb880300f10a8015406ad4000080814dc7000b90801238a50c0022120438000808016f70760e88102080993100077c800c670214000c0c0e469000004804e0800fe9015c98805808006a301dfb8800203587c001c08003fb0d9f1480020553480034080023b9fea3080d40c28d800540800653c42a40800408c098900001880240807b710018f083540800b990c76c8826a08009ef102024801408060bf000aac80520800dd50028c8802a0e84340240080136705a234808c080051b05406480a208073030007a8802a0432d4005892ef8c003e643a08001ec6eccc002408006d31699fc806008cc44b00009480462191680006038ff4001420c2040048054494000a080125f171b708014106948000c,
  0x360e0004c4b96a80078081e7070000d8802c08024c5009f40803408000ef00f9d8802c080031300590080546adaf8002208007573df44c80aa1a15c00024080016f031c7880881b2238004e080a22900036c80260802e030011808090082417300016081120801591010a3481324b0c78031408003a9080050300e931001c08001d308004a301ef79005411d39000180553e000180800a9307b51080960803b9b00509480388e66e40060af2b6c00c409a52400c20b8bb80090045928005208000490800257066d8d002002bdb40024081c4b30004848066080ba2b00451080a250470c01680934c400762cc130004a08037f70227b480600de56c005244bae8007e66173400668a5d9001400250d0002208037df008b148122080068502bf88809a0a451c500000c80d21a6d900066081ad5f0000b4800c01b63c00500800493141fac804208046810146788022,
  0x4acf4001808768e90000548030082c8c700009c800808000a3136dd4809608053f300f2f883d80800257080029503d3590018081ad71000218805a11bd8c000a080e63f003c90801e080019904ebac802a08073ab001a4080540800d81001458802c08bcc0003408008270049988072031a640060080039713f074837e080153d152da8801e02c994002c080630d00040c802813a43c001a08431ad00022080040283c80018080057705d6a880140800b230059c0803a0803e6300576c80360895bf30000608032080025f51d994801208043f1001f4880a83af04800a0080050308f0e8806e080462500382c83480805957003cdc8022053ad800260800bfb1f6f2480249a0d3c001808096d1000ddc800608174a1000778800a08068170045fc801a0800e21016000807602a354007432ca4c005e0804e5f0005d0808a0802c0f00189c808a558b28016a08000e907293480700815aed0004a480ce24ccb8004c08001fd008fa080e0,
  0x8014e71d6d08801c080157f020a30800c082235b00082881340801d5d00307080d20cfecc00c008011f5001b2c8028080021d00d9148024080010f00d464801a0800bb943f0c08030080007108000b304426100520801bd7060fb4809c08020ab0079a48008080121f1a5534802e531078004a39b2940078080195b04af5c80820cc930006609059d100003c80c808044fb0028b4830414bd7c001e0803bf5001e30805002e7f0009c080dc7b0019b8801e080222b01b2fc8082c69528002c080023908002f900dd81002e0803b5f0003e483200800329033ddc805a080040f1f3d508124080363b0314e8802c08000892b8910800608099c70005b4801608015bb01eeb8802a035b2c007215af20009608360d1000144801a08023b100b440809008023dd0009e0800619d734010017efbc00440d63cc0324040e2c000a1c9fb0004805dba0004e031df40048080210d00183c801a139fc0005a2ee0dc0064,
  0x80059f00d138801611d72c001e1dab4000381b16700004080025f007458800808003cb0800463010569002a099d42500001c801e04199800780eed98005808001fd047298802a080207d000ccc80ce0fbf4800babdb7a400300572d40372020d2001620808eab0002ec81800836a6100007c81cc080032b026154801e080588d0002b8801a053e24000a08077f300300080206b0440000a0803ee7000bf4801e0800eb1003ed0801202588400361d75a0000608026d502ed64801809def1f00000c806608039bb001b488018027618001e08071fb0002ac80c20719c800880800f5300a068806e0afa74011249f488002a05bd1c0006021318000e08136db0016248022080128f20a678807802d22800060805f0900158480a408038d500dcc48006082834b0000888018080018d00e73880460315cc00e008032ad038ccc811a0ca53805442300d00014,
  0x8034e1019b6080ea6aa01c00ec1921b400064b8368001608083d70032c480381a461400700800f470e7edc80320a476800580803367001bd8805064ffe801c21a7cec009c0ac70c004e080032bb68a208064080024b006b2880620801a7d0c4cac803a0801003041ca08006080014b6f78e480240800095112b3c803c2051340104cb609c016c080a1530002ac80a808381770000848032081cbf7000080820a08002ab0247dc802e41a69000020803cb500046480580800cb3001a7c808a0808a350001988006080075723d144803c08605ed0000fc8072316c2000b603747400120800e5700abd0800a080d6d90011dc8050080102100271c80240801b2302b9f480280800e7114972480e001f58c00467bdfc8028e6f386400800811ccb00062c8130080277f00a05c82881ee43c00f2064cb8002804fc980062080045501901c803a6147c0003606c5f40056,
  0x6d1180018d931a8003c09fcd0001868d1a0002a0800a7f24085c80060851c91000140802a0888d770000ec804e080120d0fae108018080c7570002608046aef9e4001208018c70cfc908038054e00003c0812d9d0011c880421022fc002255e3c0003e08f496f000014802a97e07000e80800f29354d20803208001910800209022805003a08272e100079880b01cefb80090080c7a5001bc8800c68363003ac0803b2d00b9b8801a0906cdf000014807808006f7002e04800c01fe5c001e080d03d003920801608028490a9c8c801a080042d508e80802a03383c009c04492402e60802fa506a6f88152955dcc00be1d824800900776580006068d2400200800a1f10444c803a080001f1153688036080454100401480081b4b1c002826bd1c001e08000251507208036080008905fa2480560801237002d28802a0807217001e1c804687f6a8001e081f8610001148066,
  0x298e9c0002080082100c0f884688d99c8037608589c0078080305900921c803008002930135e4803c08000f11e7c8c807e06b9880014080009d09f64080361261fc002412c4e40046080007102be0080d408001d305cff8804602b50c000e10c510001c08000470973088066080017f208af480740800de5009e0c800c1251dc006608034f100446080b84311f000500804e2b0039508034851ad8005c085fc810000b0804c080ea7d00169881aa0806dc3001224801803e46c000c0800d0f00f99c80260800c5b00f3d08006040f340012080040f00dd00802a08058b5003b5c819608016f900d98082eeca8a8c026a483b70005608044a10005cc80ae8588c8002e08016e50023348008301f1c001c074bbc000808561e50002d4800459de1c00c80801c81002d3480120eb0280072080011b59a43c807eba64b8012408035bf064ad0803c0e3c280020,
  0x6e4c8c003a0800e7106573080480801fb5047340844a08013d91fb804817a080009d069ca8804401b830000608001390d8d94802409e69c000c080c383000c1480420806d310004c0809008273290005208052080064101356c8132080a13500dea8800e081b1cd00029c802421acb4001caeea2400500800fa1011264801e01eb20005408001a50266c8801cd0f5c0003008002415270a0808c01e8c8000a623634004a080074fd8ce60806402c1d80048081449100049880e60801aff02360c816c0800ffb00db6c836c08001f3151c8c80a80804ecd0086348062081f7bf0001188034898770006208004bd0d9c9c80843461fc004e08001e7410fc880540816bf10002c0814a17fe4c003601db40001008018b9001e6080540ad508000e7142d4001e40126000241afb78005208000e908005a701557d00120d1af0004808001bb34cb00802a05172c004447971c001c,
  0x987a8006c08003590c04808218974f30015a0807aa500843c80ea284568016208026b300584480b6080065308007550034b9001c0f0ae000aa2d91c40048080013302640480066666b00018084a2970002c08004098e0fb00001881140ef43000260805db90004dc812a0811069000a508032abb77400fa06c5e8009e080080f00efb4800a08020270013c8800c08011d70c837080868ccadc00180800d2b004964806029a64c00d6080066502e5a881d0080fa430004b882da10335c01aa080089f011160800c080022d2851688014080045d34e5e0801608002950c942c80b0080f0d90036148006081a2eb0000b8804e08004250a00c480960a6940007008026050095a080a40292b800be028404003208005c90413688066ad37ac000408025f9002f4c8012040bc0003c0801e25057678807a1374ec0004080146b01b174810a3c5c4801d2090588100003c80080631340060,
  0x8000b502ab8c801e08001d302f0c880240805b8700037080280fa6e0006202e9cc023464edfc02820847dad00025081b60806c910005548048080d9f70040e4804c0800bcb015dec801ead5f20001e176fc4000c083d5d90000848030080007f07bd2c804e080554f0234f0800c62c4d8000808000e9080042702cc3900160800fad0581c480de083ce6900018081100823c9500056080580800e3b0095d080440785c8009606ee9c004608020e7002df080480464a0002a080ac5b000cfc8032083756d000098800408000e32c2f2080c2080123723f29c813856050c002e15c1b0026c0893055000028819e04c06400286584c4003632f1000066026214000208000f1080032901d93100ac0802fdd07fe4880560805c29007f1c813803629c006c08014cb03f73c8076080035b080083f004579001808002e3b91498c00208013070021ec800415441c00662c4b10001848a14000743a55480040,
  0x8018f5007a9c808e221af000e0b9fc90003c3e07c800a0080bb4f0063a88014080096b0aaf90851c08f3d7b000068801c0800655003fc0806601fb9c00740f5684001e0800c2f050390800a08028310334d4801e0804a6b0018008078080098500c270806808004eb161e40817408001cf00dfa8801011b3680062080316d00047c804808079b10001f4801c02157c0126044d60007848b97000961ef89400080800a9f39cbb480480800347048e9c806a2a9750005a02930404b608013d5017eb080962542440026089b273000088801608005570af1ac8014064b440054080009d08000a305a5e5009c08002837e185c800612d388004008021dd020178801a080585d0003ac805a0803143003430805277ea6400d208005111347a880fc08003550a59f080aa099fa4006a080258d08e3c880262a4a14004201ffe80064032250002c084d51b000058800a080283d00fe048038,
  0x809a0f000d448224082dc3100086c8060080017f0f7d5c807c0819cc900018c802408009051e5184803804d95c00f407a5740104083c8d500056c80c4080010106b6948062041e780028075bb800a208002ddcde0848030540fe4012206a850002e08001df080031d037d1d0038047a64010e03183800361db03400b8c4787400204da02c00780811bfd0000f480249798d400220b4ed000b0080017bba77f0802208372b900009c801808005cf00318c81f436ada4008e0800dab0129a8802c08117df0010a0816c0483a801dc080078b141eb0803a33ab3c0050020e64000c35da2400460809025000378802c8a38800028080bbb100351082e802b6e0000c0800dc7225d98803c13be70001e04b5ac00740804f87002a94801608001c9d96c808002424e940024af3e440046080010108001bb0ad3b9001404ee8000160801f39000b4c8074,
  0x800f671b9e20802a19f5c40024293d44001e02000800a2080044316a35c801683f7180042019e24003c01da24000208001df052e388016098a24001e0ad730009c08013df0044e880c0210e2800303d9488014038e3480018081a497001b888024080026500e560805e24cccc00ba0800e6b0040b080442ac5a8013224df64040e097048006008118270003b8802e095e97500000c80180801349008a24802c080f6df000a54801c080052715a89c80360803f41006120802c082ad8003cd0ce50004249ec440046166e00006cc0f318001e080160905b32c8044080660101138c8028080015d080044901d9ad005a041fa000aa08000952f5ea480a0080c4c9000384803012d104003c0800df3003aec800c08012bf1df04c800c01d79c004e081d15b0008e880300800fef00118880b608005fb02fa94803c0801f750812cc8016080353b0015a880de,
  0x3e9d8400860800e4b002a38800a45d62c006608000830ffd0880740f0eb00016616554001a033470000402e0f800060e7654004a820ec8003aa5e2a400300dc8e400ce08000a308002b308aba9001e04edfc0018080118100232482ca0a15a8022608012d10033b48020022eec02c4078fd40102c6f7a0001c9ca00800240214e0001209f9b4004237abc80006061e0c003608003b3228b4080480892b0000c782928003202c50c00604f43ec0018080079d18cd84804c07c38c002010b094003a0811bd50040088038080fde5000788800a0801b9d015834803608066950002e8800c169ef0009608007d319b234808a0308d0021e01ff5405f805de4c0038082b661000c34802e08039af001c9880c2021644001805bf6c00040800f5b08e254805c4df0ec0012,
  0x802795021474801408021e9000bbc800c08005d1002b0c801c080229f00ffe4801480329400040809af3001614804408043bd00553c800a08003b902a0a880d208058f1002274801e08016c3030e58804a2b9d0c00c40814ac100029480ae08085b7000660808008004e15d1160815402c65802900469e80160080300100052881d60af21c003c6e8fac001608002f9047e0880ce36974c00060800493003a608036080011b11d694800a0800dbd0026a08042080336b00b3dc80320810b61004078805ac1016c001e14feb800221c99bc001e080af7500766880020226b4000a021b1000541974a8001e15c56400605d79ec00cc67581c006e0803d7b003a5880ba0805455000cbc80220828c8b000120801210c9a400120809aff005e38803c080069d089ee083021273fc03ae080007f18de8080580805cf90031b080180801d350653a0805a080443f00131480180808939000e7c803c,
  0x8001f74825f083cc085c2d500008880f608244d300008c813808018c7004c9c80b23ad1a800189ce80800240800125212fa0803e2170fc006653e2e8001008269ed00025880180300180062831f2c010e0271e8006428000030800089a9d9a10008084584b000190801e080285b066ea4800a080325d006180801808045af001dd08102a4af0c002408004bd0072cc80840800067047bbc800c08066f500093c801208024b50120c08020276080006a5f39c4005a08000f102c59880427e414c0018a07e44005c080085300b57c8064080035f1a2f5c804e0d774800900800ab57a7a0880029f567400583ff99c0078083f77f00036c82d808f165b0000148180039e8c014a0800e5926362081da08015d7216e2480820e05f8001802f118003c080032b00da40802420e45800140800649045710804cb35878001a24a1bc00ee084d38d0000d88020080021d04fe988076,
  0xcfce1400e2a50c900078080008b22b300815c028bd800e4080007102b98083eabe1904004208008dd004ea88018080f529000d08802402faf0008c080416b008bb8805a0802eb70011fc800c0800047080008b075f45005a080121d022178800c0801fe70c6b00802aac5d54004251c7780118080485502c80880e6080041b0480bc80e83826d40020d583440030273cbc001e081f5cd001780801001f02000669a275c01a408005f300335481e808b402f00007480108ee60c001a0805a1f000b18800c08015672b8cd080589083a0006c0801d7b113808802008023590e6398813079f908001a08004811c8e3c800c0817e33000094808808006c5005ebc80c208032d107bc988010081245b00271880320803f91017434809008002e70e44f480640850c6b00036c801a083b58100012880c4080a6f7001620801a080002f60c1c48036100001dcb9140800a4c7c94001e17c9700060080004903b0108020,
  0xbfe0c000a08026ad000af880383068f80046080682d004b3c801805766c00748202bc030c17cf3c013808030bf0463548006080177b1867c080dc949ea800380325580022080854b000dec8078081f59b00009c80cc0802e5703e694800c080684d000eac809c08d2f5b00003c807808000c701faf4800c081e7f70001148024080079f007b3c80180489fc00080800a7b0a53ac801208004bd014bd880ac310dd00080080019108002d700d3710028080025913ab20801a08078350007348040242724005a080098f1cb468802c08079cf003be0819c0805d5b000df880ba08250790004ec800c0929ac00ba7820b8001808000ef206c5881a408006f1027e10814ab76924023c08002391f1b9c801e080b465008e18800a025a04005608070510020a8806c0800d810019d080040800ad90048488008080025f006ce8802808dd38000e378c7c000446ef6c007a2eb5300030036e50001e,
  0x6a50c00420801087002c58803208011ef37d92c80100800e8707e2ac802c08028670015d4800a08054190005e8801a0fe95c000c080748d00b0bc801608000f1ca7b20802c080b3770001d88046089ccc700009c8018080025101241480b4081a11d0002f48062287c60033c419de800603d12b8007c0332100024a8d39800380877207000028806c299720001616a814001806c6fc00140800c7769e03c802e080135d0021c080a47c2ef8002e75204c00ea080031300dc98815e2a706400c41919dc00b6940eb8004608235c7000c3c80060800713004f80802c0800955516598808a0806fa300a30c806c150efc0196080007108001750242d102180991600028080102502e950800c080a291003288802608082d50001f48082023118005a02a7ec00263121b80010080170f035748802c08014990019308024080011b08271880600cfaa800cc302750014a,
  0x801a8903cb7c80c231202800180800b29584a88805a3f78f400280804a0301620c802a080010708002810675c1002c0ec918009c846070001e4db4bc0078083a040030080892700253c8016084af8000e01b67c0022019db8000e01d78c0100080250101c38c803c08edeff000054827208156fb00022081ae08a86402d608005570215e88032080025715971c810c0a6e9c004808007c3004e0c805c0833c9b000224804e08003fb039b988028135c18000e0802da100637c800a0b7498001409b397f000010801e3afedc000433bfdc005608254990003e08078043010003608061c9002aec806031ba6c0036080015100aec8800c0800e1d002800801e0803f6501f9dc80120802ff50973a08006261d24006a1acac000a80800eb90036308018080f40006e08003b30516d4822e2c97c801804843180064bcde40009cc1edc804fe,
  0x645bc002a02b298000608f753d00001480300802d1d002ce480040e9ae4006208015410f9b008064265278000c080341b004aa0807a36e63c000698c7e0008409a68800427bddbc01060801b050f54d8808c0804025002030803a0800409050f94808603fe50053a286784009008177d3000b9c80d660963000180ec880003c84c7c80012080095f01c0d48086080aac90020488022088c14000208007cf012250801608927850000fc80300802c8102c5ec80a208001392c70c08030038d60000e021ba4003634b178002801cb18000c08000d3014eb0802602ee44004c82221c000e08821000360a47ac002e02a9a8001408242b70000808088080675b0006f08060a45650052208054fd00aa3480aa0801acf0038f8801e673b6400240872e400122e7350001638df9c000c08011830463448030,
  0x8076f100a89c80200815b8900143c800408006490069e4803008003c711e41c801215e460000c0802abb022f9880c608024af0128f4805a080010fb059c8805a08007e10ed4a4804a080330700a300801c201c18000246f144002803ac2c004e26e0c8034a0800b579dde9480badc0730003c0dd338002202313c0056bb1cc80012541694008e08000c50431e880300800b23001db8824e46636c0010cd22940038034c4c004e99230002d4387df8000c0513c0002c06efa8000c9c5270000c436478000a08007cd0926dc8062083703d0000a08004080b8c70001388024080001d080009d210cf1004a1359ec00a80801f1b037c64801c0808a8500120c8108487ddc02d656bff800200800727012718806608009eb03722c808a1f8f58006c745cc00028675b1000260801a05002d7c8022080bb9d00282080a2080e5670011ac8008,
  0x80010dab36e08016a79bbc00080a672400cc04ab540064058884005608037030068f8807e080043f00b5fc80407dcc040696081ea0d00009080361cfb3c003616bbe800a208000df080035503a70500060802c2f082fc88032080f4c30020e4802808000c5018f9c8050081eebd00094c80660818d8b0018f8806425a5e0004408000fb0800125241199005a0800e2f00535c8018080314300098c80120c74b00076028104005c55270c006a7ae5d8000c0800d0f011d0080320a740400120800e59013dd88022035e7400140814261002adc811e080002b080011b5a3c3100560800035080017b137f5d00400801c8d07e59482660800b7b1a900881b61b87bc002aaa6128002e08001911d2fec802a0db498003208009ef07ae048306081624f0000b88024080006b0800101049431003c0800dd50967a880049feaf000060800551bbf74c80cc0800f071faa9c802608020630191c08028aa7c9000140cb7f8002e,
  0x8008e1001be883d090358800ae080062b04c7dc800c08073f30075e4800208004a92f4fb0802801cb00003208000970bc4648052024c7800609269b800260804a3900ec14803c0800e875255fc80289d5fb4000c0785dc00f208003b9069b98802a082353d000284805e79b018007a01b74c00d606f3480072b52f9c000e154d68002e0b8bfc002a0804cf100f438807a1ae93c02b202de500124081230b003918805006abe800040803e81000a80800208062410008d4801208011ef0068a880040809f3b000ab08002082102b00011c80300241b4029e08018550015f083aa08009a900bf2c801e08003378ae26080281f7f7000120800e7d004b84801aa589180018669368004604560c00540800161530ed48012040bf000480f01200084262b4800140819b6b0000b0802808072f5000360809619e7ec003290bb300018,
  0x277b000420828def0001ec80020824bf5000c0880540808b210001c08030080363103b36080b48708f8002418aa9000240807dbd0012b8800a080541300075c8056d8ace8000a08000bf37f79480122fb470001e357e04001a34ef8000240812365003ae8803a0800c9d0160148006080020b00edd8803225841c006022eb7400540801a2d02316480360800ef9014d8080ea080741b0034f4807660cfc002060803635003efc864c0f738c00201e3bfc00100800083080015b067b3d002a039af800320801f6706bb348034063fe400020abc8800460800a3104dcf4803c02f3c4001201e030006e08dfa69000044801e896fc80012025774000a086cf550001e0803c01eac80018025578006c08066b9010320801a08004eb00388c80823534a800b00802c8100240880404578a80042080404500192c804a532c100192081a3d10005b481f2,
  0x80823300045c8018080122b000d7480800815a910000dc8012087b14b0000408214067728000e08011a726e3e48042080170f000a28808a08344e30001dc8036070b880094080057705c6708012d9de2c0018080009d08d1ec806e04cbe00028080033d01533080b008025e1000e3080f4080290300faf88044ae7400000a05661c012608000fb7338608120d093e002a8080081508be508012080017508001f70157350070084d60900006c80080800257d369cc803c19579400120bf1a0007809c1700022080b2c3008544801a08003c7018898802a0801e710097548052080089f01260080067ddd44008c0802e0d007424804601daf0002408bc1c70000a8803c1cd01000f83c806002b00803f0d03e94080540848515000108802c080569b0002c0819c176da80242175a54005e080a2f7004488806c0813a17002c1080120260f40048047874002c12058c000407ffec0036,
  0x857863000144804e08172450024188012080164f0020ac802caecfec0016080002b07c08080a80842a55000150800601b00c000c08be840014087cb6b000154803a088cbfd00003080380b3300007699a11c01a408026ef001794836e081485d002530800a0801a7d0115bc802ca71c040036080065b279328801608062090016bc801e080036d328e3080620221cc0022384588002a080b3a5000fe4806e0801613001948812a08003f5007dac801a03055000540b0213d000008802a33be24002e0800f31050028806e0c96bc0012487738002809a0080282035a0c00de080c3a7006df8804808028df01a358808a0800dff004d64802a0269100414083817f0000488098080358d001e288052080493d00cffc808c0ac6dc009c40e0c400060309680006080b93b0001f480283fbf4c000e58424000180801de10153d0801e0800c2f03812c807808004c103fca48028,
  0x2a3a8002408021e500f9f080360a9c5c00680c865ff000004800a2df18000b0a13aa0002e076d1c000611d9d800021559fc001c083b9230000b480de082c94b0000c080060800fd900c264801a08000c50800223041681009c165e180004512f4000600800115068880807808000a710a4f080120810d63001bb4805016011400a05e48ec004806ec1c00503cca94000c2ebe9c0010047c0400480885a8f00003c80500800a6f00eefc802813dae4008c0800d2d002d1481620800e87001598823a03ef5401961552980152089fd570000c4801e09b338000ccc3fd0001c0800ffb5119c88020aa44e8002a3df6340028046b6c00780bc31c000208154d90011e080a8059f900006084b043000274803608004e1017768801c08024850574e0800c080118d08710880a8080741500034880440a757001da0b360c00dc,
  0x4e74400840a44fc005458aa540008080fef3001d54806a375f480072080179f02a6e48002080144501cc7080ba7888f40016a92c900026c09dc4000a1409100014080002f080010d8e53c900840801e07014f80806a0970ec00487db82400d4d7531c014a21a42000169381b4004e08370f700019882d008005770049388014043610001606dcd400060809d5b0064c88026080b1f5007b8c8186c33bc0015a0800ddb14c73c81dc08001391181a48076080c395003198800608024d90020ac802c145624003408002c500e04c808403da6400d408008db015dfc80186bcfcc00224e7b780020a4bbe8003002b658005802aaf8006808004b10153e880b808055b1000738811c6a7bd0001e08005cf00a98481b008001c104ecec80220807eb9001cb080c008008f9006bd0800e08043ed0026a480ae080038f0b9c48844408030fd0005f0801c,
  0x9a6c440054080206900f3b4823a0809dc300091882b20806317001104802408006b9004ca4800c09f569d00000c802608083ed000f2880580801741006648802a080050b0c28bc804a0e17f000040ea19800020fe9d4004e080060d3f0ed88028b42298006e3917d4006608005b30f07308094380000390b278810a080560b0015c48154081b0b900009c80143727340012080205f12b0808006bf41fc00403fc72c0006080023b1a09e8801405d640001e080007132ee7c80283cf66c000e22cbe80060b79cb800480807d030010b8800408001b7044dc0807e08040f90013ec8044080004f086b0481e60809fa3000d3080220f360c04a00800d13004cfc802e08009494ea1d08006745c140008027964000c25f12c00400801e4d02a0b4807a5f57a800b83de4f800060807b4f0040ec80120af428005408122d10002a080420818df700114c807208021850014e88006,
  0x80127300a164811a08622db000078801808014b10021d8801a73f2bc00120fe710001808001151b5f00802e0802c35004d7c801a183d30007208011a500250c808462c10400722b3d2000580808ba900027080440f94e801d80800bcb00556880420375cc003e080698301b2d8805a02649402e80804dfb027a6c824c080cf6d001c9c8060080eb85004b1c800a08006d3012e88800604a67c01020198a8003e04fd0c0018080312d002dd4802e0394b0005008039950718f0803c243e0800180801087068af8802a084966900008c801c080219500135c801e3dcaa0001a22e224005809224400060800bb9001d708048055320000c0800047087b5880060804bf7000ffc801e01b0c000060802b99007074808050a314001007baec002a349a40001802d390002408016d92b6a88802a080a9fd0004bc8006ce0958001e06126c000c,
  0x8006fd0055008046734cf4006e141838000a080012506804c801e0810f0700034880360801b3705ccf480140a7a1400469b0328005008019510010d880360814a1d001fc480220802c170b5f388044084564d000050800408004630059288062220f3c002e080346d0179b8815823a1d800100801709001368800e080136d003cd480dc08069470144fc80661481b803b0088778b000068819e081c4dd00013c801c08005290339b4803c08062170023dc803e081690f0000b081861876b4004601c2d8003c0800aa900a620800c08045f701f458802c082ff23000970804c080078d03979880720800ef900177c801a0801591014cc0804c28ec18003c080067940eb10806e02bfac00720805c75010cf080060e56b400780800aab55ac44824442686400327724c80106081b965000da4824006fc54003808008e1001dd4811e080b39300951080f84db06000700803c71008700805c08001cf0d6558802e,
  0x23ab78008a08014b714a8d48018080881f00f674800a02835000060addcc002c080511100509c8004080e545002e5c80320db34000400a3a4000240795d8003e081cc5100010480820800425141d3880180eb428004ac4ee0c0010081181b0002c4801421b50c001808019ed00223c802e11316000140fb72800c601e1840064080037300e60481280800397028b74808e08c81a300007881b2083cb6b00004c83ac0801159001c4482b20800b150595c880240805bf1001d1080184aade000140802a8300729880220800595078534800c086dded00012c802c1b04240036082293300135880480804b3b005de88012080067f0046cc80288c2f5c000e0801639016a78805a081ff19000a7c804608151e50004688020bc6c38004c6f59a0000208145c900019c808a080013702ea1881540790e000cc08008db167fe883f24a4cec0216042a4800540804d41005fb080a8,
  0x80011508006bb01209d015e08031c30012f8802208021f10c5694800c080006708003cb0876cd009608001011177e0809e0818833001b348066080067f0368f8801c08001510809a0805c080070900c3c880122e76d4002208069a30028808038080024102c3f080ac08013ff052a5880bc08051f5000d4080060766fc002e080045d06f2e8801e0800d0300ec7c80bc919094000402ba94001208010690156a880540801949005bb0815e080753b0005d480dc0b265c00e4080813b0005ac80b4080094d19a34c81dc1db72c0064080275f000cfc807a08000e308006bb010bf900340725d0002008009a3009370802e663744003008007737c30ec8074087ca690000c48180080157f001c4c80060b5ee00030080243d07178080160802f4502b914805a08001c101d7608068079a500054085565b0000e8806a080044f003654804806b094007a100c3000120800b158bc5a4801608000b50e1180808408000c7b6aa38803604c2e403de39e3700374,
  0x8004e111d5dc8048240c5400440806d3100445c801c0841515000054808cb058dc001008059bd0039b4800e0803dc1008780801608041bf0018248096080179f24fe28800e0801931002554805411852c00045a4fa400d80804e05004c8c80ce8d097003481b338004b6025f940028080118100111c8078067584000c121c8c00020800883002608800a080098f03e94c801e0805381030fa88030081c5e9000e5880a20ff27c006215c100000c08011d1094738800a08011e7004df4801a0b536000341701a800120803cf700b78480027c20d0002841c6400014080475d0141888094080015b6e0af0803e3ec49400422063b00040376470000c7b5a7800f80805bb100f53880a004147800206f1178001e0985c4004e0a0599d0000108028381240007e114c9c00c2200ec0004608002a50208a483d42a83bc0034,
  0x8019ab1ba9d880761cf11c003e0800f4300100080be080061f022f4481d4080f70f0019bc80560728f000a60dc6bc00c8080a0f3006ecc831e080060d0057b880460b1c840074845a74027012caf40010082d13700024c800208002096e492080820804db30043bc804418e744008e12e23800140801ef70037f0801cd0c87800381c9da8003a08d1f0f000054800c08009ad36bf1c802422b56400140801db309d274805208001bb02e5d8801405dfa001ea53c964000808001f70aa884803c08100fd000a64802a0819fb1001570803a2c2be4004e08055c90008a0802a08002950b8164810e043ad0001e08002c5008c6481400800d8527be9c804602032800e402b1a004820826fdb0000a4803008001a3082d5c802a4dc70800ac08016b5000f9080420537b4000804088c0046080044957da108032080010d0183dc801606252000020804459000364801c,
  0x49f938006c08009d9034d40801224c9e400081d039c0010044b8c0014490d8c008208002090800251018b4101f4081fd4b00029881d2293934004e08015c5006dc8800e30ec5c007008017ff09b994800608278830000f0803e0c3e440012080003d080042715d1f1005a09b83400402cdb7c0062947ab800c008002570c57588018292748008e080032b0835a480bc0803edb007c54800a7d51a0001a0806c2901bf74804c0802d4300585c805008027770013c482e80803b710128fc80420f77600066029974003a080061704e660802a08000250b714480064b5ac0007ed2c27c002420a2c400b6080094f0c01f0820e080243d00636c800e0764d80186081018700019481180ffd2c0044080016f104564800a0679800068080154309337080040e46180002080001744daf480ae080ba170053d8802e08102ad0001a4803c08006cd5e958480300801d3501254c8056,
  0x803e1d00147080b40804eb5001b1882b80800a57242778813e08000a30800191016d7d001a08225730008f88006084ea7b000064800c080c8db001114800a0808a77001b90801405f4280024082ba690001c08052089ba1300003c8072bfde58010808121250001388074047740002408019cf001b0880780ed32800ae080141b002d94810c05a27c006e0801433003e68806c08000bf01b3a0801c05b1280126111d8c0074080c1bd000a9480180813a2d00179c803c090007f00005c81ae08003a1025410822201d004001815d764002002675c000a0808ddf0014b880084bf1a8006a03114c000e1aa35800760802a6d0215ac80620804c9300035880eac4d55400e8080003b147294800e08f3eed00003880ac0bb9e000c6078b4c005c08157e500143c80ee08008531380c083200800fa7008c80802a080061100607c80342c3c0400020b5e400060080048b3520008022080ebdf00026480d2,
  0x80b3e30009d0800a08000f128980c804a0800685352888802208030e504e204802a097cb0001208006f7033a8c803015e8d4000e3f6110006a0800e570ac5e4803608001b102c4f0801a080015100f6f480307d2b1c00780803275000f2c802a08006cd0023c8803a08a1e9700002480601bd38c0072031c20005c0686c800ac08002592b839081a60830a2700019c80040f31d4000208658d5000028800a08004c11e3ad4806208096d100c320841a080832d000b0c80ac0800d2d10fb6c815e0828489000398808408016a9002b10802408002334cbc088006199f6c0004080024101689c800c036b6400d20800cf12c73d88036098535f00000c804e080038b080055700e4f100501bd9f0009c0827bbd0001a880106d44d8003608001f300cf2480180800e0903723c8012258f78001802dd680014197c20005e0800f7f0010bc802a01f950013a0802659004d2480ee08270eb000240801a327b24020e,
  0x80817f0002c48050023fa4002e08020a1004b4880681651d8007808003777472d88048309b38003608678c10001ac802820af9c0048080013d02ee3c8036080c36700117080120803bd100315c801203d428002608001a501238c81501636c4070c08003fd00699c8006094fc930000188018080416500d6f8806e08010910764d4803408198f50008348018b88ccc00060800da35001188044080020b009680802e0800d550cfaa4802610a738002a08002390e605c8088081f11d0008ac801853a99c0024080004724bdb4800208612e5000058801c2385c0000808011470018508024080103f003508809a080259f0038dc80386620a4000a08002e309b9d0806208053b900c4c4803408000e501a9348012080e1f70002a0802a08013430051b4801208079570008b880320a2eb40084080031d01361c8054b4730c01080801e3d0097ac82b008073c1000294801808002f911cab48206b1ace8024a0800167080032900d92d0092,
  0x803d730005c4806807cf84020a080034700a8388118080062b03922880180a4748008408004ff005460801208007d300eeec80209a630c006408002bd00b5a480a208003d700b0708006081313b0001bc805a080013744e05080c2241124001c08015d70805d48008b7f4ac008273cc20002c3c2248001220a9a40012080d4f5004fc08034080011b08001c912d0690086062fa4038457f1e403f0080035f10a27c80100c2d240032080052f0183a0804c0b6ad8000e01c1b4000a664de8000e08014cb0687dc80ac08018df00bf1c801808009596dfc44802a085d3fd0001e0804808018430012f08006083a7a7000264802401ca4c003608012cd000cf0800c080128f20776880e6080058f080060d004ed501f20800059031e38806414a8400020080095f00fa00807808001f300d430806c6e91880016080010104d4548096080016107f260801e080827b0030fc8018280b3c00060800eb10036d8802a,
  0x82ecbd00050c800c08092bf0005b4802205778000380811ce9001a9080a8080260f000d40801e0811a4f0041fc80422d2500005408001af114758805e01d3c40014084e731000184805208000bf12375081280800b6f102e8080460ad214001808005d504f83c8038080b2d3005384821417384403f808001f301a97480d808003c70174ac80060a8980000a080bfad0004ec8084080422f00042c8074080041903d474800608047710015b080460800eb70066cc80180800a6f008ed4806e082a4ed00047880067a4104001237463801200813915000e38800a0800455007fbc803c01edd4001e080015d08001d301d6a1002042ae2000e8080001d203130800608055a9002bd48020b5a5dc001604159800720803aeb0019d480ce080135d00d83880600812f17002cd8807602bac4002408001f3036f0c805a0800bf5005610803649edbc003238b5e001b408008cb1100e88230047a0800a808001df08a668802e,
  0x88448035a080016130e1ac808402055400346de18c0036080158f00172880b008210590000f88010100002bbdfdf8803676164c00242be60c0030363054001a01baa0004e03d76c000cb1ab64005e0a473000240252a800ba09162c041008004bd0b368c80e4019dbc001661d460002c0a21b8001e080202d006f9480a8087ec7300005c8082048a6801a00804c55000368801008009e31418e8800803fbc800120801087089fe4800409cf3c00265df290002e0632dc00140801625010c54806a080045d004ae88036d9ab7400141d7e7400d608001017e3e58806608051490019bc8050080030503982c8130080188500ceac807202af78037805aca80018023f8800f80800cf71af8e8801cc6f480006c0fa7e800328eb164000c08008ef066bfc802a606cb8006a080dccf001fbc8014,
  0x8020b1000b5c80240b37f40022080018d02d4f8801e0816315000114802608011c30d84c080e443dca8003c080049d01220080b2081412f0023f4800c08002934048a4801e08001a33a5e5880440800f6715fc40800c079fb80070025188001e053a9c0008090179d00001480c603815002260808717002ed48086080074b0c891881de0803821005d8482760eff10001e08df15900003c80120803749010ad080380801edd004c608012080546d00ad7480be02d180002a0800527008154804423e74400340801e13000cb480540908ac70000248006334158001e08059170059048018080465d0085ec803208010bb00dad8807201fba400be42d8180020080099b0031488006ccfc040004082bf6700009c801408002410afa6c803008000c5bdff048210080035500e63c814408081190017e480780825081000ac480d208000c5077cc0802e457a0400181c57ec00181b30cc0042080210d000c008044,
  0xd94bc000a08012af000bd080023ef0bc00120800065080042d05f3690096080ba07000164805e0801d210a5e4080020e6aa400122cb1380016029c1c00080800761006434817a7e84e80190080060776ad18826a1af9f4011a08003d73f4bc080868dc29c00062312480030ce1988002e08312eb00005480260801d6305db2080ee08016eb04c6bc8032357be0005a16b7b40022241278007408030fb04d80080120830ddf00005c808427586c000c08128d7000134802a0621f80102080094300342480780812e2f0009bc806c08001676e8a5c808e0800ad944cb808024239ce8000601d16c0090080150b0089c480a402eb2c01ba080335b0358508062081116700164c80580800c0b059a24802c0801619003874803c080a7bf000484805e0800ceb061ef0802a0800301174c9c800e031a2000101b2c40006830a670021c0591980268248ad8004a,
  0x8001850ba7c8802c06de4000640c9498006c0800dab4a8da0800c08003771e94688006430f1400a27664e800501782980078089e249000028800a080007f0e946c802625d85800d6080026b080051700ff9d01a408003d717ca54800208198650001f080b208003fd0e988c8074055e9401d20982e0022208030d100201c8018564f24004a3fdef8007e0e047400901cfb2c002a643e58008e080017f01551c802002ae9c00540800ad9005cfc803487ad34003208000b501e84880760800371008064802c08000c546cf7c80fa082c43100006081c82ebb100050055450002484fdb800120801727002744800c080580300038c802208003051ebf288018080094d12e538801e04bf9c002001a1dc0018080c77f00022c8060048f5c00461cbb4000c208206e1000094805a08260d5000158800c090b09d000050803c08001f3080062b00732900360b08040054,
  0x803037000ec48026b1ee1000161496dc001405fdd4000a0800665031a88803668925c001e08023950b580080301cbd20001208000a30e8d64805c674f2400100811f390035f4805a08009d902e8908096ccf77401a6094598000a093ddb500003c832aba9e100020197b9000101dccd0006e0804a1d01b59c80a0080098504ee048018732d5c00081f69f40084d61a940052019f68008c08041bd01ce7080220c4d3402f408145d9001f8c80140da1140012540848001e02a3f4006408002bd005a6c801a0800b650c3560808808013491ea7708014080637f0039e880180df0a8005e081e3b900015c801208001370800a1300b749005008071590032c88016080413f003a2c807427853c00220fd4a005060802e0700171480d8080c6a100076481784b05dc01f80817b7f00018c800e0800a3d001c7880060801b6500245c800608d07d1000050801c,
  0x806011001b08808e080191b0c33b4806009fa77700000c82780b4d0c00640820d590000b480bc02f9ec001e080089b0104c0801e0654c4000a08b4a7f000030800e5fa23c000c09c56c003a051ca800080814dcd000fc8813e082ef7500010c81e6090cd001c832b360001c08004d5558ee8800629affc00380f27ec00400801fb5000e34805a082e1770000d8803c232e00001a08001e700b3ec803a0805713007308803c0803b9f050b20803c01c218001402d4c000661feba4000c1105dc00282df3e400c008013d91c30bc800e080489b008350804037f290004408000c5151328806c6586900004257748010a83506400f00801af3005dec822804e73c031e218278015608021dd0666d480840800f0d02eeec801c08026c304c4648020083224001008006f1ca404c806621c6900066c6e8a4005c08003a10041548088,
  0x62445c0066020eb0000608005950078b480260b0c680070539418000c08010a50b79008044031ee800340eaa500282041034028864964400ce01f0a000a00803d1f03a320804808005b3012b108002080179f00e5fc806a044dd8002002415800940bab1000321a5f940024080184d0080bc807c082297900006c802c19402c017a08051a30004608064135a38000c7f3080004401dc180028081f29b000258803e28bddc003c08079070007cc801c0220ec000807d0cc0108080011b1c90c480660802405029c90805e8f022c010a080015b4fe9408108c09d9000c408093ef001a588030080038f00c018804e0818a490006cc8066080040903f7e080c608433c10000b481b2b7661001180801b9d01b0c080620465ac0064cce7fc0008080eaeb003fd480162b0ff80008080bd8f0077388028082356f00043880c8,
  0x802da100333c806621d0e0003c08052eb005208804824f94800c60800b47001824800e0e14f00010b6fa30000e49940c0090053c6c00100802a83001314809214df70013e165bb403d054851400321a78f00018085e27f0000e0800ca9d0a800220a89aff00000c804e0808e250001988014080792b008e0080960da5c4005a08089450049a082920800511072ccc80327a66d8001c5a0a20003c0802b6f032aa88036024b7c000807afbc000462a42c00b46cfa7400120802ec1000c18802a0800a7f50a3cc804408000e5080019101118d01b0021cd40474086370300011c809c08048970018ec805e08206830000c0807208058a300e64c8054081f7bf00051c801a526100003408000ad03ee68800e6cdffc001008085a3010824800cb7a86c00b015367400a21135a0007c0801da7015d68806e146b9c002e0c6ed0002a,
  0x8013270086c480441c207400880808eab002874801208100510009a880025e183c00062c8af8001601e24c00d40800a85022fac804635eae801ee0826f410005a4807c080b0ed00162c8062080007f08005cb0416e101085bb050026808000130c33c080260d78cc0066080edf7002f08807008007cd0022c8807a08059750017a4801e080152b001fa8804c080023b0a7d0080d20357b4001e023be001400db2e000360bdb03700000480408702f40006082562d0002e88012080085f006f0c802a0452100008080370301eca0806019a7a000c408121cd0004f8801408041650028d08130089e500050080468b0148d0801808002ab008680804206165403a605dab00084ccdf3801340cc1400096080119b25d0748082080a5a900bc108132080214108289c807238f7a800140741e000701d6940005008003df08008f50043a100248e79480030081dc4b0000f88046,
  0x800a1313e9748012023638000c435910004208006b90061e480340de5f401fa0471b0047e0800377011a84805605e7780082081865900033c80060803605002d7880d408002d70093708160080214f035010800e1991a4000c0800a492b8af4803c0626ec00340f8b2c004208072cb003fd8803e08000ef02281c8034086e8c006e01fe08000a0803cc704d3ac8032080002508000f1060da1003c034b28003008001bb00ee48802208660cd00017480600800a810cf06c809e2a464800400e7ee8000808085db0006b8800408062db0135f0804e0835fad00008481020d2a5001b8108ce0025008000c508002b30b85c1008c0800ab52ce5f88006030fdc004c0813d810003248032082342b000160800408022e5001c08803c08aeac1000060805a080877f00183c80543d0a34009208003fd02222081720800071080052f02190d011008d153f00001480580800af1219b9480320805cbd001ca8802a09e5ac0028,
  0x88047f000024801e081a35d0000a880300805ffb00a93880360804be500336c80567bd8b0019008000e591fd7082b408043cf003c5881aa08005271058bc80d80801433000c8c801808000ad0aa1948052b107b0001e080006508001a50bbf45000c081c90100042c802a08008230ed528802cd16830008808000ad25ef0080722336ac00200800ae700332c80dc08ada40080032be4005a08000b5013b10c022578f1c0012080878f0143e8800e080021d0414ac802e0801003001770800e080624b000484800415e994003c100001d30588c803608a37800624b544c00ac0806187000b64872e0800eb10018b080400800dc90018f0807208005f301ce3c802c04d9440024080669b015c64800630ec00001e080010d080038b013ef500583073140042080442300105080060b5f8c00620805d6d004540802e08025cf00bfdc8066081808b000438804e0e84ac000c080075500378c80aa080021d1121f0805a08008230077748018,
  0x3d680014408006850428b88042080033b080044300b2d500023bcc50003c081ab4f000088802408078250011f08046d3cfa4001a080011b00d450805408001fd009e7880f68021fc005e464760000c0800089080017504ef4900f2080cc230012bc8286109d88021c08001cf03b3a081944b53c80030086a38001e08095f900229c800a080007f07ed388036082c9590008dc800e369400002a088941100008c8058259b0c01c20800ae73aed688090085602d00004880141970f0007818d3c000060802327008d5c802a080e1fd003520800a080033506d6148078081167d0008ac8014080af09001bbc802808007eb01890c804a08006a3159b5081a4840ba8015a66fc2401ca15e6c0002208007bb5521ec8012c59568008c0807cf70184c0804e080011b080026b05e0dd0004085217d000054807a0814b5b003788804e1e1ab4001608005110035a0801e08ea1b100005482366bc8a800180800dff07d3a880b2,
  0x81ff010000c080780802195012ff08048020dc00012030f54002a0def48001870a298007e0800067080025707ebf5003608091f100edf0804a087f5a900001c80ba5571880024080095900ef2080cc72cd28000603be64001c0a8024005a080096b00d830805008014e7000d90821a08009f500567c8026080094f003530806ab1750c046a13d618008808017ff1f47a8805c169340003a08021e900369c8002026758002a080a1110007c48004080875900e784802431245c0008d9e05c0016a84248007e33a914004a081b433000928801ec4fafc007608021a1000c908080080074b00253081d80800e9b1cd100810208007790d3c5c806e044a20000c099cf80066080beb500023c800a0809733001b4883060831c8700006c80320801813007a9880062ba164004e03cc50002e03e52c000608000f108002510166c900600804e05001e78806802d388004c,
  0x590080024093020002808002f520e71080180812eef0007e0807a085961100007c804c0808065002544811c16d0cc007e05ef6001ea081c4930006548188047b54031805e624001c0fbe5c00420801dd7007c5080186c80a0000608002e700af2c801408630b90000a4806a080220f08a678806808014cb00158880f402556000620808e690001f4802a589a4800b2080269b027a748126c53f580042080183700111c800c08037df04b09c801a6cdf7800480800295013c1880580816d17000be881820802beb001a3c806408003e552026c807409f8991000014805e05a858001e4c671c002c08386c005a08024af0201d0804808009c7002a808030080091d3296608016080155f04923c80c608007eb008148800203fb9c007006eacc012208186d90002c0816008000c11a9e808236452f5400cc1c969c0058080004708cdcc80d82346cc0086067eb00028,
  0x80003d04f05c812026df5400320805fcf0006688018080073701db48800a08003710d95b4808a01b9c0002608000c1150acc836446c5cc018803244c001c08037f3001c44804a08005ab005990801206b6d4003c01c354005e0801f0d04eca8803c08000491d8c80808a02d3b40168781ddc004e08038dd002d0080140800cc703d1088078080208909c1a880cc075470004c082ce8d000078804a0802479085db4806c080183b09dbf4804e080039707f490800c0802da9012e9880160800f9503083480240f31ec057c0d439400e6c4cea00006080dc85007e2c803c0804c93000424802a0804f070102b8801602913c00140807fb5006f8c800608008a5443108806408000677f67a0800e08045f503b65c8036af29f8002a8788cc001208010a30225e0807c133e7800300810d8000e054f7c0024074b9400a010a5a400080f8f54000a08256190006c0802c,
  0xd3214007885ce6400ea0808923003740809c08005175246d8802e1b093c000871c66c0064080609d0002dc807e080e8690046688006080028d038544801417f12c00407b97bc00720800c89826740804e526f5c00120852379000180801408007b5198d5880648693700036080107b1bfc6c802427cbdc000c080062b00272480320809e5f00136081980801a890015b0808e08448690004ec829c08009350020d4818c08004b100d02480280821d7900054c8036c6a6680014080074503f92080540ce3a800280800025080077308a19900203c5888000a7e9f2400301482e4002a33b8e00038080063d004ab0803419ea98007e08141290019d480a208092710081d88014026660002a09949c000a0809c67009eb8804e026a0c006e0802ac50058c08046080cd3100092480140800d3f00472c8004081ebf500024c8036080058f7325e88066080002b08001d30da035003c0803aa9003da4800c,
  0xa9ebad00000880426e178400160801aad067698803208065fb001ccc800a72bc700080025210001e01d254001838365c005a071770002e0800823080085f001b6d002a4bdb0005340734580294080079d00c0f080306691b000320802eeb0009f4807e4834d0000662291c0024080240b0079f480280b519400080581cc00245e56c400040d842c005a06e268005c0801c0901004080180a38b0003009501e10000108058385e00001251774c00200800bcf09b2e4800c1dfa8c003a08001fd012570804408012b5184ee8805e0504b4003007b2dc00500a72c4002a20b82800125da994002808003a108004d5004165002c1e6a3c00180812347001f64800a07f8180002087e9c00fc3886c401ec080cd15008d3481a408561950000c4824008051b902a0bc805208002b308003fb007ea900560801fb50276f4803c,
  0x80006d08eb88800629b04c00400803ba5000f6c8116086172d00005080460846205000294802a026fd000020800dcd488ca480ee082af4d000150805a08001f36227348032080067f009db8806c080109d00244082020f1d64011c29aba4001e0d80880004053c40008c01dba8006455d8200210080000d4ac0408020079880002a0801d2300345480360852e0b000040800a0b910c001408007518b8cbc807c0a6b70300000c80420311e800020847f110003d48022080364d00dbc0803c1b7c380072080091d1a154c80f2080003d08001e70be78100040800cf700aba882600800ceb006cf883400801a21067d888014080d4c50003d08022b390dc000208053fb0006b880284d0d78002c9efc60000a057cb40050080247f000bd48030083a9c9000374801001ade400140ed61c0034649ac4008a0808477002da88068264518006a24bc34003e08048cd0057088018,
  0x810c870052c8808c41b2b00016758eec006e032de8001e080065543010c81ae09a29000cc0822471000108826a45adf4028aac0db0000c0b1ae80036080380500127c803c0800a1f052c5480160800f950a4178802c080047f9287b08022080083f07302c803c3956c40006da2038003c04fad000180800a855968e080200800c9190b6e080a8080013301249080360803d7b00403c81f20803d1b05f14081560971cc0106080119b0967c88012081610b0009b4800608001010347b88024d11630004408016d90260f8806c3390500124073248002a033aec009c0803b45000f3c801e08004b10113a0802c081d8430000b8823a0c49d6500000481540802fab001b24800e1f70f0000c08036cd003598801e080070914e54c801234742800d60914c49000024806c182d9c003c04025400fc080214f002e74809247b0000010051d20004208012b501faf4825a,
  0x76e2c0001208009a9011e34804e7f14800018080205f00e1d08040a1c4f000a425aab8001c0ea3300020054c10006c08020a10c9dd8801e023974004e86cf200046055f5c0038085ea4001008067ab0016bc802003edac000c0803a6705cc54800608c960000a080099b00288c804e10b6f000cc08009eb03634880328b76b4003c08005d1203f54806c04d224023e023418010e06bc640398273f3400300800851004c94809ccef6ec00220225c000380803a03057dd08052549f84003001d85c00200807d0900085c802a0802b7b000da8808a01c69c007008006650046bc800608e758003208d5740016080075700e9e8808a080141b0a7cac8042080014b00d230808a4d994c0002028a98007c03510000ec04f3e8005408016a9000e808048081dcf3000410801607d634007e,
  0x9226fb000018805a080277701cca4804805b47c007201c560001e0800c5b008d848036080035b03bfb880200800a97003088837e09ca4c011e0800a310f108080b00810b79000fa0800a0800cf733921c806601df40000c03544800900818bdd0025388018080a49b00031880de0ddf4c002672a7f0013846a5600030083f4550001008066080091d01ebfc806469dc740012208c38006c0750300008080026b0252a0802a0868f1b0001cc8036080010f00dae0800a0800a1f19d40c80126710580030965f2800680801349004258800a42ed5400c6080051b24a90880b60805293005e64809c0fc29c005e4c7ce8035a08016cf001f8c802a0800eb10903f08008086120005808031a900f2d080d20304bc002c630b0c02acc9416c002865b1dc0006201b40004e06189c0060080900d003414805408032cf01b78c80060c1e900038,
  0x8001250252588052168b04002a080010f049ce0805a08015370557648062080b66f005f78814e08000fb0e7bac80240851e75000294805c08018eb10bd9c808adb53f8000a08262c001e023e380002081b1c30003a4807808008591d0a5c804c0517ec004208117910001c8802c26c9800046080004f3294cc81460277a8005a08213e300056c800608004a908006a3002fa9002808003b316717880aa0800df30068ec805e024708002c365810008808001cdd267e0809624f9fc00f60800bcf0131288206da7f5c01ae08add73000060809219b8bc007e08023290283c0801816b0100004033048000c0800065080013d04d851009608453d900003c803286bbe0014a024af4020a093d88002e080cca700197480140d9dec00361f2ec8006408000fb02a6008006080521f00f2dc801808043e1000984803002900400140471bc01624da56800360808c1d009f5c8022,
  0x7e82401ea08001750946b08174080038b00553880de08009f506d674814a020cb801ac2edf80004c117018000c080010d0185108018082d6fb000ba0801e779f9400260808edb001408802408010210553f0800c0801b410665f880583dbdf8006e080090500b9cc803403672c001489e414001601afd0003830b300004803fa70008a0809c350012ec8006080029325fc708046082daf700009c80e0091fd0700002c80de13e63800b212d86c006608016db23ea8881a40801619060db0814c08003a93b09a883780800acf0a4a8880cc0e2ed0000a01b3e4008c0804dd7000464801c080aef500bf1c802406a88400060800ffd555678804a079e44001e0819acf001858805208030cb01505481261999f80026b10b2c0084080c019001304803c022c3c0022080357d003f18802c0806cc7003a3080a662f31c0086777b4800ee37b84c0422,
  0x4a68d80010080093504e70882ba0801f0f005a1c805808033c1002c4c802a080015d78228080d8021bd0000e082db3500009480600802113014b64800a0800043080022d1b97e1000c085638003004b85800500800ac1069ce8802808004250041888006086e43500015c80500800e952bfc0c829e0803d7b02f13080ec0806ac101b78880640800fe904eb10801e05b914000e080059f02c338801c080591700ca2080626c0a340054080327b000efc80760800f6b0157c8829608003f5031dec82e2045ae8004c080035f08003b900fd810024298ab80024080006d08000c7070cb1002a49d3ac000207133800122c6a7c001608021c104b2e880440f3a40001239fddc008208016e100cbe8803210002930d0534801c080d16b005cdc8048080081515561c801e08078e500195080c208299e9000b5c803c080d8fb0028048018081678900049480ba0800ce305bc10809a03da94005a0801ce1001398805a083934006e6b3f08011a,
  0x8eba80014080addb002150800409862b300001880200800df3004828800a189564003208058f10004d0802e080011b080015d03b13d0032d6ce5000280800e21006360803008001d35c568080020800565003f34801e080678100104080b20800851019c14807405278c004c08026b30006cc802045353c00c60800c41717d70828008000a3db4e3080c80800a6f00190083ea02dcd4001608003ad515d00800801db90002808000ef0313e081160800233080025700f5b50048cd9384001008339a90000548096083ad470004c8807a082c6dd00097480120818bf300158080400d5900000261b80c000a03e8f80054080189d011ac0800c08000b302c17880206c6548002a3487ac00100b7cb400200802d89000fec808e3427380008080240508cdf88052105a44006c080029501a064801e080026501e090823009a8b001b60a049c00820800089022380806c04270800b00800eb900e4288018,
  0xa3f8f80024113ea0001211023400120346e8000a451bcc000e035128004e05a7dc0042083fc83000038806404ef00012208008152dfa3480a20d9c8806c6080a03f00122c803a0800923003dc8807810003590048d8800c129f90001e94f8fc003c087639300008480182f4ad400900b56a4001a080181d005468800c246260002a0801bd71d6084803c198c0400460823a6500019880140800e090072e0804e06e9ec0028080d92500030c803c032064003c4c8e34006c08021fb0cfb1c802a08009a90126d88044081997b000dd0800608007c300dd6c804008000ad1a06648006080422900208880140a148e5000010802e080095f211efc8026028f88000a080cc9b00237c800e06e22800be08003771a68d480301201ec003608001191407908422082eb6b00005c806408006fd07d64c850602d0b8001e080d50b000a1c807806fa34000a,
  0x8018a70070e88090080a723003088824008002e300f8f8813640000036d6ecc8038080249b0009dc80300800c2f013834801201db78003c222a90005808086d700402080240800fa100109880420806fb50164048002400e10002e168f24000c081b0dd00021c800808003a100f0ac804608016bd0e9d00800e0801d530059e480120801ea10170c080160801253005214803808024430d6e9480541dc58400b2085da55000168832a0581c405220800295145f80802c324bf80018224338001034a47800b40800ae506ab90800e59b16c00460800251076e7880380800029080035f25a429401008037d50007c88018080d5970001088024035f40004a49d074003c86a17c000c080d5fb00058c801e080020b018560801e9f8134001c65a804005408810670000e480020d5ec0001808004cf00413080367210cc00062d5768001e080150500f2a4802409bbac002845099c000e,
  0x37437c05820833c0b0002a0806808018eb0a9f90800c080005305b6a8803008022e10d5dd8809a5529fc001402d214006c45770c005808105bb0008c4801a0f6dc0006c057e98001006ead8002c080257307e230803a080074b12a1c480a40800f9500214c8030297ab400e8080793f00ef7c8012080003b046860801e08000e901a04c80d208004b1007680800223f504005e0804f07023ac080aa085258300020c80ca080010f0c6c78835619255400dc1a3c1c01bc0800af3001f44810e080042d01416080140800b5d0105e8809c08001014649808060080acd90062c08070104ee00008033ef0000c171428000a084a75300024c804456a78400e83593ac001208e13b5000078802a081ed1500015c80383845bc0084608d9400040927e40044082607d00009480d808072c0334080247906a1f4818802a04400220bc6a00024080010700ddb88008,
  0xc8c364003008018d913d78480242220e400560cbf20001c09a6969000018803208f81c700001c801e5b188800245800002b16a28c13001f620022808002ab17e71080cc09527b300001880120a8122700000c803c08941270000fc801a0bcac800361dd46c005a9ff758000c0800595003950801c048258008a1ee664001407ea7c005205d49800a2080963d00609c80b0080020b17483c811a08039bb00394080a80834fed00005081da08007e100a4a480960800503005c508108080760300088081fe08005d10ca30c807c6e17bc0038080136d02801c800a061308002c04e1f00046081b48700063c802a0865837000150806e080003b080008b1e77cd002ec2c1a8001208006f70044f4805401c02c00207a5fcc003a0808cf3005fe88014052cf0000a0800449004b24803c0ce604006c08004bd00a26c80a80801697062c94806008021e502d78c801e0821547000540810e,
  0x6ed2c007608009e30176e880321dbd8c0048daf7c40040080006d08006a1021b1d003c0868ce3000114802a08006f76c3018802a314d6c001a0e2280013808013490113f0804e080b9630029e4808e0801af3000bb8800208060110006d480a80806449000884807c080539500054c807e0818b590011d0812208003d74220fc842608216f5000080825608043bd0023dc806608012fd001e48800808ecfcb000028801608011631b879c8014046a0c00100809665000aec8006190c68005608009a901651c8058080030500665480380812cbf0008b4800a0538c8001808001d300e6b8805c08059db0023f0800c01f738005208dfde10000548018080010f05430c808608c34eb000088809605325401b4080160f1c9014810a02cd50006001d650000a1fe654004a1456e80072084e96d00038c80100804a1d00057c800608015830ff3488014080012508001cd0307f100ac080812f0004c881f4024470016608057af002d3c8078,
  0x4ed80003e5768cc000a080374503c0f08012080025f08007e10090e5002a0800f7f02230880121a367c01081d7e3402880800095080071f02e20d0066122da803a808018ad0072488002080184d11addc80220800b8d51cc90801a088196d00010480781b76b4005a0800fd3001ce8800a033cfc007a05585000a20fb32c0058080275f000f6c80060801aa7139fb0808608040f9000c5c8064080193300141c8098022dec00360800c2500298080be0845bdd00018c80320319a0004c08003df14acd8802408006bb2e7340800c080348b07480882360472f400241847cc04b60803bf500057880280801e89071e0880324381f4001cc8eb840060a375ec00f6048d50000843aaa0004204cc4c002e08004692fee00800c08001df04b9a880420804ce100039c802a08000594722f080200358f0007008019b500b7f080240214f8003c0edf3000120809e3300086480ec,
  0x4113400160800133a9bb108074080bf87000488804065f3580092036d6c02763286d8016602d5f400aa0800301124388807e085988100019c83c408021c1000c5480140839f1f00007c80040804e0501554c8030080015d02f7248012080384b03ff60806687a35c001808025b10570b4800e0252f8000c3263b00018024d4000100800095080099b0187e1000e08003f10499548010042234001208000a312414080688447f00058080002f0954c0808410ec180476061aa4000608005931d68c080127d2d6c00f00a94b400060800425081ef0804008067df00129080780862a910000c08024080005908000a31e2a1900f091e0a8025408000c108000f13f24b1003a1953e4001a0810a83000638804c30ec100018042d80002c08558e5000038802a20b99400120801c4f0057708010080855d0001b0804e0800641002d9c800c0800089072f3c805428b5c400240d4b740036,
  0x8088610030cc81b8080ec5100491c8022080165500f060821e04b90404841b2844006808018ad01286c80100807cd5000b7c804ab8dac800420801499012494809a0801051001260809207529c00400518f4000608037f1000a50801411b9a8002204f8fc001425414c001e0873edf000020803a08078790005948048b089bc001a080052710aab8802810c1880086021274005893393c0026080023308003f1007491008a12534400e2715848029c06b540036c0220a8019e0800a81012cf4801c080698300855c80500800097080011b247d2d001c080002b08003550de145400c0800c0b432aec800c08275230004bc80120806713000348805a1d2464000e080179b003cb880600801145001ec880702b768800240801b73008af0802a0802e9d0029f48054081d33b00122480240a1d9c003608006df004fe0800802c2f0002a1f4a940004080142101c92c80180a167fd00000c8014,
  0x8015910020ac804421cfec000a0222d8005008138c7000c68800a0800355009174804e0801afb0039a880080803d7b01f0588028b30ec8002c18b2c0000a080f31900156c801208001df044b38800c0800d03307b30802008001850182f0800408008c31727b880060fb19c00ba219a0800b602265401b6080295d002cb080341d746800320803d1b003e14800a0623d0003008000c1034ad080540802b7b046b78803c080434f01683080420ca47c0002080089f0046a880fc086030005e080127d0092c4843a080001709e0c0808e53a84c004e08001f707c6c8805c0b3a70003008003013a77d0802202b4c4000e0800151012a908024080033b3396888004080316100984080740800407007318802808a34450000d88024080014b325140800214b474002407901c0022049b9000120805efd0007bc800818a6ac01e60800c0b07aa70802812a92000260ae3a40100,
  0x80095f02300480300800de72b7784801e0803bad02602880200801df9008888804cb40ff00008c082c000340671880066068a3c002037df1400120b420a3000008804e080048b10a0cc801c080127308496c805a107b2000560812649000b8c80120803761000b5081d408029650511588028147198002a25dfc4002a115d70002c0861cc300008880640802fa502061080540804429000be880b498da80009c08ed5bd000018800c08001670d6a108176091c20f00002c8406080023b6e37d8804208002b3376fa480020370900042080145903824c8004054384004808089510024e4803c4b3e64000838fccc001005a354000e0801d09003eb0802e080096b0033b4805a0809ea1008c408042470364006e080514901a62080782e7b3002b808e30000180800cc72440d0802e025044001208001d306d110804808009ef00a140807a08003ad02f8fc802e08029d700b3708006,
  0x820ac8004e2bb02c008e0801459058e3081ec08006d3133bd88048032778002c080249b00533080ca0800a8107e75c805c0805cbf000ae481ec0e78bc006c080092f00286c803c162b0c00240800cf770094c80de0bc6d8010208006fb0332bc801e67a338007c17c5e000d2080050b04c344801e08009250a2240807e0800a1f001f5c80900800d7901e11480ba080076100459080d46e9998006c52ae100028564a20000208279d700024480121a57f800d608154d500015c804214e6380048080103f001248805008035a10007a88154021cf0002a080539902cf7c8002294308002e07eedc000808000a707139c8034080575f000b7c814c080c07f00030480467b7fe000a27b4a4c01ac08008710cbd1c817408025f700da9c807c22682400680800f5b2576cc806a0800db70eab4080e6080c7c100087482460e2a680040080546b000a98808a01c8b40048,
  0x49240019608010253810e4800208030bf0011f0800a10a6dc000208653d50000e880e4473890007e08005d50378dc80640802b97000dec81fa080283f00144880120b87ee3000004800608292b7000338803c080047f02ab50801801ec20006a08223c000203b1c80012089d34000c08058a3007594805408022e104735c8058080062f2da49480c6080040fab6288806643386c001208000830993188036080015d08bc5c8162036fa8003c082d5dd0000908258080d27900042082780626b0004008002d70ad01080720802cad00465c80361ae0200002228b5400420800251031628803c08000250704e08028a7ad50000c08042e3000e28805608005112f46ac8084787724008414e3b4008e080689900fea0806e2d217c004e1493c8000c7851b0004c0804e35010c98803c59ed40001e080065b03ee2c808c14efc40046080195100e2e0805c0800d810011988030,
  0x8005a70079188066687e54000a4024f803c80b2e08001c02ec80002a03ff0c005c08393530000ac803009243e500001480640c27cc004a30c008003c0801a051b28c0810e0ae26c006408012710829148030b3e3bc00080801591032f3c806c0800e3b05b02480ac083e15b00021c806206f088007008628df00007881d408017d501af10803608001a300a74c80ce0809faf00044880280bd528007808166e10004c883d804624800080f61580054085688b0002c0806a0800083080025104ffed001808002ef02967c804a1f319800c008007cf35cfc8801803bff8001c33ce4000bc0808215005de8803c0800409030bb0803c0808a85007af8801e0957cdb000014804608238450000f080c85151800048157790002408017f30066b8803c0262100054021f68006008011f50e67e8804c0810f33002250801a0fa654001e021d40004e080fd550023fc8132,
  0xba009c00060801b590018d880c208004eb02f21c813e5b52f8007003820800066d82c400084af8540096024e80001e08000493a7bb4801008063f5005e44800603d4280048080518f011598806c080a52900087080960d08cc000c0820bc1000d1480560800fd30b51c0805a26e5a400280809c23008694803c080d559007c5c8434159a0400e259116800980346b802c40308e000189330b0003c04cd18000608000df1c83ec8016080017b22f980800603e3c4003e0887f11000028801c081c2010006c0801e0803eef00dbfc803e08000675fba188046080014b6e5adc8032ced8a800c00801b9d015728800a0959a1b000024802419c494000c032ba400140938ac300001480402f7414004e06e8e000d8085b4110000308078292140002a914574041a08001e7094f9880780800dab0440e8802666ca5400040800469134d6c8026,
  0x1ce9f0005a080061f22290c802408001c10fd9bc801855eedc002615cb98001e08005e7440ecc801c01b24c005a080042d079b3080660802d430365dc801403e30c001608000c1080024115a6b1002c080729501499880280804fff00184880ce08072b3000f048090087f21100001c800403ccb4002a08449c9000330807e080041b00b43c802a0800805025e0080f0080013914fe2080e60825c91000124812c0bb3940408604214002208033eb014478806008013670135a8803008896d100013880622a0e2c0012080061f009220802205871c002408020c5009a8c803616264800b0080017f09ec4880340a302000080837ed90000b080104ed83000e42c8308006013dd48000e095616f00001c800608001df025c00804c01b978000e08030fb052a9c800c183bd4001c01bb7c00b00565ac02040800251080059f01488501c008208850007ec826601f6e8003c080b309000fb0808e,
  0x2b87800360d6cd4000e080011b0d4090806a2020a4004212028800860809995008404803c087d59f00018482fe080018d080020900b9b900d2080013d100bcc8054080110b01a10c800c08005d5005b2c802002a53c008808c0f4006e1b8a98004008023c501e04880d8d88ef800320800a8501630c801664cc380054723240007e45cdec002a044c70006208000e508001cd01339500120804751001868802aa1a0f4009a08085a3000600803608ffc4002a080001f080033b07b0c101227db52c0012148c48000c08013bb02b0c08082080443f000a8c805c08007e19d750c80960800a9901f258802e029ea40002080548001c080139304fa40801a080d26500131c801006c69c0008081a147000464800608128dd000a90803c0806227005e28807c0818f730007e0800e06335c06480802eeb010d7482520800cb95dded08018080039700dba080421fec3400182b8ebc002e,
  0x80c101001e5c821c0806f1f01aaec821004263400120801a23000e6080340800d87145ae8801e08042230105b48024080006508002ef02979d00060a7748000e0b2db400061f9940005ece850c00ba081e35900117080420800f310016bc803e032950005808005f3012a20803c080521f0029b880660873e91000024807e08048b9000360802c0673d8002e0816a090002ac80020802e57000898802808001b7354288800c080006108000df054a81004401ac48014208000e90646bc801e0817929002028806c3d39200014080134f0b75988004080312d01cd10800691c4f4000c0d24a4005ab12d18002a1373ac0042080096b00ac8080668e3f7401ca080153701a720821409976ef0000188002080077900509c8042080335f01b490805806174000184fd910019a0acedc001e08028d5000ca0801c087b7df000078806eae1f3c006608000e903e0c080fa08003fb135b3480f2080abdd008ac88028,
  0xc9f0990000048064080044f00c924801e063a680050083468010e101f5c012008039dd0081bc802a497048004c01fd1000f80838f89000100807e080a1c5003c1c8010081050500083480140426bc005204ae38006c08005a70a8fc080480801b6500c93080d40807d8f016c7880100390a800322a326c007c1a5e9c007e2193f00110040c1001b4134a78031a01afd4022646b708004e0800e1d075d1480aa08002b3020ff88012c5adac0034bc3e8c00260800c771cba408006080b8850099f4805a08002772a6a00801e529eac001e0803e770003b8805408098b90009a08060be526000100801faf0ec4008012038d6c001808000251c85c4804208013eb27310880420953dc001408059b301012c8072152338012408020890200d08020080472f000350818c0800679017ac8802208059ff004554802a088577b00006081d6864e14012c,
  0xa629402260800bfb01888880148cea00006c08024190d8ce8801808029690251d880240800d87066df0808208002810104dc80e409587e900000c803208ac66f000080801005bb60005a080017502ba648018080b0410003e48072080189b07d1a8810208016bd0752c4802059c7f400b40baddc00280cb52c003e08009f50095e0810008003774abaa080901b240000b00801e01066760816c0346f802e20e2d640056259ca800240314f00004080001d08000530fd1b9004a0800d1f0258a480060865e8005e080046300b214800c02e17c006c089d28b000054808c24e9e4015008013070016dc80340875cb300003c800e08003b9153f80806c08066c5004fb880581dcbf80162080050302aa2c801493b63c011ec4b5d0000c2088d800920803c170140848042162110024c0550b8015c08002c50053c0805408636c1000098801085cc08000c02c4600002,
  0x800aab00dbc880a00800c6d212ec880a80804bf7000a088056159824031608003550533a08084cd2dc8009e08007b501e5ec801e7360a00036082088d00029c801c02a33c000c0800067039b04c014080083300a6c4802a0c2dc800a60f75e4002a13d59803f202ce94004e080006103a2c8803c080070958d630808408007c9003668800a0bf934006608005f3034ea8801208029d70665ac804208000a35d3600802c0ad82bb00000880848d8e6000280fa0b001140801b470253c8804408f752500002080420800527009f1c805a356198004c081cd1b0000f080a2577ddc00c60807993006900800e08005290cea4c800a0823987000450806c01fdb80020039b68002e080feb3002c4c803c080b32d00b5a48014901604004e06d2a00096078944003c08013c32f26c4841a0801e130012f880160801ec1000bf4800293e0a800461cfd340012055578007a,
  0x800655077288802208276fb000aec804e030b88003249d7ac004608a7773000078800208007eb002c14802e04a8c8000c0457e00090b8fa40001208309550006fc80fc08048ef02a6b4803c08001bb0a434c804a0677680016080912700099c8002605c38004808032e90006e88004087547b000030803208005e701619c814e08000f1080017b1b237102a808006fd006080801c0800e2f009fd880f20a72e4001e085808009c0803b1b0047508004167e680044869f2000460800409003bc480480802513036dec8044019ec4003c0642bc01081c825402ca175ba000461563fc002408001b704b7ec803807923400760804a8100171080de01b42c00a80802db3002a248254080130d002f9c800627d990002808000c106d1a0800cc90d9800787bda88009e08003ad003df4802a1a5948001c52d1900014084db010002f88012a89c7c007e,
  0x7d49ac005a080eb85001838802a80f59c00b23d2de0024c033078000e081d0030001ac86240801337001064800a7c7af00056080cfa90008d4800a080118d006270802608024cb0018448046080026b051678808c2d81a0001e02944400063fa828001052b7c80018080095f01cfc8803801bff8004e02dcc400040804045029b14800cb513f40006064d7000480800409022a408032a90f940042c1920800460801a8700d8fc8006080080f0240c080120eace400c8080027702b7a4806c0857ef500017c801c08180ef0004a480140b8cdcb0000048040163734000c14838c000e08000bf080031d0736a10084080085134faa8800463f870003c05fa4801046a6eb0071208014450d8a8c808a080ef4d003a68804208014b70604a48002080cb9f00041080a2082c97d000074802a0801ad5001d688018080064701a5e8805e08036350808d480322312d80060,
  0x50550c010e019a880006084282100006c806608006078fd72080da08003350743b4803c0805a2f001a7480e80800ce31e9aec808008019db01387c816c0800f5b002ba480c806f9ac0166080080500771080c80800e710551e0800c08003c7019558801c08000430654f080360411fc005608000c518dc88807c82c500017c080020b08002e703e3f900368191ac000c42d6b40058080103f43b9cc807402219c0088080047f008ebc801408002411394e4800408004094d721c807408003f1220ed48022107b8000300acf2000bc080008b03789880b808002bd02a8588116080035b08004cd011175005a08008f9008ff882a4080273704eff0810a29de6c0148b3826c014628ce20009a082579b0000e4800808022e50e2edc80160800aed07257080020800d8d005614802e0a9fb0005c08005c9002e488010080026503af08801a0ba1117000004802e093378000e0379cc001008012d10148d4802c080010d0193f48024,
  0x800737005c588018089fe8f000048809c080003b7a61608014100002919a70880124f381c00342bd8ec003c08001a302090480660843b7d0000a88030080166f014028803601b2340014ccb0bc000a08008f9040e60803001f440003e08061b5022d8c80060800e27005de8801e02fc74001e754540000c0802291003968806a0800ddb002f4c80860805d95006238805a082c0110002ec806001bbb4007808011ef012a5481620802113034a20820e14dcfc014c08000970de0bc8016079bc000bc56e70800b401e0a0011a08003a100cc6480dc080201d000abc806e437a08003a1a0bbc00de0743280026080033d03ebfc800a05c8c8001408000e5159820821404c758002a08018f52208fc804a08009e3328ab080100805dc10025b080263145e400580800dc902a51c800203bd50002e0854340018080050b2037cc803e079c5800e40370600226,
  0x80004908000972e3711000e08016ed004a6c800a0805e7300f2a0803808004490080908006035bac004614b848016e08000430800083ac3f150026117f70001608012cd01773c801e0800a7b0ef808801408ac7710000a0808206ffcc003c08077b90114cc800e14c9c8003c0807d03003eb080100802627069c30801e1069a400363fcaf800b401f62003440802b990016a880d0080254b01e0d8839e08079cd00030480ee080038b0101a080d2080089b16659c801a08059ed01e4a88018a4c7f8001e08003f102486c800a080007f080022305fb990074182620002e080034706047480120801a3f080a6080020801ae31026a480461c9e30003c08318f7000948800808076f10006f8806402010000020801795001bac803c08038e301ddf4800608496af0001b8803a08016af03a35c80720470a000300804963007bc0811630aedc004201ab70014e08092ad00296481e20284b00370089165b0000f081920246240012,
  0xbe7c0001e08101bf003c7c8036666c880004a54e900042100009578b0ac800c0de15c00140800c2f008854801e076930006c080a03300018880e20801efd00e91c80cc0802fdd0230ac800e57d7c0003008004cd007120805203653400de037080034201c17c016a0909fb5000028801e0528dc00280824a3300012c800c080810d004914807a0800e4b01c6f0803c0803e290274188012080480b00278c800603af28004823dbd8005a0958dd3000014803402ec14003208032a704188880641567500014081447f0005a8801c42aef000da25bbcc01080800bb70132148034080044302d6b4803208008e90069e0801c08250810000a880a808010a3516738802611945c00225a6b28003281343c010c087bc9500012c8054080275f0011f4842e09e0a800c6080064904650480280802aeb000fe48120a7e3ec00aa0803235001b588168032c08001c,
  0x2a7d400060037f80000208031ff0008d48048081a80d000fa480c6080332502b6608058080004f10a73081aa080230912b37c800e06c740001610ba44000e0ae578007808064090008f8800608026dd044b9c80180801ab902203c801e080bcf30002f080880800b5d144d808026a78714001608000590357788030060078003808042c5011f188006057a94002a0808ee7005ff88120080403f0004d883c003351800ea06ff74007c132804000c08e0d3b00003c800e16347800a84e69b8000a0800b29152ff4805a0ffc0000060ac4dc000c0800cb900c8dc802a08003cb030108802001a6c800240f7300005e0d74b40068acee2402da69174000ea1305b400420805eaf0041e8800206c7dc001c3d743c002c08004cf37787c802e760a2800480800481007c388096601b8402be0800c6d0d4ac081ec965b980014,
  0x7e2f40030b2233c001a0800dff036ce88028061de80036350cc4001e218100006e08a5e4d00001c801c081e3b50001a4802a08004bd0301c8802008002a50c0958801007ff08001408005d16277d080e401ab2800184856f8002408075910151908006080023300dc7c806a0197d0000e080c541001a8c802496ffdc002a080026b0077a8804c080016f1e4da0800609c12c0036099e88007e08012790a110c81e605a9600260071ba00460080026b019560805a1744ec005a86eba8007e09ff00f00000c801475ba8c001208dc60d000010800c576a78001813d258007008022ed005898803e249bd400122b964800180235d800941b7c50007a18b09c0090080228500182c802a08000f10800313028439005808005570062b8809c6189c0007870f3b0061eb1f954000808015c10236bc80040ceba4001e,
  0x801d5d0125b8817c081de1f0001d0802408009490054e880541c120000240809815004c488022080082102f04c803eb20fe8007208a697900002c800a0800481051c008080031900003a2db07c003608013bb005b20806c521088001e08006f12123dc800c0880b13000054803805e4d4000a0802135000870802a0802a2f037f448006146d300056039424004016b15c0182053c60057408000df08005510120490036,
]

theorem S0 : RSFrame.seg 52065362000000 52065362997496 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110005105001151515541144405155100145155155155515145544455145545144555145155555445551454145555545555551555555145555115145555555155455155155555555555554515545555555555555555554555555555555555555555555555514555555555555555555555555555555555555515555555555555555155555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555155515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555545515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065361991808 0x0 D0 8011 = true := by decide +kernel

theorem F : RSFrame.finOK 52065362000000 52065363000000 52065362997496 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404114110005105001151515541144405155100145155155155515145544455145545144555145155555445551454145555545555551555555145555115145555555155455155155555555555554515545555555555555555554555555555555555555555555555514555555555555555555555555555555555555515555555555555555155555555555555555555555555555555554555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555155515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555545515555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065362 * 1000000 ≤ n → n < 52065363 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065362000000 52065361991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065362 <= b) (hhi : b < 52065363) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065362 52065363 RSData.cov b hb hlo hhi
