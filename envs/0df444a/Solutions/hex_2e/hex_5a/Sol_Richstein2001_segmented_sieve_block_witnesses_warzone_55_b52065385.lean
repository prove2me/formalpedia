-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_55_b52065385
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:02:08.06283+00:00
-- url     : https://prove2.me/submissions/9628e87e-69e9-427e-93ee-010e4b6b96e9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065385. Every even n in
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
  0x800dd30fabe4802c033a9c005a0807f33001940801e080250100371c802407c234002a032bb8001c0821ca3000750801a8ef39c002407664c004801afec00280805633016f5c803e08004eb07f7088024020e90005206a1f400060cf5a000c00804be50014a0804a08053e9001a848010080136d2ef7348072080bf4d00808880180805363030d38802c699ac000c0081c80b0001c080ea1bc82c07206777ac01020800bc30175488084080276d03afa0801008007db01c38080560800815008c6c801c057d2c001a08f9cf50000388034080130d038400803008052c3000420803c080a2c50008b880360805f330026f48014080ecf3000254801c080844100111c801e08003974a1960801e0800959208cbc811016921c0024024c1c00660830a4f0000508040161df0005401b9d800140df960000a08015050019ec8014d808a4000a0800515026730802003df90162c,
  0x823f3500007c80240f449c002e080012507062080120247a400b00e4e5400546ce1bc003c083c6cd0000ac8016025e9000aeb98f4400320803dc1001010807202b5bc0048081c2c700071c807c21345c0218080a2f70001f4841a0800eef010040819209542c003a047928008a0800dcd04fe3c805a080e6cb001b60800e01d314000a08000e3028710806640ef9c0006080004766c678800847e6d800421480cc00760806db1019e78800c080289702b2c0806c080a1a5002568803c08002570060f08042080048b13956c801801c6d400b6093e2c9000010802e42b1fc001e0835bed000618806e081a6390002bc80ea034f18000408008239c0600801a0276040030570014008408066610019f480240801c13000eec805e02736000aaa3850c07f68e6da000f61a91e40014080063d050b948022027eb80012139fd4006c,
  0x8405e900032c804c025a040036d0b31801980805243002c88800c0f29700056080e1590001248018192b74006a01e480000e080b3a500022c806c08010510151e48096080051702486080040809fc7000468803201c4b4003c131594004c0e2cd4007a7fd35000a6080756b0058bc817c081450300065c81e40800035658e548026033ba8002a082043d00016480102521a400e60800e9b11d00881360800047080023b0d3a350068b54e64006a151b18005c08000e901e7d08064080062f02956881e8080bc8f0002d880340803a8700e79080fc08002830288188146080465d00086c800608001072917008022abf5ac00200801aff07376c803a0801b7f02cc588002081cb430000dc8052b12460001408098cf0005988064175d70002a6dfc740330c8e344005005abcc00a20806ca1007bf88262080022360765c8042496410005608001b7043b4c8004083365b00018c808c,
  0x1eb880068080159b002618812a08024190007bc801446706c00700800c731fb05481160802273087140800ab33f1c001808301c700027c800e079b200016080a3d5005064809e0809b59006f08800a08001f70b7c54803c0a4d16300000c804208000a70be5a8810a1d926400f01128bc00a8080220f000c748046080011915250880540811a910005108114080060dbc8668809c02721000620937fc00a608000c1080014b49ce01017c080003d0f963881da08017d500313c8010077c9400ce08001c900dfd8806c0838de9000040807610746c000c081824d0001148014207dcc0016300d080054a8aec0002a0d4d3c001401dccc025808000652260dc81684d158401c60800ae50036a8810473679000040802443003288803c16af10000611ed94001e4bf46800380eeef80124080023b13f770815e080092b019a7480100802d9d003ccc8024080059f80cc048008,
  0x15b1bc013e019ed0001c08000bf57eb08802a0803995001aac801451eca4001608016330033f0803008000d3017130808a08000e905049c8050080102125669c80340562a4003c08002ef00a68c80a2080340f000978800e0801ef7002f9c8016082dc55000a50801e08000a712249c805a08004491824008026276a94002ec9ac38011604f4e4006a13aef80476096db990000148210080f667000574809c083a901000254801c99846c007e080033b080041b00fa21001a08001eb01790c800a4cb078009c0800277029d6080260800bf5a66cfc80e80802a4f087bf480260800d0f01a6688036072e3c002e08001fda437f08048080064d002ee0806e28fbf40012c6fc2000f62ec8ac000a08010af03e160805608169f10012ac801c08012c13320dc807808008ef00b97c80201e41b40082080034700bb0885ae08057af009f04804e43e5f000700800dd3005310805008971690000d08010899c70006c,
  0x83bc6b000188801e0804f3f009cd48010080a5cb008f9480aa08002ab0a9b08806001c68800345c37f00038080496d00070080280812a51000630800608000a308001190e070d005608005fb00def88004080152908391080620807ebb00353c804808042c502f77c807c0800c9d6d2e1c8006359298007e081c14b0012fc81b0080064d005b8c801247cfe806d408028ed0014b0800c472868001c189960000e080006b053c9c80280801c130012e4807e080c731000f488024b0463000300801421002130802a030d5c000e0f3fa000a00800607006d2080560250ac002ebdfc18003e5d6b0c0088037b3c000201fec8000c0800295639b30802a26255c00a00961d6700000c80260800c950784908028750780000c516d3800541623c0004a03a2ac000a080014b080032b019a89003805b468005e03e25c009208011270b79e882ca0807d3b0008cc847a08002831159c080ba,
  0x8008bd1297e881084476c80088091249f0000188006c2192400d2080015b6ca9f880080810c69000308803604c5140076080040900eb5080200800a6319c970801008023630151b080240803413005bc8806808009050025b8800419b1b0000808001a5027ec080ac0800c410a0338805a08059ff0002c480505fb0dc02fe080030516d3588416158464000608001331d7fe080760803b53005964800e060998006c0805ba3000280803c0596c800120802ee7011234803408dad7d00003c80a409510400187ab9fc000c34f6ac000c08d650d00004480a008c987b000024804208006f7034950803e04b5b400cc08005f3004b5c802e66ada000360874a5f000024801e03e3b8000608008bf001fa4804808001cf013c44805a08048b9023478800c080d631002a90802cb7e0d8004208022db006b84811e08006a10f7a5882dc14bec0001e0802a8901686c807808007d30057b481c40f69bc0162,
  0x805fd50021b880600837cab000058815c20e4900058080df1f00258080b4054c1800721c4f6400446f4e0400d20baf2800b208000fb08004250358a5008a2ad3b00086493174017402b49c003c08cffc004608002091a7888808a080127101968c8006080d177000198805a08001070800223040c15003243cca0008808008db1081b0802c292f5800640800e57003ab0832608008bf042cec83d803031c002801bb7c0020080090700a21c801c0802ec10768248006282de000b0080026b255800805e5650d40044089e6c001e082a74900008080280800373005fd08050080f8c9001b508070082b8ad0008d0803808017a5003340803c08004d5637108801c081244b001650801401bb7800881869a80062080006704e22c806608072170017f8801c1997d00104080015d031c7880340824d7b000360807e080d8d7000384815ed82728045a054e6401ca08004cd08005030062e1000c,
  0x23d75400787443f4001e108cb0003009e1b001080918e000280418b00080080636700211080240801de100092880b80800bcb0deb28800c080314b000600803008039fb00462080209b666000b40b17a4d00000880a07c1658014408017cb008550812c099ed51000018805c10000297b0f20807608020c500252c8228081b90d0014648096080020b1e4128803c08001f7035340804e08066cd00abb4801a082313d000290804e080356500196c80e438d2540046037c80023008001370c03a0801c08001cd052908800220aa1c0066082cc2f0005f880246f1a500018091796700002080820804357004a7c805a0f670800260801f51016db4809008021e500340c80180800cb9122914814a080af09005a8883665ebddc004804a34400340800313013b0c802406b93400482e6f440018a1a99c00540c39b400fe04d048006408009050d3380803c81664800b0,
  0x8140f3001d6081ea080001308004c1159a15001e08003a970251080840832b1b000048804808003770d2eb8800608c3f1d00003c801e08000bf08001cf0cd7d100620801b830296b48004080079f2dfa5c80020e7f2000120804c55002bc48084080468d0017b480e20819a0b0004b081400800095048ad082da1fa784001e08001fd054d80801201c74c0086062dd00046029ea40002080a82900034080580806f79004f508278a81d60003c080014b08002f9069e79009c08037a3000410802a0b6aa40076d7efb0005408274c900010880cc0238b0000e0644bc001e90705800120800d010b28a480043e5854001a0ae718001c080005908000fb11c70102ee080222507266c80420b9220001a1a336c043683be000014100001fc8ba38804001cab8001208004fd00470480020ef9f0004c1a33b800fe01e044000a760c98002008007c3004168806008000c1a45268802a10a744003c,
  0x800b8d230dc080121feaec002a080b5fd000438803c080017b00c990801ec4dde4001e0800e3b009a388014124670000486a13800140af90000460807bf100026480181529c4008608298b70000f88052080510d0007ec803606da5800180801ac900eb38804808000b508000f11583e900185906880032b01614001608036d1013f3880660800a936c5b14804401b1ac003ca2112400341808040062081586900023082f26fc5f4004e0801e4d00147080240da3e8001e083b01b000144804a08009c7012bc8804c060d80002c0806641007f18800a081ce7f000114802422e2c4000208000a72d6fb880d2081714f000b2c80b208049b500fe4081d0080017b0b6ae0824a08004c705da2c80fe109bd0004c08004a90367c8800688a0ac000e0395b0000c6d53f8000c08005810e1520808e080aa3b00285c801208000e5067fe08044c11b7801381dc64800e4,
  0x80550d0002a0801408004d504d108801c080e161001680800c134f58002408e66e30000608048080062b00cb70802a07b99c000c0a78d4004403abac0012080125300264880660950cc0030081154f0001f4812a56ff28024008001df05d588827e08014b723789c803c09db640070b123dc02069ea248001c080019108004c700aaa10014107ea8000a5daf5c0048b24304006c0836c2f0001a4804437a84c00f608002ef0580b8800608024fb00a1a48084080580f00e23c803a08001eb21084080080800f950249d0801e026ec4004610e76801040f2e6000340800067080038f0403f9003005ca1800d20805975012c54806e08005090048b8812608320f30005d482fa080015d00dbe88276080025f08002b302e845001008199af0000b4803008279ad000c0c8018080017f02ff64802a0800dcd00253880542a09c0002a08002e704ceb4800c0802ed3024a8c804208002ef006cf0801e08001f30072fc802a,
  0x153bc80160080e70d0004f88156080141b004eb480320354c800ae08001fd02016480480803761060f7c8066080329f03b5c080947b487800327bfe6c01a808050c90060fc827e01d7c8001c04ecf0000e0800283638e6c80b421886c002e086ebc10000f0800e080993b00fac4800606b0a800580802c2f001f08806008137290001f880a40763d000c42913a800720800607a05f6c803e08001c12e40788036080035b8e467480240727f400dc080015101604480300723cc002a0801cb70ba1088020072898004e3a50ac000a01d268008a084e15700032480c216df20013c0800dbd00c4c885d21de5a400361b85b8001208017f3000ba4801840501c003c03860c000608080ad00d480801c0850c650002888068074d98003c02870000120805a4d004984812608156770010d080240800ed50b5b58800c1aa290001e4771e4000a,
  0xa06a2401b008016ed003c148564394e140016080e7d7000330800c033618007e019b540050080033b0217648012019a680034080f3c10020d0802a10f764007a08099d70001e8805808007450047888048c09048004408023bf00a3a08010080003d080052904a641001a080529d0118fc800404e84c0002c89b00005208072c700a5e4804e08000bf024540804a7b16e4000a492fa8009c0800287507120803e0849ccf0000448016080031d080064900853900720802653017c1c803c2e0b24008c16fc6c008208019a9098ac0800608003a134152c82ee0802eeb045a688452080181d000b2c8012080425300077080062aaf7c00ae080353300de68800436b76001740d00c8009e23a3f4002801a9040038080efe900173c80060813c0f00011080642b1a18003c090990002602cbfc00420804fb7004d2080825a86940066492a5000e4079db80020,
  0x80013d08001a50906c100f008000bf08001eb01c6210050d531c00222080f937000454825e080238f0b3b4080580c3750004e080121d001b6c809e03a94800343d0590000808047830061c080065121d4001c0800e8f0e4c0c800828c1840082080173300430880cc080ec290001b0839c04c398000e1ab844004e1369600054083cd090000f88010d74b28001e6bdbf4009871fd94000c0858f1900014c801c22377c0044080380b01af5482b00c19a4021608005bf0677b880260813bb300062c8048080094d00589c8048088185100013480180802719003d1c801e51c470003c511f88001608114890014dc802604fe80002808024dd005610802a080011508002390a6cd5000e08000e5043ac0800a4ba4f4009e0808c9f0002b0804e08bea1100006480844159f400be08016e1000d50801e08098bf0062c4801a0804c010041e08066aa53ac001603538800560d8814021c,
  0x8020290014d0804e080020b0071ac805408000890aa724801a0809665001c48811a080299b02d6dc80dc08014d501f5b480263930a000720801d9500ae14801e031fc0009608042430326ec804002672401260800617007de8806c083760300069080260806d4f0004fc8018080007f035ac4806044284c00dc6d02b4008408000b508002b30f2455020c6094e400c6080015b03ef9082fe0b0e74000e081855f0000f8804e2a99dc00360807993002510801c0800edb666d9880261f28540070080260b00be5c804808000c5018ffc8056080138b021bb081684f90c0002808000650800107034ad101200965700018080009502958080128efd64005a080013900c64880200800aab6f1858803c09d9243000010801608063b3001efc8068704e54004208080ff000310825e01a57c00a8049acc0022628b6000203cbda0001c0827e9b0001f88006080049d10ce84805a0801247004938802a08046a9004e84802a,
  0x7fe05c003408000250800191083bbd00080855b230002cc8054080023906d73c802a7fa098002e080180700120c8134052a3c001808043c700385c80d20c149000423270a4007e0447d003fc63455802d616c9340016086a237000060801e080511100777c801208003f1046c80800c564b58003c08567fd000030800c08005152f56c880261a44fc0082080de97002478801e02199c001e4df3100084080002b078e2880800800fb502aab8801c0800acf564ff080020922207000044801608005d5019f208030080e3510068408038081b72d0000b08018080653f00112080280ce73000c608004e14d351480722c5e60012608292c30000fc806e081443b0028d8806004f59801e60e647400fc08002ef04526c8226080026b01ca2883c8021548001c08035e7001620800c080006b08000c704f309004e080adf900087c8042081f0690001f8800e0800d8d007e8c800c03f2b40004022a1c004e,
  0x80155f0698b48048363644003001a714004e04eae800ac125fa00002081d3050002cc80120fbcf8002a44ff6c00100807d4d005154800c08004a9004a64803c082702f00039c81e8080042d3212fc82f80366b40338080009708006230263bd000408129d900036c801808010f10243cc8006080175d0547808050083c6000160800295009b64802008086c3000284800608025970019e880b4080e879002900800c635308001c081bd000662c6334005c71bf040006080bae3005ae08052080eac50065f4806e080283d0281e081660800f9529f124803208009ef001b70805403a1c800d20733c403660d9e5803ea08003ad0064f480100801ac919f80c8050082561900107c802808012b9001374802a05d960001e04bad40066080127d042f78801811dbe8001aab9cec002257c3f0001e08003f5067c2c809c080157f013be48024081267100083480b403f4bc0008,
  0x28f0dc0322080153d00d06883e40ff510004a18b36c006a5a901800b00800fd30029d8803609d534001608003d100c5d080fe03121c003c0801613005b9c8012073e58001c26cfa0001e0e7324004a1453100018080083307eaa080189d2670000609715c0036080730d00342880160ab51c001e08006fb0020108080077bd00034021c4800380805a13003ef8800457ec1000443be198004e081e7af0006f480a0080015100b5a4808a08018d12718d88068080ce2100015880940de30000b614e3240030080214906980c801c083bec006663b370011608000fb12e32c82c808071ad0007bc82d22c14f000160800b51006a44806069b4b4000e349958002e4964340030ad8a4c002a08023510aefd88068080003d080055d0c1b59001c07a550000602d0cc001408008ef00d9f4813002328c008c,
  0x1e1c4c001e11824000480340d000580802e0100330081a008e9f8f000040821a085d9a100015c8002080015b07a0c882b00837c1f0000488114082e0000660800f2502295c800e21c178003a0ac194001ac4b470006608009ef00f44c80fa94377000080210a00090024e8000122029ac0142080181300b7d88008081095d000c08809a074a0c002608338b9000358802e0827f310000fc806602742000a4080a459007e38813620e9d401fa0808f1d0001b8825608c8207000054827604c9e000740801391008de880ae072d84001008038e10558e48008083cbcb00022c802808003b304e3b4801e08bb6db000060802008016f90066a0801027df80004803afb000307309b0005c37b098006c08004bd4ba000801c0f7f68000e205144004234fb88000408916000381c33d0001e082f6d7000a2481782b50240074,
  0x90947b00001880240802f7d015c608098027dd0008e06987c0008080040705981c8054080f96d0024c480221c159800380201380240339b68002a021454003a02fee0028403a6a8006008000c50aea88800c085be97000040804c029448008604ebd401c81614c4004008048f70008dc80480801aab004a1c803608306310003f080740800c9100d2e880640800293006420802607f25c00940806df700ca44807257d9c80068423968004240c44401a4041194010e81f170007c0800427d044a88018093b62b00001880840801d690083a0816413a49801840800577080085f003991014008851000160800ce3001824802a0806f6100279080600800209010470807808006d3006a2080240b0f88004a05238400460800f47066b88801e08005810089dc800608004d50126f08056369c640012080079f00b7a0801e0802fc30013f4809a08011c500bcd0801a,
  0x8008db03be5c8116054700019caaec6802000800bc303b3688192083946700014c8064d37d84019a1df3380024080e3e10006e0804008003132b2f6080600879600008080015d0a4b7080a00801c4518edf0806008054710023708036c68b14002002a904002a08003b909179080100830439000090800208087350001f4807808014cb02eedc803a0800727005388823c0259900052080303b01b5dc82cc0827a730009bc807c0bc25c008005233c000a0927480050080062f1d567880dc08008dd02f850805c080247f000e1880b20a224c0116080c457005a98800c0802e3f0016d080f0080071300dbb0801c143718002a16353c009803ee8400780804f810006d4800a0acb30001a0dbf1c006409a7dc00a208017f31c953080b4080021d080051500b1a903240800e5754e280809236967400b809ee8c00860806cfd01fca08040080065b05fa60801e76e6b4001e,
  0x822b830000d881ac029f90006c02c888034e08003131f0c3c80dcd842cc0086023a680034710070002608146b9000b1480109e21c4004208001df27c5408068080043f0105508004100000d33fa38802a0803c9700c3b480f20982d5500001080d8107d8000b808014e30335d080481d208000c80800e9b003f508076386514000208027e3026000805e0800bfb2b0a1c80980991ed3000014800c4c081c00b2806178000c0869a490001808024081d93f000138808c080091d015a608036bc3344013c08179ed00033c8108080013703c0cc82122a80680340080125f0ae168816208017bf00177c801808002e303c084801a08128a1001e2080ae15db5c0046079038001e08001b70b3f0480020706580010080024102fe6880546a84b0000e4b9b9c007201d71000300801655034f3080220822c430009cc806e080245f0021b08042700634009608002590080c0800a,
  0xae8f80004080098f091d108054281c280042080001d12dddc8006080029308005e7009c19001e0844c450001a4801e08014210cbac0803211f06c003c0803481000604802a0a1a100034042828035a080ff710023c4823a2d3a8001f208bd1c00083923540006049d80001e080364d00af9c804c08000b5441d44802c285a94004c080006d12e094c04408016330053cc8016888df801c404a08000240885c800f608003017cac3c806a08001a30e09e88002323a74006408506cb0000cc8008080b9ad002864805e08000470a88a08024080b62f0009d88072084552100009c8060080010108005bf00e0c500124af9d0000c0812d6f000bb8816a03748400d008a624001e08000652d0d98804802f8f8004415d97002b2965dac008a09aa68000401a8500060874f50006008025b100231080080801b91011920806a094414300000c80180806ef9000ccc805a,
  0x12041c0012084cc7b000038801003ac98000e08038ff06e8c48018a9a40402e608186d90009008384172f38002608023ef00491c8028022c8c004e0801a4d03f840806e0848079000154807001d10c008003ffac00162970a800063681540056155e6000a6097af4001e0849fab0000788062d26a1c001633b7d8001408003ad0084808058443d90012e7b3f7c004e8a54e800064c021c000608022910044c080120b7d6c000c58109c000c3e83e4009c24a15400a208001c125b4d080ea31ae9401fc080011b080026b06a29d000c080010d03129c8080080b25b000224843e2104f000ba6f6efc003a0dea68000c08001d30140d0802411c358001e03bfc4009633d1a00030162180008c6b46e800340804aed00c300805a0801835088554803e01d5d0002408032c90005188048,
  0x80024b0f23b484ce0800a31033b8082dc0800b23001508803408063f50015608006080031d36f9fc803e08031910212f8806429f7f00006081c5dd0001ec80189d02fc005a0c7e60002a142f7400143b555c0022080023b2249a0802c101d08001c08024290011d08008094dc000341155a800185117e80018084055f0002b88056143f740054029c8c001608003f13de7088072080457d0169ec801e6437e8001208013570391a480320800377007930807008188750003f08012080065500327c82301f74ac001608094000060800a9300425480f808017f5029b4c805e08f3dc9000018802608002e3035d0480160479d003bc01f4f8016c048cc0000c08378bf00055880240265200018080176300ccf08026083e7af0000ac80120800ad9bec940810608fb035000024804808054df000c3c8104047134001e080122b0019608012089ef870000ec801c08001df080032b04365d0014,
  0x463c98000608012bf39abe4800e080269f000c50800c2308b8004208026d505268480120462b000dc080019143df88801a08018490d2ecc802e08000a7a4bfc880aa08005fb006d24806c0801c990015c4800ac12df800542826600030080008908003010c6481000c726a680006652b0c000c0800fa30021fc804e080130d002b08802408109e700012080180827c49000210805608ae48700005c8042080012507ee00803008018a716a4a0807e0f76f4020208018d9006d208416081b27b001d5c8078033d7c010e081f51f000178804c0251700012a71144000e08357cb000290800608047e1000434805a0800199039d9081bc03b7c800300801c4503c11880040bbf50009208007c90d8694804e0dc3f000040800029173a488066080006d08002830cac15001e08b884d00006080360802fd100237c801e0fb7a800240800eed1779f0801282929c003014dda4002a028ab8007e08011ab15801c8020,
  0x803091000f0c80080804205009e2480160804d830239e880326471f4007c021744005a611dd8002a1121dc001e080c1c3001ba8800e08041150214ac80460801139014130803608015b50011dc809c24a88400b408562c01ca0800fef06b6f0802a080509f00190c801c08008150a319480920800685521ea0800408098b10003788038080eac7005b8880163da0f4006801b704007608000b3080028701d1c1015e0802c5700145c803a080024101e4b08068379940006409001f5000048824e08003f50242ec8226080aa8d003510801e08110c3004314800e068e580040117468002669303402080800fd33e8bcc8068080258d0006c480220806aa30003a880180813e8b000e28806002a018002c0d3d80001c7412880014c79ca0001e25f79c00120806ee30003408022104cf4000804e9bc003a83ee7801a00ac928100000880b208024f700da1c86a4020a5c000a,
  0x800017302dc080620801597022694800a64bf48006e207d0c007e0800823003a10803a37b744000c080f107000114802c080018d08002ab00dbbd00b806326400b4084eb9b0000fc8684433cbc002c0804253020e0c802408e454000408384fd0006b48032080303700a4c080180933115000010802203579c0012080074b004c68801e0800065031b3c802a0812a3700139880920808699000ae480161118b8008c08000f1029770802a085b631000044806c08001f3010c848030080092b0268dc801835ea8c002e76ccc8003821eca8001c4e3cf000a8080094f09fba080a21843bc0026054290001c08002c5026178802c01b280001e0802029018f1c80420b60c000dc080134f0042a8807a08060df00283c80fa0802af10041a0821e080cabb0019ac80b20800779061f8082c64ca11c01eca38044000a0e0508003c182cd0000608010a5006b64801410000956c9a5481b4,
  0x273a8003c0804ce700ee20808c025468003c03a25000183cc3e0002e08019ab00164480120205e00020080026b09a7e0803636510400280a3d26b00000c81800800503271554815008082b1000504804e0805381004e788032080134f29d97c8048100006d1848dc80304494ac05a00804d9b01ce6480301a00a400281da72c00e40edffc00f608003010214508014023c98001012ff48002608120f5003e5480340800ad900fd5c80020801d690098b0804208001c900b744801e0803b530003d0801e651fa4005208009a30114908072082fdc7000054806c0a8bc6500000c8030080c0d90002948008080122b21b1c480b80801ad500768c81ac5a934403fa0ca818006641526c01b8080649f00772481080804c0f0025cc80064785b0004e080910300098c804c775c4400240800acf0dfd0480480808f15004f2c80980824a3300007c804e4df49800160859e690002648006,
  0x21070007808000a37391008070047ca00044771c5800160fe8ec001a0842f3d000128808e0b679c000e080094309640080ea27686c00100805ed900663c801e0802ea30058b08030080374f001410803c620508002608006f100213480ca0805441010ff8804808017b3001fc8801408001af0169a081e608010e740e3a4804e080183b1e21c88232085a1ab00003c82940800ed100111c8002080016f0fd258804c08005db0042308006080013301875c800e08145ed0001488016024b1c027008000e5080017f12a83d01620807603000588802c730b800006094a2c00160800985ad1498800e3aad5c00d00800b570057cc802008005c92697f48042718b58003c0802d1d04b55080280800cc710a4008054066318009c08002a107d820804a0b0aac00420801a3f007dc8807201fccc009008d064019e02660801f008001eb0948a881c4057760002a0801e2f00914c80164632600024,
  0x5f9094000828bf6400760800aed0e9d18803277081c005422a84c0030d3816c0070085aa790000cc8014023b34013c19dafc0062202c5802645dac0000d61e63fc005a082b5d7000060801a2ad67c001c082ec2b00063c801e019ba800ba080380b007ca481ca5f699002c80800125584be0801e068e2c002408016f909827480620800281024a8880043382b00002277a14001c05c5ec0044080402b05dafc80540784ac003a744d500048084e20b000060801a08161a100139c801e0802285000eb080480802e93000520804c1d62c8002c167a700076080cca300030c804e080003b04e61880f20800d55002ddc801e081628004608045a30015cc80500813b25000334809a0807b1d0002888060bb2c1800e008006df0092c88172080f6ad00032480daa45e5001d80800223080047f0086a1035005f540008e085fc81000174801a,
  0x202a28005c080002b6590008004080c6b3000198801e08006f1009534800842aab4008a08700250000288022080260b007b5480b0045a24003c080013307b37c80ee08005bf0070e0800c09175800080805a4d0046b8800c0801c3305032080360803a67000f74806014cabc0004807b6400380804d1b00033480460800f0b216ab0808608989400760809a4f00664881200800257048eb881a6080205f007ad481f60806a7b0134408074081aa2f0006b8800408004490450f080c2c27cc40072080064d002f98812c07b3100100029250001e080206300ba24803e0800ac1011198802a5612bc0030088784000408027b3028434806e08038d50419c0807e117e0c00fa0817671001950809008005e701839080e4966a98003c080069d016e3080440ad5e8002292270400a408040670029e480360e71f001c001d3d001b60800fbb004d7c80d4080074f2bd5f48078086a3f7000154807c,
  0x84018d00012c805c2a1dd4003013f6dc000c0805df1000544800c4b209c00220800551004110803e0801a7d071ffc802a08000df0f284080060817c6b0001c48016080462503b358801408002c50b0c20800a7bcf3c0020080011b0800265046d45003408003f1017904808c08154d5000a9c8346080016701038080bc0e5ad8000a08022b7053c64809613c608004e8a626400420800d03044358802c080011501dcb08066041f3c0118069744004a08193a50002c082163c57ec007801e97c01bc080403100239c800a08006df005ec8802408000b30160b0803e33a66c00041995fc002608041ab013700801608087b300060c8062d5f4900082080597b00282c816e0800aab02feb08048080000bbc6a608030080510b003b4080c219a2b4039a08003fb004fc8801e080029500cd5c801e08004930061508042a7d384009e03daf0010ec0479c007008004a900a4c4801208014cb000e70803c,
  0x3d7e8003e082fdd300014c804e8f4d0000ae084816700007480464c1178002604640c0042325d38005e0802027086724825808022390010448048b5869c006201d6a8005a9fe834003c0ec704004e080c325001f40801602670c008a1ff6800002080b79100403c801e08ec40012008077f900460082fa06c3ec02a608067910026c0801c082e691000108802a0801de102d21c801e0a85e8001208138cd000954800c0801edd00558c8026060cb0006a083bf75000114807803128400182688cc0006364710000e80d574002e02d4c800140800223012f5080120814d7100010c800c4550e400184106840022082d413000a20800802ce70010e0f3764002808006d30034448090080018d08002f50095ad00320802fa504a4a081ea080615b00032480e02c7d64034c08001c908002c5009a8d00ba07ba8000f0088d7f30000608282,
  0x81985900027c80d223cf88000e0209ec007608018f5001590802c17d2f800c4019d70003608010e706603c80541990a4004803e3dc002a080095f00742880380801d71001148808808035810077b886b40ba270000808001c92c758080400800eb9004800802008034d300b3c0804093f3c000420801777000ad480183410f4005a038148000e08006c529632c801204bd4800783118480012028a8400523bc5e000080802923033430800a0caf8c000e2d202000300332c000040d7088024c0800da32d1aa0811408002a50816d880d2080035500615c80381cbd3c000601d5d8001e1af554010e0801d39002800812c01d3a8016cc8565000080810753002d408024081531d0009c880601c16980118080004f080044508d58901e608008c3011724802c0802f570236e4801008028030006cc800c1bc234006e04e850001c,
  0x8012af0247988026029bf400420800d79117578802e04743c0062080063d0096b880ca17daa40018080038f01a22c800ed97c38000a0a97c4007208000ad05661080147c565800de9aa8b4010cd60b2401aa0800599a89660820001982000fa94b4d4000c01c53c00202ad8f4004e080ae61001f488436080002b0800139481df50030a6b96c003c0207e4002a0800d8702dd20800e0a58ec0022080007f08001370727810002080d78300017c801808005db00311c800a08049e5003888801e330e940014084e547000124804208012b50059b0801808001e7008da080c61ea2d4008a6fb08001020804bb302134483ee02a7e000140ec5d80030080b54b000bc8801c040560001e0387fc0012080025102bc80801a0c8aa4000409a6ef700000c803e025558004e08024f5007fb4805255ac58002608008bf06696480726b1478002e,
  0x5602740042080e7e9000690800208006ad018eb4802a14855800400942c85000018809c08065c5000a2080aa0802383014d44802e08005c9cf7a10801408000490e369880160c594c034a08170530008788078080012508001eb11d7b9013e130244008e080015b080042700fcc1039e08007d3cd5974801808000ad01ceec8030080890b0003f4814201d610001e080c15b002acc8006081a8690007f88014080143b00c580800a0800e9b0a46dc800e0925759000010805a081c931000a4c800a0800a61058248804454350000308573200016080024101305c801213cd10004e424674006802e634010008047c30011ac801404d0cc0004062c7c000c08008a50058ec815e08016e501b2e0806408001af03aab880ce251ad40028b5098c0054064cd402ea0f5f5003400800815012690803e04f91c00940801ddb0045cc801a081e1cd0000b880060451840054174d4c0010080538f00066c8006,
  0x7455c001e080116305e6988042080291100c80480600808acd0004ec803c080091d0130ec82f0080014b0e370481320abe37f0000088190391f680014022a00000c08f9347000028801c059df00068b67260009c080222b04c76880100804df900f7c8800e0808c27000f2c804c126cb4003808117310002e4801608a5c8b000018802408001b701bf90802c111e78001009dcb73000018800208001bb009d6c81302406cc0038090988500001480283c4614001808011a10080c480245b4a3c006e0800653160d00800c0891ae300003880700a56a80092db0b14028802cd5c00345991240672096e88004408003710088008010348ae000180800a49001b908020089bcdb0000508084081961b000c3880100809acf001008803c378bd000cc0bd4f8000208000e515b95c80100802291057e048062080ef4d00085080107bf0f00008080a5d90017e0800a4a3ba4000c,
  0x8beb4400302b0da4002808001fd080037700981d00500ca9cc001e080003d05438080340800ceb23a6a8807a026d640012080351d040300801c08002ab0f34f88050471968005e3e7a5c00125b8d98002601ae3c0046081d7fd0004b0807808006a300ca80804a0d11740042080142100fe38803408023630072008020080655700a040806408002330df8a8802408263ad0002d0805c07d318004608000df080044f011c7d021e08004c74fd65080900800503047e3080b808002bd674be0808a0802cff09b58c818687e880016a0210bc009cc7f964021c0825ca30006dc811408019a9002444800a08000f1016e008036029f1c001e0800301638868802a0a4e5c001404cd9c002a08099f100047880d008002f501e16880e003b428002e4558bc004a2ebcb80040080020b636c48801e06ea6c006e0804a7d01082080960800dc7004d5482dc080070906e62c800a0c0fa80012,
  0x2a083c01fc080138b0875f4819a08004a301f26880460d997400180bdb7c000208001fd1600d88010039738000e08037d505405c816c08857b300008480244adf2400300817a1300114c8008087ab4500010480486ed31c000c08003fb005674802e074ec80066080017b08241c800c0813751002034804415b82400120802861025058866608002d700a3248024116d140028080020b08fba4800608008690081d8804808003fb05ea58800c0803eb90312f08078080078b0025e081dca589f801c0080163d049e18800e083c1eb00011c80580b88e400020f71f8008e080006108000f1065f35000608363b90002d0800808ccf8b0000208096156af4000c080393d033d9c803a259968001a0809c670028cc803c081dca50003dc801026280c00540800779007c2c805414528400364465e00032080729500aafc8052080152b013008810e0800c2f134a9c813e080fb1700018080ba080009d080010d1ba4ad0680,
  0xd0e3c0012067e780014080183b00238080100807d530071a080cc08006f70222d880060476c40156080017f252e708018478c2000080801bd703265080460804ed700ad9480260c5f0800160800b2d00144c8014080585d000374803a1f1490001eaf27ec0002080c70d000350801008003130ac65080840800581090ee8802a088dfad00008480260253780046081d2c1000b048036080154306f5d080c608066d100051c817408000b30151a483668d0750024e08021dd005074809c0800d21005b04800408047fb0124a48006080120d2327888044056d80002208000836e9a6c8014b4484c00a824d93400a20826f030000808058062bb000e0080121d0064d0802e081e4a300120c806e080207d011828804808b9a80046087d0fb000054800c080016f00e994801208000612e0980800c7013e80038080078d042608804802ec1800c6085d8b100017c80540801aab005aec82a60811ecd000788817a,
  0x37a04c001a0a523f5000008801e1284a4001e081aa73000ef08010391c50025208012290ee68c843e0809c35004a108210cfcf9000369940d4007408016e501065480402cb2840032b1cf6800280b8068006c080312d00bc70803e0804705002d4480242353c4001008000714d1474809e080c221000130804201f62400060abce0001201991c0024616e1400602b19cc003a08002b3011c40804408000e9080016f1c1c6900180812779001048803a08245b10006e480021ea2b000b2047f4c003cc02ba4000206f0d000420810ec10002bc80dc0303cc000201a3f006ba36b3a4027c08189050000dc803a9fad10000c080010f08001d316f3c90026067a74004635f7600084080aeb90029b8802a026f640006725388000208d091f00008c80581a799c0050080179f003fc48010080818900020480360800925008a788006,
  0x8000e501644480780808b5d0032d48058117894000e0803ae10335f88040132528002a08030cb05139c825803645c000c5c0d9c001a0801b65006a48800608135e90001ac80720920c8001808001072cbfd8804e869d2c004648e8b000788e620000e0082195f000ac08042081d23f0003d4800c11ce3c003030569c001e4b1e28001608631390000548006080042500a350800c0800061026fe880300801ae30dbb58801808045f500355880d20801003089a9c8122081a05f0002c0849c080029500f4088024080036d43344080500800167080025100a6a101ba19fe24004809b38f500000c801495242c00a608786a1000048809c08f8f99000030801e084c66f000054805a2b4880006820a1d0002a40075400300805d19000fac80ca08004452cddc880020803b5f0024ec805208164a700024080082df830000c3ff0580042057b5c008408001d3080036d011a650046080265900d3808042,
  0x802b3d004c0080060802ae30d2a3c800c6ee93c00340801b4f000b1c807e0800fa307258880500ac28802da08006a104266c810803414c00080801069038384804208268ab000080800c0800b1bae7ce880cc048d70002e75fb3400020800eed001670804c09dab800140812be300011080e2095454005608100a300014081ae0a952402700a01d9700000c8008080142100394c800c080e9830004f4806403b3040024121d9400140803e0500058c8018080280d05356480360800a93788068804c08266b300051080920802ff502254c8018103e7c029e0803cdf03d92080140dbab8001807a258003c080010f01b4d080221aa264001a043168002e077c64000e3ccfa0006a13d0c400362c6160004801ae50022e0802f750a97ac82c008015cd07e6748066080191b00c3b880103035b8006e0814c9b000514805eb5c95000548f524800c2,
  0x82da2500013c8094080132d0014648200088b2c002a893b78006408000b3053b808018108870000c08003b3080047f0070090012093e1c00180954f2500000c8020093907300001c802e09229800e03681b801f01ea848031808021e9002ef880080800e57008ea8802a0805597007f9c802e13b1c80060081576d000498804a18f5bc0048080076d00c31481020800a630055d08004080315d000a088198080017f088d888032080033d0071d48036a442480040093ee8002c39a5100016cd4ebc000e0844d85000038800a08036e900051c803808000a307f37c807e08000bfbe02f880940801ad7161a00801a080006708004070313fd00280800d8d00270c843408000c7073ba482b02c4bac003c080285d000c9c805a0519a800320800dc9291f34800c17384c0016080016f015660814a080a8c70013148084c7a964003c0800c9101857c809c0802285096dd480200815f670006dc80240805e0702b04c8006,
  0x8558550001d08046021f3c001a080db73002ed08054080143b02c878802a046ad4009021a514008408018ad0c817c82ce082f207000150821e70e3ec001e08007d3023b18800c5cac2000e20800ac102f2a4816a3fd568000a0801999000fb4803c1c9b84005a080028d005a7880129ea3fc0086081bb830002d8809c085a61f0001a0801608000710dd004819e08003352019d880320f51ac0004083172100033c80360828aab0007e080aa428a14003c080413500500c80240808923000f34808e094c50014402a8b804340256c0000a0df32c000c0b3514003809abf4004059c5d400260800727727018802a080013d20d1dc8010080013908003d103318d003c0806493010ddc808c3d33ac0246b44b28000a0801223005c9480860a0aa801180808fab010fc880500801855000a48801c080011903b3a0802a08b3a400180f4af4000e08024bb001600801e,
  0x83599b0004a4803e080260b0013308040080ca07002910805a44435400784c2414003808017c9000be4819808703b7000074800608030cb005c6080041564c800620800c413240ec8046080020902aaf8800c08003130c033080020f8cd40028080008b02316c8006080187d003cf08014090ca5d00002880a03b1e8800cc08004fd07f95083c0080092f00fbd081320813fb70013ec83181ae8e400240710c40018815bd4005c0bb73fd000004801e0803f0b000430804e0d26dc00e40801bef001c34803c43f4a400460e16180044c94520003c5a1b980060091182300003880300591e80042040ba4000c08004270bd75480120803c6b001708807e084741100004480360800b57b6816080240273e8001208055d901ee0c803c838d2400520849780008288fb8001c083f0cd0002d08066080026b051f84801402690c003c3f8bcc00480800c770014d48012,
  0x34a28000c08002f9008670806c0803d85001098808c080038b0139a082280e91d001f2084d36f00014c807676e300001e085d8690001a48036080004309a9388032080016100b2e480580aa01c0020095a8c002e08385730000788104712820024408000c708006f7014a79002a08001670a4b5c80560291e800220800833004e9c80060805c1d00097880180834fe10000a8804201e24c002a08000b3021fc08008080bb4b0024d080220224dc008408003b3090b04815208006a10023c080100801a8901fda0811008003fd25be808228080752500af10815018e650007c0801357135f18800c168480001a343154002a080993b0006f88006048a64004208003a901cb98803a13b72c001a05d140002e08000fb03255c80061e2aa8006c830580000c0801ad5009ee8804e0814a1300036c803c081f2f5000a5c8392080883d0002f084022c7cbc000408001bb97cadc80203f0464001c,
  0x2f5fc800b40800bcf0bc31082a8b971400006ba3e0c000c080133700385c8042080a52b004138802808040f7002b6880a208007f700407480448dc4dc000c08000b59d48c48004185acc005608c2b2100005081062de6ac004e0817245000438801208001af092db4804a4a90b001b0c2f0f001789f588001e8050990006a0801c8b00278480064b1b3000080b78c00018d49bf0002a02fa2c00180800161062ce4802208005170058c8805a2f327400060c17b800360d002c01d40800265037dac8012080004708000e30b475100381a746000300a450000b4033728023a8bc98402402e9ff40070091470d00003c803208007c3150c20801638f82c000208006ad0050308024148fe8000a03d55400200806317015dcc8024083af5100068c80420851f670002d8801c1930500048572d0000360803067000d748036,
  0x804b3b0004b0805a080fe09000294815e08028030a168080580800175992310809c4136e800c80806c8300bc688060080dae9004ad8803a080035901abec803e681488010e080ca75000244815c9b3c6c005e08032b3014b98807872928800b408000b3080014b0362110212676f9401e008026830ee13c800a9e28a8001a08001c908001f301b035003c7907e400401000011d18cbc80060839fc5000240802a080ac4f001dc480722aa7b800260801ad5000914800c7be9fc000608008a5006fb8808a059d340016080118d0034f880ae0a2f6ed00000c80540801ec1007d4c8036080016700b71880ce080095500523c80820815aed0000a8804885ebe800187073e8017a087908500006c800c08000a701722c80060800043080011b1eb4f1000c08001df010098817a0800e71036a748044080227503b914817e0dfb60003c0800f0702b81880260f86fc000405595c001408010213be004805a080ca5500080880dc0803103000a808084,
  0x8010fd347c40802601dadc00ac2c3724003017b4f4003c09866af00000c8060bb5dd40006080127d0052f880480526c8003801d39801ce0df44401200d88cc0022080042723ffe88020081172f0001d8801008043e7000618802624181c003421f0fc00300801567001c44800208031450042e0801c30a4b8002a0873d450000b48018080095f02e1f48006043ff80030a403e8002a0800b8d02e11c80720800a31003f00801401e968002208008f90340a4803c2893ec0168080b8a500995481105f5744012408008db05546480d4ab9c640136080082100afb08024080692f00034880fe0803853001124800a3c4ae800860800c250585648052be0fc8001e080035b4ae584800e08025f70020b0806a08000b345f9fc8026083a0330006b0823a0803001012134811e1a2ce00008836bf00012b0b2740058081a6b9000e1c801a0800425083078804c,
  0x8027370102bc800a080049d0053d0801a0812eed003acc802816b12c004e08000490a4fd0805a0307d40008080083f01bcec80400ac07402ba37820800ac080397d0423008036080093500ae0c805c08002e308005a7005a8d002a0800b57011908806008002650f2b28803c5516b0009a08009c702e92c8062080c0ef001298806c30668000be03f18c013208001f30424e0824208008ad01358c80580244140012080050b0054a88252308d6c003208072d7000c40802e032f4c000208005f30172a08012019aa400480800337201b24801cc9236400480801d7100189c801227a140001aa7a5a4006008c654100008c81f60801e0701c920824e08180730000c4803c01a114000c12229c000409af50700000c805026fc9c00660db7400070058860014c0e04f8019e73f8ec007e080032908069081f8080094f00c7a08034534738000c0800f5911c8e08030,
  0x801cc903bd8080540803419056378806c080100f007000819808015c500bdb0803c0c64a8002808024a10541c880a287969c000c08242b700015c804e084ff5d00009080060800b9b002d848020028a3c00120780e000cc0805a5b0005a8814805926800f8615ad8000c0800125020030800408aca800182effc800ae0801247001b0c804e0801c4b01a7c083b00808f2d0020208010080007f080044501cd41008a081723d00264c801e08015b5009690803e1a94ec01661907e80194a43600006408000c1080017b05de8900440800fbb046730804004dbb0003c9a3938001e080955700041480260920b00034bb6758003c0800a3d0028b080a408012290026c88084053c00000c39f1a8001208053fb00260c8036027bf8000a080032900687c80aa138e50002e080003505d624812c080101f022344831a08090530021f880d00809b950045488060575898001a08061cd0008a48018,
  0x23d83c00060800edb00151080221617fc0008b8f484001802effc0036080ce5100062080700555000084044f8800c80539480430080018d1533188026080172301ce8c8010080cc43001a1c800201a6f8000c08030bf03a780803a08037450017ac800c42a35c0012080416b0424508036aa961c00360b32c8006e6713b400b8080229100ba248026582e6000660803e3300257c82b8080121d1077ec810e080008908007d30229b9013808005ad005348800c0807d6300aa80800a03dbfc0006151560001808006852d54f080660800617070cd4805401b5040020080663b000f1480460804021022fb080200800a7f002c3080340800f0b0040c8806c080a535000c9080ce5d1f94039a08003c78d3f60806e08001f708c8ac8004081019f0000e48026080bd0d000130807663a524009601d5380036358b3c014053095400a80baa713000004800a080b8c10059588044,
  0x133fc000162075ac00126ed870001a1b41cc00181af5c400e8080208900f6e48006080008308001bb269df1002009775000100800923002bb080ce462f340004bae364001e0800ec30885f080a208002ab2d5c1c80bc080010f01c8c48034069b7c011a0801e8f0010988198031c68042e04ea34004808028c109e18c804e02b8e0001802b190004008011e72df9908002292034001e0a1bd00036075e0c001e08001a505fd38821608007cf05ed8480881e3a74001e080d98b006510800e0802a6d000a9c80220aebd00078080007108001a3142e01005a08240e90002ac801a1d2f8800548b7b10008e05ae340050080199707c2bc80be036ca8009e01fcb400d002628c045808000bf064d6c801002edf4000c080f0170005648068605ce4001c08319c90002648026080999b00ece0800a0801a891a322c809608030010032a08002,
  0x83a74003a0800509002f588026080df1300068c802808024cb003d74800e0801b650100108010080010102e9b080aa2784340162086668002802c1a8012e080306700e30c80a80800de5045734800a080035b126e28804277b74c00240801a6b002d54803008079b70009fc80625951c8000a0832d850003848072080c8db00738080920876f40234084df5f0000448432240c1000a60825f4500054c801801f8fc002a081b9bb001a40801e08142870007bc8032080009501bda08072100a24001c080109110dab4800608002690066188050080492b0036e8800408016c300399080246b5d88000e0809a8b00343c80de0803f7d0017b0805e0800649273444806004ba44000695b93800e4393a200068080567500b510802808001f301e6c080da0800b2d0042048652081ecc70011e8800c87b6d0000e080d687001094801808005db0203ec80420d018000b8080031d01d91080380801b4f0068e08030,
  0xca17b0004c1056a800680802ab90522f8804c6f1cb000440800e1d4a8018802a0815ba5000514805e080007108001c10340990014080986f0079d08018081984f00206080480803e77035c5080ea0805f2700038c81182a2cac00240806a7b0067d4804407ae84014e0813e0d00036080120800469007ddc8030082e47700036c800c0812b1100099c800e17076800820800259080048100b0dd0062080002f09a460817208325630000e48548080b0e900158c800a73b58800120813283000ad4803e35c33800362f3ffc001e04cf30000a0803daf01ba5c803c08000b508005ad03042d004208002dd00b700800e08957df00007c80b40800ae700cb8c80e2052ea8014a9a22dc00ba13191000500800355030c508078082c07b0003208076714dd400320803f5f0013d0805208005570f8cdc801e02da50002608004ff5a7cdc801e0808a4900303880a20807ca300053c81020575e001ba0801e4f178a7c8356080149f020c008012,
  0x83d057000068800c080bc830004d08006229304003609c5065000008801e6c464c00062db7700064022a8801b20668bc0012080179f010fc0803a053e44017004ddf4014a080017f014a9881b0080233502dc08841e08002810a8f9c801204d0e8002a09c5b2700000c80120800617c7e120803008070cf0003c080120a5c2e300000c80020801237020c388072027cac00640805117000354802c083027b0002d4802201cd7000f6080fae70004bc80140803b590079e48066022970003662bf040036024c5800060803a5b002324803a08316c9000468801e01b444002601ccf00040081779d001050802408005b30190c882483d6808006c227b6001b4075df801d008008711178c882be053ef4006008af7a700008c80220a5798001218f69c0012080972b0006908026176b84003408841e100012c800808020630a9f64806050c204001e,
  0x8004d5035b148042080195b03a7a0800801beb0004608036af0008dc805603e3a8005808084af001f0880500807af90014a8803a01ae8c000e0800407060d78801808049e50041d8805e02ae4c0042080048b0316f880600800df30a34b880440acc0002e2080007108000c51a5415007c08001917581248062080040f00dd8081d48511280034023970000c083bdb30006a88014080102b00a8b080420801949029d4c801623f58000961e402c030202a3d0001608232a5000ef48018080018d00941480540803d9d00432c800c1aca9c00140801c81014d4c8090080044908005ab004b5d002206b208002406c1e0004843251000080a0240002a0815593001c848018cb3f5c00b20806ff50010f8813225af3401da837240012c08002bd497fb8806c080149904e5708002019e44000c08228bb0001dc801008002d7bb7d6c8036a25e3800300a65d80008080fa9d0001188048,
  0x803b710009548080080c6f10012348072033fd0013c08005270210488044445790011a080064d019654803c0805c8700049c806408000fb0b08748078080048b0143348048250d340002b337b800220805ad3000c54803c080059f50a354807a081060100278880580800049a3771880063322ec008c080da0f0001248012019cf00148080399b002d0080e4d2445801d608008ad004c3c815a4ca44802300473f8003a0807b1d00dfa4805a0dd5500030080007f080014b24a951002a524c64005a0809ac300358880320800d81359cd4806a080085d0026d080b008000e9065150805a48d78c00240801f010037dc80cc0802f4103aea480240805713013b8c800c61b6f4001c0800949007b84803203ebc000540801d7b028ad880246950f0000408003a1a0e1f8838c08042850055708120a1df1003e80800e2115a4a0804a0812e9f001a1480d208016c3229bc8804e08117050002148010aa8d640024,
  0x801b5503402880b20877ec100003c802c0802f7d000754801005aec400720806faf0003d8801a08002a502ac4c804e08003f5062fa8802a0800a31005cbcc01894ed24000408d1740050032dbc00060a8ef0000408000e5080038b03ebc900ba0804ccd0125f4801a08001070353e08046084de550003fc828a286040032204d40c001208001b1064ed88008596518004c0f5b500044037b8800d008000ad0eb3988014d76c20006c07a848001e1fbacc0036080120d2ee3e080160eabc4016208000a7172dd08278080dcbd005000806608b92400240815c1f00086c8004125f7c001acc0af0001608009350e2c5c80181b8ebc00363ec4a800320800c95002d4c800408015cd0aba44801e0810079003b4080b60802851005eb480fa087bf2b00006083c00800e9500d260805a08000a30c444c804a0807897001d688036080078d84377c80162aa68000560805399000dac8160,
  0x80be93005f3c802208001fd08004490278e9006008046390009d8800e2dfe8c001c01c28400120806b27002940805008003d73326608154080074b0108d88026c06bfc002808102130044c48020b430d403fc080013d176a4c837ebee8180058090828001e0d0f2c00260804d59000f50800a0d184400300e34240048081c7330000b4806e080083f3f9e90800c0800f9519959880060809809000584804c28437c00360800a490342a880501b2e28000c080074505e510803090faf00064081bc770002e88006793af4001e01bcc0004e23b1f400c8066154000a0804ea1000a80803ea9efa400b2081b211001e60803c0800713008e388050c15028001c306150010e08015c50380f4805c080277f030f748690080dd1500067480700bc72400120833023000048804208f2621000054801808001b108002cf00d86d004201ef6000140802c69001af8802a1a6b0c0066,
  0x80013d1de044802c82e2840010060624003609e8843000018803c0800347017460801a74825c0006d15420001e08089b30001cc805808000f1080017b0ae48d007404f6ac05800f85ec00067b240002ea0806e890005e4804c1d237400081d6d740066081a11f000118803c035840005a08c1d9900001480044651ec0042080317301b3008084b53968001a8985bc009c220a5c0004080cc19005f34800c08002bd0072248050080118308f2dc80820412f8000202ea6c00280801613091fbc806e0802e5700078880a6748d640002080832d0023788046b9562c00d2080044545b2f8805c080001708000a31aa76102860800fd100a68c81c84f9fbc01d61f284800e4080008b080010d02d8b1001c08741f500007882a20801471007034809a8f6760003c036258000e08150f1000ed48006080013d3e0c00800a08013d500a764801418104c00540ca1440030,
  0x8002cf26477080d60ea75c00300803c3500efc4803698f8680014b72bd00022bcc874000c080a5970044ac801e0df458001e080006108000831883650002080015d0800277068189000c08010f3025ca080300800161080083300f4c10070adbda000b4080889300c228805608006d976307c8166080de6d001500802c08025b1003e4880102509f80024080040f00a74080140815bab001e888046158874000608147b30016808048080025108003f100f6f100d40842e71000038801008002ef4f2798801860dd880014043c7000182028e00042081267f00029c803c0801565002f24801029159400c0019b9c00d408004073e4f94832e0804d8300120082c090b180002a08079f700066480280ac98c008cd05524001c0800067080013953f61d01dc59395c000a2800003a9a5c080480800edb060db080541c8318001e08004c700348c804e08020110012f080d40801bd90ed3f8802e0b2fd400147256b40004,
  0x8023ad0d517080ae02f58400ee99fa9800b408002f90de03080b49da5f80008a9a9380006085fc450000f480e20803c430022388026080026b050704805e11f8e0005608004552e8104801e063d880010080004f044538c012c4641c0032080169300ebd0802a0650e40012da3818001e2691c4002eae33c001bc2fa22802902c978803660817ff900187c802408001c103457c801007991400028db33000100800679374c10803204621400280800dd3034f2c805c0db57401901f51bc007a0800e3534339080060802b7b0210748054089dc5d00002c80661ed3700024163438008e853614000c080090500cfb4806008046010004748012a09b90007e0a3fddf00000c804e080b93b000198801e0800ad9078684810a0801e8f000e48807c080a4c50001b080da0890e4001c0ca074003602011800ec080beb70010a08618,
  0x806191000408801a085647900006480340803f79001044801a080085d017d08800a0a33140024080d7d100039c8044098ac4000608001bb009328801e081f363001204802e080b8bd0007508032080050300e6a48018019a0c00d84c80a4004011c424008c082381900016c801e09d79fd000008815a080f3050020f482660800257046d188018031898003c08006fb063cb0802a362114001c080307d007e2481820805d410014e081bc092078001e0804a57014a1c81c0080552b02d8ac804e08008cb30e9d0803c08000bf02e788802a08051f7002904802015f62c000a0800a99001b90802009097930000108036845794002e08014752ce0088018083ad39000198800c080037107bde080300818ccd000240800c102f4800449fd42000640805219008358809203d66400b80a5e7c03f849d4ec013c080003b0800119431125008ad73658002c2f58100096080024b08005770097fd00240257cc0096,
  0x1969f80008080763d0002f88052096c98100000c801208004e104f9208012084e7e50003b4805a1fad78002a1ddd8c024e1b11d802be0800277310ec482b20e406800160804243039dbc810a08aff390000c88040027f78004208000490fe0c4807a08002cf01528080660800cb3054b9c801801f40c000401c26c0060091f440006111c9000240809b2f003e58803c080013708002a10348f1001e11a24c00860803c5b0034488004080067f6f9420806e0803d6f00df54805411d14c002e0804297043740804223b9ec0036054bd0002c98cc980088080e537001698825408071f500874082b20bbdcc000a09c513f000018835a34a874000608009a9139b1880420800dbd0048b4800e0800281034178802e08169cf0001ec80ba0800a619366d8802a7f95fc00302d030c001208004ff0081c0802c6942080006938d1c000a0803e0904efa8803808037df0569088028,
  0x80675b008e1c80960809113001c70803a0d119c010a0814a800040803e29042960804208000c709e07c806c080eab30001bc804e080352d084a08809002e2d80008080db3b0023f8803048d8e8001c080357700576080322bf27c019e08043270056008060080041b008cc080b808017d50777f0804808003a90bdfc08054082abdd000498802a0800445003624803c2576dc00143b02cc001233f0800004080e851003d38800c08033b90076e0803c0803a1f0014b8810a08007377af29c84da2a65600198080538700113080766e991c00140803c2900370c8066635650005201edbc001e053a90002008d7100148a88e2000445d4e68003a01a3f4000c08000d308000f1742855000e02af50002e080055d44ca3c801e081c3af0007f88026cffdfc0016080546b00b220803207fdb4001c0800071080065302b9a50006080357100178880124c056c00f006d9a4001e,
  0x2e52c0168080139100175c80d2080048b043828800a082b88300012c802c32b81400060ea92000820ec25c000e0800eb72b14808076080cd3100041480600803a6700051c801a0801357002ea080821148340006a6bb70006604f494000c08006a3005ed4802602aca000dc080145907c81880de0800815191a3c81500800cb3003bc480a473522c000a08009f70ddfd0838008062170221f08018080094f683b40807c100002f060d08801a06461c00be75f3a8003808012d11916f8803c080006b080021d028551005e0800a8500c57c80ae65d1f8001808000b5080010f1e87d900240e80e0004205b80c00180800119013c74802001d9d40016080390100588081504c5f60001e0801a6b003294801a080007f2b5370819e887e3401c20233b000344daaf80018080332f0070988030083eddf0003a8801e0926c400e401a34c013408007e107d69c82fa84df28001e,
  0x5cf934000c46b804003808034f100058c803c080006b080009d02eacd0082026868009871f70800480800a9f00faa880180474b800400396a8002649d20c00401e531c01327fb40801fe08003b90adafc823c5282a4003408006231646ac803806babc0016080019925e390809e033c5c004e08026c90d73788034080115f002df080120801529231d8c805a0961f801260426fc011a08084f1001218801e080006d080033b02a39d000e07e460004c0803fad00193880080801229003608804c026be000c8300370002e08780fd00005480621847900048092edcb00002080b8080014b080025f01a5b102a8087fba100002080fa5e6c2c003208917ef000058802a080545300080c801e08009d9014cf88052080187100df4481e2082f8930001f0801808000712747608018087036f0000d0801e0801bf7051d34806c0801d390010f4801c08001013ff90c8020080028d7845ec807008005d517cf1c80bc,
  0xd34f80156877384001c0808351008964802a08da2000240aec18002a08002812aff84800284d6c0001014a9600036031f8c00320815fd9000a90805a34ca5c007606c5100044080017f03f68880720805315021394813e0802f41010f788030080224b001748801608c4277000054800c82715400360eef68001e080032b03216c800645c930004208004630053ac801808aadd70000848056081c6c7000eb083420806f9b0082e481320803f3b019348806417502000c2080176305536c802808000d301e8f481a0136c9401e46b4c6c0006080778003c01fe00001e08000e9080025904446d003608000672a2d18800e0804ed1000df480401446240014bcdfc40094080467b00567c8012081c24f0001f8800c0801ec503255080780802e25014dc08116804034001e087e3d10000e88084127870008403f7b800d06c1e4800480ca1280096,
  0x800c5b06f1b08084029dd800f0211b7802640807f39009c60805008013370ef4808016b9f9f4001a080005308001cd042d6100520800dcd0057248014080ec5d0003bc802a13f90000180802065017a1081740803b59001388803408032b700048080209acdc0007e092dc4007868e1ec00041553f40014d26de40010080011b18969c804808007f70334a4800208002e3005f90801c08045110073f8802408003fd0041108086055b6400242def0c02bc0813c15002ebc82de10000178fbbe8807026bc38001a08001c11a255c800c10cba4007608001bb08003f1032eb1003208008710082b4805469dc9c002e55d0e8001408001fd00884080340c09d8002a08020fb00987c80620848f6500004080fa60c2f400324c7be800a20800f2520c74c8040086e147000054801808018c7036fcc8074279544002a1c3ec80028080116300b0b88054082e8eb0000c0839208064c700daec8342,
  0x2fe0bc006008041cb001524871c0801a2d00b72c80ae0801c13003928801e08a0c4002408fe0c009a080006b033690803e080007f080030510fbbd0012020ef0001008016e50016b0801e3c3fb40038080661d0007948030080089f05bf9480064d29880028082d55d0002e88042080021d067584803c05f85c002c023ac4006408140dd00309c8006080006d919ce0802c020f68002208060ad001efc8090084d44d00009c800208003b312ae20801008018d9041a00813a06f53c005a080486d0014488004085b2f10001b082f008002c5c0d87082e61a60ac01104b953c009aba8c7000b0080247f03dcd0803c0801c7300cef88012032224004608002e72e80188026d8811400120848adb0000f8800411f790003024a5900002080103d09ac84810208018d1001e288004080005908000df05bb610014085e9800280800a67059ec8801884d248002a36f45c02f0080006d08001cf07a895015a,
  0x8045bb02b6b0804e132dbc000208002930282d0802a0bbee8b0000048088080aa1700113480600259d4009601ba20007e14a294000e0d484800946b7360004205928c00060de27000800800cc70016f080160818c7f00009c80629d3ba0007010a100001408070ed00141880360c6f103000004800a08001a50136f88086058f0400520801849001f08805405880000fe0800239044c84819208056f301d0208114080009703d5b88552102e14006408198170003b4801e02aa5000080800565018100805e563d0c0062231c80001c96ccd80084bfb740003c08001af08911880240535800056028c4c004e080457f00051880120808f1500e86c80042014740018d309740090080162505f16c8006080c575000450809c60d758002409213000c2557aec00600815043000104800c080035b0043b480302fe504001c,
  0x800c4103b1a880062ea9dc00ae081d1c50004e0806e1e025c016608012790e1b28801408002411954f0806403f828000c01e63000080aa0e0015c17dba80028080007f080033b03c7f9008c1000053a0f3c0812410441800c808000a7074ee8802a0440ec007c08000950326348014080abc00280aa223d00000c8042080399101722080680806a750008b0801601d39400123e118001c80801c2d04ee1083b007a0b00096080159101181c800c080574703109c802825191c003e08416b700008080a60f1ee4003c08342e900006c827803505c002208007ed00b958800e12a9c400040800bcf3f612c801a5b4f3000900801093049a50800a0807885007914816a05acc800100801d8901baf8801e0826ee700030c803206c2c800160bd8640030085aac007a01c64803be15b7240224042dcc000c08002770800409009ed500a20801f51022018801c,
  0x8000834e22bc8050481b74003c080823301598c81060804a1d0021a880060807c1900582c800e2b7200002e5b16f4003c29d684003e080082701225080f406acf8012808072ef0002f8805aa9a98402e6080155f0012a880d80800ceb0018a880d2080bd6700018c8254085fecf000044800608024f700d750804e080b2690003dc800477271c004808000b5080044f015e0500260519100010081ff9d000750802c081091b004d18800c080039708bca0806a08059e900d7dc8018692dcc014a08025f9000c78807206d0bc00380b218400120801b37005e9080067abdfc002a080008908001a501f27102c8274fe0008c46d84800c00433b8000a0801c990567cc80860892c9900005880d60800cbb2baed480300800cf70021fc820641be7002f8080036d004e60804a0804025000c5c80060802a73000880800c0252380064080095f0a8660800eb2985c004e022a1800640803457001f20800c,
  0x80b1bf008c1080500df1f00040035d3003aa07e3ec001603027000ce4d1ecc007009e3f401f2069750037a13427c002208005db158568807808011c300415880620485440064080e2ff0001a480020806a91000548800c08001cf022e408012207494001e091ea0002e089d9990000cc801827030c000608003b30701b8800c533e5000800801ebb000bb0802a86f0ec002804bdd4003c08008f51383b4802c11e0e400720814263000538859a081f0bb00136480a80821547000334803054aa8c001038d594001e08d4f8010208005098b047c802408061870288cc803808331cd0007b4819e081230b0020608088045030001e0800b1503e9dc8030080b8eb002b44801ab0dbc000340800d8b0073c8804808097c300a60880420807ce5003e64801437953400100e6f9400060823ac50000f08068154760002e08024f5111624803c,
  0x810e8b000c2c80f031126400ba0800c11004ac08010080029516d76081e80800c0b696a7083e461ca78002208172bb00009c80061b6078002a0723e40068080178d00aaa4803a26fd6000322e55e4007e0800139080016f0943c100220800af153112c80b402e8e4003208062090070f08064040de8001e0800dd3045954806001a19c00d4080013705a67c800a2197b0001808005f3013f80800e080041901217c802208000ad1b70e0808cc9e828006408000c708001c9016a41003e0803623000dcc800a0803e630041d080a41d1e1800be39972c00780801541002afc801408014e701b964808808170e70011dc824203d0c004060800b99001d3481d4086888700012c80207179a4001008105e90003cc801e08024fb09f0f08020358310000a0800035078474800208005a71612b88024b5df50002a0802cdb07b124800a080092f0647588014081248b00014080160824ecb00032480081ce134003a,
  0x8008dd1b0480800c08001fd11acd8801408387950006408036093ecdf0000348022080079f00fe70804a7bb144020a0818103000b08807c082db2300027081da4cdcac0084569a240026644cd800420429bc009c41761c003608006b905cb408070080ae71003de0807208024850986f480120467280030080007108000a30c4159000e0801bd106e7348090080136d020e6c800c080ce990011e4803c082a5ed0008fc808a08055ed00050881566c1b8c02f2025c980158182e48004008a21b7000048800808002951dc1f880b202652c003802d34400ee01d778007a08000fb018374812608005936d0b9880360800c9500af8480600810f57000394809a08d6780066085e3c004e0800713006510802a08002233bcdfc801e0800a9f0df38080086b00f00012080b7f50003d480280800bb901584c8066080016f1586d0801e67acac00d208008f90db2d0804802004000426bac9c00d4,
  0x80b4b50006348042996790000402fd1800120802683001b3c800208023bf081d00808226001c008c09d3ac003c080fe5f0018a4801c03288c0012080020b08009a9006f910066080541100620480061dbe18003c080062f0024c080ec400ce800040822fbb001320802a3f2e7400c80801c9914ee5c8040080011903b9dc80aa08006170026c8814e080029308a5dc81bc1c673400ce12674800400800fbb0b8098817a08000597063a482fa1820d0000808004450af000801e09be3e90000148004081e4eb0004bc80320808c9f011c98802e0800f0d00425480a44d7fdc0004080037105091c802c049514008a0e81c00054081dd9b0002188018055928000408005ad0369608006085ebd30000e4800e080285d001f88804eaec02c015609179b500001081600800359a5e130819e080531d000bdc816401e494007c1aa03c000e08022db0376a880060ce35c0034041b2c0012,
  0x801733013f0481320ec680006602b1d4008207c4d0002a080156700e82c804e08000672069408020080010156eb8080043838c8001a8b2ca401b408000df08000e90605f500260801ddb113830864e080b9b7002d34801c3b4ad4003029888400a20822b8f000ca8800c08003cb009f00800c13e6a8003810c5e8003a08034d30015e4810a95b0d0005e08001c90450cc801a080040934a90080040809bf9004758807a076d54005a03d8b000340800823018fa8801a049ae40010c83ab400060c6d6800140a38e000483c2b1000700801885003330805a02b6d4004a06dbf8005e02f04c003e083210007c24c70800ae0800301015534803c084fc25000204803008044450005dc8276080034753095885300802a97000d7880781215980018080092f02aea8806667c3f40054b319bc007208001331cec8080460801c8d00e34c8020,
  0x64674003004134c010a2cc1c802401329b80240021a4803180869edb0000388034026c10001e08004d514196c80080802e970009a48052080184d2092e080240801a2301ee888086080028708002e300b09d001c09bb5c003c08193090018fc801e01dd6000662fb6d400360801843254688809c08010af001c50808008006d903aab08048080076d24082080220801f1b01c01480207cd1d4002a0805ffb002b7880be93c3cc009e0810337000f508160022170003c0800727014ef881ac0800c07002300800a1525d4000e399410001e137084004002bf74005001df44051403df440074057e2400060815ce5001658801801af78004608019a3086d54805061f69c009608003f10060508004087cddd0000d8802a0801591095ed480cc0805d13006a5c801e1a9d600024081f2e50000788008080016f009fe8800608229c10003c480a00971c4008c,
  0x89c0430000fc80c80800089080031d07893501b008004816c65ec800c080032901e9ac805a0b1e0001fc0808c0b0023288014083857b0000a0801c0a2bb80002087bb77000064801c0b18f4007a317f18000408006fd002790834419d81801186d3788002008be3800fc247b80001c0801693008418800c0448b0008c0801dc5114db8803a01b30c00426a77600036080028d00bcdc80020802ee70116b0803a08000e308002e301da3d00741234f401e031b6bc02e009e619700000c802612ca88003c7d39f00010080546d0187b0800e63a69c00300401b400040802fe700237c806003017400b60801e4f03b2c0847408008a50074c880300800209026548802a08011a10036448024095384000a08021c704f608800c0800025080078d09de91000e080be2100151c801081db0c003c0808c3b00111c801808016330177fc801201db6800060804dc900096c80245782d4003c,
  0x35620c001e08001370c1f90809403f5e8005a080188f000bf48140312fa40076023da803d819b198003c24a920004808058970008108044024808002404f0c0010e0ba6f400e2054a20005608000b30e806c8022080095f023fd0802c086cc43000038804203985c000a04f980004a6451c4000a019d5801c8080017511b60880380800c11001fb8801236a9e4001803713c0028397e9c005a288a80003215134c001001e00c015e070c4000a60e72dc018265725001a40826261000de8830a08001f300cbc4800e0800c890053c8803408000fb026850808005215000100800551009ed0803602379c002005e85c0082080ff71002340800e01f334005233c480003e080c59b000554801e080595d02009880580803c0d0015188188080fdc9000148800a0800cb500ba84800608021950011e88096,
  0x24cc4000608016af01df20803ca69378000604d4c4001e21a4e0000a080768500fbac801402ac140024080002f079d9c802a08004cd16764880421257ac000a03549002461cadcc024e0809d27001c4882b00804c8d021d388006080443f008fdc808608023dd104e90801e72b96c000408206950000cc806608007f7905580803c0825d7b0001088026080028d0dc54480340830ffb00015c80b008010a52a1534804811ff5400780801d75003c7c80120801aab0009b0801e5233840034080024101308c807a08066eb00e27880781d6d2800283bd01801fa0822325000adc80180801d95005734808808000350990fc800e021008002e61f8b4009e1e30d0013201e83c00f415308400d40334b40076085c55100009080382f7f4000a60802a5f0297fc800c08001677f712480120a11a8006eafa104001803789400100823597000b7c8020,
  0x2e1340060080013908001f7016d7d0024727e9c0024080007f28367480540838f83000174804208054a9013e48808c080016f019fa081cc0800bcb056ce881020804c0d00ad1c80140804121000c7c807e7698e000244917b8005401d1d0000604c694004008020e700a28480187e189c005a0803bcb0009008060080020b3bdfc0804208001070fb52c81100801933002444802e0306c000920801dd7078284803a0840e85000048803208238c300007c8382080d72700834080f06b4ae000960800bcf2584ec809e15e36800240801b5903eb1080060808a4f00292c80405dc1bc003c08004430da0f4801a0806d99007e68801cce8bc00074080064d0aeba880360803f3b003d24801008565c001a201958001e06f55400d60802a25001fb0819e07dfac008408001cd022d9480cc0800a57005cdc80140802dd30024d480041d20d4000e064fd8005a08024d7015d6c80a208105cd0019308012,
  0x11b25400b094d824019c0e2a4c001208007bb50b33882102c49d8000e3d015c00580800ac102e5cc8026057ef0000c081b1f30011f880120803199000b44805208051b901fef0808008000598e18d0800c15b9180022080072703a47c8050089369100001c800423da8c0086080035918fda080e8080064909a1708116080460102b1b48156db1598000a080290500126c803c0800ddb088e0c802c4f12c402f40803a1300270482160800125080019103988100ba06b30c00880808e150001a4801e080026900a8c0800820435000640801a870db3788072080069d00270c8092080ee4f002aa0800a04e8c4000c71495400660800d81120fd880ce080d7bd001474811aab0fb80040080132d001908800608004191da89480080800b112aa5c480701fa4b4001e0f32a0002a08033a300072c806e19f630002a08085cd0059d4802e080035b009d80804808143210037b0800808001e70112608016,
  0x8002f502c3c880a00923efb000018812253e8ec004871d064001c2eec84001a081a3b10003b8800608105f5001ab4802808028bd008a548044080326f0093d4800a08004811137008008092db000280565e000789adfd0002a08026590a0fa4804e03e1c0002a06d80c0042877de800481b65e8004408010b1001010816e08242ef0003bc85c808001990f608480543123fc02c087d39c004208946450000388048082529b0010b8800410f020004a7708b40046021600001e080062f00291c801e0800455032928800c3c0c30003e05af44001c08000970848648002112918002809d458000c080236b0644708032093dd8500002c801e1ad2f0002473c7d8000a080055105d534803208013570fb9f0803410225802a861800800340802c810b7c30806c08002ab076518813408000c51eeab0805420391800d87621b8009a,
  0x80060d02f14080065148dc002408222250008748076080051101830080c095d480003c08034a500082880386f5e7800c001efe800a808080e1007dc8837e31904c0006080003d0853408028139a70001e3216e400300804d27007974803c080027700a854802a06a068006617801400080800a8169afb4802889b854001408007edc14f6c80cc080122b0010ac81540800043172cd4803c027e7c0042723dc8002ca576600012b60e2402380800a49048e7c808a2aeb380014080258d02c21080607b6550001c72e6e80012080107300c51c8032080058f3e2e70802a02f5dc002e08ad20000e08096d10083fc8078080094f03137c81423dfe3000d808005cf00b220827026460001e08bee40000e442e04000c080164f039634813874b70c02e2438b1800700802a550005e88030080006b04a53880620830e0900007480ae,
  0x80112d0408d881f40805623005720801c629748000c08002e73ae690800678efc4003e08052c30054f8802a9be6c4006008000d304d13480301bfd9c007c16a244005012ed340012080046901880880e8080079f009a9880660800313016c2c80500801655003bb481440801dc500548c811e071f880042080151705571c819a08023c5006fe08034322d880050080c6b90008688046066024000608011d10129c0808408003010a6e7883180802197047b388014083705d0001a0800a5fa66c00143206bc00120802b3104ba0080c6322a540072161ab001022cd7c400fa06754800f050a438002c2f0560001c080020906b958800c0807703000210804a08014e31b3d64828c0806697004fec80c008163150003e480200652c40088080004f06fb1c806208003f50341508172080161b23cf04802409abe400140849cd9000094803cdbe1dc001c15e3f402c6,
  0x2659a0002431b068000a0843f3900005480060806857000318805a0c65c4005601bd2800183456880010035e0800ae32b8cc0152080100f00293880120800ec312df54801208103270001c0808408e029d000028800c0abee002ec080009527a2188012068874008c0802f6f0006ac823246c1e8012208ce50d000014801c082eda70002048060080008b08000b30dc59d004e3902d0004e080132d00495c805c080035908003a100be25001c0a3a34004a0290f00004272058005a0a16c400200801613004b14804e08007130085b880be1cca7c012e06b440001803cd100060031e70010c08027550eacd881a0bd737800060804ad50029a4808e0800cbb0540f0805aad4d5c00d2080bc6f008268817093000801f20804dfb00038c80b87030d400020541c00028050490001e08007cf43aff480182f895c003c080a67300024c8042,
  0x369d80056080060709ed8c801e091a60001008000f1279540802c08134470009988004080007108000e90824a1002408030fb03e3e88024081cd1b0001b08024a5430800200a343800422395b4000c0800b65005dac809a080f02f00010880060803d850438b48012080a6e70005e88006619e6c00608da19400f013949401c40805e13027f5c835809cc43b00000c815815e5fc0016080676f0054a8804208e144b00003c80905e46940038084633100008c800405b8e400c60800d2103ea6080242413680018030d3800560800709127d2c80640cc474003802603c008a080151706d45080300801a3f000eb0805a02bd2c000401de140080080a7e3003f948136080296500193880020811501000854825e08026650e77e881480800337009918800c08078610069008072080364010812885c004a080ae23001e98801c08082b5000b40804e0811a790000cc803201e7c00090,
  0x80089f99ddcc80b4041ddc000c080016110ebcc805e08002f5234bd08030026eb00024250ed8000e0801d99019274806408003df077a848024080045d068784801808022e5000f248128080c9eb002efc802a08002d73d821880280340f8011aa501bc00320c50e007b0a53d400040080008908002930285c10014032908007806bc68003003456800160803c350017f480060811cdb002fd0800c080619300310880320802ce1041e1c80120f6310000408003010b2ba8801a0831940046080694f00151880269a2904001008020ab0eef74808a245b9800262134dc00167bfd50000808008bd0fb720802206945c001e0805a17004da080440a4f547000008802a08574bb00004c80b2080046301d0a0805008001eb08007c300b241004e0238fc02ee040e98046e081cb07000b848060d5127c00a8080aabf000f4c802e067b00006008011a11566c0802c08005e72bfa6880d0,
  0x1880980066049cac000408001c10383f480025c76a0001208340930000448060081e8ad0007c48012080b21f000478801608520c00686c94340064080017f11d54c80a40896593000034828019b2040182ae14f80052027dbc00028a1ee0004c081dc6b0002e8801a275dd4001e4009a80036080004708000fb53678d003411790c000e0806ff501283880220938f4002a628b30008008020b9014510804808000138a2000804e08003d1377ffc81ec08002390153ec82c8080a07500a9148012080049d3e26c8801208130690013a48018080006d05e50cc006080170f07cc38802a0800727a46244807a539450001602ac54004e08000837ffba88032544144022808017090ea49480cc0800fbb01f3e481f644f7f0010e0b2854000e193948007208051b900275c808202c67001460921ca5000044801001f98c0036080019906ffd8803808267c5000208804e,
  0x3e811c01100807133000cec8102080049d022138801251ded4004608100c1000618800c118ce0007a09189f300001c8060080bf5f00026c819e08064c70020908030080023308002ef027cb101f20cc7040016048d8003d4080115900bb78808e05c7fc00186640bc0014081000f00248c802208004ff00ab6080300cd8c0008a08048cd0182dc803690fe40008c08118db0004e8802e108fcc00180373ec002a0800a81003648808a0800907003024804e06c8b800180800bf50276a880060806ae1000294802a4036c80008080094d54b7f8804608004555fe7f48036083f653000300801e0800f4d00266480ba08001cf08006df00d11100020299bc004e080052f123e50800a0800dc90019148030081c4890004a4805436bc6400080800c5b865a2480160553f8001a0801541003d6c8168cce3ec00225f913000780857a81000060805a202d4c02040781ec031847f52c003e,
  0x8015970288e480921e0e98002e497244002669f7f0000608007d3a79a5c80720803db50020e080280802fdb00063082fa09135c007a084a98f00030882a40573600228080684b000a50804a0800239015d6480540a74dc000c080006b025094800a08000c737831880180329e8002c08ca0f1000020801601e654008c31f48400cc09f17c00584e07bc0014080077320661480240800a7f0db01c8060173c44000408005995606dc807e080009d080013907a4610074360da80168036f88006c13a690003408003d703abd8800e082cdc00281000e2f00176481580802b130149bc80ca08004eb00601882f0080b8bd000218802e02955c00500a0f6c0022080c34900226881b80cef48012448000035e31e080180834c3700039080200e17d000280807e9b0090608020080149f0d78a08010a44d800036092672d0000248128c5f2b4004008001a30c3954803c,
  0x8002e76e62c88060080013324b5f880209ea058005208002771da1ec80ba080006b03c000805a08018b300d8cc8066127f80001e0800b9b018f84801e083219d000138808a0803127000ce4802a0808245001620801a0800d790974248042286bb8002e08088850001a4803e081ae8d0013f080340800119210c18806206f1dc000a080cf37003ab080240819d8f0001988006107ae4004e080068305fca0801411cc08001c171d80007201debc00301c5e040042031bd8001a6b88ec012a10d070014c0857b9f000038837608000e5059754811603a18003e4080ba55000f98800a0801b59002afc802c08027ef008734800c01ae64001808009f70050e4803a0a28d0002a080083f00b4e480360885300006a9974c001830d614003208003592c1130802a3dc12400160811a1f0001508084080624b005ec8807e0a206c00200802263043cf4806404b3240024,
  0xda5614002a9dc5d8012c08001af080077900fd21017a221fc4011a02983805040800469051f30802c02c2d80070080249b00c28880120803275000eac8020080358f001004801229b37000540800b29439138801008019ed001bd880741f42400058091c18300003080200800d01001ab08060081a7f5000190800c0812c530001a8800604e4c4002ea21b900030080429d0128d080200805db90013908018044e400024b88868007c080132700108081bc08009eb006d9880380232d80006212914017a173c1800125da96c0012158e3000280800065028800801e080138100449480560807a1b002518801008011833f6498800e0bac4400460801d5d067ad0801a2d1bbc00fa080095f00fca88014080009708001cf1c8401004090168000140fed9804d404e890017a758b6c007e0f52c000d21121e4000a080007f08004ff01d839006008009a331daa88018,
  0x800a935a02e0804e01d414001c60aa0400320502a8001e2f4e8c004808020e300e7dc805808000e3040efc806c2812ec002c0e116c001e080008302c4808058080122b00285081c2080036d00731480621d45d80046087415b0000248014080526d003c4c801e08009f7012e3880366d243400b4082df8b00054480100a9cd400b008000b508007790204d500fa3502b0000608024af00bacc800808051890017e4800a0800c77003f60803808019310046d080dc26f328021204123c02446a824c01d40803085001254800884ce5c00300800593006bd480040800ef91cb69c80124c48980012080034700ef7c8096095c2d100001882180800089080037304a139003008003f1004438801c4812f00032080064900346c8048035ca400120810b8b0003e8804608046f9030084802004c3040024080c34700016c800c0a47a40054080072757619480361ec2680010c4db380036,
  0x80257300b86880203a69280006080e80100170c80760807d7500588080a40826f53000e7880a2080c12b004474800a0f5520006e081c5490000c4801c08013d50058ec803c0816d8d001f148048080f08f0054cc80380800a39128f5480de080006d3a731880160800047080039705c64d0144080822500024c80ba080006b0800107c7839100180a3bc00068076090017408034af007f1880e23204240050080074b0e879c81360800bcf003138802009e8580024081a5df0000b081124975ec001a053c38009c08364c30001a080d00801421004e0081ca14d7dc003020fffc004c023d54004e030348003208003a1027494802807fb9c0008094d1c7000014808a01f700001611fea40044082209100070c80540804faf0002cc81660800b3f9282188048288af800b02a06c80018081f1f90005f8803a08002ab019a6481260805bfd0003d8804a08070390047d480fa08001256b331084da0cdbcc000e,
  0x208480016095ab7700000c80608622fc005008001a500d17486e408274a500013480360817ca10015588024021b5000042f74f80024080be9f000660801e092d669000024803c081460f002de48012212dd8000208010fd33434c80409b0364002c08c425900004c804c080075503c2c480020e62d000de08198910006bc801016cbcc000c08007e113b99c801ead26e0003cb059c8002aa7fdcc001e032ce8009c028860008490922800320801d630686b480525f8230002a08002e7986424803c080030508003df00e305001808002a502388c80028741f000287bffc0002002f00000be0800fb3184dc48012080028d53b920803056be00005a9d172401084a44a4027c080207702d08484d0080410b009074801203f580008408001c9008c78801c080e833006b408048286d10007a0801e0100088c802a080c547000328804c106cb0000c,
  0x800db700197c8202082ad330004c8802429b5600024080384700445880f008010a508e33881e0165c48044a08031c700ec1c80067be478000c080003b3b10008080056b00000c4bad9800180806e03000238801208044d7000f348042080015b08001d301b9b10010080480100e9d0803642fb340050080090503b6fc80be0512b8000208018a727a13c8058925884003896e684004e080004308004c103968900460800f6b59cc1c80269d6bb000780801981011120812008013df0030a0803c080069dbb4a988046080005310803c80b494aae4009208002cf17f950824a0833b5900047482640800bfb0158dc82761c80d800020810dc000a0801f911578f0800808068c500646080460801f9d1678a48044080028773132480fa1026d800020837db900009480b408013570027dc802817597400062c34f0001a0b771f5000004804208097cd00b248802808030cb000528806212a9b4001050871c0116,
  0x4819c800da08115cf000ab4806401f554003e64a4e000107197c000060801b91001044806e0213f8002408028670023f0801ca8c4f8006056aa3800bc100b2000600801af30093e081cc4a16a8005a08026690037d4804808012af00aadc8050080a7ab00b7d480be0800923020f588086080786d0034c4830c0800d3f0050d4801008011d107e23480aa08000950741d0803676d26c001c0801f850122348008036bb40172059718007228000038d92148018080d75700063c802a97fd1000501a29d00022080164f0205ec809e0801db7008b7080603deb30002a886a4400f4be0fd400560800233087208801c0800a93001a10800201db3c00041940dc005a1f9d10003c03f9d800a4b964b0000408534190000a880300800709082b18806208001af02b25c80040800edb003b1c801e0428a000c6080132721b0c4806e03fdb800c6,
  0x8022db0bc324807c33e2a4004210e7380036a51a94008c10f9f4001e6d1e18012408002e7007ce080620b766e100000484fe080577700046081da080016105fc9c825208ba053000058800a0eaa14003608010870042d8800c0802c770930f0800e0251b400420800175a2a81080065715340082080062f005a00801e080c8db0061448008081f5af00070c8010080651100c1ec80421fae5000300b21d0001e080079d009d14801e0804fcf001b1880060801d4b0342e4803c8014a4008a08000ad167ca0809e0801f750331e4801808c4fed00001c806408430c001808023ef0036fc8036326cd0002a0d275c005a0f8628001ec34adc00180800a3d00660c8128135eb4015aa0bf1801a436e7f001e208155b10014448316080061f066ba0805632e5040048082579b000604801e236518001c080010d08001b700d9b1007e0800af32ef5e4804a08002650075e08004,
  0x806467001ae8820603f9bc026490aafc004602656800203d1a980088032988003e4eb9bc00160807381000240801e092dc0d00000c801a081a9150001908084035698001013bfd800384cb4a8001c08001eb11e080806206af7c005e0800107028b00801e0800239022d6480441abad4001e0800bc3001a0080a6a4d53400200802f0b00878c803408000b50e499c801408003b944013480783e0bc401180804c330006e48006080038f0056888066049584003e06fcb0001c080011b067188806e2e345c005a9feae800de02728400a00801d5d00ea3c82c608583eb000220803001f540010c109bd8005a08001fd1531a480f605ede800c6080165503bea4804e202920011c33cbf8000a08016c3000fcc800e0818e45000128801e080012502cc5c804c02877c001a08bd58100005080725b61bc001e08001b71dc1708036,
  0x5bfff0000c3be328003c080059f00c0208010080059300b040802a0801a05014fc4802ab44b18007e08007510034bc800c08501bf00008480120800641004ce08008061cf0004808004cd018740803c3c16a8021a09245402ccc4357c011408308b70008fc82b208000e50800503016031001207531c004c0534b4001ea96698003608004cd01f0148048080010700d854803c0801f39000a8c802a080031305655080380ab1c000045f22a80078080d549002808802a080048b00a1c48006080963d0025f8806e0800053080011909912500648f325c00120307e0008c08000ad08001b10390290006080826100b4ac800a062808004a0801d69014edc80520289b0000e08038e302458c805e083d4b70002888078aa2c980006554e140008090619b00002c801c08007c9006b9480c025d3f4006c08072170097a4809eb9a6800064851658012802b3880262080b31100068480c6,
  0xa2ae380028100004761fa8880301d3508006208e17e100007480e80387fc00e4080107b020e5c8362026b18001e0800f4d00b9ec806a0c055800983205e8002e01bb4c01dc14aebc00a60803e77018fd88062080474d002924806402f064000c08004c7014dfc808c3bcbe4005808001391d385c806608008bd001b308036260acc000e116968004009286a10000188002881bb40076059d4800500800fd9008c9880e4085440100005080f4084df390003a8803065cdd80024080351d003240806813d270003008002f5013510817a08013910028ac805e0802e010065a084ca0801b231269f4800c045d6c01120800be1003a5080440864f15000068801008a1c17000048807a31e19c000a08017f501b4e080780800d01115e90801808002cf007d4080240831a8001e08000c108000df0a779d000e080456102f1a080640807d4d000b28801abdc96400ee0801273024318802c,
  0x247140006080013900ba78808c080977f000940800a0803ff1000aec807e080015d0800209027931006e0667dc01000805e2100e7cc807806ab6c000e04c2080036080c39d000a0c802408303c500010c802811577c003212982000cc079ee8008408068170015408478080006709ec108012047304003e08172450001108028080014b02fbe080aa0c517c01b429a234015605d94800080804787006b088028050d48004a0800af100434c807809b4a3900001c80060800d13099818801608021950e9eec806608165b3000330801a4f2dc4001806cd6400041b270c00f2150a40003c080094904a308818a08005c90078848438083904f0000fc80620801d8902e600803008179b90000a080d0952800001439e8b800960834f870000a48006080130702f0e0801008000dfc4ab8080124f8324000e080247f08d5c0802a019784005e1b303000200851425000050800c,
  0x1c2a0001c080028d01327880540806d3101c8c080440805585009448803a080028143cd7c817c2f44e403f4080092b011ae4802008017231bcd4c800608c1d7b000058807c08002a501bba0803e03332c004049fbb40018740214001e08041f3002388805c080d8bf000b00804608007d30c8694803231cb700010080006108000c102de110072080028301b66c804e0e8830001e01cb0c001a036800000c08000fb08001c900eee900a00f5988004e0f27cc009608002b31e7e60800608009fd02ef74809c080016108001df01e7450122080062f09c478811803d24800300801ad700709880720800fa712059480b003856c017884632400500802417044a1c805e080018d027b58831a08163d9000634817208001f700af20802a988f5c00507be2b4000a083260f00079880326513bc0072080813b00c6d0803608001a508002e30420ed003a08134b7001770806e15773c0064080010f02be6c812e0800347017c308046,
  0x801f850015a8803c25113000cc080007136b77880d82b8948000208015250038a4804e080fa7b00018880ba080287500121c80e2087e10006e08024df0008fc8036672088002808096650018488038080017576aae88048c48d4800244960d0002e180000dbffcdc830208035dd0004d0805a08010511fc81c83000803dab03b0cc80100241a4003204ea780052188e2c003601df28000e03eedc0048080624001c01a8d4002424114c001a08085eb0002a880ca0cb8ec01a4080018d01133480b0080a58b0006ec80d8082a23f0000f480dc3094740012081f55b000120801e13f9a400560cf868000c0800119080025f0a92e1002812db300030337bf001f40802309036f0880360ffb74007608011f502dff080729ab954008a0800623008418801e0803d1b03cd44801409b8dc0166080005908000df3e032900b608004bd01ee3c80425979f800fc,
  0x8000e90880c88026080c4870017a480d206b978004207ffac0028068154000208045ef019be0800a021e1c006e08cf50001e091f640028080006d062214801808001eb8bfc8c80180bc22c001a068050007802b9a000c4080041902cad8804a06d1e400dc17b65c02c408001f71b9084871a0dfe3000140808e6900b4c88004287e20004a49298c0006155600002e08001a502952c80261446080004acd5b00020201cb0005a46d8240004080e9510000fc80068f7fd8004408008db01d1408010080062b1ad8a080500800d017471008018080072707ad1080061393340078b1d18400160800e27052008803e08011ef13c7b48024d300ac000a08003471161f0801a08004690091948004081761d0003e480060cc198000e084a8430000a4801e0802195012970801606bf1c0012a16fa00020097360001c,
  0x43f9c001e01ba60003a127cd4006608001377bcc608006080016103492c8018121b0c00380814321000154802827d29c026c054bb4010e01e9100294d424480004b5ec00000e0800a3d00695c807008ccce900003c800808013070014248022080071f23c370803c08008531c4ef8805004c7f8002e0828ec70000fc80145047fc0118080016f00ba6c811008eea400a2080011900da80802a0719d4001808005952f119480cc215e34001c0801085012624801814a60c003608002ab25d85080680801ead0dbac080dc080189d00c8b8800c01a4900026080015104e0bc80600801f9d020c4480220aff20000c08f37df000018806c080150b000b10807e23937c00200815f35000104800a8431e00048333690017a08002f901d04c814c0811fdd001114830a08000f14623f081d00803a790096d0827a23415c001496e3fc004608126a70019f88060,
  0x16760400420800f4d004b308006080486d0233348048073d940048080399500c084804a01ff10000c082b5670002f880460816669000744803608007bb019800826608017a5000efc80840800be1008d7c831608000fb080013d021c01008c0730780004080ebb7000120806e03178c00720453200004d3378800de080771d00215480380800409c64abc805e09af5000120800cf71cfb0c804e0802d890042908036080032901b81c801e081d2d90001c880540815ae7000120800604263c0030b87b14000808040eb056a04800c28fbec009c02bb4400340835c530001a4829c9b406400e202a1b000621823bc004608001610156608032081bfb500198480120801e25024568809a2be41400b007d2e4005208022e102a720801a0800ffd0022e4805a0800de50028d8802e1c7d6c008601b3d0010608095b90001a4821008007e100f93c8002080e8ed000e6080b8098d3000aa,
  0x80044f092dc08084080188f04c6f880180802e0d00e658803c0250b00060080f02b000c30804a02c91400044e12e40002c01750006408113cf0003488014082c383000140800a080039708003f100a2e5000861300c0064064aac00144bd40c000608014b70277a08012b1a55c007608071830011d0806c08006fb067f68805c08044a1024e00801c0800dab0ef778814a26a30c02404c07f4004498f564002a0800ac11cd788812c083a747000080800a080e1ef000c9c831e042e7000240801ab90877988002080374f000ab48078483d84002a08003df003be080101cc680000e08000f104010c8024d9ebd40004082d65b0002ac80263fa778009a084217f00008480a4080013716c924805401fc640222080552b003fa081060801d7d00bc3481100802f5100aedc800608ffd8002216710c00a803b04c003208b8f0d000050803c0246f800340c8a30007e,
  0x80008908001990da061001c036a68017006f9c8001e08023290069dc802810ef3c000202441800100803979000d68803c0c0d2000c00800b6512e3a0800c083030d000948801a085e7b10000ac800408001a303ea9c803808094e700268c805208002f90fa848804e2a807c002008e7ec5000064802808325ab0001a480f0080047f080067f0079a5006e08002a5038770804813e0400024082a94d000068821c08003cb00cc4083160802e3300a4f4848eaec4b800221256ac000c0801849106f44801808002930086348036696000000c4a36e80014daad40001c080118301f9688024080c9d9004140804a08d706f00001c8018a7480c002a07ae8800c60c8a17700000480160802d610579308068034ca0007809cef7d0000108028089cb4b000060800c080363b002c88802c2cf750004e0732140348046a4405e805a0f4002e080887b00142880320809215001b4480340800cb500180c8006,
  0xff3d4005ac35cf8000a4e83c4002a0803b9b00090081020b8074005c02a784006a02ddb0001a138784012a2389c8006008012b31e7b78800206f5cc00c01fb61400d2080289f0c2f0087300476a0003e09f974003a16d4f0007e0804b6d01554c8024082252b000414801a0800f0b01371880340d48b000140c876800240d396000fa0aabbff00000c801e03dc5000065ba094000608011d70245b8800c0802e7f007b0080620804d51003a0c80160800137010c50801a05903c0018039d94002a08012df000bd8806a08015bb001a04800e158cf8004059e758008c19e8f0001e14c6140016080044902a1988026084386b0001b4801803a1fc0052019b7802f608496d90001c482b204afa8029a080150508bd0c801e0fe8b800101f4da800960807d8f0068ac80300801a0322ba2c803e,
  0x8019990092e08028307d70000c08010f1001188803c02d1800008230230000408001070914b8802408003e5184b60809008097150006008060ca83c0016a080079d0e78cc80603608d40520082367d000d5c809e0e3bd00040080ff650005d0809208000670800347030f95007880017c008e0800059360d80809e04954c00107755e400060882397000168800c0804cfd000300800c7542d800260c6c7c004e080036d8ffc0080e8080033b0189f08008387f20000c2b5a88002a08011fb001fe480460fbf280026081c0c9000284801e02e82000100800067083880801e4cd49c00d8086445d00008483420800d3f0147908042a63a7c0168543dec048c1a424c002009748c002808011c51c88c48012080107301deb0806e08554400360801acf001778800c080078d00245080048e6878007a7b0fd4001e0803af3008138800c34a1400012,
  0xcd81b8008a08000ef01f57c801ea1a0b8030053e978000c080003bb55f4080041f7f88001e080aa5900026480600803307000a148012080c473004ea88020080033d004c18804008023e302f3e8833208030d7009f7c83580801b8300117c8006087f7cf000048805a080013908001c1016e0d00260800fe9001be8802408003a1013a90809c08eac8000a0801f8500216c800e0266f800040814441000180801208008c300218480b40c55440048080823300093c800694be58001a24f28c004008005cf36221480068d3b88009c01f0e0000c080074f0e73a8803c0324900012080137b077484800e23cab00006080166f2ede8481443a090400d8080092f33f9dc86c0045cbc001e0bfd5000160812e39000744803c08001eb49578c800e08006a104e2908004080a91300d698803c3337b000360bfd0c0008080405d047194803008007bb003f7481da0800125044240c0281276b00008,
  0x708dcc00e20805d31014e08802c08010af03b8c0803404990800480538c8005a0800071037224802415e40c005608006a335b1e0801e02a3ec009a0801f1b000990812e0803d1b001dec804e080ba610003088022034ac4002a01a760004e080c22100081c8020208f7c01001786bc009eb2dea8009c27fef0007e08017cb037c1c82dc08022090017e4815408012c10446f4803e0a42e800040851700054061f68001e080007f22d46c800c080655300384c810a0809f7d000fa080640800301006018800e08003a1073bec80906dbc74007c0800c8945795c80121181400008080123700a2b0802802316001040804799043fe88478035c58000632d5f4007e1903e0000808022ed07ce1080300810c330003708028080035b068a60802c1e87f800400800b47002808800608050ef00582c80060800eef065a9080665c453400f00800b3f0b09c4806e,
  0x25c3a40054080a5e90022bc8020c78c74005a5347100022081a85d000a5c804e633450001a0b0e24013c08350a5000144820c41018c02f41780ac004615e35800d80802dc70217c8801808000c1078588804449f010000695db740018832fc4007e0230f8007e0806377001ab4804c4592dc0050080043f545ca480360800fbb0011c880220cbbbc000c01c2b4000c0805029000d7480500f3d2400ba50bf7003f4281ec800cc04341000320800e8f1551c4804e080a1b7003e90801c080058f4eeaa8806c6661e003266612c4000a0805d0b007e00800e4ace94002a080049d03cd70800c71d208000c08051f50081a080042dadb8002a0404ac002a01f17000440801e4900b7e880fa080199700210c80cc08064090002dc800e085051500008080340593580026c36b8c002207dce80416,
  0x5d678007e08041ab00168c80022ff5a8000a0787bc00120801f750036f0802c0800ceb0c0e08804c019bc0001a0a7b9c005a08036530401a88064080015d0ee410800e080037708004c100befd00160800b6f004a888014080026b00ffa0805208003a90046a48008080a7ed0001f48090041894000608006fd0b66c080040800265011208813408000e500fdd0811e74a0b4032608018670019188004080139d0318c08074443fa800460daa9c0030081c4dd000d44805008003550d22d4809408023ef010b6c80b408003c7a7d21c80fe08003df01394081b60fefd401c208470350001708016080017500d1ac800e0808cad001618804248b564000604f268003a01c26c001e080889100058880060301a4002408000672f6fac8096096168004a0800a13778f7c8046080094f76132880260800e71001f0c801002a2ac00420bb66800b40e3eb000ae81e10c00fc080bc770045248108,
  0x8023950604f0801608009715e089c8020080eaeb000284809a08003b9080042d005011002c08067510006f8800c0b1a0000180859e73000290800a0800b8d481dc4803e1a234000f093f26000e41d444800420804a0f0032a4801e039ce800409b7858004a080165500496481380800d2100500c83640e46cc00aa0807a230042388034080006d036ff0807e08003d1209b4480f0080125f1ab0448078080753d00201c801e0800cf703fc78803c082a4fd0004b08084b179f8001408057130267e080a80afc3001120808b13001a34807e020fd0011008005c901889080240800f590024e8803c08008cb0b1610800640396c0058080119b03d35c805a1d3520020a041cac0008090fc0100001c803007781c004608001070960f0803c080015b08a7c88014080e1ad004970802a75ad5c004608002a50800371021db100980822f8b0000e0800a1a3514004aad7ec80394080f121003f9083aa08048310003ec800a,
  0x800049080044f0306b10004080c0d700a0088024080001d3f480080200800101b392c0801c08051a1026598816a25d1bc031c774234005c3146ec00dc0801093005d8480de0ae1b000301380300080080861700ab7080a607296c006807070c002a08004eb483c8080120800b03b130c4803c0310ac000c0810a110003ac80941d037c000246ece0008408008dd56459880780f8e2801980800269020558803a0800ac10db24c80720802159003060803036f24000e678a30c007c154d1c053608001fd00931080640834d3500004880380804d950011788060079d38000aa21854004481a7740046064110002c0814107000f8880120800c890053d4803a080001d160380807a0802605054c7c80041a46fc006c0827cbb0006b4803c0a1ed40024084e4bb000054802c0807f3900ba348016080025104c7888042aefb64003608fa3c3000048840e084ad40026,
  0x8000c50487ec8096542b0800480a66c8006008005e7006b28808c369440000434d358001e080177703d6ec801e08020a105d5408014080099b005138801608005b306c7ec806c08003d70ff8c4800691b82800740800745002d20801221fb5c00129f1ca8005e0800cb9078cfc803c3b5af400320881c000284d2ef000300800f59003990801e0808af100027c81d6492f6802dc1df35001f206535c00160a0ce000361832f40054082a70f00081c8098082af79000284808a0800ac1760d4880161d931c00600c240c00080338b401c8080429100c28c80d80805035017d7c801e080035b17c7d08052134a6c00060800c2f0077a080721b921c00240802a4f008acc800e080007f08002a50217b9000a55641c001208007ed08f8e08048080c205000210801a0800c77009b6c80041e16740026022cb801600801c8b02263881b0081b3ad0000a880ec,
  0x88ec44005a4c7e3002eebec88c018a031080000e01dec4003c0e8a5400161cb240004a08261d700016c801c08004270036cc8006080368b032da8804a083c94d00005c804c080787900e544800e08001850419e08028020e5000024d1adc007c08011a5037b848036080246701c78880121c2b7c002c080110b00df94801808148310004b4807e08007cd002140801c08002330166f884c408b41e700008080160e84c403e60814a35000b98802a381b74002e290478000c08000430870c0804814c73000181332000060080010708002a1088ec1006888325000a60f1d1c002c0806d2b001b5c8006080008334a5c0805a58d0ec004e04dff0000a080116910f65c8024080060d01cbb4801a242fe0005801a910001202547c003c08000d308001af02bc1500bc080205f03e144803408008050050dc804e026748003608002e300a74c8042c43c98002a,
  0xe86e8001c08116a10003008006080015d0e0f948014c8e0040054459dfc00883352ec001e084207d0001f880180801ea1006dc88014080055118ef80800430010800060804b0d0298bc80780535a4000e07f16000a0082926f00006080a808009f7020a308014936278004e04d12c0064550ac4002008dfa4004e080288001608002410a5b7c81860801b6500591080361c703400082015740070096c4db00000c807e08000e9049f988276b88c9c049a08df580190080d2a7000558801a311e64003a080d32b0009f08026089a94003608003f5026d0880420fa384001c0801d2101ee948006081cec7001ad08054c72828000e2b36ac0028080009d08000e3634b850050200dec001202a968006408043a901383080080800e9500194080b8384270001e0800d133863348020036044002408039910057448004b5104c00b0,
  0x80357b0004a08088ca14300012080341b0008f480060809d3d0013e0802603d00c000c268e4c0078108a64006a080136900b29880cc0801cf90e62e08140770e60001e0801d4b0035ec801065cf34001e080002510bbe8800c08003a12ae2508096033b7c022808011831e3fcc84880cc4baf00000481540800ad9001ee480060800065058e30806808f3db700002080180802e3901cbd0805e0311ac000801e244000c01f634005808022e5004b3c806e08046f90017c0803008136db00022080460f5574002a08001c1074b80805c0800445378bf8806c05bbd000540925d0b000038804c4188900014341228001cc2de100036786954002601fb5800048b03b0000608001f3a7826c804a0850009000250804e0853b5700013480a00800e9500924c80de08001c952324880d8926b98000208019a306d03c824c05c8b402d00805da90007948390d8bb9c008a,
  0x80cd25000b04804a080045500f5c080540b688b1000008819602811c013a080076d002f98804c08002330800251068be1001a08d1da1000014800a02d078000e17331400d0247404002408110150003cc80560495c80060080035568f5d8804808009e301508881e0081d305000238820808001eb080031d01a8c9014acf8acc010e08036bb000d38802602042c00160801e8f144ae0801e080015b6295d481d608047dd00cad8801c0800097d0b600800808016cf0687d0800aaa6934002c9b14cc006a0d2450005408030a300e23880200801a93005588807c08000c108003ad0164d10002030d7c001e1b5710001c08029f3001c08801ecdbdbc005c0800dbd06287c80769931c8008c08001a59087e0c0dccdd1a80302080011b43492482080801543009cfc807406eb940030080153d011474800608005c9010340800a03be7400200800b290924dc804008002a51b524480440813ecb0000bc806a08073df001fb08038,
  0x416f3c001e08033c100c158801e0815aab0012a48016080006b080016702df01008a080118d00531c801e0800f170408f0802002f21000a86e6b6002440a0c98028421f4f0008e080062f007434801e580d8800120800bb931cdac8008093a185000014805401da2c003c0800f6b021b2c801e0806ee9008d088060081cc9d0002088040080021d00f5e88054080067f020c40800e26298400c6166fe8007c09e7600006080045d00e04c8026081b59300080880640801ddb015000800e01f934002a080017f08002a103751100b2082399b00035480200285a4004207dc0800700805b2500dc08815e08036370032248034105dbc00c8041aa400583bda74028a08000c5019010813e08005172de3bc82ce0800a21172f088038062d98001c22cc50000c099144d00001880241ca070003c01ed980002415ea4002a080016700a9a08022080029548147c803c082bcb50005948048,
  0x800061080007f082b01000693f39c003c0374f400621a4f8800060e3974002208003e53efbf8801a19c3f40040080013d080049d029e4500380800a13cc9d64802208003d105880080f008008dd0139e080020834f4500016c83ee15aa40003e2fd59c006a0800a8100fe70806e52f40c0022080e2570003908062177e7400640800f430152ac835c642e2c00e87b7ca40026048530003a08005b300c9b48054ba4734000c080026504368c800e0e8960008e4aadbc007a080100f153770803c2e3208004808030d700218880300800d3d14d6288030080146b2310b8800c06a73000708883f0047a08052150033cc800c082595d00006c80b6080105101188880120802f090080bc802a080052f0072a08060080038b080050b0055a10076080422f04d46c802c080bd17005b94806608dd61b000010802e080042d030e94803c085970b00003c80020524c800d22b787c00b2080acab0002d08206,
  0x8004c10047dc80380802047006874800a081c2dd00025880180820eb5000798801808000e9072ca8802c0379a0001e08066410009ac801c032514003e080431f000c10801c080047f005028800c08005c90bcb208024080158f04e1f8806e027adc002e082220b0004208054023868001a01bd540024080007f0d019c80300c432d5000004804208007c900c0b880b873aec8002a870c6c001e0800e1702f8c8800e0800d8d02f14c803a20da38004e0800e6b00747c8002080b5af0004a88058041c58002634bfec007286b4780382080046900c3b4800808059d100127c8624474f6400220905c65000018801e19677c00360800017445380802a0802afb062dcc802c01c564007e547dd8004e2f2a8c0042080094d003d48803a0c8544008a08008f50728d0801e08010a302fb5c80329bcd500016080602f010fbc809e15fab800580800191021588802a0607d40012,
  0x8004a903fe1c803608070910040e080723aa0c4002c047f2400a20805a3b0003a0802208022db00e78480720801a23000fa88062813544001e0800ddb0c9d8880543943f000040800ed1003ee88066081933f000834801e0aa280000271269405580800e5d08c4ec83f03dc43c0018667274003a083733300007880442b42c0002a0801d1b00e7a4801c11759400060801ff300265880180844a2b000048800c0801f9101da60801208000a705a4bc801e209580000e1b6d3c006c08227b10002448078082094b000154807c59bfec000659c0b8004a0800281039fd48004080082962e554802409685b700000c80120800ceb003810800c080493d0011b880c240a15c00040800d7929b3d4802401e6b4000e080bc5d0017f880160800239080035902ff65007e135ba000aa0a8944006c1347ec07360801f0100781881dc06ee10000a080dc9f001a04804e08004a900ada08042,
  0x800a991f91308042080010f065ee4802e063a50001a55fa8c010c080025974c79c8006089502300001880420806e2900a80c819e080103d0924d8835608004b107b344808808037ab00339c80300800ae7001d04803c080005308004250613bd006e08070a5002048800c0801079017db0801208037c904fe7480587965e400f808a42ed00002c8078587f9c00fc14e72c01560800655004318801c081fc090001e0800c073068005a25668c0006ba2da800ce658da4009a081157f001de880740525b0007211e73c024086737c0004080044311e5e484a61b77780016089274004808002c507f3d4808ad3aec800320802bfd02362c80846b3d2c00be4400a0006038be60000608002f50111cc8018080e74000208001b108001c106572100280d02f000320803ad5002954803c08032e90009748040080ef2f0010d480c608004c1006558803c0800bb750ecb080020ab1240010,
  0x8000d3080026507d1cd028a080048b06fd88803c0322d00022089ead100008480120563b8005c080085d0036508364080a1c5001e48823c08011830011508058080089f003d80801408007bb00a538803a044cdc00302ae634006e12b46800c441e3e00018498690000e08261c001c0e17bc007a08018df0033c8801008014bd1864c8800608001eb008334804208001250137b8800e081002d00158c80120cd3880030080044f0069c8801e8640ac0094272094000c108894007a08001912d7d9880640801c3d000c6080de06d884018e0801777002a88800615490c0022087354f00010880b0081fce7000ec880540804d33014b7083c608001a5080030502dfad00fc04da1c02ac0865ed500018480ba0deda0000a08a41b500003c800e14b030000608016250110bc802808068630004ec800c0803b5900518480060807dbd00dad0801803abc00030150720003c0801229001338805c,
  0x800209a6a49080360800a9335aaec80441df09c00ae080dc6f000e808094056868009e08030df0007948016080a75700b610801ea3babc008c2d169c033409dc2d300000c807e08001bb00e5f8803e03c7e40064084ccd50001a4801808ab9c100006c810410977400b208022e5002e98808c080003504b5c0800c2d47f800a80a19f5b000008806a0800bb72c1c5480840569640180aa90f40056091370001c0800b111753c880866643040006890b00002440e80800580a4fb80320080045d00699881ea08010910049bc806207b61000042fdd38004a074c740010080c8e3000d14808c5b5074003c08013910021f480588b1e8c0032080091d4e0130811a085646d00007c800a0e128800b00800455053db880120814c5f00200c807008020fb028e9c8044080387d0059fc80a0080021d00711c8050715d74000a702978004a08059b10068e481fc,
  0x72dc74000c0816bfb000114801e2f5908003e0460e4001c03f33c00201a1efc001e0ebe080006104104004e080184d08f270800a080003d3270b4807a0804e670160a8800454d200030c15af98036c0803c35000ff0800c073c38001a080280300086c8006080052903e4288036033ed400180800fa1018cec80300800065080006b1167dd00160800607186b7080020318c4001008009d901a16c8014080d3c9005384831668bed8014c566180008220937c001e08000e901f740800833757000583f828000240805c1d000318818c080001f08000251cc32100300822ae10000c0801a3eaf0400a60623400008080b48b0024d080840823d3d000a2880540801aff002780806007d3c0010c01a8680032683bdc003c0803f3d003c7c812c08006d31c28b48040026c7c0042080120d2aeeb081b20804409003de48102082298d000a78801638274c0006,
  0x428600120082e2590004a0803406ee38001233584400782849f4000608008cb002088807408136ab0016d0820a0814c11002f2480281b2c64005a08001eb039318801e04733400080800047080006d041cbd000a02c8f8001e081f5cd00111c80cc08001f70ab804804e0800397095d48800c081b6af0001b080145ac3e8002408018130067c08016080103d00903c807a13b9200004049e78001a01fc9c000a0a44f0009c080794b0117d880b60803e1d0017ec800a0800059080010d054c49066e0873b8f0000d4802a0806fd700020880580803a5b00f6488006a8d1640060c2478c001e0800407037d70804e08003d107d25c807204b3f00002082599100032c801c0800c9d46d52c80060f6a9800660803bad002f1c802c4d57a4009a08005c906dcb0806e0820801000bfc80060807b35015698802e08033670388ec8020080247d05bc0480580228e4005008004bd00b2fc822605b770005a,
  0x800cfb03e094806e08018550031d880520800a610295bc80427a7b70004208006d9080076d00368500b00bf2fc00e81e3fb4001a04c5e80046085b9b70001ec8038052b7c00460204000036080178d00900c8006080016f01e888800e2b408c0022080808d0108488078080166d0069d8804235baf4014aad41e0001403ba28001e080010d080014b0e975d01064e01b0004a08008dd009bcc81e6080a6910036b0826a08012b9002114829a03894800040800125a01ac0802c0b48583000008806004e3080010269658007873da7800540272d0009008001c9008c70801e080043f01de8c80120803a13001ef0805c08002a100cf98801003e088001e0a254c002a1b78a8000202854c002e7b39a80086080041b006574808846a544000c5e446c001408057890005b4802808000ad08002ef030e1d002a08003774b73f8808012ae5800c0081c7630003b884a4,
  0x802bbd000c6c810808001a300a31480120801f9d089220802408030df0004f8804a04589c00125f3f20009629912c00040470640042080127d002c8880080805a5b000538801005f9280006027bdc00140800b5109877480480801163098f9c80940394a4008608003fd00b600803a08006df02af2480240803b39002f04804a0800ffd03893080a0080adf90018908120080030508004c1010d11019808003cb00c60081940800de5001df88210148228019c0801e0b00a98080c6b6196c002a08015cd000c608042138e34001808003a9162c0c806c76578c00083b465c0028080100f03704480020800bc30798b0801e029d4c001608014d50130c8800208008e9017e34801e03b7c800120dcbac0076080215b0039a880260800eef019a9c81e60808c81003e60860c0801c4b00dbc880340804dc9000ea0800605fe7400020e3950001c4967b800209e5108002a083d97500007c8088,
  0x1b0fc0008023a1400360800c25002270801008040b7025350805c08054a9029fa8800c08687d7000040806402473800241eb8b0006639323400120c33c0005443603800500864cbb0000f8800a0a458c0006080011908001c900d36900540883aa700009080860cb5b4000c0803aa50411f4800c18f6d400c608032590484b8801c087b0310000308086083acfd00037481a24417e0002008038d500142080340d354804b8080e0f3000a48807008002cf0738a880060803eef00111c803e65aa60004e080b6d70001cc80541db5bc004608b2abf00003080500804f19000710807c0800821045468807a08054b3019fb4801e080b381005b1880120800f433a6c4c80400811f2d00126c8006080364f01c2a8802a080058fa6a16c8044049774000a0bd28800240805615021ae080420803055001be487ee24fb80009a0801c2b17466c8006140640002008009ef043f008024316bc80052,
  0x54d900012087f22b000124804c080073700c66c806608000175f386880680801a110e26188030080038b1af8b8801208003a16c99a4805816695c005a080f8ff0001b08002081614700166c8004080293f000eac808a08012c10065d0807a08001cd00f32c800436a26c0018080b1190028d4800c080051b28be9480da0803d7b001ef880340808c9900a17080b4070cc8003208006a1095f2c80040801b2f08304c805608004ff03587080c698d70c05da08023c909ebb080364c524c00c6080009d07be88807e0800af19c92c4803c04d73c001a080010d034610801c074178000208141af00380c800a0abc6000440801b370072b880060800b2d0d93e4808e0809fe50002d08036081916b00060c806808029a10015ec800625ff7800104ec438003e65d19400660800fe92de3c08022039dbc0020082605d000adc80f0080406d0065cc80900891507000044801c09288c056608005db01ed28833a08004bd2f682c800c,
  0x802b6d003cdc808a082e2000460809a4f0022a4807208000470404d08014083cb8f0000988042080e96300108480042ed61c001e095b80005a26d27c00121f5e2800863eb0c4000a0b974802720801f4b003b7480b80801d9f000fcc802c080a4ad00188c8040033a8c00260b67b0000a2776bc00b408003f10038048086023d68019008005ad243258823402340001bc08001c900d068803076e288003608010af0545f4802c0800dd301d5e480040800cf1001c14804408037ab032d348018079864003c0807217007fdc805805f40c005a08001b70125288020080092f0543b8800415d680003207a63c002a0800c1102b3b88030080028d00cea8800c08009a9091910808a08000df04d674801e384200000c08002930b3b78805a84b14c00280800133010c5c828a08062650007d0869404fdb8001208008ad29b14c800208010c101508080181ffb700060,
  0x8000a708000e523b98100381665700012080015100bcec802208470b10002b88048080150502db28806e0800e9b2704dc851c045ee400100802fa50267848024304d04005a13267800ec0d075000180c9760001c3c2bc80014080cd5100088080a00801639003cc0822408089110002088052080010f02cebc8030098ea4002a21b820005c5500a800cc330eb0004808108d9000140803c7167b8001c08045f5007890807e054d14004eb23cc80006d54584048e0800313014cf0802209309c007808447dd00044480060804577000d50804e08002230cfc3c8012080023300d2f0806208007c3001c9c80360960c09000020803a1d8134003e0800b89001f7080c40812a0f002718801404ca80004808d31000dc08215f300034883740801d870ab9108004080c2b3002a18801a08451400c468d59400500801ec100580c801e080116905e3d08124080100f00a60882ba,
  0x803b9b0090a880b0083a5230003e8801e0233d401f8080015d1bb3fc801008001df303c0c80720e437800aa2c69b400280820fdb00129c805404aba400320800a210356f8808417a5c000c0080026500914080ee080011501953c811008003b3080043f00d24d01aacec410008e080179b0da19c801e0807e7d000528804a080024b57c46c818008136270012c4807c08825d3000144803c928adc00120800dc97c4610806c0a906800560802c590028e482100802755005eac80160801241322860800608003f5325bcc801208a4c1500009080421a580c00360800053080009d094b0100240800137080015d015fa9001808010c13e8bd8801e028b0c004a080892300044880a608050450003cc80ae57687001b8080009706c260801e32d86c0028144d5c003808be2af00002c80460802605023e98825408118a3000470801252c51c00660800eed061b80822c1e5028001808002b31e169880080800c890e7d78801c08002510510908018,
  0x4aa60024e080c07f001054808a0800c830a2730800c0800dcd01ac48802214246400600c795c001e0819481001ba880080800449006278807e0261d4018c7b21f4019e08000b52ba6f88118080031301654881ac08000df01f93080102c2530001808092a10004208002021adc00100802b69000564806208016450010788022080008b0d2534801a080023b022340804608524e10001448014080357d001d2c8088125064001a4bee4800300802e9d0088e88034080001d080006b68bc8101c23aabec01442be5ac0050089ded90000948030028bec006a0801b410008a0807212e82c0168080016734a6c48056080089f0022c0807208eeec003c08003710b206c805a0a3d3000a80280a0001202b12c000c080081508e97c804e08003df16595881cc3ba39000060df4c400e00283dc00540800061038dbc81360800175019b308006546f24004873b6e40036,
  0x67654004824816400ca0801fbb0a10d0803008000e3080031308d09102dc03ab48020a08013f300501c81140800c1100acbc832a08000250800047068719000c08055a9017c70800218c1b4005423c8ac007e0800bfb5ca928807e082a72b0001f4804e08086e90011508022080187d001aac803e244bd0000a080c7310007ec8008087824002801b57c006608000ef02a0908008325760002a03e8f400ae0803199006010809001fe1001180803ae102df60827e0802653059fec802a373f10008808011a500a200802008000df1ecbc080720800f5b0011ec80461b051000780809bb100702081bc26c77802900b3b615000008801008012fd0412f8801217135400020af7800036080d3eb00494c80728b1a700052c2e584000201d78800a808007c902519880a0080044301123880140800209022330803a0800029203f34c1861bf6f000680801ad5007b80808a080062f31bf148046,
  0x14f2e00014133868007608012af08378480306ebf1400de08005c90069f080084f8820006425fb78001a081aa1100109c806c080163d0040ac806c0805e6900e45c806408092bf009eac8072080480b0292f880140800949022ee08006080dc2700161c80d01bb22c002c032d1c00a2080041988d73880100800301055ed8800c42cf600012c86a54011617bd50020a021d7c05b20802f510017788006085c98d00002c803c0800607017bb48018019d440028326fac00020806869000550801c1c54c8009c0800b931531e0801808025f703acb0801802d540000c76195800360806c770091bc80668fe8f000b608031610133fc801c081ef290008ac800c9fab24006c026a8400180b5fbc00180822d5100045c800e087520003c08001f33498e8800a0227dc007e0800e2100355880240804cf101c77080ba88a964002a0808a790002b8801a,
  0x8005090a4afc804e08001c90226c8805c4e88d000287e45c001700762a0002808190510000f0800c0de528000c1e5ca00072bd0cfc00c2544478001e02aba400600800f07004b5c8034080004f05e4348018080017503e03480060809fa3001158800c01d940001e0da424010a01bfb0039a1e0e4c01766098f000a6080094906fd74802a307770001e0816f9f0001d4808a08006ad14bc2080180822f0001476f8f800540eee20000a08b89c002c08066b90021748078081d8e7000cdc82c4740fcc003408022bd00066c804452612400183e79ec003a172d88003c0cbb500020080040f0435b080240435580090080046300b858801c9a2d50002601d27c003a080c17b0001b0801a056a1c0096054e90000a06c12c001a080019901c228809a080044f15639c80b4755bbc0576,
  0x9426a900000c80204dfe040322413c8801b814c128000c83b700011812e9d000180833335000060802aa3a0ac001213ed0801ee548e9400700873e1700008480e008456e300025c8010080b9cb00045c801a090389b00002880f0a9adf8002a710d9400120801949016300803c0274e800760805c89017d848014db027400a0080010f0177e48018083867700078c80140800f2909b73480126345e800be080959b000384800c02420400960802027001c68800c036960003c080004f0800067088369010a2e587402ac05da7c0078084c59700004c8492080e3270006c880760802417001974805a08845ff000048800808590d70002a8802208028030485dc80628d3050003a0802987000ec4800c01a24400320800cb300d540802e8ae8440024d473fc0006080043f0609f08030080f0f7002c7080ba24fda4001264de98003c080004908000d30dab21001e,
  0x35a7c00c02bee1400d6080544101c0e0803c0dcd88001a56bfcc00d046baec003c08059f50034a4804e0546000048080013702e0508044080413f0171388030247498001607ffbc00680943e6300002c801e08005a71e68f0823808208cf0002a08020487220000608014d50017d480123d51f000dc0800bfb0024488056083fcd90000ac833a0801997000bb8802c1b2fc00018080046306281080781088e0028c9b37780002080214108a56c80280800c2f00a674806007fcd400381465fc000408173b100024c800608002f50154b0804e0800377016f2c804408085a30006f4803a080022d04ea0880140801ae308e6d0800ac1e03c0036080015d0558f0800259e5a40046080199902b0e0800e0802f0b000d9c80340d39140020040594001006e664004259e60800366be38c00481190f4005a080075101e9d8802608b610d00004c8118,
  0x2bf4401160800d2b0d08e08030bd79c00072080263b007e348312080040781e938807e07e7c4002ea8c9600018080025768c250801e79707c003c1cddfc007e0ab9000014839bb8002209aecc0018b47e3c000c9ee314002c40015c0076765a3800ec080180706e53083105b6d7002240b3768001c02b0b0000c035778006e2585b40016093a3db000030803c08574b70001f8803008002dd0091c88008080019907d54880180d6bf800060800fa1000fd48024088bbad00004c800a9391500012080d7fb00816c80484e2dcc001a16776800e4080151f0055c080640243a80018080102500277880200800b8d007078838808013872d211883d808000bf35164880263759ec003a83b9f8002c08000fb0e7a10802a080487900cb54801208099410004e8804c080132d03396080240801a6b003468801808000976b2008800e,
  0x5c793c006c056f34007e060738002a08051df00f654806277414000660800083059a7480fa08071ad000f00818e35a79c00780800e5d0176fc80220823c0500075080b60800a85b5602480640b871c0018020eec019e9348f000c80b1680004c0800a630286f8803e0825f450000dc801c253fd4004a047920001c0800053080033b1a6509001e019c44000e059210005e080007f084804803c0800b29005094854808000437d1d4c801601f7a0011008005abd2b500802e01a0f400480812413000774805608067e50005d88016080238f003624804408b5f40006055eb8001e08005d50049b4810808006d3011dec802a080db170004d88094257b20002c08450cb000038804c3bd150009008e53750000308008120ac00040080177b0df14081be082100500026c80b80cbd6c00d208003df2261d080440a5e98004e08038470025e4814208008531f8078801e,
  0x54e2f400ba5400f80016089066100003c8048082c1dd0000548020081357d001abc8006083a23d000190803a04ffa4002a08000258512688036a80e64004a05cdf8001008b5780050080b827000868804e6fa444002406d1bc007e2528c8007c2acd50000e0801393251dc480ba3d6280003c108a78000c08000f1067bb0807c1338a800600800805001d8880267f01a4007208002e30301e88016080191b01f1dc8026282370019808003f14f7ae082520251bc01aa0800e3500b1f8839a7020b40006019f0800060885f45000024801e080120d01092080aa080092f001eac801201de58001c0800083026610804a037a740058034854007a185378001c080059fc2c64080746337480054084fd63000070804840e9e0000408038dd0074588006082f44005a0802fdd008f588024080071f002c10801e08027a70a38cc8054,
  0x80637d0014b88390080065301420880140ecea0001e080307900071c80fc,
]

theorem S0 : RSFrame.seg 52065385000000 52065385998136 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514104510515515101154541545414555554514155105145154551055114044144045554505155054555145545505555554115115155155515545545515554555545115555555555555515555515555555555555554155555455515555555555555155554555555515555555555555555555555555555515555515555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065384991808 0x0 D0 7551 = true := by decide +kernel

theorem F : RSFrame.finOK 52065385000000 52065386000000 52065385998136 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514104510515515101154541545414555554514155105145154551055114044144045554505155054555145545505555554115115155155515545545515554555545115555555555555515555515555555555555554155555455515555555555555155554555555515555555555555555555555555555515555515555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065385 * 1000000 ≤ n → n < 52065386 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065385000000 52065384991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065385 <= b) (hhi : b < 52065386) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065385 52065386 RSData.cov b hb hlo hhi
