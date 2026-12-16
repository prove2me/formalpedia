-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065255
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:45:13.681414+00:00
-- url     : https://prove2.me/submissions/a2b018d1-4d13-4ada-8ef2-82fd28190863

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065255. Every even n in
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
  0x807d450093c0800e08065fb00703c803c0825ef100016c800408346a300020480060801f85044388802408009c70253b080060804be300030c80800803c530068d4801e4374c80010080044301513880a808006a3075b28806601e7d4005408011390e591480180bd0b4000c08004c100525c801e0670e0003802ae9000cc20b9d801f80851a970000e882b20831c850007c483d8044ef400100800f0d0303fc8032a03ab00022082cf870000e48024030024001e0839a4f0003a88024080010d080015d026d0100069efebc008a521a600018049ad000246f78d8001408006b915304080164c773c006c1902b400ae084481f0000608032087f17700001c8012080007f0800647027e99004681a59c0078025b0c000208090370097288028080006b08001f72de9b9001403bd200010c08f40002008001bb0800301056e01001e08000c10a2f1c806408000df022254806e08001070c8d20803a076b84161a,
  0x1d3180072809c2c03a803123400220800265421b90807a09482c001e0807bd3000e608028080001308001b742ad110050028870003a08000ad25d82c803608e205d000030809c0806ff701a3b880363035dc00aa0830080198080008b2981c88036081cba70009948006080007108002e30527b100280800035080056504f1a1000e0b7a04000a06e67000060800cf10e61cc803062049c000e020158001608002f502c34c805634bd900028081c49300078080360819a27000b3480120424b0008a080002b0a09ec804e05d24000c80802f0901e4f080de08004eb003ee480fa080018505910080480800035080019904d5b1036809763d70000208006080009d056be4801607aa780048a48a2800501561a80040218cb80164080008902e73082940800269010bc8800a08005fb01e8948042319c50004e08287ff000084804206d2f001220812adb001d8c8010080094f36a3bc801e023af00018,
  0x74b3a4004e05a69000482e12200006080a32b0026948006024b8800687784f80006083550d000044804208004079d35c8805403ab8000240800d2d004fd880181aefd80004b69a0000840801777000bb881861881fc0116db8fc0005e083ff59000084847a0952a3d0000308054081396700028880080800b6f99d2e88070093435300001880bc08000a30307008084066ce80064080179f004890805008068d7003410800c0808d23003d48803008001eb0800241011229001e63fc940078080315d00ba4481240800a570347dc80ba388fb000360809b9f000a2c80120a00e0000204fedc0006bc075000544fe658007208003d1003fc480aca7cb14006c0e37e4003c4cef8400605bd37c0008192f74000602c080003608242bd0000c4802e08596e9000108803ea4bd8400960803ab7001e5080900802e5b003fb081c608154090000e480ce,
  0x807dbf00076c800a983b6800b4080138b03f750803608033c100096c80081bdbac0078546964009c080014b6f259480c0080065596215c80b808001751726748012025ae8001a03699400340804e0b000384804e0801ce101cec080b602289400360800295013838803c08054df00c770804c08000491b9a6880e002dd88037808028070030b882a09aefb801f21fa72c00065935e8002208000ef1faf64803c080229d00d2fc80380800fad2059c4801010a544002462102400080808617005864800a0d8e4000180802ce301281081140830fa10002888060080130d168c48804208003f50084e480200802bcd0047fc801c0b0a5400480802cad019c8c800c08000fb08002e303488500420800c5f7aa300803008075fb016aa0800c08006f70047b88026032a5c00a011e56c007a10a9780064080007f0cbac08086308a4c00e208001bb01b7b081ca8f99bc025203dee80136,
  0x8018490009b8802a06cb84000a080004708001a50c0e710086080ffef0004ac802a08013490069508030980150005a08010e700772c805444a88c00ca1ba860004e1250f402a608002ab07b048812e0511240024028bd4000601b6b800180800aed001a78802e080316d00665480140804f2d0003f48058083352100039c809c08017e92917bc817c41d6bc00840800c6d01dccc82d005bdec00f003b90c003accd12800667de16400260221e00016080040700a26c80481d0dcc002009be04004603c4c8006c44a180001a080016102a08c804c0801567019f2c80140d7a9400360de020008e04e69c00c8080762100026c80280809413002904802a2d0510002a0800223006fe480182f2a1c00900801181011934833e0804a45005b30824a080011b0b6c1c818c023394004a0801b230008b080845d9e18000a0902040014,
  0x80275300431880300800679900058801205a104000408970c00260800035221510801e5dcb840028081cba900044481f40800071080035b02d9ad0064080274d00177c802a045b4000140807fed00906880a60808a2300099c8032029b580120035ca8004c01dcd0004e080026500849c82900800955005b9c81f6170ef800140814dcd000140800aa59984001208006853554b8804a061424020a0c3f20001208098a700392c804c08002d700978c80021405a00064080958004803ddb80026904a84003a5e5d3800601076b8016e080005908003ad0835a500500800d0100e0ec8106080010f038ac08006080d1170001bc800e080079f03ed8880640953700026080d4e10001cc8054590144012a0800dfd1b66a8805a084b1eb000264806004623c00d20800067080013773161100180804a5d00054081e0222300026a08236030003fc80201639fc001008000435d7bfc804a,
  0x2001c010e080018d06de48804a06cd940058080999b006f9c80020803341000c5080f608002cf017354805408001f7c86c24809a081d1fb0000a8809002a9a8003e08003f1199e1480be080015d011bb0801a080167500715c808e2f90a00032c3454400820802a9701c698806c03af2000200800bfb017ba08246080029500b51c820e08001d3025b48825a0801d5d0048ac80060f83c8002e04d21400ea08f8fe10000188020080051502fa58804608001750ba1bc800228a878000c0802f4d007460809c2bbb78008e0801c27000aa4800208103e1000878800408004250be980800e0806c2b018e8c80163dd89800c6080686900260482640810e53000324808a08041f3024d5080300800713a6635080443d8568002408025310032608072080091d30f8e480700807fcd000b7c80d2081a1010009d883d20231e401040810a7b0013dc80360810327000c2080242c75a8005a0800821a8f5bc8018a983bc0066,
  0x9de344017e127878021246020400fa08006490c88b0801a0802033040a248046080041b00627080262565dc0226080637100ff4880d421fa70002832f6400026080cfef0016fc802e0327d800f0080fb2d004ed8800e06150400040831fcf00036c80d822f29c005a137490001408170d5000e18803c08003b900f3b0801801d6200150214240003408152ef000438806e10bcec000c080041b0ea6d4801208003590049c08082080baf1000a8c80200807efb000214805a2e9228000c023f900316091efc003c0800b11003774801a248df8006621861400a69339c000180806f7d00327083eab08a7c004e08001cf01b96080200800cb3004c60803621fa7c00d61695a800082c283800f46aa190001a08112e5000104800c0396a4002a085f02f00007080720ca6f4003c085cbbd00022c8036080a7b10004a8803a,
  0x77f40000c1798c80014080089b154000805808012410084f084d008006ad0514f0801644951400481195bc0006765d68004801ecd8006207fcc400c00806ae10059fc803c080004908b4bc8060080024b18abc4804602697000144dd4a80096080732100ddec80360ed4f00016080341b0026f480147edc4c007e338740001e080591b00bb94817208356d10001e080080800e5d00793080ac03f138040a09b3bc01140801d21011c9c81080be6940172039c18004e1025c4005a0c7db801680367380008080024b06cef8800a080d6a50006cc80182494a4007408016cf0d1984800a22a80800140ea65000360847def0000f480ea14fe90002208008713b1e7c80380803be1002b4c8054043e14002a5ab00000460c2e14004e1296a800a80800e093fa818805c01d0f0000c08021590e1d28808a,
  0x1a68000c017d700013e552ecc025c56d77400180a785c003802276c00040cf84c00ce08000ef1744d88018084e3c1000148803c06fe20002a8747a4000a080a229000438801812b38800c202e3b400460638b8003c0249c000560801db3000cac80280535a400ce084e353000118807208008ef10d294812a0800f6b096e7082b80f01800036063a5c006208099e5000af08018080476f0006a0803c09fba801fc080057700531081e8166de0004e089f5c300002c800a07e6f0007e15933c005a0817e5b000180806208058ff007aa4808208002cf1ad5e880b016ef280004080232700c39080380803d1f019a60800a08053ff01932c800e08012970071f0801c0827cad00025880029d86340174dbbac400be191b50025e08020ed092acc8008080047f01024c801e96b678002e394efc000e080594b008cb08028,
  0x26f6b400580869ac003ecbb3f0002e03eba4006806cf040030233aac00180a8c94009aa92600002008002e7007940801c080089f08b788801e6f141c000e0832845000170803c3de358001008001e700a548800204890400180b53f4000608003f5004628801e08000474d1aac802208005bf2ad4b8808cafc7c00096087e1930000748112203130029608008418dccdc80280806fa3002db480a83d74cc007a0803a13003a7080ae05b12c001008033d3001dc4812c0800fa7020f1c821c080babf003444801208016d3004f80802c08011d705841880480af0a800540800527004e5081ae02310c000208e19730000508052080ce6500177c800802f8dc001e01b620001608001df01c71c80de08001cd01e9788032080939500891480280828b97000084813e0805f990036788186048654008008053fb000604807208000650a2638802808006fb0032888164,
  0x68dac002e0800151080018503f9a9004404a6800028c69ed00002148354001e08098150072b08078038e00002208d83400240802db5002274805008c202300001480220db810000808073df001280811e080648d000624806e087786300003880701ea578000e29f9fc00120393880046021e0400bc01d54c0130080b9b7005f3482c4304e0c021808000970cfa5482220800049080006d05051900240801d7b000820805a13126c00400804dc9015474803c2c820c004202e3b000680b90e0000a138504003c08041f900132c80140801271003454805869993c0026083620b0003708142080083f17be9c801e0800b2d0378f080140a896f700000880480cb58800060800d0f003aac804e05417000160800e2100120c802c08018350248e4806c0b8a1400ac0d60d40300080071300752484c208018770b2368803603140400060302a00002,
  0x8006533bf49c806e049d780028877db8000210e424003c080ed1f002c9c805e144ed000e0019f30046e0807ead005374810c06e58c002c02752c029a02f5d0003a080121f015834803c08001cf019b0c80240800607d0bf54800e5485a0002a08084ef000f14809418a9bc0018080452b016884801e096f20700001880060805a7f007d1c8032465bf80064694d40004a080631d002414804680046000060806557002c3480420800869018b7080240843fe500016880780801f67039a0880140804205013f1080188cef00002840e6f0001e6daa3c00180328ec0006080025105d588801e080836500513c800e0800e2f0376a08060080033500e32080220801795000c9c803c08023030197dc8042080016f048f6080120234b40002441f5800dc02c40003f60800509008fdc818079e60c02000c7656300000480f0b4070c00f4019aac0074,
  0x1fdde8002a08004811859ec804e080480b0224c8801c080067f005a00803e0804e8b0006d4816008009593f0fe48006260b38006235c95c0004080018d05925c806c03f264000208000c774341080e2080167500c48c816e080d4f9005970811402b7280020dabe38003c0c5a1000280835ea90000c080d4cb09480004273ab0001808014e71479608042080e61b0073ec80382c933c003608017f5000e00809c0ad26e900000880720248a4001e080134f0212f8800a080157f015dbc801804fe9c006203f3e0063401e5b803020801f0d01720c800a0803df30278a0801408004e1003388804008000710aed9880300801b4100a578801407a210000c0812409000158803426c5b0005408000b302b9388060c13fc8000e01ab0400222b1898005a0800455058ac4803208a29610000b0801c0808d41000258802a0800ce50060fc803e02f54800180742880082,
  0x8008530231fc80500816abf0004fc8072080098f0318508042086bde30000ec8006080064708066084320854ee1000044801e0800b2d01ff008004080b27b000e588024124650007ea52ea400e0045dac001c0801fbb0386f480bc32236400940ed444008608009a302c8f082b2278e64007e0813391000110800408003b30e9028800c0960f7900003080c808003a1013a0080104570e00072080016784dddc801209f5043000018807e9b6d0c002408006f705c64c800e2340c8003408024fb00483081340c7918000a08083b90035dc807208107c30006f08032046034004e080109d009290811a0802665000bfc803408031b1006834809cdb5cf4010e05f64000c013b54000c654126c0044080032b79109c83e808023bf00093c816a0803cf7001bf8800c0800a7f329f90803c08066e300068880305ef808009a062724000e385538001e392f84005a081533b0000e88018,
  0x8028f70527c880dc080032b1001a081be08002a100bfa4805208003596fa44080308183a0001e4fbf3c003607d50800080813b890024288006085ec8d0000bc805248feb8013a079f840090080006541ae1480dc080558500563480b403a3ec00020803d2d0017c08066083435700061481140800c5f025b1480d6080020b01ba20807e656034006608024f708d4c8802a0800bc37fcdac8026027f380004080028308002f900a6b1001a0a765c008208000df08001153ee42900f834463803ee080281300237c802601a7a0002858d430001a0de22c00a2080dab3000f28809a11a1ec002408025bd022d948050d9303c003c0808a770001cc81cc080448f03cfb4800e080bfe300835080100822681000870806c0800d2b13a23880aa0831693000074802e0e974800244b8520000e08016f900365c80365d3d280112085a085000144805c082cf7b00047c8004080118d0a84148056a0c6d8000a,
  0x88298100001c813218a94802341f4fb000b8034b600018102510001e097c93900000c80420308d00006081a9510003b4802603b2880012309c74001c080019901542c810803fa1400f6086e2150001808188d30e5001b60802cb702b244807cc5049c00022af298002274b5fc00420808fab0026408008080286701d950802a07d11c002e0801dc502aa8080b4081f7e9000bb8802001b0b8001e2cf0440028046254000c0800b5d00993c803c08ae08900002480148467e4002208000b50aa310801a35262400b808275ef0000cc811c084c4210000d4805264f530001e275244003216d650001e082cfd70002ec82e00800d552a8eec8242288d7000469ad1e4001808002dd00638480020588100022080e0e3000c54803802db6c000a06d248000608006530062ac800c0801a03000e34806c100000d20f904804a,
  0x8010e700117c803e47475800220887bfb00006c82481b8c24007c0a0ee4038a081285d000738813a08006b9005d64805204620000147b8f98004608013f300264c804208002235903588032be1af400fa0800bf50a6d1081b0080690b000ab080780864099000060800604be94000e084f5e5000068800602370400cc0f178c0042080232f007f70800c080016100f0c880cc0800c31015aa080060800cc70d15c48052169a7000023fee6c004608018e502b1a082ba21679c02c40802965000c1c80ea14a0d0000449c608000223b874009a411030003c03d2d800ec3d0b80016208001a508001df015a850018602b1c00ca08006f1004308803c08000ef09c18080180801aa70048f0801801d460001a080006d0d73e4805e8e9fb0003c0800623a2d6f880383b9ca8006408013bb0b628080aa10a72c004e08016b500295080d00802e33001d10804a,
  0x2d154002208758800ba2b175400f80800565007034802a08000b51d07408022080024b16dd3c807e08025cf09ee80800203b96c000a08024cd06013880845007600114080059901f6f88012a74d5c001e080062f011b38835c12f8600090069e0001ec061dd80226132a5c0060081562500021c800e0800097029b008028082ab530001b080120800c0701ed748024aa061c00380800a57001864802808001a5008bbc8024087c4db00003c803008035b7005cf48078555f54001408012af078a3480060801139002a88800a54cd1400800803db50016b4801608001910572b8802608009d90145ac80ee087740b0000f0806e1a5b440052080692f000630802602a094023423b90c01300801c330089c4801a177f08001012dc98000c1fca1000625dca3c00180ba97c0028080150b0214a480260802195039dc0800608005290234f480040800c9d34adcc809c,
  0x75aa80018083a849000128800a1538ac00540803c5b0081cc80720800cfb012fd8801a44c5ac002e0802da9096eb880180479e8002008678b9000028800c01f3a00070080089b01b3c081dc083848b000118823e080008b08000e301ca6500186bf0f400320802467000db88016080286100146481202eb45c04b003786c001a080161b028198800631cf5400220818589001188800e0c728c005a080590302547880480800db70020a880120800cbb39d75c800a08010211c3a108020080d5310034d0800408005cf006d98802c08008710042d08016414a74003c0803ebd01953c80260800745188780802408c91970000588018080c0b50023a88004080024b01620080d840d0700302124c5401aa0800869002ae88072351c6400fa08000a7027720804808009d9d8a950804408062db0008c881780800071223d888218080121d00f578800cd61e300010080c8cf0077d0803808006bb0122c0800629b724003c,
  0x1468800366077dcc00020804e790104508018080ad5300b38080300802cad001fa0801ec94a74002a080940100ce308096612bec000608002b3a64078804e038b7c001e082c35900088080820828b0b000174803208024af0013e880b81401780008080c59f001c48800aca1dcc007a08010250010d080280800071080008331dac10020062600000a0800bf50021cc801e087150002c08002e7017fd880180807a650034b881060808acb00384c811c08044bd04712c802a0801d09001c7080125587c400540812bd500163c80060808da7002158802a02b5d4000408011c5005454806e08245b100008080041f8198012e0811d650000dc811a01d2e803a008001af013a88801e08000ad07380c804e1c03b000c822cb4000280800a610042f0802a0806d61004344803c028974013a0803f3b01d3508022080092f455304800248ff08003408000c73e04008042080077900255c805a080065b1927f88020,
  0x1d0880098081f2130000b8808a080183700c3dc803404cfd40020114484012a9bfb08004448a5d000280805381006ae08002d1e204003408000b307d91c80800cc37401060800a1f0716b8804408015b500c6e081c208002cf0692748016114210000eb39044004c08009d9014afc8060065e8c000808000fb0321dc80a6080217d0f7c2080e00faee000168c37b4023404560c007401e35c0034031e5400420447180054024b70015208002e7013bdc8012080f7a50001e88028080006707042880140801aab000f70802a0810c810005b48004038d6c003045066c00480945cc000e08011ab000cc880a01d803800a2080011b08003d7018f9d00181874f400260806a7b01be98806c0800b931ddc1080040dde38000808004eb02c1f8805a193b44003c224204001c04ccd40426080128f003468804e0818bd5000f3c81b6,
  0x800cf1006c1880180800dc706dcc8802004c47800a808027c10022b880be09c45c002008d6847000014806408b6f9b00003c80b43fd91400da075fe800884d30880014081c2e50002e080f408106af0003a88248080004f08002c5051719006665db0c007608201b3000390803803f40000040800c610d249884a6080219701d3cc8060341bdc00a60849600030417540007e05eeb4002a0800f4f012b108012ac6cd4001a5350a80018080004308001af0635a900e20d09740038069794000a722220000c080d1950021a880ce5ed7a4000c02ed9c001808163f100016c801003b5740134080321d046db48010188bbc001e080cd150066c080260815b15001a84812a0803f6700b9a0805c08009a9004408806c195730018a080003b080005914808d002c08000a708001c9098df50220327d5c00060815ffb000948804822d50801f208364c0038088c2e500001c811e,
  0x8012df275ff4807808000b5080075101cf15004208009c700a3388036080413303e67c80141d23dc014a0ec8d000060804783000cd4812a0822b590001b0801e01e954006e03dda800580800859002418804408001b742a1c0802e06816c005005df7c00900c7c6c02040800fef002a8c80420993b800f05a0e38008201b51c0582103650002c44d1e8004608001f307610480420240180030080017f08006fb00c22900240800af15aa920803808003590c2330806c099658000c36cf40000a089184002c3b3624004008024fb0019a4801e0352f8004a037b5c008a080103912e030803427c228001e08057d300758480d8080155f001b8480363a785001f40807c9300de38801e0892df500001c806608004d507cdc080c6159aac00dc14dfe402308ea58400fc080037708003fd00529d005e0800b931a21b8806008004091d0328803c08001673d6290803c,
  0x8867400b4080058100c87c806e33a528002e0804b5900030c80c62afc90001a0802a650548fc802e033900002008000c708006df015ec1001208003f5004f4c803c081683d0000dc80480ea0dc00280808db500f39c800c080406d000684802623b8e0002408004cd589b08800a02847c004208000590dce00811ccced0801e60802fed002b9c8172080010f080019900d06903c80800a8b048b7880a808001fd0831f8805a85271c0102220a800042c56e4c000a081fdb300013880a808005650b4b888048ac9ff800120990df3000024807e080036d4a1f18803c083430003e081526300015480161afb38001a0805d1900e84c800a08007095de280805008007730d33a0804c078588004e08003d100504c81a606b72000460802a8900fc0c801e08004070111a880300802f7d08a34880fc08008e130054084d65c38040012029d10003c5dd9280028080048b00c64880144d5a80003a,
  0x8006555f0b90805808006f700282080b008027ef003940809c080042702b688803a0292440024080178d00dc5c802c10de640036080bbf700054880940800977002b20800e1d3e3c009c286dec003608001517a3ea080180800db71e88d08046057234001e4874b80048080037701420880c01800007b2a478801e193f2c000c080fe050002f4801808031f70083ac816e041628056a0a1e14015e05642800522c5e3c00200800065080055d066d1d007205ada0000a058314007808001cf05e944805a1293a800780800be141bb188018080944b006228800c03123000060803b890357b4800e0800709011798806008001af01e938800c021cd000280e6d60003e39f944004e49f0a8003c080095f49d87080060c23ef9000004806684203802dc2eca80011e0800c91007aac836808076c3008a5c8214080062b003f54801a510b480022036ad4000c,
  0x8002c50394ac8064080640901c4c4801e15b748004205535c005436eb2c0038071944008208010211c2708803008153d1000a0885d20801c8b0048048310080402b00c66c80800805723000e74800c02a34c0016080030109f54080060801915002724800e080143b006178800a0800bb7005664804ecb2d8800320813115000364802a48ec90002e30ab24002a2b4b8000085f9470000c5a6f3800160bc4cc0078080328d00072c801a4f18e8000421240000548db4d800b608023dd000c94805803a1dc012858711400060802e1f05d160805a643ebc00700809b1d00093c87da0801e89001488802a0800f5301cfbc800808013af1f06c48016080017f080064d00f229009e0800517008aec80420826c330005088004080059503054080060800c7700386480480800be9015edc802c0800ac106e72c802808078850055d4800e04d36000040e8bd800420800ffd102e048002,
  0xd82c4002c198c4400102fe5fc006c02f84401a008a9e8300002c8084087a5c30000dc80040349bc004208008db00ae60800210000a7403b04802408002bd00ecec80048e8024001e083e7ad0001b080aa080156704b0ec8030081e1bb000adc80400800c11046c8c8060248f4c000c08008295ab04c803808029a70679c4804208002770104b0805a0417f4007c2c996400200389b400160756d800140831ced000250806c06a5b801ea08001f701e21c82240808047001814800608009fd0754108582223cac0094080006554a314803c2c2b0c0014042f140010366774002a029c700044052948000a61e654002028ca6c00640811aaf0006cc800c020dcc002a0800edb0d3200800e1dd704000a0802c5900c4b08032080c86b00052480a6080010f0369608014081b2110015e8801808011472ff7f880042c0040004408016f700e3a88036,
  0x2cce74001a0801d2105e360803a01a424002a024ac800ae36e4b4012e0801e4d00262082802734e001ce4cf43401c410e41c00e40fc8ec01d402182c000a083b761000618800808000b30c3998800a01d91c0024cb3cf400ba0430f800fe0558dc00240806e9500033480161bf2580026042004001c221e5c00380826fe9000134801206fcb0000608023450016c48016509268000c080346d000e40816808023f30268b0802a0e79fc00c2093f9801f008003f5441dc880080800fa30d7038858008000ef0800119011419000e04042c003013037c000a090978001408032f9027370804ca29e58005c08038c90029e0802a080991700f9dc80486ad89c003c080313900235c804e08009f7002188802a965af400c49612fc0078080015b03878480125554f800a40d79f0000a0454ec000c,
  0x9a128008c0800f4d0136f080ac086defd0000a88206080155f0d9f6c807c081591300026480142e4324000a03a87801b81070c804603e9f58000e083866b00029c80340835a9700021c801e354af8008c0801565000d70800a080042dc278c4800c0800d87028cd4800cd1b0bc003c08016e5003b64800ed5e3f8002e08c82c006e1a6540002808081a70077708006132aa4003208000c109e98080120808c1d00a3cc801e62d3a0006a11a744001a0a1d8800580800fa101252882121415d4011a0803a630086b083960800e2f165a3c82944a977c007808003f100419c8040080269b00098480120800419082758805408007513c2280800e08000df080025107a5f5000a08188330018f08002080353b016594800a08005a72229788002b6fb3c006c1511fc00a0096f3c001808129d900228c801a080b1650003e8800a01e564004e08019cf00cd68801a08082f100284c8040,
  0x37af0000a08b087f00003c804e08001610325e08036080035f00686480020821119000310802e08002f502afe480180271bc0006081458b000438802012df48002a0c5854001e080b0ed00128880101d28d8002c050c50002e0800d85085c14808c08007f700805c8028080049d08005e70074f5004801ba7402760807eeb01203080440800581005348800c22c0f0002408379cd0000e88048080016103630880d0726d38052e05e6ec002415695400025e8d1000d008000ef03c4b08050129490002a080d5490001648006080004f08000c1040a51003611e094001214816000161537440048193d1c001a08018770016d08016084eea100006c804e6a9a28000c080024b00b5b081b801a7e0002a3adb0400cc01c58c004608005090068e880204a8fa8004e0806fb5000854801848e1ec00ee08066eb00bb808008080044f005ef080060802a830007dc802e,
  0x80033b959f14804c0800d4f02679c801408018551de12c8082080a7e30044b880600809bf90089888006304fbc004a0986d8008208037d502ae4c8006080010d268338803c080064903aa7080660802a65045b04800c1134e400362000007080001d28f80140ea07a214001208008efb00568800c081b1630007b080024db1bc002e08787000cc080c7bb000588805a080048b080050b0056dd00182152ec002a08080cb004ec08026081819900041c803c0811e4b004b948046081503d00015080b6081b51500178480220803e330042c0800808008333813b08034081219300019880da0800f67027bbc8028cde33c008ac46350005a0801c8b063a748084080415904e0e480060d7f88001a020854003c0801b2f002ee480362407f000a613023c002605f6d801980800223084f58819c0802e5b03e8b08092080128f295834815403dac403600800f0b0e442c827e08001df0171888016080101f0a40048006080037700c9f08020,
  0xbf76001500800c2501650080800800611005200817e2884ec006005321401520829cf300016082045e14b80042082d34f00071c8034080020b03ff24807830f2ac000808031db00620c801e058bb0001c083934d0000a8802a02fae400c8080137b2c54d48046084f80b00016880141fbb2000a8080019900db50802e01a8440026080038f015ed8801201ba6c001881b54c002e0800025137ec88050080c739003278809608003df378ebc82440800a9700bbbc824e08009fd0add68820801f7e8009808008416ac498803c080003b51d4b08010083792d000570800c0800df310dbc8801404b370001e08243cd00010480be080aa59006888804a0804bd904054480301c14640016020628000e080944f0006c480340800445006e6480a2080160f02c0d0801e04cb9c001208005991e69f080301ea4700086080dae900019c806c4411b400720471e805102494d80156,
  0x155bb40028081d9ef000264800208121f7000140801e086994100008c801821832c004c087ea9700003c80623fae38002436527000421ba3b400186e650c000a04795800780800abd02e1b880a804fcc8000608008231e8c1c800c07281c004e0804e4f0307988018929268002a04d0c400500803c0103bce4801c14253c0078080059900a0bc800c522e94006c0ff1bc00240aa95cb00000c80182c0c94001e080b2010045a88056b478d4002e0803dbb02ea70800e128224005e08001fd0978a881386cc8b8009c08009050e67308098080010701a6c0810003b640002008019cf002080800a8cc10c002a0800cb3003bb88170080007f034f5882080803e770035e8803c08022a309e070802c0800d0f067118801c08002870973e080201a4560003a3cbb1400440975eeb000014804e052ca8001e085baa1000044803c0354a400fa,
  0xb9010000f8022670004e43aef4007811fc240084048fdc04ba0800709002f88800c0835b2500039080381619800040080006108000671956010014080e17f000c68805a082ad2b0000ac800403029400422d62580008164438007e01988c0006080127901af80801205476c002803e16c00020198b802800f178800c2c3d42400a6080036d00ef58803208008416468d4809422b7ec003008b775d00003c80780a916400260a23e6700001080340861489000078804408018b31ce32080fa08019a905121c80500805b970002a4802206c2e800429f264c000e0801d870008f880480803c89000a58803c1803e0000a080159100402c808abc14680062031ccc0012082214d001390811a080503501c87c853a08003d10046a880220800455117c0c81b80805d79000c048076080082929cb388018085e5850001f8801a086984000c080058f0fa6c4809c,
  0x8005d5034580804037ce00001e08003fd6a64dc80aa0204b0001c080043fc9b3b8804408006fb002ad0800438008800269fbbfc0024135d4c002e74cad800d2083962b00023480380802b31024e3c8096080022d0095388070157398005a1331f4004e0d0188013e04be1c005603b8a000225acedc00180270e400060802c9f05e320801a01c004001e046fd00064080062b009648818c08001e70249f0817a0fad7c01c25ffcb8028a03a40c002e3e338800cc0803581000b70804a0281b4001c962cc4002c04f6cc00ba08002f929a7e8803c3dff40004815193000067678540006065948001c08000c145c660802617096c00844df0ec006a1acb080068080132d01c17880120800b9321bfec81cc080096b09c93c812c0800971002d3c8044ca078c0022080280d0015488084,
  0x1ae3d0000a1f77fc001a1304680004080042d08004a9005401005608000d30bd0ac801608002c556623880025020dc0048080491f00032c80061b81b8000408006c5038280802c04f618007c0801bf707a5b080d40a55080082c74cac00e408002ddc6290480f208070870015f8800a0a068ed00000c873e1398d8000c080040f0305708066080c203001ddc803c08019db014f1c806060e3640024b1242400062605980002ae7ef4000c0a1ecc007891825c00823c36a8004208004b1024c84803e0805c0b0044c88010080f74f0001c88072a4511c0038024d7c000c17b7cc003084857c004208008c307529880180802c2f02e4f880cc2d68f002fe126294014001b8d404e401b15c001406b83c00165aa8a8001208001a50e4f8480020800da304a4d080287be880004208022db002004801408060230055ac802a,
  0x80197917b91c8034131d6c004e08449a50000c080c82ff8300034080595d019e78803c08a8d000260801af30065bc82920801d4b0014a08020080006d7fc9a0821a056bbc04da0800b9b03f2e8c15c080085d13e480808a0800d851534bc801a0800c890101c880121966ac000c08074ab0010ac800433e79c0002be13b0001840ef40000a0800dbd00440480300801feb00b91c8020afc7a4000608000bf08000d3405101003a0709bc005a7d0628000e0800b3f052a9c8012080a7bf002eb8802a080086901df44808208000530800065045e41001a0c871e900000480063fb200003a0953f4001401b76c002e0800281018e28838a0804d590344dc8014080022d018f5c85e208001330d3ce88016080066500474c80080802773089a4480520397f8005608013430357348010330474000e29354000520800bcb3b8b0c80e4b4156c0002081190b0027b080341b0e88001a08017b300b14c8072,
  0x80177b0099cc804e04df4000142ab8e800820813483001c8c80303642b4004e0800a9300e65880203b7ce80084080134500f8508096022f0c01fe080df2b001b8880a0057ee8004e028d340036056fa000308a7e00002a0fe9c400323c87e80046089950500009c8054081cf990000848006025b78002c032ad00088080094f008b20801408005d510fc7881120802405003234800608028ed00cf1880f66e607c01c4080545500043c8016096af0b0000188008082952b000bd880120800305803464801e080009d02ffa880700a579804683084780030084483f000048801e080082702aad480141f3b5c005a08006f103a3d08154079398012810e908000646416400ac08009fd002664803e080021d01473880d807cdf8000cc37c300030083aa8f000410800c156e0800060801633012754802208022310e311880300800eb10013388002,
  0x80040f007bec8102025e4000f40cf048042c0806c5f001980804e31518c004e08002ef056a488014083caa300056080344aa58800500800083032078800c08000250c40008030a53ca0005e080044900543c80a40800be9058e74807c080124101ade480620800167020da080128f8de4005208011f502c35880bc080042d00c4a080340801acf00d548808c080035903fb60802a0acab400460802ed3000540801a08004cf1f619c8132028f580012d442b4002a08008690272f0808a0bef2400122944d8004008000c501a2f8820c0801e490522e080ac04ed68000c0804ec1024b10801408147910002c8800606d6e400700b53ec0098080051101a3e4803a0809b9f00e538806e3052dc002807cb3c0048086527b00005480c60800089251610802608024b500093480280800623006d1480783c170403020800cc78556e082460805d6d00035c800c080076d028d3c804808046df01c5ec8028,
  0x801b55026348800a092efff00000c804215b7f000980800cbb01478080b24e600c00c208002f9005a68809c080fd2b0005e080421c012c00240a715c00a210e0d000c64424ec00160501a800b60801c8b04b304803a080332f000d688044080025f9b8b1080e408010bb000f588016080357d050604803e08004cf057ac08034a99e18004208000ef061134802c080671901dc5c806408002f913917c80060c3ac8003031630803300bd6480140080014b083198811e0804285000bf4821e0800a85011cf080ac2d93d8018002512800200b92a800540b2f9000100811da10000f080260803173002d2c805e08002dd01711880140804a030088a0802e080108544f394801a0810bf500047080540aa211f000008805a215a44001e02639800160946ec008a0800b0301e768800caea1a0000c030468002608070e500058c806cbefedc007009b5140200,
  0x8043e1005aac866c0800329080035f02160500ba13e760004694f9d4000208000a308001751f2611001e05909c001810d7bc000a08011d70a86f08006080033b08109c8030080014b21798c800c1809840008080b07d00168480044a5794002a4d72a00012260f940002080010f2581488054378370002209327df00000c80625d12b80016080bc4500158480a29c5aa800120800c4106882c801e08085db00c6a8800602a5f4006808792cd00007c8592080062b0176e88140080008b08000bf1efe4900ae9b78d40244ad45ac002a8a2340004e080007108001076b24950008062ad4001e1454380040080a24300082880120800509011c7c801a08016c3063a00802205fd2400020804855001178800a0803f8b001c4480a419592c006a0af72800082128280042081c8bf000a5480720819a4d0008f0807e080d099001574806408049e1012e34804209d85fb000018835c0a279000e4,
  0x8089db000a1080ba31867400185572e40028053d24001a080033d00a328802202223c0032635960003408009c70082c880181f68d80026080676f000f04801608f2d6b000030806c080457d014538802a080025908007b5009f5500740802d1d02aa948034080480b00051c8008d8771400540810345001564802e42720000480802135015b10842c080062f006a68842c08ab0af0000c08072045444001e02a2a0003808009ad11afb0801e1086c4002a37172000780248b0004808001a301ee20801008027b900150080384bf5900058083a8a30000608042080015d094164804872711c004e08003df006870802020837000300800f0d6711d0800c01bb980096080056506f874801c0a0cd4001a06a1e000040801981017ad8804a08316e700054480d0080139f08ee5480140801b3b00367480ee0800095080011b4eaaa10050867500008803c3900036080012508003ad014db5008c,
  0x800f1700c234801a0800b47005638804c083d8610002708018080013900eb2080740840a53000338803c0816dc50002c080180c5e10004239f0c4001e0248f00004080026900adb880722bffec001404a234001c32cea400360800ad9009d68805402295001ee0800265021ae480d008014b70133bc804e08004930256688150080037301f638808c08babe3000020806008006654f0f6080c008003d729fba0801208000e50c8384805408737401080800b990047748124109adc011007d464001601ccb00050080b27b00095080ae01f7ec002802133c0066080044f0039a8800e08518ad00005c807e08030a9001540802207f0d4000801eb0c0136174d800038081ebc90012108004081972f000e2880800fea88003a264f54004a06c40001b00800aa901876081a208025f70029ac81860270f0001208008530057e481d006a8140126080082920d7c08168,
  0xc124d4003e127d2000180ee79000105adc50004808fc4000120803a79023c1c8030080022d08002f900caed000c080010f01467c801e08000df01c45880360b3ab40018080014b332b8c80a20dc668008a600a8c003c53bc44000c0293c40068026fbc01a408030ef010574810e0893f7f0000708022080594b00e4548018247e9c009c080534500035480de08018f50b39e8805408022030d0920801e08004456a0a64801e28f518005a30ec640060080055d0ae27c81220801795016f3080b208045ef00045c8032082542f000db880900812763003d78803c08004fd0a50b0800602e634000a587fd0000c6439f8001e062a0c001899bebc0026080041902c4e080460801d71000a5c811608001a5008d6881fc08004090a6c5082e416b1b801740800f6b05a640805259aad40206080026b07f7b081480bbc80003c080010d0cb26880060801c4b035b448030,
  0x814a350000d88194020630007202f884003a063948000808007e101dd8880a6707244001a08052bb0132b882320808617001d9480441ccf640046af16d0004a08b25eb00001c836a12574800200800397052468803a43c9ec0024019a040018143e2c000c0812fa3001f2c8002281c00003c082e001000068805a08005ad326ecc809c080083f01a614800c080110500125c8126081b71300008882340800dff001b50800a1f75a4003e0800377cea2c080460af1f40036083562100004880080a4366d0000088046081e6400960d1b8000f6083626f00024c806608000b379a298803004b8b80104162d60048c0861c07000178801608016330186cc80180817d710006b480240868ee50000cc80300802665000e7c80ce080768b0003388016080003d04ea5c80145426bc0076240078003e26cfb4015607024000849310b801320802bcd00350c801c,
  0x8003010517b0814a080048b03d05c830e097b61b00002080240802b55014668800a080277f06b01c8014080062b8e59a4803a080246b0a4988808c2000007605030800a051ffc0050086f32f00004c80240801da7022b4c8012287fb00016080005308000b5110cf5003608c249b00001880fe01cf94002e0a224000200801b7f000a0080b4027038006c170ec00028019a1000d80802a1d06abc08144080469d001008834408007d3021eb0800a080122900411c82660804fb7007c90801614058c002c0802b3f01507480183089bc00900801df5000b9cc10e08019810017608010080202700f0c0813808d9f000020800dbd01e48480340618e40018080647500741c802a0800025080010107242100080940d000360800e6b0154cc801c080033d3a78d4807808000b362a5ac800204d528000603910400700803a2b000dd48014608434002a039c5000a05727f0004209dcfa100000c801a08179db0002388190,
  0x4b884001e15f6f8001217428c006ab12d000206084195d0003f480520818697000b7080140227d800040804f6d000ea0801a08046810040cc807e1171f000362311b4010e22afc800d203350c0036084535f00024880229d94f400063bc7d80098080010f104ca880640800b6f015630802cab8af802680800d1300b56880a408eae000302c2dc000960801dd703e17c8052080014b1cc47080e408023f9016b7881100e556801660800829005d9c813e080020900ec40802ac9a254000c0800aa9005fc4826a980100001a080029501208c80160800d3f0216608068080655300f4708030080010f08003f10265f1000605c69c003c01afec0004093b9ad00000c80260cea68003c9eb2e0007c16a3880056080229d0da8f4807216ac080040080276b0014588002619504007c0b9a84002c081466b000e44820e080025f2a3558824c,
  0x800241024570801808000ad125a00802008002953eecc080dc0805675000708806801d69800be0802e3f00597c81823e9c48000a080003d0c1e6c805a0a2b70008608014211c19b4801e048ed8004e06248c003402e95c008a59055000ec080223100779880c40801bbf0143d081dc02fd2801a2082f29f0000fc803c080178d003ec480b6083adab000410810806cec000040fa72800740dac900088382d4001580816c4f000850801808001a30b6720801608000c708000e595a45d005014da0c00840804735000614808a08003b901d2b8801608022250ac6448038025a24002210873800b60802d9d0004f4803608000a341c9c0800a080eec100048c800c0800b5101728c80e40371ac010e01cfb0012608028ed02391c80c608007b50fcaf8802aa1c07c001a08041f90096d0813608010a50470ac83722e6800002a9043bc005a0ac278001408002090aec70804e,
  0x80013736e6a0801208045ad01faf480fc2997fc0012080024b00816081da064ca4012612ee20001a025dd400120ff2780024045a400072089526700001c8006080150b004a5080280800035044100802a080068300b69480260802eeb0010a0801e086dc3700002c80460807c37004f98813808010b100115880c8080463d007558811808001910128b8834a080092507892c815608002830822c8806a08001df078c6c8020080246b00375480240800b230042ac800405c0f4000208007e135b3c0803c08012df010ef8802e0800fb5003b4c803c080035500c9cc8002079ff003581166400018080044f0a329080060803ebd0022d4801493bd44008209e358017c080064d003e608006d6b8cc000a1fa94000180808981008e5080b0062710009408011470382088062082fa5b0008d4800a08004270a8930808007d8f00072080032901b1b4821a0800061035fe8820601c3e4000a311ce80024,
  0x800f2500102c85ac02e5b40020233dbc000a3e7a6800060802cff00ddf48054610f2c00080805491005dc480e40801e0100080c800408014cb03ce34800604d328003002ad38000e79ed9c0030080a97f00017c80c0080403f001634802e0800617002be0801e0b0bec0020022a74002a0cb950002e0800cb504acac800e08083e9000b98808e08029e90880bc800e6877600024035968002e08062a5000834802a4345f80002080067f37c0dc80640609fc001a08013430053488040080036d01297880120800101074dfc809e08005cb02cb28805a080230900076c802a0801e8902750080580800529002df080ae0829afd0002ac8324080413b0015e4845008068390005c4807a07cc28001208472f1000124801208340bd000230800c33e6c8001c080007f08000b3034081000c0800139042d688008080015b0a7198800c080156532914080520990cc00ce08004cd006e008012080ffa900269c805e,
  0x8088cf001f8c800c0419c4006e0800bdd019fa0801e0800e1d0347ec8036080364f01efe8808a0809635002d1c803cb16cc4000c080358f0062548006b24648001c3121500042084068d0001d480d20800727009a08803809aad801b013de28000a05e20c0066b08c98001808010390258a88006a1e8e400320800d1300c2c8801e080050b00514c83960801f4b00757082e00765f000060801c73005a848032080f93700038080460b472c00d20830515000150803809f6a0001e080059f006e3c80160830bff00037880a216c7ac001a1c52000004080351d0088388026080097101709c808826634c001e08009eb0070e0803808080e10162d08004080203300c7f8802a0800d81018024800201ef70005a034144008e07dac0000e081c94f00139480220800eb7044fa0802a080894d005d248032080169f0062a8811e06129c0026080028103f860806008001513adaa082fe,
  0x3a768001cafe330005cc577a8001c0800f5b02b5c0800e080078d0060bc802808087c50007d4801a08007270064a0808a080014b307f54803c035b6c004814df5c001c0821f470000e48038a8ecb400fa1899180122039c9400e208006f77d5aa083ec082eb6d000a58815a70362c00140805dad0018ec80040800925012e0480c2080180702f86080340808eff008e0880268457940124080016f00a9ec800c0803cf10009b4802609fc4000225794d4006238dbf800ca01d52c00320818bd50019c080220806a930012cc806871b4e40024082644d0001e4804c08098f500129c801e08000474995908038077ce0001e7f2fc4009416c6740042037cc801e0037d2800f0154968011c0803d21006b208190b8eb4002480f643000ba08965cf00001c800430c80400061575a800480800047080009d0ca0f9008408019b1002310807e,
  0x800f0d5ff838800e08029a10392e4801e08a5dcd00004080060eeea40010083307d0000e481341b3094001607998000260800fd9002dbc80700e8cbc005608010c100c4b880c00805b87000ff8877e02538c002608025ab0007a080640809a91006f7880240802c23035370806c85be280020080f4a9000d88800422da90001e28fa04001e0734b80020080097121d888808a02212c00100805e4500e54480ce080003d71072880300351b8001808076c30004e8805293e2bc003008236e10002ac8024029094002008000e90243c48028c6cb7c000e4353e0006408003b3154728802c08018ad0b188080960801e6d0217048100082fb190001748158080086900484c862e669a68003e048ca4002a0800859010858801808003fb01de7880340850eed0001e0802008004630039e0813c0649f8001e14211c000623baa0005608051f701087480400a9fd40026,
  0x22d880074080188f10edc0805402fbd800424f098400180830bc001e080565d0022a88042081460300071c801e08094e100cb4880280800a61003e58808a080283f05da74802a0fd2f0000c03fcd8004e03eea40062080076d05063880360803a87006454803a612948000808010a50699e8802a055064002a080517901dc60803c125d880066ca904c002408197690002bc805a0804e2b009e20817408046270047f880124d600c0262080050b0386d080360805671007fd4803208022f7122bc080100811a5f0001e0800c089f895000018801a12d6f4002e2932f8008608013af01ffc483c612aa60033a0211ec002606d66000100f60000014080089b002c488010080401b000ac8800e08003050d8e5480400800da3025824805a080013d1bc048802a08003dfa893b480080800cc700293c802a16f5d00012034d74004009b748f00000c803006a914008a,
  0x8af58008a0351c40022080076d005ee0809c0218b80014080112700e9c0801e56d48400641dc4b4001e0802597025080803c0801e6d0061f880305d8e98004808030b90037c88110080298f01e838807608455bd000384806e080143b0037f0800a378c3c00080801619009194800601f0000078083abcd0005b0803a07791c016ab8040802040800d69029a40826a08007c905c9b481c216f708002a080012508001fd010b95007008000b5080010106e07d0008080891b0003348004d1a47400c802917c00301a947c000a29c4d8002a08003d104449c806005490c002a080032b033390802a080061f0c0b94805429b2fc005008066d1021bfc807e08e3a8006408805000120806f650030cc80300800e4b019974800c080334700f6e48038080b1a90010ac80102f8a040006080986f0019c880620c4af95000004825c04e4a402a0080836f00084c83d2081b7c10006488048,
  0x8006231adbb0802e08064f1002e2c8242d3d390000609b76400be080276d02d498804e0805e27025b6c80fc0800d130ed4bc801a0809c9700bfe0800c080013703cd2880240800761149300806002d340001808002dd0f51d0802208008230029dc81f40805ced000de4810208010c9527ba080f4205b7800bc0801d99044c808046080056558c89c80620801cc905609081120801c550011f4836c08028bb00c864800c01d90400060800a8b0038d0803244f2cc005a09c0f800461ae7340002020a08018a0800a93016c8c800e067ac800061279ac0028084aa350002ac8006080026504263080fc080630d000a3880500802cdb000a58802808002a1072f188078080059f01ec48803e38da8400060877dc7000190800a0800a57002ae4812e080152b17680080a644bbfc0104088a7df00002c823e10971002580800d0f009a80801e37a754001a08dc4d5000010804218e954006c037144001e,
  0x835545000844802e080007108001df059c1100440808d41000748801e0661b40028080017f8cf81480d87d9cac000e0801e4d0066108034080a099000d08800e08012970021748052841908002a08131dd002c948030082ba5d00012c801e1a0fb8008a080149f00339c831208012c10c84c080b00800fd9152020826208000c70ee32c82dc08013af0a6ee480262a1f480054152450008204bc54001a0800b2314a6b8800408009f5002190802407e888001297a5bc000208034ff00b2c080120801b3700159480660804fdb008570803c457e28002806772800080421d8002401ea30001e0800f072dac6480360822e800cc0800e350017f080480800b7b004fa08022480fb401040545cc01ea21294002b8081e17b000450806831b80000160800ddb0c1fd4800e080b179005018802e080022d08003d100ac45008a080036d00508880780802197020d488020088d42b00002880d2080280d022d6c8072,
  0x2c25400cc080410b02c554808a080ce4d000fb0802a08000d30ce6d480f419947c07c8080050307b8f480020810e17000220802808001c9044a908062683404004608001b763c54080023f2404003c08000ad0be10c80060800db701553880a602b47c001e080015d080022d00aa71002c0800097031e38812607ff9c001e0800f6b09c070800c08004eb0060e8803a02c19c000214bdc00006080aa6b0001548046080450500ba18804e08156c70009b4800204e728003401fda000200804679000d60803008011150080008024082b225000998812c171220008208008bfbed13c8002044c7803c0090452b00002883ba092a35d00001c80c40800e09016ddc8002bbe20800a6080006708002a103b1fd006608001b104c2c08078079590002c080680300b558807e087eeef00008c801899e264001ccb6d24001231f650001816af40009c08004cf0059888054048d20001208002d7008cf48038,
  0x8053e9001b18833805919803fc1506e0001c2f24e800080ad5580040081066d0022c88006080cd250029948032c79538000c0808e7f006c708004060d08007e0803daf0013ec800c3e9c94001a0800e75002900808e2a88d4004a0917a870000108022160704007e02aab0000e21911c00be91c72800ea0860e89000054801473a32c028c0803091030aa482880800fa31e081c828202ca9000323a7c24002208030fd046ba8802a0803c43002094805046b16c004e08000df0fb168802406b1b000304ff43000241045a800fa01c89c0002050870001c03811800500802069000cc880229eb5cc006e0ada58001008005fb894288803c0802e2d00f72080180cb0d000e4080016100f1688008080019108001e70366690004648c90002a08004cf0151748008086016d000034806002e45400461965600002,
  0x815001002e50800c080010f080025100f8e9000e080040f006904805a080c2bd0001588004080023b076f80809208004c1008254800401df34058216f890003608043f90003e48002094a60004c080163320c9e880502b7b18001e0800b6595c48c800a7bef58004402311000062e69e400180849fa5000044801e3ce5a80006080007f039cac802e8f1ab0004e08002e3ceeac4848c07802400c0080028301266c8012bbb288001a080015d0f6ee4804801f75c001608004197ab75880120800641002f1c800204928000120800c070ba89c80be0864f250001e0801e080050b010464801403b434011a08010b13aadc881320820b3d0004ac8060055d74001e080035500e7e88006020c9c0028113fdc006e0800a7b1b78d0803608aac4002e08000a308000e9045499003c203af00032080025f30ce748096082fa05000aa08190080083350ba40806808005fb003010805e080018502031c8096,
  0x229c100048a14f80014409cd48001e04e83c0066080040f08004e1003c51003408014bd124ae880480807685003948800808012b3001ee8804e08034970023b48046080015b209040806c08008e9002298803cc5613000680495a000c40801bbf0295c8802c080004708002f906db41000631201c0124080307d0131dc802a077a18017c0800653053ea080be0800581092db480b43d0a64021c0801b2f00fb4c80f6084c3910000a880aa04878401960807bef012d08806e5242f40010781194005010de84005408004b100829480100887ac004a08000bf080020910f7e100420fe20402200801db71440e4800e08009f70118c080220844879000324800c08002330185ac80080801cf3013c3c80dc14accc0098080074f45977c80cc08039b3026474836a08003010156008026100001108000c14f59ad00820e4ed0001408017a501e398801e080531d00097480b8085915b0000548006081bd010000f0800c3f9d080024,
  0xa1c87400920800067064c0080540a888b900000880062aaf4c001808010a3009e8c80120807525010f1880340801597029fd08012034ecc0018451164005a6376c8008608009f500165480180803f590099dc80880802beb01e2c4812e08b05ff0000a080760800067080043f054715066c19863c003803d4e40054355ce400a20805c4d0007c080ba0fe72c0052026ad800120800757002634802614a458000a0a326c000e26cd580042087d3bf00002c8042080016f0499008004a2a338000608064f7000354801e25b810002c147298001e0802627002d0480ae39e74000ee080074f0b72dc80260804109004568800a080006d0bbb9c802c020554006a274d880056da7124001c08051b90199d48012080034700645081680a0c8000c008000c5046200841018f0e000700803299001500802cd2c3b80064902460003208006f7003f048036,
  0x80008b080017b021829001a3138bc00100209640038aa260c005a0504b000b25b9cec000c080008308000a7066d8d005a080728f0012c08012082169b0001ec815e0800c313b626081ea0804229004314802a0801ea100dea88026208cfc000c08131e3002c24808e08006a3daf718804e080fc590001a480f2080b17f000148803008010f32d705880040809d3d009ed080120824a4300062481500800185080026900bb1502c60800a2115620081b0418de00054bb90e80006080215901a89c805a27fa8800584ee808001a088351500009480360806c55000dd8804006f198004e074acc004a089ca8000a059c4c0006080006108004250b3e99001ea98954001837794c00603c1194005a902bf800200807a9b0046588076079644006e08005d5008110862a01d2c4002e1ea380009c0800b3f182658801e50715c0054080b963000d1480320800e4b08f50080d00f9120001e,
  0x11d8bc005a0acd6000040f03a8003e085db5f00013c800a081341d000648801a080011b00f35c808ad10a800004080003b2bdf28801a0801e0109952c80660801f0d000fc8804e08019c7002cd4807808004cd01d284800c02051c001616dda8006e0800bb900227c80ca190bd8008c0af220009a034b6c000e4108d00010bea250007a080052907c09c80125f4e3800847516100030080c02f00899080882fa06003740d51a800660801997009c0480360800907080099b001a0100540d3ac8011a30fdcc00460253c8016a1e2a74000c08004634c18e481020810217005378804608904c002406ac8c00061d8728001809f9d99000018800216bcdc001608020ff002118803008023090db6788084084f000042080162505dccc8188457414004008006f72c5c148050080136900e3cc803c080094f1cca7484320802c870007908004,
  0x8000fb07b0c88034080102b01104080240f8a48003c08009d92c010080120808e6901062c802a0804bcb001068800e080067f074f84800a08011a703b9b8803217dba4005409a9dc00180802c59006794804c0800251009774805a0802ec1000ab0803c9b3cb8001a049544003a080092f006ed0805cd7073801660806c2900eab48030035e44003c080026b0df05c82840800a1f0112dc80460802ba900054081b2080326b0033bc807e080307d0756a0804c0800581008598812271b574008a083a0fd00007080961bd72c0022080010f080022301290100240800e5d550bd8806608010f10a286480300824f4007407a21c0024d246dc001c0800e750fa9d48048081e7b500012c80da70fea0007221d3940208080f071000aa480080e52f4008201ab0801b20801607003d1c82a408004bd0034bc8054984c54001201f320003208049970021f4806a0800617010758825e08021970019bc802c,
  0x8002ef0181dc801c077acc003e0801aff00444880ee50b4ac00740800b1b069e5480f049e0ac02b2088ff003a291ea6c0120080368b0010248058383b14002a0804409008658802a142aac001808000d3113b4480660806d4f007e18805ac100d4002a0a8a500008258a000004037a8800b409915000680de640008408016970147f8802209a964d00000c804207e81000440800dc70039e880160804f6d0016bc80300806697012bac802428e5ac002608003370230a88006043f9c00880808ce900192c80541af934007e08023c901f008801e080023300939c807e080001f0800251832891000258bdfc000608031090010c0802808001a3016770800e08000b55931ec8016197d480294399480013a080035b01c66c804808d89c022e062f60024622e82c01863c5668001c02031000181a3d60006229a20c011a,
  0x8001a500e9b8828a0802531019594830a080009d1d6820806c196ae8007e10140c001a08000590300e8808a0807efb00abac802a031330003a080a1ed000ccc80920802719000e988060088c70b000028807675a734005608003b905c5408172083d7f900036c8026093f5000660413e400300803dbb04821480be134bf800420804dfb0008dc801a762670002e080f03500102c8032c2a650009008004270051d080060373ac0052081be1700042080620800f530021ac807c2b1a6c008a080ec1b000150801223bb6c0482084e5f9000068800a08063f50046d4802401da24000e080337f008ff0800a080460900048c80560804ab100145080306130d0000608010690bb4d4804208012af035c00801621972c005a0849a65000060803c08058d5002c58801408001e7070880801208003a101d89480700836de100057c809e0804c4b02f44080703a05600032d600ac006c08004cd01d4ac803c,
  0x5bf9c001803268c000c09176cb0000148004d04e8c003c0800d01001674805008017f3000efc80b80826e69000e3481760811d4d0001d884fe08098fb00256c800c08152210007c4800a0812365000120803c080002f0800089073b490048080007f025068806008085eb00034880143b7ef0000408017230435788006080541902fa6c80360800727005fd0806008003a1019f5080120802911016df4804a081d0ff00012880120801d3502dd34801e080025f081358804e17b53400de020f8005a00ddcc000e42d0a4800ac080004717ade0804a5cde1400220803001043bd880060800ce503bb5c803c02f15400240800f9507cd94802028da1c00280802a2f0056c4808408003a987a05c81b21c0d8000420ef9b4005a7eaa98000a080150b00d0a4801a29f900000a081ea9d00047480720801cf903e74880069d1124001e08042dd04ca40804e08006233599dc8018037284007e080c3bf000d688018,
  0xbdcd4c003408080ff002034800808000c102667480184f36e40012d51778005a088fe2d00002c810e7436a8004606702c002602f3f000780827f5f000e6081d80805003032c70809e0800ceb00116c80f4080077949647c800e6da5f000d608003d100acec83b666b8a800e8080006d1392a88054080179f0bb3e0801418c8c8003c021a00000c01b698007608014d5002604800e634a600030080060704498080120823fc50001c4800a080729b005868800603858c001808007cd011dcc801e456e7002820bc28c0266051a0000220df35c000e080d2bf000260801c080006b0800239096e89000e02f1bc0028080401b003b34801e08000530800139362c4140565147bc004e080fe270008f88036084dfc90002a4800655e700004c080fccd0010f8801e085416100018c803012f5dc001a080872f000a88802e01fbb4007e0a9ec0020c08000a3080044f0211b9010e,
  0x217b84002404644c003008004190094bc80a20802ddf017598808a08227170001bc80780810ca90001d480ae0800265173d1880505b427801c8ac818800345ad6b000c2074d1c00421efb1801fc0800133511290801e08001df0800455008dfd00d436accc0064080006b02d21c806620a3d802fa178d9400f8074e84004c2f75dc0048080035b080050300f83500080402ec001e080103d00cc80806623a9c400161dc508003c218b5000300800ef9495b10800208050c900316480d208373790006e8806a0a8144005c08356db0002bc801285ff1800160800265006b94802c071014000608016070ae6c8807c02efb001800cdb300228100003508a4808206c9b47402aa3b8260000830e590005e02fc94013208001b71478d0801e08028c10021b4800c02880c00020800c5b436b58804208072c7000764801e02ccd8002a,
  0x80662900cf288052215124014a272220003277fe84001e9b1400001e080015100d69c800a0802659000690805a019e9c000e26e96000220a349a900000c80061e6690009c082344d000ac880149a99300048080050b054460810c080043f07f968841056e438003c186b9000123bb694004885ac3c00160805cd1012f908020100670002806828000060f4074008c3587d4000c337384003c91f28c004608001b7080034704eb41003e348a1c0270064f6c00ea02269000c409c5a5b00001880180822409001098809801b4a8002e877c740030093f5400245ab9ac011645bb58022805e118030c13cab0002e3eca9c00184cea74000e08d85e3000038800c10000174f6ff0801208008a5005d1c800c3fe8dc000a08059f300078080c0080006703000080080338b0005e,
  0x801ab1000dfc807602d5b80050081aa29000148801006da28006e08928af00002c801e8c8030001e2e4b3c004605380800380811be10000c8801208be4400180c7123f00000480125e20400022080011506d1ac80740810f730000dc801e0812fc1002288800c0800fef0016408114080452b007d48802a080a05b000a3c80280cf42c01fe080047f86a3a8803208012bf354ea4805807fd3403bc080ac4f0004e4804008015c5005b44800208000c702aff88048145c88002e02694c000608000a334acd080861a8a5c012c4b1334002217b2d8001a080d72700135480421730b0000602257403640800f170096fc804808000c10e363480180862605000024800e078160004208004e18d2d34804c02b50c000820cedc00a655aa48002614e12401421be088018e080297500331c805a09dc2c900000881961645ec00960826eaf000150808c,
  0x818ded00027c802c080042d004354801608000a79ca8d88012080155f00ba9c80420801079002460839e083ecf900008c823207b90000120816f3900074480300800e7106ab0c800208007cd004da88012d49084001008005171549a480360800805005d188014082890700026080420cdbd4000609fdd0000cd3ab18020808075bb0006d880140554c000d208002e700862c800c0809d9f0018f48040080ac6100597c80aa080314500fd308010080009708000e92f6371001808a62b900006080200800259018560817e0ea1ec008c081756d000bd4800a03f0a8002a03ed0c00142fec24001802bae400beb94690002a080020b0753b48078080008b29679c81ca4861a803ca08034e102ab64800c080baaf0015cc808cb79b0c00120800727091070803407b3180246787dac001408099ad00037c8012080090703e170800a0290f400b402af6c00020800a390200f0801608012b908556c8038,
  0x6d7f90003a080257301b90c808c59a6740006ce2808017a5664dc0232080037102afc0803077efe00044b0f7e8000a0211ec00483a65e400321d4a30004e37913c0028031e0c004e01d1d80192084b72700003c81103d9174001e03b4b8018411e2c0003208071e100409c801e08003b90092e0809a189dd401b268078800c00884db1000028801c04d9d0002a08013f302ef2c814c0804fff00084480101f752c010808003770f9bac80480802bf3021b1c806886a09400180260a402a408c61c00c8080040919c7d480f60800edb282d6080f4141828009077956800500e006800d201fc9400a8080146f03122c8078080c881000514805a93fda0001808000ef0424908022080067f00840c80060843ba30000608030cb874000660806ca1002514804208003e5058a7080c008005d16163b08192,
  0x2a116400c808042190055ac806a08006550aa0a080da08004070320cc811e0b4e70022a0801af300670481ea05a19800b4510d2000ae0801a1110f7c4809e0806d25005668805a108434001608017a510bdf880124f8b34001e9d88e8002008018f50c8878806c08043a50244f0820a0800aa903273480580803e330008348020080788b00022c80880e9a54000cb66a84006204c840005aa7f1bc01420803a63000618800808032b7001ef8802809b89a5000018804a0483c4018ca38bd400480800829341f0c83360f748000960822e7900056c8082038550003c031608000c23fac0004408009f7013108800a080013d0266acc01ea286e8000c022710007e11619c0014d6e05c001c5304cc005c0801a5100e9d4809016231401cc0b409c020c7d132c008208004bd736638802c08043270013f08016086f61f000084801a,
  0xa96b9000120800761014e8c802ca314040088080217d016434801846f8cc003022e3cc001e08008f9392e9880325f1194002a08005fb0033a080a60800ad9004314805c08029e9000cbc808208e2d800482366e800d40807dad00452080fa080387d03beec801a080b9510002f8802a01d0fc00460e57580314d08e500444082bf550008f880280431b8001213aed40008414d640016080010d3fc258800e0dd2f4007636e6d000200802ec3004750801008182e1001ef0800e080692f00022480282572d400e40ac30d700000c8044080034700805c800a09e340008a0a783a700000c8042352a58003808004253b7ec880840800d0f0025f0801c080064915e208801e08008f505dd2c800e08020630025a0800a080052f0621e4803c080406700063c80440800223132bd481420804efb00cee88036083329b000234803808cfd40022adbba8002c4e0c700106,
  0x8098bf003928802e08001cd2605d4803c080020b9043a4808608153e300036880900830e2d0002188016081652900012c808017628400249b0b94022608019ed1975c88324080041b0f25508024073f68001208035710265448002046480001204d18c0024087cf4007213fb7000280800841617160801e08016a90a4214801e06f7f8007a01d3cc0088080038f006144813a70c5d0036408001e7080032b008ce9001a08040b105ba9c80060800095080037105ae19000a0815ccd00108c804e080177b045b888012101454002606a4480004080052f2d57c0801a083935b0000ec80100804e0b00767480c608594f10000608114080c0190006a880e0080035f011fd881f22dad5c01cc080f115000b04804e08001df0cac20802c080a83b002b18801008001a5034db880cc124830035c08006a1002458804804ece80046470cdc000e21602000f0080058f10e40080cc0800aed001d18800c3564500010,
  0x11de5800325c7e2c0012080051b28dc00802a08004a9a1cf5480100848ce300009c8002080adf5000c08805208004ff00e4e4801e1ca1a800143f24800084080146f0602f8807c0235800018995b50006608023030127d4805a0801bc5011f108032081d37700059c804208339950000c8803c15bcb00004773c280072081cc7500143480f20802a6b003f208004079c08001e087b98b000024802408001bb088cd4805a02706000e401e678005408024d7003a5080b00341b0002e205a3400380800b8903767c807608031390141d8807e080187d0009cc8008080078b00d4148394086ff4003e35f9f8014808059b30009a880060337740006025f80000e06715c000499ecac0066080010f434c70804a08004fd00d60c800615671000165887ec00f83451fc00160800755d871b8805c053030012c0a7c8e9000008819e0830ec0132,
  0x2e25ac001406d63c0004081164100018c800608012bf0e79008036024dbc0038080064100670c801e0458f80070079b4800140808a000de393e0c008a3f857000100803cdf002f10805c657ea801a808063eb0011b8828808016ed26c508812e47893c005808021fb000aec808a08114eb002aa881260803d0d02861482660810279000da0807008027b30efc4080980813b8f000610803c044518001204f4fc001c03a6a4001808009a300804c80441ade5c0004082475d0003e48008056e840010080038f02d33c808608001eb02da40803008032c907d320801c02191800240f85e00042056694003c0800d553a20b48044d35b2c00100e0db400320811bc70001888090178da8002408000b3019f7081f008009eb092310816a0a1a14006c0809f3b0001cc807208011ef00e00081aa059e0c03245b6b7400e271aa20000c,
  0x802ae30cab5c80160801b7f0570c0800833f130004608001ebcf6d2c800e0800233b57b2880b40ff920009a080308500062480c0328c8c000e019a30004e08001d30208f4806668eb58004e20d43c008e0360f002cc08010e72fdb6881e0080c6a900089881b603b8dc006467ade4004a080013d01cab081c00899a870000f0801807a220006e0209840010080062b221c1c80480800371007524800c080e6e30006fc801a0800257156ff880040815623002a00800628968c0036080179f29f448801408077b900b960801e0bf633d000004802e0ba108002c097fbff000010801808023330f19c08084045d580022080031d00651c833808000c72959ac84744ad17c014e06cf000020080065500db408040080037701ecc08002080050b365e8480040800305006594803208013c309be70818a1111a400420801d09000fd880260bd68250000048028080018d0717548024099924000c,
  0x131f0c003a3b79f000541a44f8006e04363c0088094fd405169ede700006080215f028d64803e0801669028bb88016080f4c300069c80a808302dd00012c808c68ba3c001c142f74008c03f82400240228ac001e420b6000240801fff1202788016080050b3587048002bf12f80028080059500f1f88038080110b0d43788046080027700f4ec801e0801cf9007260802603fc740048093fc2b000014800c0800b997e2104804e08000c707ee5080c60801625002dec80520802507027ba0809e080008b03b624804c08004810076448012080078b13807880920801ddb00565c803c0925d7d00002c805a9ebd78005a080247d00752c8078080072700377c807208000e90e52b0815401e94801ac08009d9041b90814a8cc65c041e080134502ac00802608e37c500004c8028081b6d300042c80300801ecb0902f4801e0421f8000e03e2dc003a091ba800060802b330384fc8020,
  0xedde403a8051fa401420802a550313988008039f58006602f924001c0800b2d11385c800c034c2c003e080021d00a450800a0802c41002e448042bf7e580020308bd80010080dac9000138806601b33c004a23681800220815f9b0007748018bc90dc005a080285d000ed0826008050a10025d0801801a8a0000618f34402447a5e54001e08001df014cd080187b0ae000c602bc2c04ce08000830800269096b59000208009f7001d5480181d000c000a048330003806bcc0001808024b508f9b0804c2618e801281af8d80030be20b8000a70b0e4000c05b284005009796e70000148016086ac7300009080020323b4005408001f708002ef049dfd01cc02f5ec00de08000e319569080480252c0000c020958001a38174c0072080018d084f50801008012df3edff0806808019cf000d60803a080341900411c8014,
  0x4e95a000720d766400240711e402d208003b302cfb0803a01e234010a0801777008fd880d0080355102a5e880fc147e10009e08005fb0079e4833608025bd0d8628804cb2791000080800c6d010ca0801801a290001e02d484004608060530056288062080246b00292c800c080092f0056e480760804b49012a2080900801ee304770080120801e0b00aecc805608001bb3136308028080076d001e608050155e400024bfd058036a02a8c4020a120750010e0805d17002c4c804808007c90023948024279c9c007408000b308000e30216f500d00807ef1001df4801e0800503019e18807408012fd06fad0805e083fb87000054807a08020b900e840800608012d1007b34804828edf40076333ee8004a44c66c001c518a5400260803059000e60803004dec000368c6254002e083e8db0003a8802c11e1e00106133074004a080c9af00830083ee82f32c008c,
  0x807beb00703480d2bee29800a221b024025c0815d730001ec80a8170904001408004eb080071f0033450058080024b0078b48078092d79900003c805c0fe29c00f602f0b001aa0801a211e5d44845423fb4400066625f8000c2ace7000120802513024b04800e082b61b000070800623ded4000608007eb022d4880240776500004080009d1178b8801e4b3f6c00ae087368700003080320801e3d1028848036074c60014a9d60f401d81c997400120801c2b0ecd1880080800a99008098804808011f5196b98802e08008a535dbc4800614cd3000e4024df800b608005db00c95c80d25f6b2800ba04aa74011a0f1e7000ba0801d2300217c80166f74d000a402e55800640805f27000300802c08045af0173c88024075d6000225b8f3c007a080077302334880280816ecd000168803c0801a890817e0802a0815e030007a4808c081b1b5000e6c806a,
  0x8001512ebff0801408006b95845d880100b4ac8018608000530b81648068082206900034c81320800377028d488216072b7400102edf4c000c6632dc0002080014b0589c0809a08062d50002dc80320804bd90227788048080705100098880120830673000904800a080385f004fe08072080055112a91480b60858d0008808001cf013b008030080010d0266a080544926a800663ac0d40038080f6df000e9c805e081f589000c008008080da7b000770806001db10003c080021d04f3488052080013d080018510ab450284080065b00406c815ad9e2e8002ac4940400380800f0700281c806a08ab7e10000c08006080038b00981c800e081d02f0007b8816c157140036c08011690363488116080195101dbcc803a0804c0d00232880260800cf700fddc80060802bbd00577080049d3908000e01eb5c00301c3f7c0028082db89000834800c0801d7503641480080818e4b0000dc80820d4fd000300a46100032,
  0x6fff800100800fd10048d880745aa0600126080016f7003848160080744100990c80540966840012144a6800a8080079f0c1818802c08039eb0187a08004166428001a08010210016dc800611ce48007808000b308001f31fefc900049b76600006044dcc0018080146f08b194803c05e6440012081c3910000a880120545c40030083fb4d0000e4805408009a900e12480085d1c7c00a208013430015e8801c08032a702463082061271bc01180807dad001434800c080085d05e86c8054080119b21a62c801e080170f023808803201b9ec016c0803c17005ebc80f206993800c61d91a4031608003f57bf6c0802a08005c92055e4800e024c50006408016e1003828802408001a3025bc0801408613250001b88012116aa4000408003fb3f75cc80260affa0001ec8369c00460800cf7476b98801214e01401460803a3101bc08809408013c3005400814008004cd00bc8080e8,
  0x8016d9053b34801c0ef93400140800805069d848018080091d01440480120802e2d000f408024039778001608001f73065c480d405e384008a0bf590057655b70401684da44c00660464d8000a08003e50800425007a95001408084a9001b94805a08002dda1ff18817a0804be500f5a480160800445115968803208054370140b4804e08003370f9e1880b80800097030be8801e08004c70047ac804825773c0012080ef45004bd8802a0814aad001104801e20dcd8000810a27800a60801d870de2f4801e081b8930001b080b426caa800540b02e0003817c950007c0ab4f8009e0803bf500f17c804608058a3002850803c027ee800e40870c6d00015084a650c5ac002221b220001208566fb00003c8014085ce250001cc803a26be60000203a87c000c55853c001c3f744c00368531a0001a0805215023ec4801806ae7c004e08004d504af20821c,
  0x80151f006f0c802c080552b02c2dc800a0801655295d40802a0d668c01e2040ec803cc0801c81000c1080d80801fb5005e60817a0c6fe9100000480c00811173000fdc800a180000daebb6880084c9088000a3cb844002a16d0a00018216a50000608019fd0b2494800c08060e900116480480b9664001e08041ab0036c080240804d050005288032381b5c00160803bff033b88800c0801337019350800e08002f51e3664804608097930002e8800605787c00da20adb8006a14778c00187eacbc001a47fbf0004c08217ed0000d8807808013f30c46c88054080099b88de8080020802b4b01039c825cc1a97c045208011810870a0816022d160011408004b114f9b880de08016150456b480120800649238e7880360800be901eabc804e0805b0f0008708018113160001a08d284003025df24002a081d3ab0005c88004b0bdd000500802a8b001930801e2d17740030,
  0x27f690002a0800407176484800e0816c8b002c2080580800a9703135082d820000054e374080e80800e9505c91081fa08038d70034fc802a043aa8000c07e1900016080443b0057cc801826e3a400060805b4b000288800e1424bc000a4584780018080808f007c68803e775d5401184fe5f40006c1a7f000140804e910120e880040800551ae0360801a08527210000dc800a08034bb05d4f8808c0806caf01fb80800a0800a6f0071ac802c5a181c000408031ff00bcf48072080ac090058f8823604fb2c06287b974400441b6d6c000c08d424b00001c803c08021c1000b3c806a08003d765ce8080f01a32e0008408000e301ff9880442c8df000520800dbd001704801e08001c11134f080380800f7f00434080420808f830005cc802840d22c001a08016cf004768802a080006708001cf05adcd006656b298001e769d5c00402bc554006831d4940052080d3b10005e8801e,
  0x80015d080052f010465001e04e0c000540afae8000e93130c004007ccbc00240cc05400062a6fa80060080d783000528803c023af0008408030590009a8803294c01c00121875e0000a080cdf70001a4802a089ef8002008bc81f000068805a080edd900694c806419aed40036074a30004801c5c0025208004c100f80481bc08000ef117fe4826621ed580082a41da400325ea5f0014203228c01a412c20400120800035061200802008cb609000040801808001e7803690803c1f0df8001e5c16040054080056542017c80120802f0900aff080e80800647002ac080300812ed10001e0802a172a0400740816eaf0014748082dc1b20000c080103f0778088048078c48004408004ff685e70804e07fa54002208595b1000030801a131344002e0800a7f6b2500801a137b6c000c2479ac054405472c004e,
  0x802b4b0012d880121f79ac009e09846803f608010bb1c715c80100800043080033d0dbf25001849520400d81aafcc001e33a860002c6252f8002401b580000437fc68003008004a9006ac880247ab0b0000603aadc003c080008b1b423c80d840ca04000808687af00016c801e0804ce10004f0800410b9480030081ae670017e8802c0862383000070822208001b7016bac82ac07b97c03e408016f9062e1c801208005d103eb2880423ef6b40072080118d05eca08024080092b04aca8803a0803ba5003b9480442c900c000a080016700ab1880547afa6000060806e8900369c804e03049800f6080089b43d7fc803608006bb083760800c9281280008142808005a02f4940064c5e344001e08000170f90c080c01e654000180800cc70126308024080033b0209b8801402f8a0004008008f50070e0826644c68c005a5396e00052,
  0x800ddb08de4080420801af30480848006080218501e690803021d6b0001e0247ec0002086852b000230806c2f7e6800403c0858006c0bd7e0000e08028490bc21c802e339ac8008c01ad100136c8562c00b601a7580006082d74b0000ec80460a7e200420080127902aa20803608004435414dc802401e84c00542c59a400320215e0001ea5a57c006a08007735c47b0806e0c8982d00000480280805a1100171c808657f208005408002d7080040f00ea7100100803b7b02f8b0804a100006d547b6482806c525c000c043ee400141b04e4000608003fb009a10800c0801c13003ec88088ced25801500bf6e80072080016700c414800e0303e80058165558004447a2b0000c83466800160845f4d0001d4806c0e67e4000c08061ff006c9c82121e66880030081a8e10010b8815cc4a300021c0233780010,
  0x800f0701f518804806e62800440265c0000408008f9267858808c0801a510195208064080546d001cc880188940d8000608012fd09b9048026080023b0e60b0801232ff3c00520801307282fd8801202b32c003c08002f504070480300800c5f00888c80a2080309100c91881203febf8030203572c00e8038964002c08001e700e054802e0800137031b00809869da30004e080d17700292c8022148830007202f334003e1e1270000401f4b8002c5abad00040024330002a08008153f9c0c8018080276b003ce4814008126ef000694805e08007db00f810801e080468d0005ac808c0801b3b000a54801c04958400502b40bc008e08019ab15de78800c0833d910001b080d213d28c00382d439400cc5c8984000408012bf002ebc816e0801003003300811c08006c5002c088384a5e140020a0800101080056501c69d001e659e1000160c91740042,
  0x8010730039cc800608001b7080075100c28900c099d57803e645264401ba08002d70cc97881a02de7c80018036878009c08014450ea620800c0a6478000c0800dbd016c708010b88db0002a080007104b0b48018973fd4000e253e5000540803023000b0880ee36441c0030080d0850001748042080470f01c2d8801208005d1635dcc802a4090b00044080010f1b698880340ceee000ba08002e705beb4808005fbe4000abe44d8030e20b8a40012438218004204b404000608023e3004678807217971c001c099d59100000c80420801a1101e01880e0135b68036c030a1000be0259d40024080003d0b78c4805a1213c800c60800edb0ec4e4800878d4e400660800301064d3080ee081d61d0000b480aa08005ab57cb008034080276d0100f880480801807001ff88014080031d0047208078311510000a68df84002c0849ac0016,
  0x80f8a100611c80cc080227f00763c80044418dc003808012b5008e2481bc081bd0100016c85920804c79001290807e0800071144024802c40c4ec000680bb500070080022305781080069d176c006e1704680096080024b060dfc804c080169f01736480c8080003508003551dc26500100855fc00fc23b704001e083d84f00006080c00805c75000420801a481bc40004610bcc0018393dbc002a080c2d5000d20800c08000c70ab8e880b608016e1011494802481ac7c000c173924000a4c03c80014080070902548080bab8af84015608004cd004f608300080aa810033a081860800551002be480ac0802d070654b480b408007cd089814804a758200003008001c90f33a08042021544000c3395b4000c41ceac0034b8d064002c0800aed0d891c804c055b240006080f1370018d8806e09799ad00001480d608012b90015008054d8de1800180b8a28002a,
  0x86602f00004481c20b1a9003c63e2d2c0318080103f0e03e4805208061870059d080240bb45800020801a2f00b84c80fa021750002c8ff9d80022027fcc00240808d0d00039c80142b23bc00a60800dd3010c98800e083dce700005c807c8fa12c001ed1ae2801040800bdd006a608004059e080008083158002a147a840006080e3630018f88004d64e20004e0804ab100a8fc80d201cb60002a2309f4008a0808b9100fd9882fa080973900557484d608010c90c6688801222645c002a0809bbd0038e08018080033d1b02f0800a2d042c000809bb35100001c80760800065100006d07a76100320800c5b02515c80220800de70112688018080092f37cb78800c08055e700069080c00cced00026ab674c008405aeb4001e0198a0002a04193c002e0800b2d0c3ff080500d453000280e2a40000c0592f80002080229d066a348024,
  0x80164f001a70800e2584940016080064d007d28801e78ee5c00b408000a708000ef0a08fd002608b6dfb000038805407abf0007e0800641003cec803408082bd009d4480120804bbb001ed88096098fddb00000c8038080166910ed04804e081c03d00017080340724f8002c080194924d9f0800c08005ad5cda788118081db3d000348806c01c35002b801d3a00558208ad0001e0803d7300a7c4803208000d3064cf0801608000a308000ad174ffd005a080028d015570801e497f04000e080107b006238801808004cf05f2888042258034000c12898c000c0810df5000554800a08769c3000060803e088773300003480100808ff9006edc808c0ae5ec000c08015110039d4804ea7cb78001e29df4c001e3dbbc00066071b54004209953e5000010806037bb50002808000350800649057ea1005a065d540014080109100821c8006088f97700002880120faafc0022080038f007b308030080041997e0f0803e,
  0x8708b300003481e60800a6f004a8081e4080035f012d38807e080012520f31c801a8c49c800301a07b8000608039bb024f4480161648b000180801ac900ccc0802c11bc880036080082900794c803a08005fb0067988002082aa9d0002548060158fcc004008011393cae0c8066080059f004248805008059e90053f88064080092b00dcb080e6b1a624006c080026900f74c808413815400c40800371064e9c80909f6054000e0801b7f0078e08022082c3e300018c80420801d35001de881e208005cb015d248232080a9c1007d1080f2287bdc0004028df400660800f5905e4e8812e08007cf1387ac807801beec00460831cb100072080e40a5528005c17cda000161721c400443fa184003c080016701379c80820801b37030bd08032cc7d5c00120800971185678800a02b76400ae0481c8003210fdd4025e080f58d0002a88184080043f273cf0800608eec7900006c805a,
  0x8005b30028cc8036080120d3f2c008010030ba0000e0845c83000214801c08010910ded14802008545c008e08009ef008550806c080f7e7000288802408008dd115a108042080102100168c8014080b495000fac80460800b93025548804e08006cd01f08c814a080003d080050b08fec9005a132624000c80715c003011c2bc00420809a5700181880c208002950800463005c850142274590055e06111c0038082354f00011c807c0c2544001a062e88016e08019a301c46c801e08000494805808016a3887c00122b89f00026080080f01dddc8022080026517622080060805e690002c480360800e2758d4d8801207119c0002081227b003a00802e080188f0183248018414e1c0062083289100005080c60828ecb000cdc802208001afa9c9208048331830004408014750cf098800603afe400e867f944003c08000e50249b4802097bd0c00640812521000e04812030fe94010208332d500013881ee,
  0x658d180018689e280022080138b1d4774801208013810081608044080232f0008f88004082811500009080b0700ed000a20800f4f324efc8016be3b00018808000c70559d0804203d52c029208aa3801e0084b70f0000a881c4080024b12070080840800aab04dc48810208019ed03131c804002b68c0006d141380002080017541b9fc8052080addb0069c080500802c17003c2080d00800061054180803e08011ef00126480720809f2f0020208054353048004c08e27bd0000608006080024b2df09c802c6fb6a4001608001390498908036b258ac00420800935004ce080e608007db001edc80540607dc024a778b480066080022d0ffffc836808005f33733dc826a04c82800460852cc0032233608001c08000671f11c0800c02d1c80048377748002c918bc0000a023e5c00ba080018508003b903f1690012064344001a30dba0021c0800b6f9e2018801e,
  0x800c25010020802c080b309000308800c080550d0002f0806416d088001e0fec4c00441d97f40012082d9eb00028080180804ecd004250803a05ce140056044bd0004220f9b405b8080019101711480660b2930005808002f5005940803c01a118000e0644bc0048315dac006c08c11b700002c8012080002522e7a08004080766300031880080800c6d006a2880603411e80016125f3400300802aeb0059f4803c08002e30168fc805a08005fb10d670802a080003b08001150b025d00200e831c009c01a96c005e158e6801b81bd95801f00810181000318802a0b3484001e08024dd02311880020802cb700425c801e080326b000bd8803408000bf9300008006080644300378c8090087e781000024851e06bfc8017201b93c00180813e6d0000e4803208112610000e0802245b994003008219730000b480140800eb704991c8022080d62d0080d080560a42f40036,
  0x802195004d4080124b7ac4001e1000017080008336762103fc0804a7d0248e88494080030100b14080060804a0f00116c802809d0bc00809a703c004c9d0434003808000d308000e51dd01d0016080001d091cb080243cf9a80020045038005a09c64150000148036380ff80022081999100051c80200802681000cbc803c080030531f5c4801e0677500046080020900936c802a0d37100008080dee30029e080660ddf14001e08002b302427880dc21dda0004808001330163b080ce08002650759f4801e8f8568003c082d6b9000140810802b1f0025642c294049a0801069002d5080124cb5b40028541ddc007e08044fb0177608068080e681000a908006021fa4001010424400c056255400300800b1529e62c80540439bc003c102abc007e080222b0722b8802011eb28002e081280b001fd4805627b7e0001084b70000180801c2d00c3908018,
  0x2d29000340d6c68001426cd2000760800aed03189c805c080094f013de4804e3d9420002a080337f003a0c805ad62ce8001e080194901c214800a0800a612bac28809e080127343f31c803c081f4710010dc801898253400060800e27012e38804608000a30dbfb4800c0800f4724be2c800c34e12c002a0804dc90007c8810e1aea04013408021490066ac807e02e738056a08117c02ee0887a8d00003880060801f4b0fcecc8036080052704dc2080a00948600006080071f409fd4802a080166f0c83408008080c24d000910803008019fd000c508048080468b03214080166c41040006356d78001808006552dcd38800608201950013a48024080036d035ea4800608110830025f88014080051b2d18108052080010d20595c801e0800ae700a65080600800049080032b037bf1007e0809887001bcc800815c484007808114bb00014c803a049d4000304634a000c008088ed0001e0800e08000970839748082,
  0xcde8c0030067804019005e3440048080545502157c803808000ef010e5c8024080016f180acc802edb3cd800620823e6700101c804c094665f00000c8018be3d64001e5ff4c0002c08036af00071880a226ecdc002403f5d40102080f87b000238858e08002bd07948c822e08004a9013ca08016080fa6d00245480187167e4003c446cc400063a1100003608003b90075cc800e0429f800103c715800620a375400280574d4003c082eb6b000174802409c101d00000c804a1ec830009408050530062e8802a080017b01e0cc80060806283005868802c08003d1034d90806421a128000c0801cb700e610801e081881b000954801821e034002a080024b8ce29080aa3f37340016080006b08e470804497a42800222257d4032a080013704c5f0802608003df0085e4849c080058f121c14805a081e4610019f88044a663f00022080260f005fc4800e,
  0x5ee48011c0800119014f908108080953500026081960807027000aa4805a0800071024a8081f80803d1f000db0803608012790253bc80320f9bc0000a0801a6b01b6248006081392d000a20801a66a924000608000e5080016108c9610018080024137dc3080c60849b3500016c80601c80ec000c100ddcb0006a481360800ffd0b5fe083fc0f8d18007a080067900877c804c0823f0900006c801e08003377e70e0800e08007eb00223c80e4080006d08000830e1dad005e0800175022200801205b704005608007d305b0d0805203546c000808006651d1c3480d602487000200800bb73d0f30807c094080900001880ec08001c9071ec0814e055a940050080006d08000970e0685001007acdc002c0800be10067cc8022034ae8003c0826beb0009f08042080013d08c874805c08001d309b35c86c601c708006a432e3400a80e178c000c0c975c002a02eb180048080b3ed00076880084e44d800586e4678003e,
  0x80056500a240804208000a31a7b9c807c15e46c006006d164008408005ab008694836813abcc000a773e98043808001c928f158801a08c3a3300001481246c075c0030211164005a4e0e5800680800a811ac338800a051114003008031c70041348008b3b294003007355c002a046eb000840493a800300229e800180810ca30010d8800608003fb01d254805a081d413000848801607f0ec0098692da4003608163f10001108018084a7010003408250080244303bee080ea08316790000cc80684f492c00160801e25001890804402918800068fab44002a0c13b8001c080051b0073b0805c7a61380048093ba800de0800a750026cc804e087fb290000d080240816e17000a58809c07a9500028139740009cb205480054048ae0005408000c51100e8804208044c9003834807413651401fc08044db0016748156,
  0x8008f50d5c008180081eff1000300820604048c01c2084a8430001708060080146f0040f080160d904400620700c0009608004630068e4808401a39c01922d7348007e081a08d00074c802806dbcc0036022050004846f260002c0801159000e1880cc08016f9003670806a081ea1f00126c802c0711f400dc08289ff0001ec809e081f18300019080280738c000b417c5c8007808d177d000078802a083a32500009c83aa0800c6d00f8c0819e0275140010080051712b574805a0800b29738cf0803c674c880008080067f00f9e88010080010d0177d880240201c0007808001e71e11d0805a021f8400bc18490c005208004a9a0230080a4084ae4b0001e88022085e4ab00006c803610fa280008080177b0193e8809402b9b000cc01ccf8003208001bb7a0024804608008bd68bf08807e0801d6300e7fc807408354fb00005c80304270f4003c0d6d8c0066,
  0xa48848000e0800ae501ea0c8018048d4c00160801bd10018f0808c097da8008808222df000078802a0802cad05fc64804e080022308f7788032080277f000adc8226090588009e1fa2dc03ea08011450042b8802a080c5510009bc801e50b028000a5da68c007e08028970010f880060801327005364802614f4a000a01d4360001208407bf000384801e0807c370003c080da083433d00048480c003ddec01380855a2f0002fc80a20800bcb009db88004080008b029cd0800e0804e9100370c801e0893d45000088804608024290037ec801401b5a4001008000430f984c802a0982b0003c08002a1008e08800c082f1c10000c08060080079da52100801e6eb77c0024080013709c6548030080b05100042c80a8408bac004e1fc7700032080385f01829c8042080c0310025d88004088ec000d20623dc000c080a72d006a2c801e08022ed07ee2880dea3446c006008047bf000e1c8066,
  0x80a12f003694800a0199f80008080040900adc880300587c80022080074505451c804e02b9c800381b5a98000a238914002a51b490003c0802c69016e18803276f534000a045ba0002a0800a6f00b424801208005a70028c8802a1c72a4002401a754003e084f409000190800a08033cb0459fc806c0a2e24500000c8018080840500552c800c037404000e080485b00098080100820b6f0001208006089efd500003c800e081bad3000308804008296b10001088006080207707878c804e6bdf90005088b3b000589054c00032088e23b00008c8160080d4e300408c85a0080d1030006e4814c065ec400120684a0003a08004cf0a1bbc80320269080130c61848001408003591d3d40801008000ad02346080360805d05000504802c08015b504aa44807e0b0260001e32507c00580beaf400080800209007d3c801208002bd02a3408042029254000a,
  0x629ac002410c40400240806e770003cc80724a5d7000c208001cf03533c802808046c900ae6c808008030d1000e74802203b7a8005016b1280004080016700d6508042a0fa1c00f6080017f0268e0801210668c0086be5490003c0e3fd8001e0410cc00840dd7ec005a09f1c0074e080684b00158480d808005110254f4800e1d9c98000a317cf40012529260000c08000250cb658801a0801979002b84804e083aef100008880a202a36400340801639000e0480d27c5e88001e080020b02a714804408282d90007e4801c080222b00195c80140800dc91074a4800a5d79500006080014b019e0c8050021f7c00060802e2d007198800c75aa60006c0800b2303333880120814db30020748036323218008a03fd04000c0859240016080022d08004450232e100301aa8400074080688701b66880a21d3b3400f09f0d1c07d4,
  0x8000e50baa2c803c0800e21002b5c805a03e6e8006212b21c033a08014a10472e080120bd8f4009e6aa2c0004865a79000a008010910105f081a004217000d208004fd03b8c4814e085025b00003080f2080403f00082c80120b309c10000088046080032b3b7abc802408004cf0b95ec802a0802ccf001a4080503f4760007210051c0004080727100035480de0800167035ef880907c2c7800a80825cf7000798801a1628a401d8080248500cef4805c080280302041c800c08008cb002d7c801e0802f510008d887cc4ffb00001814265000087d0d40000c08000b308000c5607c49003618cc04005e080029501d5808030080013d0857a0805008a9800004718818001a0818a910002bc800c42b78c00121164f8000c08387fb000070800a0800251074f1c80060800c9d5928f0801e2e47b400060809efb0001988090087eb150000a880020840009000424803a08002099025b08036,
  0x8000c703e4708034080023b253de880540370e0001408001a300fec88078c9a6780022b3b29c0020080252700d78c803c42ba94003c080076d53cf148012a191b00028080035b38f8e0804a0e749c006008020ef0d084480700bab9401e2080207d0024c8852e9323cc00c008157c1000b2c801c0804327000fcc80ae6e8428004e21a23c000c08001c100bcf4800208000470be1c08028047bb00014ad98b8005e02e9bc002c059bfc00c40800277005ed48014080013d108f8c805e080232f11bed8800c0801a6b01a2b08062080166f017b6c80584b2cc4006c0801da713494c80c2045aa000c40801307019218804a080092314680c8064080e69500393c8060080041b00c9b4801e080011905df00800c0c4ba80054080016104a940801a07349c002a0849a09000038810e080961f0080b4803a0802fed006d38801208286870004bc802a70fcb00030089cd00066,
  0xc4854001808006790445a4800e3525980076141c84006e882bb00124023da8000c08218ab000150801e08006410c08ac801a0806719002300800c08033cb077618800608164710000ec80640980f4000e080026b00875880be080509f022104804804fadc01fa9d8d4802100d5ad804ce0800125771fc480365a3670002e1f17fc000605e8d800242511600018b6577000066363840072080013d03a800803210118c003a080323500256880124226c4001e7f47480012080963100e73c8002181be000360802ccb000ecc80040801393000ccc80fe0800cf70503b0806420599800020800e59016ce4811202e4400230082d2a10000e0808201dba4002c0d0d7400fa080aa590010b0832a080062b00d9148060080069d29fe5c800e07dba001360807f330045548114084ea2d00009c801e08a0f0002a04a5740026,
  0x80244102f5e0800208000891a3aec805e0825c43000ae0806c080035f21c4f8c0b0080139f0a3f28807c05e05000a208142db0006b480cc06c2c4000c0801727000dd4801408b5faf000014803abc60a000fe3a363c002a0805c6f000cb0802286304c027c0801d0901fc2c826a080125f05748080ce080095902707c807e0803e41000c98816c12bf7000e008034d304e6d0800a0228b4000c0804a870059dc800e0800f2503669880244307c000904c40e0002e2a9aec005002e1b4007804276c00960800067080013d22899900041d5f8000149710c800340801d63031bf08066040674003808afa400e801bc24001430bccc006c1a1f7c04966bd22800500800281080028d037109013208100c300322c8070080139d19eeac8050080188502a6ac800a0aafa00018080078b12b6d080860801aad0021948018080012501454c808e0804a8f002bc88030080635f0142c8802a,
  0x35bc8000c080160f001b30803c08081b300313880123e7bac000c08ffdf300003c802a0805671004f98801e080356500711c80422292d800380b43580036080dc7b000a3480b80801d870009848042080464300415881c802fbf802a8075da801620fb6fc005e07f93800240802b2702d1508014083abdf000148802404ed60009408000591605d8803e08028df00a0cc80c4032eec008a08001cd012d20800267771c0040ad184c00443c6b5401aa2e72c0003608dd983000074808208400cd0001b080300800b155e4d9080720759240018711504002008009fd3e821c806607bb300010aa29500014080e9690052d8802812c0a800382bc31802f408000bf08001bb0128e103ea0b531c003473ac4c0006080004706a428800c1000199048c00801a080100344efdc8010080005304737c804e13e4b0004e3d7ebc007a08058ff0005808010,
  0x90a824002a4df4d80102080263501056c8006080014b08e218801e0808321002a9c80540ab12c0008aac044000427e4fc0036c5e830004a08031b10019cc806c0800eef00521c809a029df0000e0802fcf0481b4800a0800257771840800c04396800fc0751b0002a0a7ef9f00000c803c080b3c5000f6c806008008ad002814817c064a8c000c08019310031b4803a0389a00012081748900069c803e080026911620080344a60b8005a080139f148134802408000c5080055102549500540f3024002023d904005808198af00063c807e59227800b66a203402be08003d70042208192080364f0018bc80220813cdf00031880323fb6cc0010684a8c0030028d0401dc0f85e4005446042c02a60887f17000028803032b6480070085f4cb000168804e08015912269a4805640022000040800089ba2b98805401e330000c0451f80018,
  0x2947800180801de1016c68805a73007401140802fd100362482280800c73178a4c817a20884800500861831000028807202087c00760aeac8001e0789e4000cae5eec000808001fd080045d018b0d00240e2c24001e08002951a5c008034080134f0046c880680c885803c02733f80118080089f0220c880620800b3f00140c8012535b10002a080015b080017b00c80d002e03f180002a68496c00260800049c3d36080ea081a747000d6c80a20ceac800be0801d9501e3b4811c080f827000e84816e0800b8d001e88804608000fb0216fc80ce0800f6b05cd50802215de3c00128b795800060801c130405cc80721b7098001e0200040026080004995cbd0800c087b17b000038800a3d00140002080109115730080e4080220f0064588064086806b00003080143b2e08003a0669cc003e614288033c0800abd75bde081260439dc001208007e1073d90800a,
  0xcc14400066daa4800367a034c01140803ffd00126c85be0743b803440784000012085bdc006c0a562c00160803623003af88066081db090010bc80300809fa3001b5480140801867004aa4802874c7e4003001d5ec002608008bd0e2438801e021e9c00100e40240024080e2c9002ea4807a08002e7080085f00661100120545ec002208033ad00337880360df254000208006a301e398801c0809a0f000720802c08000e91501d8801662cd24014608e5a4b0000508328074580025a080058f007774805adc1b58001e4427440036053cb000d0137730003c0801cb7000a98818c0a7dc0003826ed300004081b91700088880020801d5d0042a4804608114710002588012047c94005c080013304234c800c080064714e034804e086fe890000c881909a00380002080007f132014801e0f7048001c5e6f5000260805cbf000f34808e,
  0x8e083400100802b6f000c6c800e247ff0000a08000534efa14803608025730039f0804a08009f5034484801c0800c890016bc80c60805bb100037880145968d00004122448003e084b3010003c48004131d3c0090657d440012080024102c6a0805008001f3010f40803608015b500298480a60856245000078803e0c7f5ff00000480421357280016080399b000e4c800e08000c701fe4080be0802a25003e048128080008b08000df4d8c9505b81f428402a6086864d000238804e059f9c000405e11c0012bef530000c5a89280012080b2fd004644801a031f00001e1228cc000a46e390002a0802a6d002cc4801209273b50000188060088e94b000048807816b1f80006080022d0b25fc80301b6dbc003e08002a100c760802808009051540508062080144513ef1c802e28e5700036080009d01c6bc800262ee4000303396a000400802ba3002d6080020801b4103dbf4801c,
  0x8234f50012b8804808023450007788012080c3ef009884801203a610003408032ed011a1880060c9b64000e080ca37003440801608056330050f480060800287006d388008083248b00024880229c2004003214eed00066080021d08002a500fbe5005808007c911becc808a08031b1012fc0808a080017b7b29dc812235fd5800cc08044090006d087aa08001331f94bc802403efe400120803277000c70801009dd1000140806f9d0024988012196f9c002808001cd03f63c801e1d4678003c08021fb0013e0803e08054350002cc8012080472f001000803a080038f01efb4807808040eb001dc48048b40abc0048756144003632b0b0001e968544003808037d50131bc807c08000e508002410f4795000c080091d0023dc8044067e8c002408034af0005d4872a0806cb301c7d0816a08537c00340e4f54005c01db9400600800265080028702533d00404c4de4002408001a3048ef4804a08001eb079520805a,
  0x1fc8c0156080115f0023a0803208115eb00062c807c080188508925c801e080018500d8d8801e01b8c4004a08106bd001c2880040a1af0005a08138eb000fe4806608077ad0007b080a8088b13b0001208074081702d00026886d80800f43001a68804e08116a5001fe4801008957cd00006c805a0800067329fb880060f43bc00501606ac0034140c7c00200805c87004b4c805e04a50800862f51740016387e1001208539b00012080036d28b75c807808019ed004704800e0a5020001ea5f6440012080085309b980800c020b78001e08000a3035134801c0801d7b02331c800c0e15c40036080058f035af080660800443019e9c8050080a5c10001cc8118080008b08334c802a080de41006780801453dc6800286071e8001e029364005c31ad040172ce4f300270385410005c080015d08001b101862900940464d0043a031fc4001cd4fd6c000e,
  0x8de1c70000288040080009d0258a8803c08001bb0a98008006053cdc00f00800f250093e4807a037120009c4700c8019e080062bda9ccc8328d6e87c004e0800161439d4080200801a3f002a80801c080a12f00064880ce21f814018a081d04d000a3881f4092773900001080045294580096080b15b000f5480020800fd105c228800408006a100ccf080020802ba300107c80162b0bc0003c0801bd1003eb88024080032913fc8080200768400040140ac000180c1350003c08002330cf798800e0d4cb4001601c290002c033008004c08002a1037860804a125c6c00340800509048f6c812008002f9005ff4803808ff6c0042082cca5000410827a080e7170005048012027348045808059ed006b1881d20812e390005dc802acd69b0000808165130015e080a80804b850090d08018060ce0001e0b990c000c08007b512040c8022159be8001a01ed640004,
  0x80128f002050802e0a9e77500000c803c06546c019233a2480026080021d0800823008b350028b336dc004208f0065000018802408001250800577024811000e0508c4005e0aeca8006606b5bc031a080280d0018f8813008050fb0022988174033450010218c0b40092080490d00fbf8806aa083540036116d78001a080177701d894803408001150756cc805c080092f006904807e7751c8005e02c3f4000e032ae000780805fc50002b0802a025c24002a14fb88003008004bd009128806c084e8530000b0805408025130296c880660801f97092434800a1fd7d8001a0a936c00181273dc0058349cec0026506c480084080118302366080e2080013d0106d48098078a6400cc1c1f4402260b25a8000e11d9a4001e14f590000c06a88800840b53d000460803ebf00c444800812ffd4001c0800503055c748002,
  0x7d26c007c081394f00171c800e1d78f0002e1a685c00961b87d8000e04463c00ac0800af18d5b44808c0800cb30231a482ce080015d0800419017101003608e32cd000024817408004810106a4824e0800c5f00a510807673dacc001a08b850001841d4c0006a082d7010005f48138080021d00b34c801408000d303e24c804049d4e4001408011c005e0b89b00084080363b001c988030080010f08001a5019c99003e0214e40018080ea850001b4801c0300e4007e249138003e8e27f4001808000a308000bf08317d005a0805707000f58800a03558c00360800283c1b438805408084650002a08038080062b0727d08064672b58001e08472af00011481dc0801d35002234806008010f305e36c8366086128014e488a0c015e79273000540802c69009a4880782db848006608054110262dc804608003010de4e0800212119c001608003a10e8d7080540316f8002c,
  0x4a964003c080ba65001a4c80980c43c400281b13a40048076f2c008a080151100ade8853008003c708006c50056a900360e10ac00480ffb8c001e0800443005cc0816e08008c307ed2480940800755064be4805403cc24001e0802cff000858801e0800c6100ca7480f80803899012b9c80ee08006f700bf10807a08002dd1cf4bc8018022604001c080035505ae34803c09bbd4000634f11000200383b000640800abd01d178800c081180d0005d08002b50d44006a0800083080036d09b119000231223c00105a2d54000208045130011308028080003508000590a050100188cfb5003922aaacc026208013870012d8805c08b646500005082e6ba393c001a8c3770006008026b3059b70802879f7a00006835cd4002608088ed010d488006c6926c0042080386f02b9a880820842b290000b4812208ece3f00005080280820fbd000d208048095d90000219529c0024,
  0x83e39f000048804e0209c400320802cad00ecc883940800a85008d308060080030102811080180811939001da0801a0c3fc4004e0f01100046533904000603985800980801ab9001018801e0b2da400f408018430182ac800608000e3080010d18ce29004e092b927000024802408019791bdb3c803601f728000ed9976c0082bf4c180096a3d75400de0800043063c0080508798e0000601f70c00162a63480050080eae50005488058080072702203880200800b2d3e2b9880480bb70800780825fa5000bc88006758d5c00120f00b8058608005e705d75c811008c5fc009a080061155ae688126081a8e10006b4803e08001df00ebc0800a080062f02cc4c80440800dcd00128c802479627c003c0300dc0078082d03100025480840806d3f0044d4803c884d5c004608325ab000348802c247510004008006f108085080660291e4007208f3e5f0000608036,
  0x50588007c080002b067e6080360800b990015fc801247c7f0002c0800871061f888018956fd8002e16d5ec001a0805e2101e3e8800cb8726000d008009a302df00800c08025d901a53880984a71e8006c3bdf2000a27a8754016eb93fc0003a0b03dc001e080006d119eb080209b4790000a084157f00003c802629b4f001360810499000f84860e0803bb9000f8880c00800233080038f013629001806cb08006a0800977a89e7c800c024594001208018770014288062088c5db00004480d6133728000c0308a0003259a6f4006a01df880018047c8800240800b5d018e70801e0800683003d2c800e01a85800d203f0dc00e445ad3c00660804bdd0401208030080a993000d00804808011fb011950805e0839839000084808c7085d4005e08016bd01f1a0806eb6d07c00d0081397b00012c805c081848d000184817408033b90365d48046,
  0x87074001608000ef08005770218a1000e08008e904e86c8046080166d0060488074081070b00103080e2080011b05f58c800c0800713ce0094802608002dd011ff88046084dc030003fc818e081e54700058082d6080363b000fa4828808012b300288480483e4d8400040801d0902df0c802a0800da3020058806c0801807013e00812e11b96c00c0a6f1a4000a322650003808012230024a080428c3284007c0802a2f01fee480fc08178ed0004ec802a032688000c080a0ab0033c0800608001b15b980c801e0802e9d0a822880120d242c000e080094f002b58801c4b8700003018000135b1820805601d38c011e0801d7b0235c88054652ef0001208021f50d503c80a80803a6d01433480121c5678022808318b3000258827e0685dc000c080013704d774800a20b2000032b90654004e08006b905390080c408000a7015c7883aa5ef214002a083cd7b000070801208038dd00af0c802809917a300000c8002,
  0x81dc89000d20809008a0000042081580f0001a481700c4f4c00b801e42c001208003f502eab8806c08042e3001cb08038075d40066c0800257006f08807208020ff001b04801c08093b30001a480360350a0006801f9d0004647f214001a08033d30007908010635790001e0813c7f000bf4808608000a31559088006080139d00a99c80040930ed300002480300800907002c7c8050c67a9c001e0801fd3033aa8800c07a9000166253a1c00060800b1b003708800c08303c10000f0805c08009ad0018f8801c0803d21008ca080d28fd39c002a04a3b8004426b420016c084318d00031880600836ea1000348821236338c003c08099d700017c800c5bc9cc005a3d8ca000c40819f21000fa8803208005955a3acc8252080007f16f570834608005e730e724803204a0600016080470500045c8024042ffc0018aff4640012178518000c0801c2d018e40819a,
  0x80028300f6cc80da0c9b20012c39620800040800aa917904080500807aa10006a0800607165c004608268ab000198800208089ff00044c801c0800f4d00c444801e080afa30025b0802045c310005a08004250036c480360530b00010081c4bd0004b0803611a0b4001e08002690158e880962e64640030080871f000714803813bfd400460800517008be0806ec65bfc002a080042d00bdb082ee0295f404740f1874013807fc0c00121a15f800180802681018958801c8c2ef0004e08005db20cb14801e08000ef07ea68806c080c541001d4080060a32cc0018172b84000c026afc00781afd9c004407e58c001008047dd00108c801215df5000060800823b4cce480a401f5d40010080611b0014ac80662e1fd0005a0800529009c5480022a3fb800065e2d84000a08052ff01dd18805a222fb400540805713011244804e,
  0x50b7c0012080017b1234c08040081c60f000540801e08000ef0800751010e85001a08a7fe1000070800c08000c1028e88800c153320009408018a7007c38800829217800040822e7d00012080020e0af4003a0801e7100139880660f1c740012080011b00f228811425cb30018c0304680044713ff005da080bfb90016bc8044a36b4400105a66cc004a08019cf0031c080362aead4004c2b5b34001416dd94000408003c72bad9c80ba02c1a80018080931100ee0880560800a7f2a7a44803608223cd0001708064cce088005608007cd03589c80660800de5001270800a02aa440018cf3084004e080038f00eeb0800808095b10028a0805a0cba5c00044441a4001a03b0b00070430d700006057f3c001e08018d7003078812608209030002ac85a20800be100c8f880180800b8902bd98800a080048b0064d4806e08001c108002e700c069003c0348e00106,
  0x82f21b00006c801a7e8a68003607a624000a08030cb005928809e080026b08e5bc801c081afa500044483e457c1a4001a08017cb0683f8801e0800277067f84802a08034af000908800a032de400560821563000a48804c080006b080009591eae1000e302a74010801b57400c608008e1003ef882c808124bd000198804808091bd000378803c0800125c9e31080120ead5c0056080074f01b4c0807e08012b918643c803c08433c100005c8024080008b3e033c80360802db3000a58800608d16c00220800fb30277088042080004f03564c8086080180708924880ba06b3b4003a02a4b0001499a828002408003cb0106a0822608038530006b4800608001af59698880b4116160009e01a00c038e0802e6f00118882d008047ed0003d8800608a30a9000084800815b4ac000ac9fcd80032307f7c004208073e7002c50806a08000c1080014b49cdf50032082b7770000b8809408006538a0d50801a0849355000374800c,
  0x803dcf01a8d8803c9d5490000409a9d73000018804a1db52c004273ebb000220e949c002002cefc000408000b5037df4849a080035f01415081d2085726900011480240c43a40014080015d0438c48082080634f0002b880140807a590002f0801c080058103802880b40800a99024ed08020034db0001c08214870000a8801e08212e700048c805c0801ca303769c80041b33cc004a04a45800a031456800b008024cb001078801608018850288848072080050b062508808c0800c310eb600800a0ef76c00300800305080041900687d004e4c9410002c080060d00a8c88024080313904759080040801c270008b8800e9d954400060801369003820845a08000ad222a74808454f63c00f00b9fdc0488219cec00660f9418007e36c64c000ab2819800900295f800080803cb500f3e880660801c99006a24800a47aeb8000608000e50270fc8084c0e70c0084,
  0x8006830126d880088b0e580084834550000a05cdb400302b9d94000c0801acf0014dc8090854034001408007550029b480403830ac00480df5fc01046c415c005801a1b4006808001f70800851008a2d004608007090200288062080ca3900277481f60816147000198826a7f6e6c0086324a18000408016330036c080420804e95039474802603a6900010080099b10c23080020800fa7251aac8096501220001e02c024019e0863dd300005880a00800295015d0882a841643801480801fe1006b288012080c641001e3c8002080bd190032e0801008000ef185f4080ce080260f0007848060080037101007c804808026b3049d148016080f13d000288805a08001eb0287dc80d208678a7000030800e08008050a1564800a08004a92b632080d20857883000084801e67b54000063b1cb400380819cff0017d48370080279500074480180bf46c001e5481d80026080b2ff00248c8012,
  0x3c9b4001e08e248002408018eb09303080c8411f40001c056ad8000c06a3b0000c08032c9041e0880a8080110b003318802a08000a708000b50bf8a500122665b002d86b1e2001ba0800b93153a7480e008001eb087d5481de0239d0000c0800abd6a3ab880065ba25c001e08002a509885080320f1144007203e3f8001203546400283ae4d400420974d0005c1477d8001603d17c00b408007ed0037d480620800493017d40805808050b700ff3081ec0885867000078802c0c64a00018080059f06abb080e21ab9d4000e5152d00024080351d00cab88180080c065000c288040655f08007408002bd08002f902aaa101d20335ac0260100000d600424804c083130100006c8018082fa8300005480d20801bd91a19f080561e03c4016e068dc8007e1d86fc001608074e10146a0808a0c4d4c005a081321f000708803c080606b009420803c,
  0x3db0e40386080696500032880640800d8548609080265d70b40016080b9a1003498811a8b2bac002408000d3080028311c575002a080163901606880ce0800443027eb4812c044a8c00ba0800bcb006500802e080946d00021c801e0801445026d18804e488b5c0014081412900163c804c08007db003294802608005c9005cc0800a1ec12c010402311c011e03808800680800e8f091d7880101255c80018080e9e7000b28809ca1ec50002a080035500d8548116081129100077081da0bd4035000004808a08016f71587b883f6080444b0208048060080033b08003a1008c8d006408003ad08006d300567d001237cef0008608c01d500001c80a8080028111e75c806c0716cc000a2537280054833f40001a081be69000d7c801668aba000d4552da8001c080000b289b00803c0800503004e4880ae0a50cc001e080003d08009070470710024080263b02c4488044080098900556080464fb0240002179e90005e,
  0xc6a2c002a1000029080002f501f910018080089f001aa0808a7a6d84000c52aa24003601ffc8000e5d3d7c00841d929400d60809d9700a3c881400800fb50c5398806a05bd34009c6339cc00a8037254010836594c0044080a3e100080c8064080a7150004748036080a379001530804208030c70012fc809e92fff004200804223000e30809c080037300c8c880780813c2500020880462c89a4005a08026cb088428805c168a10001e02367400100803865016734801a080044500bde0800623198c00661f6708003c080277f01d2d080460800f250406a48042348480000639677400a42163f40180080963100025c801e080350901abf0803459e3980012080044904512c803e0a0b8fd00000880220800f430012e4802a020a30007a278dd4003408034ff000a7480120802f7d001110800c080080f009288804e08007eb00eba480da0807ce5001fb88172,
  0x80059901b6bc80300507f400be24370801b8081f909000f58802e081ffc1000594807a081e637000398809a02e5b40420046adc02241f6f3400461a4990002a080ce9300210c80020ad528007608007d30024cc80020eceb80070080016f03fdc8803c0800101014a908014080033b080035f0071c9003c08033cb0010308018080040700cac0802e528264006e0801d4100b758802844bb48005608001cf0fff648046080006703ed0080c20802bf900a804802488f25c004e08133d3000548802e3d7d0c007840da54002621190000280341d0000c0816dbd0000d88080080047f01f4f8806a105d5c015e082c471000058817e08006fd00585c85c05302ac00280804fff0138cc80020806367000388800608162ef00062c80ac080298f05b08c805008003a1010804800602d698001667f23c0012020ef80006080247f027f6c801428c7a400289326040018,
  0x800c77005cc8803408000c7022ce0801e4a2464001e147468004408012790149e0802a08a43e700008c80d2080080f026e5880120800c2f00478480400800a5720d32480980809caf0007048010080037100b8ec808a21df20003c10ed38001e061194001e0802db300837080540803bc302a8e88044075f80006c1b71d8004c0801871000ab080062d6d740090080392900270c80ba02f850017643567c001003546c00480802e9d02805c80de080f22300010884400802669006188812c0801d1b0106c080280bb6b000021243840006031a6000342c89c8004e080659300747c8050080025701381c80220800407003e28803615621c001830f5040038022da4008208000b5080011b016999005a0963f8500000c80200af7bc005a08000170a0b40807c12172800ec6b71f000161aa24c00120800e710ed8a0802a08053150058748002026b58005a,
  0x168e8800140811407000140801821c1f00046080217d08937c805a08893d1000030800e0800b6f1a99d4802e080e2c10012d8813e0800977010c448078278ba400ba341208005c080002b08005e70b02c1001211feb400ac0318e4004eb1c8e8003c08002c5080050b00cf9100a208001bb409764800808017bf002614803408b614004402737c0066081a70100122081bc817af80330328c78005220742c00c8080161b016edc804e095c68000c08f379f000020805808055fd000c30808601b884015006b29c007202f7a001020801b2500228480a808004bd01b904801c03336c00b4080022300705c800c085cf830001a4805007d8fc000a36a9200018224c10003c0800bdd001c08800608010c1387264802a08000e308003cb022a59000c080215900c9c0803c027be800380812dc100011880040804bb30201f082ae0803d1f00472c854052998400180804135028f0c801e,
  0xb1771f000008806c092e359000020804e080058108006470069dd008202b9800002081b74b0004ac806a0800cb90049f8800602733c0008080087101da1c803008000496708f480124faba8002e0807f3901338c808608043c700292082dc3541480028026fe8000e080325900646c80b808005575103fc80980801aab001c3483360801e1704fd5081b00802f2704bc708064035e980032081485500173c805808054eb02eb84801e045888000c4521600024d11e88002a0806b4100aac4806c080031d0056f480020800511a24808801061615800180aa178002a08035650006e48012080a4ff000a20800824653000040831ff9000198802408003135085c0804a01ba3400dc080069d0b1c6c80ba272b80006e85788400de081b6350001d881660802bfd0752c481100a27e402dcda999c01c6039d38003816e328005e08004cd0038ac80c0080134500f21c806e0b95f00064,
  0x8092f3000ff8801208001c102986480460800fe903bfb8800c080010f0105f080240800407a00488800e080931100e774803c77ab2c001c0809bf9003a14803e08005a7081e00811808001cf1874108018081b03b000660805c080a7b90003e8805808027530b13a880184af65800a80733980054080102b0a68f080182ff2e00068098026b000010811a080232912078482084c5e7c0302072e7800400800d69010188828a04da74000c081e46100008c80526474a8001a080a93100034c80400453b4002a080307d00f3f0802601dc8c00280805d190002c480d807e4bc00fc12429c002608002cf0195208010080029303b940801a0f7904001e0801ecb031970805207d7cc002004880c004e080009d1fc79080582374e002460801fd3006e7c829a086e4ef00006081bc080bb9d001ed881b80b530e1000008800c0803703008f60804e08006f1016dbc801628711800263dc654002a,
  0x813bdf001600804c0328980030080e02d000138809637473c003e01c66000360802cb70015dc809a08002ef00534080680800e5900175084d80815a910000c0804e08000ad6a692c806208141d9001f608124080025f00787881b0080138700e3b88030082c30b000ac880140872647000050803601c294004c08006f700936c803c080046900a974805c0d3084003a081e0c5000078812e0eba6c0016080031d29b3808030080267b001560802608020510057948012132a10000408bce310000a8801a05b31c002a331b2000d03bdd80002c08008dd5b0cd880c408018a703b460803e0800d2d00c8148018858e84003a88cf80001a82a68c009a080109d23d46880126a1904000228e0700238080727f0034808140080003b080085d051401031e0a29bc00ba0512500210607af0013215dc6c00162f7420001e056ff400120813d81002c4080504952e00024,
  0x80086910093c800408018b90ce72480120818197000c60803e04bf040036bf45a8002e08004190ab80480180c8b5c001e3bcd90001803810000620800c5f03ce9c80ae63b92004323eba5401ea08009c7004788809208000a70e2fe480540800373005c1480cc12bfb40028080a1ed002334812008000c50950c480ae4358b8004408207df0000b0803008015cd001bd08004086cbb3000048802602be8c006094f7e4003408018c1000a14802a08020c308d120800608005d1008694800208001c908002410468710016080092b036cfc8014085fb0300002c800a080151f003528801a08418f3000044802280db700198d8a680005001fae003ca080120d00b7fc8068b94ba4003c08003ad01ea24836c0a4894007008002231634dc8006080135d04e24080180800305004f508032082427b000f9480ac0807dcb0002c4802618df48003c044c3000165aab6c002408007db00b784800e,
  0x8002dd02b8788024140550001808009a3192660806c08079ff000318803e080089b00d2f4802849afc40074127f6403fc080051b047b6c80160e74b00030433230007808001fd00b220800c080042d02d3a8800c0800833004c508054b6371800ea08023b1054384802a08006f1009720802408013f30cf378801801e2e80026317884004c2c6994004208025d9000fc0805ad8b8a4008609aa8000103f8e20008003c3e0002408050d5000358808e276b7c001e557940008c494dc800341569c0000608043a500057c802a08000c504e2a081100814083000a4081ce23e4a40090021a3c0126080c0f100018880d202474c008a7535000028048f30001e08024dd016f44808a0800b6f00282084748877180002082383700010480360800bc3057b18802808000e31cf068800e0a1b7c0004080664700072c801e08001bb0717a88026,
  0x76f0801143e8230017c20dfc8001c04cd4000721d226c003e05a52000303a460000482b6f90004c0212280008083de7f0004588024178e800012080195b00208c801008004eb08187c80740800397103234804e573448002408050ef01d530802802d8a0001808193f1000b70801402f0d8001608008bd09f324806c025fa400ce90de2802f405cec0005808c3acf000030819215e70c014a08001af0d64b88042217e24004a0803085033640803c01de58002405230001420f3894001ea3b0c001ac080011900fa788046080157f00120c80182081dc00740c031400340fcc8400b6080079f03b990801823aec0005a2ae944002208052db00ed4880140805b49000ce0808e0809c2300023480c2056080007e33955c0276080835300288881bc1088e000c0080abfb0060e08004,
  0x800161080099b00aea9004a08000590654d4800608002e30c0e78804c08003e51ddb70800e14a09400400801e8f002d6c808403242400ae0801127001cb080360803833003744802c0b350c000c0ae5a4002808000650aa46c80500e2dfc013c080335b07dc9484461512a000300821a09000100800c0803457007bc8806a08184c7001af480360800377010968800e0f0524000c0800a990e1244803608044290006f8805808018eb0c6fa8838c0800083080011b6ae14100040e8d58001808018e5008e6880061169f4000e08fd6c300002080fa38010c0078216c6c00020a9df80066080156b00361c80a02c532c010a08003fb00ad1880ba092196300001c800a068fd0006801ac80002a35869400fc0de824002803c3b4001e08035bf03c6d880980654b8003002bd38008206020402100800053080013704bf3d029c3ba854000ac73128006808008a55289688160,
  0x80fc9b005df48076080048101e3c0805c215768003c04e590002805d9c0000c080a6ff006708801a080062b027b3c8004082602d0009b4804208d4a470000788054080069d03ec4080540802501001c68800c26070000961ccdac000c08092210015e4807e0345c00276146d0c011001b88c003a01fec000200801d39158b0080900805c39000520808808004cd14ac308108455640012682b72c002c69bee4001e080033d0a5da0801e080132d0044ec808a06d79000a204915c008e049410001e11c4b4008c0802d3b002b1c80e28e276800aa0801e7100f94c80a8051eec0016821bf8003608001af01223480563769f000340800b3f02ad9882f6092237700001480ac08006cd0024fc801a0800b118f1cb0803c0826ab9000c88801e291de40052080130700124880080802b31015c588154a958400306092a54700000c8038af678c002e,
  0x1e9d7400120817aeb0001b0807808005d50043e080ce0a4b9c00106199d400b4080006105d54c80e008008e900a81c80e2035bc80086022a0c0024080033b01fad4801e0807735005b28800404c7a0006608022ed003624805a080023b080049301d2e102280ce3d0001a055d3c01a808008bf622ac480e66b4280000608047350195a480060801763002f9880941da840000605cf3400d20802ff5002bb0811a08002d702252480501aaeb400180800611015334803c08025130210a48010080134333e154802a025020003e5184740018051fec043e080326b0229a880d8080030508004b1005349000c08022630162708010a1d8100066080253d00c60c801219662000a40ac2c8008244088c006622ff68006c08000df0800283010531001ed128e400ba0800137050400800e3b94d4015c080080f16358c80402e11e4002408002a1195b04804e080735b007ea8800e,
  0x20bf0002e080a075003b348074080092300413c80fa080009707b318808008078e500069882e608002396b2efc8012c39d98005a080d7450001ec8056080794b000278805e08017410252e481a0086d96900002c807e6605300166080007108001f707f64500180d0a04003c08058a300086481be031ae000181d9c3000d8080008b0766c0807c08008590bcec8807a027f5c00460800b6f122b0880060800737814df4802608010510031708066083e1310000dc804628be28000c476400001e023b8c009c080eb9d0009b480b61482a00414083048017808001b1834d988080084ea910000388004080565d016b00802a0a151ef00000c809c08021e9003b4c800e041ae8005816cba8005c0bbb5001320803191002f6c80360800cf707e620805e88440c0032080524500760080b408002330f86f8809a080018d100a34805608052190004a8802809eeb45000018800c080050b0183308030080155f341cd0807e,
  0x359b780016080027700d32c800e0636200064081e089001998803c34b4e000780800883009630802c08065ff008ca8801e05a2d4003408000e901944c80680800c110013e48042080b10500046080520cc1bc00b6192b90055601f6bc035408002ef00a8b4800c0a755c000e0819580010080189d001a88801a200c9c00360829d23000d588012021a5400100801ca3010f8c804a801250002e08ab9590000548020163dfc001c0828ead00018c800e08079a3000a4080420f6e84000617e070000a080058f017a9c800e08003d1003c8080540d0aa8002808024290011b8800c279ff000ec0815797001b08801e03364401440829f23000d3c81ea1ae800001a08019330031248048186e2c005a1485c80028147f7800bc08e6c00054095e5800960801f990b61ec800a0802047006c18802ccbb480006a0802f75000c9c800e,
  0x801a690047f4802c0800bf518d53480060800061080025f1238b10028600180000c080229f004ff88024057ea00096220734005a08000e525b9c08002080002f077efc80120804133010f48800a08005ab03fb7c838608bb33100002880f425665002064afec4000c08ff53b0000448022080018d04ffc8801813a4a8007408395b3000170803408001a320d52880360800c0b9812c48024080085900864c800e01e1a8006a080127d00a08c81d608004cd008c78802203d65c00440a15dc0094080243d002bd48002087929b0001a081ba080028775a794815e08013af0f833080420801091006cac803408027af004d64800c2f2f8c015e0d4ab0003008af1000580a9ce0002a02b164001a0c093800160804807026cdc80780802e5b0b322c808c08000ad0320148364737484004802054400022ce178004e10000435c95f4801604350000240c0a6800960801c3300105c8032,
  0x256800056978b7402500b1864001208004bd00315080c008157450000f0800808001e700a480801e0332bc000a3b697000200800d852b9a30806603c3bc003018fa4c003624c0880006080003b08000953c3a35000c0800d2b00e24cc0480805eaf002b04800a08032090989108012080405d003924800c019d1c0116ce9918010208046cf00058c800c355cfc0028158784008a080009d029568819a099e30b00001482e208110f500211081501afb70007e08018fd003c1482460801f7b030038802e0805d05002cdc80060800e1d0052e080360800025285bac8006083088008c092a83d000010802e27702c00200814959002204800a080013d02cfa0804e086aa5300003c80bc08451f100004c802201f8480042080ef4d00152480140800287080042700e74d00461a90d0000c0fdcc8003c080004307b84080840804291000d38810e08001eb02afcc808012d8c403283f53ac000c,
  0x8010fd426418837808049e50004788004080178d02e2f0802a0800773501f6c801214f56800b4a93a10001208000a30212dc80e408018df000cfc801408017b900230c8046080bcd5001d70802408057ef02b3f880060803983000bf480180dd1cc000e0800c07083c9080be04ded40050080026b05270c80040f8ba4004201e40800b608061ff008d7c81360881d000b60805b2b005c3c801001d49c009225690000064fa34400a0080084121a5848054080141b003dd4800e87eb90000408099f10061c8800c5afc9000740913515000028802a01f6c400b25c2dd0006803c4a00028080007105be90816e0805e1b0115bc8144080871d00033c8396,
]

theorem S0 : RSFrame.seg 52065255000000 52065255998504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100555450414115551555450555511450455551415555555555455041555514451455555415554455410455555450441455455551555554454455455550555451451555551515555515551555555451555551551555555555551551555551555555555555455555551555555455551555555555555555451555555455555555555555455555555555555455555555555515555555551555555555555555555555555555551555555555555555555555455555555555555555455551555455555555555555555455555555555555455555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065254991808 0x0 D0 7583 = true := by decide +kernel

theorem F : RSFrame.finOK 52065255000000 52065256000000 52065255998504 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100555450414115551555450555511450455551415555555555455041555514451455555415554455410455555450441455455551555554454455455550555451451555551515555515551555555451555551551555555555551551555551555555555555455555551555555455551555555555555555451555555455555555555555455555555555555455555555555515555555551555555555555555555555555555551555555555555555555555455555555555555555455551555455555555555555555455555555555555455555555551555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065255 * 1000000 ≤ n → n < 52065256 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065255000000 52065254991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065255 <= b) (hhi : b < 52065256) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065255 52065256 RSData.cov b hb hlo hhi
