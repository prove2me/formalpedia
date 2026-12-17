-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_52_b52065320
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:55:38.956828+00:00
-- url     : https://prove2.me/submissions/7056174c-218d-4e44-947c-306b44f3a93a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065320. Every even n in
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
  0x811ccb000c388118539628000616f74c002a08093e5001758807a4095a4001c2015dc0258064404031e08005032ba07082820801a690cf5dc802a080092f01b0d880740801c3d066fd0800c3b2ac800422e1d2c000a3da700008c0cf298000a0803daf01e48c804218021000187c13a0001a080e54b00025c80e4b097a4000c02c944001e6ae0d0007229b78400720800bfb00de38803a08007db2fbfd480262a6658000a080098500a2cc80021072f00004357ee8000e0802c590006c4801812bc6c001e080092500dd20811a0814ced00010c801e487070002451e61800c07455f8004c0f83d0009601c68c005471667c00120845f31000168815e0800407050924804e522c8000067df4ac000a17a8a0003208020b1000a948024080004908003350688e5001c04a424000e32eca01634,
  0x80b158025203ba6c003c08823310000548138080002f0d3eb480021a0588000608003e501013c808408011690242d48028080206500c7ec803c080977f00092480501b2d4401086aca2c00a8080051500d2c48088277dac02cc080a4f30087c4800610000c50f1748803408002f52ddda0801408038c500a5b8800c080040f004820801e080121f417a2480123af7c0001c0813ed300043880180b0238002608009eb1183e4807807722400f609cc1000340800107112308800eceae44006c080004706135480160812125003b2880421a906403d40804d4103488c830608008e90040708042061a6c01a874b554003208001f36d2038800401a670000c0800ae7008688800c0f7200002408005090baa38801a5bc0dc0060020a94001e039ff8005ab0368c00160384d80014080127d0a6280804c178d5800500804255009518802a080191b001e6480ae,
  0x15588801d408f8f9900001080160858f7b0000b4804a0801f4900c6b0805e098ebfd00000c80686024ac02a66e4c68000a379ca4002a080446f00ad108098a84ac001862909fc00b208eb3ab000030800c2c1738000e07ec440010080067f0090fc80121852980012024c84009013d34c002c0808a5b00514c80a00772ec007a0804ded010bf880542bada00196ad1e34033207b550000408000df0452288020087b695000038807e02141c01020801a350a18788336019e74004e081dfd1000080801037a3a00030080169310b600802a080044500620480308468dc002a08022a3130548808008837b9000058803c0800dd500db80801c080017b0314e880500934177000028803a2f3484003e0805dc7000758801201c204002e01b858006e0802e3903c724806a0800059480eb8810408004c706e78081381752700076080108502970c819e,
  0x18df800020080003b0800373095bc100e40356d8007809102eb000028807043822800c608024d9110094820608009eb005c50800418388800380cb3d8016e0801613055ff4837608036f70456f08018084d131000060804e0f20dc003e084608005e080f971000d8c8048080116f03adf4801e080001708000971ae501005c0315e800700800fad007ab8802c080035901201080103f92700008080070900a7e0802e0440c400540805f3500adc480328e89c801e60800713afee2c83b802ecd4000e0677600042080062300472c809a2846e8000e08008710198dc800405b4ac0026042338000408009251a87d08060037d7000140806fe300f0c8800a209a540032080380501c930803c046bb8001e0e482c0022080015d05fd1881c20800107080014b09c15d0038ce9b04000cbdbaf400280237b4001e080021d006f00802a081f6eb0011dc804e08006d301ab5080bc,
  0x82a6770001cc8082039af8006e080625100ae7481c22805c802a008036b9056588802808009e30048d880b607eefc00180800fad45abc48016136b90002c080150b0662f880220800851567d44806808119ad000ecc800c0803bd7000f4c800a080a5530005588024080d09f002a3080301141b000780800175052ec0802408005e702a9d8807408f005b00005080a2080144500136c8070080048b07c1c4809c0803419036dbc80c266149000360290e40010080281b0045fc80322000c0009408003295a9f18805a046cec00240803fad000594802a0806485000348815c057a50016446fbf800f60de6ac00be0800d0f0cada0830e9ddd2c01660bb69800da7e49fc000a08030d10498308036080019901ed2c8026080120d0012e880d6080003d10ee34801832726400540800293775adc8012080004908ff70805408005a7003a688026143fec000608003290355d080520801cb700120c8096,
  0x1ef674001210acc0003607d8dc004208000e91dba508028080564b001680802c0c1b08000a082f063000894803008011c500b064801a080103956c68081183ef6d0003c0800af30076f8801a0800aa99bf7f4808a080298700173080ac080c9b50010c8801a02731c005408024f700394c8126080f1fd001ed0802808005ad0680408308081723300011081b6030d4c001208001b702f4e0805e08252770003cc803043fd1c002608006b900705880f007910800480bf91800700804393009918802411f760000208ca90d000074800c01e37400248d8bdc000a0800a9f0651a8802ab9756400388327d40028039c8400c2083647300029080ac5350c8000e081362500016c80040b076c00147284dc021a0b4bb801260b8ee4004e0805a9d0005d0804e08001070348b4800c19902c0044080009508002c502a365000c080fb4d000584806608002e70108d08042,
  0x8002f50752ec80300484ac002e080ee6700027080080c3f200042080206502c6ec80ca080002b3c1158c00c080016701125080120804d510016bc80320826de9000cf8804008012b3021738823016b178022c0801d99031650812008011fb38c8b084160ba7101000004804e080b11d0099c8801016f1280054390de0001a08001250221e4802808005db00fffc802008d5cc000a1f61e8002c42a6f0001c080017b82bac8806001d748002a080199903e10c804a0815cd7001910800a2632bc00560800581077150800a03b5740014084de370000dc801e1f326800162caa44002a080166d005268804a031814002802076c00aa0803f910018a080be25f6ec001e080071300904880680803afd0102b8813c080073726592083a80800a631b8f1083f8385ea00016080123705655c80120801dc5000e1080086ef5c000042364d8003c08000ad08001911095c1005a06ae6c0014,
  0x502e00024d2f078004e08011d102ef14800e03ef20018404594801ee05ef1c00180804ec100976c800a080157d019008801a080f1d500046480288451cc001a0800c8931de40800a080125f0033cc804808033c101ec2484d0051cdc012a0801aab0213a88114080b141001c80800c08004552aa3c88012080095f0054fc800605b3c8002408002f92a52b0802a22fecc0038080358d002a8c80100803ffd0004148008088784500007c811e080abfb002040805c0802b690008488192a2a7cc00de078db8000a0bac3c0026080013302d9c88030080249b000ed88048080078d2d5c78801c08004934ccb60800e0800b6f001ccc800a4a6850000612bf4c006c082b9a500008480240824a4b0003b4805a146af002ea08052db000f1480d2374498028206685c00b20810f510006908030080bd67001170800e0306d4002e0805a6701e1f8803c0800b8900afe0801a0801607067c1c8060,
  0x805a0d00c144807a161000001008003d1013ce08044035af800720802cb300b42c801208009ef061fd080120676cc0018028fcc002808003fd06e4fc803e08038990397f0804227121c0018069cac001e080015d01a5c08058082b2f700009082280336c000060800a63003a5c80e401b09c000e4c34f0004e080099b0078dc803aa45d40001ac8123c003a0800277080035f0117a900200ca11800ae19df8c0006080033b213f70c01ebeb71c0024067f0c0076099180002003764000480c9b900010942c90000e080016101f73c808a983e6000de0806fb50067c4812ca5a00c007808010c9000ea482ce0800053080006b060cc1017c08013c3045e4880e4d1c3000040022c80003e0c7e7c001c1eba3c00740809a0f00018480061324d8004008358af000048803c080035b0c3120800c0818fdf000708802c08006c501a0f08028,
  0xe41340004080931900d104803e08332bd000320804026a06000540efe68015008006b917e4e880060800b890d46ac804408d07bd00004480163218880032103844004e345f68002e080580f0009fc802408018550015cc800e0800c950014488010093dc800180800a312eabc88512020a8c000c244acc004008002590a6494802a08421f9000078803002944802580800a1f005aa880de0802f270004ec800c080031d00cccc80027b4e1000363828ec000c1eb284000a080026517db58800e0801a11001174807e436660003c086fd800b83be518001e25458c0050084412300038c80240800b11004dbc80d0080546d00158480360800115080043f02ee190056080224f009d04801e08004e108d2e08040081449d000c60810e08000bf08015484220ce180003a0467ac003e0807b9b013ab0800a08001a305dd2c8014081cf69000adc804609d69803a208b9cbf00003c8048,
  0x264480044142ae000483c5f90003c0690b800360c5c140016949bc000260800b7b0320cc8004080229f00c2048012080da7700034880144fbbe0000403049800aa0802231004744808a07e9d0005839d500041a57c7a4009608008dd049b608014550ca8000c4728a0007010878000560762dc000c080061f14908c80c0668b9c020e081df1b0005a0821008000df0800305031e01005a3fe7b4001a303218001808006bb018c98800608002ab38c014805e038ca0009016d700012208006b900745c800a0c92b800da0805a170020bc801c023964000608196f7000c9080680801e17000fe080240371a8001004a718001433cbb0005a49172c01020f73b8034208007f7001f9483fc080150b03689c80160803991058d108006088d47f0000b4802602ab08005e0241a400240dacac0038,
  0x8003ad00d9608010080246b001c80807208001a30bc16c805a0820af100103880680a23b801c8080564d001b8880ba020d2c002e087f9b700007880c00800f4d00e208809806c4b8007626d2dc007434432c00340bfacc00360d8f600042080083f04c2fc806e082904d0005008108081016b00029080940e164801dc0b04100126153df400520809de70021608018080013d04ec908038082d8db00088082ca0837fc900050c808e0802da900069080200804d0f002150801e0d3c94009604fdc8001c933ff0000c0803635001ed8800c40a340001e08155e300246c804208063f502670080aa6f502c003a01e3a802f408000d30178b0800ec5479400180800f534f669c8006bbfd68002acba82c000407037400540802fa5000b6480e0029ee40066081bd250003888058b61df8001e3932f401ac08008a5007d14814808024cd0e1c2482d6,
  0x87cd7700002480aa02be40006408000a708000c5026b0903c008008c3024f48814c1a7520000a25a97c000e08043b504f730807808012710182c0809643d15c00100800c8994bc54803c0818b650006cc805c08d4240048080137b032aac8054049a8c01fe0800c730d87d08016029e8c001208002ab08008f9005ac10002029b6c005402320401020301d000940801ad71bf738803631d004001808046c700054c800c06a7ac003008006d90029dc8024080019900d71c805a080568f00286880c82715b800f6cb530402281a852c007803736c050a080834d002618800ad4ab1c0012050af0001e08009c77b30cc801414f4ec001c0415ec0042081b02500009080860805f57000b4480220622e0002a02616c003608168fd00066080500800f6b0153808036b4d874003a081091b000d2080540802501009b888006232c7400120802c17003e888014,
  0x8c4f000ba0800cf1001d34802cb36a34001608007eb10b4f8817a08000c705624480620805e3100cb2080220802c23000ffc80a8076a64015c0801a7b00dd7c802c08007f7006c4c803c0801b3113fb7c80968377880046394b54008608093dd00ec0080100800f591ec2a0806e02dafc005402df4400220846c330000d88032a1b0f4001e2c312800ca08054eb01167c838c085329900013c803a04b708002a080013902bbb480020803aa9004000809604adec00042a6ccc00501557f400709abd5c000c01b0cc0006976cf8005c1748f000b80f3f00054e5bbc8c000c0800ed10024dc802213f1b8002a08046330008ac801404f90c006408009f75c1ffc800e1506c8000603122c007c80cb8c0030080180702ca84802a01af1000080e0c2000100801537003e40800c081755d001ba88068080142f002d388022,
  0x942bfd00000c8062080169f05b1a88052080c31700672c805c0541cc00e40807e6100047c80c608002d777de6880be08008c30075e480480800e2700810c801e0388500026080064902310481744ab8bc01841cd52c015e08002a1020be880761171ec007aa8f3b8021408006170a8ff080420800e1d03c8dc80b0340fb4006a08009a9857e388020497968002a0807f61003efc808805535c00660800bf5015558801e080205100c0fc8024080260f003d5c802c14d04c0048080c47300025c80ee082fc4b000120803e165d1c01c20806e930013a081c2080d8f5004d8c80180bae5400700f60cc001e08005ab15a590804e083527f00069c800c080103f411dec8062087ceeb00006880d2065f6c03d610e348008c08000a30800251029591005e0802275016f14801e6b2188001e0802821000cfc801206b268000808584a5000028808e0377c4005a0800f4f003a38806e08553150000748046,
  0xbaf60006e080556f0041fc801e0800161079c1880160803ff10004ec8050080074f00e5c480960801541002ad080460bb1ac005a08d090004807a640011408001b13bede880f00801e0b0c7c38803835fba8006a02e644001869bcf400a808002ef0152c4802a080178d001da0802c08055e70191a880a602c724018c0802d4905157c830c08089d1012d2c8002080064113aae8809471c820004408001078f65b88078019748002a08001f34aabb480161f3ab800140823e2700010080282b1a9000020811c0f001ec4801e1522d000944be5980038180548026e86bdac010e3c4ce0001408006fb0020f880481bd6e8000c0a3553d00001080d008005cb00c0f0809808031b1000bc08100080008b0ec0408008b8b8b00040088322d00003080480800133054120801a080341b014a64801e08000ad080017b018471001809b380001c08f0e6900001880120862f2700003c800c,
  0x93c78014c514f7001d208020a1006414810e04ba50010208001eb00999c805c6e7b84000c19c5040058084298300003c815c082e4cb00009c80ea080028108002b302442100260478240018344f74003605f12800a284f01c0052080090786a09082cc0801669000dd880100800049040848802c3f79c000340640c8003e0805f5d001dfc800a08001a511ab88807a08002b300b60c80a80803e0904a624801629b998001e08092b9000714804412b5cc001e028468000c0809737001c40803a08005294b8ed480146a15fc004e62b678000c51cc70001603120c00440837e3100059c80fc1ea0840018081724900052c8036380ca8004e7c4a34043c08000d309ba9c8006080051b08006b90057a9002001acf8000a0706440020080464500047c8028374d0c024e55901800729d5d8400781223b400068b29b80004,
  0x9764eb0000108244432a980062c135f4001608010f321f76880320b5d54006a083a3c10002a0802a08003f501188c801e08904af0000f080020801b25055c7c8052080060d0033a8801801b01800320800cc700cc64810601b55802a208051250006ec804208001d300f50081303c966000ea0b8554007e07b5d000244b53e80018080155f0192d880380c5648007208183cd0000f48036080075701ad9880ba0340ac00b8027b04011c08130c1000fc482e008000610d15d480140800c31007354800a080b8f700018080500899f83000020802a080172313f18c805808080a5000ef4804808004ff01b24c80d408003f5028e8c807e033ff80096080e45500068c820e080f7cf0008a08012080669501fa4c803e08003c70280c0809678ddd400cc0801b9d04a66c80b808008052a67d480481000067264b6480380844f4000a3b7b5800300805cd700880880e008037f3001718800c562e40001c,
  0x83c67d000094803a0f2940008645f9dc004008025cd000a448018080fd85003bac84e26d00c0017a0800f29001bbc80341ecffc004e16b408001408002415a4ba0803a0803b9f000954801407ca1400242fee3400a6080682d000a508012083fd3f0002dc80240807bd3002514802690536800468f4474005a59fbf8006c052260001e08000ad42840c808403590401c43b41b4002e0fd4580044081e2410009d0800c02433800f008c552500002882dc0344c000100801ad5002a60801408001df32aec880960815bdb0021748034080003b080006d086de500f8056114002201c0b0004e3513e40012046590004808004a90983a08062080413b00a32480103f903c000808002e70684bc801c08002a500d6ec8018080067f008ea480cc2396ac00c00b6d3c0020081816700052c8078080049d098f9c80c608017ff00299080840806629004dd8812c,
  0x23850002aba51e400140801a7d00eb6481da083d84f000220844a08004e121f514800a086e9bd00004881100805f3300c088802223b4c4008c080429d004a548022082b90900040880120800761002f948026d3e278004c2d1a700012157a4c002a079278008a0838b6f00033c806e78b43800280800293008a78802a080427300e2148014080630d0005448018081c8bb0002cc802e08015172b8750803c08006df1d7be880060802395004c2c804808188c5000174800c0268ec00542cccc4001e3e6220000c01c09801bc08be9ff00003080620f81bc01ce080db3b003310803602929400a00c24e4007405732c00220800af104c9f880f008012790abfa88050085a1800100e0328007e01d754002007d73400be0803d85003a8080020804a5700371c801e080157f09c140801033dce0005408001b108fb08801e0556bc0030080d53500015c8014,
  0x7c8c0c004a080881b0014208034080179b2104f88026080277f0f39d4802235c1480012080018d011454800808006fd04df5c8034080e1c100272480840800b290065dc801408323c3000494800a0800b1101b9a88074887da00018080215f019f3080a01227f000780803d7b01ed80816a080b9ad0004f4801202f728006a504d7401a43cb6dc06440836857000344805a186650001e08026dd000944801ca684d40008b6653c0016158880000c291d6800440800c110182e0803a08008bf001cbc803205c218000c080051700c67080280800161a3caa08018080148d003e10803008e6d8b0000308056080012502311480d801da8c006a0772e0000e08005b30239b4807808018df20f3fc802e08000c70182b881880807cf70004a8800c08031190945d0807e0b7304002805b284003e087ce3d000098800a08007cd13fddc80480ac401900000c8042080024b012de080660f900c0042,
  0x80c2930077688022083b47700033c80902f313c0056080163d001088800c985490006608031ff005234807010fb84003218000133064608024061738001c08001cd175aa0807a0803db5001f7c80580800edb03273c8138093678700003c80c86e3174000a08032a702e6f8804e081006f00147c828a080064110faa8834c082e59d0002a08012080178d00ad34805408023dd029cdc807e0833cad00025880ae080041908004bd00e005008018d444004e112e20003c940f48003094abb800182ba0680016127b0c0032080033d0e5eb880a807566800280800e8f003858803008039010136c88032a88a04000c0340cc00460824cd70001808008080010f0b1350805e0800061080055d0725f5004402968c020e08056f3010a1080500805d950197f08028080353b041220809201b1640118080446500066c80620821b9b000148801208035bd001f5484ba05bef000fe074ddc0042081321f000230805e,
  0x80016708a75080e408078610003d8814a08003c7087234811c1179c400480aff0c001e08005113f905082200800b1b099c90801803042000142086a8001c080094d05af00800e08058a30004ac80101753a4005c02e6c4003008016550037dc8040080100f005c348042080002508001cf06367900da0802b3d03436c82580fbdac02ee0289a8000408402190002a0800c08000df0618a88006088631100003c8014b1798400843044b4004608001d3041580803c0801b7f01ba6880d80815589000828803e1e16e4005a03ee1800160800d1f2c630480c67f1bb0020a3e39f400320800925001f88801c22524000021bda6c000c08001f7080031d0240d5009c01c3cc005a38ab080036085ce1f0002cc80040800655002ba4807a080bdbb00037080dc080026b9729a8831e0800257006d8c823002dc4c00ca9710580044080d18700176080045454a8000270442c001e,
  0x802135024bd08020080b9a70005b080060800425005404807c08000251bc1ec80480209dc00380810be50014b480520bf898013e6cda040044080a129001abc8226329e38011a0b41a400ae081770d0011288006097554004e177a20002408009e3001cc88152a67c5c029e08007550058f8816435fc90005411e80800062c0464000c0ad0d400040800c77011754802608bef31000070801208087c0084034a5c00e4033eb4000a080413b058ae88030080073726b33880600621180012080127300bf6482d20af3a000100800377013b00803008003d11198e080380b2d5000dc0801a510024d8801a172f3c001208aa0a100002080280801a35003270806608002410264e48188078af4010208004e164cfd0802207c2b4000e034c90000c08001bb49248880460b214c00c80805a0d0073dc822608b47000a240d2a4004e,
  0x800cc7009528801484f1f000280802113030c608072089426d00002481aa162f1800c65796fc00920803f5f005b8881fe0244cc00b479be4400480815d1b000d3480461eb0b8000c080065306fa20802008371f300052080ae0285f4002208008ad092640804401a888004008024df009d68803008020a1004de8805604bea40006065e600004080cf9b003bb8801a0ff77c001208003d7080060d00a041000a080006d26694c803c8f844c018602365800020804a7d001064804602056800360805a1700059484f2d9dd78018eabc1e400101ee4cc0006080024b12ee8080620a071400de444400005418f8c8019c083ddf30001e0804a080115914caf4805a08610310001e8801208b42c004201a7500096080c56b000e5c8010557e8c00060aa898002c047c8000400802ccb000c008060086177b00024080a80809ce3000d508030,
  0x80091d03cce480126b91f0004245f4bc001a080037758c118812a082f36b00096c80f00800eb10485dc827c0ab5dc005a1274e8008a123264008a08131ed0002d0802c080004f13ca78804208f944000a08009d9025da080443767d8000a080404301b21c8050b1030401069f05880032288a0c006608182330005388048059f68006c080e5cf003f4082460803f6700610c81ae08002f508005150104e9001a08c5df700006480281343f400200477dc0066085fd8043265277400040253a4005c0fac4c00540879bc002817cdcc0042085008005613202c000491f2b40006659f2800260411bc0004030e04002a3d3d40000808004a300a270801c080086908ffe880260ac61c007c8c4684002408004190236c4800e09fa2a300001080fa098d46f000024807e080bea9001e60821e05ae2401c6,
  0x100ac4021008002a5009c848026055870009643be6c000408016a9079b0c80260805f6501c2d080ca05214c01d4080f0e900069c80c00816ae300039c804a79dd200028082c611000090809829c02001061ec32400302bdd240026080860f0013288072909c7c00480800dcd00d0b4802e082f29d00061880bc080195b09806080242b535800120811999003964804227a990000c085868007008064090005b88084080883700f93082540804735004808806408022e5001e0080329d3a8c005a2b40f800765dd95c00d890df740122092d16f00003882ca08033830004b4800c0801273073dd48138614a34006408005f369d74c80060804e4f011e38800e30dc7c006a53029800140800c9d00220080041c1d18005060de580114148db0023401d6a800760845a6100003c801808001a304d76c802c0876d0f0000c4802e081ec470001988042,
  0x5b62dc002e77dca8000203410c001c04a12400b610c9d002462fda34029e080c70700046880f24af62c000608007cd0bfe78806c080011b184f40818a0c18240026080080506aea08066358ec40030080030501e88480220813205002f7080360abe0400540800dc70208bc8030b5c7dc008a84e148000c242d90005c0663b8033492d27000560aa0d4002e080e3fb006df8800608017ff001c5c805c22951400d204abc001920801087001dbc819e08eae0001e05e3fc0016080114701b198803018ac0800960470dc005408005cf01ed7480120800bcb0a37a08012087a93f00002480a2080003b09ba78804a329c44016808020ef0070fc800608002a14e7708803002576800040803bcb0004e0804e0808233000f3c801e08001eb00b3888036080101f002004802406cd2c00a40800b7b046ad481c6080135d002e808132,
  0x5a66000060789cc00de0811f2d002c8881800801d2300409880081f7948014208004c7006a7480f608df9cd00007882ca08194c300051c801e0800283061158802c08001bb0800599010d91000c08487ed000118805255956c005cc1d92c00580844a9b00009c802008004bd0800511004035001c0800bf50bc13c8074080090739967c800a0ef148004a0800dd3005b9c80a20f214001e4063af8000e080730300f22c81180a59c5b00000c803201fbb8004608299990000fc80203cffa40006a27ab000766e8cbc001a06d670001208007d300259c8078d8a8a400c626647002caccd6dc00121d267800281cfc9800244c45e0002a051c84000e09dff0000408000ef012d3880420493ec004208006a101ed20803601b90c001a03fd4000040800a6f03f3a8805a080ddab00026480f6b6ef6800124bbdb4005a085daa30000c08176,
  0x85e17100009480103a3a9400380800e4b0027c4806c03db8c001008061c7023ea480540801a211470cc80b4841c2c000e08013ff02874880120800061080009d1143ed00540c8e640010178af4009618000055506e0806251cf4c0028b5653c01be3f0790016c956f8800560800301080044300be350172100003b1930688012039894004208001a5800dc080a202466c00bcc1dc14004c08297cd0005c4801a0a61a8001e6a00cc0046080125f0078f080c85ba860004608b323d0000b4802a4aee0000f22a424c00d8023f3c02a00801ae300208c82a0080048100bbdc80040b706c000e080308500090880160a7477b00000c801808000bf053a9c802a022f380054082d6f700009080120800cbb0391148122d3cc58003c08003b9011e3080120e93540064068fc4007808005d103d98c807204bb1000c20810f1900014c802414f5e400b2,
  0xa6c61c002e080001708001910e0851000e029e2400d6041868000664c95c01ee3aa8c00696111f14007c0808d710023ac801a77bc78003c08002cf080044300fe51004c0805beb000df8801a081f8fd0012d48034080006720ddbc800821401c00040f45e4005a0808ebd0006f080da0f42ec00a0080262900a3a4803c03aa1c002a0b9a30001a0ea40c001604c6500044029e280016080d5770001448048a1a81c00c6195d8000080d09d0005e1cd4cc00360801de100826880320931240040714fb4006e08022e10249f880c40a9e0000180803f6700ed90802a080258d03ddf4804402c644004e0800301006ce8800c0809cfd0002c080c6041b04049c0802e79004434806608025bd003870806e0e392400640831cf70000548020084a99b000374800a08010af001308806801f808005402984000dc080020900ab7882ae,
  0x8022b7023b94811a22c078005a08012af000c7c80720800115080033d049db1005209a70400300800ed1005694800608001cd00fa8080080210b000240803eb902fdb8805a0800eb707e9048018846dfc00460800277823f6881922cb7ac0018487e24000c08008f9003264800c081267d0027e4800c01fcec00e6511430007c0802e93001d58837e08094690001ec8002080080500d2588388081e4250001988060080044301db08802c08001fd111190803c087f9800182a2848002e0936cc003208010b106980880421b9b2c0060487a7400544e367c005a0800d0300216880820ef0f400060802ec10018d8803e607e2c001c080013308006f1016135002c080034700a73c8042266c68002a08037a300064480a2102230002408002e700ea888028080052f049ae880140800977009a10805e0c1b54004e0824755001098800808001bb046118801e08030d1005c44802a1304a800f6,
  0x931230003808003adc953c08040080a52b0060c08002080026507231c801c080356505c4e480680739b40042093ae1500001080540800aab0019a8802a0a5fac001e09a528009c08054b30024408004080010108001b7021019004e080036d0cb904805a08005db00f3d8800208011151091b4802808005cf32e14c807208008ad067830801a0603940262080373f05047881400801391000f08818a08985a50000e48272080b111006ac0805a02996c00181a6cd4003408039bf00452480c8080003dbc1ca48016083e29f000048801e080085100b1b4802408231a300054c808401d9340008080553d006d54800a08012cd0012d8800c080e2c90020d0804a0803199000ae480301775ec009c0c29ec002a0801529000cd080163c329400c808000a334b364804c7cd84401141b7824004e71c9b800f6080080500d83c83c209519a3000028800a05c09400260af2d69000008807c0800f25264330800c2a5838018e,
  0x804fcf01764080247059a800020652ac00dc0800119014f6480020c2a08002a08002c50150148042080015b10a0e0802a0801a11013f0c801c0805975007134806e03c11800220800e5d008c7c805a0804f67000480839e08004d501b63482163325b8000408006ad44c070805c08002bd00c0f880be08098b100281482ee080002b17ca008054080486d000738804202349c001e08297b5000078804a0800cb92d0a9c801c08017770740c480329d41c8003c0800ce3241cd08042702734009a5edef800260801835017674801808596e900005c803602dbf00054080006108003d10d1bd9002e081654300011480421af86800d8782f5803f60807a270023f4801a0804643001a6880300801a3f0348f8800c08004cd00c080801208008e100d57c800c080074fa97914803a40c050007208177890000e4811402a41402840803455024db4812402b6a4011c0ef85400360800e3b00d2b0800c6f9f880004,
  0x8682d500004881b802a4a800ea040da401b00800b3f00227c806408001b707b1bc806e6b35c000780800259509870802806cd80003853b51000400f6b7000060800d5570ce0c800c492fcc00120800a850038b88008081714300018880480815b330003988058080008320200880900801181011118802408013933678f0802a0801d390052bc804e080df670006608084082fe49000438825a0fc04c021c080711500f5e4802808014bd04c58480080806bbf00062c800a080fe9b0003488054038af00054100006b0287b88042080188f12540c8038081d34b000b2c804011d864000669dcc8006c21357000241565b801680801bd1018f7880cc0800ceb028b60807e0800e8707e65480d25d63c00038080063d0dba108018833f20003c0800c5f5337388006080157f000c44804608000df1b0d508014745298003406060003f80afdb00132081fbb300025c804c0800257152cdc802a,
  0x4b0b880018080109d02b308803c0800c6d907d40801e0800fa307fadc800801d16400540f7d9c00e208015c100331881862fcd6c002a0810e0700145880268a481400300801d1b00130c8010083c97d0000848032043978003c0805dad00058080c60885e2f00002c8118080417b0005c4814062a3c400de54d0e8049c0800089080041b03a231000604833c00020801aa70049408012080064713b17c805803f9b4000c07ae2c0014080838f00337c80186d13ec007e0800e090073008028080059500cf30804eca050c002003dc0c00520800cf10081f0802608050c9000b5480160816669000408800c0640e0000e08026c907b974804608247d300046880f25f3174005a1f55e0006408001190ad4a880c84cc778004e08006c50025cc824a0429480014080011b080018d10db31001c023b08002a025674000805d8d4001c860de4019855c89c00d2,
  0x9646cc00220803635081390801a45aa0c0072a89e48001808014e30a5038802e08004270d0bb480d80808f8300069c808c1d63e400100801df5060b1c80f2080f0430003a080f6040ad400040801511004af4801208006ad4f594880c80b9b1800160e9d24006e36eb3001b0081d539000850815008000d3596c3082dc082d00100033881c8ce4248000c06fd100022080b629004e3c80f0019be4001808082430068048002a73a280028087258000c08004d50032d0805a085074f0002dc806009dac5b00000c800c081228d000834803003cb4c00c806fbfc00ac8eeb9400a408a68c003a08002a50a830080140801079006598804c080151f02994080200800551b0ea008058080634f00099080840800eb1001c98857808004c7012a4880302767b8005408296770002b080940808acd0043088054080114500978080240800481046de880300c2d1800740800035080006d0f34710004,
  0x25cec001420e57c001208040f9006200803c0808c39000248800602e01c005808010f30029ac830008086d100021c80c2028138003c0dc4f0001208018fd007edc800a083ba9d0000a880d20869a49000054806e081fa330006e880944ea89000c0080138108349081a63f90a4004602407800441753f00096083c4f700005c803008141a30008d4801c34d694008608041210019c081f20801615006dc4802227dae80006088fe6100003c803002bc2c001e0805c4d004ef0801e081565900024c802c05c41c00163098d002ca02c79c0024080227300071480bc08001b1c0503c803434ffec001213f530003e0803fdd00064c80040a0bb400324a696802680802f81000c78815c06e2e00008a9ebb0001608122f90019ec801e0aaf88007a2b4584001e0800ffd55f1388042d982bc001e053ea8003c080025904f8808036,
  0x123ea401d40801c19002144807007034400ae40f578014606ee34028e08000a31067c08138980b700034d64178001e080f18d0038c4800c08c93530000248024080006708000fb2190e500360800a93004b608042080073714eca4801408004c10031248022080015b080050302c071002c0c2ac8000c055a0000300801c4f0086e080e20800c5b001344803c3b745c0026080c3710001a8800a0800c0b0484ec808a08003df04e57080660d0c5c00a2080045d00966081fa076c6400840801319001b1480a0080062b010df4802a08020ed0039f080aa080715d00496481b4052314016a08007f7013cc0802e080033d00f81c82b83aeb94007e225678000e09172c00100af44c000edac720009c09473d1000028801608003fb44912480020800161375c28801e08002870079ac804e4068e000304800002902590c05201fb9c0044080003dd9671480760800fa7006198802c08027d1058c3081a2,
  0x800265011ca0826c3f993800184ea658007615ad4c003008031270032c4801e0809e95000b70802a297714002c03216400420805701000fa0800408079cd000498803c01a0a0001e022dc4000808001c100ee1c8030080079d9755cc80343ec06400260800239854f80808e10068c0092080045500a94081d25de66400e017dc1c01e408011ef000d8c808a08008831fc20080620800ceb01e544806408001eb0220d481a4da6454016a0805a850002f880040800b3f0056108030080fae700045080660aa97c0062021620001608153a7002a9c802408000c7070cec804809b7cc001a082f075000338800a08001cfce1984805a0818e1d00012080741d19e80024083f90b000050803047f3f0003c084e86f000038800a08019a9000a44802006629c0084682ea4002a0800bc3002158800401a460006612bb8c0002028b50010e2351bc0174,
  0x45678000620851c8f000194804838b4cc00d20804f91000c08818a763e9c014011465c02b0cfda4c008c080032908007eb006425003c080b15b0073f4804608014e7000d6880660800dc70cd02c803cc89d24005a178380007808011fb02f55080c6080025701c3bc811a08412f10001b0803201d1f4003a08319850005e8802689031400a208006f15cb9b8806408033d30008a0814605e70c01ba06c2a00032080127d19c01c80288123c4006c08000ef080016703f8ad028a79460000a608015d70023f4803808289ff00080c8016080026b08002dd008e990062026804001608016db001db880141c8d00004201b10400042adc1400480398340026108658004e01fc34007606c6f000200b621000300803a15021650802e088042900008485ea08025f707afc080a2080f79d0002448030080065b0418548022080017f73a8c880320800f1700f30480460801297004de88024,
  0x804d9b0003e480fc09bba4002a1b333000120803c2903d0a4805a533748002a04005c000808211ed0000dc800a08000e9080077300f5a1008a108bc400020842bd70002f880ee0800e27006984802005ea9c0034bdddc4009808004ff04794480a608007c30412f8800208359cf000134800a091770003808030b900058080040809b9f00439880302051e8002a063504002011e42c002e3ef23800140801d35049c0080220803ebd00906c8038adbb6400160800c910f71a0800603a404002c081352f000284802e0801a030008a0805cd6350802b00ad9e801140807b5500e820826008002093948a0801c15bd78046a2d6acc00300801307002074801808018c706d37c8006080019906801880363c00ac001008018b900534c80062042a0007808000a702a2d0800650f1cc0012080038b08005db00c601000e08199bb000434802405ecac000408075770016a4808a,
  0x81be990001a48062a7c4b8001e0805cc900829c8052080040945f1c8802088757800280802f27003888801e0801999004224808001ee9c00582339ac009c08006c5c80e2c80bc080059f00f5a480b26c379803fc93d05000901ceed0000e0809e27000eb4800a0827cbb000060805a0878d6f00015c8006cd69e000320805989005fbc805e080002b79b180800e0805491008474800608245c30000f88028081b167000108801e097e205000024802a08003130a4538800808005d109644880061a7a7c00ae0806d0f003d00801e08089ef007c9480ba4226f00120302db000840801855003038801c0803fbf0092708002082619b000184801268c5d8001602be24008c1109d402ca0800d5503bb3085e204271c006a08000717243688014087cd0001e08007e1144ac48022080127109c15080320800bf503982c807608000e508001070423c100088f831000185000002765dd8c01208018ad1057b48010,
  0x8007f7002f4480400800761012504802c0803b23013fcc8016085313b0001688072081c48900027c8054082d87100014481800a256400260802965050aa0802a02bb04003c2ce70c008e05ae58000e0801f8500eddc81720832b1b0005b8800208000950bf2ac80b4080034700e4d48028080e5cf00326480860d8b5003a803b7e000120801511003ae4806a0dc9f8003c080013302a330807e080009d080030106516d007808000c10212dc80b60828c37000298811a082e9c1000134805e08400c10004c8800e08003550b473c803008116ad004c5480a82acf6400180800a7b0cf764804c46757400240843d8100009c80440d063402a6088062f00002880042c0fd000500805921000a70800a1cb8040012080e609003e2880d2080cbff00017482c4080c5db003bc480022d35f8000c0814cd10002b080400800cc703be5081bc080039704ea08823022b808006c0805a290288208004080149907e49880685424e80016,
  0x8007270b738080540801619004898800a093cb4009276b6e00018080f6890004d0803c0802e7f000fb8804201fe74002e104b080140080a7fb00ada88010022308000c0d9ce0007a0623ec00368bed0004480806449010530802c0d89f801bc0dd9200318080d0e7004450801c068ec8000c072c600038b0d470000a296b5c00620cc6f8000c05bcc0001c6ae94800060a98b4000639d41001043a6858007008926800bc07fa30003cd65628001c0803e1d005160801e080254f012aa4801e0db6d8000c08013450ec8b0801e0800ce506fc84802a08082f1001bc080428db28c007e080007108000a702eec1004a6bc794009a04db6800500801b8300afa882bc1223a002400800b57068ee0800208009ef025634802a490d08006c0806ceb006b3080040800d1f068028804e0caeb40008,
  0x90ae7500001880b40752a00018080184d005fd080261063b4001ca55f34003c07e984007e27d57800441a3c300094080033b0800761006a6900cc080003d18def080c80804273000e20806c14eeb8001e0800a85007084804208210050002988028080026503bdd8807253d2f4013406796c03c40800151063e6481c2080dc6100066080740800c0b3931b8801608012b9016dac80060abc0000420805e2b0089c48036087f3d500003080a43f918800300851a570002a88030560198000c08000f1018b50807008027af05da508042082b7090000cc801a138a48001204e554000c39dc84005a03f6e80076b543dc0074080732b0094dc800a081f1410004808050080298700056080040a92d800a20801229170f64805a08002810107a08092080214100d354808e08017d5000f6080de28a39400c6774678005a080ced7003d74803c0805c77001fd4801a18a228003c,
  0x1d9cc4004e0800abd25bed08012587acc0072080048b0aa5988042033da400140f7034009c08019a3123724811e08012c1004308802a03467400060800bc3079c38800c0800ceb066b708066084348f00035480840bb53c001438e90c006c080139127146c80121e8a98005a0802f270193ac803a0800455016770804a08002a100a814801613a61000560800095bdb79480464f3a5800c23dd5dc006a08017cb0e71808360be5fc0010208008dd005d3c810e08015c10125a081b608002652ee12c817c01acfc002a021fc800420800653097714803c029f140028080993d0014ac80b60801bf700181080488678200024071d38004c08104ed0015c08026080095f0042ac802a08030c702956080040806b2d0011288020080179f008368804608008711f1ea480e60811381000280801e0800071099fac803c13ccac01babffc2801880ad6871000008801e1e5ac40022,
  0xc27e50000408515690000d8802408001071771e0802c0802fed0014f88018082e7c30009e880160800053076b24802a080066500517880420800c110a37c480201b072400ea08038cf02a28080a06fabc0003c0801bd704735880600801a93001068802008002aba3dcf880060ecb040066080005308003471351f10066032d140010080f02f001cec857063c50400cc08042430042fc80060802b5500528080360802d1f0009e4804e0806d3100094880060d469400e05ae73400126b14a8001804b41800900767080048117808002a1e344c002402189c001e0806c55002b908040080ea7100021080080c45400142080380b004bcc803e153ac0016c080040f80170880360810c87004be48008080aac90092cc8012080718300215880c008004936cecd88058405078000e08ca34013e080025113ba0081b6080b6330014d4846e08003cbb050288016074db400241e369c000c,
  0x8ff6a700005480182b854c000602ea58002a08000e30382d48012204000005a0994d4006002bb540014028e04009608033d301fe38814e08000b503039c81a034348c011258edf805780802b7b000ab880d603f21c001a0800cb31a1158802459b8a0000408008dd030468800e14cb64001e081d0590002c080120642440034081057f0003cc801202c790002a08081a700081c802a08015910020888038164338003c19b680002209e514004e4e1c20001208001c90428c4802018913c00c608029bf0203f0800a198e1c00aa03144800540804c730005e0818a080079d01fb24803e08000a7563dd0876e10ad44005a0801849001e80804e08512c9000154801617afa8000c0800025060d20805408db9a3000018803c08021e5035b80801408131150020d8802259a1ec008002222c00be0800ce30e9fe880120abe940002,
  0xed540000c08000e519228880120c05c4000220000053c880080305dc4a000be1e3fe400381ce7cc00960800841001ad8804e084ab6d0002cc83764941000018080179f0134d0806208ebbf70000148144b0c1bc03ba080cd570005b0805eb03ba400420800a6711bfb0805a08371f500015c80240800f17028b6c802601cca80012cfc4ac002a08010934006308028354540003204990c002822878c007e084247b00009080384754e000060e3b0c000a080122900168080680806c5b000a70800a08b9dcb0000548036082c34500039080e608005d1009bec804004bd8c006608054e900c8b8803208001251d201c81b606624806caa3b45c000203c490008a08024b50008fc801e030b60003a08026590019d4805c08000bf04a344801202c8100034080356f02a0a8803c080107b00249080320804efb00080c80b4080016700a244801608001373ca4b88042,
  0x87d089000038801808002571a0c0880421a680c00460801337393378804a0804d270048a4800608034f1022198802a2b190c001e0802af100f938803408013bb003c6080020809a250043dc807e08873ad0000a0805808071ef003c9080320800f47096cec811408054fd02f5cc811208007db074dc080500800c252b856080280800a9f005d90806808014b71b2c00807e0dc13c033a080049d27a4d08018049fe000c008030d1002b208002080052f004e6480240808675005a1c802808013ff0024e48042a3eb4000140b91280012080ceb70001e4806a08002690132608042180000760a49480fe286a20000a1c6884002c3677e401601f049402ea08119390037a0820a022b440160080061102807480388f6ccc0046080385f0374108002b6e01c003c2ed314001c0800c3100e394801e08004a30126608018083ea9500033080500802467013810802e08001750a986c8090053c1c00440800283080067f00b1ad00a6,
  0x80a4e10005888030080077969eda880680802b97003ed880ee108d8c0026107c5001f6c71874063608c8d35000018815ec25fcc004c0802803092f4c80140800565492854801e06f320002221392400480800949126ef48006080d1bd007f80802c0800107028d6880281dd0480012080018d4b03e4801a64e980004873bc700012199d2c000c4bc04400a8081297f0025dc8040093095d000024800c0476c4000e0807aa50038f08042d3c7240054080037701d7dc802a02d7d00004a9d028001e14b404000810e224002e080aeb900af80807a0807163000424800441163c001e080024b006528804408006230808c0802a157fcc0046080b49d0016e0801e04f2fc01d4080115f06ea2481fe0800dff086d0083963eafe4017401b8c4016e0bb9b0003c080008b08000c72b4989000c43a58000089877d0002a0800b3f0798c48012,
  0x816abd00014080220a385b500000c80140800025076eac800a0534c0004a080041b030ae4805e08003132ec9b08006621edc00060800dbd192018801e460b3c004e08000291500008012088047700003c800e08020110007c08040080013d00b34080b00e89a00012852a3400060ed910002a04fc7c004608008dd00465080cc08003f5039348809c080002f3b6a00802c08002e300ba28807601af4c002408254f50002f481ee0828715000328807e081b33100022c8604086e0150001448032080d44b001af080361edc54002408006f1019b1c806008028d500f55c80240800e5d005384804608023a70055c880263bc1ec002208278bf0005588020080046301c5888028dc07e8001a08007eb00409c802ad5e0c000520800b57005b14804e08e2000002023f2c005412b01400460857e870001c88084080017f035340805412499800380801583005168801c0800c73522cf0800c080f8050035e88048,
  0x1de3bc003c081430b00039c801a0a128d50000088006275ccc0046080454903a200801e0800eb16b86a4809e0ace3800960802965000c34807c080966500d2cc800cd7f16c00180803b5305ff7c801a0803401008e48800a0800cb9259ac4805a0800049033d20801406fd5802da43785c05360825bcb000298802a040e3400300816f9d00157480280801a7d029a6c800608002090400f880140801da51188a08024164d8800169ef1cc00846731f40014af55bc00d013b9cc000208015250be468802e09bd0c000e0259a00064067c980018041958003808001e70492f8807c080bee50004808048080006108000b36b481100147a1cc800760800185018b7c805a08056170004f8803208129c7002da4800c1a539c008e396f3000120e1a8c00a4083b6c900004c801208003b305e40081240800fe90d918881706a1df800a22237d401e008002f950c614838a,
  0x2d0f18002402c5b00012080474d000abc805a7cb378001e080016f68e0a4802a0810979000618808012263800220800a3d001ac4801a0800cb593b330805a0803b210098a48046080036d330150802a0800f070bddbc8066080670301209080e6031684004e08003c7052d7882ca08002ab05d1e480dc04bf6c00ec047be4003a0824d0700027082a2080e2790005d4806a8007d800ec080009708000e50dae01014ad0d27c0076080ed2f0001808008a11170004608002bd00783c80800cfca400420800bdd0df72080580421b0000c025f98001a0815841002404806408fc54500003c803e08036350564e080421b91ac008208027550023888090080413300fb588014081b72d0001f080cacd11fc001e06af8000a808001cd08001df00c8d10096099cfc01701caffc053208002390083408044049e880004825450002659179400120800397007cc08018081259f0000d080a6,
  0x800233080041b008cf5000c83c124000e0800f6b00f79080fa0808ce90014ac803008514490001ec802612f110001e01bb5c006c08002ab00fe8480bab007f800301a7b18009408064ab022b00802a01d3dc0008080017513612c8058929acc003c080594d00507c805a3cf240025a0800b5700404c80300803e2f002aac802a4c75e80064023370011c2e26b801e6080064125ae04827408006a32410a480d806425400121542f00002080013301f64c8004026574000c0809a1b00ed6c80180393cc004201ab08009e6fb54c00ac08003ad34b80480140800f6700f7948054080156500268c8010080015d0800595017ebd401e080269b0009d880145f1770005408496310001288028121248002c084a26100004080160800ab5011f1c805a0803e050023a08026081adeb0006d480f62704b800d80435f80198059c78045c080057700d27080e408169970001d880e8,
  0x80085f039b1c800e032830003c0dc958000c0800119014b40802a0bb16a100000480c4081b619000abc8050080156b019b94814eb60d48002402bda00492080042739a3748276172890005408005c9025c688002081987100014c80100800c6d0095c48002080023910e800808404bd8800a0080127d3c4818802c5b2b20000652a20c0022485190000c080961f0029b88032083f50b0002e480480848a0900037c801208831af0000a081ae0800d3d0013ec802a88b9300048081b3a10002a0803c08007c3057e88802602a5cc008e175a4000620275bc002408011fb000fec8016080026b0087788008080843b003148800414805000f2082ef5b00094480fa109a58017608020c30009bc83843f2ad40180080384100163c8012080222500c08080a0080010d6ab6c08012089874002a0800871155478806c083d67f00009080d236224400325333080052080010101bd148030,
  0x81a0e7000e5c803c080127d0446a480040ab9bdd00000c800c08003b30c864c801a1627b8035208004cd06372c802ace2620046208020e7005e2c803c4e30fc00080197fc00060457580016080a56d001734800e421b40001008003c70668a0808ad080b4001a08018d1012e4880180800fd3002758805a1c0e7c002e0a66c8000e10d504001e08014b100484080184d563000487f4300000a3a115400060553200014080021d014438806c0801445006460800a3b14a4023c080026906d22c8066d8000800a001d89801980805fb3000ca8804a08003c78aee3480460804c6102ba5885428bbc44001808312110005248006087351d0001b8801c080046901d40080380800097080037701b771004c02f238000201a4c40042080524b0076308022100001708000592369ad00b6085274d00034080580866d3d0001b080120802db50007bc807208035ef000cd880f00802263051408801e,
  0x63c468009cb8eff0012e07dbcc00e408043a90003bc808e080008b2f1cf0801413eae8019208002f5122074804c08000b59ccb94806805755c00100800e9500f5c4800c0801b3b0309e4806608022030d7e9880a2265bb4000e24ad08001e15479c002aca4a68001e080016108002d7037bf500840800bc30b948c815041ec9401300803a8700cdec80383780c4005e02a5b800a22c81c4026008156770006d481d20800b9b1cf83081be080008b2e090c800413af640024b19e4c005608003b3011fa88004080170f23c790801a0958e4004808050e3000df480100ac125100000c800c17e6d4000c080c541001ecc80620804bdd001a68806c08006fb21ece0805a080e70d005f54812608047050100a081ae08006a1015834807e2af0d8003c08009490038d080023f6e84004e0800a4901f87080c03a43f0002a08088ed0043f4806a614ad8000608003a104ee04802c,
  0x88d4570000dc8030a03a3c0010b931e4001208008db00a51880060346ec007e083a55b00018080b00858c310000a08090082d00013025476001a66a598c01cc081eeb10000b480aa12f81800640800a8501ffe0804a0814a350006bc801c080974900d6d4803008022a30a664480180800a2100224480da0a60f0002e080011595243480b6a69348000a08000fb77fd6c800e2c74e8001e0802903032c3c8004086a54004a080b0bf0061c080880806ca100033082ee08000650af28480841258a4002076567c059e06f9f0008c517ef8006c1adf20002e8e806c001a0800de76b5850800a12b1b4004808982c005c0801607001a74801208975000601a68d00024113b58001898a1d800103bcb980030080008b01c2a880b669937c000415cc6c0020100010101f5f48016079cc8002008035bd0014388238,
  0x7b59003f0080006729fb3080c01e4fd000300275b00052b236d4000608027170a0ec0805408011ef013ea88014035d5000d84d45c000ea0b499400060881da5000020806608004ff71767c80700b0154007e0482280048914538001e08006ad0284c4801e836c1000180800e9b003a80803c082cc650006a880360801bbf12e784800c1c05fc003c57993c0012253cc8000c080003d312f9080480801a511b654080140242d800641dc0700006080011900d70480840800577a1f2d4814408020510036cc847009c6bc013e0855a95000338817e083118d00012c801208001bb08007c900c4f90020188eb80012080047f35a53c8082cd0a70000208016db0438dc80220806a8d015618804e080059900399c801402aca40016080771b001b488044080059502f93080be080187f0009cc8062080092f28cf308036080028dc522ac802225392000780c71100002,
  0x9cc79801e208003d70119bc803009c3f40082081ea0d000570802431d95800380801f7b012d78809c082d20004e36fc4c0028080055d00735c807e080064d002e0880a4080010700e69080042cbe78003e0c600400a001f38c00442d8b7c008e8456880038080008308002090201e90034265cb0000c025cc8001411813000040812c71000948801a01e4f4004227fb50017a0803bd70007c4818a080082707fab882c408006d3002ee08020082f7050000e080100801b7f0dca4083360809d61003b4c8048080005927812480380429340006427d08000608006b900292c808a0806c5f001318807008002590a2eb8800e01d044005a0d32f8005e04beac00020800d55270bc8800c08006ad59f12080a2080422300acfc8004094344003c69a07400480891f0700003c80080807f6300087480040832d8500005480267e0dd800580852b490000a88284,
  0x4c5e94001a080006d03b8a8801e0931885000014801e783890005a08e3ac5000014801608b97f5000030802a080027701d7b4803208006df48cb48801e0800551080078d003075000a080a463001b18800e1b20cc00160800cfb006ea0802c08005950165c8805a045f140006c2571800220800e7d06f2dc80380801387234fec80542cc7bc0010080457f043b8480f09d0b8405006f0eb4001270cf480016080142f002cc4805c0801e25000d9480120803fbf001040802a8623ac00a602442000140805f7700a94884440800407792610802208227b9000414803c2a5694000e0800bb90c0e988004213b700006080a351003bf4800e0b3959300000880d00a6608004e08003716a95cc801a088520b000058801008056f3000ac88048080050b0099a88026073ab40018038e04001e0800d03055d50809a08013df003b648156080026b11ba708162080152b029bd48014045a7c0058080014b0d448482ee,
  0x8009551446d080046a7808000c0803707000870802a1083cc001a56dd88005a02020c0040089aaef000084802008006070267ac803a080657d00f480804e2c3cc4005c02e10c000a02ff28007e1b4f5c00200fe4ac006c06b93c003c080107907c654801e080051b019f10808403734800d202501c04c808003ad00446c80b408000a30288948072a3e3b800160f65f4005c08179f5000b3c804208e351900002080360800ef9013c3480600802a6501736c802804be940042080565f0011a0801208024cd00150c80484c251c0044ac2ddc008464ca0c008210f3680012d13694006c080621d01836c8018034cd4007808026150075b48018080673100d34480e07833dc000c08028df000764800a0c16e0000e03403c002808000f114b32c800608026800180801655008a788282080003b0800097415a650174224b140408,
  0x80055100477081280800035048bc0801c0800503bbab688098d7048800cc01a9c0016c0801cc9002f88805408008237bc540849e08000950380dc800e051098000408000c73fb220808013a7e000300800a7f018680801e087f3030000a48024983ee400be080c7e1008880805408001190faa58801408028f7003670800c1f7db801020801e4f001ae4802205b050005c0800fa3003bf8809c0800ae500c3a08058093e9610000308036080357b0223a4806c08016ed0140648032133738006c080008308003ad0672b100520801e2f000d5c80440805e69012a048006028ad800ea11e3fc0066720538000c080d55f0001c0801e08251c000c02c4dc0028080254b0344948032084ade500024880880802ed3003318815e08003fd58e1ac81e47acf3401200311940008080078b01cd548012028cf0003c0f3de801720828ca900026481e28a84500034080db9100280881140800f670a5a808038,
  0x9875c500000c803202795800b402900000280801c550a7550801aa5b48c001e1cd2c00040080106900e940800e08a777300002c800408014e700318c807a08005150046b88024080091d7bce60801e080188f00afb4802a022bd0003c87f428001c132360004a5c7eb4003008079cf002f2c801208344470001b88094080a0b70019e0803608044a100d1f4809c347f3400980801565003bec8040080132700912c811408003f1023064803208000a308002cf071c01004604d9f4002c24014c001002090400024b0418007e08218c500029c806a0800c2f3ee278804a080014b063b0c806a024fc0014abf9a0c01da080e6e3004db880de0803095004b3c82d21c0b5800ca0804fdb0163bc80500800305493b0480227dd4e0002c080405d0009588016080130d078bac80560890337000050806c0800943001ef880040875613000030806c48424800080415a8003608011fb014dbc8016,
  0x1f7640032b6405800400801b651618f884ac082e1090004a080a2080015139d154805e0ef0a000a408052ff00038880f60800133017734804208030d7000c0881063c2f34014608017230012d0808e0801a3500288c800e028fb8000a082bcf10001148108084e149000204803808740a500007c802208488170000c0800e0800c5f0dca24800a0950361000030800880c0000058080001d08000c14a4bd100a20d9224001808004c12552ac803c1c134c017c170cd401c8080006d08000e30e377501fe080ad450017208352cfe52c000e1773e000a608001fd007e54803c08034550011948048080026b6877ec80500806409001e4480120c9bf800a008cb083000078803008039790357d8809c068490000803f460001e0a057c006c33c37c005208a8ac90000188012080087108d9b480360800b3f020bc880688dfd580096030f740010080079f0044f4801e935b8002e406ffe804f6,
  0x4962402a6080025fa77c7080180ce42000dc08a45b70000188032d9ad7c003c0801bef032e3c801608405c5000060800e08fefe30000348022080146f003900802a1018a4000608004eb03ab6080180802f290061b08024821748000ccb7810005081479000a00806f2f00c1b0810a0809cfd0008e482f20800377005ec8805c080563302458080044f45f8005408452990000908032286c540010c69084007208012b90248b880620804a410131b480c079b59c0166384f78001408062530007308264080049d13d938802408004cf838fa080220801d410013d4800603c8d000d856e0e000360342b4002a0800fbb20bf20803608121cd00024c806c099151500000c8002080033d01ec388040199a28012208005fb00386c8052080100324aef080c640a37c003808039fb001fac801008005a7114324808abc7180004a080088301b82c800a08199a500046880200803f0b003cb8805e,
  0x803be102a230804c0873547000078803208a764002808029d5033dec80141c05ac0040080fbc500122480140805dc7000344801030d374005a08008cb10a22080300806df7001080800208018c10009ec80ae08db600030081f4ad0014c0806c08000b508000c1018f3905220a59ac003a081172f0035d080420801faf05b77c8006080521b000ae0803c09e56b7000018803608005651da0cc802a0800e5900697880a8082b4800321057240016154cf800d208000591a375481105bdf14004e29f3d8002808003012e4e388048081a8b70004f880200b6febd000008809c10e9b000f40800a8100d1b88038080040920d898800c943460006c0801de1000b18807010ac58001408001cd080046900b781004c0802a250a91e8801e080004f050a0c8072070d58007a7bd5ac006a5bb30000de12612c0038051db4005208000111e5370815c186b58023c080154300cd008072088e7c0240,
  0x80018d028a04801a083db9b0000e88052154d34008c0831ff70005b485585703ec011413a23c000a0234300036a597d400740800b0300bbcc803608011c3000df080160800ac006e20e5b8001608eca29000024800c080073704aa3c8012080166f0bade0802ac727bc00060801eef008ac0804e207da4000c080a7ed0083f48030024ec4003e0507d0001608054e90051848006390408001e1fb5c400600802dc500096c80144e4fcc00287f914c001a08044db0005f080940852757000048810e08000830d03d4812808225910005448498638f6c00d0080366b006f6c8006080094f057ea0800e082c2df000184800a58f710001e05d5f400060d4778007e050604008a08006490092e8802a08005fb046f8c8084082ee2b000234809c080132d1f6be48036080006b0512888024254250002a08020630008ac80b4080028d012624802a080004f08000651a73010098,
  0x8001c128ca94803c080005303a94480501db5640012080e789000178811a01e104000c080036d0bd5fc81a20803e7700aa2880a8080011b080020903f2e900c80803cf10023d88036a0388c00060813b290004f0804808000e90802a080760800409004fd480fe8fca3800dc08026650066c080120806ac1015cfc806c081863d0003b480240800ab50866ac805608002590c0530802a080013900de2c83f0083053b0003ac80460803e0900b8b082e40816c8008e129bc4005c0801145000d1c80181397cc007e0812f9b001628802e0800b477ed77c80300e5f1400140800ceb1031bc80a006f96c00480807d390005dc80440800a67003434800a08afa8003658f9ec001e08076730058b0801a084dac002a02be0800dc08005cf7aeb30803c0a4268000c6c7680002405965800e6208edc00480806db70028dc80fc0c131c004c743cc4003e1c985000280801d2107ff80802a,
  0x80016f0513b4803c08002cf2ba67c808408085d30014dc80203a4b3c002a08001c101c150801c080008908000e3052909000208020c300082480420801b3101dbf0800c081853b0015c88088ccc0d80114083b8570004e080fe030f6401cc0815b29000f9c804a08000f1080028d027d19001c0800655c3ec408020021c80002a12bfd40168c37fcc015a10141800180819a3b000108807808921a70000d8807408005fb0065e0801602f0dc01fe08666b90000d880f003fe28001401f030001e08009e3101b3c800608608c3000218807c0800067076fb080080800eed029fe080de080043f0a6a8c81680828de10000748196080094d002e38804a5279cc00161785d8002c0804aef00047080ac08016f90603d880cc0805eb7015f6080140800241010d68800a096e1c00081a7b6c005811c4fc008c080009708001b108861d00223bb5a8002c080066500629080a62235cc009c0809445000294803237d13802da,
  0x1b1b8009c080006d08007eb02354100520801b3700b004804e0800dc905f5808036080195b00717c8032080064d0c8630801208647510000dc80f03047240064080f0a90006cc800c52f614023a7be68802220801a0303798c81920800565003390803203c154000a08000a7047fb8808ca9c9a0003c2047e800180df8c8003c0800557007ac0805a0c7c1c002e5d147000d40800dab008fc8802406afc000a008001fdbbb3008024080001f19d988804a08010a3337ab4803c0801b7f001e7480849fc3ec00120808ef7009680805408029d50023388088024318005c2440f0001e288a840012080112d10b770803c08001d3008df880427eec74000a08dba0000e0803f6502bfb4800408054130247a480121a5068003e080599f00517480a6455910027808046d30003208388088bf0001e023cc4004404cf3c006605cf00000603b4ac0058,
  0x21100025205554c00044282d4003c12ef34004e025bc000728ff61c00240814cff001c5c801203399000060802f83093aec8024080ba550004ec803002f6040038080022d00ef3c80420e0128001222742c00180801a6b004ebc801208001cd00a4b080a8080080500568080840805b1900e0d883400801ec100a278803066fa08002c08001912608c0807241a674004c051e4c00060801b6b00ee988002084254001e035ca80016080035f7f6c74807e080ba2b0011d0801e080016f07f04481085fedc4000e0800119080027700cb0904200804c1b0014d8809c1427b00040029d900012204264009804100c00e4080a3730001e480482940f4004c08004fd013e8480022c4538005a182a1c004209b6300004356e08002a0800ef9004cd4803608084650004688056553ff4002408006a1002a1c80a808003d70228ac8036,
  0x806d3900b52080d2056f94030e057be002a4083048d000078802c08008cb003dc08024044f4800280801b7f0008e8801208002410173c4802c08065fb00115c80160809caf006300800e08013910055e480040806b930006e4809610cf5000243cc2e80014080076d01a840806608007c966fd648090548b1c0036081c60f000098800408018d70a9e60803008020c500438080360837e4000802215c01fe71ec7801c80804633000f688070080078d00769880480a38d800082667b8006412b970006e510e1403b81800007c8c9c48056289f5801000b5b1800540443d000420800cb5002f348078080249b018c3c80084ec4f400340804091006fe4803c134db40050ce2394001e98e550001e08e1e7b00004c801e4427c8002201e84c005408063d900467480123cb478001e080006d080062f04d815009608029110027608050080016f06e3c08360,
  0x31a6bc011e0472f800ba52ffbc01340adca40090080ba7d0091c480246a1dc4000c080010d0172dc801c080014b0dc0a480185f89d4006c083818b0003fc804a336cc800e4080017b015f20803c0800d010241b880880829123000468800e096895500002c802e05dae00054084749d0000a88042080041b06bbec803e3f64e8001608001bb080051b0170650074080004f09ad3c80b808019b500f2ac803c08007cd47c39480667dfa9003440b63c802b608464b100005482660806251004630803c0a0688001e04fc64000c0f1964007c080037713bad4800e08000bf02d1708060080e22b0002b080069d8b2c008e0800b9b0c45a8803c0800985004ef08002080015d03e45c80460832d590000608030080085f002700804e04fca400140827c41000ab48046b96c700054c133f800080980380064bd5fd00002083ba7f00010c810c08000e5024b4c809605a1c801a4,
  0x1c581c00900801b7316860c800c31a2a400540d3c8c001e080017500a68080320802ce3006eec801c08009a300f3e480e431644c0020082132b0010e4808a08013490052a884bc0250100384dc268800640802f57053b80810a0804b6d00089c8052460c08001402d6e00018023030003a085617d00009c8006080044f1f0bf08038232e8000180911b000161e1a040012080013d08f4008006081640f002064807208017c913e0f0802408005ab365a48804e01cb0c000603e460001402f768002208006553ad8a4804e0801fd3001518808408cd699000030804e41ed9400362efc08002649eafc00768f43f0003e080a29100063480340800dc900449480e4080023b0800511013a6500440426bc00040a33ec0036d8307800249ba120001a38c78c001cb8bc24000e0ab8613000008808ec3ed2402d0080017f0e09648284,
  0x731418037a08097f70020ec80060800f250923d8801c0451b0005c08029a702a2d8800aa9a754000e024e38001e1262d40082080326b0018a880380739d800046df2f000361bce94000e086278003a080393d0030848032080221b02b9d0803a0800071080028d042865048e08000a701e9408076080013906e2ec801a08008e900326080220802c09054e7c806008001d30e2584804802376c001e0815d730000f080e609364f30000148018da5a2404140482e4001e05b7500064081b6dd0000d8801a08025070e00a4800a5912a000300800b1540620080080801855034fd0803608036610012dc803002e3cc004636817800380817ea90009b88016067674006cb93dfc011c080c9530030a480d80663ac01ce08868c90000a080361a899c0046477e2800060801c4f000dd48030a83444001a0cb198003c08032ed000770807c091b367000048807e,
  0x5bf7900046081423d0002ac803c0800f5b0046a4806c35ca3c009e084739f0001d880cc8b4c8004b69b600c036a08350fb000240800c08005cb02ea58807809ee980060148ea8002c080050308005d10054210046080377500072c801406e9bc001c08014e300e0f480241327ec002a0801093029bf880960aed44001e3a15b0002008003ad058090806c069a28000c204b00002e01a40c00480b62740008039394003c028904001873da7400661282d0009408022ed000e5880da08b6ec100001480ea0a006001ccac0458034e0801ead002b5c82ac0800a9900390c8062075230003408004e10ef92880680802e570457d8803c0801d7d0030a08016084c41d00003c8030082bee300060c801e0807f43014d188024080006d0800371088f51001a818b34005a08001cd01ae78800a116b74000c376c2c0014076f5400480800d0f01075480be,
  0xab450005408000a30a9548800607c07400480802b8d01f92c8024080289f003f3c804203d50000f80980b1d000010829a4dcfa400fc4981e4005e08003a100634880601f50180014082c3e30001408034082662f0001088074792d70000c080033d004f88800a34d06400186ff7440014083730f00007c803c080082100695c8076097a77f00001880a8080017b61a05882fa97275c01a60801183057a8880dc080457f01bcc08054261af8008c080016f08001910197010024080336b0352d8806a0801a2f001e3c804e0847bc30001088020dafd6800540800c89698d20801203bb94001c08001c10833c4806c1319dc005c080bc1d00049c80d65ea2c8025e080467b000bf481f217d3a8000e031d54005ada8d980048081855f00080880d84fcfb80070af7538001a443d040046080035f021618802008009590033688004080268f001050801a0801e4f002cec8066,
  0x8004ff07e808802a01ecac001818cea401c2080d91b001fc08142080f70900021c836e019ba000660800b29090a4c801e173518005e09d1c4007207f3980024024a5000a8080fa07004fe0807a089975100009480041f9d1c001808037f7002a3c803801b2bc000607d9c800780800e1d0bb4d880122faaf40024080671f0196dc809a080b0cb001098808408001af03a32080bc0801e89000e48804608056750004d4815205507801c2080fc010007e483ae08006a3074a3880660800907005a048022080095504ad18800603141c003044247c00080342740012066178005e065e4400a2080009708001370819a900060800dc717cfdc800c08118a9004e54807a08216b30000d081841cc1e8000c2c7f300036696dbc000e080269f05db78809c0aafb000460804e5300116480ba080b7350015308042084248d0001a48066178ce0003ec5782c006a,
  0x8020ef0572c08064099eacf000018800c0800c316c402080549bedb800382de548007c0801021108cf082460804a6b000d5c800e0800c613c80d881121bed8401b008765400e0080f93100043c80220800f310026a08002081aed300196480120290d8003c08002832a4d00804608003fb153f5480480cdd3401ee196aa8009a3aa5a4003c108e94003e6e582000280802d1d006f9081100806869001870804c08006857903688006080363b0039b48038d3d3e4003008024f50017ec801808b40fd00002c82c405eb64001802a854000a0801afb00660081320802aeb0b50a48360090e1e700005480900a4d0c000e2ad4e0000c0c5948002408003970049c0808e6b103c0048af7de4004444d50c004e0c0fd0007061ca700030100001308001013faa7102303d6c1000162eef0c00241e36e4000e0c64c0001c080002f080003b06d4e90020,
  0x800e9501faa0801e080d2e30072e4814c0800fa30034cc80240807bb30003ac800a0836fc50002d0802a0802a8300399c802408004eb5212bc82cc0daa4c00123453b8066408013670023708018081052f000720806c0a75080026080afbb00056c802a0801529119e28801e080208900431c8016080274d002dc080240800d2d00a72880140803eef0245308004080153d07bdf880501bce78001c08001f7055f50806606c6b400320801e7100a4c0810c0841765000078800208002ab00a62480067a639800f630358c002eb8b0f00180019cb00074031b2800b408007d34a330081020800d87001a8480f408002f503d59c807a0808dc500efe081c82000007080003b2410d1001c08599770000a8805a0800f6711831480140825f9300007480a020e7c40024080267b001a1c80440800175009f2c814a7b396801c203196c001c02f81400620f492800220ae5340024080f0790002dc802a080004908002b303c439005c,
  0x808eaf00d9c4807e4a8300043609b634016e01bf7800aa080025100979c8022080062b32f160801e3be31400740805aef0008b48028080006b03d41c813208014210043088014080038b080041900f821001c08182c9001e4880420800ec301206c805ad5d830006e080358d00540480fa090c60002602a074000c9de32c001208008691aced880102a5b68007208003b9252384801a098a60300002080340836c5f000078803e0dfba400340802807006bf4802c18830c001005a264016e58908000de2098a401400804ad50044e4833a42993002540800e750211b881962189dc001222dc58001e3e4f6c009c099011500000c801426ae8400040822da7000444800295821000120bd5540036097bd4b000020806c284498002a080149f003fc4808808096c100023480680839edd0000ec8052080040900999080120801d7b00411c80423828780054,
  0x22f3000220a4f940078bb5e64004208545ed00004880180801843013968810a08011ef00836c8040080759700a82480081c71a4002277ff400036086278b00006c800c06d59c000808077f9009244808806e7b40122419cf802e80801b310009988048080a5d90011f8810e080c7cf00035c8162080035904068881980804c73002cc880de08712400580aa0ead00000c802a02c598000e080a939000e4480528dec58000c0346b001140c4488004204e8340030080047f08d60c802412f1140018088c1bb000024800c0800977026fc4803c080008908000e90efab5005408032c900867c80060202680038080164500a258801208358730001dc80040800755002fdc8084081d5030000cc804e080011b03c3d882d00801567249ee88080059c6800821254e400ea01d4f0002c080771d0002d8800c04d4e00012230fec00360290b000060fb4440024,
  0x18eba4006208c686500002880165da88400620805399006ba881240806cb30006c0805c020c68007219b5ec001605d4f8005008005f30429288054080153d000b3080047f74180014080061701d08080280803e87002bb0806e080478701d504800a082ca25000240811a06014400aa0428d8001c25c08000325f08f401740c10ac000a0d2d200066080038b01187480560a1315b000008806a080170f0055a480d8081c45f00021c83240803e7705be6c802c12f9ac017e04468800500811975000118801206e1ac00ca4eb79001a608006bb01beb480120a2bc0000c654ad8001c0800dd500cb70801208001b70c86dc802459ac6c0014080bef30002ec8042bf23180148034ab800c0953148005408000c7055020810408d80801c2080283f004a848072082f4eb0008508220466710006e0801fff08768c801c01aa540026,
  0x8001cd6853bc80b6c945b0001ea49a8c000a0801acf002be0812e53558c00240800233015c5c80300258bc004208081b3000328806014b1080054187cf0004c08096a1000258801208038c500390c81f40833cad00004c827008006c51d54b480c6080feb30006e0816008012af218820804801b390002402c1780012080975b00023480420809e0b00a5608006080ab190002948012093df7d000030808405c5080090080b93b0092e88024024180001e08002cf512124808601d81800d60334a4000e08002ef0917f0802808054b3001620803e0802f2901daac800602b7c80004080019903885080540805bb100b9b8802a08004bd96e4848026c50ed8001e08005110745c48066167ec000160800c910109d4807408004430037e480ac080599f010fa4836e01f28801aa08340bd00007c80d610f9680014082487b000df080522a752400267b446000ac08001679d27688066,
  0x47de40048080017500c42c8054085238100009c808c0800779113144802e08000df22dee080c60c87cc002c081e5350000ec82fa1fe33800220801f51002d84803205d560002e01a9ac001ec31f38001e0214a40044080f82d000184801c083131b0003fc804e080052f014490820c08008bd03878884bab16924004201a820004a08048a1006c7c802a0800a139d0bf8802e08000715dcdd4800e080df370001c08006080018500d44480ae062e180022080099b355164801a0821f7d0001a0805e8d47f400360920a87000018801e08016f9000bac8032469118000624019c000408001150736ec806c65fe14001426785c01c23976000276080fa430001548478067e540012080032908940080ba0813d0b0002c480186170ac003210eda8000a08012230036b4803c080624b00044480206381a400060800d0f07ed60800415bb08003c080157f1217a08042,
  0x533d9c00aa0835cd50001b8803a080010f0ce3f480544f4e1400c05fccdc0314019cac002e09475330000188038080102b040b8880600800617014848801203d36c000a0892bcd000030801e2403cc0006100c08000601ca34000e0800c11078e0080280853d2500015080a40c20a8001607074c00d4298c4c001c082261b00029480e608f132500005080ca01d51402c60802327009a70805a08003fb01e2cc802e08002cf080078b005ca100501e25c0000675d01c00a00802fcf08fa3c801e09029610000188024080276b07aa3080120c3dbc001a063ea800109249d80080a5fe48004045cd0800f208008c337fc4c828e020948018c058ee000220811767000ef4800208004a90320c880762397840038c40cb4015a080074f005f28804a3018ec005a68c3c00064082227d001128801a08021dd05ac44800408a55bf0000548018,
  0x803c4f019d5c80a21edd000006146dac04c608002f5973b78802a0800e354b8b5c80500800dff016bc480160b69580006080026902871c80123cf4f8000608001cf022bcc80b40800dd3002ebc8024d48dac0008080115900589c800c7395ec007ca4c934006018aac400f82ea59c00c40865da300008480320806f610052a08010100000b93828080e46f12180018080047f052cc881b8080142f0019d880123c440c002a080064102c860805808054e9002fd080c2080539f000c8c81c244678801ae0800f4727f99c82a80242bc001c0665dc003c0800347400c14801a34d1c80048084a0bd000118805804a7780014080006509a270802e0cf5ac001206c8100032070fac000c080259d001afc8100083e04b0004ec803608007091673e880140800a610cf5e0807c080c25d004de880d20800be105fed481a60800065080006d0e7b090052083bb3100015c82a808014d5007dfc801c,
  0x806f8f0002f8801e59ddb4000c2822d4006008106930057d4801808007b51f438c802a0aed7003b4081360700045880287b7f98001e080158f005f0480200800a970026e4805e080275f006b40801866ad1000240859f1b000048803208000d30de3948040343464001a0804e8501cc30805402607801c208ebec00060816c43000d288034342ab000623241e4004cbdb5bc00120803103001530802601f16c004652f4b800c008002f91cbaf8853a08049d300d32c803060137400860802ec1000518803a080008b0b474480300a127400600812f4900179480382cd90400403df05c00ea0801619000c00807a05599c00120bcc080004082575d000060801e0885a9f000024803801fe2c0006080ed3d0028d8802818f3d8009e08115e70007cc811e080195104f320807208025f90b579480509f21ac01c8080227f03a414805208003a90396488032,
  0x8009250212f4807e01b9300024081fbe5000078800e0800aed002384806a0801949011e688032064294003ca618b400480800b2300370c802a1b723800d60989dc00380801105000e6c8120072c5c038ab6c698033408001eb05ae40809604f9140020080042d015284801e0801d7d119158807c080143300612080604a24a0001e0803a510077c48002080860009c0801f7b085a68800a0800d132a564c801805becc002017c23c0042080bb09004e20805e08a1ef100009c8008129b2c000a084fd63000180801e082b0ff00081c803e08002f9014db8804cc19710001e0800565539f1c80aa082b9a9000460805e081da3b00015c84be080181312a07880040806c350020a08074081672700065880a608017b300edfc812608002bd00eb20803e293704005a0c44f000160805b9700ce348038089588100004480164972f8000c0d4910002a08005a703d2548342080003b0a23488098,
  0x8003fb00899080640800139151068802a02a39c003008aafcf00002480067be868009c080007f0c3270806208012bf020734822e0800445429eb082ee0800be10050148226025a5800a808001910897a88006080aeb90019a4801208000e30800527015289003008060730055c880e4080e68f0008a080960806e33003504800608021b506d0c88014a29380003c0801d41019be8801062b30800264f5d3c00280802e0d00eea48002080055d28be78801c080015b022ef080c8080036d008080804608003050c23c481823383f00058043ec000440803a4b00fa28802a08008ef0190f4804601ccf800f0236b6800560b1e9c001608000a71478a080a4d383e8001805082800360801bf70039a48132080080529f228839c05ba6001387204d000040811135002ce880181e49c80012080111502ee3c802a0805149001380803009a560000c0912aa5000018803c0da49000260806a87005cbc801c,
  0x80062b05e86c803c9fc3240068083b6650001ac80066b05a800a0681bb8003e0246d400765337c00066c982bc0024080023b2568fc805a080022d07a9288074088cd010000b0800a0802e3305682c803013038c001e1e576000f005310001522161b400180cd93c00185e285c00d60800083080028d152df1003e0803c530003f4800a08023ef0177c080240f8a48002c055ca000064219540034080100300510c807406814c00288dd1f40066c2d9180054080059500e40080eac18cb4006ec133d0022806a900025208001670ac03c81f20810f19001778817e368fc40018a1bfd4002a0811435004d5880180ba6d8001a350da4005a08000670406a0800a082875900012c804a085bf9900009880062e016c0124080121f00165c800608000610520c8802c071c80006c0800083080009d140cf90004c16aa00008,
  0x80118d0a61f0801058b390002c080de0b003118801612d4f40038087400b0001cc803008051230066dc8034083b18900003c801e06baa80030082574d0003d8806631842c0026b965a0000c0ff398001c047370004208000ef0800185029335002c1d5a3c000a1a6d6000780293d00006080136d00939c816e080575f003e58811a08003013113c48354082b0190000548272084c8370000c8801808018ad0017388012033a6c013608002e308de88811a0808609002ba480543f3cb400200837cab000064800a07c7b8006252607c000a08a3e250000c08068231890002408133bb0005f8801646dcdc0002079ef800b20801591078294801e080429100322880020809445000afc80300a0cb81000014801c080082701d724802c0321d404e008016f7030854824c7fca3c00346bb50c0062104060001e0804f0900644c801808083570001fc801008009eb0c7f2c800c,
  0x80149f135ad48020314944000c0801f9700274480520809d3d00091880320815a1f001e7c8006080536300f5c88030080c7e1000d78807008251270007f880300809535000fd88006080235101fc8c802c18056c0070086df2700003c806c0802f830099e4801a0800fef001e08801c1a364000f00801a8701386083c2080d6c70018a48018036ab4001608009f70348008096080013906e58c8084080014b086db4816e08003fb0070b083205e5e30000604c94c000606f928000c083488f000080802e1302e4003c0d190400060801e4f0318608104080406700056880300800e35001be8801208d61c000a08012d10ba90080181660b0003604d07c002a08001bb0397b0802008001df018950807608092ad00288c80360979935000018802c0801a3f000920800a080207d02dedc806e0800313006890806632d73c04e6083dac900005884e0080669701f988804c03fe40001808002e70194d0803c035f280014,
  0x19a14000f40800d2101066880fe080227301309482c2080031d00c0d8800e46f63c00248160a40018753bfc00c0080a7590001f4800c08082f900194c800a9435a80014bdf0d0024a080016705a2f4807e033660006c2e387800300807a0f0008e880c608000971f290c800e08000d301c0008082080019149be948050c840d4006409bf4c011408005770a22648218080210d003b6c814e6b98200002085478d0001cc800a02b548008c089d50003601a5ac00900800259077dac80d208018350047c0805e08000d3046ee480565a216800284ce5b80072080099b1124c4800863e494000447fc0400620b290d7000008811406abe0025201c42c001003783c000e080033daa8940807001abe00042080b56f00021c803e7e49a000e20800d8b0240fc8054080afcf00299481ac06ac0c03107ff794004e03e0a00006,
  0x801a4d222aa080f008992b70000808048080028336be70804602accc00748999b400760801fe7001e9080427b3bac004e1db890004808051070011a081ee0802419001aec80f42f66940020080061100c07c80a608002d704f2908012082f44300042c8002080a5e900020880940802e2d000540802a3e8adc002c0804e0b0015bc802e080150b056658803208002f900931c801e48c718001e0801337013bdc804e025fc0001e080541900820c802264e840007e2e056c0110490444031e0551f800ca660d8c01f408001255ffa8c801208045ef01ffd880100801d09000a98809e6e467c000a080735700973880242322900072080dc610001d4818c086beaf00006c805c08002690ac18480529462a8015e0800a31019e64801208003ad01c1388016080193100c83480140803eef0003bc802485eac400105fb83c00605d32ac00d20800bdd04bbb8814408074b90043508038,
  0x8004931b78e4805c08a95c003406170400b0081624f00017c80d003c954012808011e700188c82c4d8086c003a0800af36d3e1880303bb7b80018455ef800c008003df18e538805a1b2a6c001a185fb0000c085565b000038814808002f901c90880080800e9500df58801008000d392aaf8806e08a7da300001c801c080202900342c801a0801bf7000890804c08045550395e8803203f614013c080f25700065481ee32e2800076080055101afdc817a080018511f3a0804e0ed7a4004258c08000860a5ea40118080a6f100636c81bc18501c0050410254000c090be401308932d400deb23f68003e0b6e6c007e08002570fb080800c085ff75000028805e08308f300036c801408028c1016b8c8024bb09cc0076039e70002c0237c800c40800fef003e1080e6080032b147884808e08014bd045858806e08028bb0006f4814e0801139089af082d8,
  0x81af7b000090804e1c5c84003e022e68008808018350cca3880e408009d9168ea083bc0a00e8003a08001e756d6e480620852e65000050802801ffe0002a08058970017f480480f0024000805fa4c01382ed1a400c40b7a5c004408152630026e4801e080023b5caa90800c13995802fa021b840052026f4000320829c45000c348010160fbc001e080003b080045505be0100ae0a6f74001a1b80f000280943e0003c08000d30800419044d190050512a98001c080122300453080428e89b4000e08001f7030730802e98838c004a45c94000840801307016cd880460805d410008ac803c080008908b7f4803208003df07409080e81ddf000050080022d0327a0805808337330000f0817602ceb401aa0801421005690825687cd44001a03815000460814aa900039c80140372f4001208004c77e4508800a1d88e4007804c1ac0030,
  0x8002f9080094f004f11002a0860b40196080143b134f1080060800a930551948092041780008e0802c41006da480020800b570031a080360800ce53a2ea4807e0802c2f00f728804c0820fbd0010e0802035512001ae86e35c00200801b4114ccb480f408016eb005b4481220800ddb03026880ac080022d014a00804a080079d007f0c801e0807ead00c310801c080018d012c1880480801f851637b880122d70ec00980803623004e8c8010080035b01f73481e201a1b001fcbd7ab8013a67480c0102085b0a500004080f60800827019454809a11f8e0003e5e55cc004e772fa800340803d1f001320810e021c24006c08356c30005c4801a08008215cc3488036080128f00103c800c080112d0045f4800405b32c00420839d0d0000488042b4da3400128817c000c8080bbdb000310800c082f7800840808981000f10805202618400b0080060d08184481ba1867c8006e0a72840016,
  0x87bdf700016c801c08004ff03542480c80802cff005734817209c138006c08051970005a08014080671900183880300225f8037003b1180024085d79300027080140a52cd70000088090053738003c999d1000040801a1713d028803e3b0144005a2cf52801980801345028198819c0802195042750818c082ccbf0007f8802c0a56a000220800b9301fdf4807e0801c7303432080180802dc5007230802c082ea8f000088808e080673f0004bc8126086151d000030802c088408008a0800abd45e624806408001cf163014801408002bd16e96480160800773195f4880e608026b30366ec806608057770022d0807e0c48ec002a081fc03000f80800c0803d43000ab8804208084cd004984801208035990127c080060b6b240060080159707a4f480480336a4001c08013270025448008080e40100086c804c0866e2f00009c80300801f1b0011348104080221b00082480ee080006105244080bc1ae6d803580802209000dc88074,
  0x272b9c002a091dd150000388010081a1e30019c8800e04079c007c08002dd5fbfec80a40800f950036a480101a9034002c080060d76684c8010080039700b06480240802149002d0c80080a583c000c08003cb00cf8c8094080614b00402c81ac057f940054a47cf4003a21c9a8025a03328c00060800e5d01295880040803e1d0051308074083a0a90002a8800a0800b5103528c803609f828014008009a9056528833a0620ac00320800cb558b1f080040800943449ce88062080188500149c80120800059080023904e7a1000426ca48003808000e91337d88052080018d0dabd4806e080013d08004810177990052a95f540036083ac010004c880840f3ed000e00801a6904a09080180806f2f01b460813c08044c9001f0880cc0d4610004a080440b00fa9c804e0804d2f01676080764d8b0c03b6d89a18000c1bc79000220801d8901c4c48062080228700e87880467a688c00300961a4002c,
  0x1e988c006008125d7000bec80100283a4004e08000fb01bb288438931878024c08012af000e1081582fac400006024f04000c627344004205f5180006083e1e50000ac803004985c00106594fc00b4052eb4005c0e74dc001608000470a9bc0801a08001e701bc148048023adc003c0811d310010cc80c06effe4000c173fe4006408021e50039fc80780cc86400900801a1108952c802a08002ef06c840801408007610287f880040802abb000bd0805a080138b099ec4806c01e504008a0abdb000e495c2f803ea0d398c00da08046e502d9e0801802a4f0001e0842d2d00010c80246c84bc002e080055d01d6708062080f28100474480de4cd4b001d2080139f00182481443f19a4001808f1e400020dbbf000280815ac30005a080860d04d40006080b0150006b8805478dbe0007e080baa100053c800c,
  0x8000df08001bb01797100200800ffd10ad10800c6cce68001e080afa3003824806a0800a1f55c18883a2080576101d1fc800e0807f61004438800c019ed00010393ff000263bff1400a208002bd0091a0800a08008dd4fee1c80200efb9c003a0800a978efc3883a2b177f401a408b90ed00003c80500802fdb087ba480180c2c20b00000480760800fa70064b0806208000df020b3480120800e59001e38805a080033d02389c802208009fd0090f08014a7c0a8000a0802c2f000894807a03a240004e081430b0016b480065e4f080004086eb0003c2a80b8001208003b904ac0480620816a5f0008508018083c32900008080a808027ef01b490803c08018d11fa798803c15a0400054b34d78001008052c3030048800ec1e0c400b41a1f34004e08035650376788064080cf190003f0810208011d7188184803e080377f006fb0803c30d53800280808dc50032888026080071f00472c803a1cacb8004a,
  0x8007c900624c800ebd1268013c9ed03001b20404bc00420800a6303fa28801618aa4c0012080b21f00049880200806caf0002f880180800407016538801e17a164000a0800d1f15fbe88072080014b0800301021c6d0006080006708001d3022ea900ae08003d701a4e480fc08007c300416481020802b6f017a3081a0080095f281830816c04435800ec08028d900580080a0080091d4497c080240800577006018803c08000ad081600802629c38c009001b2d400940802e6f008a0c813e13ca70000c4c71d800b4031830001808003a951da40800810985000240c2d68007208d726100003480a8a6453c00f01e51f4001e0804307046ca881e4d65cf0002c0800d21041fa88384099dc03000010800a0802c9f001d1c80480231cc00080855d6f00002c802e080017b021d2080f619f4c4000808b9e40018081b38500047c803a1a07c0003c080b867000168805033bbe8001c,
  0x1dfbc001608000e51a7570805408001eb757ff880ba08d703f00003c803c084fe40014080558500076c801208fe2f1000010803c19275801540816183000ab0802c080038f020048804c0800c95052980806e08220c10001c48034131eec0054292be40008021a0400c60801ddb04f9e8800a080006508000b38e713d002c080006108003ad04866500e430a604013e084ed2b0001188168a8261802aa38715c008c080224f015f64805808045bb001eb48018080feb30003cc8014080337f004d148024732c4c0040080103f18b34c80d80800161639ffc8008057a84005e0808cdd00a5c0803c0801bbf05362880442033c00054080062361fe88801008105490031388288114d6800141d5f400064080817f004bd8800c080003b0cbca0c05408009850670f880080809f2f004b3880167c8564000e0862ef700016080060c69e23000004805408178a300022c80600804fbb0007ac8090084a7c500034481d20800c2501a4d88072,
  0x2b18c001008030d10131dc8012087180d00004880e659aa6400c00801e8f0035d4829e074c7002c605e54c026e08133f7003948800c0804c5700a8f080300abf3000380801ac9011a2080161474a4000e57522800040cbaf0001a034034005802fe5c00120801459002d78804a14e69c003003b49400160c043800781d4be800b40803e81000ed0802608304390002d480520819727001e608126082afd7000b4c80d82afec40008080e143001b64802412e21c00521b69a8005c0800ed500a3f080840800509002c188028080017503a33880e6080baa30014a48024080010f4e67f481860803419004a3883f6bfdff40094080503f00084c804e9418f8000c1872f0001e08139b500068480088530040108089a4ab00005c810c08003d12f690480c603237000326e378c00300802b8d00595480b4081b82f00127c802287f9c00092,
  0x80132702b4a880340801693109890807e40c7c400503a216c00400802eb701040480bc05648c004e08001f32a42a0800c08007550071988036080187d018854801ea3ada0001c730c9800a209797400781ffa4c01ac59f0fc01660800cf100de30804419e698002a8859dc0228042a2400344008fc007e080011b042540804a0800fad031fcc8082078f48015ea66fcc01a2082fed30001c8805a08009851b314480382c8d54000608001b7016ac880105fcb98000c027540000608010c1003984805c080074500bc0c803004483c00401c46dc003c06216c041008d482100002c80160812c770001088012080016f05324480b03937dc0024192dac003a01b3480102080015b012534808a075f00002a08001b101c854801208021a1027018800e080010d0800425014fe5003a09d698000e0c0832f00000480602f9a040090,
  0x5a96040034347664001208004b1009b88805608c2cc008a080080f01dc38801e02d86c006008001a3080052700fb75003610eb5000580801c4f000960813831701004e2080064d013d3c803401cf1400080800c7300a2dc80700ac494003c067284001840785c00066ee260004e080092b0088d4802a08052a500111080140800cfb1124788270027cc8000c01b0d0000c0aabf870000088150d5c5680064c60a50004808004090a8fc08012c8d12c0018034f8c001a08089cf001d48804c0881a0001a0803085082244802a08011150019b8801c080010f08002cf02e0e1004e33ef34002c31a794002e0804fcf009030800c080006107096880a8080157d07cf98806e2a24c4001044d00c003c5fe1040060080031d0a698c83ce081aa5500162882b009ff78018e08011a70228bc809a8125c8001e0800e2f0fbdcc80140325040006,
  0x8004cd0be1e8818608001b717400c80c80fbb3400425ee1b80046080009d08000fb02ea4d001808050a10076ec801e0801499008dc0808c0801d5310e8d880060849fc900037480160296d0003e08035e701fa3c8030951e24003a080015d04cf208014bc91580310080039700c2b881e80802e030ad098801c0804c15029f10801e080011508002810744fd001a01e9a0000608215400cc08844a300002c803622abd00082019ddc00140801319000c0480220805fc5000360800c123468003c0809af7000ab0802605ed54002a08091d9000830801eb396fc00ae0800ae506a1c880043743700066080207d000eac804408276e300007c81320543b8005e3893dc004e080048125008081bc78c49801b608026ef000b64829c0b273c009006f64c00100800dfd0facbc8018c998c400aa041f60015001cc0000640801c0904e4f880840f1f50001e01a0640038,
  0x801237004bc480240800bcf016d0c823408004253201c480540803bc0064080096b005d9c80602f46b4007808132cd0000cc8014082be050004948004080456100726c800c081f5b50010d48006027b280018080073704d778801209b8ec00560807bb30006e8805402084004920c4f9ef00000481aa0884a370000b880600805b4901974880041c770000481111b0000c0804cfd000f188084063b700024766b7800020cb74c000c0804b4903d10c802208023c5002358803e08005c93f61b4804e080119b00139080be080038f00e7fc8006080031d08004fd00c88900061b3dd4003608d33000cc0977aab000018816a028b0401060801241002ce880b0122038018c03cb20011e0800407081984804e1bcd38008c0800443003650806607c1b4005a4dd9b0009008005270542f080220802d1f000cb4801e9898500048080238f042900802670ecbc015a06600001d4,
  0x9fe00d000008800403cdb0004e080009784141c802a08011f5063f0080f208020890017bc80b408595b100005c813c08015c113c8248066080016703a5f0803003cff0004e9310a40042080094f01ed508012080059906c45c803002abac00c62060a0020c0803139015c2880dc0ad4900030b4f0f000120800d2b37d3ac80b60cca60000a24adc40036272a60002c0ccce8005ab52434004208331c300007080124b8e84004807a89400420800c7332b9288048314ff8001614649c00c20800ce3001828812c08004cf0088c080dc0800869583ed8812e08020b90538f481120804c010005e880440ecd800010081341d0002a08050a6e1c0005e09e8440042324180003c059778000c080153d01a8b0805a08002bd6aae14815825ba7c026a04640800e80800c5f0190f88050080a153000628800a080028d00917480780803bff0008dc811c,
  0x800bdd005520803e080429d00436c801851e05c004001f854002a08005c94ae7a0802a08005290053048044080a469008b248046080006b08000a3026689005a0592a4000c0adb44004209f9c610000188038512e78006038bd7800cc08063c5001a60805e0801ec716e8948048080074fc3cf6c800c0839d610000fc80140f47ec00120d7a50005e1bb4cc007408008cb0063748064080023b0088a480da0800acf012650805e07932c00020809e5300065080600802b97002d508192030be404067d4de00006052464003c08071f501adcc8128080015d019ed4803008001bb00b7f4805808271570001a4803608004cdb566b0819a080d4e700029c8072132b980016080050301c1c4801e01f95000660a4b74001e0801bd1016c088092025cb4000c0805c3300733c806c65eb64005a0813f550005c0801008015f701d5e0810a080085d00422c800a1323d80048085cc9b0001988038,
  0x80968f002a7c80285c87c400480817b850008c4802472108c0008080065b773a1480062e908800dc09cd2000ec8dca48034c02f0700102080465d01220480b008001cf0ab9f4812c052564011406e9d4002e2e7bb0025a0c82c51000004802e5a3960000207c02400120800df30029a8800a028524005608146e90008388040080050b14fdd8801a08019cf057e248022080fd55000180800c02bae8000c08014a1019d1080480b4cc0003c24c91801f2849774003203dc000006080058100a52c801e0722c805a408095f9003bd08066080802100501c802496648c001e0983a000206ee820002e0a5f5400560831c870001e8800608009eb0064dc81ea08033d3002238802c08008270d5ee0805a08001f3032524802408002a50089e4801c03a5b400180800bcf015114800208013f30c0668805e01c86c00980814bb700044c8076,
  0x37ed8c035c080bd950004e4820808a5940290080312d002854804c0801f9710e834807ac79b680066080b2ff00041c80460350d0003008001e7028290802a081264100089480320802ccb01a3088004448d70003e0d2104000a1285e000122acf5400504787fc000c05e2a4007645bf58001a0801b8308589480241142d40022080017b00c9a880920d2334001c08000fb01ce9c83d80803455031b0c8138080390100750c800e0432400084bdc06800480283b8006a04947c004219af7000380357a0000c026de8001e0826beb000184804eb2c7300396cdcf84001e48770800040800a3d1a4c00802042e740007c250a880048080bea90065b8801807dfb80050080085d00f2d880180801bbf0024e8803c08052430079c08006049e1400100868e730001a480541000061080008b050a85008a8f8458015e,
  0x8005e712eedc80660803cb50006e88040049e48003e08182330005b4803c159cbc00042b5ef400140800805001f6c804c08010fd010f2c80360802a4f002ca0801e47aa8c0036080078d1988e8800e0802add008864802a01f598002805b5480036080020b00e42480542cc844001e0d6a58003e081439500011c805e0803be3036b70802056fdb0003a0814e5d002bec809802f1d402460888b0b000080812c08109c900159884ce080295d0690748094060c0c000e0a43109000008801c30c3900048080aec5000480800e306914003c080e6ad0007648040081484f0003e480120800223080022d0337990048080016700a818800807ee780012072d6400ac063bdc00180807c670032348006022bf00036080085f004ecc809c0804f63000654801816b8c400f808003c707fb1c8060184dfc0070a402a4003c08000a301c9bc806c081e29f000144807408076df0018d4807c,
  0x822bf700080080660800161080021d0211b5005a086e7c5000080801208f2ecf00002c802e08004cd431a0080420801237006624804e0801025002460808c08062090234c880100808747001b78800c080092f124ad0803608000b5084eac80080796fc002e08033790005e88038080009501c9d8801c0a1850003e0800c91002a4c80d8038dec038e0800da30f3f4880a80806403014958818609403cb00000c8068215434000c0803701004ab481c001bbf4005a08007db2aa7d0810e080069d8dca8c80d8ace42c00de88d358001408000716618e0800a0803bd1001a04800e08317e9000110807e080046311f83c801203ea70003432683800444ea6a00090080017b5462c0809603f604003008027e300df0c800408003e50800577008bbd0080080bc5d0004dc819608000b30d12808588080249b004ad0801a0800d2b00116c802808fc71900003c80020e2f580006038684009c0805efd01189c80580800373008b8c802a0800cf70025208026,
  0x80463d03dd888012080040f05b08c800611a498003c3233a000180b2770014a0800f590010bc803e08003d707102080b402ebf8002a68a83c00a20801f99000c208058023490004e080009d0800175018a75010e06ce58050a0304440054080026b031d4c802414652c0018d9b234000821fdc4001208000c708377080a8080047f003940807c067c98003c080010d010410801a202dd400066460d0005405e238002a0812a0f00010480040800641003d5c801a01fd3800546355f000540801a17044ee88084c53000003609533c0024080049d008c3c8012073ec80052080092373bedc81f8080025f491dcc84fa0802a97000560822019e4e00008080142f386f3080b2080013302784c803c0a20b4001a058640001208009d9003de4804e0800e570f3e808004080026508002c50232c90008080018d00d0588058080032b0b46188026081e413000e448036,
  0x800ae53001ec800e08006c5009098804c080001f7eb1c08084080224f0077e8803802520800900800dc70069e8802e08ddd6d00006c805a01c248003ec831c400300d29340018080250100b1d4804e080006108000ef69ee71000a080006d03a8548072098bf800120803b21002d84802405b05c0002080023b080024100c1e900040800259013680841005a7a001301c500000c2080455303c9d48300081473d00161c808a2d8e8800d84dd9f80004080274d000ab0800c080042d02eba880140802f810018b080340804091000648806c391a70003c0805cc30133f8804e08009e301c524802a08010e7004b78802ca92bf0001201b28400124f3418002a080cc6100050c800a16c5c0004e0806bbf00506480c00804d830027cc807a057e50015ccfe46803820809feb00021c80ae08049ab009f1882cc100000d08000a7803e0100180e2d3000540820e970002c880160816217000f3c802c162314002e,
  0x18f75c0032028b80002208013ed00a2b4801203ce8800020800aab00cfd4808808012230012e480360803127008e3880086f3c68003408017270cb46080b608002570087bc804608148a90001f8815208001e7080020b0b149d004609f77bb000018813e07b354006208002a50097d8806007e688015a08063d900047483421689c0001408002ab01b848811e09d404004a08bf84f000088800a08063b302322c809c100015106e6f480200805117000f7c801012f57c00207004cc00460800fe92e347080aa08003fd060d24800c0817f090004348034049fbc007408001610428ec8120082b7c5000c8c804008023f90045fc80bc080654d0015f48052039a9800245df69000a21a1954003008f23db00002480380fcb2c00760801e13016a70806c080027708003ad00cdc9003c04f1a0002c0800cb32596488108080b9b70009c881440802afb0c78b0826406bb180210080b599000d28810c0b9eb0001e,
  0x861dc500006080240ce418005c080760300c6208004081378d000198806238924c049208000b5080010d015e91003a0800a850122dc8030081288900114c800c08086d70008ac8086095788001e0804357016a9c800a08037df0007c88024081237f002b208048c6dc50001e0800013080087110e06d000208002830093b080100883b0000c02d378004e13f2cc004ed517a0001e08edb5900006c808c45cd04000c180344000c08a9ad500004c800a080ac630002e88038080275f0008788004080033d08003f501773100961500e40030080009508001df02619d013e080043f004a28818c4e47d00140bee350019018075000e074afd0040c08001cd3e6cb88018080006d0f5c288060080b993000378800810b958003a9fbfdc0014080bd1700a8348054a574bc0018095b8400360dd7880070082f24500049880260524240006052460006427b868001e02b6d4003c,
  0x802c770286c8813408058ab002b30801e027ab4000a29d840003804b8b0007ecd4674002408004811073cc805aa24f18005807f1b8000c0808b07001d10803c081d305000168802c01e7c000d2035594026836854401c21ca1d8001808c9521000018803208004a301e704801e080aa5900ab588010067f980020043f28007e5318cc0018080163900927480340c84b400b0290fcc0028080067f4ef4bc8072081ba1300039080bc080009d0d78d8803408000c5080015d01c3510024080077900b47882c008005bf01479880600e5ee8005202be840084a419540044081018900020c807e28e77800a601f1ac00360e5da0002a5f510400028b4c0800b2080010143a01c8002801320006c08013bb0201e8801e01d95c03ae28eeb0007808010e7001a0080b2084c24009e6d6ca000180242300028,
  0x3e02e00078080064714b89080080c20e0004e080c83f003854800c080223100c22c801c080246b000dd4800c03dc44003e3a8760001e080195107ffc4814a07f13000108704b00012cc49ec000208001eb079ec8801808007c90025e8803c01fb20006a08002696522b4808407b9b402460807dd50001f883d408007c30106f080360eac1c00480824a1900008c80d20819697000f50801c08019db0f75d88072041db4002a895a40003601e5f402b808000bf0269c4804a0800649148190802e0803bc3000b34805403423c001a08010c9242ba8801c08042970006608032080909b00467c801208040df04ddc8802a0c4604001057f57c00025db920005a08005ad489b6c801e080002f080003b0f785100700251100012342ccc003601e300036208008f5807d0c80f408041ef00096c81e608000d30193988012290d54005640c41800300801b230016488070,
  0x136cf4001c080160700120c80120411a8014008011ab00162886d60949fd700000c802cadba14000611bd98008408000b3085ca0806c0803491001d98802a7045cc0066080060d050e488078080b0cf0010a880d80800b93002bb8804222f49c002808017bf000c84800808007555c4884802467f54400100a53b4001204ea680078080065bab00488006298bcc000616545000427644cc002001a5c4001c08004b10088a480120808245007770801a0800dcd018ff4803a0806dc3001848812c038a300050080097103731080160815391001b84806c08062ff00054c838c08007dbaba69482fa08006ad002b008046081e13700051c801208013270647d080689245800004091d0d3000018803c04d700001892a93000260844ad100017c801cc7047c00a24ea908005a04f1640018080001f136704801208017e9001200800c0807507003dc8819e4ab5e40006,
  0x1d1d000240801e0111c848806c1a4350002a0cbb1c0082244f98000e0842ea100014c802ed15aa0001a02a814002808058a90015cc80081fdf54007c0800f671c78ec80268f2258006602513c00f008a267d00004480061a0110007e0800e35001544801e080b91b0001a88012080082323e6c4801c02b8cc0036071730004a08680c003670ecd00328080009d5cf1c082c40802e030119e880240800ffd0065108050080b9cb000ef08042080d48100139c80521c030800380b0ff80022080552b00033c8174080017f080029501305d000e08008dd03c070802a2883f400460801aff001b308014080092f00b7e8801e04f4fc005a0d2668003608079a30010b48004080143b0069cc800e080087108f698804e08003b9004f4c8036028ea0003cc4dae8000a62384400121d19900020188f90000a080074b002c04800e0860ac30000408036,
  0x541e8400120df5c00018080008908001e704773100a8d45140008a12d6440044081d3cf0000a4800a08047cb0087908060022ad000a8055e000042080285d0aa46c800c1bc54c003207d500004e0800be102bb048010092214900002480f008002e30055bc8006145c08001e080085d7dd96c8036083a0c30006f08032090bd9900002c804208001fd086998800408002a5220140802401f338005a083ac1300021c805408121b1000a74800e95cb000018080043f004bb0802a0218ec0022080033d0591a8815608037010012fc802c05861c00280d376400a8b541e4001a3c30a000343332b8002a02040c000c0800a9301311c809c0801e070558fc805c86881c0196080024b15e070806008000bf08001b702d3f1003c080103901435881b60270fc02fa61fcf80180089b38024608025e10385a480020802359119df880423f1bc400340800581a344548026,
  0x803bb700085c800a08ad68001e08008bf009aec801e0800cc7003840806e080d3c900256c805208004810800517004441002a0815bed0000fc810805e9ec000c093aca500003c80184d5bb4005a048f6000720801357010cbc80020921def000028800a2fcb8c000c0a19b2d00000c803c08006110068ac80c612b628000e11b06c00dc0801aab06f72c801a080017f57364080164196f40002080913d00745080365dc32c00c408340930004d4815e15c0a0014808414cd0000908048028ec000ae08117400c0c792b401b208001a5b84f8082f408439d5000118801c08144350007e080500b6b40001608096e5001c5c803e08007cf0087b8801e0840f4002e0801795002b80800c080061741de588018080145910b258805a0810c33003414804277e20000f2ae0afc006cad942c00ee01d238022aa29df401140810c4b001154819eb31470022205b9ac0004,
  0x1eaba00030041440016e0801bd115396480ae438e18001008005570566b8805608000470c9db48208080235900975c81e6080c27b000d20802c08002a50f65d880d0a164d800062a533400ea0800fa311c3e8802418c3c000022bae940072080219507cac880600617d8003a02042403120800eb90bd18080420801b05001cd4804a080184915e12880888a6588003e08003fd0330bc801e0800edb0018e08034080033b018708800e84ffa4010e08051a701d30080f64815dc02ca0805aa9000380800aacdc64005c492d84002806b6ac006e078ed800043f3a8000180810e8b001110802a01c32c00149536fc005a08022a301e820802849a9d00002020adc006408000530618e4802a0ab870004a0e62ac04c80800fd91e2ce4801e1501f0008a14ae9c00049419dc0006268338006c080150b0193508002,
  0x80085f016334804e08004493d5998806010ddb8001e0802a2f01945c802201bd080038080072704fc2880a64ca8bc002c0989fc00d2040820000a96255c000208005cf0045388028663f78002a098dedf000024804208fb2000cc7460880014027820002aba0d04002208000d3c1b798803208014bd0049b4800408032a70012e4801e0377a000603dfce00108100000d3a083080f03c4230036c08054910004c88390100001f07bc78802a08380cf00006c80600809eb3005f1c800e0835f0b0001d88034147960001a09c5dc1000014803660c28000246e084800180809efb0004a88006a7a8b40012082ee8005ebd79d400300887e0f0000b48068213b3c00044a95ec009808122f9002f6c805a080010d5fa50080220801a210b355c801404477c008aa8e380002e0802185004df480420800cb901db20800e0800b99007d748132,
  0x8004c10207d880260c043400100218dc0030287a3c002a0804577000b58801408003f5080049d00934100124f597c001c08020ff09d1ac8012080048b04b8408006080359b00399c800808016d9004004802a022c70007679aa840042080210d000720800c0641b80066080010102e5e480ba08003fd142278814c08003a10066d0801c081209b0001f8800c080062b6bfb2080900800119080016714ce810008081058300089083120852403000044842a0801d7512b5f8801e080433704116c801a0c4658002a0801afb003c44803408003ad00743480120562c8002615c214000a0800eed0015188014085980f0000a0808a149144005e087e355000090801a0800199249404800c08154b5000f6480403a22dc009e08010bb001148801c0feb50000e0804e0500dd448022b4e0d0000622785c0012195480004204f4f401be080e4c7001780831206334400ee0800581007c8081080833475000090821e,
  0x803f8b000384800e759c38003c02f7d0043e07d104006603dd48003a080485502f01c8008170b94001008012bf03749480420800655026ca0808a1b3e040038080403f013c8481c008001615e2f2482a834729400760802ae300096080620da42c002a17eaf8003c08000c10dccd0800a080d655007c74806c08003550048fc800c0818d9d0008ac80ae085d10000e04099c001618df080096bdf5c4000c6fa41c0048080008901c134800e91274800340800a9f002490802a08008c300237c8014d82cbc003c1af54c0024050eac00520800049080f7080c6080681700078c8056bb9d4801c870ccb801fe842b3c000a09da580584a2f430001c08006850033188018037ae8004e080232f058c74803008007db00ec7c800c0804c0100ae54801a088ba9f0000208024080850900029880040471f000725d9e340012,
  0x17b27c000408072a3000894808c08003e50169e480e208079cf003930800c080246b005fe880481a5db8033e0801039002a748040080254f00171c81ce0800517459b1080f8080411100206081006485a003000812d8700132080fc08163610000d8801819c248001a08029e300095c80126f4220000a1a38a4002004afbc0006080040f26df408030080317f004160803c08036d104da9880282b390800b408052ff000450802c278798000c0800757064040800608006070083a480163e5bd8006208008050191a4812008000c76bfcb48244058f44016408273ef000ed481360807ce5009a68811c0809d5b0004f083ae080183b0157fc801e08002e3005ed880040800e3b051e1080060d0494001e08000537e50b880120803f91007884804834236c000e080164f0025788036023a5c000608244f10003e0803c0801c33000968800a6aa514000808099c700e21c804c593f4c007808000bf22bd74800c,
  0xac1184000804ba3c002a1f1d200006080012508001991ec35d00780235cc00960f4fb8003c10d2c004b408000e908001390c07c90044030070012461a56800060830dc30000cc837408a6ab7000044802a0800907628b40805a0248fc004608000e504b18080a80882939000030802a08008cb00282c80060801025018c9080200806aa3004c70800c03903800400801ae300cb5880480801615025878801e20f454004a0b340b700000880221dce5c002c3dcacc003cbe09cc0076029ec8007a08004c101b884806a02abd0007405213800dc0840ab1000150800e055c54023a2cd7a0011a08001af08002f900c63501a808024cd00e3f4801e0804c1b002fa08032055684007c08035d50005ac80023ff98001f207fc3400dc080bfad007344800e0800425065938800c34c75000104b4650004e0807e710128dc800208000bf0a6310801608025270024848008,
  0x82dd730000bc80460802683003630801e080094d00276c80240800d1301746c800e04b7f0001c0800047066948808408038a70015f0806c02a3d8006c0e1b400066105d4404260d81c804a40800c73004e6080120806a4b00fa8c80080802309046e648072be6c28001208016f90012ac80400800115019524800808013c30014a4800a04cc80001272b33400020814780024925a3000ba080233509d7b48010080286100099c80b6080169716b670801c0511f8003008fc871000018800208000c7070364801e0802cff000758806410c6b00116080358d0004fc80520800de50113a081f8080a1b7002370816e230d84004e0ec3e801640dbf50042a0221dc00b470d49c0002019e70003008c91310000508012080221b00f554800608003a10182608036077e0400280802867000d14801823ed7c003e379558000a044844000608009eb2c7978802a,
  0x4b3e4400660b0030001008043a50008d0800e6cd15c00c40810f61003a2c80861d3980015608658810000448004b9c784002a08793570000788014d245b000460d3eb4004e081930f001398801a41132c004c1058c400620650080048127f78005208030ef0054b4801e4012c800060804bdf00a5e48006099450006c0805c09000a9881020816c2d0000b4802c25d1c400b49f13cc001e960a1800b20800d2d17d1a480aa08038004380528d0013203a51c002808008a50ad964801e08000ad01fce08002082ae6b00008c8064080008911d99c80780805c8900b004810402114c000c4f1b4c003408012af2bc61480e4053b8c00da60c520001e415b040016080089b4409288060023e68001808003377df23881160fce2c000c08006a31d029c800a080560b0108308060bb6b90005c081063900093880ae,
  0x80002f080006b3c0e11001408001332672f8800a03762c0044081ac950000d4802e08000130c76b0802c406f880096280994005a0800425029968809608004c70077fc8052080035b6d2c4880902c8a8800247aaa80000e080251301ce5c801807421c000a0800a13017b2080b00704c0002415c098000c0868ae9000160801c345dc800026c98a40148050eec0134080012518bca482d40802a55007ca481b8080052f007bc4800c0b0c6c001c085406b00008480e608639550000688138080081502421880cc08d650004c082702f000c18805a0800b990016ec802408000fb00e5ec800c0816a0b0019a480440567ac003602839000420800dff2314b48012080006d054118807008001eb520b48803c08005e700c990806cb1c258003608019b5018d2c80660942c000388430500058798720005a01fc8c00064fc560004443e3f80210283e5804ce,
  0x800923533d18803c0806e030002108008080008908005e704c6c1002e08004b1038b8c80320801f4b02380080168357ac001e0a58e801ce0800ae700185480b61afab000606937f0001c0800823024ee88014080160f006850804802fc60005203addc002a34354801621125fc008c098b1eb00001c81180800b23ab021c837e08001b708003df0172e1006e0803f0d00217c808e05149800120800a3129130c800801b63400120dad500084db5c1800189235b8000a080a24d0027fc84500a4ef5900000c80505a3c3400040825b050002c480303dd13c00d2036b2800aa0801e4900dc3c800cabc334001e0bbbb00024a657a8002408005db00d6c0808202bf7400320805d3101419880243072d000f4080152b007c9881a020244800760800d0300d0bc8074080201b07206482980800f5300c9848054081009700066c800c080028100a7ac83787f791c0012,
  0x80357700598884ce08001390bd89480544f4cac008a175ce000020806e8900097c801e0805053006a60803008122890011c080460efb2c00323afff0000a0f183c0038c4a83c0028080074b013d4c800208001af05a8488094102330001476ccd80072080662900037c820e0800c410ab61881e208013ff0015f4801e6810c800160823f930002f4800201d09800a8081bceb001b28801208024cd0c6e6c805e0800f1738e5d8854c0800025080002fa36bf1006c1dc358005c080010708004e100dde1002a02a43c001c08017e11f0734802c0975e6b00002c8012389218003a093c3cd00003c80840802e97007fd4807a1c8bc8001208c0e4000a0800a7b01e6f08092080158f02dfac802a1f704800340242100066080bc1d00645c80f81f640c00b4080146b002b6c81980800313669554818409afbc02fa08008bf6d7f40811008010690194e0801208009ef56a5cc802a08206ff0003b88070,
  0x8031ed000f7880143c4100004808001bb07ca90803c124528000a08c364000c05a66c003008035c3006f24803232393800941ac520005008001190f26c080181036d0001c0800ef90055088006a4109c002c25b5e4005a08000a3636d4080be03039c00bc0800d797f27f481023300380118080146b00dc9880d20811ccf000894804202d5d000d808059750003c0811c067fb8022608009f500266482b80800199012354801e114630000e0880c3300002c8030081f5e90009a4800c02bfcc003689dd90004c883ed800300800f25461178805a08072430022d480140dcae4004e01bb20001e019744008a080092b57eed08024082d1370001d880060813a41001d9c808e0800971009d2083180869b8900015080ce022a7400b20805705000390800e08008bd001f6c802a08004fd005840801c080044f2c24b88008080003bc59f68808a08008271a1d7c8016,
  0x8003770096c080125485440002080463d0169e880fa040cd4002a0800bc30391b080800801a7b21283080060804dfb00124c8016259f68003263912400543009dc035a0801d7b027008806a086f4fd00018c8024080006b9eb65c803c087060d00009c804e0803a150147d880d80ddd7800b0080015d020ca881029acf84023858922400140828ac000a01a478006602292c0008028eec001c0bbee4003e0ac0a8001c080763d01146080420381b400b06acb4c0016065f70009e08001d308006b900c1fd01c608030cb09b1d8800618612c007a0803167000c8880060ed8d4005e2d288000060806c590070748276406c98005a548a3c0002080a0fd00023080645a77880044080152b02e2808042082715d0004cc80f008136b1000194859a08005110071c880340802a6503e5808036097963300000c8044080c98f006dac801e080bb690001308094,
  0x8f481d000030803c1b07080008080004f03fa488004080025902eaa0802c08003710077f88112d0305c013e080085f0b2548801208017cb00323480140801ec51203dc805208000291126c880980804d2700230880102664d8006e080055d02590c8304080037100594c802c08015371c0d8480240843dc001c058a7c001e080ab710002708074083963d0003f8822e2535d4006a080043f0095e8801e08069a300231c8006080045d003450808c0805e490169d8802210a72400023ebed0006404f99800262513fc003c1f472c007256c800000c0ab5b5d000008829a041adc012a08002e701eae0803606fb04000c0800be94710cc800e080904f00a1c080160801fb5006b94807a0812f310033a0825e01ee8c0016344568006607ff74003c078cb40024080010f01bd44801e08e7f0d0000308066021e1c00681a9284006a129a80006e01a20c0232,
  0xeaac4000c080612d01459480460853f80038824db8007008008e92f5008803c080a0db0088e0805a080315d000dd4804808005b300473480f83671e40328150e940050089e25b00005c801e0801c2704850080cc0815d8500060880160fb3f4003205060801a42ea4b0001008003b300537080900800a810016b080e40800acf0054788080021ea800de05b2940012162088001c08049d300093080360898740012081474f0001e0804e08008dd0dc4f480480800e5d69a08c803208005b30d45d08118080031d008ca0800c06b718000808005990a76488040080214900e748807e8aaf5c00440d18f4015a08784000d865fa90000e08006bb00b704804c0803cd101e29480d41e3604007608000c11424b8805a08002b30138e4800208ba5000640447a8002608040eb00a9c4830042634400063bad90005e081cf01000f9c807ec9eb3800e4,
  0x8009a901a68080040800d13004488800808051f70002c8807e1d21d400422c64b800a002011801700ba3f800be66fb04011a19d238008c0800a7f03490080241811180064080159b000a5080544ffb48000e0803cbf001ae48004034fd4001a5e2790001e0801ae3167bf4803cd7b4d400640912463000024801425c16c006a08004cf006a08805608000b301c78c801e08007b5b4ee7080541699880060b28658006408017f5005460804e0802d4d0032ac80200871df700008c803a0800329007e3081283766c000f01e2aa0058c0800ad9001fc880060800dfd2a876c80080cc83c002807d57400320ec0d8000c080002f08002f50a8021003606f44c003a12ff00000c0803dcf025338803804cc4800a008028670007f8808a080096b00996c8072395ac0000c081e547000c188164080085101c5208016081140b00084c80ec08011c50ef83c8048,
  0x66eff8009a08004d5244ac48006080013300f58880020196cc003018f004000c01dccc00701a7984006608049030037e0810a07b5fc00cc655aec010008002bd00d2b48036082a5a1000408801e080489702c8ec80263b6cc000640b1b280134080821500df70820a080650b00046c82e62d4cb000f8096940004e107624001e31517800120f569c0010080011b07f1048024080221b000924809e080076d0027e080961b6904007c4ce3b4003015d77c0012123dc8003801d3d8003c3edfd0002e080004708001a31686cd00bc0c06bc002a08007e1006478807604d9dc0090080067903cd44802408005ab0a2e3480480800067658e0c806e0313a8001c043470001808002b303fb4083e608082810097cc806c172ccc0036758570004e085f6ad000064801e03491800300a4828d000008807008000a3040b78808c,
  0x80a7ab00057c80120832387000048803c0800a134c72b080bc080037300476880ca08084e30022bc80d4082bc5700047c804c272e1401569e9e0801346d90700004023568004a080098f01daa4802807929c008c080cedd000854802408092ab0083e482ee08000c129499881d41e5a80004c080a3db000468802c082ff65000250801c08002e7005118805008000b5d46278807808011fb08c258800a01ad9c003c14abf4000811e754014e080012508001f70d86f1003c08000e504d568801a090c34005e08011ef062e388002081d7c009443c32c0066193050002c083267d0000988052080105103a8cc8066083bb6d000318805a0833c7100006c80840814539000edc818608013191768e080300669c0006205990c00460804997031bf084f80800e3b0fe7008006be48140020d1d81400669cf698001e0800a8502cec4802a592e88006a02a8dc006e080083f5ce9788030,
  0x84c6a40006164518005423bb700082080125f000f0c807407f3dc001c08028df0005c480780ab9cc000c08063410003fc804e7cace8011408006c502c040801808009d932ca90802c085d02b000068801608006fb1b95c480a801bbdc00020801a2d0b4908809c020080001808011a7064bb0804c080022300f1688002081d43d0000f4807e08001e73b1328802e09c63c00060803f91000a5080c6116a9c002c082d7250002ec8016080060d1f5b4080260c6acc001627ffa8002408001254b0780803c04b258009808006cd002db883c6c11d640232d48488000809f1add000008800a080019101a9c480385f105c00042bac4c00240800ab502bfa48018080089f0ca98c8002080023b030f7081386bba60022e15384400e8080163d006e3480320801343002f50800a086eb5500009c804402ae54002a08001fd1fa5a0809c4817a8000a08020110011dc8024,
  0x302dc007842b90400480802c170082ec80480801c1302d894803228055800220800b15254ba4816a08022db0008c080764be09400060815115002e38800868f848002408021c10147b080b8090f000008068e700064098b98003c080563f012930806c0800e57335988800c0693c0003c4c1f58006e0801bc505206c80be064230000c080309100e9b880140800e8f01561080704d68b000240806b2d006018805a080568300792c8002a981f0005a084cd7b00025c803a092658000c0800de50044d0806e080276b001bc480160dfb48000e7a455c00040b559c001a02add0004806c020009a08026ef006bf481801b504c003e080005917b970800c166af80058080007f080009d12a6390054080021d080061700f1810062c0d79c002ec10fe0036c14b36800722b5834000ea0bdb800b40801f9100aa2080a22cb9cc003c,
  0x8005bf0046e080560953b4004008022e1000d2c806808098bf004924809616a4c8002a08031f7005d74802208005271e16208006032b4400680ba2ceb0000048496080009708002f503214900aa0805fc50008b481060800133042258835ab68efc00323a1720001c04dc880080057818001e0804cf3007e8c808434da8c0034cb14a4001a080059389af6880420819ec50009048004084c39100005480180801709000aa4804208ff4df000018801a0809a13005ddc80640e910c001a4fc888001e085d8f500024480523c07c8002604f9ac00ac0a0d1b700000c808a08002bd0052808002080291100169c8006080015b30925080a21b2eac01c208000590400888186080183521f944806c164e24052e2679e80030320f98000a03165c001a5219c0004cb4c25800620800ffb01f3cc80a627109800060b30640042081e1070000788002025a9c001c,
  0x69220000a082033300063c80680caacc0004161cc40008055154000a8160f0001808003e5020460803287d04c001c0803d0d00df8c8056b1d01800dc080032bda6460805008001010800185094cc1002251e13c002a080020904306880500800833019b08801c22311000263e9dc4004e080040f02e358800c5304d0012602dbfc021c080147514e06c80dc068b5c00b0080032b09554c806601e50800ca783ccc04fa8f6e600040048720002408033a10009a8803c080155f12a320803620a65400020804789000d30802e080045d0ba6e4806e08001f7017f48803448fe10001e0805411005b148026030ef8003c08006c5016670802a0800c6136721c8058036b64006e0c283001d40800eed004138803c0801f99147d3080820800cc706483c80480807a2700a1f48012020c28000616a784000e277990000a080564b01860c801e,
  0x800685225f5480180800529034d3480c6332ef8000224e00c01360800241144e8880f204fe94034c081410d0002ac80ce02776000e408001e700fdb8803c080006b0459e0802e03e574005408224210007a480064416300050082261f000170800c8ee7e8004602be6c001e13f290005a0801df90f6dec800e08038d700068080d27ba244018c0801ad706d4d4800408005651646f4805411499c005431dc34000808003b304eb7480660816ef1000170807683de3400c808005cf234d1c802851efdc049233c6600026cd9ad40018081652900154c803c5f6c3c000a08003f5007158801e06198c00265b62b00016089ee6f0000248060080e68d006a14800e08095b7002248800a0800805001c74c014128a74000a77d1c801a4080247d0218d081e02fcdf0003216dd1c003c088ae40048151444005e0800a61041aa88074,
  0x1ebe4002a233638002813d8c800180815e350000a88056080072707ad8c809402f484004204c800004e080156b00231c803c08044c900de848006c72a200086080af990002a480645a32340006044d000014080ee81000298809c0801a7d0bbd20800a24d2fc001e045e1000da0800bcf0035cc803c87d39400d030053400681c589c03000801a3f134cbc825617437800125f628c00d23d674000a40802abb00941881d40804fd900613080120806c35001364800a0805ebb003dc8803608013af00399c801a0426880028080006708000711382b900740801cc90090408040080a1e30018c08032080333500865c802e8b3e00014408028d90006d8800601cf2c00420806779000348806c080429d021690807e020a54013e08000fb080016f024dc9004e0800cf7007e54808008009e3a82b84800c080244d0119a480180644bc004c02d56400624e543800fa,
  0x80017b091c80806e08008db00786483e208002870127e081d40800c5b18ac9880d208005a702d2c4800c03bf1c001202afd80032701e64002a08064930002e080c60270dc00ac080017b40ffbc80c21ef8080034121470000208000ef063634800c0c211c004c0444e4008608044090007f08010080022d01761081400803b3900307080360801615003fbc8376080703300e26880260802195000d6c804208002390527c880f408003010904e0806e0dbf14002408019c70008ec804004b62401ee07dea000a602accc006e1d276800040800061035310804217c2ec0054080b0b100237c80ec080016f080049301199d001608008cb007f80806c0801f91009cd880ae080b440038084b45d0000ec80460800185025410803e0806b1100d4e4805a0801085060220800a0812dd3000834808c35b09c0070345ce4007a08a8bf5000020810e0805f5d00755c85c20800167032e80807e095cac002c,
  0xab346b0000088120080bb3d000268812408088f3000480800808050030008b080a008023590e0fd0803008002a101e690800e18e06c007208006bb0fa3d0800a080013d054534801e0800ae506ca80808408031990168788008046b38004208e054900001c803c08013930015148088080748900120c8242818e28004c041ac004fe0d58c4001a0802f05016e7080a085b7b000ce080062b00437c801808007f788e14c8034100000d38ca8480260901315000010801808020a1098560804808001b7008650802e0808ac100021c806e08005cb012f98802808000a32dbec880120800bf500d56c809c080009708002ef05daed00ce5eae70001e07664c005e0803481000738804408007c3004930803a080019108001cf08288500369566d00024b03e98000e9a0774019e0800293009610807e08005ad00bce4811e1a86c8003e0801607007aa4800608014d52215d0802201e4d400060800cb90120008018080016701e09080a206c0cc0006,
  0x13473002d008005f30113d08056080356f04f39480460253c8000e08005ab00398c8046025830004208180e50002948002911df8006402598000620803f3d004664806c08002e751e684801e0808dd90063b8801805d878004c08024c500396080540803853000e28825e08076730006248018070b540032080024b05d418821a07bf0c004e17dbb80074084fd6900011081daa801e400ba,
]

theorem S0 : RSFrame.seg 52065320000000 52065320998060 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400410410004510504514000114100004454550155510545154514555154445514555145514515554515114555555415555155555515555555514555515155555154515514555554555555555554554515555555554555155555555555555515555555555555155555555555555555555514555555555555555554555555555555555545555555555555545555515555555555515545555555555555555555555555555555555555555555555554555555515545555555555554555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065319991808 0x0 D0 7569 = true := by decide +kernel

theorem F : RSFrame.finOK 52065320000000 52065321000000 52065320998060 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400410410004510504514000114100004454550155510545154514555154445514555145514515554515114555555415555155555515555555514555515155555154515514555554555555555554554515555555554555155555555555555515555555555555155555555555555555555514555555555555555554555555555555555545555555555555545555515555555555515545555555555555555555555555555555555555555555555554555555515545555555555554555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065320 * 1000000 ≤ n → n < 52065321 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065320000000 52065319991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065320 <= b) (hhi : b < 52065321) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065320 52065321 RSData.cov b hb hlo hhi
