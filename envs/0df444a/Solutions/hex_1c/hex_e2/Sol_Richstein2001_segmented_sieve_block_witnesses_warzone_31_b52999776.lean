-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999776
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:53:55.087483+00:00
-- url     : https://prove2.me/submissions/8f25d28d-ed4a-430f-b320-648e3e8ddbb7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999776. Every even n in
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
  0x3191cc00c408ec14000604db200032080e1f70061e4818411ee9c003e0801ba7009998801608017f508d954801e13f3b000060800d3d0172d480560800b470029488040084ff870000a880b4020af0001a573bb4009c08cdb0100001480300802e9d0051dc80aed0a79800be08000b3080023b01967500482b8e1c000861e454001c9dfe54000c080011b132a44801401efa400a68690b8012806ef380172039144046408023030006ac800443a9c4003e01ccb8004c4c329000660800b8d01e33c8020083e33900011c802e382728002a080115f02244c804201df700068080567502b24080280800a130cf4b080060428ac00680808d0b00b104802e1867c8002008993a3000028806c04186000540801e4f0183b8801608010af0019bc802c0800f2524fcdc800c080028708002e303f73d0030024df400acad12f4004a19c750154c,
  0x8011c311b0e4802e0801f970010c8800608019db07290c806c23a66c0086080025146ac988124075330000808028bb00bbc0805803e0d0003006f99000ba17f31c006c08003772152bc803c040cbc001a0d5148001e038074000a064638002a08013d5016ecc802c05308c003a2b7ef8021008198d3000d98809e08075fb00e9b4823e0813f0d00213080663f0744010208000ad0593a0804e1b7d1c000201a500007e080ebc1005c14802a0801ec1009830804e0806caf00638c8054c517c4039a36aab8001a3d0b1c000a08002a500e9708012033294005c1d2dec00120803ebd000d908066080071314a3d4800c08009eb0e3914800a05d2e8006210d45c0300069304004608095390004c880540801e01080100800608032590008048036080bd6b004cc8801a0800035080013706f945001e080062f0034488028080269f008ec8809c01a550000e,
  0x45239c0012080732b0139d0808e08151130019148036080f8d1001c08805402b14000060801e4f00ce1c80140c3226b000004801005d444000808006411183e480100480b4008a08b1e8009c08123470001508006080b939001b0c80120800e1d263340803001b4e000800808b0900eea0802209d558f00000c803c0800647003b64800608001070746b8804208012b90e646c802c15accc035e080001f3b6a00806208007cf0155b481cc08001a307ae14800608014d500358881260801741000b948002080004708001010e8eb9001c082d6a3000210801417f2d800225bce54001a19fed00046023f34003e025378000a03636c0018057a74007209dd40002c08066eb007048802808013eb1424288050080017b080071f00a049004c081f381000ba080382428f001b60800f6700a2d4815608001d3080028702da19027c086852b0000a0802a0864ab7000044804609d200001e08006cd0032f4806007188c0050,
  0xa6e9c003009dd16700000c803e0a2761500000880400800f43001398801a081ef250004f4809a71637002900801517000d108154080109d34c4b881b242e5c4000a08007bb915930803cb59d280024510ab0001a12dd2400220800eb700379880aa080015b0e0f2c80e4080616f00264480fc7364e400763c0738001ec6ea9c000608004cd00df50802004669000b8080183b00a440800e24e48c00420801aad023ea083b20800dcd786144800808006cd0022ac80546c9f64004c080332500711c808c026fcc002e01cc3800246d67d0002a450174001e0802e7f00d0e08074080127d04835880b808e8d8007808287510000d8806c433c80006c08026cb015258802073f5c80046062afc0012c1ba98007a0807bc70014b4802806327c006e01f4c8000408254e900009080f60800f0d0486fc8020080a7b10001dc805208008c33d32c08056,
  0x723400018080031d0130f0801c0e08f800620802a010c7bd4805a081d8bd000fe08180233da0003012e3000030080038b018fa080220986ef9000024800808000b308001cd074b6d0004647f4c0080080151100115c803a210390004e080065b0e4dd480020807151017a70804608079570029048014077ca40016081d243000150806c080251307e6a880a2080914f00020483901f4cdc004208ab1003e66517940022288a80005c0806c190047788028080279d004b48800e2539b400067b911000300801ae300af9080a6035ab400203d30c4009a9cabf0002601fc7c00301ba184005421a6dc002208080db00d6f8804808000b523d318801e080024b931aac803c080052934eedc80261f2b680040080098900811880140805beb000c20802e082dcf70002048038436e34002e0803ba702ccb8801e080006b08000e9706fd500140f4ed400520800293080033d00f99100de,
  0x801d4b00a368831a0800b2d108134851c1504dc000a080b05100a578800208001330c36ec803a3b14b00008080042500b00080780815f23000470805202169c002a08003f5024468800c080150503c6008030080aa39000ea0808a24525c002a080dff10003188098080678101ee18801808006d901ca3880065eb02c000a678e880056082f1eb0001cc8004085bcc00243560c4000c11fc04001401a674007e08494bd000080801608086a500099c801e026598000e10b8d400b20eb09800060800313006ccc802a080556f0008e882165d5d84010239796804ec08006790083d08012080002f080050311457d0048080a2d700105c8042080110b002e38800296105400180447ec003022ac6c0010080456100054c805a02b0b0010e04acac0002081a4dd0005f08012aad95c00a208002571066e880360c117f10000048006083d2af000410802a1efe8c007e,
  0x8000c5080051b03c4b1000c082c52d0001c8809c08002ab02d72080020d78ac0052080059f06b2c8807e081c45f0000fc802abc8e78005408002f928f98080126bf91c00265f18b0001e080015d01912c8012083f6d90002f080360800d21014f448042085c40000c26ab3800120809fdf00028c807c0800c410014ac8050085651f000344805a0814227002d3880c05b1ab800061746d4026e080980b00b25080b62aa22c01aa08007d30025d08138080017b0440e0812039a4e0000a08003a1094e6c804a08000490800083047a09007e2abc3c00040800065bd13448060080008b08002bd0e658d001e08096d3000ca880321148ec0004257244010816bd440090080232900987c80480876240018080080f00570c806608071ad014730804e080152900df74802c72fbe4006010c3fc003c3606340016080026908003290062e9000c8437e0001208001c10249b480e4073f5c002c131af4006a,
  0x80009504b768803808002c5006b38800608429c0066080170f001570808e02aeac00082b880c0024081430b0001c4801806493c0060080055d00823480d60819f39000240842608060bf02148c8038080144d001cfc8046080028d013128803e0b34f4002e01f920003e080ab730001f480120800c2508038080520800377034f44805c08026290914a4805a32e6300078080049308a680801c2589d8000204ca6c006c0807243014d5c800a534dc8010421ee9000de181a5c002e0804bf100b358807a0857847000064801c0800e5d3a0ddc806e08021c7023890800a7762ec011c3d9664004208011ef09e060802a3712ac003408612d100006c8044080283100071c80520800b1500aba88008027e48002a080b1f10001ac814808000e30883ec834823625c0014080b24000c02041c00823e8830001401c5c800ee080013d08c49c80140800da307574c800a,
  0x85a00d000030807e08004cf0ee2fc803038a30c00120806f3d000a50802a0d9af400121887d8000c080078d145ec0800225e6040058080592102f7b4804208006790dd26880369e0064001408007d301351c804208232070000d080365267d4000608008510b3de88034080001f17589080c20809ce3001fb48010065b44000e080031304a350802e024dec00f0080132d002bd4803c025c7400fe3209e0001e1b2bfc0036081afe9000a888016074b44002ac8362801022b4ae402fa080011b060000816eca6ddc02221c0320001208008cb00fb3480020821b1700008880060eb4ec00960fa280000c03a978002408002a5010120803c16e9980048083066b0001b8801808006172fde9880060803fdd03cc1c804e080013311cb408018082c8750000b080060825e410002a48024b1e8dc00060800191115b70802803f2a0005408001eb00c6d88090,
  0x8038990006a0804c045978002a9a93a400861c5da800dc08967af000090804a064bec005e0830551000060813408a1d8002a242134002825c6a400260800745323048802207715401b624d7e805b236ba3c00080a786c001602e248001402a670002a09d28c0012080024b08009eb006ce900300807b5f009b388016080d157000f3c8012088cc930000a880a4081188d0045e0807e085ff6300004c802e08002cf0054a8801a06674c003a0801a17001ce0806608008f9004efc800c7648ec00200804c210005ec804c11bd7c0008080cd97002ec4800c5746e4002a0a68fd900000880a002e1e8005004db880124080008b151ec080502a0460005e08001c908002e7039c85011c08cd04004c0800a1f07833c803e080006d080023b07dbb905940808a190002b080de080003508001670b55f540540806949019364800408004c1b53d34800c080094d0ba66c8020a372f4002e,
  0x801ad500264c802a03289800503b0c180028080042501006880080800cf72ddb68807808013f904964880e20801a870405fc800e036ba80034080013700de3080140800dff0e32d88016097c91d00000c80200800c254ceca4809c4a16a402e80803c010168c48042182810001e50efc40016080d4dd0048788024a68c00003e082244b00080c80820800f5b124080807208000b302df8480260554f00064b5e5880056034ff4001e080057700362080d2080314300a21480be26718000de5bd75402103c8f1c0006080037769f9188078080040f0456d88074080e25700014080664974bc00ee08001b108004070244c9026603186401b608000a72988e0807e02edcc00040802b55000abc803e0809985005b60800604081c00400803079000c3c806e1658a8000408011f50f975080b60810be5002d64808e08008332e8d38800c0f1e9000385c67a00070080065b26cd008050,
  0x1c79c400320baa180096080059500931c802a0915b49000038806008008ad0039c88024080395b01d8c0802e08018fd1082f4804a01b890001840ece0016e0878f0100002c8010074ff4001e080038b02fb98800c080035908005a70057f100120867a6f00003c82060800581005c2083f61eee9c00a0c5bcbc004402d49c001e08002ef0126b0801c4fd68800248a02700018080880005a03981c003cc70f2c007a080279d0055a0807008234f50001808044080157d016b98800a081888d002724802a080077931e6f0801a080037100662c800c081d5270006f4800433e6dc004a02bad8004c8051d0003c080026908004cd0062290006080487901c8cc80360800de72cc52080320da26c01860802291017210809a84102c000c06e6f4004804ba5c017412291c005a0802cff00c618832008080ab001f8880b201cbb4003808016330015c4805a08361930003b0800a,
  0x54f7801d40810f69003930800e080eeab00142c802202b950002008000530601d0800c1011c800100804c61030858802a0ca1ac00129b7f0000726d0fa40044080041b28f06480180810ac00422000005387a60803a08012b905ecbc80020800119144e98802a0803c1706412480467c3fc8011a0802911057e94815c080023b1010648170080068505977c803405f6c400c60800b11817d88804a021334015c21b1f401d4080033da99cdc804e08006cd002158814a0b15d400162839080050082132b000758800c080038b023540800a40fd7c00420439380024080029383d5a080d2080664100d6448030080008308000b552e27d40320689380058699ee80054080006b08008ef02ade1001a08004d506483483469a0b6002a20deeec0088080120d12e574800608001af08003f5012301006c3b4fa800260f28dc006c09e07400044e3024009e0800e4b00c940800a,
  0x63d84009a09fccd3000018801a01e934004e194648001c0800fad01de20802add3bec003008001d303a7dc805078efec001c08001330fb064801a2582200010040ec0000e711f1400282678c4007808001f74c38b480300800a9700237c801e083455b0006d880140c98e000280808047000210806269debc000a86ff88002c0801723020c208012080146f001664806408002090087e480f20efe90034808010690914c0800402d678001809cfec700001880a808008152ea5688020066b0800c408006df011cd0800e2b942400280801bef00d71c8006080123100be3880842d573001700800e710019d081a801df400006412e8400020801ad5012c50801c0862adf000048800e04e0ec001c08005a7005f648098047bb40010080866300036c800e080539f00c608801e0824cc0052060708006815b31800d82068a802b0,
  0xc47df0000e09d9b4011215ab90002a03f9b4003c37e1d4006e0f6bc8005a1db32400900800503c07004804c080037703f8c4800e08016930063a080b8080310032602322403ae03f72800480822a1b000098800a08038e3000e1c803c0817aeb000b4c8006080089b00402080240800167016578800e08a2a40048095fec00040450540062085b9c1000220813ece94ec0004154e0c00724225f800540882f8d000030803270dca400300821d7900026c80284242e4001e080035b011d00802a0593c4001e0800a6fcd101080980c194000040800989006ca8807e04964400240809cd9002cc48032aa569000c608034190146748016020328005a05b824002004f1d4001008002518c18948024604c8c00240800ce58a23ac80300800e1d7ae26c8302080f0d30002b0844e147ef4000c33792c0020,
  0x8059990026d482920806ae70005e8813203a28400140800119080055702b36d0018080112722657480180811b370004dc80c61720a00076080d82b0003e480b40e3c1c002c0801273043ad4801608030bf001cf880321493b40012122200001c087528001e08016b5028a64804a08985801bc0800025064580812408006c502041882d202a6a401980f6e3c012408191ff0003cc806c0e97b4003e08418cd00045880160801c190123b48042080cca70054d880149ab410001e0808c7b00058c80180800aed003e7480180800fd349d7a4806403f7ec001e08008413d0bf0802a080021d03c654802c0210040012080acab000f80804609990c007a0800d0f001a00800a1a7f9c007208028f700c978822208002a108bcd4816203ae0000680804f9100095080b2080007102349c8066080018d86eb0080c808000e5080028101fb11008a08117310000dc801c10b1bc00b001ea2400e4081d1310006d48016,
  0x21a440032a01bc000fa08008cb004ee482940f399c007e0800c6d26a0d8801a44fa5c00526ea8d0004408004eb0039f880ea08130270027d48024080094f1458ac8018080518901441480189c970c00660800241071c00800c265a080048080555b000ab8802e080109d00524480d2080015d0800359031309003023bb480020080004f080015b754ce9003c0809b1700ab4080b40827c9b0006b8806608016eb005074815608004c718982080d008492010000c0802a08060cd02a12c80a40804409003fbc803408098050003848012080008b080009d06a27900c808256ff0000988024ab4ac0032e0800dab0180fc81640800cb30865dc80b4098eac0024097f233000014805233c97800ba050b5c002a50208000360800e5932d4ec800e2cc31800164fdd3c001e08008296ef91080200806dc300277080b43abb980034080093500858081b20801fbb03463c8124083c1390000b480a208002f9043bf08114152e9800b6,
  0xcfe8740014081a3b1000334801c080d4950002dc807e080055701012880b008069f7020878851c02cc8000de0873241000064801208009fd00ae20806608010b100b054800a0801b9100b7c0802a303ef400140433f4001608025ab004398800602405400080803b1100119c801024a7c4001a01b8c8003c0800e170016308070096930003820516000400873bd90000608012113a3c006c8a43ec006020523c0086080078dde01b880ea08273290001dc811e08005110229f8803c0e6c70009208012b510291480640804f3f00144c81fa0800cf710ecd0813017f37001f2191634003c08006c54d517c80427aa2d00024801a080030080028700b3e8802008010a5009fe880100800bb700f7f8806632817c001a0829155000808801821d0280060080021d073b98805a34dd2c0042afa2c000728ae4ac0042080040f017eb8809001cac8000a,
  0x8215530014e880440800d3f00f50080c617362c0096485978029e29a9cc003e06fef0000407a3b800062cdbac006808007db3cda44801018699c002008036d10583948100080007f08001c107755d4072080095539c82880f8081604f0000c88028b0704800260acfb40016080001158d310802c71403800420803d1f037604803c079f04000c867f5c00120280a0000c0bacb8002447fec0000a080026b00cb04800c080080f0d46348068081bfa10002ec80a80800f6b04a65c844e080016f080036d00e1a900ae080fe6900041480480821f400e00802e57004dfc80e20804c670028c8800c080223900093080202c61100042080150501de84800c08000f101708c80780804e1900316c80665f6a88005e080267b0009e4802a08060ad001c9880ae080bdef005d9c804e080455300b730807408014b70046e880ac081ccc7000690802a9916ec004408893c017a080405d0003a08016,
  0x80e66f0010b8803c08000b3080081501fb81000c0808d37009e78818c0696700004098b96b00001880140804bd9000860809c6280d800360803d3700b60c801c05076c0188539f2c007e0ed0680064080031d08841080741c73f8000a20e0140038081c919001784802208000e903bac0801a08082cf00044c805408040eb00692c811408089cf0082b48028026e4400dac0f668017e0802173001644801208000c108002a105a46902180829b070006f8800a0824f5300101481640800425066cc4807cb8937400fe05456800fa341ba4021e08200950014c8801e0991a2b000014800c080010f21cddc801208009f52a0c10801c080034707a0e8807807ae38000c0801d3f00537080a808000711953608018194eb000120800cb5096fb48002080aa35000f98803c0806c8300035080ac5fc08800440804d650003b0801e0252340006080107b022ce881420801e13086de4837a08013070351b0800408011f501aa488030,
  0x8032f905b270801808004c10035008004347298003c080215b00f18080140804fdb005db880220801c3d026b5c81b844a88c021408002dd0800445007c450030021b94013e3a9620002001d120004e080137b0046b48016080251903aba8810e080013d04f0a4806e0302e0009688ca3c0030080060d010874803403f774005c8b10e400060800685056f688004ab76e0004a08116ab0026cc802466df6c01ae08076df002928810e0800a319dc92c82ba052a7800460809073006ec4801a080030100e788800ad6245c007a080042707b6b08028080023908006b90069010072083b7bf0003e48162046d88001a0c5354004208004190038e080040802a830005b8804496ae70001206895c0012063c080054080021d01c360802a981254004e066a10003403f73800920826033000064821a027e1000d23dfd040132148758003008000610800359073db90008,
  0x9eed59000008803a765a7402004e51ac0012039520003a052d64002c26422c011e080038f007f08819e08015b50013a4813404c64c031e0d0408004e491dac007cb7bf3400380801e890028e4802208031210037b0800277f28400760e5bc0001408100610004b8802a670f9c000a080011900d350801e081a2450002c480800842efb00028c804c4eaecc000601a0d0001804dca00002100000d08000677495b500fc1f49a4001204e98001ec0800ae52bc588815a080ab0500072c844608030b9000e788052b7b544007808034450579e4803813e6740054aded5400105a738c0066080035508004e1005131000c0800071352218803622e2ac005608119050000e080826341f4000608002ef0800305011491001408017d50240b880540214400054054238001008086f5001218809c0800e7505d0c080860ee2bc0022046ad00020,
  0x802b9900c55083ba03f794011a080843b00296883d2210cbc001609ea48003c6f68a0000c08053230027a88044080457f016580800a0800db7002b5c80201cfd4400b20800455256728800e080281305b3dc806a0823ab3000348800e08001c1007ec4800409312c001854d05c002a01e990002c7391f8002e01f17c004e08027170128a0803e08016c3001a748004080004708008f90347dd001e08053fb000360801e01fc440048a47324004408080c9000fa4805408000e504376c818c04b2fc00961887e002760a3e7c048c029854000a0800c41241a8880020800a61007f34800419c7f400560879b910001108004080040700fa98807212647400482832fc00120554d0006c08002652dbec8800e0800dcd08d7f4802808052e50031bc805402502c00140a8d94004c080b587001d04801208001fd0e4360800c01db9800bc0a3550000c,
  0xaced404d4086d94005e080351700c4088008080f421002f1880104f59a8000e081e053000194801c08376ed000474800e14e10800240803afd001bd0801c081d8eb000798804263b88c007e08003d108003e5009d0900722df5f4002408000b3275f4c803c8cb4dc0026080fa970003588006046664003a676c98000c080260b003270801e1be4e4001808000bf08002ab098f35001808000a30486e48062080019100ccb080b8379b6001b80849ced0000b081b60876aa500009480b23638a0005c178198004688bffc0020080121f045274833a08136f900124880d2149c7c00080810e47000314801008021350b8c14804408015d7090a1c80640803c6b001d3480120ebaa0002c080dc270012f88028025128000808529570001488028080207d0014e880260804d41001a2c801c086a9010000e480421105b0001a0b5414000a064fc80026080524500390480be08000fb08001910184810038,
  0xac774001608000c708006f1025e61002608024d7001504801e08739fd000028802a0800dbd0096bc808262cd0000320804d29004064801609f7b0001821fb40003c08000830547f8801a080012505190480420801e3d16b6b0804808004cd13eb80801c08002d70f859880260344fc004013496400600804f750053c4811c08003130807d4815c4a8b5c0016056460059401f6f8004808005ad0c25f880486376c8006e0837a950005cc80120821019000238800a03f2f400300800191091a64808c02fd8c00b2080015b080061701c309001a0272d4002e052f0800181a839800680801f1b0042c8800a0800fbb001b24801e0801a2300a30880020802ff9020594801c7afdfc0018d1b47c0020020a0400300801b59046d6c80245c7e6c000abb3c200002169f540034080158f00bab4805a72e100005c3376a8001e08090b90004fc801016560c0338,
  0x800011717618804408000ad0160c08010082ab9b00006080324cc7e400c628a930002a1bb0bc001808601a500007c809a2217d8008a02baac01520a39400160080986b00348081ee60dd5400060800b2d00368883dc08001e706c060811a10e7bc00140801a510d2eec8036083398000408b5f0002a08017f505f76c805421b36400381ac2b4001c081bf230000fc8002080031d7987188012b1c10c0004ac9e9c001e080022d0d7700805a4fa3ac002412699c001a0804739002330805401f70800d603204c008c46771c007013ea14006008002f504ffec80f209b50fb000020815008014750956c081e40802ff50012788020087f093000038804208005ab00e164803a0800b1b0ecac080140aa75f50000088010d1374800360803167000a4480960806dc100e9a080140801f7b000728844e08029690de594802a0801ce1003d9880964b084c0008,
  0x556b0007808004ff00cf6080c80914bc900001082a0031c700144328a1803d8080017f08001af0361d90010080df370071b8805c08072d9001400800c080a2070065d88010189bb8000c13ecf00008080dfa30030e080102caa80006e080155f00f22c801001f11c00ae09a312900001880300802351006fd8801a2afca4001e0800649959c688022ca33bc000c087864300002480240805c2f00567c805402ffdc005a0800a6101db68803622431c001a233f68003a1f6df4003cb08c14007e0800b6504563080d42954780094080052901650080d203783c073a0b0a8d300000880042320e0002a080374f003c6c803008001b732079c8002080345503dac8801e43139c00540300bc002a05203000520800f0d00fa5c800c11964c000e065f4800220800edb021204802408150e3000144801a080075737c11880240844d850001908048080007f1a1380801c,
  0x84ef35000080819e09c88400125bafe0005208079af00735c8032080090523c7f8805a080050b00eb4c8048080bacb003314802e085a53f00016880140239b000580804b0b00666080965ea964000208000a3080011b023a5100640800a810093a880140803cdd037280801609bebc001208011c307797080ea0803f6703aeb48014080c011000344800a080253d0ee260800eb8ffe40088099113700000c803608001d346c24881dc080a17d00061084ae2a045c013443795c001e17b510001c0803f8b03fb58802a0599ac00200805c4d00edd480b208007bb0088e0800c0817c63000228800c910b30004408000b36095f8804632eb6c00441034d400665efc880070038b38008c080010d02b0f080a83d5d40001601fc74003c080099b0102e48006b5d9700026080addb00019480cc1b92b40012bc7f2800480d75b800b207c434005408013670ee38c804e,
  0x80254b04e030806e08102ad0015ec801e02e2b8000a108cfc00740804b070007fc807e0816ef500046080346a5eb8012816d818007c0353100008084b1b10000a0800c0832e49000178801e063bd4002a019ec80030039808006c08000c50800209014501003c0336580064043bc000328c6edc00b4089620500010480cc08023f9000bd48006080068337d11082980800c6146146080380497f0022619c4f4023cbae92c00ba038938000a0813c87000d4480b4071ed4007a14c698007c0265b0004e080028101ef8480020237700018080061f615dc080220801727000b4c8048364374000e087da4d0001108018080c9e3004de0804808003e500be70801e083af8700005c8076080c8b7000d3880480804faf0003188024b86230006eacb1c400520577500050080d3870013f0801008003fd0091b08278080751f0019a080fa100001354bab482f6,
  0x80f9a300327c8006242f70000e0c7df6d000004803a0807741004080802a429b4c0024025314003608003354baff88008061fb800a80800d210ddb588522080ca09000ed480ba08008290021208004080467b02b8a88012080652f00732c809808425c30003f4801c0e80a400388ec4740036150490001008000b5025830c01a080074529afac80d608011fb0011108006094c2df00000c80d23876c00032097ab4008201bdf8003613db440048081228d00012c801e2d32a00014080015108002d7048ff900123a20ac009c2494b4004c080022304e00c8002080013d01f580808e01e15c0012080041b038640801e0800cc718102c80925e8d6005380800593045030815208004ff095c44801c15857400540808423014f1c8012080002908004191e8cb9000808001192608b8805a2d3aac00821f9500001217a3fc00140806371003734800472c4a400203e9aac005e,
  0x69ef80034080007108001cd38c3110014033bc8002e0800f67008124802608001c1080059300fe21003608004bd0110cc805808004a3083c348002021580005808026c3000a508078080002b0b2020804804ebd00170091cd001c60804043013b2481702a172c003489d234002c08522a7000214802a72d5d00084024cf800460bcea400b0b3ffcc002e4a6b200380824ba0001cbb4c58005a2c01540020080366d05e18c800a01ed20002a0847d400ba08012b3004cc8801a080a1a50002a4803006884c00c40830a2b0004a4823c08001f308002e7013b65005e083279d0003a8804e080045504692c805003b564004614ad800120c2c7c000d2080155f2d560480020800c31446eb8801008287e10000a880740801f4900b170801833ad2001500db14001aa080017f080081500aab5001c089bbc00e60800a6103eb78805a08007f704eff4800c0801c2701732c8040,
  0x13ee48006a08051a700092483c0081937b0001a482820800907006c00816e798fb4000e03e858004631ce9c001408682f700002c801208007b515f950801804300000960802cdb006164800408084af00db3c8038075b74002208005d527c588802c1000017385240801008000e30163e0803208092c30026548066080011926e7b0803c110828002809b5c80026080042503913c800444987400f2080d43b00353080220802c9300060c8038279f440072380b2800a6080060d00324c80900808d0d001674807a6baf0801380342e8000a3f93240008080097101500480840bbdec008e080044f65b2c0813a080281f03ac9c81da041498000c0862f7d000080823a0668a4007267b1180106080787701458c802a5328d8002a080cf6100075c804e0800bcb0075d8800601da6c00ba08059f5003678809008e01a300001883800317d8002401a810000c,
  0xb9f66d00000480160800b2d57643880262067ec00300800e9500cdb4802808086c5000b7c804a2f702800060800029059114808208009890131288054568710006008073c900fa5080b60898cdb0000a481c0044c6400720804c0d002ca0815008001750ac4408030080540d0004e0805a099bc8b00000c802c42f36400060337a80040080006508002691c9db9007e08053e90010bc808c575dc4002208021dd0016b0830c025fc8006035c2380096080167500b04c800201d6c8000c08001a30218b080240804337006b4880d2b48be4020e14731800320511c4003cbcd38c004e19c630015c765cc8004078283800300806dcd004098800867b7b800160800409012f5480980808939001eac803c0833c8300045480281210bc00500550f4001e0fe6f8004e135cbc003a0809ca300e71880360818697000c548068b302dc0034a180ec000e,
  0x80183b221db4801a08000bf080077301bda10028054c90002008bc44700007080340804adb0008b8801e05a204001e18a530004208083d500648c802c08000e304fb7c80a00802a1307bfb4810a08009eb021d40800a08000e5011f1c802a08146a10001f8800602fba400240a51bc0036a807680056081284d00013480d628c5c000b606c8cc02d47164e400e008544ab0000c480b83f26ac00320411880102081596700026c808208019990204908018081fb3d0008a08072576a14001a08028d500242880780a7aff7000008801e080416500d88c80580997cd100000c8008c9b38c01620815f9b002a3880a0080009d48bc588006084ab6d0000b480321bd25800840800ddb011b6080c435cd1800ba08001a5037be4833cc5c85c01a00801ff30911ec82044b493c003602f6f80018038db8000a080a321000d14800c03b0ac00500817aef000f94806a0482880002,
  0x1697cc00a66e12700048080002f24b0a0806c080004903586880c808000c110713880460800c83222fcc81f4082139d00008c8004080428900e7e48026210e9000700801b9d05d990807e3c7404004a0f49400018080008b080010754ebd100180394a0002e10000e9116ed480600804297000a4480aa083a24f00007080605c323000580800185016e0082341947d8014a080026504020c80060800a850068b8807498f930001e080065b013fcc81c634e5e8014008004bd0a542880a2080008b02eb1c8004833fac00120801c810846a880600616c8002c08001eb015640808a0f0014003408001851365cc80b4080043f38b6748002ddad78007e08013eb01381c801c08007eb1465d4800e0807195004e28801e081b15b00158c805a083765b00053880423f5dd401860808cad003448824026f33800044020000084080011b08004d5019849001408001250a5230800aaf83cc003601c5f0001e,
  0x40950c004e080393d000918800e02cdac0030080444b04270c806c080013909d934803c0771f400280a3c40d00000c803608010a30cfc908362080016700dcc4808e08001fd01d1f0802008141ad000b30804855a2a000040816127000228809604818c00e63a942000220800e711366ec81680800295052e9c808008536c500026c81a8381d2c0060080f83500099c800208016db169078805a01bed4003c36de8c008a08000fb037b68801223f704003408126f70001a4803c0800d0f0023dc800e0818e9b0003c880d83bc2e800220800b9b00573c8036080341900bc58807a08014e309d5bc803c0801d35003854832408125a1003524826202bf8000180800c6d00a8f0802a040a4c001818ff3c00080801567002434800a34dec800140802a55009b808012080025905be64805e0802113036ae0812208005d116f07c80ba06b008000a080025f00c51c803c085490500021c807208002690074e8815e,
  0x4bdc00004424998002408003474254f0802c08015c5002ac8806a3847bc001210b660002408015673266e8804e028b6c006602f6d000120ee11c00e417e38c01740805eb7000ef48276080728f0023d0800202508400062f81e0001633e934003e080cff10003288006082f40d00035c801e080010f02a710801c396f78004202c63400441b5e3c002e0800737003e7080860800abd01752480b440a0fc009c080c99700030481440800e4b35262483901772a400048b6b9c0006037c38000612483c000e305b00000a0803bad030c9c80a4ac5be4007801b95c00421f4bf000c40800907032a7881a668508400f608048b900a43080040832d670000a8803c080028307b150800c0800223080038b02aa69004208000bf05867480b4db3bac0030080009502c8d48090106bb40020034afc01360705c00006,
  0x816e9b001d308040080832100b0d0808a08006ad908ea4800206e788000625345c0006079b20002e03ab9c009010cc5c008608142a900092880521e3a5c007296e37000f00800599003ab0801a08006f10760ac80dc0807fcd008ebc83ec0411d400064bf460000c080047f0064d8801e93a8ec00a8081dbf300033480942f7edc024e083805300014880405e7958000808005bf0318f880700802a5f000dc8800603afec005a0b47c8002a08083b90005dc80b4080009d08000b31f6ecd0012473dd8002c080b45b00017080b47d25e8003c22eb9000280803c17000720803869c8300024080032b03b888808808000c10ec92880967b375c023012b27c013e0495100004239c880008026818007203d654002e0801619001518802c06e360005e23349c00ce08008f501ac38803c05b15001f8080003b084f2081b0,
  0x34135800680805035000d28800608005273f13548054055e64010e0f2fd8000c08003ad00995080040263e800200803067000b1880340806f0d01bd808008080020931bb90800a0a7ea4006e08004e135f48080b808012970056d0802408006fd07375880660b163c005637da1000f4080353b0009188014080042d602b40801002eda000ea080799100186c800c4149b400140800859002504802e0800a994146f0801208005f300c72c80de344310004e0687b4005a0803533072a8080c20801e4f00542c821c79cacc001c08002c5058584806c080009d01973480c0080006d10dd6c805a08009a9053e808032080004f03113c807608bc63500003080c80612a0000a0808c7b0023f4807824a53c002a081e3d7000258802039a2e8000603eaf40052080009d01b288804e020ebc003c0a37b0300000c806e2856f8000a080e6d500054c805abc592000ea08024df002b1481be,
  0x7eb1b40078d72074002c01f1b4000c2e5814000a080092523dff080060827fe3000294802a037110003e0861c57000044809c08107d1000ba4801808cc431000074801008006cd0327e480260800a8103eba0809a4d9eec00b62ece400208d916d0001a080082910ebcc801e170d40033401d8f801624d8fd4007e08003ad045858805ad33704000803362c000608015d7108fe880360ff574000615d030001228360c0084187c3c00a608013c3197f5880c68cad7400980804799001004804e08003a10056808004080ca930031f8806e352c7c0006080121d0ed1d08018080118311fe6080460234840032078b500006084e9d900022480280b097c00360473280740dd41880006080b5df00029c802e080366b07fbc080200847d050000808006b9554c000c0adb4c002208478e50003788008080028dcdb4e88010,
  0x288a0002e08001c9099aa4802c03c2ec006409de84900000c804806f054003e084fb8003a086dc750001a4804808021590c609c8026080156b002fa8802a1c44dc00ba083beab00008080cc080f58300024884bc08236e1000470831e0815d450003a4800a7b2e20001a17989c006408008c37141748036080049d059bf8800839d2f8001cdb56d000184ee64000423823440066031dd0006e080035b0048bc80040800e9b012dd4807809d77c00060800c4105bb3080180804c79006660807408eaa6d0000288018080079f0b0f488046024c540006030b100008080006708000830709a1003408095050080e8801e694fec001e0800ce3050640800e1909b40028021c840074026714007c080016727cf3c803004c92c00ec08000a701b40c823e0800c3102d5408474c57e58009e08322af0003d4804601df10003e080201100608c80420800a9f0046308046,
  0x3a04a00014dac638003a707d24017c040e7400f608003d1516b608004080a22f00a6988080029428018408001a5081030810e024c24033808015bb0096ec8070081bf3d000114801471143c0018090499300003480521f62d8001e0801b9d084ef480122e9308004a08029830006ac800c0a3d74009c652da400360804511004288801008029d701d538810e080006d08000830285b500c6425fd0003e3608440028080490300eb8c8180100011b00cbf480740c6a84000c080997d006d3480b2128f4000807a1a400040489b4000a20803bd10014f4829c076db4017e52eb2801be08006d305cfbc8016152ee0004e30cec4005c0320ec006a0806157019698803208069e500349c802e0801e4f007938800802568800ba10c99c0028133adc007a0808fab00e830800a080025f00d1c4803c7f95cc00500464240012,
  0x8003010272f4803c03edb4000c13f854006e0800c610223e8803a0e8314001208013bb01c1408090aeb9a0002408033d3000738801408006d30dd7b08046a9002c003c0e481c00cc020334000c0eba040072081972f0001c8800208077ad0064dc800a080004708000710f8e81000208001b1032a1c801e080394105084080ba08b4eb3000034802e746d9000120801147017db4803e49ee3001440800d2b1f11c8800c0806a3d0220108030176d700004085528b0002b880a2080023347aa7480540800ec300453c80060809b27002af0809008005cf002e5084aa080019900969c81460a711001c207930c00420813f2700038880041000059479f408098485b70000a0e48f400a8d79454000c01bd14004a06268000240800883332e5880040803cdf02775080380800b8d0977c0801c076008001419fb20002e08013f90029648038093fed1000014803c09991c005e,
  0xb325400be6f4b1803f60800d2100375c80a866ad7c010e029460025e083db59000054806e198068006605738c000a08000130ff7f88008025b6800400411780020081888d00045880308f3fc8006c08000618656a0800c080031313d85881ae11de64000c1b456c0062837650000c05319800180a335800061c576c0058355704002a0805f770047e880fec210bc00f60801a6b0b77708024080024b08002d703ad1900be08022ed0cc90c808a08dc5d30000188090137088001a437e4c0084081fbeb00184c80a8086c40f00004c8016080337f0027608020115420000a85b84c0042718938003c08043330018f0806e0806dc300a2d481080802f51037d24807e0c5098003c5d6170001808014b10010c0820a08003b307d4f4840e080010708006a3017ab10016089ec570000e4804e105168000c08007d3040f5080c2095d07300001c8034,
  0x31f3c0070080bfcf000b0480e601a428067c99840000140800bf5025eb8803c122320000c856bf8001624c8ac001e08016070d37a08044144478000630612400840800b7b00e3bc8004080da7d00140480300803b9b010c748032661e98005a366284000c0834e290000bc804c086838900003c80840804ec100122480668832c00008358c30003460feb8001e08007db090abc802c08006a37e3dcc807c080041bd56a5c800826c9ec05168251000114038f98007001f2480018080016100da28802428ed8000320800329b0999c80b8080068302a57c8116080004708002870ce48100107bb3a0001802c2b0001a08122ad000314800a080004308001eb067d29000c5df1b0002608002a5008324804c080921500797480781b813c000608022250026708020080079f00e03080068ad5c400606d640c0022021120006e1c0c340048,
  0xa76160004e08000a70a2a5c82780800d218d000481b611a3b803ee6260f4003808058a9000cbc809a0803bb70014b880360805ec003c368d9c003c16113c004808133790041dc800e02782000100801471004ec0803e0802b69003f94807e080f8050026d88004080062f092dc08032080025101495c8028a839e4000c80081400543f7134000e080327b0101b0802e08014e702d5f480180802dd306c8c480140801bf70b375c80a24847d800b80801c090013f8802c08d2f00060b790700126080136d1319fc81ce0a65e8300000883420801b4110ee14816c080134900e5bc80d40808ec70006c4800609daa8000a08022a30bdccc801208004b1006c00800609bd9c009c0800223045bdc800208016bd02a3b880340ca2f0001808af85f000060800c71e0f80198080094f009348801a08003fb03e8548088080040704c644806208002c508f9508066294ab4002252ac40000e,
  0x621824001208273c70001d080d008359dd0004b082d008001012436f082d8097ca000062a467c005e0801b830dc098805c0800191671ba080ac05f6e8021e0be45c007808002e301906c803a155c5800081f5298004e02107c002806d6ec000c0803e5700c33c803e449188001608bc63b0000548036080019908001c90f354100020af94c002a08007eb003b4880420a540c002e0800fef01c6c88056080abf500196480ac0adcf4009e0d2208012ab6783403b0080337300857c814208000ef52401080140804b31000458802e021ad400c0b49f6c009c080108701149c800c0802abb00074480bc080e1fd00289c80160800853039558805a0800409021ffc80260507c8000a119274002c8a0fa4004e02f990004608028c001402b99400466216f0002c08006d31d8138801283a13400241fda14000608ff800010,
  0xb7ed4001e019f60001256a17c001c0800097dd4744801e0801d89010608800808000df1e5c48802e02877c008c3d9bbc003a082e807000330806e64c47400424b6d300078ad9900002a08149270005b480040811f390002c480860800d85022198804008c36bf00001880de08001510800287016825003808083410008fc80301a9414044e080002f180150818e0ac6f4004c03704400260804b070064708016965b5c0036080025f017b0880ba4af4240050081929b0002ec8030081eb7500010c802408015250c0d4c8004058554007e0807507004278802005e628006c08021e5005f80807e0842f2f00005c802e0801933236b0880320210d4000c080049300895c802e01dcd000504e7f10001e08054b30005248006788858008262933400620800139059e608042897b540028044db400180800dc907cf4480140808acb000454804608130ff000558807a,
  0x1195fc001008047510136a4807481066400280806cc700765c80aa0800ad9001658803608954c00b4055e8c0204025b3400b202ed58003e08001150800191067805005207ac2800060800577c5985c800602f5e00056080006173d53480360e85c8001c08007518e31d080380471e0007808002933ac1f0847495d5480040a29eb8001a0805a6700f7c4800a0808b9301164081465a658c0022055830000e08377a1000784801206cf7000042e7dd800148ace0000580e7690003008011a50f0ff0804e1c962c001808005090082748078083d8610000cc80067284d8003c08002e355a010803805ca4001080817711000fd0804c05866800c6080cab500045c805001e68c004809c92c011208054530251588536089590500010c80e808018ad0095048050080676f001534804c08003cb0c240c8012170e20013203297c0050,
  0x801a3500eb74800c0804b6d02225480f0080219700693c800c090a44000208120e900071080b208105050004a4808a0801085006e28802c085a0a3000040832a0821c61001384816e08004c7005d7080229e6a0c0044080024108002dd008a4d000c79a13400460801d41003c608006040074005a067b60000c082e015000108803e43c83400400809ff500ef64802404f8b4000608066cd002058800208c39530000a4804e4f5f38028e08003f5004a6c81860a7dd0001c08001b72ae3b880060802e190006848066080118d04056080120801cf30ac734800e0801633005f60802e080144500ce3480a2080586d03174080121156a40042082dde50000d8800608000b51fd0c4801808000ad21da1c801808e19a900006c803e08006075a1bd080529d9a94006603a2c0017a13869c01f208003f5031308805c0806300012080004f08b09c8054023fec000a08044fb00687080188f9be0000c080729b0024188062,
  0xd08f64003a169020006e11513c009605759800100801025001bd8805c080013305f780803c08007b50288988072081b5e70000ec800408025b105918480420806869000d0880ec080660701e14080460800e6b0032dc8140474064008e08168e30022c88038089d42300003880a0080013308001390479b9007e0800373005034811c8805ec01260800f31005a6880820812f8300135c802608031450004d880b8080561501ebe880620958b4011808004cd03fd5c800602a31800c0080042d3f7c088036020a240032066db80004080d2e9001170801e080268103b304807408004c101f214808808009a905d80481ac02255c0156080059306510880400804d0f0008b880360804d2900041480980811cf5000104806408016070dc08c803008055fd001764803e0809f37002d288052d1f0940236083b3f9000068819e080049d13b4b480840802db3001d0c8054035e0c002e04e000003c080b5bb0050b8801a52d9ec0058,
  0x80dc850002c0800a0800f31005574806c080030103f03c800c14c64c0012119a78008cab4100003a07739400080b2ec40082080085901a9e880540803e29010530806003ab900098080064d002da0801c079818001e085ff770002348048020b5c0012089f797000018806e01e5d4005442d564024c080f94f00058c800a08014cb000e88803018cf78004808005b301d4488030084760b00019880689869d80052080042701608c809001d8ec00420800fbb00b46083200d102000a673e90c01ac08009f501b3bc80466589b000020800c3103d0f48066063e600024042c3800101da1f80024080017b08002810816f100140809d970052a8801208002d7030de480480837e41000064801c0df4c4000608a3579000030803011c490004e08078d900029480200800d8500c0d4811e080ef95000918806008001d3007b18815297e0c40196173448001a,
  0x800137c932408032456d0c0016d86e100024b60448007a6ea8d4008e497b38002408058970005d0801e0801079048c84801e1c546800f6080290301a7cc80920aee98002a033b0c004808160730002fc8054407ecc005455ebd400065751f80018627868004c080051b7eb40080021b6034006c06d7e400100801fbb00315c807e08024b5024798803e08019970014248048093c2c006a0816a1b000348840e080039708606481143edd2c015208077e1009bc08006084278100004c80040d2804003008000c7258384802608131e30033808036092a8c002e0801e4d007038805001ead8000a0800ce50900fc80540817ed90002c480502a229c00a81a5b94003a08014b70f361880de3493ec00265c7b90002a66f92c024608141f5001330802408e028011ebb20cc006e0803bb9004550836008049df00085080d8,
  0x8016ed23eaa48010084113500009c807e2e88880078080038b006738803c13eff00032920a4c001008025d903ee2c801408008235fbb94801e080afd50002f880460672b4006e01ac2000301000013636e0080340816949001e7880121f3bfc000208b56c7000050807604cfbc04280800239061c3c81f2064af0008a089aa40022080088300e8c88074081228d000710802e3c47ac002408004930826a480369f5700001e60d41c004408085db005f6c81ce7a7860001c0800a31003fd8807e0801c3300126c800c080006b4fd1fc801e1b7c68002676ce7c001e0800b7b026950802a080149f0031c4800c0881e5d00005c8028128a6c0024080503f024a748002080017508004bd015519002212f39c001202d2a0001eaea3a4021e08d7c15000038847e080002911591480500d6cb4003c5b25e40010195b7c0002d512700046080061708009f500255d0012,
  0x8048f700153c802401d10c000e93752000b40802717000cc8801605a57c004a08fac75000058809c0800eed037b8080a8104450000a0802a1300098481d43b76e404a4c5d98402ae11a730000a308e5c001823fd24006808004cd2192d4801608008236b34908030048570000c08232010001f8802c08623b9000040801608150730024548012080046300ce10802028d6b0005a080b6630075bc8018080299b00286c801214c5d8001e0cab4400160f33c0001a08009c72c027c8036587c2000822086140036080002b0570f08068402020002e3076bc008402a51c008608001fd2cfef0801015e9100008083a07b000040801608001d355cfbc80140497b4005a0d0318043008171b900010880500801af300b6c88016080055d0361ec8044080033d00ab1c810c03537c023c76837c0136100001da58d48809808242cb0000988012,
  0x801eef0015fc804a157b58004208084e30001dc802208000953204308038579b000018080094d00ba50803408002c5005988802c296c9000223f369c00060804d81041ac080744c33a800122b17dc002213ca1000980802467012f408076717144000808000c7014c6c80660800065080008b827999006408044d7000ab080440805c0900408880720802d1f00079c8096043f8800040a5510000c0d85b8001208157490020dc808408006a105dad4807a691b9800de01cd8c01c8bf43ac04ec0252c400160470e8004e08134b70001a4801e1643100012126e4c00843b5fec0002147e8000486ebbb00028080026b366ae08030080017f0183c08024278e98001e08001f300a374801e0a2d80001437c9780018041548000a0809c350048fc80120800d1f6c2eb080c80800e2701d560800a093d1400661a7180001e,
  0x91e300012080154303d53c8032080a1870003f8807801a3f800480801c4f001a7880ea422b54008e08029a70008e88030024198000c080063db91ea080120801a2300852c8054057e34002a080011b08004a900d141001808038e300921080b002b690010014a2d000c8080029305df20808e08081c70023ac8020622bec005e5de4a80036083283f00075c806e081d4910004c0835e164c7c007e08011fb1bcc18805a380a54004408018ad00112c803c08003d105e0f48006080312701377880b87528c800020c7b64002a15af000052080625300428480360809073000cf08042080711500ab0c804a08024cd010d08800a1fc7c4004a080af6d002e30801c080033b00df98804a08009eb0076e4802806858c032412c66c001e0804cf103b6d0853c08a7225000088800c0800397622a00801c0800fb5001848800e0780f4001205da480040a2be380006080328d03f2648018,
  0x80017f375b1880f4080013708001cd03c301000e3160f4009c8ab8b40088b90d0c00369f9ff0020608000c1041ecc807e08003590068488022026acc015ec09e1802740801ad513a4c0802c6ac1c8001c0800f950790b0807e080025701a9f480fe1019c80024248410004c104b98001202304c005c033a4c00780813e9100016480580823eeb000534802a216af8001a860bdc000c0801ca312977c8010b5c5b4001486272c003c080a24d00702480ac0801d4b000b7c82de0800cb90085b885ee08075a1005fbc8028080357b022af4800807e55400166340800024486c18004a080052701145c800608012470052b8800430e430000808001f30543808036698d1c00060306380016080010f080023b0994a5009208017ff0012c8805e08e37a300005480420802b6f00a5a8802408001cf080092f0092d1001a08001eb08003590356ed001c080055d09d62c800c11009400ae,
  0x817c6300163480a6080024b007f0881200801b9105ebd882180808c8100ab088040080082323d8e88032cb574400160800305004d58805c0802485022190800c0800ec30b0a588006057b5c00729d1e480018081adf50000b88004080468d02a6f0802407a2f8002a08000bf04b924802008004631699c48088080012508003370126fd004808109c004408002930492a4800408000ad027a2c804e7a7588009e888d9c03a608002510172e0810e4dc904003208019b50012e0806a6bf0040050080268f037804802a080019944ed7880a804ee6800060bddbd300000482e0100003d0b69f48018080d655001f5c8008081363300185c801605649000304d4390006e080152500727c807008023530015e4807e081f0a30007f8800e080386500830c807c42e1e4000e080026b0339588010ac9b78000c080ea710020d080848233c8003e080082300eecc802e08210df0002d08080a735d000160800be902b584806e,
  0x8bd0ad00003c80b60806c670042f8804c0803b9b002160804a023b6c004808001b70129c48030080baaf00030480060800bdd442150802e08bd55d000084804a16b920001e08011d101fe44800c2f1e44004e036d1000a20801b2f00d73c804eb831f0000c088bdd1000028800c167320007008007c900b64080f847a3d0017408016553143388024086ce000220801ee3000d8c81dc080063d588dc4842c082916500005c800604b4c0000a08b9d7d000024802c10cfcc001825855c004c1e5b14000c0822e790001a4800c0804681013be4801e08043bd0181e0802a12dd04002611f20000169f921c000e080021d0273e8801e059f6c0004082fa310009cc801e0800a81008aa880063a85640042080edf7004cc880b4429840008a0802a970a3524800608002bd08002ef00b2e10024d2cc4800ceb3dc4c030008037f10654c48070080605300111c8068bbb85c003c,
  0x8145150004d4800208006f106683880060801565007bd4801612e8e0000808001010301108070020f700026a9af9c001c0800aa9005a84802c080f70900110c80300d8a0400460805a2f003b8881340812c1d001f0081c6c92c7c0002297230000608014cb03a55c80dc080325d00d2b4800e085fc110000d080040801c2700ea78801e1b1a94003c0802b69000abc802a08016eb1e34808002485e4c00160a62f000380801d9f0105e080641cb2b8002a08000c108000e908399500f00800acf009684800c08001fd01b414801e030db0002c06ad7800b4153b30008e080433303348c817a0bd6c0059a0a1dfc003c08b1ac00200823f83000b5c800a08003d105c340801a080208906bfe4802208049030024a8800609f90c002001c94c002a08000c1229e3881360d55dc00860e0d10005a08024af00263c800c7af594006c0535dc002404921c0010,
  0x8101a5001810800a080107b003084801413453400e4857cec001801d3ec031c50f8a4002c0804c7f00070c803a0821de70007088002490a8c0046080062f299e08802050e198000608002d70418fc80dc08054190007448002080232703074082a40801d7102a85880cc1ace20002008042b5005fe08054126b38000408092ad002910800c16918800140806cb30007f080240e157800221f92840014419bc4002468e28c00120801139000d90804c080121f005a488018045168001808007f74337e8800c080ceed000300803c1554a800562602b400a806055c005401d384003c02b204004e6887b0003608000650800133062ce5002408005fb004ed4800408001390178ec8074061fe4002808042dd02f27482164b7bf000c6043df400ce080094f043df883ba090eb4100001c800c08114dd000ddc804c66e52c006c080001d0c3954c018,
  0x13721400321349e000e40801ebb001f48819608002bd07938c803c088722d000024807a3d6300001c080050904e0d8800e713dbc0042033238004230f34c028008024a10eef74808a3d8750005a02922c008c0804d81008194804c08014b10266dc82fc1ea1b40028080ed3d0049a4808a0e50b00026047cbc000c121fc40004080017b00df7480380814be70002bc80300816ef100208c80340390e4000c1af0dc00060817c8f000fd8808608360d100021480820803a87000cd880560801f3900db7c81f81986a4013c021dbc0050038354002e0800251007ab8800e0806d3900a9dc804c0a9a15500000c80d20800ad93a0470800e082dbcb00007481d2082cba3000090815e08084250007348270080a229003acc802208001370227d08024080098910b978801860ead80020050d38001008001bb012b88803e0801273018cdc80280662ac00120801afb05a078808c,
  0xbcfab00024081314d0023c8803004a6d80016080039703a94480360277b0003801d92000046b1198001e0800445589dc480901974b4007e080004f04af408006746a6c00781472c400265413b8001004b138005008023c503413880541a159000884aee00000e0800f0b0196dc801608107c3000e88800c0801fe10739e0803c115ea80186080aa4700062480480800de700186c805001dc9c001808001b10af18c82b6080063d0042308170080142102b39080e808008cb00d6e0811054ef80024c0362980010021fd8003c08007cd375d50804808002c501e3c08018080007f080018d10251100384c3420003a1b506400721e9378001a080d5f50001fc800c718c0c00340819025001344800808011c50c3a64802205214000140800655503a58808208559ff0000848024080048100396c806629b98000800801777224980803c080003b05ccd88022,
  0x68192000220cc384003e0800a856b9da0800a2dccfc007e914d300048080adc3005400806c080748d000bb8802616c34c00040801d75022914803c02d8c4001a080120d3235d8808e6db5dc006808117ef0000ec8028087869b000084800602b3e0003001a58000b402071802b81615380402b886840014080092314afdc805a9dbef800528226b40080080015108002c501787d003002c3d40046080116300c798800608007bbd391dc804a0800a7b003f388004080944f002e508122080017b02cb6c802a08001f3012a288006a97464003001d5cc002808007371ef4a4806616bcf0004aa55b9c000608000133149308022081bc370002648036094260001e08311a10001ec80180800a13002b2c8062080122b1dc81080481b6c2000100804243007ec0803c256038005c080043f032b90837c081e167000228800802e83802100933b8018c,
  0x81b9a7001e90805a08306850004d4800c08007c900a80c801208002a10a0f2080560803c1101374480281cba4400ae61b49800382bd9f8024a080061706525c81268191f8000e0803455012454808433b92c00120802cb700103080a601a13c019e563dd8003e08018d10ace04802a025e5800ca08004cd40a60480540659f40098080201d055a8c80700814ea500294c80320812659000158803c0801393007930806c03eeb8000466f45000120808f2d000bc4800601c9e0003208343790000748016080028d037050805c0800b57003628804e080066553b9ac8076080dd530001b0826604173404fc08002230465fc8020098f25f000014803402265c003e08026dd002b7880940800c95002b80803e08004fd01033c80060800607015ba8803008014a100b288803c080c17b0023e08060080114516c76080540963f8004008004bddca748804e6e07e4006608033c1004cb0802670510c0012,
  0x53c04004e080023b1ac160802c57d8f8008208d6cc004408004bd0d8b84853e0838131000180801e080d0130090b480180800209514ac4801e01c878003208016af0027ac80240801cb51b60a480b20800a85001a888002080013d05cc0c80d60804c0f00559880020845b11000244810c1aeb6c00140ae964002808016eb105534803c0b6b440002080a913002ff8801e05e114001608059b3003360809e080021d0080d4808208167ef0001e0802a228e34004408037f7026c8c801e0800281130718805a33f0a4007c08c888100006c818e02bd80003c01bb38052e0806b270002a480d608023350e5800800c01d0b8004212249c004410cc54002e4c0980002c0801f9d010b28800a08006a1003f5480200806fbb00fba480160809e53000a98800208b14af0000c480041000043478104805401eb4c002a080047f0262e08032080609d00992c824a080016f018ee8805c0d61900010,
  0x8002a50915f88394080f82100045080502d4ed0007c0802b3f011598802c0796a0009c75e278001e3e64040016080001108005c91e2581006c0c319800186d840800080800067080010703635900041678200026adabbc008249b390002a050874008008014d50014cc802a029a28003608791b3000044811e032c400024081eff7000f78813e2a0984001e0d7340007a50c134007808029ab00dbc4835eb4cea0016e32d3e4007ec42348002c025b10009a0800bb741b2e4803e0806b11000340807e080006742f374804808017a5003604801c08005934d1c3c803c080c06d00030c8044a6c43c00360800f5b007eb0801e080cfa900866c807008017d501206c802c0f0b1400360800035080010111e431001c027fd800a4080205f0216708022080002f0e2a9480020801e0100a348805a08000b502ed7480040800859002124803c080134300750c800808002f901141c8154,
  0x22abc00cc0800da3001e34801c080006d02835c8012078d50001eb863a400183d8e94005c08001b700928c80900b94f400dc08006ad0045fc800e08031b1001aa8804e0d0994006618bfb0001e0801c2b04277c800a213d20001205a834000808009ef01b3a480ae080a231000170808a35f0fc004008001750800373028b0d0008080215b00ca8481b6080073700334080ac0801bc503da58809808075bb016348811e0399540078080082700297c80cc0809815000354816208000e9080036d011551002a0811fa500461480f210445800126bbb4c004e080102b0055b880545c3090004e0800a21139ad480780861640070080a79300381c8038080821f00613c80a006863402a8076b1400280800359058eb480140eda54000c0805e2d00026c803c0800ce50187cc805a080276d00d7c8805a0811c0f0004c4800a080009d08001151b53a1000c0805315003ca880080a6a1800f4226a10002c,
  0x4578bc000c0ccb3c002a08195a10006c8807e08003b303ea3480180822d1b0003dc802a0a03580072948524004003b3c4001a08011c3062080803408003f53d2d68800c080003d14bb00c01208000d36a5b94800208009a9004b588024080b3e1004810802a0846c2d00026c8004155afc000e6b80180042080079f1a300c8046225c78003041de88007a2f4e5402e8083ca9900005c80ac1000115427f5c8008080648d006e5c80b8bace04001e080150500b190853008003d73796f08036064b340010080224f07911c80620803ae1035fe0801008022910039008078080098f06fb10800808001f721ec008012618eec00042a3e04003621d4e8000e0c9bd400760800977156c60801e0805273003f0c80084f8f7c002a0800e9b003d4080520803aeb000d1480120874819000168802c0800b6f3f60a0807608016a9001bfc8012080c6eb0013b0800e08004550146ec80e2081c8c10004b08206,
  0xb3f2bc003808009d974a13c800a0800529023c28801e082ad7900006c80328e8838004c08021b300d020800c080144d012b5880320823ab3000f1c800a0805dc1015570800609a8fc000e08000ad02f3d880285bb7c8005a08017e1001314806c3cff3c00026e8718001208000c57e8c2c80780cdab40112b9fc70073808022ed000ea0815608a66090000248008061fcc00060800a85056528800c29ea0000121162cc0022081c1350005b8800602ed04005c080c437000dfc800ccfec6c0006080762d000530800604a48c00640b7fcc002608086d7001490800c080093540112880100800a750016f8802c044900003c080064702ada880040d4b800002459f5c000c080247f000b24808241a2a0005a08068ed00117c802408024fb00d2fc801e08015c10016c88050080db1d0075688220080101f012078843e8e148402547b6544001e08006df1b60888072,
  0x8004e10416c480b052bfdc048c080027708004b10084650010080028108002dd00fbdd000808dbb1700004c804e08004c18cebc8809a07f62c0024d4c9ac002ca2fb740010080025f080038f015e65000c05b8fc004808050e30006848092080010d080015b00d40900040800e870210f0801a08744c000c24f2cc040207a720004c08009f508a5b8803c08013af0283b080184900e0002a07f38c00120800d8501b16880063bcde4004e0226800030080152517fca08032c4241c00340cc054001208053ff001950808008002cf080060d00cbf100ba182c74006408026ad08b0d4808a67266000b405cfb80048080c0130084d880120803a6d000d44801216d82000180803b590077d080360271a4000208001990f28008028520710009808002f9080055700998100340800455c9c018800608005cf00fdd4803008005b30810548042083c0790001c88012081d03b000cb4806208004ff0080c080580870a05000150805a,
  0x3675e4005a2cf56804ee0801369024a6c83a61e7ec00060080046900d500800803edb00012052a6c00547f406c00060c6cc800280805213000348802a23835c006c080f7bb000294800808006cd00d01c8034080273703fad4806208008a537b3e0805a0802395077aac800cb3cd74000c0801147506354806c08166db00051480161525c8003c9ce100006601df640018080b041001a34804a08637c1000070802a0800061080028d027c750012078ec8003a0800fa10b627480daac7570012404981800e0085967100008880a84666e804ce024184000ab064a8000c0802f290083d0806c0800655121b18814c0854f8b00004080220dc3ec0042080f12100013880060800053080007f0499bd004e085d05b00003080203696b0000407b6780024080000d0800139277a4100142155e8002a0372d4000608039ef0020d8802e0e8dc4000e080038f0df6408082,
  0x1430f8005201af04002c08011fb0021448018084403f00034c8072080316109ed5880f0080194904d4f8807808009050422f88412066b7c00ce08008f9031da8803a08004a30095dc801a08003d13548e080127b2d0400160800d8d00309080ce13adbc001208a44230000708126022a6c004208022e108ba80801e22f2d4002e0800907002b0880f0080013308002c509712900a408036e906b840800426da980042080214903b0ac801e083e77300004880540e4e100060080095f0356708018b89260001e428f640012d50c00006c03e1180032226f7c017e08002ef041a7881107e495800e40801241049160806c2600c8002e08010c13199a4804e0800515032c70803008004632148f080181a4180003808025730559108058511b60003c0800a1f086b3880200810f3f000118801821fbf8000a0803be1002e14802408074a7001f2c8068080737f0002cc804608049e10008408012,
  0xcd17c001e08008dd0027d88020066308002e01cbfc00a208004eb00e268849a8728c4006a0a1610005608fe4670000148016082169d00019880d2080023b0b5c8c807a10a960001eb0293c004e0802e3900357880241b93400042082993500070c8024080e7490001548076080acbd003ac880b024ec1800a00e29f800720800517026814802460c6540060080010112f3cc80cc0a1904001a08c6ebf00005080a208001c904565c8046080103f0022e080c63a5174000e082f89d000068801e080073708bb4c807e08000112e3600805e89ba64026c0805beb0220cc82f808006854e123c802c08005a700b59c801808182330000ac8094080009701b3b48288080895100fda4801e0808639000480804808006d9017070800215dbc4001608002590063c0800e0273ec007008009f5049b9c80202b16bc003a0804dcf000a508012080085fa28e5c80b60800cc7055780806603b50c0006,
  0x81d2850000f0803e34153c0024080011918ca3c802e08740a5000150805626de8c001e080dac9001388800c08006bb5570908012080363100d5348066081e5170005208030080094f2644408028080253101d1f0801808d2400056c2d2ec017e0e7678008c08000df0117808012035da4001861568c003630db4000280800251252630807e080280d08e1c48078080051bb222c4803838b51c003c1f3aec019e08055d9005560826aaf3dbc000c080078b0eb25c800a08097c30002a080600dbba00048080006d074670802a080629500024c805a08788e100010880420800e8700b1e4802008006df005b34806a8ecd10003c080001108001754f4a194024083cb8f00009080b408019a300136882c008000e5171208c05a082122f000224804608255070000d880b60803a5b00c27480340510b4002408d6e8300006c80026ed818004e08a4daf00002c807e01b7300006478bdc001e080cee3002cd8800a,
  0x803899001608801e05f7e4000e08007c300ef80805a0638fc000a38e4280012080267b0e034c807e134fb80068083bfb1000088802e08066f500039c800e7e5b70000a828bf400120802bfd001d88807247670c00449d147c000629ba20002201b09c002aabdb48005a080782500606c801e054a9800060801733077e5c800c8adbfc00aa01d0e002d01c1e00035408490ab000368802e080285b0152ac80540d968c006c04e72c00480cbf9400300801e4d0561fc8012948a68006c0803aa9000cf0802008010a500c710802a093629500001c806008015c500721c80640800557029a6c80502f887c00ac35f7b4001e080003b0800443046141012e06d16c000608002e3053848800408004810450308060a12830001a01b86c002458bfc400b808007f717e4c481c86f264c01e2021c7000460801537032f34808a,
  0x808159000844800408066b500f114800c080103d01c32c8066363e28001e08001f356de6480300800409008e44805a08013d5075be88062080161b024eec805e56086800b40803ca7007c5082c408005a72ba95880364ccf14001408006bb08d3ac80064c736800120800f25012acc8034080049303de3c80020800107080016f02d3c900240215b0002e0405b4014601fbf800be08007c332da5c820a3b0868009608049450348fc8002101078001e020fb40010024f54000e04f210002808062e900a68080381b4f9000300800d550018d0801e178a84000cc5cdbc0040080d0c100360c805a080037100c948800e080321d00106c808205989800540800fad0031e08048567e1001fa0827dff00024482940be3ac03fc08009250072c4802208d55800140975d00004098868000c021570002a5c2d4c004208009fd0e8458803e5522240082,
  0x8008cb529990803c0806737006a28800a098808100000c80320802c39071620807811957000640816307000588807808026dd0006d880500802f7500b99880a2ad6e7c001c08002570066b480125cfc88006c080001d341ee0802a080187f05256c810e080014b0485d082fc13ff7800d813fe9800180801ab1001bc880060c77540022080bfad0006d88006655cd400144bc9a4019208002ab006e3082c408273b9000118803a5a7f8c00660ef8f8000c080090700aa10805a25b95400260805abb0003708040316b30001a09937c00640800115b30d6c8012080038f272850801460c6e8001608005d5114504800c080249b01005c808a08000b308000f1019051000e43f93c00220800647002bb081aa0808fd5001074815e2b60000004207c780060080305b07d62880381edc28006481f6000012080f93100252c801a08b0003000068800a080266f005e2c80ecc1d0cc0054,
  0x804b7700044c801c085814b00009c812e08133e70012e880400f1db800c84bf90800e20800b23ae13d4832410a9ac0018659454003c0ebf5c002c086dc5d00007c8024064cdc005408003130105448042082af2f0000f8802e096894002608001d308001fd0666b10012d625cc003001f30c005208000970800469033a690048080a135004818806e080099b0021c4807608002bd142170802c080031d005a0880220807cd5000abc825a08024f50b1ee081b608017e100d87480060805323000a88804c082bcb70002d0802c0800925001ca88004080025703cf90801e080011b872c7c80662000005bf82a880320802429000b548252080f89f0002e081c22f6e64010e2866c00010080a3c7002b20801e08002a5108d44805c04f124001001e63c009c98c1240030053514001e0ce178003008004a9030c78800208015d7008f4480820800071167490805c2653a8020234b8c4008c0800b9900c5a48036,
  0x8003df90fc90802c080368b0347a8801808019ed0035c8800c08063e9001810810601a184001208008ad002760804a0800e4b00145c809a0803b7b003708805437f4d0005a08bd22f0000848020184694000608065e300073080cc709d4800a8c765f8041808002570a8f48802c04d54000547a1508000c080149f030e80803a081b031000594801412e6bc000a0800acf001710800c08000e308001070351d900620800e870f181c800c2191ac001209275800ea48683c0058080b4bf00030c837a080045d0062c08004080028d080061700b1d900140586d00018bcdaa000040502c800060803037000b34803c022674000c03744c00182e148400e008005fb06e264801e08079a30006d08090080cac30003b08010087b1b7000030801e0f63b4008c08001c9012ba480ba0807fc30088a882a40800029949440809e034bbc004219de0000060849ea70001cc80220cc1b0001a,
  0x80025100a5ac80f0ac654c00300800ed113c34c8030049754003447f7fc006e0801499000b1880160e29440062c6e1e801600a6908001e0819db30001448096080003b08001992108d1049208001df09a644802a258288003c15e4c000780802dd300189080261e0a0c000c21b464006a04ec780012080baa1000fcc809c02c214006207496800060802f4d001954802a0800bb90257d8803608a67dd00004c810e288d30006c08014b700164880420839ffb00028c800c08009d915e3848090037b1400300916fc010e08013873fba8080886dcbf00006080044f07b6cc806ebdb90800960826a3d00010c8012082e04b000448803c07bec000461bc38400ec0800a9f03e41c82c2080085339076880da080d2b300018480d005625c000e0984280004082a95f0002a080180802c3503a0b080bc02ece80018aea04800108d0e28003c,
  0x8031d500abdc800408013d500ab6c800608011a10185e8803c9061b0002408036e9000618802c0803637002ef0809c1fe2a8000a085090f00003c803008023ef000dec805c162b8c006408000a30b23a48008080257301bb24807e17cc7800820802359001d9481ee0802309000ea8832e080be0900612c800c03b34c00740802c2302f1ac801e08002c50dbb0080520800eb702f1cc8014086f52100002c815a084eb5d00018080de0802a5500065480020800fd90c9140800c02279800780806b23001328801202eb6400340784a4000e08000bf117f508004080015b080042501ad190042080543b0067ec806e0813b890004b88088080152534b5588114080017b080019103a89101ca093d3402460800ec30255d0800c08066b90009b88034080091d463bf0805a0c2acc0062044be800a0b0c0b800e408001afa42770817cca09b8000a0802e9700989480a4222fac00404c1cac0014080052f003a9c8004080892d0002f48050,
  0x8032170025bc801e08056330002d0808a0803c17004c7480923c4aa8002411f3f00096080015b02b78c804006cb9400ec0833bb100049c807208009d9026d38833c3bd11000300800a311ebb308066080041b00dcac802e086a723000048805c080006d08001fd0771510058080071f007ce0800c2f05f800de82671c00261e01400084b64c08002e04ad24000c6465cc000c1097c40060080092f008784800e0800313016570801c08017770009d8805002e978003408043b50094b0806e3a4dc4004608003a905daf8802608000610967e4801cd9ae74000c01e56400de080023b00b37080300808be100c9908078080d855000f0080f8031f7000069d1dd4002203ec40007e0803c29000864803008018e50031a483de405e2804160ea374001608004c70031b080189f5160000e1119a4000c1e7c2400cc690fec002408040870180ec8018,
  0x7ab9800140802719009010816208006fd007e1c81ea35ce08005a0597840036080002905fb98839e7903cc0018486d0c005e1afcd0001e17d2dc005005fdf400100801237019224800e08243f5000068802408f230006608018eb01834480a88f437c00ea395a40007e0ca7bc00162b3ba800a80801d7b012d388036a177bc003849b06400e204006800061838dc006c06987c0024666bf4011408001fd17d144805a080015b0277e081a605432c02da08014cb29f3a08128067c70002a0840d6b000104801e085102b000140805a4d8424007c0801d090060b480560800115226118805808016e11006c880b03d41580126055f240022080035b0139f8802608fc2f5000014807c23898c00122212e0003e0800191080088300cf35006c0801999000cac803a1e89580030080202d002d18803c332040002a,
  0x14b764013808020e30ec52c801433d90c00040867c4f0002348026054940002a08004690058c4806a080442900b8388018024a38001873a9e8008c080f6df001d2080100800557002a00808c1b69b800300addacb000008806a047c1c004a0835d5f0002208048080124707a8d080ee6078240032080591b0021b0801c042a6800140840a5300055080ea82c83400be03bfa0039208000ad01e9ac81062b377000722b53e40024080036d7c80e4801808007279641948024034c74003cc69c9c005a58b06001b8080cb050016308084a5e82800300815091000a28803c0b9870002a0531ac00702d63e40006080028701f770806e1ae924000cae4f64003402a03c003624a30800420802a25000f24801a17755000360814afb00025c80049f4bfc00360627900008080091d00622080a208037ab0070dc81a2,
  0x8004bd232290852a18b294002a081824d000e1880840c8c0000a0128ac0006e7d9dd4004e01a1880006306794001608003ad03ac50803017691000600841c1500015080300802cad04ac108008080006108006ad039f81000a04f8e400183373bc004e080017b33b5e0803808016b5001030806608011a5002224800c19610c0214080010d01ddb4842c0804c0f000864803c08000d301d55c81a00802fdd0006bc802404d39c005e0682b0004a0844e8d0003648012080329f066c888016631dc4006e0a5e61100001080123dfb94002208000c1077d78804499cca000107c5b400020080292300190080120ec2240042084825d00015880720803cf1002764805208704290000f0803e080187d15860c8052080079f267510801e095c0c100002480900801e8f00624c83989225bc003408000e3048a44802c080f4130023fc80120809023000ac080340805fb300ece88026607e1401f0,
  0x80033703a920837408000fb117568807008012230087188024200000562223080080800edb00688080060836ca700005c8004a8b2d4006058473c0032080751f003268801c0ca9b0002a3418d400260805d95007c70806008008f545fc1080060f44a40018081208300016480f008233c00ea7cb1c000d0031560007208003b30040a4802cacd764000a0255900036a9dc04002a08006c5026370808c0801f1b00107880ee0804e17001f148008d0fffc001814009c006c08019c70b0bcc83be08001b12d9c18819a05b57c0004080029308004d50139bd004205485800840800a9f04b8408012139fd4000c08001c100858c806e08059ed0035f880064e64b4000cadadcc006c494a7400061cef200072024b5c00f404c35c006e5d9c98012a086eaf70001a480800f8c9c002e4a06b8004a23f674004844708c003a,
  0x80040901eed0819808001cf6fdb0082f008003f10094a080100e0700001e2f8d64001a080092f00c01080420245a400040800b15064194803608010c904843880060a7b2c000e081125d002e70827c080cb9900716881140b1fd000ca0623c4003809e7c4001e996bb000221a31cc00068baf4000020800397019424801c450d14001e2bc3c800320832c05000074807208016e502c800806a03cc9c00140800a130145048054080510b003ae480ee0802ecd02148081c408001eb028f5881840803be101ca708012238074001a08bfbc900003880546ebd90000a10146c001804d5a4000c0458dc0006212c58001208923b30000fc80660835b370000788080080210d0032d8802a23e8940148086f1c02b208001d3084b1080201bc0b000960800923020b0c800c080031d1b3a94803008001bb010004802a0cafe800520804aef00590480ea,
  0x802f5703c090806603cd5c00980804be3013d14825e02241802fa08413830001f4807808001330136dc800a100001d9a1dc08072080028d008b8c803c080554f021384804208184450001e08018080f9cd0006f08008385760001c0800e3b151ff8800c0351900006297f540066080043f0510188020085fc290000688046080148d007e6c803ed70270001e15c07c007c0c84b4002ac6e8c80012080005308002a107346500020825dcb000a00803a08029230111b481c2123b28014a03b1fc0312602f1000321aba2400d80802867000e9c801e2ff300000a034314001e0800617002c1080905386b000ce1a61ac0016080009d08000a39d9cf9405c08011ab0b0c3080ea0800c3103b0e481a80808231002f34800c092cbe300000c804a34fb4000ac0801f9102bdb8800208005fb1f7a04801e08da9a1000038807041bed800624ba094002ecb6d18008604c1cc0136,
  0x80061f01992c80ae42c78000b6080cc2b00058c800a0800bb9003c008044045698002e0843c630004a4806826b4b4003402772c009e0830031000308814403ed20046208000b308000c7892e05020208184f30006d88014077590000c08019330021e88036080b311008ccc8076210cc000060857aff0001448032028f100040081c8c50007b08006c3de54000c061a1c00322cc8d8003c0801c99001c7080580800679017820807245d59c00264b5c30008201e5dc005a0807d1b0004388008080109104d1c881d2080299b00a67481280804459000c4483f60812d51000308811e70b084001e04533000a208268eb000234805008232bd0000ec80460a356000120801ef70c123c80a40805ced00416c80180812aff00010c80700800a5703690c808c08000b3080040701fb450066082330b000d0080160b939400180ac824000e023fd8000a08005170072e48024080189b00b0c4801e,
  0x1511a0005a0800de720ea4c832633bb60032213527c004a0800f5900bee880100800b510063d8801418d1c000ae080550d000a34807284178000040800295010188806606eae4008008016d32402bc8016080545300198081f412d9180004084d863000210802403163800240b5e000020080105100aac08010081a57f000120801a080017b02e67c8054dc379c001008e0dc700006c80500801271003c7c812c362aec011208369590000a884b0080067f003eb8800e0bf444003a0804135002058800e084c4210001ac8040946bcc000c0bb29c00020800d8b044d20800c1038e80024080348b002f808028389730019e0810d350009fc801a0806d7300b540803c08001332c9188801608000e3080010d026545008001de34000a055a2800140804969000aa080a00800acf0d002080680923cb5000010807867b76000180801d9f0040d0800c0801fff161d6880463be23c0018,
  0x80004f9e3280809808003d1019e70805a08005990043ac800a0806f61001ed8803c0db27000800702d0008806d800006003abc0005408000e3026ad8803808173ff0006588012080281f01ef04800607dd680048080139d0084088012c96214003c080002b08003010f590d000c0807859001234808e08004690134288024171390000c08454a90000788020197d98003411ae700044080282101de78801208008531e634c805e788a7800620ccb1a30000048406020a1803cc0800209011f40801e02de940024080042700828c80260802e7900b290801008ae6cb000030805a2878a400320b4968000608016b504d1d4800a080001f0ed0a8802614354c00783efb9c0024080580f00061c80100ff7bc002a0802a89042ba080080810e8b000230801e08001b162555c80120801d530187d0805a31288400521edcc8002a26580c00320874189000020800c08087710091588094,
  0x7df2d4000c0695ac0032094cb8000408003cb06df80800e080015d01fa3c805808033fd017a84803608002810a77a8801808010bb02d28880364fa124015e01f49003000800eb1037c308486111a540016080f42b0065b8801e07a97c002a08050a1003ee8800208031ff0005e480460f57d8009608002dd97950c802c1d147c000c0800cb3033d9c8046080006d15eaf080120800241006f84807e070d1000a408002590508a88060080803f00029880101f0e78002a08003df2982fc802a0800443050b80803608849290000248006177c180006080010d080060701719d0002080092f00e978801c14ba400012cd9404001e08154ed000360800201aedc001c07e6b40024082dd67000054806008000e534047c80440800679039574800411c2d4005a0800f0b57a0c880320803be10009bc806c08001370800293014bcd00400806d7f00db54807e080010701266080f80810e1f000cb0850e08000c719f854814a,
  0x801ddb00ed6c80c808045af011a44802208006a101bde081940def280060080d3430072c8805406481000241197c80036081c8e9000634800603b630003a0362c4003c0801349002cac80c0080dde700117c806802e5640016084a725000078815608001250243e4847c2b7bcc0028025e5400200ac0ac00300811e99000244803a080065509d020806814e4f0001608003d1008acc800676d0b80032080050b0047a4803c08022030264bc801c0801b91019fd4803608001850800377032a4900240800f5920f4f0801406a828002808006ad035328801a0811d4d0023d4804003cbac0054083a43900018c8098089a4e9000034809c08036530037dc811808008bf53235c80a40805b4b0006d4807e08095f90105e0815c0805bf3000818842608020a100a424801e1ec760006c08217f1000248802e03d8b400540800199012a44800609c07800b0283e08002808011a50505c8803c1419f00066,
  0x223bf000d208007270074dc800c0808d0b00be148096025b480126080150b11cbec8032080663b0015388042080078d008f5c801e0807385018998807601e504007e96fb1002e8025b6001260801ca50011f4801a462020000c080067f0d2028801c04cd70003801b920001e0f76e4006a08005b3024bd0802c0800b51060b38815028fe88012c0a0f00005e0860ff100006c801a080010d0104508036080178d001e4480b8080003b1253348050033bd4014a0880d89000100801608d84c001239861000200800727011710803c4fd64800340806d0f001a1080c008005bf00eeb0807e2121540002d235b001b09f9af002ce84e04c00242ac684003808004ff01b4848006083479f00005081240803cbf011f28802a9b820c004206135000bcce228800a0082db57000138801e0241d4001e02a900002ac4c32c003c,
  0x8042c5002418804a0803d9d057824801854f8d40028080143305b6148162085f80006e08d359100001c80280806ae7019d94816a08004fd52da8080467f0a3400080809373000194804e1794b80078a7636800400809949000dc882c008003474d02a881c608016c005c080166d001b3480461eda280038088cc41000028800c096200000c08005b30232d88046080055100a7ac803c0800445074c7c80420802e07000d208048080010f08005ab011371001a0800ed100127c801e090e5e9000020804008094c30010208114080040f0285d8811408004bd0077d0810808001c13a1e80803e086a03d00006480160800f2903571883ae02b2cc023a5b5588000e8d1c7c003401a96400844b3a140032047b480012048a1c002a08000c51443e080480a88b0003c097d48001244b25c004808052c900188c8006080020902fdc88048237f2800240bd70000180534100010,
  0x2ca6b00046081acdd00036c808454926400a235b368011a12e85c018605533802ee08002c505fed4802607fff0000a0821e0b0003e4801e051c60006008039bb0043e080660801b31002274801208007130118b080020800c41003b2480182c615c00120802e85005b28806008024f50082a880b40d2b50014a082f3e300025c80040801069025ac4801a08043e7000520806608048070060a48066526618001c080007f2b827080b60801d4b03400c80a00800827507c6c80d20869779000180807408000b30a0538806a08102370002c4803002e4c40098080146b03e564801e0800f31558ed880d61f7d6c00140802abb04ef74834c0c8484010402d4fc0012080009d6492e0807008bc8000c80800653020bd080300800517025a30803a0803c1f021ef48006082b61b0004508044080690d00140881660f099c024e08005cb037fa0801201accc00345da1c4000c8de3640012,
  0x8c97c300001880321252e400100800335047f9480441bc874006c080152900319c807c080457f00780c8050053414011408296a100062c8072080017508002930947e101c207bc04015a3e5a5800f2080125f00127c805a235670004e8e432400342a8f1c00960808245000360802602e52c012008757af00007c80060d2b78004008000b3017f58804811dbb8001e66a29c018ebea1a0000a080b119006da48018085b33100009c8078178944004e0847b0002a0801bd1039e4c805a0d9098008a0957cc034a068da00088080296905fdf0807208013bb00168c8006080011913d820807a09083d1000014801c08023d50ddc6481103831640028081467b00030c811a080029510f5f08002080227f09737c80180772b4007e01b020007209550a700002c8010b98bb4001a084f16f0000c8801cbfc2b0002ccf378800a008003df2cc4a88074,
  0x80091d00e970800c760ba8003080c4d80012080283f003d14805408018fd05e74c8026046be000660800c9d0175c480dc1db3bc004408004070cdce480cc080153d00513480220b02f800ea080013900f32480b608007610102c880d2c0bb640148053394002408005b3004dc480aa023db8035e2523e400300802dc5002c948002026728003a02e9ec000e08530c90000888024b40790005e080260f00645c807abcd080002e234dbc001e0283980032080029300a58c802a153590001c226488007a0a23ac00fa0521d004a408000a37001e8801408a222d0000a0800c9bea680028082791f000c7880660cdbfc0026082a0250000e081f03e76c000de0800a9700477c80540800265081084800808006b9cc70fc80c608055790008c0800a28869c0014080328d03675480408aa7f4004a02839000540800ed5031ce88010,
  0x8001b700ba90808a04d0c4002c08031910005a480240801ad50051948054080042501ab7c8012080003b181af080640801aff05b7e881e80c3e78039a09243c0012aa7cc00018039930003e0803dc90232fc8028223344003c0804021000aa480500802669000ac4804e0801d0900e450802e2c5cbc003e5bae2800be186fb400120801ff30023b88068080e84f0015e880845f254000183b6db0005424887800b4080009708000e53164810106032034003208018ad068350805e057654000608001f30129d88074082b3930006e080fa080135d2378648068027c8c00120b1db8001c0802f27015540802c0801bd900636881e0130a08007c1afa3001d6303d6400700800bcf00a974828a08002ef8c7ad081b008160870001f080340851e8009e2b3ce40016a801e0001e5847e4006e04a698000a02bdac00300810be50047948012,
  0x7c6eec003009968c005a08014990a8208805208009a30daa0c80a4555a2400402d3894020a08000fbc6ce888152066d7c00240806c8f014a34807e040f10008e0800b5d01041c801a01ebc00022080025701a19c8014057ebc012a0802363000f008140197f80007c2844a8009208278b900042480186286dc0030080052900415480de48e708007c0e5c2000c20800af305e96c801c8293bc0018081d1590005348012080166f0023708006080017b1d39dc8036080e8af0004f8801a0800833299aec800a08d27e5000030802c16ca48000c441f20004008002770169208524486998014a083c7270005cc812608002650374688004080134308e470801e0f8064003008027a700353480d43ceda4006c0803d85039e2c801635062800a8080108723a1688030080440b00b238802c056d20001c02e9c8002008054f70008a8800a0805fc50207cc8012,
  0x8167ad001cdc800c03caac000608007e158176880160802e9d0a60448102bf47f8014c08016bd05df5080940800fa703c618803c702c9000268b88fc004602b3c8009221da240064080051121750c802c080015101ffac81e4080026908002d7024205016e088eb910000308084b0e57800b6661454003408008c3001a94813e0800b8018e0236a4001e52bd4000f408009eb01a3e8800e02b4140006080dc3100661080040424f800a208031db001554808c81bd5c0046080013708004b1022741008c082040d000118803009e7caf0000088034080a6ab0001e080260800dfd305a74805208000b508001394a8ad10066042b6400800812ab70001cc80ea0a682ad00001080e208000ad1b9054814c9fee6400580800d795c5e5480de267408004e01a2d4009818352400701c4c94003208024f70042588382080027708005f301173d0066d89df8004e12c72c00560800517b71c60802a,
  0x8001f703a2f0804804a0a0002a155c1c0012980808001e023b5c00b627d18000720301cc011815cb9400745c77dc003022a30c004e0801843200f088072086dc210000bc83c4080275f0091ec802008088430024a48034636b9400140804b31000d1c80100800fd12a7b84800c0331440032428c9000540805083000c28802208003fd00b30480180808a5f00777c801a0847a000160805d6d000384803608042cb0037f88042080227f000e4c80c6b6fbc8000c08002f5080042d007da1013808204890012f08182022fb4005e1212f00020080094f0078b08010080164f006810803e2f953c0046080005908000d363cd69005c08a170004008010a307737080360a9a3400064572d8002c0e9f00007808003971347d08174599e4802f808d9967000018805addd7bc009c080648d0007bc800208016eb0018b88042832b3400a2080c01300028080a2,
  0x953787000028853e6f600c00200805deb00450480ae2246e000360801c45007d54801c031d1c001e1a3c40004408007452091288018d121180064080169f0156c0801e0800f4d35d0b480421fde800056100024006c080052f049b14801c080044507f5e4803608e564f0000188008904ce8000c5c94d0000aad8f74001e08004a30118e0802c08061c70057888090033398004c08064930005d08054080018d08001cd014329012e0802e5b00379480422bc16800a8ad15a8001e09e3fc000c0802f4d00067c80040828f8100009c803c03099c001e0808321001a888074117b00013e080368f077cb48022080031d00a740800c080568f00082880360800ef9386fac803c08004c108340c80980801d751139ec805408032f3005b3c8082080096ba32f48803c06b550021c0800137080048b038d4900b00a133800281addf8015e080033b01393480480851cd1000034818c08086d700325481ba,
  0x14678400444685bc00a608001391684808152acfe7400520b80980068164de800d2868fdc033a0800bfb013ad080f608000c70eed04801e110e68004a08003fb062344802e1cf63800c00a9188000608027530012e480065f6fa000420801b2f0af3d4800e0800083033a008018080025f08b490802a478664001e0800a130051408058048db000a40800c6149c9a8829a08689d700009481140c4a4eb000004807e08070f9001270803a085c93500009c802a77c83800983978880168082684b0005f882047b78a0007e080076d009fdc8010080204700198c800e1c1d2800409112c8002a5906dc00c817c5b400220800e7120604080420800d1f01971c804e08041650008a080540800059038e6880300a3818007208129af00207c80304b0b4c001208063c50033908018461e80003208006110096d4800a475bd800d80808bbb002c888050,
  0x80451300160480be080006d08007c9030721001e0802905013fbc810a02d7f0006408010e700bef8803e031bdc036001af5c001c08050fb02195480489df68c0036081f85900082880420bc784007e43f2d8003202b354005ea60f98002608022f70006dc80460551a00056080004708000fb04601d00180827059000a3480420fff80004008006651dc700800216ea9400b824a254005c0316dc00c60800a1f093e3880663490cc01ce0804db10003e082080801c810f8e50818e080003d41b48c81440d859c005876d64c003806baa40036081a8690012e0807e039a5401740931575000014812a03643800540525c0001a031b1c000c08000950337848012090d7000041bb7a8002a080035b0495e4801e429eb8001802a438000c08011e7154d70806622686c005043c804003408000d309d7dc801e08371530000608006,
  0x22b18003616efb4001a08006f7014ee88154080046300a350817c0801ea10008788436901d04003208008c301ad68802a081810d0023548030080040700821c8034759984004408013c30029e4801c08203e70001a480180c1cec005685bf10000c0518f8001008050d502c058801e0b337c002a0800b150072d8801e08005d11668cc8066080007f01fce0803808000d3023db0808854e6a0001a0801a35000dac807c09e88c001a18b500006c0761f80016082d6fb0001a480c20801ad5013918803a080d6a500024c83e00808821000afc80e2080010dc7f3808152022e6401da4df0d80030d1ea980004080004905b440805405bd280024068250002607f82c00ac380c4c00560810ab7000280801c080363102a6788024080121f078c00801a080008b0bed5c801c0a80fcf00000c800c029c34002002cc14002a080045501bcb88010080625f000bb880b6,
  0x8010930041e8804e14d96c0036635fa0005608005c904d9cc80300817fa50003dc8066080064900ae3880180800a81272078806a0801d5300128480260802bf3003718803c0805a9d00458080ea6e19bc001c08024cb00111c801e05e4e800c2ae361c013008005cf32de34809c0812bad00212480380806113001acc80360dfdc00046048a140006080007108f778807a09f17c003a0805bd50003c0857c085de6b00019880c236b84c006408003f505466c805c064dd4001808129d900011c800a08b80000f608007d3087744803c080024b04a394802c0806511001a8480302e5a1c003007207400780d9904003008009a3010dbc80163ffc780084038a00004408165b90003e8808e02e83c005c0808b0900025c80120800f0d012c8080100816589001020803206ea34016c0830bf90000cc809e141fb80018080017f0a38f88054d422100016082bb9b00099c8036,
  0x800cbb38a5f08010080018d22c830806008004453c46508068081170d0007a080044f8f18003e0800449004894802a0800133017c3880109712c800420803e57036bac805a0802fcf00dad080601095f0000c080384700622880240800347225cf0805408f0d3d000018805c08003cb326b90837608001a503dbe4806c080071f06a5fc801e080003b0814b0800e128024002808045e300a704803e023218001224b68c004e94644804a808039e5029c58809208722c001008009774cbc84801208001d374e0b080140cb3f800960ccb54004e08000bf541960802a080608500151c804208081df0002c8803c0a5e5000700800269043ad080180807b8b000e40803c080259f0047888030684c18010208003130093e4804408019a9163544809a1211b801e6d2cb040450028b24001a080154304a1b8801608016e50fb25c801e08100970001e08002080a6490005cc801c08000670800397029bbd006e080010f0ec6f88070,
  0x1f2394002e09996000240800e09130128808c0800161ad50c0808a0801e8f0359cc82320800025080003b0d98790054673560004a084f93f00004c80040804c55012e7c8350473ca400ae07a338006c01af50001608008e10545dc807408002e70b95b4804608008f900a410803c2043d800080806fd7000ad880660805efd00058c800a0f56b800a2063a14003c0800e57004eb48012034b48011cbc3f3001200800f5300355081e009b9d07000010801c02f9b80008080047f0040b880220631440024080094902c37c807e08031c700bac0801e028a3400060807c730025f8801832191800d202e34401d408003fb14f19c807408070ab000cac810e06f4d80006080ff9d000a7c8028610d7c00a408007f7006fac802202487000423fe91c0054081f46f0011c480202c317c0040030f3c016a878b100174080819b00024880a801b2d800e4,
  0x800a8b0ad6a480e4081719d0008b4804e083fe41000460803a086ecdb0001ec801a080446f000658805e08022090028a48050080071300259c83ee080b53f000180804e080011901ee64804820a1bc001a084bda50000a080582cff70001a0f7744004c0804e5303e544807a16b730000a0806187000e3480440208b40070b401d4000208014b7052cd080a070d4f0007e04617c002a08004b1250e6080140c3568000a082c26f0001d48008080044500fd34803c1f15e4005e083119f0007e081080814ce7000330809c1a251800f83567f8008e08000e50267cc832616828000549fa3280112081a44f00140482181411b400240a043590000148036686d500040028650002a0800fa12af24c801e0800259007bc08030d99020002c27faa80046021e6400f2080035f08008a5005c39010808013f90119c88100080094f717b588024080009d01f2c08048080090500a890801a,
  0x8008ef142aac8054027aa400780800f59002e14803802c2c400c412a0d401620800665c1c59080141b1e98003c08e2e97000010804e080b141001e4c80702007840126b4d878000c01d3d0001402ff08005a080565f00152c801c4de74c0020807424002a080006b13e60880420800a972ddc9c80341b923400680800d853da0e480be081774f0001b080740800dfd0050c882d48dde00008a099abc00800803ec301ba9480de08695ed0001d080280806cfd00b760801a08039b3008bac800608004c70042a0805e080016711a8ac807408033c1020e24829aac35c80028080409100052880020801709001244802808ac9c002a45f390002c0cf47800040399f000de21eab400800800281007004801c0800773006054800e075e200076080031300753c805a08004630195c0804e089364002c0d342c0126080366b04ac8080ca080118103654c8194,
  0x633b3c0046303e1000060802f4104a13c800208008f502578080120811d7700053c80ac9cbb74003e1c66580004037f80001e080009512c204801a10df500024c1a138002208009710019bc802403f53400306392c4007a08005fbcd0438804e08012411c468c80367502e000a2080009508001f7043f55007e799be0000c08034c90045088178447c7801c21102d403e41e341400b01fb9a40036a1bd800030483520003a0800329014ba480140800d55097dec8012080145900dae080640828693000828800e08001af02486c80760800515030750802c0802ba90076a8803a0814c630000fc801e0800ec30101b88186226e6c003802d31400660800f5b00b540800c0f34e8000acbd1d40060080072708ebb480e60806b590093b8843008002bd65af18801211625c001819d7cc0014095ccbf00002c801e01f6f00006d264ac0010,
  0x9aa6800047210b0006854a5e0003a08003d104c5cc804e08089b30046b0800206304c005e08002877740908024080089f05d408804e025fd400380800c8300f36480120a97f800582e5978003e0804f9100070c804843c91c007c080267b000864802a0800a2100cd508030080a829000210801e093482b00000c802408009eb006fe480ae22aa90004208007ed878c1c840e34ca70005c08003f5010e58803c08e240004681177c000e0800fd329354880160800805017bec802c090ef7900003480220801c73049710800e0b1734003a080007f08002f9080ac1404e0690fc000208014e3352be080162ee2dc0012080152b080610809624c1ec02dc0698dc00021232f8004208126410021ac80a2a3406000b4084d3890002488030080042702b138801e141374003a01f218000e9fb91400060800035063700811408002811b0ef880f6089a2e900006482e8,
  0x29e5f000187f8e400062227e24000c03ca0c0018080095f00236c802a2acce00064304e18002c2714c0000401c248006e13403c0052064b180474080001729b17081bc08004a9032748819e08001c100816c80860325d000240800737007df8800c08001bb023870801808000c50166008028062eb0001a080023304bcbc802a11f6d800421dec7c000c0801a2d00ff1480122647580004083f5d100006080620805f7b01133c802a0804e050126e880c4080159b0276c0800205981c005a1c1f380012314e9c001808024af000c148052803370001204704c0066080229f03b46080540c6e88003604c1dc0002410c18001838fae8002a08010af00238c802a7bbe1000960801f51000cec80960800f6b001ac880ba08013d50922cc845c08111350032bc8114082db4b0000dc809a0818a5d000210801a08006a30124948252,
  0x44147c002408cef5700001c801008002a52bc944803203cab8000a11123400420800125080031d03c00100960800d8b44091c83180fb2ec000801eba4005a08015d7001ae080400523200006080005904bf3c80260801c4b00710880421d5384000608001df0800503017909001c083a13b00024080240801181002cb8803c0800f47001080804a1fd10400180845217000274806a08a08fd000018806608038c5003cb4811a080e327000af8802008003e5017b588028080431f005fe880860d106c00480240f40048021a9c006052d044000608000e50aa7e080600826d610000a0809608018370027ec8030081a1c5000e2c80a01f049405602bb55c0004080521f0009fc800e020b90006608093550006dc80642331b400740b4104000a6253e0002008020510009e0801c38d2b80008080141b003e48800a05379c0014080410b0178fc800c0800ab500d78c800408000e508000ef0c41dd0006,
  0x80d0e70008c480200379c4002a051d70001001e270009014d030005c08008cb00902881ea08027c10010bc83320478a0004e1a39fc010632c778005608713c002808015410b8d4c805450417400420862ea50000308060023430001e23cf4c002608000e90920f880100806b230002b880b60808acb00e6b48022083418f00013880c808012df185638801870007800642e515000e602cd04005e127998007408001bb09cec080ea08001cd2e751c80060802b270009e0804008006ad00a56080300801073130380809608228550000b4808007888c00fa641ca001a008026f5000760801e08008bf00465480722006000004080a52b0009a880308f7438002c702bc000125f786c0052b78f88002c0803f7d002560805a01bcdc004c06d1c401207a9364014608050450013e8817e0800b030d78d48054086eec0080,
  0x8a363f0000188128080052f004fd8800a080019108003d700b5a500267234e80022080c6eb000624812c0807f5b000ffc838008133cd00113c80e20818c2b00010880420340bc0026841dc80024080e8190003a080423d138c00340800e87096ef4805a08081310002408156080654b00f75c800e4fc688000608031270026bc8010080049daa10cc80a40803e0500158c803688280800289fd458010e081fef700039c808c16e0ec001808006a3173684803a670e300048047b2000380804e53001570803602412400d2acd060001c08016eb01ed98821201e6040304036aa400380840145000314808e04e5700068080b989000220818603e054004e08373790000e880060bed3c00343b496c0012080006b5570a0800ed7b9c4001c75fb340026080021d0f4040809a47ef5c000608003734a5e0080420800a6101bbdc8008081106b0003ec80580800e17010824806c,
  0x80dc510007b880180800833013898800a05376c001208000890e547080501abb700016038814003e5776a8002e0809d9f000ec4800e04aad000e206f2ac000e0801fbb0015d080100800c9d14aa50802a0a88a2700000c801e5f20e000660803c97041a8480ba080003b0562208192084d5930000cc80320340b8004208010f114a16480b802099401160800397069c088046083c3401d408269d100015c8236562448001e080574700040c8054081fc870008a4800c0800f6b007b5c80ac0801b2f00513c801e080236300bcb880480eeb18006808001370cd74880160805e3100173480080800f7f190e148036135d4000700883b3900006081aa5a4254002a05d1f80006080ada100cffc805c080022300a21c8030a53544008411950400363c662000127b331400c00801159008cfc8012082089f000ae880062c649400189d156c007e080122b00f3a0804c,
  0x804cf10005f8801e080006b13bbec80ba02058801ae041a54001217f92800600800c41001b7881580800aa90034e882e008001f7061ab88002080044905f5b4809a080166902aae0800608011391a7174800c080808d000a44803c080f0a3000e1c8014080ac7f00029c802475e03c001e0800067107a088018a98488002e0df6d400025b92f8007c080fd0004a03f51401688b139c025e08001756c27b08178082cc030003c0803091c4a0002c6d1788004608001cd3e481c802a0805a9500d3c880380800cb50034588156080138b004924801c04dcc4002c0800d55002fa4802e32e56000309ee8c0002401cf68004a080031d08004c100ef6d00460800d8b003fa88054080001d084a50800607e71400a20802275000d20804808007eb02ca9080c0080067f00f5d0804a3bd55400c4d9fdc400a40cbd4400cc15772c008488f6b4039608016d30015a08204,
  0x14bdd000600800e4b0406b0808a08017f516ffa4810436412c0034099744003603ca20000c080098f203b6880c00807a9f000948805608051e3001c1c8432083802100045880c02b73d8006a080382104185c80263381e80016083beab000294803208eb0e70000288022083a12100069c802c21e164000c08000bf04fc54803a080008b020be0c02a0802c93000fb4806c225b4c0020080028711dba48082080040700753080180e8e0000900803d330058e082ae0800d8b5fa83c80040807d1b0030e4803604f2f0000808001df39cb0080a2080062fb910c4800a559ba800300803a87046938800808414a90000688006085e80b00029c800a08009774a2968803c08014750205e08012080042d021e0481d408089ef00aa64824c0ce7cc005a1016b80024087937f0000c080080677b0000ccfa6b800f008003d101494880ae3b1a1c003c080503f00064480043d02cc0020080060702ad4c8072,
  0xc3d10003c08492670002c8803008282b3000388803008001991524588076027f3c01820802ac5000e48800a49f7c40230080139f011c0c81bc05752c003c066dc4001808037f700a444801e080b5e7000c6880280800a6700b268c03c10f710007a08029d702b454803a080609d003e2880440b69e001b608003290d0144802208001071372b0800c4e25380042353964000225739000240aa22a3000008805a749f6c001e832988012c080fc01000100807008007b50302a08048081fb0b000510805609c31c0082088e600002054a24003008ccec008e08000952194e0800203384400160801feb002010854208001bb0086ec80a23ce93801b60802f0900c88c800a03aea80084080049d0253208002080567100595c80180807eeb007714802e08007d37b56d08074080164f0bec58800a7b384c002017d184002412d09400a60800e2709d3808018,
  0x8011e73cb640808c0641c800c40434a0019a0804eb5039a64810c0801849000c54804ea483c80008090928b000038803420c4c000260801f75001cf480d811a3f401900802a97000f848092ab478000121155f40052080006b080013708518900ae080025925d19c81da080013308003350101890056865edc00420800125245108803c2f8000001608000ad09eb5c801207125000140806e8900b3388064144240003e0811851000ecc84205bf30c00160407b8007a080d53700016c8006080021d009b088016080134900120c801825832400240801471001cd4802c0dd47c007ebe5be0000404039800121a2fec006c5add0400f803b264009a0324a800440b27f000160803ec30011dc80200806a3d00bd7c8018dc4fe4002a2d85c0016c036618010e080008b803934807e029c70006c6ea018001e0804a7d0053048056,
  0x800cc7037ac080ba08000ad029be480180d5d2400225fcf28000c023640001e080034004e080064700a8a88014080681100034080402eb24000443b5cb800228c45f4015c080023b009da4801e7bb5800048080121d0351908014083032b0000588024080064908007d3002a81001608018f5001e84803808002570d2214804808082090044fc80546aa45c003a0801697122568803008009c73a0db88014080a6df000370808a08408b300016c805416281400340803623001d1c832017207c0024080191b0015f4807c0801867001b8481c808002832d747c8348080004308000e50b20d5002a084d03b000378804403b8300072080040f04eb44805808b4a7f00009c801a10d9f8000c8a07f000520aac06700000c800807f594009608198e900023080340801a871adc4880060566dc000e08015bb002cc08028493fb0001a08004bd67099c802a7fa6980030782bd8000c055af00058,
  0x200000b1ff4c480f8977f9c014866849c009827a7d400be08136bd001278802429c31000921d59dc006a080010103b0888188b75a3800fc032d100006356b64001608003e50179b8803e736594007c0812a4f001ca4808c0808663000d7c800607bc40006408007550229c880b0080060708aae8802a14f9b400100802077003e04819a0b32d000f409f751f0000188020080033d033c688004080025f07f5c0805008007611cb6e080520864b9100003c8066080c22f00063080a80800425080048100b5e100cc0855e77000228802c685f3001440804fff000508800c78d6700028c6c600005408073e50093d883b055ad5800100800eb1002dd8800c02bd400002a4ee64002808374e300033c8032b41358002a0d85240072080092f5243908066b3034400461b94c8003208004cd1b1cb481ae385428014c0a82e00196026b5c001a,
  0x825cd90004bc8038cbaa54006408004b1017eec80c60800053080007107d67100620804bbb00d12480667ab36002feb5902c000c080083f00d6ec800e40f870002e08000ef387264800e10b90800a6080003d07ac4c807202494801ac04ebf000d0cf5a30006808049df00a7c080ba08038b7002bfc800a058db8000c110d600006770eec0014080139d006314801608061f10030c0800c2347c800b01564e800040808189002ac080120817b91000a8c80e00802da900534484860779500016080051b0703ec8018080884300b634809208005ab0125b0807277028400a00803f5902c634802a28000030800061c49de9008432a8100260036290001e24dd44006608128ff0038c880300806f1100516880280800df33fc438802c08017cb07ee80802e05175c005c08024410014748052138b2800901907b800d2c355a4003208cdeef00002080dc15e0e80132,
  0x8001af030d0c801849db64007e08018d7000bd8804c080baf10006608168080ba25000270803208054e90030ec80b40b7955300000480182fbc24003c08012bf289f0480a60806b57001d70800e0801d9f00245c8004080064d008c04806008017ff00195c800608000fb00ed608006446934001820e524005a0d8ff0000e0807907000464805a0809a25000b2080100840df50000c0806277b31c00481c3bd400a89c6934004c08099d7003b048014aba84403ca2a97f8007808004255985188020080587301fec88052080075500405c8014a28d2c00063bb0c000407539c0018ea61bfc01900887d2700003c800c08049550009cc801a0800239006e08807e0801a230061ac805a080215b0035f8803008008f905c3f88028420f7800060d1a54014401c2240026b22848006c2f752000242dada8009408004451401308020083d999000110802801c6200036,
  0x81263b0019c0801c08002871106e8803e0a530400160800089031fe080627462ac002e0801edd0018c080200800139092900803c080027701074880280809793000528800e40b0ec002e01d4c0005008924bf0000a0803a0802ff90028bc829a080028308a8e8821c0321c0011408001f7080023b038479000c1e1b00005608013ff01825c8048080286101dccc800c0802831009674800c0807a9b000e8c80540800409080079d00388d003601fa8000600800eb961064082288c8bb000d6547974001a0d3270006c0245a8002e080131902012480141575ec004e7653380010084b5800540872ca3000090800643d66400325d2a200018040550001c08001991510f880c60804531009264800e0b887002683e6b80009608055b100140480a403383c03a081e91c000e0803325000d90804c0800dff02acd88008080018504c078802a3275bc008e2239f8001a,
  0x8083b1002d6480e438a8d400707c7874000e08000970236d88010086602f000168804e0800f6b0066b480420802f45008c58803884e248000408000e908001d31d8d41001e08006d3167fdc8036080534b0277f8811021d01800160806fb5010c1480300812ca1000bf48014082499500062c80280801a35000b0480080fefbc0016080358d00bdd8803c080028d0387c0806e080009702b71481440800a1f046fe4800a0804bb3017ec8807e6d2144000208011a10052e8800c0804625001a5080100800833007cb0807a021344007608010510651308012259c740066080021d014dc0805008016ed066ee0800c085f36f000058844e188f3400ec0a34e40064127d3400200808ce30001c4801c1d1dd4000c1ff50c000c080098f0230c48072080d50b003540804a39c26c005a032908008208d17bb000024801e37e318000602e6ec007e080061f060930801808001bb032d0080683958700078,
  0x80004908001a55098390236847de404b408029a7005a0c803044883c0006080e3290053b8802c080016100c0a080280cae3000740800035080008914fd2900040803b590004e0806208049ab007a448076028170000e087cc87000094803c080d655000e8c806c078f8c000430000038f641cc0420805f27000618804e1bba9c0018084b33b000054800208024cb005ea88036081e3470001dc800608005110800565003ef1004cc0faf8002008013d5000d8880c608066730256ac801608002ef3eeaa080201acc20009017ca400036022bd400dcc4143c0026080091d317b30803a5e4ff400ec0806209022d2c811e0800e7503f9a8803c0827d0000e28ea7c001c08388070004a4803c08104bd000f2480aa38b93000f6708dc40028043dac01b803c8a4046026a4ec005001ebbc0052179d0000140dec3800220aa79c0018040dc400140810f570021c480c0,
  0xafdf4017cdb927401ea0800f4d0e6fb88072d57cec000c080c5fb00150c801e083409d00021080180800617002fa0801e081caff0012cc803e515888001e0803dc900125c8022069018002c8f9e10007e8eea2400780800c31053e2480220800683016c20806e35ddcc004837396c006608004b10b68e880162a91140030148cec01ac286144000c0800c9d14d88c8582080193108f8e8801017cfe8005614c8ac000a08f2380072b3d0fc00ea285f3000960807aa100048c800608004930493f8801a420e84002e059358000c50f6d00032c6220c0046451680004e0801b3b00954c803c1b0fe4002c08112f9000854803003af9c001c34b8f400c837cc4c001ca2d68c006e03bc9800480800ffb001838801c0800a7f817a7080180989a000244020a800a213734c00ae,
  0x3002a4006a080a05b00b5c880800a5ed09000008803a04ffec00de660498001a688bf4004808002e701d68c8018080201b0e0f3c803a0816fa90003f08006080582d012abc801a958bd0005408ef18001608000e9080016f01638d004a316cd8026ac7591c02aa10000078aac8081dc01bd2800720ff9f4000a08119a7003630803c08238c10002b8800e0800fa100189480040412d40062094f700004049ff8008608005d59f7a8c800c0811abb0005b4808a08497000060800ed5032abc800a0802f4d0049b080261edbac004c2f6a24003608004a90042c0804e04fbb4012c081a6c9000fb4802008172d50011548082336d38010a08b4ab700004c801e080629b0004b8809c08000a703fe0080c408016690d4aa8801e08007db0107ac80e409654e100000c810809206400d40800463099524800a0236e80056081260d0008fc803a0492a800901db99801aa,
  0x800f5902af94804e03c9500310080188f06813081e6082187d00008480566eef5800066f953c001c0800e950073ec800e08004cd017e48807e05204c008808001df3a4bbc801804dcf401445004fc0008ab9064008a0237b0000636c93400402cb434000208000c7080038b02f261001ea1c41c003c4ea624000c47d46c017e79fdb80018080492b00b4a8800c0800be90013b0803601dcdc001e080022308005f300c9790014080062b00560080180801b3b0164f08088096840004407a2b800300803dbb001798803a80d714003e080065503ced8806608015d7013a3c800c2d2c14003c250244002808016d90a680c80c801bb6c007808669fd0001c4801e0828981000380806c080056502490880160802803006a8c812c495f6c03f0087c6db00006c80560233680072080016f0112dc80ee05c7d800480800c8305ce38801e0ad0c40128,
  0x1067ac013a0804bf1018658806ab7560400bc080142f007a1480120804bb5018a88805806472800f2080061f75038c819c0a4f9401a6080158f00f2008010080bd9b002760800e080007f08005990276c5001c03687c005a1ff2a8007a8444e400ee1083d8006c4c9410003051183000060801f75001a1c8014095aa4000a08023f902daf8800e083a29d0000ac8048187dec0076084330005c080099b04c5b8802a08000bf086b04808a022b5000b408018d9001bf881ea08003f500693c8054080660100831c81b2224d0803c00803f8b0010e880f4349aa000060809f8f00ecdc80323827b00006c8adf4001208094e1002380800a105fb4001e080045505abd08026086f9b300008c8066080015b012488801e08073e700a8948034072aa4001809999df00000c80200800dff0590ec80b20800e5d007c20807e0805107000954810e02cb98002409d44000aa,
  0x9ac5c0114083f6c700029480202dc68c000a086ab290000d88048080013d0d7e98801a080102101390c802208004430109e0804a322604002203bef800f20c5d415000004802e033d38006208002e716a104805a080ccd10065b080480802c57053200800c0820bab000278803a026dcc001e0801c45034f088018797cb800240800b15002940808c081ab5500084880126965fc00180803161049cac803410c47c011408007c300567c804e08ebe43000018811c36a6900160080265300b61080ec08007db00edf881ec080172703a88082e633cc0c00e41120440002080046901d7c8801c08011270029d0806c0802ce304d508801808732d9000048800e0bcae91000004808829a594006ca78c8c00020800a75003b208030065e400024027c88000c08395cf0000a08034366048003c08020630009008066096ae4b00000c803042bfdc000208072cb0069708060083125b000050818a,
  0x81133b0051bc8082080009508001a318ef5900200800dcd01425880a0065568013415fd900004082a1190000a8865c08084110079908028080004f080007114da21000c6064f8001eb1f3fc005c04d9e400a005be9c001e08002cf0068e8803001d11800660805a17025434808c11bb64005a0805c510002e080042fbcf8002a08001df009c54800201ca0000582800005c2cc1080080801da7001ac0803c01c0a8000a080056593bf7c802a0802f7d02a120801e08040870042cc8030080107901305c804208002ef02ba40804a2cca640010080e681002f7c80b0081041b000a6480dc0805dd70005dc80261990780024080008903f460800ac4a4cc0030095ab0500000c8026080087101f9a0801e02c43400520aa0400078290d90004208000650a61c4800c08008690e0de4800c02be5400b4082055500009c808c062af400ac08001c109729c811430cce400b60a35b4300001084c6,
  0x8215003f6080419304709c8046080227502c4d8802008000bf018bc88058269208000605cf4c008c0804ec1000404800a03c1500030081ae99000390800c0801ecb018888801a6b5b340070080002508000e3123ce5001a08002090101508010080adff000150801808096fb001aa080ae5edbec0026611188001c0800101080025702d6c10020080010701f40080c6589ba40034080247f0abc0c805408472d3000054801e08003fb00460880ce09e804000403f4740036162d38001e08001b182e0cc803cc7551c005a087b1000b008004d50fc1d0812a0800eb900c6b480f00800ce521705c840401a0cc009a30ada0007e62eddc000208139f10001a080160801d9500bea480a40ac00c00660805c890004608012080169f0010e480de080658f015f4080acbbbfa8003e22b4cc0012080928d00cab8802a1ba36c000a08290990004e080360804a5d0033b480240804a870192848068,
  0x3de70800480807d770003a8806003b3b8003208005cb0043fc80fa0811f33000a208038094db001bc08367010003f881960805c4b018bc4804a08001af0084b8829e1f95fc001806ec4c004e0800101165210800e7548640006081c763000f288048081735f0000b8801e11278400d0277d4c01400802ea50097f48022034ba8006245d96c002e699d38000c372c60005408018b3004908802608007f71a29cc808e353fd000248dc40803c008000df08005b3014a790026080546b0046c4802a1efcf8000a080014b0fd41c800e0fa3d80022080252709bafc802c810824000608125050002f080420a2a9c00120800eed001348802a0801c4b1a060c805a080ac9d001820803a08428c50002048048cdecfc008a08013f9000eb8806c0e2d10003e0806f8f000a7c806c97d07400a20a83da500000883c003c5380016614814000608009ef8ccee08068,
  0x801e170c2f908022080d20d0002c48006080067f01074080060803c3501308c800e080179f0972f8800a08065e300287480602db4fc001e0a7ce8004406ad00006430000038ba788801a086ee0700002c807eb402d8006c081aee70019d080ee12cbf40054092a6c021208024a1000748839408065710014a081b206568c007c4bdb84000e9bdb68008893fc18000c1f02c000660800fb50430a48020184984004c080017b03a854801405c1ac00700c378c00083c562c000a0f78f0002a0278ac0008080035f02722c8048080310900083c80100803e4100264c80d408001151cfcb4807c0c596403660800cf700d830801a7a3e4c000ca65e2c003c08011a73d1bf480240804b6d01441480820862ffb00012080b00806869000400801201c7a400246c885400f40801d7500081c80ce08000c705de5080b80800a810495608048080031d0106b08024,
  0x8000fb07e69080020800551005f5c804e080096b007b5080643b97180024080128f0042c0803c4f80d800248f9e8000080831ead0009d080600231b0004205c5f4000a2b53d800ea066cb4004a0837e77000650800c3fcb38006009fd58003608080cb004a5c805e0801a17000990810e4db0bc00420783900006080d355000a8c80360855d8007252b42c000e105988007e9e1914000c08001b70130c4801208012b300a3a0800608211af00010c8042085747f00005080901efbf0002e0804be3041d848018081d6ed0005ac8036022908000e0800b654b6df4816608027e300177081e208019ab00363483363311600186080954b00205480240b8b64001c083025700014480420874cc30000308060100001308000c70e88f100180800cbb003f6080267d56ac0058638094006c0818a9d000a5c803e040e70009408edaf90000488014081aebd0002008078,
  0x81393f0000fc81160806c550146f081ba080017504d24482fc0f20a4012c1406ec00280607bc000608103210046b08012080023901e4a480120e09e8006281c38c00dc088214b0000548156080003509588080b63db11c002408003f5047a5c80280800bcf02badc803c0368040038091de4003c08034a50038b4804008004ff19d01c801a2bff28001e079dd400040808ec7000c54802cbd407c008a07e4780280080006516e10881926ffe4c001e08012b513f2a8832c08003df003d00804008002dd019380800e02e90c002408176d5000c5c80606e9eb4003008010390019f480840ce6ec00c4099f84004e080ede50001b0807a080358f0102ac80460801e7103b7908026b8e58c001808035e701d77480063f7af8007c0de450001208008530945fc804802bbb4005c0800cc70058c4800a08005e701f2f082540381f800a007ac8804bc,
  0x3b81a40124035274001a0bea500054054338009c08016d31d33f0803c13134801540d79100020b511b000420769dc0066d2190001907df4600194080d8f5002ba8804008000a701b10880480807859000258802a08089510137c480060800649023c2880680800af30056a880ca082d30b0000cc801828578c0002080202d100130808e08004d503f23480420803dcf03b310806e080024b080083300640d002a12c0a0006410bdc800cc080006b025c8082520933a0f00000c80209abba40054080c51b00583c80120803871008950803c031cd8003408003730a3f50804accc01400661f9ff0014e08000e92257ec80ec2e1c9c026208009590018d8802c153200015a08001d305e524800c081239d0000fc8006080094dcc6cd8800e034a3c003c08469e50000348006304d9800240801faf01a140803a080010708001a50f0b4d000808012370018c4802208cca09000018801e,
  0x80046914eb58810201ba1c003a1ae6b000486c534000440335d800540804ee901435080100261f0003808000b3080018d038781003a08012d10050ac801e08004c125671080241b48780066080076d1cc53c8408080029300f5c480020795f8007202a37c001008fc040032084e2ed0001c08064227058001208163c9000894804208000d3041c1080560fa04c00642295e40008596eb4006620a68000360821f0d00010c8004080c0d3003954806603c54000e4089b7f50000a8837808001c9259c98800e080047fbb309c8040c7b234001a032ba8000641b93c001e03e710004e080003523bdfc800c23817400720481780006186adc000a19b3d8011608003d13cd6e481d2cec8c8023a13a91c000e040688000608131dd0000bc804c2e24bc004e3f13380038080b14d004618802238226c002c,
  0x24360000c2f7f18000c1928700042080035b007c74800809c30400280f6804003c72762c005007dbfc005208004fd32fcd0801e08001f308002a500812500aa080290500cf8080de031dd4009440b47401b60800eb7071f1082a00800191019050833c09aab0b000018800e0807225001e44803ca0556c003002d51400160800b5d3f0be88084076bf00078b9c220000808002cf0b9e908006080025f0d938480240802cb7042a4c800a25fed8001408d92f5000040809a080795d008e8c802c91867c00060804945001c88800607447c001e08012af001520802403a13800120804a1d00b9548024080252703b5fc8042080048108007f7003ef900822000003bd7d4c800808588a100002c802a0986c0007007656000420805cd101077c8050041e3c00cc08003b900b354813648f70801e20800acfaa456c801c09e364000607b8700098072b0002dc,
  0x3443c400440911529000034801e0802501000db88010024228006c75e670029608062db0018d4830614d3f8009c080a2f70008e082d40ccfa8000c080091d49c6e0803c0c3348001e08005150040ec800808114a700190c8096080555b007f90804683df3c0048aea254005a08057a10014a08018b8e2100006397bb4000e836b2800060804ffd03041c801628f53000080800fd92636808012080284907a88480060810bf5000b50805808140f30007e0807e080082902c7b4801e08015250042788032080a35500aa9c802e080001d0d4bf8802c537f7001622aa90c0238023c9404be9cfa60004e083143500018480421a43800048187e500040188430003c03700800560be94c00580a1d66f00000c800c0c5f1c001450fcbc004034f3440026961150000608001af2705e4802e24ba78000e7e4cfc0016,
  0x802f6f01e0008372080021d00b88c8032182998001006199800020826c39000104800c2992640010081a23f00230483da080021d0434f8807e0819f430006f4803a09a63800148bfc700022028164002a080fa07005b98805608a73c00660800565019300800a08705400c604aa60002002b120005298a9b4005408091d9009444806044f81401641709bc001201f2b8004228a2dc01020d4a20002e2b0284005602205800a6080007f34560c823c081762f0020ec80100804b5901242c80249be0d4008c080570101d9e48010083d90d00003c808408044510003b482720bc7e8012602dd9400346e7a8c001e05d3d800360560c4007223d0d8000808002330800337015f69009608106af000f64803603aae000040b2518002408014e7000ed0800e080220f00079c80de073208010c0806785003d20802a,
  0x46150c002808008dd99a95c803e08093d7005e888016080226302ac3c80120800089054b28806e20de7400640800095023604800e080173304a248800608710401080807e41003e8481cc336b4c03000806caf000ccc803ebee0c800c405c850009e080002934e68c82460800e1d003958809408106430011a080060980ac000e081ab430008a8802409175000302e0ed000280800a6300f24080020806f1f000224811208000c514ebd8802038cf480046080738d001eb4800c0cf7a400120708f0012e49193c00844fa924007ea926d00018024500004603912c0072080016f3de3f0800ed6b3ec02920805b4b01725080360801af3005c34805408000e908001370b8c15016408017410b08cc811e0800b9900e44880aa08009f71af84c800408231d70003248056080006d08000a70f0d7100040809497003b28800e0801565018584802e0238500062080462502adac803a030a98003c,
  0x5272fc02fe08001d3044b38800e0800dc70050d4807e08008cb73807080226f6f0c00600801c3d0d005c802608046df00e54080040bb48800320260a4010289d55000700804b7703cb70802412b328000e0801e2b000854804e345a30004e080b0bf005f4480f0ce90a4000c8cfd340096080022301e1908016080026b06894c801e10fcc8006617f6dc0006217d70001e0800abdbb8ec480366bef08001e39b16c0008ae43e4003c03751c000c08026c900716c801e08016bd0136d08088085a34f0001e0802a0a0be4005c0348f4000a08004c10138008036080155f14b38c80720800cfb0039f0814a220e24072c04b7a4001e0812d6f0005e8800c0800551ca2510805c4ffe38008409abb0001008131290013b0801e0800f95005334804455536400180800b990255ac802e080abb9005940803e08001f300c92c8012b547a0001e,
  0x8000950800305107689001e080cfcd0010a480ea7fe3a8016226b35c03c60395b8003208043cf00084480722b51c0000c0800c770ab24880160800e090043148012024d3800480b36b800140d47a0000c08010c1001168801808032c9006f28800c0800959018ec0809a0801cb71cacf4807237d9280014080042712da00800c081c6800460802e9d00a2e4806208082b1005038800c080187f007a808076022d4c007401cd9c025e08000b5c309b0828e0800c910016b4821c080c5a1000454804e0f7400001c08003b900d0988044178840001861b67000a603f3fc002412ba6c002cb93eb4003c0800fd90641fc808808000714ba1ac801e080022373ae208056228b5c000a080052f069d20808c080044503707880ca080254f05ef2c802408039cd00342c802c0cd9ff300000480702d390c003c3941c400ae3b796000f00800f29000fc0838a084ff4b0000cc8104,
  0x800e350b725880f223149c01f89ed10c011e09674850000188014080a64b005150804249ea6c0052080113902fc5880120aff14001e18df08000c08012230c8d9080800807dbd000370812c141298001606e394000208000ef03bab8804c07f530000e080623b00034c80a60801ab90008e880800498880028081c35b0001088024080023303d1708030110af00008dacb4000222cf514064a080066501d4f880e40828bc50000e0802816b0f000120801d7b02c2a4801218c28800060806e150025a48032bcc6980028083988001a0808a85000a3c8028081097f0004ec803e0a16380034870f60006299f914005808001991cf32c803c548814007808027d10cb73c806c0a194c005477985c004401d8e40016085f2eb00003080bc080161503fbd88016080a1fb000f54801408040eb0032cc80e20804229058ec0802c53a1e801c0,
  0x80035901761c800c9c7df4001e080004908001f314db110018080006703d080806c02080800240f552000980304d002e60484d401ca2fa85000043a9f98000802a568004c0801733004b60802c0800ceb0011c8805a081715f0013e4804289fa50007c080136d009af8800208010210034c480060807169000668807808ba2b3000028800a08020b9000744805c08013af016dd480100801d9507a304800608b260002401a1a8005c0800b1b002860808208011fb28dd0c819204ced8004a2e7f2401380808c3b00094c80460af578008c080014b0d223081a80806341004f80807e080847700099c804e081d66f00010880de01dc04003001f3d4008c08b30bd00004c82080803c01009834800e08618800060960440024080944f000394809618abf8008a0806601000cd4804e2f0dc8004e396f64002803abe400a2049f98007808000df036c188048,
  0x867040034084c7ff0001748006071bf8000e02351c0028238b6c008c08023530014a481d2cde9f002e808002b30ed84080ec0800115080035b01271900060fcc7c008ad5bcf8003001b3c800049c3d200054080008b0d2f18801808007c316bb5880300802c2f0029b8808a0800c077f19dc801a08001af3bf1e080460e099400863dc898006a28122c013405e49c006c4f63fc001e080224b0012e880842d3e50003a51a91401c4080026b00cbbc80ee1c6b7800aa0800557473f24819808001677b8a1c80b4080676f00307c80a6104a600042080023352a6ac801408011c531e37c80160867f6d000048805c49b6b0001c0810f57000498804408004a9014e1080520781ec0102035c280002080096b2d988c801613b1c8007808016e1000e288008349378008208092210001d4802a36792000420825c6d0004ec809e08000610a04e0838e,
  0x8004272a957c803608003cb0c978080d80800251044430815808007c36303e0829208014712418548020080178d000cc481689d648c00ba052a080102071e7c008433ab1c001e0808d5b00bd1080463de834000c080044500cffc8044080919d00e86c800a0807225005af0801e123c0c004815cc6c001a08002870069b0806408000a301b31880180f3b58002001efe801ea0800185534354806203b720001c103d58002a0af5cc00480806ffd0011f4804a08003977e51508016080087142f6e4848008009f5003864808433a14c009c08003738e1dcc800e080d0cd000a5880b4080011bacc1808058081b979000e70801a0816f690000bc802a0801f67032ac8802a0b627c0028080c4a500026482f62936c80036044e040040c9a5240068721aec0006303710000c0825bcd000118801c060f60000e08044090038fc803c081bfc00247c18e4000c,
  0x7e800002408000350962f880c60856689000094800c143c8c00185b0a5c0088bc5674007808008590a0adc801e055b1800c8080019908013880e80801d9f0011b881aa080008bd0098c806608012cd01d6288020087968b00003880109ca3c800240803c5b000480804a080080f5a70648010080ff8f00114c80860801b59021440801e2cb9e4003c0a7e3c00881f1f640014235b940094084045900020480b6080009701b5c085b202b4740198080083f33778c801208069c10190b8803408173ff0010e080020800679080078b0034550048080305902131c8004087d44008408788ef00003c800c08046d304035c803008000d308000df0131dd00442aec6c00340800de702edc48084093ea91000024800c08157990006fc80260801297003988800c080358f00043080280255c000320b86fe70000048022080c5ef0003788054080184902feb0800808060cd0077608064080068308a408803c6c98a000020db88c0058,
  0x800a57093050808e08000e3011a8480260ee3e80006080b7290036dc802a0800679002be88034038160000251a0dc00a002c1e400124d4cd802885d6d08004a1fd13400423d1ad000120800883004bc4800a5ea56800980851d800900a8aa800186c09980006079574000a080229100e11880140802d9d01073080280800bcb01908080a4c1386800d620393403080803bd7056f9c801801d05c00063c52c000100801d3504fe608026081aef100140c8042cd24700016080037701e0b480022f3360004e080155f181ba4800a080391d0004b0806c325c68000c237a8000900e226000180970500038081c2c70001c08076803394018801b37400300801ec70009dc8244080c2530005c480c6082635f00087080a4080159b013fb8816c05e4d001b20804faf00ff34800c080044378a33c8004178dac0056,
  0x31ba58001635418c003808001d3080050b01dd45001c32dc0c0002087640007c08000b30316088038c5efb8003a1d424c003215878000180a46300070084702d00045082f401b37800021af2dc00de080031d00f8c880100c19f8002608054a9000bec80060dbcd000280802e1f0a8900800808017b300107080a8080080f01a72080760801247118074805c026674008a041d2804d408017e9000c40800437c818000c23dde000c07061a0001e44199c001e080013701342880027faffc004608f277100001880080800f4f00506880a204a7c400420801115005140820a0800f4331f49c80fcb9fd640040445f2c0006080082702db2880060bc994001208902800420800329008ff480060802303004c68806e080014b011044800c080023b0bb304804c07d664005401a51401380800607010b8482f49f720c01a6,
  0x826c810000908008100009db2cbe0804808061b50173f0801008002a1038850804a02af7c008a08002c503b858805e22e0e400a8081b3850000cc82d0049824015c080115f00210c81b00814c1d0000fc811a1f713000900803341006c3081620810c1f00117c8008878b9c00a2081bb1d0000e880068ae0fc001e3a2110001678fd5c000205d0e0003c1eb188002401b2e0003c082bcd300017880b4a09180000a745bfc002c08042890065d480300815d250003ac800c08003a9020b6c801c01bc24002608000c5080010d51d3b900ac080030500a14080680266f0001008000df143f7080087d2cc00016081ba2500155480e6089f161000028805a08002812bb5ec806607caf8014a08005b310644480c0db6cd400be08000c17024f88006080002b1e1dc4801454a3e4014401a294002e080009505b860815c080357700148880180805a1f0004f8840e08000a30800239038e8d0002,
  0x8e47df00002c802401c19c000a08003f5a92810802a080017f0fac1480420801cf313bc18802417dc300054080003d0800223060d090014080138702294082d005ebe0004652a55c001a8b7660003a080020b080038f00bd0d004e0881d130000f0803c59b2a800482a0978001e778adc003004ee940062081d2cf00008883540800151029a40826a1b34dc001010925400180804801001b9c805606bff0002881576000140af745b000008802808001b73fa758800608019a3001c5c8018257b74001210b8880012080d7bd00030c800208cff83000020801c0613c800020804459000bec801c080051701faf48012080e25b0003a8802a0800acf002454805c47bf54001c76b024000c080034704b3cc8096080002b1fb6008012080019927584480a2019e480030522d08001819a0b8000694d9640020080386f0008248010080026900bfac801a08073bd003f08801c,
  0x800665295a508084599f7800064e235c00d202aa5800280800aa90799c8800e12dad4000a0804b650149e8801e593a54006e05ea800196080095f0df58480c8080dc390073648012677920006a08491810000e48032083097d00095880400262f8004808000e3020aa8817a769584004a140e9003fa08168df000fb481681a2fd4000c066e4c002401f7dc000e08002a5009b308006080051100a904800403075c001408556610000ec807e04f0a80040080e43b0001f880200800b5d07872880c478ad700062080017f08001eb0b206d004091be4c00321179b8003c48a370003a08e83c0068081a85d000554800608001a300a960801e024f7c008a8b3e5001960800abd0041ac819e0840e71000048807e0802063014ae480440800c77001c04801e0800ed1050248845c0800dd50251b0800608000ef080015d1458ed00d008144730002dc80020800065080015b08ecc1005a,
  0xd1ee000a8813b70002a0a0c140008080531d0028648058d3fe0c00ea080642b000918801a080788b001924804208210eb00007080180bb880001608020c502c1b4802a0800883007200801a080c38500070c803c0f68e40108080819d01111482801f878c0060282e4c0020080031302a184803401fdf400240803c7100c7bc8032080002b080006d066051003657b134001001d634001e09847800380682d80060073bb8001e08128390001cc8036d50eb0002e83016c008030847400040fa68c00125b8df80026080e16d00155c80040800133065bd4801402a96400a203ec4801000800527128838815c080011b01f9b083dec490d402460805c1d00f438804408002b308002dd01184100180800653b56910800a1ca01c000608031b1000ed0803c4f420800b606a1bc00460801981001e008014080043f004268805a080016f01eadc802a,
  0x805e07002ca0800c0800dc9034a5880aa0800223064ba4808408314c30000d482a608000e90800239085ca10252080003509163481020a25f2b00000880240d5550007233352c00580a611c003c03d02c00a4080297500059c809408006fb05460c802a080044fa646a0805608003fb9d1bc480b20804dc902a870801e08001c969801c801e57946800422378ac002ccc7c24002408016f7005b3c80220801c130053d0803608019ab003474802008023ad00563c80184c0a9c005208006790c6ed0800c16d9e8001e0809f95001a94801e0802db303c2a0800c08012470255d880605952180012080fc97003a7480f01a4324028240efc000020c834eb000004844ac46d78001c0801d690071d0803c080a7b9000738801a0fa62400723b6da000960803d3f00c5548004a74f240012086358001803f888004408011a70028d0807808004ff564da08024080027710fc88804602490c0036,
  0x946160003c0800b9b03df288132080095f1e2ce4807c08007b511c874805a08687ad00004881dc6c14e000788ff4700084080049d1093e881980809113005e288214080109d0474f08002220bf400521a8428002408001c10800503019321000c052d8800060801d5d0020ac800c0a044c003c0804fa90013748080878d74002244e66800140860221000080806c08000e5011b48816808006cd00b108803402dd5000e40df81800e008149c5000d8880b8217c680138080002908b7b8c1bc0803ee10005d080623a975400e8182e74000e080146f022160800c02f9180064180000d3a2f008044080ff5b0004e8807e0354c400b4080210d003284815c0802ecd06ed4c806402d86400ec0838e1b0004b4802208000a302761880626cfa84005808042dd000b1c804808007373470c480da080060d007340805a08039950043c4802208028d907d08880306df038003e54362c00a6,
  0x815a990001c8808c1cecd00162080015d4be75c80220801c45005538802a0803b450613ec804a3b53c0002808016452c847080200802f4d082cd0801c08004813599e8800698886c0030889c2c005c0d55cc00300800a751c252c801602dd380072083bc2d00015c800e08001fd03cbd8800c049f1000be080011902f5748054080abc100aa9480541a358c0168081cbcd00039c813808013ed001854852e07fc38002604320400540800161014cec8006d803e800a6080077910ee34800e1b866000100801d230123c08018080023b60afb0802c08008a5983bd88012168884005e0814b79001ed8800e18ab3400060847300040080114505c73080380800139080050901ebc1000a0f0cb400140853e4b00034c8054080063d01a974802808006cd0026648002420518001802d6c8002e0800757005514800208009fd02d308809c080914f0004c08016080090501674c8036080259d0789188044,
  0x80004f049a4c84100807b5f00ac4c800a0261a8003808000d39d380880a60b88e4001208011a5002da880980836f3500011880040c3d50004408004e1008ff8800a0801cb70082d4801e0801b4700c438801e9d958400080803079012a848004147b1c001a027d30001c08015d7179d18802c0876ebb0000e0806010d2a0001e3309d4002e780d3801ca0801fe7005a74803c08005d144ca0481c20803a6701cf5881d8,
]

theorem S0 : RSFrame.seg 52999776000000 52999776997906 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500004114410005115415144511545554144155510545551445155114005104455551551554555555154515545514555415554515554555114545554555515555554555555555555555555555555515555555555555555554555555555555555545555555154555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555545555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999775991808 0x0 D0 8060 = true := by decide +kernel

theorem F : RSFrame.finOK 52999776000000 52999777000000 52999776997906 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500004114410005115415144511545554144155510545551445155114005104455551551554555555154515545514555415554515554555114545554555515555554555555555555555555555555515555555555555555554555555555555555545555555154555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555545555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999776 * 1000000 ≤ n → n < 52999777 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999776000000 52999775991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999776 <= b) (hhi : b < 52999777) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999776 52999777 RSData.cov b hb hlo hhi
