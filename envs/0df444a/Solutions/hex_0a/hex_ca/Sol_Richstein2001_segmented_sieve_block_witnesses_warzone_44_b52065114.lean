-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065114
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:46.870488+00:00
-- url     : https://prove2.me/submissions/d523a911-f76d-4ed7-90f2-2d54f71fb293

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065114. Every even n in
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
  0x304e0401b620a07000420800db716f0cc80040808cc500020480422d5220003804ebb000160800ad900414c806008003970106a4801e08009490a8dc8800e080276d03afcc8042080176307158880100803b81000a98800e0805b2b004e74802a080017b01c4f8808e080432702a78c80300800083080010d62a9e500140804d1b00ca9480040d5864000e07ca50000408034bb00046880f608000471068fc808401b15c00a23b2e3003e42b1e3803fc080236b006cf0800205053c007c12ac74002c0801ead0016c4801808003056f73948028605844003208000e50736488006b90cfc004c082aa190005c48008040afc00060b8c88003c080a6ab003e6080220800125080017f11807500328b36b800061ebccc0052478b78003e2c3e94009c0202dc0078080534b00bac4802809bea7d00000c802c080ac9d0014ec800c052a2c001e02c1b8006a0801c33036204960e,
  0x800abd00c26480500803c7100072480480ff35c00400806b27001c74807818c3e400300802e7f00069c80060815ac3002e508024047058005a2249340026084906300003880524d2fa400060801f391190b8800c0803a7902f64080a81664d000a2081159d000174800208029e3018698803601b8fc004c0817195000114801e0803880060081b7ed0007f88090053fb80078107da80012080050b02a11481b0088ca010000cc815e0abed9f000008841e03b3040114386d9c002402547c001208085a9000b28800e096f1c0006591f2000240b03780042039094003408038ff0073a48008cd0654000a0802e3700e4488014080035f08006fd0077610018080285b0866b0806008000430b29d0802208350710001d4809c081ead300030c802a080e14f0044a08038d7ee1002280e506002dc06f548001023d918001807fb1800323a2dc4024c,
  0xdaf1d400f00800065028bc4801008013690025d4805408041f9000edc807448ac1c00160800b1b177b4080500406a0001e08011830d604c804e0aef4c5000008800408197590006c0803c080add10013088038d5e15800285a9be8002008a5089000028801c0b2230000c08013f905728880680b62a8000a0800aab05361c802408000d308000e925731d001408037ab000e9c8018081363f000614805a1c03c001200802a4f01a60080600819c5b001b4080ac080051b0065b88108257b6804c20802f7d0061a48296080017b044a38809a08017b901113c80420801e0b008b50801a08006ad35c35c80220af698001e0801fe1001b54808008019a900e2e4800c101c5c0042080009d1bc560800c50ed38004834e778002e0da6c4000c08076db00089480200d1f6c0004092b74002a08005570e91d8801408008532074c080d211be9400a80bec5db000004814468136401b01125ac0004,
  0x14d82c0004153d5c001a02b138001c0808d710028e08104037978007c08022030275a082280800de51c14f081800827c17000330803808003fb015aa0801208272990009648024a2bcd4000c082258b0001cc80842279d400a6238fc8009802e6a8032a0800a85018a2480304833a4000a08002832aa95080660800e9b0016bc803609d964100001880560801159035bc480160800301080035f0168c1006608019b105c5d48008021c7c001e31b53800480817abf0005088036564f3400ac08000bf0259a4804e0800bcf0062288032080089f0021a480280253d400fc031b3c008a036978007e01bb4c009c08378400b4080014b876c0c803608f7ce100003080080cce60004202f6440040080110b0040d480380833acd00031c806ac907f8002408009430b379085d002b95001d008011a7028570806a187d04000e080401b001e208070080259705d5408062,
  0x9ab234001a078aa00162080e29d00194c800a143f28002401ab8000262376bc00700803c5b0014dc8008080162503cb5c800a08008e100b550803c080a00d000c7880740804091000470801c0803acd040938804801987800cc05d4500146084323b00045480d0080471700c00c8434080815f00572c8096080035f00daf08004099af8001a080072702b45c800c09e5501000014800a0b39e80018080cfcd0032e8809c0800d1f068e20807808002ef01f3b080361571ac002403a2b4002c0810c4f00480480300800f7f0013b4804c698544007a0801e2f016e68801c047dc000140c79580090087e07f000068829a01f59401080e4164000a0800b930076e0813808079570008108198080127d00d080832c01b0680022080085d001c14802c0c1844001608000df0269a08036080022300e0dc801ab852c000a6080161b078b048018446f34000e081d03b000608802a,
  0x8030c701e97480180b994bd000004804c08009fd0588cc80180392dc005a0bf3a00026090ead900001c80820804a410027308260756d9000ca080014b0ff0fc8044598ea4000a080038b528d2080200800397003fe08064081e84b0002e88062084dd3d00006480540803df30570f480360802aeb06890080220e3e14009209cee530000088190081c58500022883868911c4001e080a6e70036b0801827e90000100811401004560803208001af080027701d2f5001c078dbc00380803c3500064c803c080e8af0005a4800a87c5b8002614f6d40028080204d081774800608002ab080052f006961004201b87c001e576ba000262366b4001c080a1290001a480180802531009bf4808608011a10cece0846208ed25d000014822e48230000060802275000d4c801008001c900ba54801e0800e17033e28800e08029bf029c2c805e0329400006080856d00339c805408000c503f744801e166cb0007a085e02d00008c8004,
  0x32660002a080035f08008f5004bc5001e08065ff00125080400834447000090803e08004b1266a4c800a080007108001b14223410014080152508a0e880300804177001da88022080368f018864808c0769b4004c08016e10094748014080292108b3cc800c08254290002bc803c0800943019ba4802a8b9bc8036c08089ff00236080e808003df3c0c3080260200b402ac08459c021004531c004012b7b40068028aa4003406c87c004e081173700049880362ce43400020801a4d023888803c0804483002570803008018e5015410803a0806fb5000bf4800e08310df0001a080220802b3d00e0ac806008004698d33848168080312d00744c802427179401620800751002dc0815230b9cc019608002f50093f0832c07e608008205e95c008a0b3280001a5a310400f0099768300001c80069f06a00046355e6c005008019db0154dc8016080299b0074588024cf5f400018080473503bcd08062,
  0x8025f9005d60801a0c1d1ff0000048030080a1fb00095c802a080032900cea880820b58cc000e01deb800827bfbf4008408004e1065e8c800c080031d0071dc80420814ed50006f0805c0802a65000b68805a2d224c03220804729003f0083000806317011d00809804abd001e00831c2d000070815c162d58000c0800419800140803a05de94001208719dd000048804810000ef02d1688002ca395400160800e8f20fd48802c0800bc30ffad080280801ad5002f4080ec36cc6800a608009230085d4800e4db00000464ac9f4005608099bf000398801e08009a34b36ec803007b514000c0804a2301868c808e080109d09181880423b90c4000c080017507fa9481b808011ab002b8483e208ac5d100001883960800301080044900a70500c608000e502dff0800208268d30000a4804c085acef00006c80020e5150008a415c34001e0808245001480801e05cb0400460800a670b0148800c080005902dd208020,
  0x3346400460803853000f78812208004bd534a1c802208012710011708032975d0c023a080017f3c9e68803cd17b0003a80800d690019f080526cd8840012080004f054b2880a808002a500cc18802a080001708000ad0cbf35002a01e1b00042239d24007a08007db00444880300f7c580048080116f00287880182f1ad8002ea8a50c001e080164505c1c080b6155d94005808000b30596dc808c08fb51b000014804e080bd8f000cb0803c0801a6b008158804c0197a000147bd448001c0800071041580813e080029300945c8008080035f2b0b5c802208349a3000270803e080d6d900173c848408001cd01b8dc80e60800977ae14608022082d9770006b4805a080e7c50009a8819408000f10349c080ea06c2d400240800bb7002e34800a080088300fab0802a05049c00020531e8007e258de400b8604b3c003e141f100082080020b0c39548006080006708005db0279c100200251800010,
  0x800dcd073f4080180c6410002808007f7092940804208044d70115d4812205dba80016080061f00515482240800b29006b0c80220800043036fc08024be9db800680ab049500000880940800029097e0080120800f430274bc8086091841100001080420698b40024080008b09bbac807613aa4800241a565000420721d400120800133080017b044f2900ba2d19a4036608007ed03ade881805c22a800440800b2d027e2080120a6cdc003c01d5f4000c08011a10011e4801e0851b0007608043e700375c802c0800ad9238814800c080095f8e6744810e080044902cf78805408021af088a3080660801a2f0021ac80300e17b401a808000a308cf34803c118f2c000c08010a30add6c80620ede80005201d97c006e0a6a000006080008b080058101ed35002208000670271b0809c0839e11000438800e0846d9900020c8030080257300703480640800419431e8c800808004a301f34c802808001eb034e5481b8,
  0x80c8ef0023a88060080eee10001d880cc0800af11e48e0817230486c009e080018d10c48080640802a2500caf880e60800a49012b9c805e034e30007403b128004e08a0c400280800269022224801e08d3445000060800c1a5428044403c480000208033f100099480d20650a8017811e608009e0834d1b00019c803c02e54c015039f6640012065330001c1d8b48000c0802c1700066080080827300076020604001e0800e7100c2e8802a08003370e1474800208410ed0000b080100804e9100045080020a03ad900001480660803d3f001a60800a080484700af44808a0800a7f00322880360435840416080121d00f32081fe0cfbfc01920800265025840801e08e872100002c804208006552b2400802e0809b35004cec8012221e80001408003f1328c58807626361c002ab5ca28001e0800bb762598c80120ff348001e08014bd0169a4800e325de00090,
  0x1ab5340040151524001a02d2b000c60804031010e1c80e8056ba400fe08008410077f8807c05fd00005a27d2cc000638c040004a2c74c4001ed20130000a2c1b1c00500d2aac00f05b2424005883e35c0456a642800012281fc40032080094d021d88803608b6669000044802407dc5401300539f400b608039cd0004488030080013302e22880ac080048b00d2c0801a08021dd067994803c55ce04004807670c00a606ddb8007803c1f80246080024b08003b3019a65003214b798006c10588000f6081381d00029c80a608083b9004308815c08039e5020130824808006a101c100806c03c4d800360498bc0094079ecc00a21103d00008080094900bb40805a0c29697000004806008001bb02724480167cf920003e01b55c004c08003e5014a548014080183b00092c802808b4b83000054800e,
  0x6dd81c008e08040eb045bb8801474bac0003608008dd09e524802a07a08000349c4a8800120803aa90005dc80fe25a368022c727c2000180801f4b004e90803016f9b0004e3e1da4002008093430013948030080e97b000eec801c08001af09ede480660803bcb00933080cc0816da10002e8801e0381b401680800c5f00150c8012080003b190db880fc0837ce50007b081080800853030600801e080dfa3007b3c813808e83c00120801c99002b5080f2080035900b8c4806c11855c001e080526d001af880240807441009230804002a9f0005c08017ff277888802a2834b4001e0802e93001ca8802e0800b9308358c82a20800d2d00488881ba0804c79000984811c081336900091c8142080088301cbd88048178398002021f7a8005408005170c7120804209d78c000a08003df006498801a082396b00008c800a0801a51131a00800e7a9ac40006218428007208008db001e348078,
  0x80062b1103c88022080042501d364805608006f701dfd881ba9c441c027c01af4c00a2080008903ed78865c081b4250001608004080fd97000c7880260801ec71163a480160800ad90061e080080a3930003008005d500a0d08042080c49100200c801035e65c001887ed84000e080002b08000970e20c1003c08005ad05f96880480820c950000c8800a08101f50001a4817606ec68000a08008cb101f34804e080063d006318802008019b1003cb88040080b50d000588804a031d84000c19249c001e16016000540807eb9000a58801608015d70079a480c6080092b034500801a08000c70bae748118081a25100033c817a08031990658c8800208001eb059264802e08003d70062e880120800be9020d2480a404a60c0016821eb000bc0800167025d1880820a9055100000c8042080a2290009f08020080351d005ff082d0081eae50003708028c18180009e08121210001348018337684003a080143304b1e080e00445a0022e,
  0x801ead036df48028080136726aabc80ba081b1b500027080366ff2c400440a51cc0058080ce9900219c801808000e50800115023ea500140802d3b00054480280867765000084805c8dea44000636ede00012c66964006a0801cb70373f8800ea01c9c00060802ed30065c08040080353b00054080380801fe1005390801c76d868000c0800ec3001200801e0801d23000d748036081763b00013880020800871012e6c8046100015b30b178806e11a88c002a0a404b100000880820801b3b001b9c800c1ec9e400a4080307900103c805a0802ae306a48085a6148e4c0202080018d00a3b0808c04c3b8001e08086cf002b9c80c001de8400042736b4000e41ae1800840800ddb09745080040801b55040458801e080014b02eac4801a08089810039f8801c080082177ce80800c0800133158f88803c08021d70ebf5080de081abeb00039c803008e395d00003c802605d1480034033720000e080da5900074c8006,
  0x80025f08002e7047a01001808000a708000ef35de7100360801e171669d480026d0ea000a810000c712fd1080a8080003d08da40802a0801ea1062bb480342d3abc0050b134dc00040c900c0066039d50002a088e9a30000548030052ecc002a0805f990015d8806608b122100002480140807fc300493c801e08002cf0707f8814a45439c027ca70c9c01de0806b390065d082ea25d9d4001e08006cdb66b0080040801951000df880360800c1107be3480560c00e0001618c7d4001808000f148f80480263ad6c800280ff918000c03f450000602268c008001ec74008208041ef000cc080a40801181000e08804e080086999b77c803c0e28c4003408001b10772bc805608005c90650f081d80bf9a002fa0559a403a805235c00500bd711300000480660800a1f0019f0801e083a24d000154800a86fe20001208005cf006d1480147f224400660802065010568802a,
  0x9243c00120301f8008c0820dc10001608048080022300ac308028080096b00dd4082b20809017006c0c812e08166e1000e008010a1c0a0002c08003d11c6fb880840800b1b001e80805e0820e610013bc80f61d002800f008010b10120a8800e0810cd5001c3c801e0815fa10016a0800c12ae58005e080268f011e8c821601c62001d0484100004e03d2d4001680deb80026080141b0257ec805a080ce15001b08801839a498000a0abd0ad00000c80540800599ae5db480020801541000e38800c08004690120b0801208002cf1c1e34807c08001eb02fcdc806e08006ad0027e8813c0800f17043bc080840f5058001a88b44c002a080366101a270803a4dfb44005a1804f800508abab8005e5bbfb403020800e7d7292d8820e02564401880801ec5002684804068a654001e083258d000540805008014991a52e0807808000c53870508096080c635000bb4807271e1600010,
  0x808f69003a78801208018d102a644804e08067510003988040628b48054008054c50038288204087413100003080f6080017502c6dc800295d2e0000c08039eb009428805408000471f2aa080060475dc00220800bb900ff30800e0805beb00155c8042045550005a188b640052084e353000258808c7b3a400036044dbc01186fbeec000608a6943000078801802cec800080710c80048080103f0d9c58804612fa2c0030259c44000208009adb32118806c7f9880002a1bbb8400180815f6b0002ec80a2080071f76dba880a808278db0003c880340800445003c0081406957800292080017f00d98c81400832137000094805a09b498007e12266c00a09cedb400a4080008302bf4c800a0801127017310804801d100001e08002c561dba480980800745007acc82e6089b7b3000018806e0800337005584802e080014b091410800e8dd1a4001c110c1c0030,
  0xacb2cd00000880100800ad9051e8880420f5c6401040801cb5151b948040d47bac0020082532b0002e4802acdc3d800940cd9b00144a53eb8000808051f502a028808808072c7003d388020080051b002be8813824e978002e761bbc00606eb0d4020402a1d4030617a8880018266598003808018711a9678800408041f902568080200800335ae1640803a0800a215af48c80cc0809ce3000c24806608024af066d98806208007eb0ce7ec8010c09264002002899c002a080844f009550801e0807ce50015ec802a08036370017e0809c0800a93701458801c080006502a690801a0805eb7002efc80780826fd500070480960b33e000820800265022f2c801801f4f4001e0803e5700891080f04b8f1000748f80e8005808000831182d88012080289f000924801408012b3000eec8030b55164002a083004f0003e8800a0800425007bfc800808019150038d48046083c8f30000d88038,
  0x3c090006019131001020d838400ce94c490004e0c5be40012b169d00030080c43300101080040800089653418802008081df0001d8801c080292305c7f0802a1e357c012208000a308001372fffd90196a7d30c000e08082fd002ed080180837bf100016080180800ec300ba108024019ef8000c0808735000550800408314a500013880120804de1005f9480240e537400022bbda800ac222c0000920801d23009bfc83ea080077300b10883a608016cf19f914801a08007b515be18803010000433d1f1880360300f40028060abc000c08007bb00564c8036080462703d8488054080166d102b4080600800779004080804a0d983400a60800dff074160800c0da4a8006810dca8004001b0d8000e0800647006c1c802e08011d103b640801806e310000608006d3005484802004f754000a0800c410179d080121c4c64000c08000530492b481020804ac3000ed0802c,
  0x80671f00109080160f3eac001208003f10196e0803e60df84001208054910085c0802234bbf40036024d5000c0080021d014af080aa080026b0104b4873208084650006e8802e080b729000ffc801808014450063fc801a9924e8004c0802011144a80800608000d33c747c80801f1c3c0040082b14b000684801a137240002e031dac003008001c1a3bb94812207d540002e08001f718735c801a0827c490001f0801c08000e906caf88002aae904006a080005908000e329fd610036080aee5000144801408227e300010c80060803a13000c80804e18472c004866592c0004080045d0ca1f4803c0800047c298ec80421c4490003e92161c002a03fb8001a20801697007524812807263400d20339f8011408000a7020ce081e4591228003e01f2ac00040801087019eb4801a0811a4d000460801c080050911539880060199bc0042080010f035b38804e0809f610098f481e6,
  0xa589c005a3bc728002208089c3002304800611ce0800025a47a4005203ba900020581e1000c40800a3d01cf9882b4080031d1867a081ec080166f2ca188830008007cd2a540880820801ff310479c80de08000b50282788012100002bc3b3dc800c08287f500048c808c13c40c00460800161018d68802604ec44004c2653bc000208000fb022c40800c08028970026c8807608002232b5e94801406d4d40040081189d00051c804208051cb00735080080800923a0a18080608effc000ee088b19f000024802a080bf39001a1082840d188801a409d3c0039c0a7cead00000880a229659c003c46415c001823a79c0046022710002a20c2a4005a5e6fc8000208019310020ec8058080029302925c800c0803c4301158c80441133fc00340207e4005a08002232df6a880240801de1012ab080021fbd64004008035c300c8048014040a0c00ba,
  0x805617005200803c0380c80012126704002ab91c100096020fd4002e023928002c0a8b900250daf49002d6080388f00120c81340c5164023a0801a110c0cf8804208072670013f4802e34b5e80144081e1ab0011a08032080118d16f64c801c08021d70b022c80140801421001ba480242a5bcc000601df98003008011c316d428804c2911b0000e08f744000a08005d1344fa0806099696000480898500008080006b265d00800a081a5e7001674802001c0fc002a021f28053234f32c003c01f0d4035020a47c002203c4f80026181e8c000608e0acb000040800aab22bc00200b2c3c0028080075701c584800e028b800078080045d1633f080224243a40036080acbd00066081140338b800680800dd5179d8880340800d81075780803c0285a800080802659003878804807cc880036,
  0x79201c00dc08039250035dc8044027094021c0802597032b9c83001bd49c009608011831b6d1881380801e89000878801c04c590006c53fbf800321afbcc003c36801400160872d0003e0801567035f24800a080001d080009707c081000c35f2f80030080012502de28800208079cd0041ec80060805d0b00971880300807a23008e4880a0562a58002414f610004405742800160800bc30f0ad4801829e05c000e0800907020410801cb67fd8005a14553c0078132fcc04e608008152510b883ba7712f4000e080011b00da68800a01be4c00380800ec30261f48174368b8400360802ba900bc00804605f19c00500802b270761e480580806689010d7c801a9aebf000040751c8002a0804c4b000c0c8060226dac000e0800cf1002d388006059e0c001206e3c8005405312000300801727001b80802808000fb04cef08098,
  0x36c1380042080026b0d5ce4808a08005db038df0805008009e324d03080060805713003c5c800a08055d9000ed080540801ebb0010c88066030c0c001a421f58030c08016c30073f0807061f5f00020080247f0008b081661d328c00240800259d7f9dc81e00800ab51ff7dc80f20859d9d000118803a0b3a840032166e4000ea08234b30000ac80a202b14800900bcb58014a0c03a40010122f1c00060f1ba8000c0800ef90805b0800c9c54a8002430cc3001b80801f49152020839c081d5eb0009e8801e733474000a080881f000888801208001d35ed4248014082b14d00082480580801693000b7c803ca16184001e037c080012084411d00009c80840800ce302a3b481b0080059f01616480d8080ec5d0001d4802412b10c00141ab30c002808009850018b4802c0d21c400060805ad3010c2880f40800a130901e0801401d978004008026270130f8803e,
  0x820665000078806601a88c00060800dd30368a08024080d343001d58804202fc4c00cc0846abd0002c4800e02662000fc0801cb5098fa8804e03c43c001608001c10e77208014029608000a080035505ea4c808a080032b1de710803c01de380072b78ebc00da0825add000140833c93455800280800565006fa8802a06714c019a08e3117000050808a245efc002e1b34800030080003b076320801e0804bd90093b480303244d400542cc55c002401fc5c000c0802dc700c90c8006080155f001a70804a081495f001ad4802a0771e800240803761006040801c0f96a80050080c005002548846e05cd7400100800265123804800e9f15d0002891590000480800125080064d00e251001e10c0ec006e0364b8001e08000df05c27c826a04493801ae080275309ba9c8038202b5c00281b89dc0020058a0c00584bce64005a,
  0x81a593001d7080727a051400ec03817401060800089080023301fc990072112c74004ebf7eb8000205bf9c001e080529d00c5188196020184001868610c055408074e700955480246696ac0030082ba7700011c802ab2ca4800ccb1b9f0003c1fe77800b80334080020080a27d00222880360804d830006dc80220802d1d000c188026080ce93000b548034086ddc500018c80020808f6500aca0801c08213e3000228804439ec20008e08050b7000c9c80060700980020080766f013c18800a0b205c00120800029080004fa58f41001a080013908004d50159ed003008ebf9d000044800a080146b09eb0880ba0802ff500ed84801408116c3000be4805a0d026800400e99b8001e88f17c004e0800a6300ed3080841d7378000212bf0c018670c5e806180a75117000008807c1cec90000e0808d010004fc80120804ed10007d0807608007e1003c6c801a080312d0024b0804c,
  0x99026c00160800277b2c05080801eddf000401c5810022283bac40066080d1570083408404656a680018036fc8001e1cbfa4007608000ef080025101a5e1001808001c908002bd0299d1007e080f8ab005c9480ea1481a00008080121d0821b0802e0386040020c9890c003a128340000c080841101015880140800043080020929e00100660805c290006ac8042080bd8b001a308048188c60001c030498006e08003f533af9480a2080107b0b01f884148518600060080080f0155e0801604256400608f3364002a08000d30a956080486f41d000240f1008003e789d94001c08462400e6180ba8020a08012531bacc4819808079a30127848100201fe4000e0800737038858803408001a300d9808036bc8b8400263ea4a80010081b66d0016988036080473901605c805c08064f100a454803a08008bf0039f0802408002236fbbf8802a081179100120c8012,
  0x6f4ec4000cca8fa400660807d63002680801e0321ac00d0080041908005a700708d00f00628d400260802cad0005c88022080015b29a69c80060800a1300214880960800d2b0850d4803e08005090a1c80802a0818b530012a480a00807bfd000d2c809c85ea440020085da450000ec800a08684ad000060802a08000610305f480240804d2f00083480120801549000ba080c06d416000480801cb70715b080e40ac2d80098081295b000178811e080084106f9e4813a0812b6b0003c8803c080078d031a308046204aec059c0800ce3086474802a080005307050880480973e8001017098800181b8778001215b3dc002a0801ea10039008038082e46b0003b0800a52161c00200818c9d000104806408000c101629c8026a9a2d800f601b85c00a80802c170006dc8016078cc0006e0800517271cdc80040800779003bdc8006517830004e08b8ea100006c809215bd100004080078b017f288146,
  0x2c6010000e08003f14d07bc80520844abf0000f08020025450000a08137d50002ac80380801bd90033d4803c077c5c0028a1670c0002080008908000bfdb3621001e01a19400de0c22e8001e0800d8d63a2ec803a083456d000078807808afde9000078807828000055a6c488162080008b0915e480082467fc002408078770015dc802a01f5b800400800bb700a00880682a9ff8000602e9940006080070924ef0080d25eda94002a6b9048002a0800827010534814808026c3010524821c08002f530d9a481c208006bb00943881989fb7a8006ec59fcc005a4b4ad800ca311bbc0084b2a8140078080fabb0013d4804a080092f0143f8803602828c005ad99df80076082dc1f00056480140825469000064802a0817945000b00807e08080e1004b7c800402922c0030080076101a694804e054300003808027af000bf0819e08000ef0475c4849e08005d103ea58805a,
  0xf08d0002c0800175080037301acf9004c0595e0001401ad58006609910a100001480b808010fd0cb51480140dcafc006a0801e0b05e38081340a4f4c7000008855c082aa0001408092e7004678803408009c700d3b0803c08062410006a880260935a91000014806605d1c0001e053fa4025e080058f234578806608002dd08bcf4803c0824997000d34800a3a11f00012080003b554b2c800e08cd50000a0800dbd01f584804e1800005080001336630140500821c07000e60801607d8ec001408276fb000304800a3fb508000608000df0280a480600804e2b00057c803ca4b11c00260801f51002cc8800a0badd4002a0800b5703ea00805a03b97c00380806e75018fec800c085a1df0000a4804e0817cb300048881603659b801e20813c7500022481365823d8059a08005991e087c803c089983300006c8068661acc001e08001250108808006097d6c0048a1764c000cd822fc008e,
  0x8003fd0155b8801214079c00c02dd854009e080025100aec8800408001a3010e3080246b46480038063658004608016ed0045b4800608011d705352080024988bc00e8080c18b0006e4803c09f4bc00140856cb9000094800a248aa8000e526504002a08001e70183f8803408005b3062b80804e080067933c8f480668d47e8004808037f1000a688074080014b0618a0801644000400c834c0ac00dc409c740116080009d04970080160816ed9000b34801408045530042ac802408010b1007d5c80660197a8025c080143b037c208074065518005e0800ed145bc64838c0631cc000ac260100006274ddc001e0ee0380068083b73d000058801608012710ae60c80140825b29000d7c8040080448f000a2c80d284858000020a67fc000a2c8d28003008004eb0031088014080006d58e2e080783a45f0004008032ed019e3080840800649014dd880cc,
  0x9269c005a08051f70347e08024080259700348880421196e401a217c5b00048080033d506b80803208010c903370c80121c11e8000a06699c000c0801b6508030480120800b2d0ac488803233beac000abba0100014080602300bfc8800c08007cd0052d08004081564d000888802c7bc170007c080599f00073886320832f21000194812408282130003848036080202906078080742d43a80018049d08000408002d7016020807a04234c003c080a54300035c801c0f488400cc085dd1f0001448012da7f000002203abc0010082d133000414801a08002e763866880280805cbf002da880ba08001df0e7cfc8014024004002a080a1c500021880940824c530003c0800e080187d00149c807e0800293080037701d3f9004e8fb1fc001e08053230056b080180fa520001c0811abb001c988012080e4170002c4802008003b3b068b4804e0804e9500210881bc0800515011c90825e080088300fddc844e,
  0xa94c4000c08191e10001a4803087381c005008a4113000034803c3d13a4003608040eb00e798804c08277c1000d80836c0801835001c088008225118008a08071d100409c80a2080430f000440802a08021af0023cc8010082895d00021c80620c2fc800360beeac010608000a716983081160800edb00519481360800805a6d56880f20229cc00280a9a71300000c800e13ee1800341647c00020080307d02c900804808016af01a8f0807808000a302f480801c04dd1800920eed0c002208005650061e0807817f130002411f5c800680803ff100e158808e0587c4012210665800a606d9d4001e21453002ee0800a21024b1c83f003dfd4002008019ab0a72c4801201f4b0002a420b6c00160800cf7023df0801a047b9c002a0c1b880078033298004002aa3800440800b5109b330804c08004a9004a58801e0810f330001448014,
  0x2e987c004e070a5000460815343000114803208a800b00002080060821d150002a4804808052b10025e480160213780062080521f0028b4800cd9f89400160a8c9004e008003a9008730803e0800fa3032fe4809a080135702b9208110080008b5a898080fa0e3ea4000808157c10002d480460801979006330805004b47000280c2700010e01e84c010a32105000400619500068448480003a0439a4001e24ddd0003008000e508004bd013a7100201c8e5000480803b1100a420806008001e708008c300932100400eda200074080020b073ec88022d56b34005c02b8640108080091d00237481080baa29700000481c0080006d0745a482c008098150001dc800a167fb8008c0801c0906a3908006020044009a0800f29049470808a08f544010287e3580180080152502d048800819d7e80024079d80001e080e005001e3480401387bc00d8,
  0x80150500110c80240800515d7e3f4801ed529080036081be2d000e548028081522d00057c80061cb6600032065a8c004008871c005a0801849002e38800e03b7c4001208e546f000028809082785800040801c2d009720803c080151f0054a88072079a34018c7145c400f20800d8700e308805485b5e0000608170e100224c800a7f6d40000815e8d0004601b78c004a0806943000350804e01a39c004612004800621c9c94004208027950006208046081dacb0008dc80c80801ad50028ac82fe3d0c98027608042dd00954c802ca389ec00360800dd50450088052080f65300012c80de08001d301174880fc5eba80000e0803ed700065c8046255a980014080080f0b5c90809a080432500f69c805008082df00969480060800185080036d04f31100180800a61599da08030080008908004b106a7c1003c08000470d2028805a08023e301679c801806b96c001c082d8d50003548020,
  0x8001cd4af1e4801e0813cbb0001988014080006d080008321a6010012080157d2df134800608027730035f080a0072270004a080041b0149d480a80803bcb0010cc80d00800335044d848218083a85300050c8028b9d27c00080800b0300176c803461ea1400c20801cc90c6770802201bc3c01680802b7b02421c801a0804603005f188010a460880008084041700026880421315340046069a6802f0705f5801c0a10cb8001a03ff94005a08317dd0002c08042080050b01537480400807f1300e7fc813a0762880052080143b00272481b808531610001f4801c044c4c000e0719200016081533b000864802c080353b03e78c80220268c8002033537800780c2288001008004c701cae8802c0d84300028704460002414c238002625657400880821f5300009c808c087c2c0118957d4403a20800329080033d01821101e608010870056f4805008543550001cc806c,
  0x5e1d80010ab42a8002a1abd4c00140818199001dbc803c080020b02fe9c803406a14c01b2167ea8005e02ac6c00920802a1d07d2b8801008025810050b8824e08030a90691ac8454a7433c002606ecf80012507a64005e086928007e12b064000e08001c9009bc0801c01baf8003c1338f00008082a79d00010080e8910050000c0954780002062fb4001238e6d00012080004377414c801c0800623024bac80360800bcf0c6708806e2bd8f4001c0800097080014b163f150026181bc800fc0800119054290805a08310a5000064803a0801e0702c6b880fc0800283014eb082580800373015900833802e99000120850d230000c480060801ae3084220804c08167b3000f48800808029a70089d88012080ab01000ab48018ca2f140076398b980198081907b000348800203c224002a7ea67000400295b0000207475c0004,
  0x82cccf00036c81140801d89084e1c81f87cd2a402665d4fe8006023a95800e808053fb001ba8802008029050025d88006080332f00129480348c8c1401b2904640003608007e101a0d480282833d4008c974ddc007e080bf0002e08005d52decf480b447e2e400260803daf00a5e0800408045ef046d588002024934005891fe3c003206e5c0002819f8f000145c9578000c0f377000940800773003d38803208004b100808c803408001c904b1ec80560800293059a10805406e28800fa02543400f00812ed70005ac83aa0d2bc003f408446bd000048804a0800da3096d4c807008046df00111c8014081626b000b2c8016080008b080032b07e3310024940ba8003e0800095080012501a235006c27c2bc000a103fe0003208014b7000f7c8022080008304b28880500ad3c1d000008802808000bf0162a8804e275c04007a0fc428000c080823f003da0803c,
  0xc07424002827cda403904ddedc02c40802cef0014c4801a1db18000062598bc004c086bf2d00012c802607a5700016080120d01b86480e00824bfb00029c8022080127d04a0a08020080002507a120800a5a7044004a02522800600800595004948800c0845b11000160801c0800c95003c78801403cdc0005a01de0c000a080164f0018d8804a08110c30008e480180812d4002a09d4e0002808307250000f08018080008908000c5066de1004a084fd0b00003480060811b370007c080f6081671100042480fa0809f0500ae60801808e41001e80800373c2c3e0813808002e705939081780dd400009808e4c6b00001080160977c8b00000c806208004d500f2e0807e1ebb64000612ed58001e080022303061480ee08000a3035940800c08b479100001880ae0802d07008a6c800ec4e1d0012406eb38002627bad4015408019db00bea4801a08006ad0034408016080010f02cf4c80e4,
  0x800b2d274494802608006d9002b30800606d514002415e99c001208147bf0001588034027510002a080163300ed0c8038080041b00cc2c80ba0810d110001d8801c0e4420002a080f2ed002a0c80249b634c00440234140036201370006c0802135005ca88012089884000604be68001808008230db208804208608390000448022080794b00dbf080b602aa940018080ae4f0007fc830608010fd517f18811a08bb80d00001480b208006df05d210807866ae60014c080da77000b188378062d2800100803b1b00328880600800f67001c988002080015108ebdc806402307c001a054ce8001008001b1038bc880560800059096c1cc034169c7400020804b770029008094b1c6180084080023b045ff080780800c6d443a6080a4032918007e03f61400902b3dfc0004043dc401e6080438d0003a880541a8800002a0e795400420801aab00b748803e,
  0x8007ed084bac808c080ac150032b48018080017544262480120800bfb01b9988016080017f08003130442ed0086209ba0019008002a1007b00802029dc4000224a2494006e08082810072a08006085ead700017c8040080435704e324806804d504017844a98402a24cff3002f40a0391b00000881f2080688701d944806408070ed000a748008080f1d5003a0c803c0800167103a9c80222d453000127695b4003e0802c4100529080240804e1d01a4c8803a0feacc001e08006fb2d865880720813b8b00087c800c080819d00039c801801f9bc00242684040006dbe2c8001e08002410a5ec480020217b8006c080283f04ee80805a0800cb5001e648016bfe7a0009e19cfe400760808735001ff881f80800425023718801ac2a7fc004008418c002a083c85100018080140801093275f78806c05978001d80800aab0014d082ee01d16c01861813c80044080187f0010a080b2,
  0x13a07c028a03afd8022c378870010a080082300242c80d60800c41097fb0807414601800220800c9502652c800e080155f14dcb8800c0800af1193b108094080142f01e018800612842400567a0ad0003660a474001e025b3800760800dab035ae480020800d2b39b698804c081215d0001e08008269810003c0926d8000c0807e050002808040082a8b100060080326b933c002808024dd0fdd4c802c08005e7012014803653f198006c052a300016055494004e804a080018085c57f000048802408000c708001af018c9100540802605023538801e080067fc0bf0484c8113f04041a0551e800140694a000181eae70000c09674800240805f7b0299f0800a08006d30075e4805c080041908006b900737d00580800a750025bc800266f430001c08005e7022038803c0816a33000960802a08041bd00cf54803e6512900012080999b004a3c8046080020b061ce0804e,
  0x1cc500005ab82b940002080094f021a28802808012b3002dd8801a08000bf08002bd05830d002e490f6801400801697294c38830008023450012288012023b04001602233800123ed4ec001e08001df007c38802a0802011133914802a080009d0800101029cd1012208000c72a238c8028079efc0036080377f003b7080180b0e2000244316b800180464b80032191224006c08003b908003cb004aed01ea0802267077f88807a2ca24400120802d9d055dc0808e03321c000c08000e50499a4804208048b90039a880080800d010f479880a2080149f001aa4812c08005d50800647005ec5019835d18400160800425013b0080d401cc88006c0800acf0af780803612a484001013c0a4003212be7000d005ead0000e0199e4015a08017f50b2aa080060831591000234801a0800a6309e02080400386a0007ecd1d9c0012080336b005f40801825683000c608003e500ea9c80e4,
  0x4f98cc001e08011a111805080d45a8378002808017950058088038080fcc50001e880227a31e4001203624000ae080e609003e7c81a00882d4009a077f70000808008230ad260804273c024000405e4f4000809e62400180888efb00001c803a080028d4d14e08416080912700304c82400ca28c005e0808e010030a8809608098f90001748038b68114001805bd44001026160c00320248f800100599e8008a033f3c00320a6c65f0000108066080098f0119548016a17e8800080905d8000c3bdc7001ba080042532e5b48038080008308001b102ca750106080f400014042d480042c26bfc00040800137017c1c800c0802bf900ad7c808c080016122b644804c028dac003099204c000c21206400360850f0300012080aa080d74d0009f480600800bcf03a99483840845b8100026c81c208000e9053d40805208002f500cccc804e,
  0x8015370012e880400800f4d011b088042080015b08003d700d32d000808096cb00b83480040800329004fbc808009f5b95000014801808062e90007ac80060800869004510800a0bfd9c0012038b38002c4fc3a000280800a7f002010801e11af54002a080001f080058f0bb2c100240800abd001d888030b8b9480050081a57f0005a8803406ab30013427d01800e808024d9012048801889e1e800ce080346d00669482e82236dc01da080e05300012881620b8629900000480ac2dcf54000808214190000c480a60291f0007808405a70001208036080247f01527c8044080397d00097480180238f4001008000c708004a902711500140f0b2c00405a03e4000608000950274988062048af4002808005a705f5d480360894853000018803c4e3ab00024146328005a2ffe4400b01e9b8400a808007f70118c4839017488400d60efd78021c08005e701650080f204ae0c0028,
  0x80009705d3f080241dcd1800780837d1d0001f88162080258105aa74802a0800067073500802c22cca8001c04e5d0006e02422c004c08004b106f5ac8002160dc8001e0800f1700c10c80ea08014a10058b880225f9d9c04c40800f470060ac800c651d640090080fdb700011c8042080624100e06080ac08085fd0005b8800808000ef012cc8801e08016190a387c800c08001911df8fc80d808018c712ab8c802e08016a90284e880243df9500054093a575000018805a0805e570014c4809c080d26500855c802c7326dc000608066410006b8802a0801d2102ec6c80c079786c016225e1400034046fc8006c0801b7f06b880801e0801c8b02856c801e080009d0c1ba8802008004d505057880524945a4003808030df009cdc8016080031d00fd9880721d090400a8080aa830093fc864a08002930d1e40807e08002a501c24c800c08009fd002134804e03721000600801471002690800a082e7c3000054801a,
  0x13a3dc001208019fd0082b080300802ff909c9f080c80801cf30064a0800c0648880046093024004408000a766a0e48034059bbc009608010870442e080980202f000e40806c55000bd884680800cf701911880163ce7b4000c76170c00aa38fe40004635f4b4004a080102b10402082520ce72c001e0641c0000a1344b400de0859b43000030805a037eb400060800fa70011d080306d8ab0000298eb1c00180c5a5c002829c784005408002e3080040f005ff50002080096b04e7a080a8080e2ab00149080340800e4b09df0881ee23f1d4023e4f66b0027251cd1c009a082575300022880480824877000078800e0800b9903aa3c804e0800107044810801608009850151a4803c0800455009e4c80062f6e80003ed6a03c004215d78000641a0988000608001af0118bc80081375b4001e08015d7125260807808016552bb1308010,
  0x1216b0000e08133e7000e848028080f9e9000114804230ccc000cc2afb280120087258000e0806a3d00cb8c802809b75400125fa13800600805a3b02da68800608179950000e4830270a908004c10d5b000fc0b45b8000c1ce9600018d13cd000c2081a0a7000bd4801e02605000ac08036e906cbe882d828bc58000608035b700b2dc801e080189d0288e08046080044f013eb4800608000d308001752e9ff9003003526800b408016ed1b75c0800c0836965000108803202617c002808006f7003fe48026080051b00c278801c1fea50000e3386bc004c03591c0096065310008602d094050aa6ab9000c4080321d056748813a08002a100c014801808009ad0e3c44805a080147500143080162d22ec003003aca4004238940000540802029011d18800e019774006c0810f3f00017c80120385c00072122c740034,
  0x818ee9000654807a0800223012a90819c08192e50006a880185d7248000e081aa9b0000c4801e081e5bd00029080880803b03001d4080e605425c008801ce54008c13149400761451a0008c019f58013e0359e400ac0ac79400ec0801297000e5c81ae08004cf158340801a3e5f9c001c064764004e08072a30023288036080025901140c80a40805e2702781481e605cc0801e608000c109d51c801ccae594001a08030b9000b80804c0ac3c80048022ea8002a08064c10015b4806008003c7039e04801e08529a3000078805408013f3003ea080f602cc7c003e08002d7036838804c59502000060807685001adc802c462d7c008e080077313f1a0800c08001511dfd4880560805957002cbc828608afaad000030804e0807877002ed480bc08073e50113b482c40653a40006080028103a918809608008cb002f9c816204df98001e92a4fc003428c4040012,
  0x323208007408733db000160819e080b4e5000a948028081a6a100108c80780d58ac004804c0ec007409558d5000014805a080040f7bdb58807c20dfc000066405b4000801afec0028080015d00c00c804a0800611054d40801cd9fd2800e404aac0022870035001400803cd1004d3080220531cc002c0800071080020912f74d0360251924000a023d00004204cb3c000c03cd5c004e08c691f000048800c01e87000aa494ecc00f408a994500009c8044080125f1c538c803a080119b0034f8803008015d7017e68800603a83c003202cae8001e0581e4001e08008e1008d50801c0815bb90000a8801a2c68040024316bc406340661ec00320803413004a90803408004eb0c98e8801e08c8ec001e08001f7064ef0803208005ab002a8c800a08001070800191019f090030080102b029808801a03c68c00ca080022d034cb0805c02f278003a,
  0x80118d009c8080a2060c34015408008db00e6dc805c08011d10041a4803008000e31b3dfc800a042a680002080215f0080e48010788334002a03a890001808094a500054080381876d00012080521b00ae648018a8f6dc0472080003d0b1a0880260801127135c1c801e516910002808064c900ad40801ab7b9b4002e08000df080011b0883b100aa0dbbb4007608090170001b080501969d000c0067b1000460801e2503ef948020080148d0022fc81020852007000280818a0800727006174813208074ab015b5880a20804ecd001adc8012288a200014429f280054080808f0025708042061364001608003e502b6e080142af818001e0b31f400880d4484003c080033b097d1c80a4086bcc02e608ddd1d00006081dc590038006408092f3003a20802c2b3c88005408150010000e0802a8ee61c0048080015d00a39c80280800e7500174c806e082d7250008908064,
  0x268450000c0803ae100335880340802911002f70801a06c584002a19c408003ab5656c00185d29ac01340836da50006dc80160802c170abf3080500801e9501bd70803687973c0016080220300b658801408001074b2d50800a14006400c609207000720801cc90108fc807a0ccae800e4080146f00bc3080dc08008c39cd3688150059f28020c0273a0019608052c7002b148104080014b3aed1c8046080059f203520800208440d50000dc801e0820a95000aa0804e0811ff9000124809c0ee24c00ba46f078011201a3dc007e081ecdd0000788008080340f000cb8800469fba00030080d181002580802a081223500096c801a120068001008000d3015f78809c0800b572792a0802608006471ccb8c804208000e5026b70803c1170e800e408096fb000df0800635ecf40232080002f08002e31a8ce101265a6d2c0144080100f0093fc80140ffb440082080b5690022e08050,
  0x80bd1d009e0480240803c1700eb7480cc1100ac012c5c400c042008002095368ec80ea01ee7000062db6dc007408053e900089c80280800f430569048026098840002a0807901003d9c80642f325c001a0800977005f50805404ffb8007229e6c400720800cf7008f80801208009a3007864800c080095900b62c816e0cf3380118080300d004938805604de0c0042080203300a618800c0804d95001ff0800ac638f4008019cb340040668fc400ba25ad780008188438002a10f414007618a3c8011c0808353000ee0801c080658f000348815c0800821004d10801e08389dd00005480020802bcd0262f0801608010af00bfac8020080208900127c80060805e390033b880120811f5100016480160800aa90145c8806e080015b1511fc80180807c73000a34804608060cd0060f08072080024b40a25c8488082c1c700046c81540f7a040032c70a9003109699900080,
  0x80422f009e0c800a08005154128f08048080049d00b1c0802a9843e40086080022d03ec20805e08093ef00033c80440809f89001acc800a20c088002a06fd8c0020080771d000b448004080148d096aec802a0800f9500acf88014080079f011210808401cb68000c080004f085690800a080609d006924803c08816790000fc80605cc394001408027b9001a5480c008062d7019b5c807e03dbe000040f196800ec0800599006880813608048590264cc807a080024b02fda085b2080215b0190c4821c0c86740082080026902e980800e080062b088a148066024d48004c0800a8b1ad600802c05add8003a0801bef01b024800208002f9027f5080dc08f857900001880121b0a14002408161a10022a4802a027c18006608005110800529005e2d000207fd480090028568004c0a0170001a080419300062c80160801349007830800c082ec490008288012609174000608017d500c6a8801a0803445001c3c801c,
  0x8002e701f8d0804c088847b00004880200800bb7020008803408010f1001410801208006b9009aec800e0321d0004608037c9001a3480084007ec01980803ec50447dc801608052450023e88006121a0400361e3d200168110d90012e02375c006a0807f870001e0805c312bc80016080010f01fcec801e02f7c0000e019784009a080269b020190822e080025701a25c830c080024b7024d481380827b6f00039c800227abb8001291ef2c00e4c05ef40066080b92f00173080060806fbf00064480184b13dc003c08009fd00a52c806a0800119023ce880062bf44c00ae080bb97000c6080720800821233694800608001af5ac8108020081ed0f000eb0801e1c08f4000411271c00c619836000140401180118080009508007ed019279005c08035dd037990809c7b6a8804fe080051701234c80c01d275c019c2b16ac0002080028113232080721e5a94000c,
  0x80068524cdd0802407b45800400804a87027ca8801a0800119035da48076040f98005a080181d000cfc80b608355910000c8801836f938003c080fccd000b00800a1ce96c001208257a70009a8808c080243d01771081c008052eb00339081e008011ab00ab90813808006d327300083780801e71000c30808c08066cd0005c8804e083e1b50000448024d14b3c004609c4b13000018805603cdac00160808ad7000e7080601ffc5000600800d3d061f50803c120618001a130024001e08021a1000c0880d0080139100bb3880d45000002a927c0c01e08059e90003ac800c08044510016dc801c080005308001c927eebd000c27498c002077f02c0012086798002a080a7d7009be4804007baec0362080009d03f920845a080288100d014804a0dc498005a0805551003ae4801c0a8f84000e080008b3a4470801e1aa8cc001e2823b800540803bad0180d080420812e0b000b8c800408000c7035874804a,
  0x8001eb012d48801e08167cf0008ec8166555d2001a608eda40192080317f0126508028080025908002ef036361000e01d134004c01e39c0176089db05000040807008014d5135ba08012b8926c01b259c168001208143400b408004cd0e653c802a0800eb7037a08809cbc2cc0000a098885d00000c802a08005ab0800655002b99002a1a29a4002a0801cf9000b7080a803cf600062080349d000eec80be0839e6b0005a0827808003e500b5f0800c081b92b00069880064f8cec0004092f0cb00000c803c080011508004c10172ed00060800133197d00800e10fc5400cc08007e18f33bc809c08205ab00019480600800053041384803c081c54f00008c804603f9300012c3651c0054bd25d4005a082a81500009082a06b80b001581012a0004c0800eb9059e68802c03e8300022080147100114c80f60cda40000e8f3d44015c439bbc009426e14c007208043a9000ba08098,
  0x80067f7ee6d4802e28a010003205566c0150081851b001084807e483af0001c08001cd01a358807e080201100c1ec8042080007f29272880bc0801b47005380804006f30000562533c4002e03f4c8009c0279c0007271a38400422410f80066080aea700152480d808005a701d00480845d573c005c09ae44004c0800df309756c800c0800a3d574374802a26c628000222c8ac007c080044f2aa884830e080015d080017f00af0101860803ee101840c80ca17e3e000060865a8f0000cc8092267710001039495000ae08083e7000204801e11ba8800cc08001a50a7a60803e08007510035d4804608018d7053a488068083cc47000058805e11dbc4000e083018b000850800c08009775e1f9880042ce17001680801f9d000840801a0804219001e7480100803d6f010fa480b4080235304d5bc80080a538c008e0800a85039be88036084a50900006c802608562310000e0803c,
  0x8050ed007f6c8022080483d0004208044066028000c11e78006f0080577d01f72080b85389b00008080247f08866080240859921000238807c3f23a000de0812605001014801e08154d3000648809e08209a50001e4802814db34002a1a92c8015208001c10b2ef4806008007db0199ac8016082b0af000708805408d6dc50000308038080059f04baa08016081c1b7000a44801a0801c550079008018080195b000d90804608019a301f3bc801e112f68001257f1d4000c080059903d32c8002914b480028067428000601b594002a3aedf800c8080006708001911a832900ee081a33b00120c80c60bc76003c208002ab1c8694823214adf8003008b6717000078800e0cb0740012080010f0434a8801c01de200014086191b000028804008022630356e88026082c5a300025480164d94c000380801f85004c9080221787f4012208001b10085b882700800a93003208802a1e18740084,
  0x7d5ac004e080006b08005bf0415010030cee220004c080125326bff8803805e858005a080033503d75c800c02110c000608061910064c0801608006ad00cd14802a9d3bc00042080315d0677ac802a4acec8004a08c15a100001c804c0800b23001fa482480804937032e6c8184ce8c8c001a096ec6500001080424032bc002202cb38001e08004eb028d4c800608008530083a08044068e28001c082ebd70001e080025b7414007808008838a498482e202154802ce08003cb5b0134800e0803b71008b9080960801645036ab4802a08ee47700001080760800581958a3480b008030cb0013848004080031d04a424801e080042d0107a0804208dbf400482cd77400620800cf12afa7880069129bc0046b129d0006e190ea4007c11267400b4080d261007d04800e08135310038a880640818f35002190802a0b18ac00620384e8000c080092f0023e0806402e1e8001a,
  0x107a2c000a502758002a08047a50003248050080bd9b005e84800608009eb27e728800c0808f590047b08046108d740020507c940042080f2a7000640801804789001e408075910002b881c40346c00016080010d01bf0c8032a5fd90010c08015c5061698809808010e732bd78813c080df370047108098085e1710001408076084f1ab0000848222080b1f1005970801408003b302e91880240800a210564a08016054d8c004e48cc1800780802c0f004998803e43820c001229fb5800367ebce4003c64f06c0046080006508003d7033199003608ee24000204bfc800460212dc008085e80c01f6984db001d44400880050080730d001118804608003b304584c80320803eff00398884c008013af37eaf880149287f000280717c0000e08000c708001a30186ed00a208028d901eaa0801c852888006608007ed017afc80023d3b0800162bf59c0008,
  0x83db9d00009080500dcf70001c080004308000614f675900303f4ab8002001c6d80066087ff0f00001c800c080061721506c803c0246640054080050b0039ec80428e42f000b8274320001e075c5400d409e96c000a08009851dda0882b4080015b08002f901c641005a6d970c01240800d4f0068f4816408004e1016f1c814a08246f70000c880720807e5501773480105d3d74008a10000532205f080140810b7d0001588022858d5c00140857c110002a4808e1ab86000f60817eb50007bc805a6df38000cc0546180014082afa90003408030ae5da0006c08004811ab328807c080006b0cc930800e1c03840034080b56f00120c80c20808f9f00212880760205ec027807f83400ee080f2db00057080240536280020045218000a08002f50507e4802a08012710037208042080d8230003e4805c08003fd080048b00a47500c009211db00001c80a608a900f00001881ec100000b31380081e2,
  0x8a3d5000142d9c08006a080070902d36c8006151d58000e076844004208032f9021b08800604ef3400480800b5706397c800c859b4c009a16d100002a08a0d9500003c8002a402a800300801127001c48801c080424300f75084ec01d3880014860b10009032e550004213be2c003c0446a400fa0800335005400800208d9f91000064801c08000b33872048042080012501d1c080b0546aa0001803427001c203ae8c006403ff3c001a2bd9500022029afc000eb89630007008003fb08005c900843100020800f4353a97480580808fe100021c802036e054007e0812e0500220080360800481016dcc8034ae4824006208003c70475a880460e277c003e019ba003ee14490c01680800115038b4480e408011c5002c048216080136d002c40818c1acaa800200800065069118801c08277cf000bd08014110f18007c,
  0xa057bc005a0800f0b00195080369cb04c005408007452c504480145126540040080038f058d1c801a0c50e000061c2284000a25d100000e0ba88402080e2a64039e08013d5003f8881f20801b55000ddc80460800853019a88800c10d670000e735be400100801997000fcc806020c0c4001808039fb0252cc802408001af080044901082500680395cc000a0800d8b00ca68801e056de4004e3b1660003c0896ae700004880606fc52800020806305000884806608012af05d6c880d20b4acc006c08ea7750000148004540b34003208003d7027d70803a080033501c65c801e5f7fc00014086c53f0000e883a0080018d01dbc8805408075e500333080180800679010200805008000bf0e46a080162b50fc002009e80c00160802fe7000e58826a0804ad5000e1c81d401bc240062ce8a08004c0d113000126653c4001a08006538646288004,
  0x800fa746ec54805a080064100c120800e7d411c030c0d8cc403300831a3500042481020800b03003478824609415cb000014801e080881b000640803c2775b80028080022d080024100b4790020080899b004508804c0896f6d00006080480806971006450801207d75400480a99d40002631cb8001c0e51a00036080ab0b000b3480180801727002cf4807a0800a6f19dc508004043a28000608006fd247e6c80320800dc901e488800a080010700fb7c80300840fa90001448072087d8c70000c0801438bee800a008099af000198808a0800e570049d48018087979900009c800804bfc405a0082827d0000ec80b4080677900269c801c5fc0940012080006d1551008018080215f009ed0802a08018c1007d04805a0803079031b18803608006df00f3b480481eeb14000e6e43500058080010f03240080060803b710309cc8032028a30004607cf5c000208c50001f20373c40046080e07b0002108066,
  0x3d9b90000e0f1ea4001014e434002a0800fe92106008060080153d00b640802c0a112f1000008807608000290951b481a60801d630141d080a008069c1004170803e0803235000484805a09d24000ae02549c00160805c6f0056b88018cdcc080062080100301126480520800d85006f60810aad490400f408116bf0015b480140800db72b64b4802e097860004e02355c004208005cf96f180800e0800815016ed48066770b28012638c3e402100800eed02de5c81d4512f0c017e0479b800123ae60c000e126d18004008000a3080042d062839010a4faa5c004008cc48b000024819a0f2b00013608005fb004e548042d3ca10001208012b3003fe4802a0801517000af88024080055701a3108032835aa4000c42bb54000c12593c006a0803a8705d9a8801e08e47c00140268cc00520895e0001a054e8c008e08007570b3970801e,
  0x801fe70901b080081d87c0000a080085f00a5cc80660800209270c6080a8084b9430001b08030414150006207e8e4001608001cf7c9d4080a4024218001c08005d5605640800808b76d7000050807608001bb33d53c8002080fb0f00514080540b229e100000881c0090d91d000018800c0802e37027780806e59e81c0054080314b00067481446cf1f4050808028310281048032100004938ef0080ae0806f610003dc8058c39c6c00622efc70002a02a104000a08038b7000768803c09238e1000030806c0800c3107ab98802a080088301202480660800679251b98800601cdf4002c080205f06fecc8018025084001628999800a81d9e68005c0801d9502c650814491eb48000a097134008c953414002208032a7013068802422dd900074399b0800a808046c7000b98829808088f3008c8883c223e094001033eeec0036057438001a04ad1c000a,
  0x80494500449080040800161012168804808001afb17c3880360803509055554806808002dd0156d4809424479403320e0990007808001a5008ea0805208001cd32c90480480802d9d04bf0c801e08001c9080039703df51006c040038002008003771a1458801609e374300000c8012083305f0007388042075da400660c99780002084a2610000f4804e08022800220802e7f0011dc8050228574002821f9b40042080f0bf0001e0803c0800bfb0080e881ca080486b001dd480161fb288000c3dd670001408041e70060888064080008303d92081ca09ced8100001480640801327033c0c806c08005db0605dc8092a38628020202aa1400a2080013d3d98c080ae0800a7f2ee1ec802c080071300518c80a6073a40006c05b668000808000c1220498803c15b2600022162cfc0012080030105ab28806e0804fdb0002cc800c0817f8300253c80f0028a5c0292080035f24120082d80800d8711a8f08040,
  0x48c108005619ff6c00ac0857640020081a1a9000094801c0800805005e748030034be4001a03c4e8007e0800bb700215c80900806a8d000a54801e113480002e0800125024b948048080591700351c8008080142f005384800a0801c091ab710814020f99000eeb93ba4025242ed90002008e785d00001080a002a870014a080098500e5bc80740802f5701cbec806c0e501c028c09f27c006c080e32900024c806832d104000c0b7adc001e08093f70004b880180800871143b788010080127307846880060ac7c4005a080004f08000f103dc99006e16f42c011a0f9d88008e0331ec00ce08006b90edc1080960800239080046300a24500f0080239500a76c826e0802fcf0005b8803202a22c00e2080023908002ef0118e10018111330001e04c074001a0807771009d0080240803229002df8804214d14c026408040df0004f48058173b44000c080247d1026fc801a,
  0x80151703447c8032805b88003c080e66f004970805e0800eb14e222c80060800419016698802604961c001e08003130a9780811208028d5027744807e0815e1b000120800c03766800a808001910232c8817606ad5400280801bc502229c86d808000ad0159e4804a1733f8001808060d9002ae880300800f4f07a0088012080661d00d1b48024081738700013c801874aae4005e08008cb007470801a0d1aa4000a0801b6b0df428801e080150b0096cc80020801f9704562880360811fc900043480b4087af4000a691da000e0929ba0000a08055fd01a31c802a02c26800b40541500096080016704fc2c8012080014b0c1ec08090082c9db000360804408005650043a88012080122302cb24800a08682f3000060801a0903cb500001c800a093ee8005008003a90060988078080023b4a5b68824014b928050408113ad000b00802e080276d001644802a08001cd030db0802a080028720f5ec805628c2100034,
  0x2713c0058231bc4014008025ab042a8480060809b35000db8800408002930939c0800e08c70ed000034801008c5e93000024802c1e9cd40042080327b009e38809c0827dbb0001d080900801391001430825c08009850184388078080067f08008050029e9058a08047e1024c5c80284962cc002ca3d9ec001e33b290005a4a4284000a080007f0781f8804e080bf0b002664808a080085113be88804aa9d3840012080040700e480800a0809d150002c48026082b3070000a0800432ed880008080483d0019d88034033d2001220800d13015b848082080118d00da588030851c8800080229e80018083a4870001a8800a0d371c001a2244d00018081563d000740848408001c9033e28827808151510020d8804e06d27c0054b129a400d808003f5010d2480a20815b290001f0800a03bd3c00240809319000ccc80180800e4b02a84c80122c592000120800751004ecc802405514c0024,
  0x955569000018800c62c61000240b416800020805b4b00043c80820811225001ec080660c12cc005008002a150f1ec807e0801a1702e658802808000c50d5e58808404ba8001200800503335f4084ee0820903000094803401cecc00060800493010950801801ddc00072080249b03290480b408000131d268c807a080007f0e9980801c0801ec5002c58803e33d1b4000c0f077c000624e128002282799400a821a494003e01b2080030080bd9d000f28801c0800295007200802a08001df0d0584805422ce0c001e6c751801ac1ab33000120884b0f000064803a06d2a800382b2c28001e10359402d008067450050e481cc080a0df005964812001c9ec00600843b31000534800679bc180060080011508d4c880bc08005098fa67080424062c40094c3465c0008068f9c002210000b32d7410800863df60003a9ff6b40014,
  0x8021af00247084862fa6a4005803cfb4003208009592b01b0800c0bbc7800106a59d8005a94bce4003608000c5080010104987900141b8750000a080e7dd000714802407c41c001a08088cf0052c0807e055ce4005404ed84004c0800089080013702c13d000c1792d4000c62502c0012080f877001470805a08051a300a6bc804202c23800902ff9580024080760f006ff080184d8260002a057f5400181ae05c0050b4dfdc000608096310008308100080476f00249080ea7b3bf40284080cd93000a04823408046400e40803277000e7481922abe0000c6027de4003403f6e4002a080008308001bb2e2bb9003608013372a054c80200803fd300161c80280806fbf00a8fc803602fcd00056a737bc0066080540d008e8880066247b40022080159701e9a8804e88980c005c0802c41000694801c267744001e121ec0000c,
  0x8001070e0b288048080013300d7a880100b1d08001ea0310400240804177042eac8044080156708e804801608161f900033080080c47e0004235e9e400185fae44001c0800059085aac80500a2b5c00182d71ec003014f444006c08002f9060a04807201e538005803bb68006c2100c000a208000df146cdc807408005994290f4807c08048ef00149480620810c9f0004d880b4080001d086470c0e4081c90100018881cc08044ad0427b084c4080008303b3688010047418006e0801003001ebc800408151ed000534803e08003f172f8088004080017b294d80801e0f903c00566b5be8000c084d31100008080100244e0001401e38800101f1358003603d0bc003c08002bd00b81480420b8b90012c080ada5003a08800e080065b0aeeb4802a78db880028080f65b002418802a080120d436efc800c099623d00000c80621b527800b4565d000408,
  0x8005657f422c803cb4bd5400720804e4f004d40802a03618c00020800a210052e88064080669500e520801e04a5a400060818edb000768804ab0c134000c0800757092884802e08004ff005730802a080116304cd04812001bef4001e080015d347880800208063e900040c801208001a503761881680800cb31f8268800484c7800206081714d0003dc851008004ff00e8cc807203521000340803a51006f48807e080453101d2a4800e0800b6f114cb0801e080061f0d7b6c803a58c7400030080acf90001e080360805bf1002334806802688400160838b430005288018080e9b90001f8801e083724f00051c800e0800a3114e0308054a82a6800600843013000428800a08017b30621cc803c080002f0683dc802008064270015f4801c08050830082d480720b33a00024080023b389808808c0223c0003408012cd00214880a408351ad0001d080d001df70042036fb700498080004f080006d08e381004a080326b083c6c802a,
  0x28fb90001209e184001a0ee7180058084c7b30000d8802608003e50315c48040b2d814003209d138002e0800067080006bcb57dd002abba5680048080153d0382f88078080009702b3088026057c5c001608004e10851d0803242796400760801529006840851e8f392400ca7b2d9000060401dc000813d27c0048080013d0800251036d1d004008079cf0002f4800608000c50f8688800e0801391037ae4805816f524012089673c029c03cc0400220821973000090807a0d904c00040dd55c002a0807cf7003a208008084d167000070800608fe6b700002c80400800125080022d00efdd0002080024b010540803c12608800220272c4006e23b8280012069a9c0082080000d08006c524de0103f881f8900156082294005e08005d52803688026080452b04a144801608032b300579080ae080da5f0002648110080010f01a7ac82e80811d25000274800a77fc70005a,
  0x62d29c0040122e14005c0802ce909fe5c8084040c3c012408006cd043a6481020800ae7092e3882ee081434500114c806608010f30477308126080329908085c827c08000970361bc8054081c70b0001d4802a78249000080817ba30000e0800c0800125345a58803c08ec10001808001390133a0803608014e3003cd4808e08000e3080025102c089002008052bb0004e8802408421cd0001f0805413b608004e14655400a82ce9f4002294c0f8000802a14800180802c09006938801c979d40003008000bf0800295048c61000808010f100173080c053e210001e080399b0008fc802a02efc0004c0800185012648801808008a55a2a488114080021d0ee41081b8d72220000c08006d33bfd5880301398080138080008940c1a8808401ac90000c080358d00c1288060080023900d5e882460803f3700649c80780803be3000f3481180801349017eec80840836dd900017480140800ae707e1cc801e08012fd343d808088,
  0x8008cb298da0801ed10b2c00200825b7700015480d608005fb05c6888006037d34001208013eb090228800e080006d0b56fc805802f10c017006b3e40064628b24003208236930000708046088c15b000054803c08003b303606c807a08009050035988052080002f08003d7110cf5009c020cac000c08013c3042fcc802c080033709d93480120e7f98032808001af08007d30093a90018552a68001e0800e751bd434804a035ff80016a1f16c007201b4f8003203944c00580800565007af480140800b1500e6d4803c04054405dac420c000d20801597196a7c801408008cb019a14803c0623cc0072081c763001a488046130f14003208009590a9078801e0800773043264800a24d368001e0804e9b000bac800608003291ec3f0804408003550095088010623c88004207812c011a052d700008036a60003a486a74003608005d1121d40804e0805a1f0003fc80e0,
  0x800d030066b4804208054e900ea60805a1660d401080800b6f0041f4806e921a4000240800b9300a7f880a00804e85000438803e08019a313b844806451f29400780801c8d00212480f2252620004208000c708001511629d5004610545000141c8388002808029d5009ee88014080074b448f908090080066501b430811e08002591f85c4817a0250e000740803bcb00041880d60908fa7000054800e080101f002d10804208168df000734801608002e31aacc08008080669b003f50806405290801bc0800c91074d9082d825a440017e083b3e300005480260a511800180c6ed8000a10000431ad96c80561188e800341ddea000d808000290a8ff080a40803e3300bee88016080e65300042c8006080a0f300eb5080180801087463bc08008080019908002a506f051003c3b86d800306e4088005408011ab006370805424c4880046100004f59ddbc805608001cd00b5f0807802836003d83d84900208,
  0x8f920002405e2b8000a023604005a377850008a0807669004b9c80020f25a80022281bd4000801c25c002e08d1dd100001880e61905bc048c080838f000d9c8256080061116d3e8805a08002e700f4ec80fc1838f4000802a01c00300800eed02974480241a1bcc0022080219701701080381332a000b20899f8300009c800c08007f7058884801202400000260ddedc00225ded3000240800065999dc8801408004c1063b0080040810a83000228801408003cb027410807208021a103443c805a18ffe800480821df3000668802208001f70888cc801a0800a5702fad0803a031a940092080204700356881000801ef700dbd880e0080007179595881bc91aa200018080653f00511080a80813fcd003520801c0cacc80038080047f01473883be080ed2f0006248044096a6b90000148082080024b011a30802a08011c5051d8c800608043ed04d4f080cc07dcb8002a,
  0x80153d01ec9c800239757000060653ec001c0801093069bdc80380806b2300095c8006b0ddd000540800b299e214881da1420f400ea2e2e60005205511c005409659400481ee5ec002a0814513000ab0802408151c30000d8803e08018c71cea6c80e8080b70d001d7c80b656adf0011408012bf37e62880520801e4f0019ec806e0800139078f8884020800f4f47a4f4806a084f2730000308006087da7900003c8008080035911c294801058f7c400860809f230004a8817205ca5400142c874400a20809a8b0034a8804804aa98004c087b80b000030800608004cd01e87c809c080797300083480681f344400462723d0001430b018022206872c006408001150f83f4803608172d5000510808a082bde90005f48038084584500005c80a008024df00321c801a0c09f8007c080040f303e4081080542d00110980cf00010037f50004e081ceb9000144801a,
  0x80026500bce8800879796800649ef1c0005c0803209004fd8800a0809fe500ad34806c08001a3008d3c81aa080017f00eb6881084ebec800541b03300012d3ac3400140804eb50002e4805a0c75b0009a0805297009d1483bc087dfed000154825c077ba400300b5f8c00027a50780004057fc000024c129c001608062d500051080020800a1362e834801c0661bc009e08019930f6e788018080006b10dfa8800608060ad00033480340800dd50363cc805c28e194003a16d17800300801877000f78803608338e900045c800859c9cc00e2080035f231918803808003ad01eec8804c04182000bc07f4a801806f7f88004824b4980010087ac990001688030191b98005408009a908e3b080069a3b540042132f60005008e24001123028740132080052f006df884b0080dde70006d8801a080027707f684807201aec00076,
  0x1535e0002e04938c004a20a190004c0800a99003948804a020984002408018e50064848028080665b004adc801a07e4a800642dd350005408c2def000018801e08000614cee6480180f8c04000614685000209253100180093abfd000010810808000a708e600801608059e30018248018d755fc000e089b78008409da8000223040a40030066804001e80bfe000080805a01012bb08214713f280012080088300a1f480542400240036080e357000ab0811c0a8e980492102644018c08002f9096f448006041cf0005e080030112b49c800670f7b8004a0201a4005e080872b01066880300800f6b04cf688050afceb800460800b89012c3c801201a6b80002050f3c00285b1274000c08001fd012894808a01dbc800fc080048110c2908006080280d0014f480140852cd90000f4802e0802159025f208024,
  0x9ecc4002c029c2c003c866f2400060800a6707cd008090156d60002a9a935400040536f4000e5096980054238940007e08008bf001c6c801608022e1075cd8804e08088ed0002ac803c01af64007219a5e000aa04dc5c018c029084000c0942a290000148018080098500304c80782409a400286b28b402b80800eb70191f484b8080a7570020cc80061235c0004208067e500058c801c0800a970066fc8024470ba4001408110c003c08025e1058a9c80540802089002ad4804001bb1c00020800af1005b3080040802351001d2880420c282c003c7c14540012029cb800020800515182bcc808208287a70009c080a457beb800420520b400fa1b9600009608002cf00b1b48042080a079001770800231a804001e01a8f00078080238309d8e0814836f6f000ea08049e50003cc810a60add80444,
  0x1a5a4c004208019a9000c0080fe080150500b06c8006077248004c5c2ce0000e0800dcd0ccc44803c0815f53000344801c09270fd00000c807e0801ead06607880189194280002080144d060df482ac27c68c01786ad91c0014028f1c00580802a6505976c8044077e340118b3aa7400328dafb8019821c7d800840839ba1000050800a08e80c900003c803c080062b056004811008020e700e5fc82080805f5d001e8480420810be50006f0808608220af0000bc8006082aa6f0005188004080021d010530803c1281180002080d82b00708480580804a8902b7ac80203bad640030a6055c006a08004ffae4290805408001c1045c48801e48eb74024c3971640002084c421000250802a0801c13029bcc80367828700178080186719d1c082e2080850d008544829a080146b003558803e08001d307b0d48030982fcc000c0e4e6c0018030e54002413e8cc0040,
  0x8000c102614880600bbff8005c2527f00048021040003008a147900002080642c01d80044028eb0024401ccc80048080beb7009e8880b608020a1003cf4807608003d1010f20815208027a702892480184177e40486080004308000c71595c1004c055f3800b41bd740003c0800115309888805609b224001008a07fb00003c8054080360500674480180800407003f54800c080306701d1b480628475b8005aceb054000a10000950d350080200800167080050900adc1002219ea4400120802a6d0005e8802a08016ed028d4c808a0801e3d00a4d080a208000fb01542c804206c40800080800ae5002d0880420803139003a9c804608016c301ad48800608a35400620222c8000c08001eb05866080c60804531010bec8258083e69900052c807e1000043795788828e6177bc01000800955007494809005631c001e5b15b0001a080b9a700067480121b8ab8018408001330ae51080c6,
  0xeb05000140801cb7003a48800a080127d0715d4806608001990628988024080058f0063c080c00808077000b40839c0808bff00085880960ed0fc004a01e24800840800059080010109efc100723b9e3c001c03c444003e0f608800420801795000eec803656ead800063a7974003045a054000c08002b30743ec80224847d0000e545fe400ae08042f100477881360800097020574811425f6a40032080008301ee8080720800287a7df348102633698005801b168003808001990800223013919004608006d33f378c800e4c37f00040084b9e3000030800207023400400953a190000248032080377f0245a8800606e674009407350c002a0801b2f00ba60801e18a104017019df14039a24c7b0036e01d66c00881af7540014080501b00070480483a8f04007803aa840016092cd0004e83be54001e0842a0f0002588018,
  0x801f8501c7c080227ae4ac00140803d7901e3dc800a080096b010bc0809c080122b30ec28801a0800cbb0030ac8076341aa800c008004450080e880da3ce564000608003e567d468801c08005510e62508066163ee400440a5f2c00a605031000aa3f2b9400a652fdd0008a3135b4015c12de3c03f0080beb100156c801a0800301035230802408008cb252218803a08007570511748032024f10001ecce7bc002e081ae9d000f48806e0801529003044802408003cb56c4948048a2cfdc001001fddc000e01b57800240810979000160802a0805975000cbc813e01f750023408000e9018158807610b0e4008a03a1e800360807b9b00032480083fae1c00342c55b400622ec48000a8094d9370000108072063b240060080e93b00010c812417a78c00f2081257d000c2081900800ae500174081381e6c3000441cfbc8001c,
  0x12188c00520802f4b074ef8800e0800b291d36bc801010ef9c008a793ff8003c420a800002a096940012080152b007e2880582b90f8004a6a5c4c001808094c30040dc8064025cd4010e0800373060c0080d204212c010a34d9c801140800443003ca0809002890000460804555003dd4805008000290c23fc80e408c5de900004c82100813561001504800ab34e58003213e6ec00162c3ce800143feaa0004c08009f5004608802c08138650005b083780802f7d03fac0800402f7180012368964004808006550b237480120800d21448620806606303c013e61e0a8000c0801f7b00cf00803208095cf0008548022020cb8005c6f32e000160800b3f007fd48012621330005a0815f79000a8c806c08000b5080013d15300d006608002bd02e338800c080fabb0002a0804208004c1105bac8056262a90004631bccc001a1c0f700018,
  0x82f440104081fff30000ac804c08001f701a40c807407cb1c0022774b7000324c0d14001808050b700038c824c080029301366481380b3c3c01601a961c002c0aae3c00100801223002acc802408015b5000b7c8116093638002a1000043098a94801208006171a50d0801e08008a50303148028066a14000c0800c250150548018080156b032f7c80060800047112fb0803c0800581006b588386193b2c00e409ba86d000014808e08066c5002898801e0806c310117fc802408007cf01fee480068cca1800180800b997c8b28803612adc4000c0800eef00606c801e08001390101e8806021f4f800782fe518003c3b8440001804bed00018083d0d90001208090080004f08004ff04d341003808004c7037c7080162d0564002a4231b000801d0c90000c6b6a68001c0800059080018d0bb0810026940bf4003c0821bc30001dc825c02112c000c1e2bbc0080,
  0x26e350002008001190797b0801e080ff5b00016480060803fbf006ef88078304408005408053f300727080a2405604031c08001a3094584815e01a4c8007247c1dc003a080a469005ee080203833e00028080d235000d50800e5916d4000a08000e301e060800e080003b080076103f3d500ac02d4440014080da7d0077d4803a06b3d00066050994003c081805500294c80900800e5900a95c830c0809469006204800ca1106c006811f7340006065ae0000c6d70d800ac030690000e25eb8c00d808002a500f3048094081f5cd00057c80140803ad500b95c81fc01f46401620801c55022668803808025190c3b18802a080a05b000254808a5990c000362b8c44006008239c5000f64802208032090189f08008080150519f0c0803c080038b080062b0082590046c3171c007808000d3080050901412502f04ee264002e075f300008032600001e0808eb100022c8004,
  0x863ef9000054811a08010a30641b88018080038f004668800e379d0c00040aae09b00000c8002080819d016a60806c14fe78001c080e1430013b081b6081e1990007a483ec08005f317fe648012032938005408129b50031c0808a081b2710004f481ce0800e7d07fe50801841876001aabf67a4004c0800ef9030cb4809608000ef03b8f880660800655065e2c802a09d112b0000188038027628001208006df007bec80700804d5100675c80300306cc0018096f840008088e53d00006480401f620c00060805e0d0062e88032080062f19ebb4801c080184d08766c806e0800e270038f08520a38450004808002d70063c080c6091eac300003c80120ed6f000182e3320000c2dcd38008c0801a690012d080185bbe0000241142c800a6080fef5001cd483ae6af890003e08000b320488c8006085cc5f00002880360803d210095d480280800823012d8c800e465710002e038ba40042,
  0x818b650009108040554a300042080021d018d44803608000434eb940802c84a628005e04a454003c08000ef08001a521d075000c080fee90056ac81c2c4f968013e080019923a9fc818808019ed00149c80e20800de704b708808c9fb870012008006a16dacf081560e7e14000a0d4df002a60800257015c3c803208001f301ff00800c9bca58000408042970404a080382f8eb00016148914003808004a30238cc8006057e4800940842c310000608020069b600010061bc0002007fa0000280b67f00006080edd700332480f2080014b18074080d008743cf00006083fc01cf38043e41097c002c080158f000a848018081600f000704800c080006b0b425c802e08040db000ff080680802291129be08012087fdf300001c80ee0bf220003c3b053800140802875001040801809825f3000010803608106510004ac80100801a2300192c805023bd840036080050b1d5f188046,
  0x80076104c624836a676c08002c0810895001ed0806c0233980168080391d0004d8801e080364f014adc803c080050311a56c803a0801b050011a080200800af10073a0800a0800d8700a6a48078080078b0032dc803c08006f7b3fde48206080189b1bb1288024493ab0001008046b10447f08036080007f465ef4806206760000128e2b3c003c01dbdc00d006855c0002080004905014080220800e8f26577c804418d264001011a9b40072080004f080038f090f31004208012472494bc8018113d3c00600802fed044c0480029341f8000c298360002a18051400282d38dc00ba32827802fc2acef000061f9f3c0090021eec017adab9d002be0801147000dc4819008006c5002394803218dd300010928290000e1a720c004e290a8800ca41fb7400080800a850cd454804e797c780016080082100b274801e07ee700080,
  0x808ff90036408060049d0000c40800f17082ba880061aa57c001404584400220802a65013500801e096f709000024806808004c70573a4803c052a74000a08de911000018801e02073c009c0800fa7001c8c807208006cd03279080960800dd5003b04802a080004708002bd13f0b10036085a00d00006c8080080076dad83f48132080410b0322c082a4633588005a080877700228c806c0800209080042501350d0026080011b08002dd05cc6100040800d03002b0880500838e800ee0803e0f0003e481ec02634c01940812f31001cb4809c74907400300d3564004c2c3e5c00062cd7e000b0080189d001b8080fa718be4000e41b510001c094dc1300001880200808fab002b1880300800269065ca88046080b56900015c808a08097d300061880500800727005438803c9dd960007008000e508000fb111301002aba9f0c00081e84740012081cbc70005c88046080473900891c806e07ae9001ae08088d300021c802c,
  0x3c6fc004a0804b1f00130080dc08000710800083991e79023c758a50028c0802ee70077588026080031d093f94801c0937fa700000c802a08000e501446080500800f2909d6c0802a06b66c001c080b3e30007bc807208001eb82ae508116a2ed0401aa136f300070052530000c029208006c081c631000780803002c820001a97b37c006a080007108001cd0373990086080013704a5348076080075575f2a080500aef80005207a0f4015804d324002a04a1280072099f04003a083c2ed000180814023e000019686604c0002080153702503080ac08048e5000d6880200806c8007e08004933610b480be08019cf066e408036080035b009f6c804a0802f290005c0800a0800b03003b94804208016eb048c188054712080028ab0fce400dc08009ef02bbe482de02a99800a808002511ee5d8803c0800db7266830804008001fd5d62d080d8080588d010e0080080802fdd0123b08018,
  0xfb7e800481047c8000c054460001e022afc00240f710c014a20073800fc0802a1d02d5b080d8080183b03d66081ba0827bab000294815240ee3800ac08194890002d081bc48700800320801f510007fc800a08085cd00288080260800a6f00d4a48028127c140006080bc3b0010c8801804630800ec092f3000107a0af000500800419583b70804e46f70c004c432f6c0126021330009e0800e2f00ca94805e080d169000be880e45e1b5002280800151080079d010f8101d608023c9001574814a08005e703c44080180d41d0002402aa2800dc0800f4f47ab70806808271f3000ac081320804e1d000b8c8010224cdc002a0a14d800080801ca3007dc8801208003a102db24802a08015cd04dda0805e83b71c007e147828003e0eadf400ee0b3b50006617fd3c005042732400be08001b700da8880060b19840024,
  0x18710800301898d800180802fb300aa6880c60f3d04007008015c101eb648326080a42300823080840803853016468816c0804cf30234308044080099b003058802e080031d00f9cc80240acb3c00600b7804000e91c2680076080071f3e9c04800205f308006a08005cb014424800e0843ecb0002188004081ab81001200801a080cce9005684801808001af03eb24800a0809113003198804a0f040c01b6121e980328080035f00e2388090080025708006d9009259000222f49c000410f9bc003e0c0350001c0800443049a2880209242a8012a4a90c40006b19498003203e5ac003653be380070d990680044080127d00448080160b7534008003df9c003c8fd71c00780bcf540034092ac0d00003c80e402625c013808008533039b481ec08a0121000024803c09dcfa100000c807808029bf02d7748002080158f050f08804e16f43c0012,
  0x800af1003d888070080032b0161e88014080048b09407080180401800004023bc8008c0802fdb002ea0800a08029a70009848002080002b0aba1880128fc20c00241b43fc008808003b303cf3c802036b63c001003090c007265c508005a01c974005a04c26000da080931f0082dc80580809ac3002e448066083ac630000f080302defd0011a08000e3079c5c8020080fd55000bfc80d257d3780364080dbaf00447080de0800599020cac827608060cd0197888080058b3800780800b1101fb58803c080013303e1208004048f18002626e8ac004c126414002408002410883bc80142f0e34002402308c001e0801ad7032b40801e084cc40034080425500bc04801e85bc60005608003b3005e048096b8c808006608008c39d2c7c80220829981000108801e2092ec008005899c00e208018b900fc1882300a4f08002e5639640092,
  0xb3c6400180823bf70010d4801208001370388b080c603d4f4007e082038001e0c30fc0068080c1490005548016080017b00c3f080de0c00fc066e080038f00d5f880f00803ec5042d78809606b704000a0805b1f005e08805a7277f400f007071c004a0622900010080427d0007b0807a080061709f04c800403a20c004408006f100622480060808ad7006fa080165033f40002080511701223080160801337000d748044049754003c0895207000034801c0a1964001e08006ad113af0804e0644ac002003113c003406015c002408025430023348032ae716000ea0e6594003c69cd84004806563c00360307e8002208771d1000174802a080187d000d808018080040f00a53081c808022870036c080ae080bd59000e0481fa06a1b003fa08035d5013df48260080184d00134c806c895ad4001808586c100020c803a0803f0d01f2c08044,
  0x28abb8001605370c001e0800b5d0089708002080077900dfe48030093d24002e0800d2105b410802408034ff05632880c61ed53c0096080658f01689080020800a93006c4c800610dd80001c08000a709a8788038080587b0028d8800a25aeec0042198fc0006e0800151080015b04ae3500280804a5d004c2c800208013930011f080f0096be4b00001080120806251004a2480124e36b800a0080444b0059b88050080629f0034e88066080092f00673480183a9d6c003c1a9abc0082080c4cf001290806c03a7b8062c63aa20007e0800259007d748006089d9cf0000b88024081227b0002308144066e4800cc08006bb0029508016080067f058584808c231b4400722a6d880028080334100f3d880a8020e08004408000bf442460802abb5a0400420801ae30031e880160c8e7400180800ed500870c800e08099c70087d08024038af8000408001610eee0080140818d31000098800a,
  0x8006b900235480280800097024174802c0b87b4000408001330452948024080e7cd00041480020bc890000ac75bdc009008000df02726480560814ebb00145080b40381f8001e081abcf0004c48012080b9150002788004080670300336080301000011080002f1836c1008021f2c000180803f7d0008508042bd058c00160800c73101760800c8d78480078072ac80032080026b30f49c87d805aec400180804d2f0057cc800853009c000c0800a21001e34802eaed8f0003c080077303f9a880083b3b880004081fdd1000480808008032cb00d48080ac08169d3000138802a080510700138c809e08112a50031a8805a0801777004864800c0807f6100055480942f304c001a45a450001673bdec00080204ac001608000c551ee38803008000616dc03880200a06b8004608008710358a4802a2e7b980396080010f080014b00f0b505360eb21000580803fbf003b408026080ae1300350c801e,
  0x1b530004608021c700102c80360808491000a6880f80809f91000358801008175eb001ae88054080006d0405008092223a74010608024dd05db1080cc0b0208004a0800c25058184805a0e6fb000040801bc500784882b208001af0dcee48048080051b00e7e4808c0657940012266b58001c04128000440801fd30068188042080b2630017bc803a0801319044a0081225771a400821ad3180066a47f2402ba0800067080016f02e95900061cc6fc003c080058f008bac803c041494009c103d14007c0800239120aec81101620ec003a08021e5073c388014081434500059080f62579b4004e73833801ae08bff0300008480b00822b11000b8480060801a23000940801004ea2000320801a7d01af2c803a09bfb8000c04c3b000300802add034b308024086294b000048801e080015b0caa34807e08007cf015bd083e605b2a401ec080235904615480a80801bef00c60481c8,
  0x10aacc00080227840090080033d057e3c801c10458c00f0080103d1319c4801e080800b01770080f86b26d0008e08007c3005ab482c6090f88007609705c0336118230001408002e32e84e8800408004071d8b60802611b744002408034a5007ad480a00802c8102e074804a08009f7c36f9880100800713035f28800205dafc000c11837c001682377000080fa400001c081316f0009d880840801acf0036c08008080009d08000bf06e0f100960809b170001f482d008013910020bc821008e6940016080acbd0083b8802a14480401320800047080007f84ca2100a4080800f00ce48811408009eb13555081bc15bf18008208225ad0004bc80320269f0002a08006ad0079ac806a0835f2d000078801e61b00c00540800e3500aaf4802c080a04f0001848016080003508002f91cf201001208003fb00525c800c0362f400300852b5900009c802c082ff6500014c804c5e8f2400de04b9d80104,
  0xce8b10000408009551ea188801e3398f4000e03ded0007e59edb4007009270c00480831cf3000084838a024ab0027c0893f4f000018801221bdb40020080214f1519b4805a0800151236bc0802808024fb005a3080863e329c00a2080a553001720805e0310440050080222100680c804e2c88b80012475bbc003008027a7003344800a08000f144c130807e08028310b53d4806e0ab8451000008802e081721b0001a48048080768500395480c808089ff008efc80b2067bd800c805fed802ac08003b3080064d003ef1006c08005fb1f7a88800a08024a101401c804208075f50004808182304eec00a00f6fe400ae03bb20014608140110002ec803a080c0f1008e208044481598000a081e5750003fc804808007c908547c80e4081e41b000b0480480804339013d7c80120aa2f8000808004ff0088e880100269b800244ea5c0000212e69c001001f6a4000c,
  0x80071f0075c080d40443380030080127d106c588028043908055208012bf06759c814a026cd0000e01f2a400602b166c00102eca340030080013d030c54804a027d40001e0802e0700954480b40800d03002114808e080e4c7000600800e8fc2dc00480800a9300e2f480460800db7014b68800c08035090027f0804e0895fe900003c806e047428008a04570c007c0803565003234800c054fe40056aa0a2800360345dc00541ee44400cacf2c400174080078d007548828a08005db00928c818408000290d69d480680800be91f38c4800608009430033e0808e03cedc00200a1804000a080009722c6b0800e144ba4000c08064db02321c80223184f80036080012508001a31071fd009c080037704110c80da0802e8504ba60801604f3d4006808025810154fc80602167fc00720800e7d001a00819e83a04401c02ce0d400320811e1b0004608018,
  0xd4781800a6082536d0003b4817608001b162b180809a08021b5005cac855a08a4dc7000088803a0800f07032064802ac666900024080011b498498801e08000c508004bd04ac35002a92ad38012e08a555d000044803a0800d030232088032022204000a085110005c0805e4900a0d8805835a408003608000bf080019112cedd005457d1ac000208008f910c1b0808268202c00300805045012c24802008004b1095e0c801274cd0800060814b4003001d80c004e080afd5000320806408da6800b401cc500012019fbc00140800e9500b01480de023cf8027608012b33ad734808408e067100003480700801d990010ec82360800161080033d01619941a2080006b04a424807a08002d7005690801604f374000208004810fef8080466af14c00ae047268003c080014b08002510bda210024502b18002601b31c009408008590d947c801808012df00437480fe131a580078080775f0067a88004,
  0x800493305c84809007c43c0006080d171000bc08018aeaf30002e08005650477e4838a6965a003ba0801511001fd481e007fc2c000e01e110000c1961c8001c09a0800032080079d0095a4801e0255e0005a8d2324002a08004b108a9b8801e080357101e98c802e08038d70198c0805a060dec000210dae800c008ffa0100003880180804b59016dd88006081f5d900023c80100800e2f0c30b48008081a81b0002d480480800d1353fa34800a03aea8008c08021e50021208004080061702dd08824e0b5a9c00406b487c0216749e5003d2080069d2e593c8032293d08004e0be5fbb000004800c0800a753e2b8c801808006fb029c7480300bbc2a5000004804608007cdad143880440563b0005a08057470003ac804e0818aa3000b20802a29c71400b2080b91d00109880243727e0001e0804531006ffc805405ba340038080390100a87c8072084ecd10001e88078,
  0x1f8e2000340eb218000808084830095d880660800f07034f3c8078085df970000bc8046080023b011ca0809cd75d88001405c780002e084a8c0384a96ddc0162080040f007db8803e100007116b82c804e2de5c0007c0804919009eb88026080062b3d511c8048405e8c003405973c004e080018d02c47880260d39b400340803373011964803c080f15500063c80120e53f80032024e3c003003c27400060859b8d0001d880060b5054014e080002908004cd0b98e1013a41b30c0022542f8800202312d8003a08025bd00345c80d210197001a60807c19009854824a0800301882cf084080d6c200048bad110003808009f70e9b60801e2911fc000a080099b0020d0800e0800089080012501e8cd00364d4f28005a06569c011e080a1b7001e488080594718008a19378c00047901f4004208003476d35a8801806d728000e,
  0x81228f00087480a00f47ac03303f78b4002413eabc00ba08b650008608011591965dc801e080038b2402c8802808160090002e880068c0c1c000e11a5b0004e0833ac90006ec806002de6c0100025eb40116080085f001f7880d08ecf38020610b824001673e330000c080001f0cf6788038023678000a08111e900321c8002081813d000230801e09462df000014809a08000b5384fc0807808000e302f97081dc0817f5f00174880126f76f4000a08017d501e6608020080d67b0038e0800c08013f9000c38805a04246c004e0800c5b00d228801e08010c10026d480640c9fcc03ce0b47fed00000881c82c6e8800cc0a4530001c2709a800240803215000f308014087c7030000688066aa0d3400b8080259d0017c480240800fad00fc6c80020800b9900134080280800191162cf080320957d401660800277053ac080186fa290001e08071690002ac801a,
  0x804e05001e94809a02af6000600551a0001a0800053bf737c81f608000e5080015d0426c100f053652001b00800ce51ae0808036094e6e7000024803204613000be121a640032080166d0080f08018080a2d700152080100800c8300cd8080687510f002a008013d5000e50826a080110b05e9248028080008308002a502391d0042080b4b50001988024185280000e0800a311765b4802a1623d0003a047f4c001a08003d105b348801008002e74606688012038484005a01c1d00002dc0564000c11170c004866ace4018409a50e100000c80bc080125f002c74801804e934006a080021d01374080080447100064080096b05509880f208000fb0268f4800a028b900020022090002a079a24000408000c7352b6c80ea55680000300b8560003008001670153c0801a0826d05000a4c800a080ac39000d38802c0b2c60006008005953143208004080082104fc988086,
  0x34a70002401f7e80018d176d8000e080035f5c7584802a1bf238000c080f65b000bf0802a01a744003a0802e0308b008801e02e4ac00980f2dc4005a080e5cf0004e8804e080279b002f24834e5f87b002d47b5568000c0257d0000e636164000a01f9200020c7a9200070080003508001cd043ec1005001e26000c608003d74f1d3480222d28b00092080009703ab748040060f8400320581a8001001d538006c080594500153080844f7838003636c08400a4082f81f00013c824402c9dc00a4083ef4b000094829a088df000de08019a9001fcc824c083372b0004ac800608014e3004570801c08512150001c8801210e99c009608057d30026e88078080139111bae8801472853000120803cf70269a4804260dac800220825e1f0009b480541922f40012080087100e62880a20820c2f000594800c07e7a40014,
  0x6f068002a01f00c001601d7d8001808000d30183488006090c9c000e0805aa9014c2080400800a750265e08032bb1dd4001e080202900ec0084da080228714496481bc0803001005114801e08000df0132e880520993cc001e080019909c79880182355480012080064d0041f4802a082f4cd000150803c26ccb800061c875c003e0801ae30f4e10808a080fc9b0027ec82980811e15001bb4803869247c00367dcef000100803139013830803e8f1f1c003a0808759000d208012080079d005a5480242b821c005a08422330000c080060804e670012fc802a080011b080012507d9a1002408017e108a1f88276081357f000a748054080468d00077483ea080062b002730804a08000a30164bc800c151ef40018021344000447d12c0002087c325000028803608000b3080016f37dbcd001c080246b04c05c803004a5ec003008006c52789c4803e08023c503e6488018080c4330046a880e44375d00340,
  0x8076850029e0804e40e22c0096033db800604bac780012057794002a1e0ca0001218c70400ba080015bc55c588004080065508008330024c10066080004905624481f408018490529248090080280d03f34c8034080875b000834800e08135230006c880100986e8000e082e5fd00022c80280dd37c001a08018a700e7b880160811d110020c480e408000650302dc80a4c0422c03dc08024fb00116481520803bb90007d080580427e00006b10f0c003c085fce700006c802cbae2fc000c08004690071d4802a170578002e080003508003cb06909d007e0be440009608045130009548008189a54000a085b73b00003080203fb090001c0804c33021a6880960d1f6400427bf16800481f1d78001eb9c364002a08064db00a428800c0815913000b70800e080022d0094948064080181d00b82c81bc08011c3037fd4803801e7ac00360800f4f0d3bc8802805f8380008,
  0x80055d004254804e080205f0078d880140800f6700950080186588b00012080077918b80c8034393b9400566990280048081bb510007588004080008908001cf03c30100180303f000900918f00174080006108000b503ee09002c01de100024080314303bf6880180801a870456e8819e08008cb685f1c81920805f65000718803a04c34400f60800a31005388805008087b3008c0881da0252ac01d4081268b000bcc804662a390003608417af000234805607e6f800781a529800040600600030080046301ecc0802408e173900004880840800f434526d08026080ba2500128c81721686c000666fb10c001808005d1221e14805601b00800d208005fb34060c81720808a41001ef0809608106d9000dd4804804cc8c003e7cd888003c0467e0000a08003e5d4dc24806c5522f4001408085b700b4d48084cb570c016c080010f03c98483480805e0700b19c801e200000b1755608020,
  0x812407003a148012082dd3f000b40807a08005810039a4800a09c1329000018803007fe1800120803fbf01c92c805a0800b570496808006ce075400300203f400140800cb9001204802a08001e700aee8808a080b269001b0480523a28a0001208027c50129cc8042082368005a3e7a2c0002338d80004608001010221dc804e3742c80060085c9800620801d23027d3c80a00800de7164a3c808008020e700283c80d608031190197e880120800ae7032b74803e3c8c38004e06975403d202a3c80426080028d04a80c803a0808d0b00052880080595e8000a63e6f400320493c00022024bdc003c3534e4000808010211b0f448022516ff00086088a4ab00001c80288797ec00240823f770004d4806c08009a3765f3c801a08003df2a7000819609585c0042080ebfd0000f080680803445001a808064abe59801b80803db5001aa880420804b3b0006a48280,
  0x8dd9c0040080201d042a5c80e4099af6300000c80a226cd1805640823c6f0000c082d60801a230014dc80c60800e7d075f48803e6b70740018082646d000484804e0c0d40003005582000160806079006fe480420800a9392b4108006098dc8500000c800e0800d695081a8800c57f85000660bc29c000c06cb840004db2f64004aac2370002a04367c00060800115070d508018081544f00022080360d2f04000408007d3004dc480120b470800020801ca3187e2c80e408002a507dec4801c980334003e0491d8002a030bfc001e08005290ed21880160805aef02163c80081ea13c000c0858303000044806004935400a80803c01001a14810e0ec4f804080801c4f00273880d2080635f0097f4834208008a5020c808040181800009c080019108001c9008e3900240800347716880801e08003e500756c80801f187c00c0080038b080041b00a03d000c19e3dc0064,
  0x8001510fd2c881300f9978018c97d4c000080800095080051103e5110010081f30001a08006bb461f2c80340804799007464800805db2400764c3398000e02b7fc0006099adcd0000108048080118d24464080286380d0013806f78000609645c0000e087a6cb0000ac804e0867945000028803608005933cb56480120801d750310a8800608421f90000bc80220801b3700ebf88012a7b6ec0032034120001c0802c4100547880d4ae2a400064080019104db98836e0800c0b005fe482500801a3f00bcac81701a227c0006030d3000d20c6936f000004801224374800060804f63025cfc8052587b680048080b281004098803808034bb002668801803672800100801bbf00b3b8802c5ddd30000a080023b0074dc803c08028db00d194806c08008ef48d53c805c081278b00016480700800061080038b06b8a5003c080153729901c801a08058c701bd7880308a05c8000c14f870001e,
  0x80017b03d2ec800c0a007c001e0804a81005e78800a080b8a50002c4802608582830000e8804e01b6d4008408025b105038c804e08002090201e882920ddcf4003e080b9cb00b06880d008a896d00004880140cb4400016080010f0800185053125001e080033b0101588072080085f00584480ce08004c7007d7880f0085c70500020881ea080683900111c802a02493000321d5f5400340253bc0120687aec0030080008942039c806c0818c7d000e7c8038b9aed400100804bbb00b61c802a080025100bda8800c053fd0008c0800af300186880360c8a75700000480880801aff0012e4805a08006bb4a2bd88068080716900f548800c080013d05fd208036080138700127c80d204f1b00042080b657006b6c805e020af00060080107b0b3f10805c0808911000b08805a080112d05e954804c080570100072c825e081cb1900093080c8080d94500160082d4080008b080016f027be9002c5a5c00007e0800bfb61249c800c0636dc005a,
  0x801edd00078080a80800655010a10802a0c5c4c000818ce74002e8d8250000e189cc4002e3133f800140836fcb0000b0801e0808bf700095c8006080549d009308809a0f6c3c0230861e5c032e01b34800380800d4f0b0bb884842d5fa0000235509c008208997c90000188074080085d006b90800408000f1581bf88048512f8800082955e8001208016d900445c803a0975f00002085c2b7000154800ab2a95800720800d2d07617c8026080ea4d00389880780ad5fe3000008802808079ab0131888092043e8c001001b444001a0801337003a70807235fa440078208e14002201f72802460801b910f9c548314082d91900031c80e808002651407e480260ff9f80010085b0cf000288804e0b65ec008c08102590007b4805a08008db02c98080d008001b111472080360803d9101695c80c6301bd80092080008308004a902333d000617ab08004e,
  0x800eed502338801a081e6fd000374800a0800071080051b04eff10026544d4400240db36400100813bbf00018c80a42b24fc0004173a3c0024020f4c001a08024f70016f0827a0801073072d8c806e08020ed0e3560805a085b67f0000748036027f8000d2a6110402b008001e758d9648018098f34700000c800812b4dc003424987c003c05ac3c001474975c00f00612f4016e1e8228001c054e400020080048b0c0d0080340929e800262d062c001203887800820800fd102150480ba08098cf003db080260818fc100025480be0800e27016c08802a0800dc71a5584800614abb8005c21463002a608009f700c4f482c40806cfd0037f4818008001af085a8c800a03241800840800a7b81d7a08024082b171000bb880360806713011e44810810ed14002c5b4ef400521a196000242fbdb8001408004a900c35080a2c7fd9c0076,
  0x807b01000214800406783c0030080730300486c803208017cb247a98804e265fb4002a4c03880016705ad400120aa8980020080d8a10064d8801008005110327488056934bec00540800f7f0064fc8028080095f00423c834a080156b0056e081860808ba30004c481e045147400d20800dc700a73080580800d8b418e00800e0804bb3002264805808007bb336774803608024f5011e38801e08001cf080031d00df750014028c3c0088080071f19e11480120803e230071d0805415e5680020080cca30004a881c801d3a80052037224002008038a701fe7c8004073eb400b0080a0db00e9ec801c08011c501440c802a08037c90016e0803624894c006e08072a300dc4880460804a3900bea48018077274001e19d76001e01204e0003c0800455005f8880082f7f3800040800f0b59a2d08014d7e5e8006a05553c02283f1dac01200800dd500102c80620649000064,
  0x80074f1ed5c0805c080155f122678806001c5c8004808009e34fad5880300695d8012416b930003008027370006f0816402ee080186217934007e1716a0003002f50000040807a9b00d4b880a2080006502ed04809c08e470700003c802a16b82800e68c42b403d6080017b0ec7f080420802c9f00c1d4802a08024af0c3228801e08008db0faf2c803e035e60005409d208000608006492e4284808808063ef01d1b480120c0c48007a0da1c4006c0805cc3000874802e08001670247508024080245f1243c880020805a770005ec800c21313c004c082df8f00021c8026147178002e081cf0f000ffc80620800f6702b01880520813e6d000b4c811615a208079629d2c400600804091000fb4807a08059b3015ad8801c080004f0a35c0804405dff80118081762f0000d8805c0801ddb000b90805208006d90091ec8012c4c90800120861f7f0002348032228e00001e,
  0x80035b0e80bc80122fbec0011008093b30033e080300804261028540801808001fd011f908010080364f079a70800644e23c00180801db30009cc809c3f40d4009c05472c00180b5bb4000e0a1f22700000881060ad82c008c0978ed300001481de080374500439880d20817a1d00078c80603c0d7400b049631c00ac0804e0501dfac805a080285d0790f8808c021cb0007e091974900003481b008001cf018a4c80040a0b9c00600800377080050b004ac500123f93d8001408564f700004080242680280162080d21f00043c8222082093f0001f08046043e2401820263e0013e055bac000408001cf0b4ef48006080005307f4d0801e1865f400a20b35b0000c055f68005a119b5c00aa237bf00138233140000a080526d01122c80120804b7703ae18803c080083f00453080240800125080016101294900140800d2b47aa60802e080a7c90006fc803008001856357248012,
  0x6444c0032051d60008e669e34002408005cf04a1cc803c080064d25e36c809c3cdbe40032d0f5080028080993b000be8805608ea4c90000148156047b0000de080012570e88480580806b57000a2c81a608020a104281880ba06f3ec01e01080ec01a808009a33f0054807208068d701f9e08002080cef50008fc802a1791f8004c449f10001808007cf4d0340803e0802f75004a6c80101f2a5c005a0806fcd0008708012371d540066080064162a480802a080099b551f1c80f0227ba4018604dc4001a00800685036a0080060802e9d001684804201ddd0001205aee4002e0800fd100f33082de065aac029408013f90159bc8010080100346638c801208001ebb7a06880124d77a4003e08024cb008fd880c408001510469e08020080020b060d60801808033b90018d080280804505004c20801a080015d01f70c80120802fe700faa8800c9d7510003c080006708000d303b309000a,
  0x8049450004988048059178004445e4e000700800b2300834080268b792c001808003e5028e34802a0815529001df080965a6e440064080480700714c8312080063d03eaa882d00837f1300043880d427b39000fa0cdaf400fc02013c00c20806fd70018e0801e05d754003c091cd5500002c801e080006d080023b0b7e91000c08007c342993880a217b6ac0024080441700128c80180819b25000134801c0802ba3009bdc801208037f7007680800682b594007e01ace800180801693000a3880361061f4000297a3d8003c0801e0b000e60804e08006ad006434811a08004e1007b70809a0800f43001c74818e0b8dc001f608844a300009c80b009239c01d4086e83f00002c81600d58040030574bcc001413f12c0042851480005a624ca400546f040c00360812c47001958812a08046d503744c803e0800ad9002c78800a361ee400605acf540048,
  0x8020b90456b4804a070d3002520af36c0432185278001602b6a40026028430002a06a5ac00048054dc005453526c0060c4dea4002a082dddf000078804e1fe8c400200281cc000a080136d01f9c8800808001fd00be18800408000fb552c308030088770001e4f374c000e08026830bb5b880e2287f1c000c080025106e3c480800807163002a1c8018080050b3ec8ac8010080098f0052bc803ea5d2b0001c08002e3010518805408f7f6d00003080a80802593010020806c1b019800182e807800fe080465d00059c802e08001e708002f5008c410104216a28000611a134010c10ad0c008c0f851c067e08006530046008012087bfeb00002c8018528ea40010080236b08e6bc805408042cb00c1bc802008700a5000094801c046e0c000668ac600048080001308002513efc1100c0080013304e51080b60875d9700013c80b807ffa4001e,
  0x915f78016808003f50800a750037c901760800cb90134ec810c0806a4b00179480b408549850000e480b008032e90221d4805e0800c0b464d00804207f344000e080021d090fe0805a08004bd008c7481002c733c01760801c450098c080fa080006d6a4fac8048080be9f00054c80780811e1b00302480303464ac006608091bd0004208104438f08003a1555d4007439fc8c000c928b640030861994004c0a9d55d00000c80260805297001e208016080003b04cf8c8024080146b020814802625d42005320800bfb02007c80b6080066542595080460f864c00bc978bfc000c01f34c001c080366b04f23c801e0800199028ec0807808069b500cff08138080004308002390b892100de080153700401480660988f8004408002b312fb5080d808000b30479e0800a0800d8162dd2c80208da16c007c0800359029eec802c0c3970f00000480f60869385000070801e42065c009c2233dc00be0805e390005a0801e,
  0x855f1c00b808133d30000e48006082410f000378803c0800185579420802608044ab001844803c0800f950050d480520800c410037f8805421e970001a13672c012608021e90355308216080010d62f38483ae0801afb14feb8806405da80001e08007bb0025a4801281822000244da8e80024081b0dd00057080540803b5f004878800205cddc00720800b6f19ae0080c6045fd400520801da507a1f080362ef0ec0048080560b00030c801808214190009e4809c0800a9707f4048036063f000092080051109c2fc800a0800445007ff8806ca44510002a49596c009e6c376000660803341000974805e2000003551c28819877998800ce9ed62c008e08005510800623003b11003c0800a8b1fe7f882700f31f801584b551800541b9dc00030059420002a082746d0000ec802e08007c90023d0802c01abb800a201ffdc01021644b000100800bdd026b50800c,
  0x801147000f588012086ce3900008c800a068b5000680803a1306ec2080c4080030125c12880ea0458c4006e715808007808601550000e88018114ad800644e9180002a080134300cb34809008006a100651c801a0800407ab06f8801e03fc1400844e1a0c01e0081212b000d7c800c0800727005dbc8036b6df1000ac08b0bff00007880721c080c0006080044923aac8810e1d51dc002a0801367001848808008018d1026f988070068508002a08006ad00cc54805608015c51ccbb8830401aeb000a808000fb080011b0aa821021008004b11bffc080182c3790000c0803a5b00358880860803079002114809608000ef080012522bf41004c0800dab1336f8800e08030a9000f04804c0800a49006e7c8030080034701af948078080060d5efc8c801a080044564b1708010080028107c59080067071b4000807f3840006080189d02790880640c0a20006008001390140a0809808019fd01dc3081a47761e8002a,
  0xbe6b8003003c72800600f7d38002408069b3016f30807808573e30001408262ad5d0403a41e48d4011e4bfa380140053a380006083c94d00004c801831b20c00360433900028a819800020080115900e0c0805a08032d10036dc80102e926c00846b2044001a073e5000a60e814c004a1130b000160801bd9010eb4803018da7c003e85b17800a20847d050001c4800a66ab90007808000f11f440080aa083ddf90001e4801e08003e5372f50800c0802beb00777880040800469ca00b0800c0814a2b0009d880540801a050028b0801a041bcc00a80a7f0c0004080ef4d0003b481220f65c0010c02b45800a8080092f0139088038083111700026880120809b45008c5c80ee0800f7f604de8800c0c5f7000f008019db036210860210041400188592bc001e080015d194780801c0809497002fe8803008041150012488020,
  0x10ff58007e0815e9900049c802a080033bd57fe8801608000710212948092b0001800ea0a5544002e08002c50daa48804e0ad4fc001a0f288800be8042f400a40baa34002e214608001a0263a400fa080022d0483f080081152a0000a81c4d400206da9fc001c0809d0100b334806604a718003c32dcf0000812efc00028095190005a08006830086948072027ca8003e0800107080058100f38d001e081f97b00056080e208008f9057abc802008002a501c024825806571c01cc08c4c670000548084080718700084c80369c04e000321729dc00840800649029324800a08002f928f6e080e40801ac9015468813a08018a7000af4828c080beb70063b480d20804133006498800e166b7c00220828ccd0002e88012080152910c584803008917a1000024802a721b9000082f8de0000c024158006408021b513fec0800c081bb590004688008,
  0x3b5ec042808317c500032c8012080474d0037188006080521500db2c801608626770000f08032080f40d00026c802a565eb80058bcffe8000c08008db3cb010801e01c22400b02edb54001608000134a9fe8802c08008bd06b77080400869d001be080c1db00014c824c08587630000f4804c100008b0718ec810a069c10003a08003c700c444803808024cb00113c805a0aca29300000880461ed1dc001e18e970001e08011630056348036080146f001998847c08016130352f080d003d410000c0233e8002a385674002008c7e8500001c801808072770015ec809a0edde0008cacbd48007608000ef010a0481920800de718a0f880440802ccf001f9080781c73c0001808109db001ff080ba0800a81048ae480163b63d000060211d40068080909d0004848088080404302052c8146034388000a08df0c04200815bb90000b4804e0801efd013b18802aaba20c000e,
  0x85e32d0000c880180816e8005a080083300464c8012b11ab0005808001eb01e5a080180802e030005d08080083990001e080007f080074f02d1fd002812809400600859cad00006c80ba08014b7001e30805a080299b00375c800e2121a000361c9c34013e060ba800dc28d34000321686a401ec05e1cc038a06d6d00258080031d3b8c40804208030e5006b24801e080163902ce00803a0800cfb2bb8048048080026b01551c8008080a29b00bbac8010059d3c0054788a2400480862ef900005480120800f6b00123080060ba0b4005a080835d00d83081580801e3d13a0008016080ec7b001adc80360fa9c8003c08067ab010bf0803808009a9004180804c083fd99000258805a0a9074002c080538100065c8004080dd690023f48048055f14000c1ceffc005c080257300688c800a02a2a0005008004a90ed2c080b846365000020ab46400f4081159d00060c8024,
  0x80a7ed0002a0803e040e5c003608e5e800180800071024ed8804608009070037748048080018d2a9b1c800808047350233ec807e08076f100d36080dc080092301ca28800e052d6c01e02a6b0c02fe08005cb06807080321b4f94000408008270021e480729d4940005c10e0f801f80800ce300e348823e0800a85b7dc8c800c2b51440054058dac000c0800097079a04802c3e4fec007c0800095080010d5b8d75004a32eae0002ab7fcec005e080b07b0063f080a20803a870007448002080baaf0001488012086836b0001048054080775f0003f4801e72b680004e33c86c006a025a70007222cbb400203ef2e4011e1f03b000a2934efc02a0080669700c2ac80500800aa902ec6c83d01e32dc0066085da00032080445900046c8078520e1c00de2348b0000a080f377001fec801a09526a5000028804e14dfa4002208004d5009d988008,
  0x805bc9023b1480326ac270001003f7b000b608004ff4e832481b0083dea700005c82e204aec000640800859199e48802c096bffd000020801c0455e8000c080bd9b0066f08008075ec000b20822e4004e08003054ca3408018082065900075080200800199604310803a0801ead02735480ce8108c00072080a3e500d21c801c0fecf401c40803b2d000cec82ec70a6ac002c08230d50001ac8010080038b00c68480b4083ddf300003c802c09b66c00180c001400226a6a280060c66a6800140801db300241081b0080ecbf0016d0804008001e70076b0804e04bcfc002a3a0920001a0836ca7000064801608010f12fc58083200803275007540819c080204d011fe8800e53441c00288deb44001a0806b9f002158801015001800c008000ad031ab881e201a8dc00280800f59005c7c800e0815a1f000908802208007d365ca9c801e08008e1012dc880240206100078,
  0x816dbd0007d4803e083a680190080a6e70042188084080067940a7c08024023c88003208003e5013c6c8034082043d0000b481440801bbf001f5c805408b464006e08015f7019ea080a2080b633002c7481800810bbf003c4c80c408182710000b4812e01dff80006080480b007a5c802208027e30232c880b415b7c0048e0800407040ba4803609c9e8003a0800f312e3bb4800c08004550280ec8002106358001c30b49000240bd8e80054080003b1b0000800608028bd02102480b611bb8800480823d77000998810202c25400de0b547bd0000088064058d1000660808a8500020480182f166c00721ba3b000201c9310004c0800eb127e59880321c52b40046084eb8006e080812f00242c801205ff0800400800d8507fae8803e08211a500037c80ba08002c50075f8808203c30c004808092870015e4800c031674001823028c0048080043f31626c800c,
  0x8f23f9000060800e0a511c006006088c00460800a81003ca8802c0950a7f000020804226d3d4009c0809bf9000244800a080e9a1006f9080022d806c000a459ac8002a0804705032ed48092080ca5b000a0080187e26f000d08564100128081737d002920801002cdc0008c08023f30015c88060082eaa500011881da08003f501f1d48064db753c00f8080bbc9000374812ac5dca8016a081380100188c805a0800da311aaa083644973e8000c083f8530000c0805694e08c006a0816d170006c0801a07df8c000408003a92ea8bc8030083017f00015c80780800be904fcbc8012080123101383080480800065080027708e50100ce0827ae100022480287bb994003e368cd8005ac92a5c005208016db0066c08038081952b000a30805e432474007808000131ccf4480440802b4f00053c814e0a440000a4082277d0003888150d403f8002835812800622f4e840010,
  0x8039a7002338819c0198600008100001f080002f64cc31001e96622c0118080254f0ef21480620800c5b05726080d608bb10f000024802623ce88000c0801d710011f0800408003377aba28804808001b1010158804e6f3474001818b634019217e338023a082f59300015c81bc09c4b3f00000c806ebb4b00005a081e60d000274800c0c6e44000a080044505f820803e0802b3300a40c80c479161c00f028a994005003920c00a612acb000082712400076080085d0281f4802c081758500086c80300247c40006099a1000240806dc3012838801208a3253000034804c0802b27000b34804ac51848000a0996e9700000c8206080020b586678800a0800b9302aa44802c0800bdd0c1dfc8012080109d0a2a88804c2b851000540800c2515faf881020f8a0c046208054c5005ac081a408001cf06ad28816e084516f0000e4800e08218e3001000802408002cfc0b758802a080128f1a6b348022,
  0x800e59007b4c800a0800bb72c20088030364a880096433a94018608003d101665081100a0d900466069384002a07a3d0000c08001e7008898807417a07000de0801931001154812a08006cd383a60803c0801b470083b8807a08005c90265cc80605a9b0c00c003021400400520a4001808192b50006e4804a080153d029f50800c03a26800120801f7500217c806c0826d530001cc81364463d0005008001cd016490805808078610013e0801e08003d7070794802a03093000140801693002b4880588851980050080d44b003428805a0800b9902cb84814e080084100a15880c8080713300032881060803db501f0d4800e0805e75000530807c080c88d002fe880a8428f88008a08073c900480c832008021130114d481060866d1b000078803c080b8210013b080020230bc001c08015cd00c77480080800377006c4c805e08039cd000648802032b138009008014bd1f19d881087e04a800f0,
  0x1c064800100810a7b000be88014080016f09076080dc040008029a08053470004ec8168a019dc004a080a5610021b08036166054002a0800b5702c15080d684618c038a08004d505a4b08008080006b3722c0800c09f8a80018a20c68002e0801b4f1db6a4800e080cdd9000b0080420a990c001c0f651c000c0803f8b0017ac803e080078b00d090801e08059e9000e4480660844e7f0002c8800408006490325e0800e0803d85009c4c8028c1f6140098080385f002dc480a0491a5403b60800eb70496788060b14b08001c080982f009660805c0f750800520804e91016aac83500800fd1001c0c803c96402400660800095093d60805a0ea824000608000b302c620801008b11c90000c080620803c8904bf1c8070080dd6f007c2c800608144c1000a50800808001758391808028b78d90003e080033b0509ec80180870b6d0000ec80301a701c003a0807bef000690801e080e6570006cc802c,
  0x9bd2af00000c81c8a0166402ae01db60004608191ad000174801421337c0012080003b0800133153ec9001c3093f0004a3421e4000a55a5f8005657c6dc00280802c59000ec4802608001e7312da08010080065300af80803c0249a802e40800623c145c082447d7fd800240800089035bb0802a5bca04008008008212db914801208038c5018aa88018051038000c0821c6d000a108030080a07500aa90801c841638000808000a308000df6d022900340808fb3005820804e3df0bc012808010b1150e9c802208068e100fb10809c080006b4fe168809e080597b002bcc80300801a03076714800409792c000e0354e8008e0801e010008ac82782f35e402622f59f8027613f9bc000808016cf0205948012052c58001e096f10b00002c803608a2f47000020805803903000500800427009a10803002f6900064099dc8011a01a70c000e1e54c80018,
  0x72c258003c021c6004e650820c00064318f80014074c60001808003fb6cd5b080341a0b980074cddde0000c0862909000098800c0808af500d5d080188163400010b40c60006c08004e18f90e880508e5428008a2ec64c0036080016100bc78804208001c93a492c804e080319f05051880ba019fe401c80b840c00a0057b3400180800bcb3a0bb480c2080006b34e9d08010023a30003c0800ce30c562880060503ac00b6080098902c00081b008010511f012080a8383950010c14b248012228481c001608008536979f8808c04d63000527414440006080001d3d3b00800808014d504d7d08022088ffd700002482c4080020b61bf0c802a082a7f300021080500800eb936f1308048d62ca0000401f6680108080f5170002888008095b87b0000288040080888500673880240800011080003b7c5ab1005008001610117b0810229450c0040,
  0x1cd9a000c80800493074f90800a8967b4000208004eb006bd880a008002f909424880240da1f0000c12013800b608022310006bc802a08042b5038bd8804608032e90027e4800e0800d8705a3d08004082fd43000108801a08000c508008cb019115002a4e0ca000180811d83004b70803c08005c927a558800408dbadf000030802c080f89f0000f880a608f8e6f000024805a0873f610000488032049b94002a880ae00096080071f00ce2c807008a33c008a08005172ac9c0832a080023302e11c83d80800137080016102bddd002c080151f01057480fa0802d9d086730801408003a101d198805263db8400501f9e4c008208000b306ea00807a0802b5504a504800c081d8eb000d248012035870001001eb10005a096dcdd0000248018030b1c000812433c00180800ceb05462c80ae2b43b00042080020903fa948024048e2c001c08027ef001bb48068084147d0002ec804804177c0010080141b13491c808a,
  0x80748d01809880a20802bbd000d84803401f59c00240654fc00789ba984005a08000e3059d90806608000353c07bc800e5863480042088fc270000648040b107bc007e08007eb0026e880620892c9900007c802a0843273000050800a080a0f1004d1c8050081190b000f1480a2d462b8000c08a474900002083000843c2d0000e08064080014b096228801a083cde500016c8010082e8af0004d4801e0800a7b00f46880420277a4008408006d300c78c8012caab9802ee0ccdbc023005cc74004017cde4009c0800ad900d3a4800208143290001a0807e5c9bc4002ed7d498006e080285b0231ac800a024df8001801e0d8005c08f4d0005e08006f107cf44800e03ce18009609a64c002e08004cf1ca4f0800e08000e501196c80460800829004638800c080142100cd50805c03ef780078085512d000038805808023c9060e2883f00800191074958844608002a500e8b48076,
  0x8006a3002a0c803808c33c004c08019491bd3d481680800f9509a86c808c0801c2b0090ec8012b7caa8004808d57bb000028803c08025e10023f0801c083da290004c8805c0800059080064d029e01005240dbec0032082c88007608017f30946748066080048108006d90071410050084ca000124be1dc001c17cea4004a0804b130010f081065b84a40018bb4dfc003208121a500079080060440440010acce0c07b00557dc00ec080478900493c80960801999009f80800a37890c000e080085f1b61f0807c08001df010488807404ab90001008001c9013a70803c080011b0800265019b49003008004630156d8800c14e86000620801c730165c480760801169003390801408001611c7708801e080083346ce2c805208116ab002838801e849f6c00503bc9a4001c080044f00aa648026b7251800663704740066191ed0003005497000eaca3cf403340212c40446,
  0x961e0029c080e7df004a488016058d7c003ec4e2c00010a27fe0002c0800035080044304e309000c1c06d0009007d630001608005510065f4801403f124001802c51c006a080019102a558801825237800440802f57000700800a0800a6705385c808c02a19c02ee0801393052928819026a0a8000208002590b314c801e080013d025c5880be0802b4b00b2bc804208006ad009df880140c8e1000a00800199058e308194c3042801860805a1101fbd480360800ab50022d0801638f61c000e08000e508003d10174c9000608001eb0ff974802241fcb8007ecb0ebc002a0802e1f02bf08805aa82d24003008002ef0e4d2c80a401d594002408024d90007e480122c49200004080183b005b3880560a71c400644a3e8c001e10a0880212080014b080031300acad02e602014802ca0800eb7001b0c800807064c009479b774002a3d87080006,
  0x31744001208027730c328080900805df10089608076a19a24005008000bf2160dc81f6c15c48003808009f56a5ab8802a0801253018c44801c0802c3901f11c80300801ebb0fab84808653d98000300800277054ce0830c0800065080007f09cc990120a8e2e800be08370f7000114800e08035510006d08028288d2000f2031d9c004e08004c72389608034080092b7f2eb88018080138b17083880ae0810be50000e4806604d2200012080031d4930748066aa7b10001e096c8dd00000c8038a68ca400e808009070566f4805c8fa62c02b02beffc0012080011b080035502ccb900541cc8f0002408000a7020328800e0253c40018c19ad400400801a1100242480de0800175019f8082d808002ab0938b0803c08010c9154fa880520802fcf00d13482d00801733009834800ec321280016094086300003c800e0800f7f00d5b0801c080b40d007278804408966b500005080120800b65028b74800c0c9fa4000a,
  0x67f3b8009608035b7000e74801e0802c810008c0800c86e2b8002a080021d00ad9c8040b4aa94004a0800167023440802e13364401d0080f067004714811a0909ba30000108036080023b0d74a480f6080064d00252882bc025740000608026cb0119f4803c04fbb40078080011b0735b480d2080028d0272b8802c08041b700a1f080603e81900130026850000612a1c400080800d030013b480220af2f0002408031d5000828803e3622fc007208005d5059578804208005272f4b44804808034d3001bc48070080121f06861c805608000610bd3588022080080501a364801e776568001a08776290000dc80b20961fd100003084e80daaa0009c0802197011a588052060a5c00269fc7e80052746a840038038bac0066080314b00de0880480a0799b000008808808026c30e674880cc03d2600008141b3000700800f29004d7080480800199080032b03b5e1007e01d4840020,
  0x53e1e8003006d488002a08013d9001d4c80b601ccb8000612f8fc002e0801d7510cd108044080340f061f8880460801d7d03de2480b4080100f009d14802083c27c002e1412e8008a08052ff003474802a08001516512108072082388d00108c809608000b50800139040f81001a080122904f5ec80360ddd2000640559f8002c080193300524080d60800a3d016e3c809c08000e91edefc8032511178000a09b8b5700000c80740836e7b0001348028080092f0daed4807208012c1008928815e03709400340800517010c5c80543aa2ec0056080025f052490803a0804e670029ac8018082ed2f00042c803c60aa34003c02741403e020267c01a20810b8b0022c8801219d994003208022ed0007d0807001ce90002462e9f80018080364f0056e88024082bd6b000990800e080138b06baec80a2105bf000280f312000a80800cbb0032d080ba0800b51002754800c08003fd105054806e,
  0x8cf00001252de94007c203f4c00d80805a4d00978c800e01fdf8032a080110b03a3e480300821d9100033480040800aa90bc9c480540800ab5015984802a0809743000d208084080215b009618802408002b3008f10805008178d50018708004247c68003e085826d0002548082080163928225880121828d4004808002f500663c801208001cf0800685007b3101740dc8a8000e9d1e540066107fc0028045024000c0a86b4000f2080060700437c80220801feb00382880060811b37000fe4801a0800fbb21ca28804004ff68004e0800a99001d7c80066280b000540800925006f788050080092f010808808a08008e900337c81cc08004fd06bb5c812203fc28002808b8453000078806203a03c00360801ca30607588010b2b5e800380238a8000a0801a870054fc804a080032b0078408018080116302aaf0818c09f4d800280801bd9127f6883e00801acf0d3b58801e08053f5000514800a,
  0x98120002208007270028a480240800a7b358cd4808c747d54003a1ad228009c08028310225f0801e084d2c00ba0800035080006d09fba1000c0801af301507881f40358a0005808003a9350d90823c0800d0356ff38829e08037ab046134805018ae8c001c120ad400aed0e34800180800905009438806e080031d00478c806608005170138d0801c0f9d38003c0801459009cc080021d522c003031076c0024a2f89c005a080831b00176080f627ec1400540801357013a5c800a02b218001e5192640030059e14009c051c6c024e0800fd126a87881ce0800d690030ac802808000b53320ac814a08051a10107e881b80800821137518800c080019108002e7024ec10148084c1390000f08050080036daced1080040818a31000b588036080148d0019ec80ae0800151080041b011dc100960809301000324803c08007f718b99480381c0964007e0807735005890802408d298001cad1f300098,
  0x80058101bec4804a034390005a08002bd1a52748004082984f00036c80260a8fe800040801b25001080801a0800a9f0096dc80306629540048080079f006914805a0808c8900def880a00800089075a08817a0801ae3000c5480b004f9dc00060800313006518805808000951bc28880e00836a0f0006c8811a0808fb7000a4c814a09e81ef000010804c4ef318014c08006171f01e081423e9c7c00e4230f7c002a08000290800097b31901004202178c011a08002c502e638800c0800ed50ac0b0801a9a33b4001e0800059080006505bcc1001206febc000c08279b500008c80f001b5bc001817dd0c001c1e5a240024021aa405d80273a40054083ff550005ec80400804cf300273c8006069090010a0815b290013348006080269b066fd08012080298f02e7a48004080314b00071480089197cc004811d22400e40804d5100114480e808072ef010ca480c80802b9700110c800c08024410dbe448042,
  0xd3e09001040800239072d4887d20800011393294801e080076d004e488026055fac001005fb5c002c0251ec00280234b4000602719800380805a5b001748807808039af000578800c4e9dd000827abbcc000814baa4000408000e903e91cc05408000df03a6d4801802e2b40002081a663000b488006080904f009f4c800c0770e400120817d23000190804608000fb0b82cc801405d4e4001c08072cb00cdec80140816933000224811e149400042c04d65800200801a690cd59880422e09b4000c080050901c3c48030064ce400a20d6ac8004c0800139385cb0814a48477c02460347100108089d1290000608008325c700016,
]

theorem S0 : RSFrame.seg 52065114000000 52065114997516 0x410400000110500114000114100000414410014410104104000000110004010004104000505105001144511141400404154110144101041050410501104440110141140015054150410045500414104540101510045004100504105011044400505511000150141104514045104101145011414114040441014410100110444505045114410105014044144111401015044104141144014404114111000104405100501544114054154101441104400154440145500050114540144100414004051505115044140150141114014114110144405445100510105015040104540100505041150450100504411104541141110414144411005114050154011544501415050100104515404044500045101014104501544110054150510550105455414504515514515144154555514555454554555515555554555555515515155555555555555544555515145555545555555155555554555555555555555555555555515555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065113991808 0x0 D0 7584 = true := by decide +kernel

theorem F : RSFrame.finOK 52065114000000 52065115000000 52065114997516 0x410400000110500114000114100000414410014410104104000000110004010004104000505105001144511141400404154110144101041050410501104440110141140015054150410045500414104540101510045004100504105011044400505511000150141104514045104101145011414114040441014410100110444505045114410105014044144111401015044104141144014404114111000104405100501544114054154101441104400154440145500050114540144100414004051505115044140150141114014114110144405445100510105015040104540100505041150450100504411104541141110414144411005114050154011544501415050100104515404044500045101014104501544110054150510550105455414504515514515144154555514555454554555515555554555555515515155555555555555544555515145555545555555155555554555555555555555555555555515555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065114 * 1000000 ≤ n → n < 52065115 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065114000000 52065113991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065114 <= b) (hhi : b < 52065115) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065114 52065115 RSData.cov b hb hlo hhi
