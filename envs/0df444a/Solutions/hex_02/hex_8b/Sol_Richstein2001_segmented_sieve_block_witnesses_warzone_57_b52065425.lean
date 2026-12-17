-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065425
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:43.41259+00:00
-- url     : https://prove2.me/submissions/0af36f8c-5b5a-498e-824b-dbf364bc941f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065425. Every even n in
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
  0x22bd0008a0805beb00062c80dc0801549004344803c0800397023064803e0803c89006530801c151698005408000590d5f90800e083f1b700020c8022080492b0058b0801e080142f035694804246af70000e2f007400062911b80022cb637c032c2cf44c060a08012231db5788018080062b002d488012080051700caec800208003ad03ba4080127a8354002a4191e8003009abb800821cb87c001a3d505000180800df3010a00807e08005ab1efca4800a1b9030002c08006fb5f3a888010080d8250040f8803c080002b08002a51a34014024082d9af000768804e0800e9b001e9c801408009f70202cc80841161f4003003130400c6080000b19000080460801fff021354802c01c4b4001c0422dc008008d0f5d0000148052080049d3caec080061f04040068337b8c00a208091510006a0802e08009350843b4802c031db400b808033cb00231c8072028cc815d0,
  0x80b66f0097008024149d580090062c3800d00816ec10017888552080373f008eec80ae080043f003888816201d70c000202f6b0004e0a75fc001e08086b30046a8802a8e7edc003018d6b400462736780020056038001c08001f3072d208020088fdeb0000e0800a384ef400380800233014bcc8030088af9500002c80040802ba30026048042080041b05a090803c0801fe70a80d8804a08c082900004c804e083d57d0003e8802247c9c4004a08001d3008ff080906d56100064080a9430002e8829a081f511000594800208000b30cb2f0800c08006c54ad3b880b213a2a4005c080f3770001e48060081ab8b000eb482b8097e7c01360802a2f07ea8080ea08075b500237c80500800a3900160c80a00a4ffa700000c80a208007090208c880f20850f5d00002c80300355fc00640801a9300ef4c8048080040709c12c806c03339c0008187b2c0018189a64005808018df032ab4807a,
  0x801051009244800408001cf028ecc802a07d100000608001af08004a900972d00080800d5508d494802a0804e1d00721080227bb28c00fe3d8d9000100916257000030804208010a51de1c480b4cb3004005408004274622048038115184002808013d91193c4806208007d33585e880b4bb28b00196080474b010df4824c43b42c01140d13c40104083d14002a0800af1028f28805a1298140012080040f011b9080340800c9511a378802008001f7050ff880a80800b6f102818804621800400080802f290690a4804605f430016808013af0253e0805a080346d019fec803e0800c25352190802a080acbd00160481360800419013c50803008000df04e390802608002650064fc80406b9a8400080d6024009608001af03d0b8815627091c0030d9bf5c00780809d5500224c80220805345000b58802cb835b000540a2298002a08000d3080016f0f1385003c4978b4001056a66c000e,
  0x1be7c00020801337000cb0800c08004bd00338880300802c570734f8805a0808eeb002b248016087d48f000108802c0800b57005d808004873168004808af18003804de18008e2bed2c023c1798f401d2b6c4c00140080001148a1c080ae1b026c039c04d384004208038b70004e8802e0800e350fb6948062080f89f0001588016080025102745c804a638df8001c085605d000270801e080051b00e7e4800c02ccdc0054705d2c002a0e9340005c75c77800300800c2f2b2b1880a20f7114004c1d652c002a386058003e0800265058fb4804c472bfc0066082011d00007880188a7308000805da58002e08004459bb1ac8180080008b08000bf04d04d00600806731005a8485a208099c700bba881f60801639000aa480b64c7ae000a608011690032dc802c08007c91c855c803c0801d7b04c9cc8018080a22900c2a4800c0800b51058034800a0574680026,
  0x8047ed03a8d0801201b394003a0482880062085b8c000cb73b6c008222e4f8001809ea7800620778b40028085be6100024c803e081a4800280803df30070c881fe04fbfc02cc0804c8d001dec808e02bed8001e1b2cc40080355d2c008a4ba2b800280d6638003e06b9540036080011902a47080300b7130007e0802285035ddc802e080184902437880600801a030353b88008080a187000b38803c080425b0134f080347528f8004a083476300038c808808003fbbc7a8c80ae08165430018a8803831ce28000c08098a700b660803401eaf8001860ae18003c7148d0001808d8cfd0000608146080521f01c97c824401a93403e008046c700033480b208002bd0482e8806001bca8001e0802581005b14806c37da3c014a0801f9701fec08002080033b54dfc48006138710002808000ad1ef1e0800208099d70001c48094,
  0x84a1bb000044801801c31c002e08001c9080044900a549004e0801cf90110dc8084080038f4fedec801a0803e2302c290801c0800ae71128488006080170f000a5c801a0801d53012ea8801e040894005a067f4800223a88340006c7ada8000e080fa9d001dcc80be0800265015f00806e108f8c00240800577403a6c806c08001c908005b300ff5d00f608002ab1d159880b2081e0c50000e480b0a0e90401147a798c01984baa74012021670403c008000e908aa0c801c0806faf000e94801a0817d7300011080420800c91001edc80640801bf70ba1bc801e2d80e80032080392f00049c801c08017f50d1274803e080b827001310801c080052700b6888036080047f02ef1480303f09e400840800347004794800208000b50844a0802213d4240092056e1800d2080055d0145cc80101a106c008445eb2c0030723d8c013a0800359030028823826935800d408024dd00310080880801ebb000e1081d0,
  0x83f64006e025270009a08003710070a48026080151f0036b0800404b228015e0419bc002208007cfda8bd8809008005a7039df8801a0348a4002a080109d003520808201feb40012080184300cdf880960c7dac0050080d28900019485a403a974002a08006f11a97f080060800025083bbc800c33cbac000808004a9021124803a08038e3077658802c155b10003a087c32500012c805a05683800cc080024b08e3b0808c0da9d80042080008b4afe0c802a08007d345a0a0800c0802d0700bee880300ea728000a080015d080038b014a6d000636f1f8000c0800e2f018ab0800802b1e0007008000478640c0800208000e5057af4806008021e5000c0480248a08d4006c0800ac101648c8048162d9c00d00889eb5000024802a08012c1223338806008003a9003e58800cd6710000140acb38038e0801e4f00960c852e0d1d6000362c4aec001a1165400006,
  0x80044301b96c8098039014008866a8b4000804b7f40024713c74001c213a8c0044080030100f6f480400ee80c005601b2d8009408003a10bb5c08002080a15300042480be18bdc000140805245001b088052080405d000a2c80c801ad04002438e45c014a080cb99006208800a046b3c00560f077800a607e75c004a4691980004086fd370001208246080009508000a371622d0050080043f00f9ec80d64c4a18017c5b427002a615dbc4002a08050fb0047308010080010d086f10800e08013c30052cc8028080116f056b148068080070986a1948034080059500468c80200809b9f000224802a174a88004c0800fb5494580803015a1a000181c14f00012033504000e099d8f7000010802e0827c790007bc82960b0b7800ee0800b65061134803e050d500198080205f001d60800c06bf38000a0802f11001ee4800c03b3640018,
  0x81660002a08082450032c48032045e68000a080ed07000e1c80060800a9908d2e8800c080295d009f90800690816c004a08023e3001490803c0803c65001708800a0803e8100063c802008013693b4ae4804c08001cf01c5fc8018068994000e11786000a2029cd40022080006b0af1e881bc01f7a0005408010fd009168846a0801625016d5c803a080001708001e70aff51011c02bb080112080c4f700014480140800bc3559fcc80b4085597b0000d48034080474d00297c801e08006471a676080364a56d400540800b5718e01c8054092c4c005a022e900024914c28008c0921700006081405d00364480240808af50049848090084a44100004c802408017630058fc80c0080045d0c7f6c80ee08017c9000f788050080094d0b71d88048080120d00ab08800608016330013f4800601ba700054298e6801120198cc0024080259702610c80d8434bd402ee0803457001a1081ca0800ef9232e448208,
  0x6a3c00010080001308005f31ba261010e080044f004614806c2d596400d83712bc07f2080077900f5e88032354e0c002a08894e30000a08054080480b004f78803a6a8264001a9c5b1000460803dab037e3c803e3d763800120802a010cc2ec800c0a8f5c0016080025100b8e0800808065c50078508028619a40000208008270523ac801e08021e9002180802e0800cfb00150c800c12a5840030169b9c0054080a24700093c804e08000e34398d8800e0804735003c2c801c241b6c003207bc700012083ef2d00006483ea2671e801f2089b84037e080d187001468803a063654005a080004f080008b15891100080801a51003b60801808845ed0000708028080049d24e8e0803808003df005a5080164bdd1c007a2590f0003a0f491400500805147001ebc801c08000e904ea5c803e08001b17152e88034a4f16000182d74700066085cf6900003c80900a63bc0012,
  0x3a082000040908b8003608029c30827dc80120b551800300803f590217988056047074001e080006d035ec0808a0802d89004abc800c0c9b74b00000480a0b5c7f40056080143307410880ae97a69c00040800b2301ed2c8066be9c68003e0edde40066080f44b0011f0800a24116400ae08002bd0069c080723c689400e60a8bf000160800de7009564806c080101f39de848278c7c79c04fc0805323032b2c81400802b31014dac800a0801ab9021cf08030080143b000b70801e080005308002d707d6dd002a0808c5d00456080086e20f0000601b8840004080098908ddbc802c0ec8ac0012080004f08005bf04f1010016082b66100018c800615c288009c403b90003808001372793e0800a0825c390001a480c8084e54003a4aa4f8005a0845f0500033c80360dc1880002086326500004480220800f3100396080020802fb3002224802a0807993000248804e01bdb40036,
  0x7b9a380038032c18001203475c002a33f91000a808016550068e080604b95e003ea04af7400780ee0340046027e70000c083dd2d000198800c080771d003d2080c6083ddf300015c804e08107650038b88086080016757931c835a08024af07c2f8800602a5fc0028080010104560c803608a3e1d000030801a19b55c0016056a9000185513a000120ff054006008008dd2cf19c80f20a863800ca0802cb703b3dc802a0ef6700038bad9c0000408001af01c1b8803c0f39c000420801bef03a944800862360c001e0802d9d09d6f080280800a61302520802a067e6c0008080401b0005ec800c08005ab002d8c817a229f1000be0803b2d03318c802408113db00017480f80801d87147d4c804608007130871b08084094e2a100001880086c222800ee08036b9022254803006f9e400900805cbd00054c83fe0801ee3021c8080900804f850048a08060,
  0x2e3a7c001a0805a1f002038800644599c01aed29c3001860f429c0108094ce6700000c80200803565000a64806c0809355000f4c800612dff0001e01caa400300800dd3015d94800a05a4e0003c080f2ed000108809608009fd20d93c805a056c88004eb2616404940fa5d4000a58347000560802b3d03eadc801e327ce80048080650b000a78806408016f704353080300bd2100108080067901b0c080f0088d8c300006080ec1654d8006a0942c1300000c801408001f7008384802408006d9006694803a080078b05d8d08050192190009a0803ba500126c801a080166d0017d88042128e34009008004c10293a4800c080042d00f17c801c02198400840800757004efc80a808019790187ec8054080016f00a13484347ff7cc005228b888000e0800e273ff554800a0802bbd08fc888050080115f324d788030085a5470000688010080003d08003c71a9749006e08004bd17219c8082,
  0x1a15f80094080017f132300802c093280300003880125ff47400300231ac004608c3a7b00001880201fcef8001808007eb00ff88805408053e900058081ea12581402eea86690000608071210008f4801e086c58001a0800b150018748012080125f30a1f08036085b340030080c7bd001c0c804608006077d1b58802ad640c400264d8ca8000c080045d02a32080b40c2c38004c15d7a0002c0802849000ae8806a0800089027cb4803245a43000360801acf0309ac800c08001b1020714812008a452700005c801c08043b50047f48002363e3000247979d800240801a2d041300827c07938801cc080033d00591080080323e00004ad3208009e0a82b4007c6d2bf4000608115d900025881260805d0b0003e48092032b18036402532001320d58c4001a5d8e78004833cf08001e02ee1c0024083f0cd0000ac8004,
  0x80293f00aef8801c069630008005aaf00576080b91d000b5c8312086f0000425e6c94003a080110b009168803e08005cf03e044803a080403f003b288020080048b689638808a080a1110036948022080003d08001b71162810060080016f046ec0801a444944003a0dde38000c08002e72b3800803c08000bf08e398801808031c301a8c880420803f8b03aa64806e468518000a9e7e34000608108c7002e68801267e20400c203e890001c795e28001e0802af1000654801829de7c003201a968000a0800cb902594480120806e3b003a5080789bb2000080083408d00050080dc095cb801da01e78c031235e710003c0801d750190c880a403f5f000060801e49000a3c801e080624b010f188034080217d054f00801e070b24001e6cfaf8002608005990912448048083853f0000f4810219ff2800b8080083f0345d882b201b93c001a080002908001c106f4a1003c,
  0x4be240058283fec00180800cfb1622c4806203441800fa080461300468c81ee02ed4800be0805149024174803822be9c0046080037718cae0804e080235101ab74801a18000114090d0807e1a570c025803929c0282080010101e22080c60800823105374805208012c10464d0801a08000b302decc802215f82800060d73640014080008b1398dc805e09542d1000018802402ab40000c0820c8008a21d8e400420801d63012810800808d3b83000080809408000bf0151f880180ea648003008048cd0019f8800c7b2f70000e79ce7c00340802abb01d754802008011d700f784824c0803a5100143c80b409bb54001619af40005a08065a5009cfc800208029f3000968800a0888e4001802568c000c0840e4004e080010107d07080b004e7d0000a06a7c4001808c193d00006c803e2acdd0002211280c0006080018d08005a700e2e1002c,
  0xe780c00064db9d800040800595db0210807e08000df17fb8c805a19a220004a080175d0607cc803a061b48001408007551cd450809408a645900001880b60800241011fe48016695b500008080067901dce0800a08005c968219480c60366c000201aea0000c608030a3004fdc80fc1b6cdc001607d0d000020f3f440054080283d00326c800608048130007d880040805f99001a10804808001a3da070080020800935005a748052521238003605322c001e08000c51175708024136b780008080038b15d5b880706f0c1800f0081212100451880a808009f523fce880a208004a92c115c8170081764b0000c480e205f220006e08292f900013483ee08089510094c8818c080016f45d710800c0828ccf0000a88044045f10001626c09400500800cf73255a4803a951a50002c050b580060419d580036badebc001e6c49f000eabdf5540048,
  0x2c262800100ad23800180800f5b2bbd68814608002f932090c8078083813d0004e480c00808acb0054ec80220803ad500529880364932cc00544a7b7c000208005f308006f10027a1015408018b903faf880aa08001e701abac80101a61fc005c12d834001c08000b527bd84802a080b99300738085ba0802cad002324800608000490e0c0080040809e8f00c61880180802ba5021af880b602555c004e1757c000780b3cf0006470567801a008ef4800460c8dcc002ac93c180050082fa5b0004d8814a01a93c00040803c010011ac801828ef3c0014306b54001e6a8838005408388930004d0802808001c93b8e60801e083bdb3000054801a080215f016e10804cdc171800c60d9e8400120800e2104ed68802c0803ba50096d080460800b5d15e5ec824e08004c709a1188646080986f00300c80080802a6b00a6e4801008063eb0132e48008080e9330023fc802e31ecc0000e,
  0x8b3e4b00006c8024080006d1e282c8006080153d0031b080b6042d3c002e08001250e866880862108fc0064150084006c739e0c002c08003b9004ea480540784ac003407c68c003208028f7018a10806c08002c5262bc880de0c3d84002808000832c78c48336205920011401ed380104147830000a080095904b84c803e5271a000540826b63000a88806008003df0800611008a9900180801a21037b88800401980000480fc210004a89385400100801091032064800801f2940052080d34b0062e8809e080143b02fe64802e08018fd027990807e0ca9a400500801d9f0b345c809a0cb9a0027209ad4e1000014807008035770006b48080080285b00670c801201a21800700805989000708816a0800a8b05dd6480b408197e1000b14817408003f509481c80a608589eb000168804408004c15863a080700800013080006d1ef00100b40802501026c2880184e7a5800722ef49400fe,
  0xb02bfc005a243e28004201c32c00360801b050676f8806218cf34004e0801723012c2880ac057540002008000250d0400805e08001b101466480200505b400580529ec0104080114538f2c4819e08000e3080016f0884b101a2717b7c017619c2e00006080193300625c807608174fb0000d88002080094d002b348028080059302934c800e08018770046488004088f3050000308054085d6ef000048802633ebf400280800b9333138c806603f7e000620877e7900008c81ec0800871005314817408016252ea8b480469086d0001831ab200032098fb4002e08fee000720800ed508edc480242eb7d4000e081192f0044788004080038b1e4710806008000bf049230802a27e7b4002a04eaf80152080664d0037dc83d2075f20001e08000e322b52c8034080485b0004ec80f0b5719c010e08025270369c0802008004a9039c80802e04dc940018080023303513c80d8,
  0x3e68c803ec080a4ad002630809a0800c0b165eac81400802065001e4c80fc450aac00f04dd5ec007808098b1007ffc80125dca70002e031884005c027e5c005a0c267800ee08009a900507c800c0f783c001e08a40800080802e7f062e2880280baf48001808413290000d8804e072f24005408000490459548054083319f0000548084081481300021c812e0801efd0692d882be0e3ca4041e04a8200014081177d000b788046093095d00000c800e080033b006010805208006b9bf1bf48074080130709f1b48022080158f0105008014080919d0001d880100804b0b001d88801e01b51c001e4f614000680800d03006a3080420800eb1009a4c803c645ab40096ad4328000a0462e4001e273af8000c04b120001a766f840138083ae6500006480a87c6d2400e8081f12d0005dc819a607ef801ec0801fe100af30808a6078040130,
  0x17d590008a040f04009002626c004608000d3014c10802a0a752c0030080ee6700159c800c0813531000f5480080a586c0010080317f0809ac800c0dd5a4001208006b901ae9881a60196f400528945e8003c08003f1007a708032080043f055324801c0f0744004a036a4000245bd58800280810903001518803c0a7c10013a01a9e400040379bc00246401c400320802f05004f188004080021d011700805408007bb0063a880ec080050300ea8083240a00a801c8123da800c00b0d3800a20835ea9000124819c0802027002de480420333d8005008042d3046078800c080039703743080100800a67041fd080900454b0003008012af09baf080027aa0ec002a1ad028002ec617f401161e2570002e08012790dc22480300818a9d00009c80120800ffd06c570808c02d5c8007008008830053b88080080011509f99880b8,
  0x159c24001e349a58002a06f2dc0042080e183000c30808c08024dd0366c881180804d51008ef88050080079f007d78801e5db5c4000c0b9344001c08000b512717c803c02b0d400540805d31000774807e01cd40001e022ca401ca0800dab02bf10803ca46df8000c08b83db0000a0800a9a5d44002aa61a78001a08006c500a09c804c057c8400260861f9d000260806a42cf9c0090919f2c000247e6e8003a2b0e0c0098086a8c01a4080015d8376f4843eced10002a608015c103db64800405c304007e0800b5705e9b08036080258107c37480300806fbf00245480540a7a36f00000c800e08002930a6520800a081451b0001bc8060022a340006021840003e080199700c5ec800608156a9000158803408000673bc130803608000a708000c1082705003c196b840018080f7f1001c74801e080015108001d30984010042066d2c003808005f396d3f4801e,
  0x806d61003ec480025fc1e80046080089b00792c808c08000ef080044f03ae9500d00808411000534801408003a1034ad481360802965000c908072871ca407e2088918f00002880040800035062b8080389ebe70000c0904239000058801c08324170003c0802608070ff005ca48006080016700d0d880581ee928002a07677c009c08247d30005dc802a080004962f62880560800751003934802209c048007a080031308003d7005d1d0042254630000408008a50649f8804465fd200088049d10004a081aa2f000134802a0801087002098805a080284900212c80120802ab900a49080660801f851090cc8030317f14002e0804307000af88014048be000a62f9ed4000e080002f0ad828802a08004a321398c81480800233209814801808008bd00b0c4804e080004708000594403b900200802c230008f8803c08050b7004390802417e8e800f6080045d018304829e08000c10194a082720801085000fdc8048080b5a300038c805804590c000c,
  0x80049d0159788030080055100f0a880380ab8485000008807c059b200050080022d080028301cb410066d55b9c007c048bdc001246e01800020bf200300000480960839f3d00005880042b9b60001453d2c8002e02f70c00380801cf900391c804e080027704f7f0800a15f8ac00b4080dfb50001ec801e080ffd90002b880a4099d765000010801c044a4800080208b8002208049190017dc8008099a0c00be0821689000ac880300800623ce07a8803203c27400be16e8b80078080009d08001c127106903bca009f0045c1a4f28002208094130011dc8032032530000a16e33c004208000c7018858800c08003e50129c08020048a0000222735dc00200800757083f2c803001e3a40016080fb4d0002d0801e248cf4002c080146f00a96c8054096fb7300001c80700335f400020c5d70003408024cd001fc8807808004190077588026462c340010,
  0x81212b0003b480140b7e8c004c080763f001434803828c184003a080207d00cc30803e01d704001c08017c9045f84803c080022d01aed480ba0803b2d00207080d208002f900f6b4807808001fd044e14803c0804a8703090c8074cbdaf4004603fed000140805a2f0004d8801c08005cf007bf0801a080076103fb6c804e8bd2a0001e11bb1c004e0892981000118804608000c1173e8c81da080058f646c08844a0a4776300000c800608005e704c2788018403488005008222910000b8801e2430dc003a0801d6901e61880200813b8f0004b880481670a800240563b0003421412800201e23a8000412f8a000140bd0080036080a52b0096d4801e073070007822a4e00012168e74002808004cd0615e4805c080032900cc7c802e080016f0364f8803e08001f3a7f38c803c081e9770003ac80460800a49029bf880980806631000688837008009fd004b4880da080016108001c90178f50136,
  0x300cc00260ab9a0001c080049318c528800222d60c004e0800529107f3880ac3066f0012e02e724009624dfb800340d0bc00014081ce05000b48822008003b31c2b8880060800679024fb480f60806e930027608320080582701e6e0810e33c94402020802b4b051d80801a080102100178480362d332000040d1928004a08021b50069ac800a088e30003c03b74801200806b5f000348801207929c000c02475c000c080671f0006e48002764c200036084155100016c800c0e789c000c0b958400480806c77000a94804e0805d3d0077c88226355ca40128082a16f0002d4800402912405581c07640032021ca000660800d2136e9d480343d3f2c000808244f7000754803c46f724002a825c50007e08003f506df9c803405e9a400983ee3640082076488000e080a3b70005ec80523f0c780012,
  0x71c40000808472a30000d080640496c8018e094528b000014816c08001bb00c0fc805a0b9f40006c1fea6804866dab8c0072080374500ad888006080028d0fd3a480c85ec504000a080003dc898088012ccd6a40002096be0003a0d53e4001a410c9800cc08001cd32b7e0804c080b76d000228801a084ed3700008c806c080108700212c800608008f946d2d0807c08058d50148c88038085a33d000038801e080008308004ff05f02d401846e7b400461157d00038c11a20014e0d99d4002a080e705000870804810002004340801567000da8832e0800b230046bc800601bc90005008005bf130cd08006a9a71c00f40fb22c0002081a3cb000118806c0ce66000040803d43000dc88006b46384004a0805d17014dc880420828d2d000554807c080042700cce4804e0803e29009ba08002080085f00269c80b40275440010082b4e7000054802a08016eb02df00802a,
  0x80032901811081a208039ef002ea483cc04935c04860439680008019798002408009d97a74308022083d9f10004bc802a08017e90018d880141c9fd00030127e7000400b89b000240800a7b1e7d88800e081943b00196c80420ca138000c08dc7000180810c4f00074080181eeb9000362675ec004c080653f001df4802002998c0030239c5c002a0774e8001cd795e00068098b30002a0801343002ee4800441ddd4008c08013d90070dc809008023830d775c80240802d49000de4805e089ab310000188014080652f00683080580b4d2000440a538800dc0b7ea0005003f94000e20830b9f000624814403ba84032a0800ce3065ca0800e12874c000608072770162088006080062300b924809c8e09f4001614ab2800740809cbf00092080060802add0082cc8186468ed800300800b47a8fad880280800151080018d01f6c9000c,
  0x12cd9802c608167ef002134801c02313c0048080363101efb4800eb23b38001008003e50899b8802620e724002e080014b08001eb01260100e00800de70d02408046081991900024c803828a4f400e459f5fc004e0be8200078080003b08000430ffaf10108080201b005060819e08038e301d78c807e1b2d88007c47265000420ab13e700000c801243bfa8003e024f340012080042dccede880a02170680002080ca7f002354812a241470000c08068e10021188036041afc007a02712800dc08007b52fa4e0807808055f302ffd082de5e6b4c002802e074006c080fe4b0000fc81be082dddf0000b081960807039005ff480b426a27c00b0096cbc003008007cf0035248064097493700000c802008004cd003c64800a0801c130009608020086e6000163dc9740056349b08001e080040f00f6a4807208085a3000e98803a0800bcb0d49c4802a080d1d70001208008,
  0x4ee94006c0c9cb40018080b8cd00075c800c659d6c000608840eb000078803c0794a000080800a6f04bfb08052024f54000c020964002a08003372ea280806c0828d510008b880c00800d8b06c58885a602619c004e28e840000c0800773823f9880320809ebd00139c80480331fc002402f93c00d6180b40000808073810009b0806c4ec6c8006608001150a2f1c800a08001b702b458805a080ae4f00074480865e6eb8000a03a80c002c0809c35001b4c8036080aa0002ed6adfc0180590ebc0038177124005408008bd12268c80b405a1fc001e08876eb000088801c0f2850006c28dbc8020408180530028b082307d3d5000066304fc003c0820cd70008d4801c3a4694001808000670b5a4c801a097724d000010800c08015290187b880400804897000c4880322b89ec021a090300007e08538e100027c8066,
  0x29c04003c080293f0005c48008080c36500322c80303df3c4001605bf98013802cbf801021bf12c00981608bc00420338b0001c080189d0bafd8802a0800b15068e5c801e080eb6f0007f8804408009a3011aa08042859fac00100802c41035ebc80020e4e18009c729440000c6ac5e8003c0807e6700e510809a08edf4016408170870009c480cc0800c6d007084806433f354001812039c008c0b9b0c0024080121d001034866c0a2254000c0800de508337480a008005032d04ec802a90c9c00050080008b08000f10db4610024194e8800220800ffb469404805608126ad0007b88054591ac0000a0800f0d06ff3c808a08003df004998800c774d80005a080017f0a3074808a029a1800360801b3b00113480140803ec5001fe480240344cc00482b2b24001057839400cc0800305041a0c801208043270013b0803c08004cd006e28805a,
  0x8008411e5474803a080004f080012506f7e10054bba3b8001a158fcc004808003970c5044808208001751817d08050081381d002d508064021d6800362257bc002c6f30f4005208012373197a08044080072700cf88803c080122316f8e085380803aa9000b70803c08003fb22cc688008080961f00117880b20800083908f94808a189f30003208137d50002cc80cc08022ed0c4f34806428005c00120e90e8000e1fe914003c26695400a0080ad81002214807e08cb7b500007880120800167035bd480367e1c0800448ae12000182216f000a6080040f00585c803e070ec8003c345ef0004c080010108002690971b9003608004a9225594801e0c39f00098201280006a080033502493c82a60802c9f00b8e0846a0b293c00366e92a0004608096c10027cc8048109824008c0819de10005a4801c080215b00c564802a08002c557c1e0800805e250002a0943940028,
  0x81e925000600803008005b3051720834208006a30047ac80c2081809b0003f8811a0808893000244801c1b2964000c081bd510005dc809633cf48000c03c990003808389810001a080d801dd70009c6a32680076142d7c016e08047510188108008277b2000a8080e9d70036b08028040b00002c0802d9d0175d880041b55e0001e08044ab00087c8078080b40b0014ac80aa533aa0005e08067ab004fd4803e0808329005968804e611efc01aac9e82802440800d21004170810a0229b4007e08003b302ed6080047c65d800961e7af400060800053621ba0801e0805d41018dbc80b60576880424021e100006083259900006c80a208000610d61a08036080042700690c8006d066c80032080060d0b64048052b16ae000120807b17000834800c0800fb300b7e480380800f17024e2c800611aea800460576b4008a0826b9d000a08807a0800e2f2a4ef48060,
  0x80121f1cca2c805e1fbca80060aa4228006e09280c01c0080078d00330c83120800bf53f2808819416f7f002c414a2a8002a08021c101708c80120327d000400801f9700e490803810000492187208040080032b0272a0800608001510300fc806208195bb0003b08022095a0fd00000c801e08015c1008a3080566087dc00420ce3e0004c08005cb0a2af880480200b8001a16e854003455b6e40032b23ec8001231a0cc0310109f5c059608a89970000888016d3cc7400180800a3904352480200953bc5000014804eaf5fd0002a0800443080049d004c05000a3f6768005008010b14139a880120802443004aa480221a5f2000261986ec004e0800065087148803c08016d31972008016034134002a08000d30ab780803808120e90001d080ca08001e746583480cc3b5f2c001a0802b4f05f5f080a808021a1006e208016080006b0b886c804ac162a000d0,
  0x8110e300160c8010b84244004804a66400080801475011adc803cd734f40010d8e6ac0078080664d002fdc8012080e6c5000f18803c1299f0000c03b3e8000801a078004e0801a4d003304800a04fc680044027850004c08002e72501b8801e0344c4000e01af8000a645a3ec006c08002efa00d4c803e0802351001be080603d5d60005208097cd0021b4806605e4d0004a044e840010da1fb400e41410e402a06f81cc008008008291f47648024080bd9d00930480721000047116ac8801c0802419090c9084b801fde0000a41301c004208039af00259880385b6148008408196990006b081360800dd3132954800802416c001c08001f3493b548002080055d012cc8800a0800581040074803e0800ab5057208800c73e350005808000df06d2008032aa740c000c0c719a7000004803a0800dcd045f3080bc0802e010007588072,
  0x2e184800040800ed10ee6e0801e080012508002f5039655007e080092f0e7f48800e08005650033348034080751f004d1c80680809e23000ee4804e080004308000ef05894901de080010181513c837a080004908002e7067b8900540f05e000049bce380020019bb8001e0830cfb0000dc810e080059500c800804e080ba170043cc804208007e1016960800406cdc800561598bc0012b98f78002a0805db9007204811ebb339801ac06e8a000720801fff00073c801008037df073b9c8042032568005405eb30010e080014b0d2c24802a0b478000204acb40001c0800b291debd8802c0534100006a4e55c000410d9f4004428b754005808003295a9f24802a0801db70017108048083580003c0203e8005008009a300180880300804d2f00299880e408020890dbec080c6051a1c01320800fd319f070840c98d708031a554b6c003a080011b042330800c0800ef900d6f88062,
  0x1ad300003c080038f08004a9004ab90002afc96400040937a400240801b23000ef4802c08008050064e4800a5c95980038605708001003fd68000e01b52400100801b25183abc8018080062b15f684805404b714000271d860007210f42400c4037b54026c0bb88c00a06af734002c1ee864006a080002f10eff0802c08007cdafe968801cafc860001a059fe4005208359cf000078808608001bb0148c480b80fe54401101e20bc01560809ba7001e40805247c88c02c6080037102b45080e208008dd03465c800c61e5ac00b008383f900043c8004080001d08001399eb3a5001208066c5008d1880c808135c500084880341113f0005642bf2c011208b5e8f00006080a208000f1080049d03b9650018080035f00f9b480c20a529800100c8478008c0655d0004808a8e00028080007f2f8d708012080952d0015b480540805c5100fb4c812e,
  0x51b40007e0800035058e6c803e1239080076080021d20abac801e08031c3000d2080d4082748b0001d8801008013df002478804837a0280036055254006e0802593001a00806ad5b4fc003c080019101edd48080123524000a0802807000ae080060bad5c001a02012000163f956400120801723142cb0804816cf80003808010af00115080b4022c4800222c0f9400420803091011a60801e0a416c01e208eee00288105b50004608951b30000548006110e38000e08007570088dc801608001a50cf2108014091528000a080107b01872c805c08023a70e7fbc80060801999000a90805e02ac6c000c08000fb026ab48006080ca750002d08012231ce4001a0800a7f020458804c13c8600398080395b00db10828213f73c030c7bcc2c00fa14fb2000620800ad902347480160812e410007b0805a01a124000201be08001c,
  0x726ca8000208204eb000634801c837bc4003208047e10481e880288efff8002c0800061080006d0676a1001e13303400880800b471c3fa4802c02404c002802679c0006145e60005a4ab0140020164954001c0828840012080085f0055b0801e080071f0aec0c804201ef30002c08030d100af18811e081823500057c80f0080006d08001190305f502ba08005175cefd881900487c800b408002b3355c20800208006850b79a480f043f5c400a80809b6300082c802e08c146900003080243336d8007e02f724004e080ae050001b08074080a18d000688800a0823a470001d480240800cb32328b480a20818c5b0005e880620312f400d2abc98000120d0bbc00ae08003374c8e00805808003b30d8f90803008007f762fa90804a362d3400660ef2d0003608025d900074c8372267dc00324080e675005a38804004cea8002c080026908008a50068210006080204d0032ec806a,
  0x80056501d600811808013492843d0802008f170001c3fa9f80020080a493001438800a0800509007bb480480803571001e248060080556f0004ec80b6093e6a30000388042080052701f85c803c0801b4f00119c80901e9a940016d3aa00001e06c18c00563938480036084cbbb00032c801c080002f080009704cecd003e0804ffd001078800601f3c4003c09d78bd000014816003fd14068c10936c00060800a7b00c4d080241a79f80034080224b0047a08030080a3f1001680800e6ce5dc0004072d8c003e048ee0001697e204000805440c000432bbcc00320800db7001da8802e8c89bc000808099c70003948082080f4db000b2880420801ad5047604809001ae2c007a0802b990095b080cc04bad800f41b3bd00018253f8000060800de500225c803e8d45c800d209ca7c04680801b9101d44c81c20800c73053900807c0806fbb000b888030,
  0x8022a309c19c8004388a7c00180800b11003b048006080af4f008a18803c080079d017af080187f11c0001a0adadc000628cb80004008006c5026d00800601e51c000e080ded70001d8800a089f7c005a02349000ce034f54002e08010fd0d86a880c0080016f080033705b969007e0805e5700078c800c080085f4920b4800e08339ad000628801008374800aa08011d100be3c80fa080009756220080a8084776d00015084460ca48e9000004826a0270100018080357b043a60800a01a5140018b5362c00060808baf006c90800e080fe2700029c803c080072700a24c8066080079f00c490801608192590002f4807e721a58005433c060003c0d34e8004408003fd007760801e1a7b24007008211bd0001748104053d6400a80825bf50001f4802a1910780016081aec900122480123418980092842194008e080059503c07881f810a77804a408006bb045ed08008,
  0x80020b06758480180802d4900057c8008096254b00001c801208000f1045d30802a08254cf000644804273efc8007e0800ab50b8eec80b808003ad359f7c802a080003b04c338814ca6a62002b0037c8001e20807133001bec81ba080045d01af28808c1d7df00006041f1400820803e090531608012080038b023a9c802049314400ae8f69e000040800bcf150c78802a0806b8700083480260808c9f0002488064215370002cba9c98002e02c76c005cdb0664010e9c3bc800040800aab6660608008080872b0123d0801c69a758001e0821157001464804a4c656800060801613001e8c831e04af0005a00836c00088080227f00b070800e0800a630023a4801612022800d2082b7b70004ec8018020f04000608074b10008e8800c30d2f00038080049d0800511007001000a080421f01125c801e0805d17000270804a04641400661d575000c40803095000528800e,
  0x8007c34b75d8808002de48001608013bb0d80b4803c0800e5921d8b480380800af3017e1c801c080040700abb48020080017501142c816c080001d0ab38480e008019c70107b48046081cdad0000a880026f8eac003602c338005a08a4b8d00002c804005e3140290445fc401320809319001630818008e1bf300001080120fab5c00940805a95003ffc803008010b1009e94801823fc7c006c082220b00021c803608000a740035080083f11200016081ed6700023480b44c461c001208026c302f35880300806d730029b880082494e80028080052901d95880e608055fd00049480e22de5f8000808009890031a88064be2cc0005c080ddf5000128816c08000fb011bb081b21342e401ae0e649003e001a290001008246410000f0805c080cb3b000188801c080010d0a82a080140802ea3000a7880466c1704000e096bb590000108004990468000608084610031d4801a0800fef004da8800a,
  0x8001f70a46b48022081e54700010880061226040014212cbc00280803d790404ac80360801d9f010038803608019b51ee2ec8002080021d03374880588ff1a80002080565d0326548022082bc0d0006c0801208017b3006564812867727c005e1fd3100012084a4cb000294806e05bbd0005802eaa000060801d21001fec802c03c284002a0800eb7010838801668e62c000c53547c00920802fed00064080ee3cd65c005463561c003c3013a4006e06fea8001008000c7080015106b6b900c208001b70761fc81e00800151291eec826a0800067124490800c080017502b5c880584de2480086041b34000615595000b2082905d0001d4803c80e20c006008026590018fc8030080061792342483120a5450012e08009ad36bcbc800a0800557003fc0804e08008830a5fcc8006080188f05b878803202720c0006080605f0275d88016080614b00132c80020803aa500d7f88028,
  0x307f9800ba0800239080078d00a2b5006c0800265080035b00df7500b69c85c000b208003f11c36ec819a08000b34152c881ec0a0ab0002408005ab3db238803a0dbf0c001e080023b05ca78801a40e7ac000608004e1003278800a08261cd0001a480ae08000ef5f4648818208000530bf93c82820803bd10005e080d0b86c80006c0f8dd800de08004fd0651e480980800883005c74800a4707a80002091f10500001c802804fdc40030080420700045c800c080096b002484804a3c5e28000a0809017009b94805408001c9007fd4803804e1b4000a080285d00d488803c170af000b00ba0b0004c080078b0ed0a8804808f658d000048800c0800d1f00207080320801a2d0015348022c673c80072080139d01f7f480ce0814a95000ce88022080880300764480da08064db000230802a5c7e440052085f6d50000d880e6081772b0000a481d4c0c69404f20fcb800144080298701889880480961880006,
  0x806ebf00cc60803c080571300cbe880266f6b44007c08000c508001af03128500260801b31007aa8805808016c31b8628805408007f753b140806c255198001279e264009c7de14c00ea082bc030001c8802c0807af5003fe08048026ad0001c02edb801a00ea638008408003df58b1f0802a0bce4c00160338d0004a49a0bc00be08044bd0057c08018088186300003080de1487c4004424f88401de0294f0021008007cd012c90803e10212400180802d6500da8c800a081b66d0003308068080131924c6e0805e1ea52400980800e2724d37c80240f5e4c0102080014b0197388354080004f080016f90998100300235600010080668b00600080302f50e00024ad82a8007214007c00301864740062c505f000102112f0001a080eb6300418c80d012b91c01a008004c709f61c806009e1ec0034080043f2d0174803819448c0046,
  0x3140dc001208ddb00086082e3a900056c803a080060d116a9080ba01ca94002408009710024fc801a080098914d3e0804e0826423000a04800c20047c00346865440012080082909f7e081b6cf584402b80804c0f000e9480ba02c01000081f1fc004c6085ba930000b48036080003b08001750c02e900c206c8fc002a26d1d0000a027bdc00200802cb701f18c800c1ee1ac00120d7ba0000a05090400480800047a3ad3c80260364100006c23ca400780800af1011bb48042080146b0089f0811204e27c000203fb38002a08002332da84c80100800d2b00b27480c206e530002808001e702568081ca18f7f4002a063898004604083c0012038658000e113eb4002e080036d00e97080020b400400c408046d3008184811074be04005a08008a500ce9080ae0e7b54034808007cd083d948252080392f0006808070,
  0x8018df005ae4801adbd210006475235800b408194890001e0837421d178047e080f9b900048c8012080070911bc08805c17672000100800139080017f04f381000208187610019ac801c08162370000b4803628c21800242b575000a40804bbb001828801c851eb000085800002b6d9c4c05e080273500a91480ce080092b013df8805a080036d033cd4801208075b5013db0802a08006b9005e248016080040918e8b0801208003cb027e34800c62c36400d8080224b01c224805c08004933e7de4816208223e700071881c2080178d1bc01484fc080014b2d7e54804a0800d0f0015f880220a97340036080e76100049880260804729031fc4801c09b962500000c80140856f9300023c800a08004430a3a288084080926b0050a0802a406524005608014d5314da0805474813800240800ae504b010800a08008210d17fc802a0808c6f00a488802c0816f9f0002b080244ba5c8001c0802267001290804a08007c9035ca480c61fd330008e,
  0x801e7100088c80040807f330018fc803c0c417c00360800151438a2080062512bc003c02e9d4001408f4cd900002c8118080260f02a0cc80ce1acf08048408000fb6a31a0803008002cf0054c080325460740072040508003a0807f4b000ec481bc02aa8c00260801e070038c0808208018370e49cc800608016250b6a9080740800119084da880041d46c000a2080238f00378c80141260740084084866d0000ac80420803be30021f880240802ba9010580802e1023cc00505ba37400accfaf8c00384e061401720801e0b0010c88290080085d0055188054080036d00e3f08018120aa000420800cb9017a4c811208001191106288050083b1fb00006880a001d56801f208003fd005f648018ab48b4004a0800ed500f790808408086cf00b3d8803c76b5b0000c0c8728000a08019791d4bf480b63d6fe8003c095b22b00002080be082d0ef00026480c2080df5b0016a0802e,
  0x573bc800120801f1b00170c80300802fd1003344801e171b3800422d4a54002e0800463104a7880360801997009fb480120834a81000108800208020fb0064fc823a08002ab08c77081c0080103f145170803c08019b50023e8806e0209ec006a07b5280162c07ecc0042446ac0000e02b75c000a314f1000141bfab8001e0492340012606e180036022a0c000a01db38001a08062ff000f8c8016163cc8000c080438d00531080900a8090050c1a7548017462117000101000295049ef0802408017e1001998801e080240501c044804201d268000eb66434006428c4ac008c04f15c0028085e1c900009c80b00800d2d002b0c80a20801a11033028806602758c001c084e2d500009c802603b21800188a16880072081cbf700007c818a18c8a000ec03f66800240804ccd004dc0801c110c28003e,
  0x137a180048081ebe7000198824612dc1400080800c9500743c80160800cbb45a3b080502221f00030275db0004e03a3cc00489972c4054c0800043057f748034080013d08002e70139d5002a0f91b000240800af136052880180800fb3596ce88012080040f052bfc804808c010f00006c80621d2ea0009008560e1000080809008043b50148a0800408236a70000a8801a0806ddb008eac801008001a328f0a4801a2b0d90008e08062ad008f64819202cfd0000e0b96dd9000004801001b1ec001e028ba8002609575c001208001b100bf68807687aac4005c08013ff073384803a25047000244d746800420803bf50003fc82ac08bfd400420216d8006c152550053408002cf010248804e0805a170088bc8074167cec003c0886d1900001c805801dab4005695d77000a60841e8100036c80261a4ea8008a21fdcc00220463e00044,
  0x596130002a0801efd0008048024080050b0546b481ac10000359c20a481f608000adc198f08032080025908002a502667500400efea4009002d5c4002057920c001e0845f910000508046829efc0032100000d0800053bf054100ca0f3e04006037db5c0038080568f00040c80300802f810508e4801602c370007e08062e901bc9c80e00530cc0046574f3800c609c42c003c075d7402101b0864006c08000e30800455018edd00380800071080009704fc3d00ae080296f0009e0802a08f33c500006480ea0c99e800100800065080006b102409012629832c01a008db2ad00001480cab47e78016a13f4ec003608002f5021f288072080b8d50012bc801c080004908001e70833c500444ce8ec0018080281f021bb4804e3cd598001c123390006e027f44002802fa3c003c080119b01049480480800097031704805c0802359001714802a033df0001c08010690011b8807e01d97c011a,
  0xa32a0900000880ae08a74550000448042080e5370021088028d2a03800843a05c0000c0801c3d06a9f880080801d9f0020a8801201afb4001eb76758052c081810300012080240806fa300349880540885531000030800c463d88004e09851f700000c802608059b3002f30800c08003b90273b880de02a46c00120a78b800426672d400102968a4002c0805d4f000fec802e194fa000561fc82c001c0f1e9c00849b6a54000c0c97bc00200805675000824814808014bd001e6c827c080156500504c801a03bb6000240801039531e4880b216dc040020471814009a08004bd0d2300804a0815cf10000c4801008027a70039548126d11c00021e08006d37dacbc800c08009491999b4805a09af780066081228f0004548154080e1fd001e9c800e25b748000a40f2b4002404334400fe0eadf001e608006bb06731c81d4068ee40046,
  0x800af392361080aa045a64001c080050312b9ac800803764c00660802d1f02dd48803408000b33a2360802a0c915c01281ea1a401060800b111989f081c208082c7000804802a080d8d70001388024081dcb70004b08044080028310e3b88048b85bc800345e2690002a0800f53051084802408179b9000294802001cb44007e411a58003608011a122ee7480288702c40038044a1c00240801e13000ac480dcd9b114002608002c502b58085620800067047b44803208012c1005528800a08068e1000c6c805c058184001c0250440030080261500ae8480140825dcb000dc4807e10000492045b08030080092501417080be0800e71003b9480a8080b31d000b04809e080163d00a62880be05b77c01e008001912a5a3c80021449980070d12e48001a08b7ce300001c80480f04c40004080034700da7c809e14c0c00070080009d08001f30d0261033008000171d8800800e08000e904eddc8036,
  0x8078a100c62c8016a1cc28001808064c701fb78803c080078b22467080060240cc0008081423700064c802a07454000160800b7b008ea4804823c964004a0b3230002e01cbb40026080503500078880e208324fd00009c81a60815a1f0001188004413a90006e070d5c0004080159102b1f4800c15bc4c002a09eee0000220e3e4008a0820ce100008880240800653005a8080240810ff70009588006080420700535c805a0f0fc800c608117910025b4801608ebc0003008009a91927e084500800b1512c84080481013d0003808001f300a3c080120800b23001ce4802405fb1c006077720c00040804c790024e4805a080033d004fc8804a3867d400240816741002804805a04d27800ea056e04001e08001c109f748800c08033350006e0801c080246b036408800c2d53700002080009d07508c805808518f500003c804a0803f7d009cc882201772e802ac,
  0x813a590002dc802c0801f67001084808a080cf6d00075880a0080b79100052880261ae3f4002208002a100b3e8801a0861a1b000044807e080009501c768802402d820001205993c006a1051680068080082901eec88018540bd8007808f8d8004c78eee00020082c2ab0000a0800a022e0c013402134c002a441790002a693cc400120803d1f000a28802a9c0d7c001c08273730000b48036080006508003a1023ee1002c08ae78003c2153f00162ca735402b8080d93900057480e8129774012c08a17400980227bc002a01b0100024087d84f00002880285c86680014ad2cd00108037d6003300800b5d249a00804e0dec1c002e3aff0800180800be9052f38803c3dc560007817d8d0001845084000080800bcb045970800c251d280028080030500cd3880420ad69402f4085a9c700023483ec,
  0x800acf00792c806c16a13c000c1283c400360e5578001e1523c40038d2ad5c0066080ae8f002d70800c6208d80094b2fad00014bdbd68001c2cf1f000080873bb5000020801809539b5000010802e0803437001674802a0800a930e718082000800a39253480827608827404381397fc0016080243d000b288018080028d10336880200860daf000118801216147c005208005270bbbc0806c3d31e8002008eeb8000408001a3017fa0809e085104300005c801c125cdc004e0802e930016b0809801a4a00064081ba130007f880080800c11121dc8801608034ff00452480300801297076d1c801e080009708000c7021cc10014ab753800160800aa900675c80120800ac107e0d880724fe5dc0012080024b0de6c08026080215f04c184808808129d300330c80721101000006080040700608480380800a67005bf4804608006650ac96884fea8189c00ae080002f1034a08006,
  0x800089020354800c30fd7c0022080094d5921b88024080013d0f05a080840800f0b031608804e511a1c002608002bd0b5b1080241694680094080316700420080f68679cc003e0800277b70a488270027848020e5c4aa403141dafa4002a04cea000340804e1700a4b8800608224210001d48078037d7c009c08007d336e6ac801208307850004208008dad3b0002a3800fc001e087dc2700004080469892ec01f23185d0002c08003350800377008759006a0807bfd00030c80a802dc3c00a40267a40028080157d005c34800c06e544001a0c73d0002a0219ec00340800aed11f3048036080078d454a58801a10a4c4001803d2040138641f2c042c340dd401aa080ac15003e38813608014b1003234806c080083382e5f4805a1e3db0001208000c1022efc80e4080092b0032f480186e349c0006167c2800601e7f980042,
  0x1a035c004625b090001e094059900000c8030080110b003b4c803c080051501a4b4802a08d9ba1000048801e8e431c006e2d08b000120800f5300ffdc800408003df25562480921a6a80004855ec70001c0802fa5003a98804808003b9003dc8800808003b3076318800a0800257032424803c098454003c03a7640048080006d080009503af15001210e1e0003208017b30014b4801602b8300006027bac003e02b5e8001608014b71a9de480240201e4001e08000c1080085f01af29004804a4480078020238014445f03000682d13400006219a7c009c0d2244005833261c00fe033d700348080013708001e70730c10088080002f080015d0610b1042e080dac3003874802e01d6b8001e063b7c00060395d0002a08001a527c444801e31fc2000240803a6703c558801408005271e88f0800604fcc400060806521002468801e080108701f52c806c,
  0x3048c800120198bc005e082004d000c4880bc069eb0014208003375c5c8c801e607230000203809c006c088c65700002c80520800de7087450801408034c9000c98801c13383000060800dc9030bdc81620800a21003960819827885000500801549135f10803602971c0004cd0d94004a080252700747880ba1c85d4001e082d5bd000388804c080141b05a3008140080048b3e6780834208a40c0042080c623002498807e0802cad04711c808210f608005c0800c8306e2c0811a17ee640022cbd3a8000c0473100012b3e9ec00e002f61400102f5254001a041878003a902c4c0060080090500935480060464e80044080022d054a30802808003cb0c32a08026043d3c00460800b3f1512d8802c24d03002580800b2d133600818c12617800461d5ca400a4080503f0070b483f62a6d5800280802345000a6880fe,
  0x800c3100612080060800b6f002364804e8bbe2800060800ce3003f9c80b4082188f0004bc801e03d038008c09981d9000010801c0806c5b00490880e6ccdbc4070e41b7f000220802ae3002e74800608016130e83808018354810008c271ee8000c0805215006b20801c08020b9003ac8801e05aabc002a080391d002c28800e040a1400180e69a4002e080230b001230801a02b33400f61a36f0003a9bb44c000605d5d0006c08a253b000018806c080092302a1208030032100000608051e3007734801e080010d00d578801e2dba8401761e5b300042090f0400a0080ebfd00045c80ba080017b00bce880e00820ba50000e881000c145800a2080d2e90002f480023439f000a808000c1091c00802a042cdc005e05f970000608018370037ec8114080274d00c68483d27d9a78001e08011272115e4800e080442304ff40802a08000bf080010f01fffd0042,
  0x37a5800900680e8000609d944005a0800d6901bd38800608000d3080055702c22d00980800af14a297c80b20800c9502dac8804a0dc534004208001af01d24080400800517021e40831e0802fdb001434800c080a9b1006204845c08003f10735b48036070e78004423734000101b1fe0007208118e50000fc806c0344040008053374000c08003c7026c3c802a080559702b3d880660803fad05834c805a080009d0253188012082b883000404806057b38400de08011d701b7d88064080002b080037108340100301e7320003e08010c90eb8d480700800aa90034a48056080d1d700416884a808029830e044881a6131954008413dc3c006c08de00700004c802e0804b1f0018c08050080097154b9e0806a22113c00120805f4700d488804e189f0c003e0804d8100ef9080b40801d7101f358801662b2e40032072b08005a082875700077c802201a3a0001e07a3940006080a09d000828803c,
  0x27db100010080e23d003390800819e260002a0800871016bac8030080044900366480220872880014029380002a08c8e4009c0809cd90006a4801c080b56f00081c80a429ac440096080908500033880c61c6e5c015401bbac044a199c800084080277300142880120933e0d00000c807420f6a4000a080051b00cb88808601b1e40046273b40005a0807e7900f35480783fbcac000e047c000066100534004203cd70000a08000ef017dcc801808000e5a9d70c804a0610d80048d3f01800841172c000e808008590072f0811c0a9fe33000008838414f33001b0080321701289082280fce80002a035e24001e08000470fbed0801008004fd08d810804808001cd0c78c08048082e57f0000908018080016100c780803628d0c40006080a7e3007338800c0805cd1003ed08048081c8df000f60800808003d700ac30804e802d54002e,
  0x80490d001584801a0800f070067c080ca28cf5c001411e5ac00de080358d000f8880f408004cf0b87a080d807ad90007e0815ee900030c80080820f830002d4822609376ab00001882fa17a3cc023009c644000a08143270011d08044310c58002408004fd006b60803610b9dc003601c8f8000a080013d03789c80381a2a2c005a722e10008e08000bf0800139111d2d00e00801357376b14803602fb58000a58194c002c08099cd00aabc802808000d301212c801e08000a70686d0806e06ef840052028d10009c0338880084128670004e08007bb0f210c800e0803eb9003898800401e750004a056a5c00be0800347b7474081e6082d20b00014482be9ee96801f2080c22f00105c8036080055d00f018800c08024dd05c310802605d13c000608000b504b238801836d3a80048841738004e04214c00a0082420900009c819208f9e450000188014,
  0x76cf80036081a16b0002f4803e082dcb50001908018097f00004609a0aa100000c804208000ad080023b058a7100360809749002fc4801e05b758005408011c5019b608074afc948000408078dd0006f0803c0815f67001ff8803c075240000208bb64001815c644000404c5fc002a08000530856b08036080005908000e50337ed0036338ec8008464b27001083fb1c0004a0290fc00460800d85022620803e080014b01afa480220343200032080094f3e16ac801c08041b701c35c805604221800880805b49000d38804e0c02ac00b0186c4c00cc0804d0500a8bc80460bb06802b40801efd000e8080400800ae503240080660d311c007a981940010eac688c002408770e300004c8036082a455000470801c03c258001e080063d00d0d4803008000e308001990bbadd0006556fb0001209249b1000024800c080009d384e1c80560800371008098804e033664004c,
  0x8060ad01e57080ce08136f1000134803cc5383c0006c1ced0001c0804229046d88801e08034bb0011f4803e0808c1d00f1a08046b15694002637f628005808001010138a880440310f000360803cf700349c817208006f100534083e008021c7005a8083b2083c8f900003c800802ce640022080032b0055388020083a0c70002c8801c7051b0006008001510114f0807205466c001208001f357cee8804e0800685002cf4800e059ef0003c0455980010080094f119b38802008095bd0087288016080097701536c8002344f7800120801a7d000c748064411d4400380c67db5000004805a08001cd033b688016081aa41000294802a09dcf800080800d8d00d1388004b77020003c0800a6100ff48806208002bd0800425015675002808004cf09d4ac8008036344001601de680066080164f079bfc80140800115468e5c802e17da6800f203c54402f405854405880cb0a67000004800a,
  0x12f2a401560b7fd001180800fb505934080c208100b1000284802208004cd5798e8800808008a5001fb880b4080017f956000801218b0d4000c080067f04e19c800a08091db008250803c08000171f7e088020023eb8004c3352e000184e4590000608000890fd8fc800e0800ed1002bb8805271612400800801d41004b34808225a8e00048080160f0d0d708006081032b00074484080807a0f00084c80d208005bf080089b002cd1000ca39218004456d590004e08004270107d480d6499d88023408043ed00234080500707e0001803181000482d7460004c0800fd115a42880800886c410000b88042101264002e57a78800080908d7900003880540d1f9000060800907353a4c80660d4008001e0807597000a3c806617b99003b877c2e000cc0459d8003e0806b39001c34800c17ef4c003a0800cf7182040800e080124101531c802808008dd28a3dc8012,
  0x81bb69000be0802a2a325402a63f1d80021c0802ff5001c48827008007bb0026c88234110e00001e0802cb700555480a2080009d0377808004080010709b1a8803608000e54a7ef4803e080158f0ff370800a080645d0074f4802a080050b02d888800c09297000183181e0008c07d4c8000408001c926e7408060080269f0fed0081561ab1ac0036080da59000a68804e3125ac003203512800240806295018ca0801008001cf1f218082d8080047f72059080cab15c340230080922f00513481e6074810001808017a50d38e08006a4f9d4000a435e40000c08001c102bba880241dbda0002408004d55ad24880ea2f82b400841b31a4008c080026908c5dc801c081244f0032f48072089debb00001880300800cc7020d78800208063410006ec802e08004690a83d8801a08a43e700001c806c05d0140012023c08002a080014b0863cc80645dba5401140b3ae404dc,
  0x30694002e9c5bf8009808091510010a880ac08165130016e08108080279b0b8d10820408007b520b21883922f40440066032d98000c0811d350029c0800c08b2c8003a081aa290001ec8080080029318784c8112080063d0042f08044771f5800061981ac000609e9900010080002b080020b112fb100303d4670002ac877ec007ad67228000c080783d0008308010054150000c0802239048d688002c83dc400580803c8500aa1c823c02d79c02020ac548049e0448a401864525e000020de574000c841e34009a080dd6f003630800c08010850244c8800e020884001c08003c730d7dc803c080650b000bc480600ff93c000e0868700012080032b06f70c8034bc2ddc00327671200048aca230003a08116b9000984802a080011b4287a8800e0807d9f0004b4800466ba6c00140b662400120802c2f09f9e8803c,
  0x806317000c488048042f180008081c1b7000688806a08013693b5bcc81dc0800b6f0ad41c841e08000ad0800115058b31006c0800059088f388050084412300009880580805243008d188014032aa0010e136dfc00be14ae880086266284001e08490330001c0803a080babf00a6d480080800859002b0c80d608018d1161790804408012470035f88066080006d08397480580802f0507e1d480380800a850d36c480360802ddf0311b0801e0398bc0016034c98005a08013c311420480240800295112b3c805a08011830d0098802a0804f2d010944808a0667b000d4080229f0061b8807e033e5c002e082d9f70002708542081a8690003348052080028199b478801408018ad01426080282da29000020801a0510367c803c9e5964008826ae1c033c08028310070a48014083108b00038c80480800fd30010cc8040080043f0841a480600804c0100e31c8018080049d16d6dc800e0801de1079d4880060edfa40018080c0130003748024,
  0x92f24004205152000100809395002ac0807808017f30101708026080aee900a6b4803c0380b4002e3849f0000c0801ca3000bb880140801e710022108034080007f048a38801e080115f460b848026182e0000222c55b400360324f0001808010c92575e080380800443273cd0801e05e0ac001e5a55d8000a232a34004a01fd30006012a3d000ac0219a8000805c9f800ae080675b00854c80c42fae3401440802a97000d8c81b60801afb0908d0849e0827257000084806e0800259014e788052080223100f09c80744f575400120845f23000158800604e42400820801b4707d1a8805408004c10ad8b0800208001d301564480220801387003df8801e093bb8f00000c8006080b66300ac80800206df34000602915000840586d80022081c0fd0000848072080492b0375c08020134c00001826a3b00024080017f023078802a8b2614002e,
  0x335640042080015d71374880140800c950141e08004080635f000c1880080800d2127f8d8800a208ac4006e02cb48001608004a3008ea480301390a400142d52c400a8085174001608001bb0951188170080015107848880fa080016f080018d01faf500e008099af0048f4802e080004f22be88817a080028d21099c8492080037302b6208126046584004e080f9a9000618800804acc800180806781001558802a0801c730066a4800a08b7c2b000030803201a76400060800e5d0019a0800a05dffc009802e184003c243904001e09bd08004637e9e400b408027a70153b4805642012800360806cc7000f94800a08119750036788012080047f00d32c802c08023a700194c8024080788b01a6bc801c11dd14002a08007cd04bac88002080c89500023c80120800c83001a90838e080051b010284805c0800a67002a8c8594080046901372c802a08000b5114800808e0e8a04004a01b1d00036,
  0x5f678003cc41f9001140800ae57aced8802e080eec100575480500801bef000bbc81c00802653014e2c8026bb990002821a2094026a0493b801da080006108000970ac355010208001a30147708016025a7c000608000e9080017f01303900a2417384000208079b100d6708010080009d0ba9f0802a080332f03a82480020801c450029f880282251380060180fd8001e02d03c0072080048168c9b880120ac674003208009c73fb0c0800694939c0016080277f001d8880020800e2f026fec801006681c01a04fe3ec00720801c2b00bd40873c528ac8002640a8fc0028080099b5f1f248038080020908002ab00b3b500b808091f30002648024080156b00776480080802a7301b0ec801c04509c00320217780028bc6358000e6956d40024080013308004fd01462d0096476a08002808009f700caf8800c50000034d8bb0c0060af0bc001e0808e750003a880144488e0006a,
  0x1dac00054227988000c08000290f9600809030b0a00030080031d087480807a032a4c03a610d3400162084dd5b00008480ce080028112cce0801608001cd0bacfc801208001f30281d08036080024102d8048032080303704d9c080420801e0100820480c408145070001ec802c1cc43c0016080151f038c70803e081533b0003ec8078031144002e0800959008208801aab2404001e08352b50000b8800a08d1a4007210000113eeb00805a0808285000eac803202556800660818fc10002e4803482203c0204083c923000204869c1cf1c40072080025191383080080c0c80003008250810000a080460827ac30007bc802a080009d036540805c08fbe8002408017b90a38408022080bfb9005f048012545b0800240350100068080269b08bb40804e0806a07001aa4801608020e300c4f8800205ca5c005a08003d7005d40801ccd04b800200832280018080223100b7388018,
  0x800f170012ec80a60800287020838810e1615bc00c20800af10077a8803ab4846c00b4062f3401ee2f15000040022f80010e0223ec001a02b730002e08016d30183e4805c080037705ee7c81180806a67002bec800c08007ed1b570c808608a279d00009880420800aed00d0cc8060080c773002bac808a144cb00016080333500cd8c804408cb2400282e484401400f459400a223aed8026205049c009009109390000248030080547100e0648032082f591000400800c1d178800e2187be400a8080801500158484340e4d9400ee566190001a25ef4c000c0800cbb0225c4804e0800be9011b78800c20ee50001e08254f500085c8022394bf0003208004ff00568c800408005ad016df4802418e2d4004408025d907243c820408005bf4ae97c800601d5c0021c0800377018d78800a080dff3003aec804e080e653000f4880080716380004,
  0x80008308000ad0f5f29406e08017270015a48054081fed1000b8c807208012b3010010801e080768500326c8004080023308004eb00950500300800bb9007a948012082e219000738801a080c4550002fc8012080373f0008f08066084e3d70000f4807e0891b05000028801c14b35000b4636d68008c0912e130000108028218c4000c808006550022d0801808528dd000080802a65ce3c007c08070c300414c806808d26c015003fa9406a80809cf100064480480859395000044800608002830345588004080002f193ad0801a2cf3bc00040808ec00186618e4003610e108006c08000b302e4a0803c0fca08000802c37800460552cc00024f526800820801bbf0021848104084b8e700010480be080013701ba8080121586940002088fe13000028806c080006b158f8080520800b296a5144803004e54c000208024a10dfe58800a080187702162480780814f4d0000b480500806b9f0036ec803602a9c802e2,
  0xea538002a4971dc003a180000508000c7704281006c08027af01f998806606f0cc0062081ad77000f8880040247b0001e082503300027c800c0800e59206f7c80300d1fdc001e080179b1358a0801e080021d00a65c80060825ef700097880600c772800260197a4010c08e005700003c806c081996300027c82660828b55000c708334082646d000138821e13b214003a0eae2800500819303000628801c082facd0001e0801e50b7ac0014080d5ef001c0c8004055c74000e066c980016084096f00003c802c08128cf000cd48058a835c4009e080026b0088b880d608004430083dc8072044bf8006e030c4c000a0808803004398803e08463400300810a83000634800c08016c300512c81604413cc03900801607001d3480268936c8001e0866665000034802e12fff000561977dc008a080015106d43080581fd88002ca98bb8400b402b29c00f6,
  0x80010f080013706c139000e1af5ac00962cd20000060800067080006b042a7d001604a92800302800003080002f5374d940360f0204023608002231dafb080a206ca4c00a8aaddcc02c83cceac008c0576740084962d1c00760803a13061aa080f64832640050080012508a2cc809008003f52514ec8024236d1c00160808bff0003c0805408000b3017b688090080042d01cd88800e1adbbc001c0802bfd00558c8072080071f00dbc08014082cbcf0000f880c4a1dab0014408006d98e5bb8802608018f5000b2482dc0864a3b0000d480580802159001fbc81ca0aeec0013e218624002a08005a77373f080160805c6f00c8ac803c67b4440084050f7c001818c8dc001e08001a5080026b04444900482965f80032080006104d24c805e0894e83000018809e0800dd540214c80589734ac001e08000831383008212080049d20b96c810208000670402c8801009541e300001880322d8e3c0006,
  0x1d56000180a0845f000010800408f47800960459b4006e044f6000d20cea1400100801105002dfc800e0800269009280800c0801c2d068ee8803413ad00004208001df120ec481aa72b0b8010a2acb3c017409094401ce08001b7080024b033171004208e6340054080033d00a82c800a5d6810001208046430106ec8066087db1900006080606d6aa0000c0801f97001f08800c081f29b0003f080a4080026504290880722293fc001c0492b4006608000952202c08056080130d0056e4804c0820a9500042c800605e650000c080033b08004fd007ea900ba28f37400ea08018eb0081f08116bf2cdc0072029c80003a085174f00033c82180810b8b001214837e080161b0085a080760802b310034bc80120800859001b90810a08000c1080023902c00d00420815c650000c880d64ad444009e4bd150001c080018508002b3065ce900180a3c68002614674400c4080020908007bb008d0d0066,
  0x6b50800480936d80030137ce8005c45e410000a080002f0907ec800802290c006608047830050808300cfa58000280800d81052530802010a4d00264929df801e4080177b0068a0801e057da4001a02a41000420803ea1038914800a1d8e1800080801b2f058858800a08007d3026e74801a080154904400080040806cc7005418801e0802a1305ff94800608735dd0001b0804e0801b7f000eac8366210948001a08009ad3f0194800a080a3af00a800805001be600034080007f02b548803ed1ed44002808004c7004d4c8014a01854015424cf9c008c08001995e3b2c80c40806781012b3483620481d8009a080102b0213b4804208002ab0ad9408012080af2700036c80a8b0679c000808014cb04bc64807e02854000128cd80c003a3e63b8002c11c71000403960300098080007f0303e0810802ecf0002e0801aff0025bc828a,
  0x34728012e021284015471b1c400440632ec004cbd15e400680800449010384802e0803a6304ba688054080f3c100018082d828e0b002ee0800aab00968c80ae08006b9002518818c672c80000c08000a3080019101b609001603719400240802b3300918c801208000d3620130805a080890b0137c480240802ae3000da480300e9dfc00380f7cac00c02a6f34015607bf0800100808df5008268803c0803e1102d840802408112ed004b48805008010b12798a880c658975c003a924ac80180080e791000e288062138efc0010080c349002154803e080179b016238800c2ea1e0035e08fcc401f213a34000b60800bcb4f0954800a0525c00036022f140002b76f10001e080230302469480d271741000280800161151260800c080006d08004270885d9005c0803e2f0006b0811e01a70c008008b99e100001c80700800f0d000ec480fe080112d0040b88010,
  0x6f39000380823d59000d60807248dea4005203d7e8000c0e7c00004e080026908002e30062ad002608007f750fa9880040838d6b000270801e31899c0030080008901d22c8026080153d169ef88022033e1c00125238c00102080c6f1000dbc81325b1a780080075c58005208080cb00a8548128d85cfc00ee0804b85000eb880321af03c0054021f1c00a8069ab401c2080ed3d003098803c3c28f0003a080271905523c8068aecb8401f208138a7001ce8808405cf0000340803103010a88808c0800de7001e80800408001b708002a500ae490072334f5c007808012c10011ac80ba076050003808dac6f000040800a08597050001bc808a029aa80032b8d824009c685abc022008267402b428a9cc005e08214e50004988006080169f000e7c800e080cc1d00119080043184380012080058f41ed1c800e63c1180006080010d01ee248052,
  0xa291b800f0057598003407e6300072252cfc040e08002590b65b0803e08d88cb0000448030d225340010556404003e0800bcb2b4558801808043f90069e8804e01a9fc0016080018500e5208038080613900055080540800d696f48f8804208009070af94c800a8cedd0002a5f5eb4000603303000b6c2270c001201c6c0007c1ac9b800aa114adc02d632c6180048843f2801d8080157d003e28800c080cd5b004590809005dff0006e13564c008e0827f590007f88002080092300911c80d2079210001c07474801f403b1500096add52c00300800c9124442c800a8b09b0003c080368f004bd8800617de9400320800779002ab8806408026c902ebc080300439200066076e0c00fea03eb8028e080002917fb1c82dc05881c001e3fa8280046080259d0008f480122197980024,
  0x503d3800060a2184000433306c003c0802ac501304480320230d8001c0800e170016e08060080050ba7e260804208004d5189d7480c23c1e5800f00809d01008c08802e303a140054a07934001a0830b170001c0808890e610001808032f3000c0080540cd6f8000608000c7055614803008001cf08003a101040500fc0808bd50003cc808abe22a000660801a6b09999c8038080c109005f1481300802ea5020b2c84aa080b5d50075f08042080ac3900023480080805f11003814802408024f501960c805414f854005a83dab8000a080017b05cb2c806c080095500756c804a080010f019ee88058080004908001c10e01a90008080037701a6a8805a01f7d4006402630400864d3cb000ee20abdc016454d4fc000402883c001a033370005408018a704b4a880460800e2f02037c828808003cb0f468c80140b048c0058083389900024c801408031210427c48024058c040036,
  0xa26c4004c225fe401b20803517001c78808208003cb0240848054080042701d58c8002080359b00c1a88078080a7d1000718811e04868403360291f000f208009fd004d848018a5e84c002e02196000900800b9b004e00806811dd90000c0800e4b001238800408001990800449008f1100840ce298012c0898fc50000f0800c083bebd0000488008081123f000208800c027490001e080625f00029c804208000e5022a50802e059cc4002408001c90716c48002044c180084592f00002808000470800097128011014408217d9000108805c0800167228c10800a0a3494007a0552880616080042d5d58a4805008039af0004c48066087de6d0000d0802a084a10100013c800a08026650014b88062026a64007005e17c009e0440f800b20800af10c885c802a25c9b0000c08002bd00c9a880380802ecd002968801608012b9080acc807e70f560009c046038004249dcac000e,
  0x801a110111a08024080028d011dc8804e146884002a080fe75000118805a35fa5c002808004810030fc82663fee5801084ba778013008784af0000488030084c06f000078804a08002650800529007d5d0012128c50006a081186100345c803208019ab005dc8800c08007f756054080c00805f350025408210080078b344ea080480801cb50035b0805208014cb00108c80243c50dc0072081e313000240804a23041c004808003733e3ec48040080349d00f2f480ba7fbe58002c088318b0001108042080013913c784807002490c007e70c71002ea06743c02620922c23000018800891cb88001c0800829004a10800c0800095080017b01af590026080380b012b24800a08004a972f1c8805a081f3cf0000b4806608000fb3e52a881140593100002d47fc4006c08a78ed00001c802a0800065080013d076ac1001e01c19c005203942000440800f5b43e608801c08000c103f5a0802008192a70000a0801c080281b0344e880aa,
  0x8018d1002bd480c211b450005808002f503abc08042080006b160074804a0d9e38002e080485b004be480240845d3100009c80680904cab0000348052080156b1b5df0819e080489b0003cc83844ce09c00bc08494c500004c804c102c84005a28e82800d40800da3001d60805a09e3a4000c0297ec00067c1b480040080033508004930088f900d208006b98fa6cc806608001cd12b0b8802c08011d72c30c0802808004cf00f0308234080538700cb88806e08006d9045b2c802408034d30006ec80482241c4001205da10000a080792b0067148038166ccc001e08028df0402d08006080f9fd00010480a808005d1005ac4802a080578901e8c0805e1135a402400ab6e4011a653d9002fa08027af00315c801e02e6e0002c07263800360fa10c000602405000040804ce1007cf88050080195b009638800608028db02b8bc80102afcfc000e0341e0005408140770002d8800c,
  0x80006708002ef19050103f208040a303bdbc84b002b64c004e03e86000461441a4001a080158f0c5c20802804bed000120b3f7c001a08294890000588006080e801004d74800a08020690015d8803c080095f0083a0801208000f12cccf480563a1f50005235bfec005408014210db744808c08f134300001c806004ac2c002a38f49800280802a25001b18806c0800355007710802a0802a55001104803208002bd12fb18800a0807d9f00129c8032024c80003a08054e900047480e417c3dc01d61e041801b00800137014bb8800a08010851855ec809008002bd017c04827e1a9698000a0aab95f00000c806c0807fc9000e4c80260912a0500001081000800047479b50806e08e71e700001c80a603de7800141d128000721c3654004e080601101c0008046080044f0041f4805608172bb0003c880dc0807019001290800608068ef001ee4802401feb40048080fa99000e1c80620801567029c4880fa,
  0x4adc94001c080003b04f77c805aa6baf80008aa8ac8000c0800305231d60800c080c1ff0082d8801e24f40c000c08037d500980c802e080027700a75880180804e1d02eed880ae08000b301ad0c804208025bd000e288078d16bf800300801543007ae8811a080033d01cefc806808020b9010d548060080145912cd6c818a08095bd009de080180b2230001209a8e4000c081fe7f00081c8056147478003c1410100066080002f080018d2260dd421617e2c8038e2fee240012080067f2e7dd88008081f25f0007a8803408164c3000120806c0271c8004e38e134001a0810675003328804c33216000024574cc000a0800239080035b00649900800805c05000398800c0804819003c1080168391e40038080649300152c801e08035bf00944880a20800e87003de480769cb6e8008408031d50033608014080064100c7188148142698001e08005a735e8b480180800481122004803c242a540042,
  0x835ff50000a8804808000b301a29880500801693003ae8802a01eefc0010080015b0bee84800e080079d0364a8802abddb4c0018085a9f70001e48118082200300006c824016845c017a082b3d5000090801e08010b10f2c04809808001bb1926ec801e1f2fb8008a08016e5000c8c801208001cd080037302837100de1abccc004869d7bc001084f24c00080bd657700000480101b7374008c0800c9d007754807c02ec2c02280801a3f12e9f4815208014b7002db0803cc5a688004c0800269b543a08062d79e940028083c51b00005480060800c5f010d40803e089ffb30000dc8048083784700040c816e302518035408000c1558f7080f4080375d0107b8802608010870e5424801036ef9400320263f8001e080afcf002cbc801e0800b3f036b80802e080051100651c806811b63c0010022ecc007e0800287009a38800c3430e0003274eb9400c4bc4e6401920827d0030e,
  0x8003c7013c2c804a0803091054f28800a29fae4000804313c000c03d3dc004208000590b83a880540256f00058021d8002f6464ccc03be027c780092080100303a3e4802226a5d00054091e50d000018806c15aef0005c080b6db0047f8801c08002330800295015541002c0811e87000db880180800ad908b478801608007d301b42c8012081e4b7001a58801e1a39dc00562b6180003603cdf400840367f4021415e664004808029ab01119c8014a896c4002408005db01417c800c080109302c29c80d8106a8c004217c7b80022080ea8500663c8372080010f0845d081800804b3100081082100800107a4a1b0800203be540010066bac002c8336cc00120800d0f004b708064080091d0072188032080295d00059c802408007733b258c80064d1eb0000403ece80018c2ea2800380205780108080a85f003a28825608018c71cbaec817a,
  0xb832b401027d8098003c0805125001860816a082976700025c81608503ec00c24129280006050b24001e0800359016a0080760b0b2c009204a930003c3c4198006408003b94f755080c2081f7d700171482f49ea7340046080017508003fb00d699000e080f8ab004ce48046082d92f00093080025070ac002e5eba5000bc0587a80064080049d0543f0807408019cf000b78804c08053ef00087080aa0583040070042e34006e781f6002b0080010d13c6808188080ab190097f08070081002b000cf0801201b4ec000c0800aa9345f84802c0a54540034082cafd000bf4800c0a8a8c00024c28a8008a080025f20c8848034080023b08003fd01e6e501140800c8901bef481260b90b8029401d220001a080363b00141480724bbb180006080188500b93c80b80805dd700141c8044080312d00b384802e0805a0d00bc58801a2289dc004e080edf70001588076,
  0x12dc3c00480931ad9000014807027ffb40026080049d44d7c0805808004090f26108020050c300016a77e0400320800e71021ec081a208003374432d480860800f0d4249f0805a080384103256c80223a35a8003c080373f02e200803c100085d015948802408003ad080045d00b941001a01e884003a08002ab080058f007db90180080217d0058f883cc74760001281515d001360823687000384805c080028d4aa1f48034083c6cd0004a4808c2ac5b40006080006d218900800c080293f01908880d8080018d044af880ca080015d0cafbc804808002b3006d44800c08011a132048480080812a4f00145c805a0802a8b0435e8801c080189b001e00806e4ba1a4002202a5a0006008001cdd954e08026152b04008e053ef8004408011c50506f08018a14e000084023ba801123ce52c01945f872c01060800c11015d2080b40bd37800140800bf529279080d85cab2000b808038cf0037b0808a,
  0x519ee0024c0a8d480042cbc44401ce080856d003e0884365cb28400544eddac000c02fdcc006c01c2e40014080248502ca94801608698150001b080540556c800de080022d079554800e407b70000a208044001e2c8680001a0801ec111d3ac800a08016cf0a1fb8803008015670ca9c8806e804d3400847f592c00d644adc800088e6468003a08019cf05ee8480981717ac001e0827d250002c880a608047dd0016ec8024080009708000c515300d004a0411d0004208003d105521480c47c96ec05360804735001048815c080e1830007008052122484001208006a1002e08800c08000830800133232e61001808003a1007050801e080121d008094808408017d500c24c80020800a1f3acd3880840800fd100332080b4139648001c0800089080050901aa01002009c14000420304e4009a194c28000608000830558fc8054080185500aefc802408000ef3a032c8008,
  0x8185f5000258806808688010000b88042080402b00382c83282d37d4001e081d5db000138806e092d26500004480880960fc005a03fac8007208002b3009cfc81b8080314b004784819c8407ec00bc04d62c00f406917400740804e9100094480840800a63006a5480120805ddd000388800c0803b210050f0801c43beb800726a8924002408008cb10d90480205b6db4003cab511c00300584ec004008018e502241c80483f702c002408030b9002f9481ca080510d006c8880ca0700bc00f80377d40028083dfff00008480b03574dc00be038ad80074297d900028080003b080008b32b4a1020a080be930009e482f00804a0f01555c806420d96c00860814e750004e880420ab44c000a69c5400018359af0000e02686c001c2a4cd4000223a4b8005a080315d00a91c800608002dd009ed8802202cdfc005a6c85800110,
  0x9dfc38000c0804d2f0139e080666d3bcc0018234e6400661dc658003608000d308002230131f5002408020e30016bc80200808d23003d6c803a04d0d0002a0f879c00300803469002d3c80624241c80034080006d2a3870800e1ba19c004c08018eb07614c800c08004bd00518480600c135c00d401f5f4008e056700009e0acae400960875ef50000c880ac0573c0007a0bc72c032a0803263003b78803a022584003c12cc2401040378ec0174080327b0007dc80040950a8d00002480200800eb702ef54804e080215f00aec880461181dc004a080024100ebb880281ef91800420803ee70003cc80241a0f6400b4271aac006c080008b08000a303147d00f0576414003c08229790005ac802407de5c0042431268004208006fb1ae9ec804e0800f6b0242288002046a3c00be0832ef3000168803c080010f08001190e8f8100300a8420000c,
  0x80201b00802480b40d1a2c009c4265cc0006999d7800660836d430003dc800c08045ad00040c801808086b300115c802e49df28002c05bcd00004029d18000cce89b000f808002d70c5a4080060675bc000a085cc9b00006080b02a6ec0013008000b50218a0800e03c4e401960565f804023fe964005a0440a0000e0260a4001e04d0180042080044f0a5cac80dc095782f00000c813a732a880034080062b08e8f0800e923e3c007c0808a23004224802c1b33ec0012083bb6d0000a0804608031c301593c8050a7bc6400541ecd9400580801bd10abbac803239dec8001e08027ef006524803a08246a7001068808a1578b400540800089080023301bad5003208ccd8003c0801433014fb08012204f7c00460806c19013b00814408000e90145f88026080340f00294480d80331840114177734039c01d66c0052,
  0xa0d8d4000e1179b0000402be48006c081a1970002d080e40b81b80066100008302f72480e40801fd3032b4480861e2888002462a28000663c7e2c001808002cf3096dc8058358b54001e19fe1801220d247c00840807c3100511483fc1ee94400d2080244d009e90818071f030001801d680001610260c00440800281005a2c8028050c4c001e0802135006b40801e082b9250000fc801e617658005008003550091a880125a26d4001c0819a4d0012cc8050080fb0f00010c80040cf78c000c08003cb04889480420818d690002588090080040fa9c968809c081270d001770830008018d7070f50802c08001390800257016fe9001064de980018082af2f0000a883a80674b801f824d9380008071548000a08007c901386c80080ac04c0006080275509fd4880180b8dc800400809a4b000a088026021b74006608009a901dfc0807e,
  0x640a0000c08035c300104880c61ccdfc00167a7030001402add8001c0c30f000a2080872f0018fc80b6080006d19160080b2080402105c3f4803808f36cd000034802a08055ed014ac8812408000ad08006df029eb1017a080085d0111fc8276082050003608017f300150c80140813c39001c6480ae0801b25003440801681bdfc000204fbb00060080262700161080360af2a4004e080507101db78802a080316d003f4c808e0803f4105e668812c9ed600006868b01000c00802f51018fb0802241f754007401f3c400581c2234004a95914000160800305006714805a080022301866080140802c9300459880541aa4100042b0ce7c0178080040f05ab7c80f2080016701017880280800ae707f488801403ae40001c080012506de48840408010bb0203808084086a3c70000c88184033d50019e39912c001a08286430002008018100003b483070801c08115ff0009d88036,
  0x80061f00370c80160853e9d0000d8806e1939fc0022088447900004881800830ebd00019883a408007790829c082a4080004708000490a2a0900020569fc003408019ab09eb2c809c08088d30001a480e408004192957dc81760809cd9002920804808158930000d0801803ba200016ca8744000c0800139355014805a0833985000048800808018c717dbf8803002ac280006080075700c704801c087eddb00002480024a3ff00060081306d001310801c1b6fa8003608022e100246c80621ca138003a0802a5f00395480200801d1b04813480c009d3e40094080522700477c8336038ac0000c08052ff0057d882ac04449002ee12b634004804ca7c00443ce264002408002510082f4801c03a4640008080d10300017c807208004eb004ef8803c080033b45a7b0801e082cd290000f4801208046e500061080245a15c800c40233400014064928003ccfa520005a027c940006,
  0x321d90004e54f76c02a45cf9dc0014441b44002a0c535000360804f6d00131c801c03c5c40026087a000064022c68000c0801da70142e08050982b80017a9a8d6404f60802fcf04b9608096080132d15794480540803aa902f46c800e0801393003530802e108e1c006e080108700c178802439cfb0001c1eaa88001e4be54400020801367076fe8801851540800a00415f8000e114a1c001808017d500158c805808149b70000b48048080143b01856480320bae18000a05994c007a0813ccd0000d0804e85ac4401e6080044301d9a8877809bf280018080e1ef0001f88012054edc0026081f55500011880120801f67000bfc809a0800049080023b0b8e01003008006f70100e080020813c9100091c801611bb90002608002d7028b748066a2ad08002e86f40c0014080403f008174808e01c998001a08ca5f500002c8018,
  0xad264003408020ef00c654805ccdfffc002808001d3a9afac80420816541000348800c22ebd00012082b2d90000b4808c080c41f00049c801e8228c800289ffc1800d401f88000b4080083f018dd8806a080096b00309c80965f8ab8001a0837bf500014c802808215cb0003b48026084547b0001788058af3ae800c808dce802aa0462cc00ba0800e09004d40807808000350ebad08038345520003608355df00063480ae08147dd0005188030080a4f3000b68801808027af00227880d60a542c009c04b804001204518002100800035077e2081a66208dc00300805815021f5c8012333530011808037df0006608048b5617000660800305007b24801a08000d30310708018080155f03a5e08046080035fc8fa0c804ed19958003237279c003c08002c5a71b24803408000ad080014b01b27d001a081563d000d00806608017231b844c803408001b708f7cc800208001c9019918803c,
  0x800853007cc480160800dc70010b0802028bbb000040af2d8001e080046907bd5c8048063aec0030080139f022404805a080151f007ed880500800d2b1c3c78813c08032b7042210812210286c014e0805f270028b083fe08026f5010d9c817e9a0cf80096080a427004bcc802a79f128004202ea0400540806c670002dc803801eb2c008208001e7019398800205435c00240804bcb0041e48022603f780048081e2e3000e588032087bce500002c80120b13d0002a0801b55009c3480360a0f900022623c1c001a0a194800cc0d9de0000c391dd8000607411c0036082a9010005b080dc093f48001e0800dcd79413c80920805e0d0034a8826e05370c000238f2b800cc0800bfb0082c0814208009a900576c80f2181fe8050239e6ac00b0080004f0351ec800401f58400260e0ae00006520844000a0db3000002,
  0x8bbcbc040e0755c8002a0800295235424804e08000c508004eb04f6590016111ffc00de08028510136b080420203ac001a0801e4f003a28801208040f700067480281aa8340030080062b03b9ac800c08001a30800257015c9d00240801543077274803c080187d007a648074080544901277c80469d9e48001803b6e80006080226704887c800e08007ed090ee0802e08001a50d68248042c51c00000c9ce2c8001a080022d016d848016165be80048173868023cd6058005ee0740b4004e0a74b800040800557002a00806e0800b1b029dd48028080bfad000d2c800608001c106f018805430a5600042080001d45135c80540893859000024803008005931d2fec801a0985a0003c0aa3c8000a20e86c000c6c7adc0012080ce7d0044b88006082305300018c807e080004908001eb2bef3100260802f6f003c5c800c0d323400520f37f80008080035f036da880040f94b0001a,
  0x19ea70000c4318b80018084672700003880300227d800160800c410a920c801e08144e900072080da453dc400301e1f54002808006530032dc8066080085d004230800601ae5c000608031b108f7488096082eb790000e4801ada96480058080018d0b0e68800c7d3430000c05c3b80012081d4050004ec807a07a54001c20800a13013c4c80760935d006060e6cf400240ee28400380802089004c3c8006080b52d004100801c0802027009dc8803608002f501a2ec8060095201d00000c800c103524000208bb32500008080100800761015060800218a1140018024a6c000a08019330762d88056079c8400ca0862107000048800871d92800a80801b47003f38805213eda4003e0aff5800e808692e3000108808608004090ddd048016080009564005080900815c8b0021f0809208009070e395482460802b3d0009808010082b51900006080200800107080028d01c521010e,
  0x80030507ce80803608004b1009c1c8024080963b00020c8006080017f34c6c080940803749000c188008223378002a080041b03227c803c091a35900003480100860b8d00006c802050f564005e080161b0f9660800e080100302ff9c81904f0dc4006808002dd00b56c801c082f26d00029480300a704c004808005cf72c2ac8036080a0db001200835a06080402ee080002b1f50f0824626328c00081615e40048080046353072c803008028f7023df4800c0800cfb053744804e0801675002870804e0800aed00f80c803c080780700080c800a1f9fc8003208028db002044800a080045d73dd9080021e29ec0006080346d078e80804c04ba38004e08008710074648120080183b001eb4804e0800fbb002d308032081858700016c800c0800427003f5c805a0382c0004801b070004c1cb378009808004091b726881746dcf0001c8080055700b4d083340801f7b000eb88024123b40001a355124004e,
  0x8014993639a880180800a312101c8802abd5e8c003c0e450400261c2340004608024f50465fc802408bc5e1000024800207b188000c08090af0003b0800a0d301400260a2710005408001f300b81880c6080370100980c83660803f37000a108118080092b461340812c0802e03001278803e11d29c002e0800125125d90800e0c1394003c080f6050004f4805e0516c0001e08000710435fc80360c43f8001a67f4cc001e0803d79007798800a08382c10006848038167df400605a4b14004805bfe400760802659000e88803008003a93da4a88048080004f04e7c88054080553d00dcb0806002f49001b601a6f404c408008f5003b3c807e080076d002020822c08054350069788068080032b00f088800a9e004c006808242bd00070480340806fd7018a74800214cf9800340e94c0000e08146e90001dc802e08026f5005c28802429dd8000720800397009b34800e,
  0x5feaa000600674a0005408000df06445880060800053057fcc8012080c3650047288012051c840002432fa0009c080017508002dd0149a9000a098095f00000c80e009cd9400340de65400320801f6709e5588028080d3210024a881500853d550000788144080dcb7000930842c8fb938001a1ef7cc002a0bc4d00040040a70006211a16c001208007b500a2f88058080038f06b388800211e39c005a1785e000720895ac002e512ca0004801e630000c032c8800681321d8007817a7480078401e48000c1e5d700012039a240006081c69d00020080a00ed840005a08000ef01c6a4822a21ed88007e4b047c00582600f401220c6248001c080100300429080c80809c2b000a0080b404d2d8022e71623c00e20915180054d1e9b00042081e8cb0000e4812208012fd000db88040,
  0x3b1bd400160800c2f00da7080080e5160005e03b70c001e08020ff044b98803008bae51000078806c083074f00093080560789d40088083b9f900003c80a8080215f02004c801a080055135ddf080c60dbf8c00d808fe35900005c80ae069da800ee080181d13a8bc81ac08008c300914c8046080332f001128801a080546100d04c801e082421d0007e880280800cf7009ac8804e084fe1900009c80380802f4d00188c801ed56670009a0657cc00121c162800085a75b80016082119300012c806c080130d04521c8038080727700112c8042080095f66ab70809408002cf14d2e880e0080131931c708802a0311cc079808203350000f4802402653c0030073c04002a08092ab0009e8800a5243dc001e9698b80006d4fd3c001208032f3017f58803208001ebd4702c8028080061f08a81c809c08001f708003f502eac5009c080103d001c5c801208000d3196080800208050c9012ebc808e0800fd914b9208060,
  0x8010bb00307484d466650c014e08005cf003a38808c08426430000d08018081d9b3000bc0821c08003ad007208802e0801c2b00104480420442c8008c0803979032e10802a0940a6700003480521b5a48000801ad2800120354bc0004b3346c00260d5af0001c0832a530000788054dbd230001e30ea9c00a8052074004208000e908005ab02f1610054082b9310000a882b4080025702407080f40894951000018802c114a3001f60800b9b04e3e4815e0800ec3000f3880040e652000b60821bcf00024480280dd96400c008000df08001af04e6b500bc08017950123a4800a08014d50d810880540800c251491908006080119b01c9448078080022d00af1480620800373110d108004080170f01cba8806c19f9b0004a0bdb08b000004807e08001191171008124080010115c19881b81ee15800609902a8006a85b8040014505fcc00f00802cef003e2481d20801faf004a8882f0080125f001c888006,
  0x736680032021a0c001c080110516c8548038080375d0017248004080046320229c800c81c504002c9d8dcc00c4080005994d52c815e0a8a7001381669a0002a080aa350004cc802e080036d0211b0806608003011e98ac806008003a9150894802a080302303b5b080800800443010b50802e080089f086eec800e0f2518001e27533c002808017b3001074801a080d8cd000478802e0800e5d2803d48030080206900117c803c100001344f67c80480841c77000384805403cb1c00602ac18c00f20801b4f055c2883c040a6680184ab978000721bbc7c0006305430004408001673ff788800c08245c300023080ae2eef4c00b20800283245cd081a0993df0002408021d70087e880060801c330112c4804602c3d000026fb69c00e20806ac9000c1880021354fc005413c28c006403b8d40036046d8800185840b8000608241cf0002ac80b0,
  0x6c3c8004e04dc2c002e0824e830005408006080244d000f5480300830ef500015c80560813f2b0023a88052080ca69000d5c8002080002f080006d3af40104441a186800042a6d5000720a77b40042049ab8003632ffc4008a0235c8006e080071300420480820800013080011b557aa94072116eec000e314ca8001e4699c40036096b000204085481d0002d881860f5704017437049c00340802665016e248002080021d035698809a0809fdf00e184800c080030511961c800c08002f52c876480120809c9d00a7d080186667e00042127a64006609af5000800907e6d00005081601a2f50007e080e01d0004a48002022d300076080064913baec8020352fb4001208001750baf808016080283f001554802a281d00005a0b26d4006c04bce4000c0801ab1001b3c8012112e48013e080025f0064bc81ee23b460032a08054b3032eac803a,
  0x80f257000f4082040800eb7169a6880fcd33ac000100813d510008a080680801345005dd0804c02ffb8005caa5280003a02802c001a03f5380456135e9c01b6080092f006bc0801c08002bd08003f101ba09001299c174003c066edc002a01dbc8005008180950012e88012030ecc000a08018130009c080020809f950001cc801208030fb0012088042172ccc00100805a3b0084e4800c08013433c37ec8006080038b0800593009bd1000c79033800442dadf00036318304004608178070017b8803c12a740008a080078d1610ac8030134c04005a08bd4c7000048805c023e6001da080013d16551483a60800f4700fea0801e0800d85001854807208030ef063840805abd09cc009209f5780352d9ec6c0002080351d002bc0800c0800bcf039208801c758af00014832868005a08004eb0a87b4801e03bdf8007c08019cf09fc608008023350000c,
  0x52c8a4006a0800c6d0016e080301d8680001e02fc94007e080288101b94880060801327037704803c080267b000bc480423a7640002a08032ad06060c803008018ad0321cc80087096ac0082135018004a08005c9006ebc80281eec940056171db800660800059080006109e2dd4072394a3800300800f2525194880420341540022034ef000081180000046b4ec7c007a0e8b80008408005036472e88004080023312a170807808006fb23b98080d8807b7000ba080263f008d548246073830063c080096b001b48800206d4d4003ca054c4000a021228000c080031341a450800684b6040002a2ba200012292b04003c025244001602866800309b272800180bdeb80020080052f008978803c064f700004066fd80002080285b05959c80700e769c00aa0800773002150801c080067902fd78802c,
  0x237600008080008308002bd0c1bb1003009883f3000010800a0809aeb0082a4801a080ebc10041d88076d7394c0020171724003a080108501d4d88020728068000a6a9224000e080017503fcb88100084b1af0001988032bc7b3c005a170a4000243853d800662e1fcc000a28fab8007e3c531c0318030c3c01d08c0d4c00d0086ab5b00015c800c080095501c74c801a080003d12796080520801bbf00deb4808a1d4048003c08253d30006908036245394000801b23c00166bf748009e080059905aa848088080030501bf3c801a273c28003605c77c005a064948000408005113c47a080c80802ccb000590805808009ef09ff60814004aba0000c08040b7001cb880160857c3500027c809608000710491708014084fe4f0000e880300800dc73cef98808a080c18d0004c481804d9c740348080235300070c82b208159ad00026080280800e6b081d50800e,
  0x4d3680024080e8e5000110800c704ba800164b84fc003208003cb0070d8802a64834c00240e7914000a08006410142f880a4da60f0004e08005a710c70c803008b0e9700006480400802077007c5c801a0864f5d0000a0801229c1ac00280800ddb06f4bc80ce080010d8eb83084e015bed0033c51eed8000a0800a3900279c803044fe14000e2e692800100800779893808803608205c300027c802047a91c000446b864005c080008b08003b301afa5000c081240700482c80120826f8f00014080220800199253e6c802409719400320bd5b0001c3f4248009c08006a116572081402875600004064ff80002252ca400120810b61001fd0800a0802c35014cdc805a05c7a8003c059df0010893a02002e201bbac02b48011840106380898004417686000e802c07000cc08001f3065e6880541611900078,
  0xd2c18001e08018f500531c8030081eaf3000294800e1379b00078080059f007060802408000c70cc8a8802a108a8400a60ef328000c344d60000208418d500041c800601cff0002a08001f311b00c80040800ed15f66ac8006028c08003208d11d100008c80360877039000068804c01d100015803617000ee083b7d70002ac81becc93080024114d90000603d504000a0d7190003c080e2fd00070880900d9ea8004208006f108594481c20803d79005af0840e8f7e94001a0805d190021e08030083243b0002c0801e09a654004c0802a8b02f1cc8056080269f001dc0805e0e610c00ea080c6350003908020080080f06b0b0805ad35adc003c03feec004e5a2f18003008004c7017ae8805a0bfaf4001c0800fef0c45b48066031290003208e34010000148012071ca8001008022850463688038080128f00b7e880520e0fdc006e,
  0x80c51d0002a4806a5b15e00012080406d0020c4802a0800abd00310880543417c0001a195ac400460800bfb12d200802404b708003208d3d2300006480f0ac5c7400660801d09000c68800a0539f401fe056f580066628aac001a080082903d0b8802a3d9d140028080e243000174847403549c001a5dc6f800880801931001a288074080008916b520801c0833085000048807aa2658400120800b8900277080dc0f130801b22c75b400060804177031838800c0800c5b80719080040996a8001a09c4101000014803a08000e50bdea0807e080018502094c801473675400040205d4000c02ac240030194034010814b9bc00320232e8000c0c5590003c08489230002d8805a0800269031edc80040810ec1000324801e08000b517970080a202522403720800277726408845e08016930245a4807c14e26c003808007b5a805848016,
  0x80005303e9c4808409ecdc00180897613000024807238779800321d03a4009026df1c00880816f2d0000cc802c43663c001c0806a3d010b6c808a0eb89000c22cb1b4004e080006108000d31c6d31009608003f50506cc8106019c68017c159200012008002330265c080d6080018d08001b70098f5035a08000651f97a08014080101f000db880a8122b1800280817ec3001158806e080037300f2bc800c021d840006080760f009428803408001bb0ac8f080120800347088d0480660802635003fc0802a6380dc00bc0812fc10025e4801608072f50025c8801e08d00c004e08048cd0269d08026db3acc00280818e21000a2c801408024dd05b394820a0802149000a28804e88eeb4018a080597b0098b880bc08037f70014f0817e08030910034ec804208007130024f0801e0388a40054080006d45ccb4800c0801ea1103f14802c02554c01921002e8004608082090042cc82842865ec0018,
  0x357be000280806a370002d0801408031270201e883282247d802040809c7f00e3708026032da400060aaed7d000008802a0cbf5c001229c3c0009008016f9065020800c080097700c188802e173e14008056b9840078081421f000cc4811208ff19d000018825805d2e8002a111d440008080d77b00019c800c3b947c001204c6280048080092356c4c8803601dcfc00ac2fcc7c000c0800b1102c43c80020a2c597000008800ab1714c003c0806a7501f14c8060080018501728c802c08001010ef92c80240809ebf0004c48012080138703ddf8801e1fe0bc02520a5bf8007659bcbc0020080bf8d0004e483fa080036d02a46880320803f3b00df348018b014fc00249951c40036086e8f900010080c602ffb400123845f0002208007db002fac80142a9ed4002e080047f28e1c8803208b3e1900008c8126091f0870000388046080059f07cbfc8054,
  0x81c92d0003d8802402aab000c84264a00216080025f00acdc81140802c87039b3c800a318b88001e1741bc0006562a7000083d3b2000400817803000120807e100000b080006dcb2855001a0813297002b1080102fe770026628875402a608004bda70ed8803408007510122d0800e0edbb4006a0800b93041220803c08004190c2388800603ab9c0048048114001e7d7630000c081798000e08001f300f92c80b82158d4007a09d1d7300000880220800b3f1a187c80240830d610003e48008149c84020e080022d008280814608181990029b480e408001bb00ee4c824608213290000e08064080016147b8188042080baa10085d4802a2e7400001e5909dc000c0adff40054080026b08002f5027b0500720800233458d60803828b230002a0802821006f0480221b5cb8010e0802a5f0020dc803208010f348eea88024080018d00d610804608034d30017348030080060d00291c8002,
  0x802d1f0aa634807a0800ad90271888360177cb8002a09c7db9000014804e05b9b8006a146d5400500802b97040ff4801e111cb80010d179780014b1a3a00022ab5ae400fe08044db008420801802b510000a0800a1f006ad48006025830002008013ff029810800a112efc0014080038f39f74c80460800059080049304bbb900ae08745b700006c80420364980008080563f0008f880843f0250000a067c14004e16fb600020019fa000ae26c584000404de5c013808028d5020b5c80c8921f9400e8098967f00000c841a0548e8000c4989600026083e5d3000094806605cb18000408000c1063c00802a151a94002c3000ec004208008230088908036049c34000630f868001208008590032bc8006a19fa800540800f071ffd8080460cdefc001a0802b8d0697c0801e080051b06a2048072080028107b6e08154,
  0x11b6c0008e96e79c030023079c01880801b23028e048028daeac4002608072cd0002388010907218003e10d9fc000a1d8b48005ad7b02c006ec6e4680072080059903d384801c2b7484001a0802b3108c04880480800ceb2573a8800c080f23b002cc080101ab320001a47f86c001801e43400100801da71801bc802c0b401c009c08019cf1d37ac80540ee4cc005a080169f0015508310080116900513080080800083080010f0c5a81014e9ce34c00a811d1d4005ad406a002a010ec6000a40380f8004c662f4000142e6528002205900400ae080010708003cb0118f9000808045c70311c8803c11e6d0004662334c001225d940007a0705940012b8b72800840802f0b0a4ce0802a44588c002416746400a60803929001db880906995e800e6080028d015b8c8046140c400342,
  0x80007f0601d080fa04842c00121504680060080079d6a3f9882ae08032b3002a1c813e08017f300f4a0800a160d1c002a08092b90007f8802a021ec40024080733d00174c801e08009fd00162080020801f1b02a0bc800c024e74000a4cf53001b6c0bf3400b613f688003a04ca0400360213a801980824235000678808a0806d31000564801e304b48005c08003fd052b4080a60804393041c64808608019930071a880a2511bec004e08004070aaf3880600801bd90084b88042082f1a300047c8028126504027e08019fd1bf8088114080562f01f9908024080623b003628805e24dadc005a080083f285018800c080139d0c55808050044b60002a72bc2c004608000250800529088201000608007f700c324801a6c3ec001a808004a90f5070816a024b44025c080eb390002f4802c05c6240036081cb070000e08010081716100060080600801085309fc080300827d4b0000608050,
  0x8195170003fc802a084f9fd000360802601dd44001208001c100f2f08066206da400ae08002efa178088022080010f053b8c801a08093f700fa10811208ae96500002483600e160c00f21e9338002e0801ef7007b0c800c04e7740062080a651000410801e0800d210061e4807c08004fd9d7afc800e080041b009a408078080051b0a01508060094e9cd00001081bc0885aa50000388150080026b06f008803a0800a970c84b4805021ae7c001008007790121bc8074080973900c3ec80fa25102800f80409d8001008024d902b0688066080013904a4fc802a08041cb0006a8807e0809043002214813208053f500c708810808151c30015a8826c08002cf0808108042080098fafa314808a01cdd80028080028d039e288008080022d00d048800ab3838c002c109574003a370e780098080015107e5d881a4165d60004e087f60f00004480c44ba0ec00e0a647dc0024759c8c012c08058ab0058248066,
  0x3feb6c00160741d8003c570ed0001e0c75e40042175c50002a0978c5b00000c8002081ea390000f880060802d4d000ab4805e080059f0038108060080006b0b847080180800481032b20803008009250dbb4080123db774003208040a9005a288016080363b020cdc80061c7e80004808007610800859001ef10018242c40000808003a102321080ee080079d0231cc8026080013700f51880d608261e30001d4802013d89400ba3e55f802ca08087dd00151483a80801b4101507c800a0d89f00090025f500036083cb11000054800e08456d9000038801c8cb590000e06427400044079c40078080092f1271ac80200801e2f036e8480580a326c0020081a07d0001cc810e08002e7048df0817e368334002a421c20005021ef0000180831b1d0009d0800408007cf01cff8809251eaac0036a2e908006408015250ca77080b408003e50626288062080017f0b200c8028,
  0x800a9300a590805a080076d03d59c80620674c800280808c3b00295880840694e0006c080002908000953a47190002080069d6bb6f4822c084a1830001a480183527c4003c238e8400441013fc00108bd22c000e10000250800053083b010064080030500847880200918f80046602c0401dc080ace10005b481d42f40ec025e19eb30017a08003d101d594801624b910004e845d54002a1c6d40006c08001f7080062f00cc1900060800dc702a90c8006080078b163b30805a0495e4001404f364003a0801b9d03bd00802a082012b000c84807e08004192b8450801e080008b08cfdc80d4080d89100490480120d52c800cc08046270152308058080202d080460800c2620980008dc0b280058425b08009e08a40570000748072ae443800ca05a6e4010408001a500895485e2080025f006158801e080124700fb2c804807186c00301274ec017a08223cd0000e880ea,
  0x803a6d0007788006086c4ab000044801c058c2c004420d3d400b408002a1009fc4803601ab1800424dde9c00e8083d3a90000548026d30dd8004e0b8da870000048010074a6c0042c64ff8011a0f987c01a0080543b009f5c80600801f91055b3482c2021fc002780ae2f00088082327f000cc08024080004703e3b8807808036b90175c880380299c8000c080363102cf80800a12b4cc003e080017f08001b7099d110018080006717c840803408025430025f8803008032b7007f3880a40800755042a10801c080030108fef8801e08150e9000ec480f83823340090080690d000364802e031d700096080010d21e3f4807a02e0900034bf4138007a020f540184096c5e500000c807e080107b002310806e100154014a53056001440845841000128804218f824029a08008bf0101208058b0b0b0001e3649ec003c0800fd906b28c800c08016e100132c805a,
  0x807957000a8c802c080119b027adc8030045ddc0024402e24005e08a7ee70000a880500a6618004e08070a5002c9c818a0803eff02c50885060806faf002f6c8064021e1c000808ad84000a024a20003e080036d01654480280807a0500f4748018096680b00002480780802419005394806eb40728003c051e60012c080026505e7a880040498c00020080028d066080803408024d700d038800c0800a7f002a00800608000a70aa244800802463400062968180054954f50002e08002f54f3704803c08026c9002a548038080006b08004d502371d00641d4084001ea5f6180084080a9df000ba0806c027ee8017008002b3019f48801e0806a370016fc8010083afeb0000548012adf98800b003f1a8021403eee00396082c0d5000534820008085eb0002bc80120841689000110800a4565040038039b74004272b7f800400800de5579af880600800e5d0ec3888008,
  0x9a0fe0003608004ff15fef4809008017f500968480260cbea8004808032770063b882c8080229d0dffc882040800821b4762081ec808cf80168066b280014080281b0eccb08012b9fadc001826bf9400040804021003aec801a065c80004605adbc000e08003775ac0388006080050900efcc802e08005276af950802c0800b93041828800abc298c01707a686c001215ef0000660ccc14000a0b6d6000322f77ac003c05bfac01ce081ba7f000598804093d42804bc11c5b0011c0859daf000218804208023f9001c3480ee0800b2309a7588018541bd80078083bf11000048809201e1ac002e08bd8c50000188018063f7800240805d1700240080681643300010080351d0337b080600806ca100e97080480411c000d4080047fd1e46880540a2c50003c0218d8003c08009e302e280808401a60800043c0e700006,
  0x2639c004c0801fa50d938c803208001750127a0800408001fd02ba5880260800f59073e1c802a0805c51000278801c115740004202714401260800101080016703579100f60801633004a34805c03256400840504dc0070086364001406b03c005e0819afb0001808038080d4ab0003b0801c0b0f280032088afa300009480525bd9d0001a0800eb70f06f4801c080175d0029dc80660800c5f0ac698800e0801f990054dc808a0776f8015c031b5000dc0207d80530961ca802760231ec002e080be09001650801e080316d005c04802608006bb51f6c88010080f2b300280880d2080049d061e24800e08005d5003988800a0800869001cec80120823ffb000690800e08002d700e32c801808063430029b48004080048b03f63c8006070d100024080001d12e53880125a5904002608002a5005cf8800c3eab8001720fa23c0080082085d000154802208001a370342880300800599a8caf8800c,
  0x4961dc00120811eed000d68803c0800c77066a50802a08072d70087b4800e0800b3f00164080c40800a93001e78803e0cf4ac0082107418000c0542a0004a0869cf700004480282caabc0020080006102b304803457f62401680449dc00b00806d5d010fac82bc080181d0f180c81f40800e210f118481c81216ac0022036f9000181456800014113a5800e87cdbc800620801c99003acc80580e6154009e080a0db0039c8806035ef780046afc6ec000e08002935b5530801808364510001c0805808012b5001b30805008055b101e7d080ca081a69b00057c80300800bb9036bdc804401f804004603ee3800743082000076020e74006208009a329bfd080520800fef2fac3c803001a3c4007a08030d1003358807609e19c02d854f3c40384894ea400b80831d45000144800c0bdce4006c13692c00300803aa504356c802c,
  0x8044590013f8803008018d9001ff8801e8f013c000606d6b0004201beac001e59fc10002c0800fd3001c8880340800ceb0838b080480800b990397808030080022db88120801257f78c000eaa76e0000a6b92ec004e785cd0000299aa74005215bdd80050080016f0742b8809a0812f7900135c804273f290005a01cd1c004205bf6800900801ee30479e8829a03a76400020800df30058a0809c0824e1100018880ca080366d000ce480140db57400760800ddb0c3fc080140807b77006f2880040800727428850803c080115f3e3c888080080191b00a0288102035cfc043c08114dd0001bc80980684a4001c2340b400322321f0000608821c000c087b5fb00008c803a08b9e0d00001880204f79c800364410ac004e080004306979081cc2ff808003274e6ac00462ca5b8001a0806aa3003a24802812e19c000c,
  0x805585033b7c805c08132f1001d7480845e8e14002a6529e80022080003b08000b319212d0072080ee0001a080107b0cb15c808808051b900078c804a05835800dc080065b010530809608020ef018b9480d28955c0002008001071b8c8080460800e5727ad1c810808000bf02d53480c659cd18001a08030bf07f8ac80f408019fd032b8c801ac89108000c0800359259f90813008010f30041d0813e0809e2700179481ce0801c3d00a6f8803c080752500ba00813a0805aa101371480180408a4001608009f720efb0804407b758000c0800c91005ab0802e080071f1f37f48020b9ccd4006aa546e0000e29c05400f608733db000058803604d2b4002429ed24000c08003f108006d30049fd003408004192e7e2c80440811695000bcc8018081a78500146c808a0f55a8013c080008901b2a0801e0801d710021cc80146dc2dc020a0800377004df880cc080cb00360080db91000d90802808001e70136808024,
  0x1d3018001c157c5000300d3f50000c170fe80014080018d0223308018080c34f0005808030080033d07b4a08010080eae50006008032093c37500001c805a08006f7031c288078080275500432882160803e0904853c820a040c8800e401bd30001e120f9400761b334800500800071080022d036359000c08000b5184bd080160c67bc00303119dc00121aaae000960314340020080457d000ae482b20f467000be0800a8b13b39c802a0800065090b4080447896580012080a585002c9c8054593ca400ba085b147000208801c08ad9410000c0806608000d30ff5dc80082ef3f4002208016d301dd608006080003505406c80780300e4001409f63403040800b030a986c841c279cac0030080114500adfc800408154d300075c8024c36054006c0327cc00c2033d30000658e1cc002a08008050037f0800a5dd73400080800ffb0039a48028,
  0x33b58005a08a4e7900003c80320804a6b000a008004b8b19800140801e490028d08010080189d05bd108018274080006e086c83900002c8166080023300a2d8818c0800139136a40801808043af039c908038080a5df0003e0800a080349d06546c808c0800607b34e54809008079b701204c835a08000fb1a3560823a086152300017c80700801d95000d2c804208003d7054528801e08028bd01cd94806008000d382c3ec806e27757000282a7aa00086025c1c00360801565009748803a080ba650007bc806603bf28000611e9a4008608018c700f6d0804608006f71aabac810a08005bf24f7108064081b65f0002e8811a1de8cc000208031f7000c108088215760001e08001af031d0480560ae788070e126fc4000a08001a50141188084080067900918080140a8e980012372d3c00280801997025a948008bdcc1c004c0805aa9008a6c801e0801b47001500803c02fce800500802ddf0017688030,
  0x87b3dd000024801408003c700838480102513c40006080138b03a9e080180816123000330800608bb8c5000024805403aa04000c0a61940054062454002604db9000d008002cf0066308050083100900023080120800aab0024ac8016080a9a30001e0800c08000fb08005570104b900020800e17036db4803c1a4044015a2af558003e08051070336dc8070668574006c08002d71f7db48132716ac00060080038f00a08080960cc4440012032970007408446bd000038808e080067901451481a40801025009dbc82dc0810a4100015c80d805036400d40800a5704be9c8004029ebc001a08077ef002af8806c0800f0d4375c080364b6d6c001e1134b80058080163318f85880202a19b8002a080e1430007b4803057fff4001e08007d339ce3880060815d73000164803c0760b40084080122b038a7c808a1d06480280080003d3d0458802036daa8000c0805e070002c08094,
  0x45eb5400060804b31000370858e0800d2b00437c817a08002c506e7808148394290000c0804c7f010428801808004452cadc880c22de15c000608032d100f7e8803a0ef034001a0aeb900060d95610001e057164001e080136d0511b8804c080e90b004920802c08000a3080050303b369003a0517ec0048d4364c0018061a3400420bb050003808003c70c2920814208001af0b4d2c86360cb4f0001e092bec00120755d0000e082869d00073480900ddfbc00060801d9f00faa88022043eb4001408008bd0863fc800602f7d0005e8ffea4005c0a88a4002a01e878004c5b08f00078080002b062c4080d20800139043344802a0800dfd02fc8880d2c1ff5c00020801e8f0631608012080070903cd0c806c0800eb900164c82ee0800871024db8867e084f9d500015480540bd29c0012080147104bf80800a0968040020080285d066a34801c,
  0x8016130509948194070b2c00ac0808945000a2c801467079c0054129c14002e08002510d9b90818c065838001e01f734000c03d80c001e0218e80008037ac80034080a3c70016b080740806887003088806611ff6c003001b6a4003c25f81c00240bcf4d9000004804c025b0c0018080017f019d048044081631f0005ec802418d1e400b80f56ac02120801afb004cd08100080010d02d9f0819e530334010a08001af38764080c00d64c001380800445007910817208002e320fdcc8134098a44000a0874b0002a37ea14002020d344009c05e984000a7be49000180837fa3000060805a547cec007805c304001e23cb8000800800f671ac180805223a53400120220f8000c080007f0800107020fa100603d00e0000e0811a4d00054480be407688013a9208dc000408221b10001148098,
  0x80349101e8c480ce080172302059080040435d800fe080366100131c8082080022d080024b05b279005a89127c006210002b301c750801808099950025008010080c46f000d20802609c5b40048196e6400a0080003b2b9f4480b6080323504b8f8806a08140930000e4802a0801885006090803207939c0012084c28009608000e9050914823408076c30028fc83ea085b61500004080b4037478000ac2b7ac007808080e1001b24804a02174000040800b6f00dd2880424620540024080232f0266ac80a8080016102f40c813e080010108001cf13d761005403046800120805c05009a5c8008100064901753480360805a9d002888800a7f788c001a0800e5d01ecd080b80800223007c2080060800269008124802008070ed00ae8c8016080007f0800097060d09006c0dfb900050083150006037e710001e08001b701d31480d209622d7000010806a08033070009cc8080b8579c02ec080164f0166d481d010efc400f4,
  0x81d9f5000650806a0800185015c0c8044080a05b00022c80188244a4025e082c635000068820408091f9008ce080820e9ed400d20801997000c48806817639800342b32c0008406efb8001e0800d2d02b20c801a083643d000088802a0a6964003c4b4dbc00363b59f000a008000fb2d91b0804e2e24d4026a08010a50023a080f2080035900d58c8034080075700c11480620804d8d00053080280800ce500150080120800101080033b0259a5002a08000e904c188800208080db002944800409bdd3b00000c8018082ca6700008480661ab6800152080199901e8a4818c08001af016bdc81540800e5701176c81f41608440016071a480020080089fafa368800c08039a10122b0805a08003a10800577004005001e08010873aed408024080012508003370195c900040ff510002431f7b8003c883470002a46b4d4000208003a9422798801e253e0400040800b8903054c802a0800a630765c081261bf5c40414,
  0x816e410011b8809c80cc400356076f7c000c03736c000a35d378004208277cf0000b4806608001c106124880f809304e100002880e80800a57002fe8808a080016715a82480800800a31ae73ac800a0801c8d0008d0800604abbc0026124688003c0800ae7084fe08024080098900d508803c08149050000e08084032168000408003a161e570800833c380002a08004250b47cc808808030df006414801e01d6a0015808107e70003b0802408002ef007198805e080358100c29480060800277080050b00a321004a080033b03739c83dc0687e403c679fc68001e01fb5400c0080015d0b1d8c805c080373f00434c80660610e80072080085f001a84800a814290003e080177700e61480186d7c5400100800c2501d2a48044ba2464004802b8a4008208004071dafd8804a0805e49007124802208038e300993080328ec6040010080214f00423c801408018c7007034803a18b1300020,
  0x8000fb32bfa080184b9130003a0805fd5004efc802603cad0001009265230000308008185180004620b89c001e06db180048080033b011838801808000c70179288006080028d053acc806e0853a8300007080280800649005f40801208006ad0343ec8032af3d48003412b070003605c94c005c8a9cec01020347a8001e05296c006a72b92800560800b0300959c80de180430018c10fbc8039c19ca2001b0085876b00008080dc0801d95005d18806ecdf88c00a0c8bb9c001a100003d126d5880280370c8004e03665400180cb88c00120800af3008a4880080800ad90696c880841b3460000a08001af01889480120800a39089e38800e7fdf8400420bd778000a080010d080042700ea3d002407c5cc009608004bd20e140801a0807d3f008a5c800a0806be10063d8801408001cf01e910808e080a561002bbc802a1510e003b4,
  0x80d279001efc805c08005c90051f4805a08147d1001568812a08062ad01137c82ae0804897004648804e080098506e764813228c2c8000c0ff910001c17a01800487bc528001e08005290d320c80fe0801d5d00cbf084540800977327078803e092cbc001c093b6d700002480060319380032080008b03d8a480040526bc000c147c0c00241f89fc000c1d08d4005a4ca670003c08035a1017808804408009eb029950809406f648007e080780700138c8042080520902fd788050080045d8f955881200800527003ba8802208001bb0c8d24803008020c5002e2c802608000b502f978804c6aea200008d554b000e20803e3300d47c805c1046cc00c6080007f049268801e0801a2d0022e480041b5f7c0096b0d4c8008a080154100ea24805c080fbb70002fc807e0913e3700001080464de1f40086030008008e0806f4d000b4c803208028bb0239f8852608115b10003b48326,
  0x80085f003ba481027640f801d8bfa22800f802c4e8003a080062b00339c817c08e22c04da0cb6d8004603e5bc000206c748004603ceac004e0830fa10000f0801e15aaf40048c983dc002408023c50a8bdc8014c4cbd40018262844002a08001f701e350804006c450003c082b36f0001988024080096b009ff080141a66f800880561a800201514080066080152907897c804c0295a4000c305244002a0800c9d010398806c08115d9001b90809e10000430f599c81c6081a1e30000d882f4cc36c001f8080074503f510809008046e5010fb080200234100016088731d00006c805a3af59000500800be10019d080100801381001bf0804a080022d06f81480880ab804005405d99c0002041180006008003fb0196408070687060000802b7f0004e021284001e080046305fab8800608009c7009d048004,
  0x81f1d400026499c0003410000431da9788006020b2c00900803469000b4c813808002d70086348096080040f006ed0801808004490134a080240aeaf8003808000df3f8b588030080824300a86880280800e7100454880360800e8704b5c480260803e87007940800c0a605a500000880160813969000504806e0804d6b005de0828804879000963699ac00107bf024002401fd6400920802d490089a8800a0800233809db4807a08002c508004c7010eb1001e037b74046806854c005a080d9a5000550808207f1ac000208089db010da880b208003d700a5b4801808029e30008048012090750004408007ed08b8f880be5e59fc001208008f500466880744433c000f00b76e0007e105e14003a8b737000720800fad00762c8042044508001a90a0dc000a080ce65007ec080060806e9f00ae9c802a109020004e01d754001408004630058fc8046caac100002,
  0xd08ba8001c081370f0000c08002023d3400160802c35002b50800608014b704794c8020080215b0060f48082080062f008340809008038d50182a0802408001f708002a50505c90084081667b000330803e0c03a4002425b05c00280c6b4c00da08045ad03d40883e2084c87f00009c842280a20000340800d8d14a378805003a3d8006608a31ed00001c802e1185f0002c08780830000588004570630005652f9c4000608003010fb8888022080035f049524801405a9dc001c0801a8707e54c80020804bdd0008908024021ea8001e080b9a7006f04804603b100003c0800565023d488044080010101c400807c0801ad7001998809605954400121800007a6f068802a08005d500900c802a080009701a5508056080021d07c18c808e01a058002408b50000d203666c00560802ff907ddd080e2080017b00f4ec80963f804000540806d730003d8844624103c00068f1f80005e,
  0x80035f01cc5c800e02354000885322f0003e068ccc0270080127d0013b4803c080610f0005248046100001717cb50803004b3f0002a09198fd00002480780522cc021882477c00346ac7c403c2c6fa30007609c252700000c801203ed00006e080c803000154804607fa5800480800e7d65032880740350600010080010d0800779011a0100360808867001fbc802a08000f104b3c08026031174000c08025cf00dd54802a7487c8000c0df2b00012080059f01e50c80de047410000a08001c902e1f4809c0800469a9d3dc80080557fc00e208104bf00027081ac081413d003b188528081c4bf00014880a25e6ccc005a01ae30002e22b3fc00b4c10584000814a8cc000a084aa350000d8801e0843f4b0000e4804208219a1000888805603d52c00042b1acc0054080094300f444806e080018500a3f0804808012370186a0809a082e9ab00075c801a,
  0x6eec80014080881f007450800c0c6b380030084edd30000e88016087ef7f00003c80660333000084694d2800a41b03d004e6562f7c001c080dbf700029480180801a2f0167dc801a08007eb00246880222d18b4003013fe9c005094a6cc00a204b1c0003008014b7000da080de0bd66150000048046080014b030f78801ed46e1401c20800b8909739880420807b2b005424800242a910001257ce0c000a0805f27000bb8801211f82c0056c0cb18009c080417700343080300802831000b3080100800eef4c62f08012093b12500000c80242c088c005a08a9ba7000030801a1c6bac00ee28392005520805f5d0004d4800e0806a4b0007a0800c08000bf02a00880300800f4d19b038809a204d8c0020080b71d0008a480040804ee9000a5c80500802f11000efc80360858a00060080c989003320801e14849c00160f1f6800300611b8001e,
  0x8000e58cce38801208068590205bc807ac0e3e0013c29893800a4080074b0041e08010080038f0060c080320802e1f08072c803c029134026408008bf18d4cc8450080064d9caed4806c080105100907c803401c44c0006093f300018210300004ab41724002a080337900d5e880649f399000320800167093b5c801e0cc1f00022080149f002fc4803024f63c00b6080766f017fe08004159ee8003c08010f3004320800607c32c001208013490d0b90800808002812b4260803a0824a2d00015c800c097fa40122080018d08001fd035ed1001c0ef1d8005a084e25100006c802401c53c0024082738b0004ec809e07dba802a008f973f00002882c863ce58001e080269b016eb48014080026b080035500ad15003419b54c00320800665005518805a5ff60c00040ed18c004802d1a4005a57a3c80036097347700000c801823d42c0308558434018a,
  0x5f790000808002d708d700806c075a58001230badc026e08013ed0064c881440802221002d60815c275898037a13dd7c002a080628d012da0806a08001f3055e2480200cf8d400120d2758003c157f70002a0804e4f0015dc80160800b570014d0806c080120d007428802a080006d02336480900813c91002b44801a034a90000a01ba2c00721d7f780018080051102c238805a080a1a50002648098080018d3db0c4806c080518900227c8006080097103e6008010080031d1f49a0815e02b004012c08004430034348022083de710005888024080562f00e640800e492ea4004c81d46403d83e4bf4010801f1640198b360dc00b40800653006c84803e08003c7006268804808250370001588036c0d5ac0072081c637000088800c64cc400018b6da1000160815fa30001a4808408023a70044c48008609d84001e080013304123080160801675004d648096,
  0x834b370007a882740a284000fc08042cb000618800208001a300c64c802804ce6c000208029bf002a7080420ecedc0084042a640240056b84028e29b568004201cd8c000608016cf00998880b8080662900064880186153d80012255ef400983dab0c002e0800827002fb8800608013eb0af50c80062526f0008a31b62400200434a4003c1af324001202bea000040800287012978804208011052fad44803cccbd24004823742c017608039bb010a20814e081910b00024c800208086c500a3c0807208244930006ec805e14e86005660804f910045ec8034080033712354c8008080010f0800373075225001c080075501929c80020800c61019460809a2dca740044080215f008cfc804c02c61c00180803b5900339c8080994bd4004e08016af004c0080362a022c0016080821f0001c88024080047f4eeee080800803a13000620801e01f04c006a,
  0x3fc48004e080032b0c4914802630f2b001ce1b80b4028040a484009008089fb0011f4826008020a100072481c0ad9d3c004a0b944000360801979003d64801ec00d8800780794f800100667080018c3c888003c08002e3a33e6080021654f400ee08003cb008580805c2370f800120e272c00160803d9d00e718800208003f50104bc804c1182b400cc0a32b1900000c810a0800829001cf080640c9c18005017d118011857a8d8007a09e068900001480120c3e8000400800f174c2f00801408048a100348881fc080001f105ae0801220f49c00327b9e480010080025729eba880122b90d400845686a402ee0814c750007508018080721100150080480676b00032080cb990009c4805a621d58003a02d20400860820759001058800c080246b0534408088080029500c7b0803608001fd022be48050c49f24007e,
  0x800ac1001f2481a409a45400600801cb7000d548030081251d001f6c806c080f40d00017c808284f3f00014080df5b005578805808e584100001880060839ef50004d4801205c2c800440238c000ca0802a9d027054802406ac8c00020804613015860801c01e58800b40829d7700054085ba4919e400768d4fe002f630910c001c087f4b9000024800c0803d7503bf4c805c130924004802d634005471ba44006a1ea1a0000804ccf0000c08003e5009fb8802ea2fef400200a68a400580800d2d7960bc803e0817591000f70800a082207b0003b48006571590007ec10cd4003208001eb0d0870804c1b8c58001e6516fc000c5023740006080284907fe78801e07115400b0089910900002c80280f342c0014035c9c0072033500000401cc6800a208033fd05289c800611c9e800f20813dbf0023d48046,
  0x70a0003c00805bb1001280802808181810001b0805c01bd48001c0805c87005f40806c081c180066084e8f30001bc804856e0740012a2a0c8001208003dfd0bdbc8062023600007e0809373000be480040b325c001e08086750027c080480f40b00030080a8c70002708078028da0009008005a71cecc0800608001fd08003fd0092c5002a0d9da00026,
]

theorem S0 : RSFrame.seg 52065425000000 52065425997572 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400410410100151540514011154511404415410514551555515555054515504011415555455555515555155510515415455055555445555455455455555555451455551554455555551451555555555555554551555555554555451455555555555555554555555555555555551555555555555555555551555555555555551555555555555555555515555555555455555555455555555555555555555555555555555555555455555555555455555555555555555555555555555555555555551555555555555555555551555555555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065424991808 0x0 D0 7616 = true := by decide +kernel

theorem F : RSFrame.finOK 52065425000000 52065426000000 52065425997572 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400410410100151540514011154511404415410514551555515555054515504011415555455555515555155510515415455055555445555455455455555555451455551554455555551451555555555555554551555555554555451455555555555555554555555555555555551555555555555555555551555555555555551555555555555555555515555555555455555555455555555555555555555555555555555555555455555555555455555555555555555555555555555555555555551555555555555555555551555555555555555555555555555555455555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065425 * 1000000 ≤ n → n < 52065426 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065425000000 52065424991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065425 <= b) (hhi : b < 52065426) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065425 52065426 RSData.cov b hb hlo hhi
