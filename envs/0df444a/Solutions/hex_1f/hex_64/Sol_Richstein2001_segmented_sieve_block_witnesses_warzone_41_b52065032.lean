-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_41_b52065032
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:16:17.076483+00:00
-- url     : https://prove2.me/submissions/f411f769-8322-460e-80ec-db4efaac95fc

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065032. Every even n in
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
  0x802fdd03e67c801a3dedc0002a0805cd70010348030080a3f100053c801c01d4cc00420800cf70124b08042080080f00c42c803c0867b710001a480180800515166464806c0800815002e7480ce080183b00fbb080880800b51001f20809008003fd2d2a00811437a6280006080b9b700792c802c0822d090003f4800a0400200104080028d08003b300c579007e08003970d8d4c800a076728009609d224006c09450f300000c80ec079dcc04900a308c008008f2b40078169fcc001607ea50003e0800a310acb74804608091bd010ff88024037e6000c0bdee20001a2dc57400d8042d6400185a1594000a0816705002688809c08025b100150080d215063c0080268c4c0046080c803003990800c080013d00c6d8800615b454004a08001e7026d2880062c0a4c008e08212270009f0800808003a1008a2080640805c470016f8804414b030002e02004c161e,
  0x363f58001219e5440124263694000803d274001608003730cfa80800c080675b000768801e38a8340024080631700600c803c02eca4004a082afa900006881541183500042a56924001a160e080030083ce4b00024881aa0804897021404807e14186801da0801d9900426483ae08a29d3000028804001b678000613653c01026b7258000608055d902b4dc803603f3f00018080016f017280801208000711541f480141f5a0400460ee548000e08143c3000e448006085ec510002808070080121d00432080a201c0a4005a96646800061d24dc008a02a138004a068284022c08003fb0468b48036bfd5d0007a0800c9500265480100800fa109a2cc804a08082df002df880ea024e540006082f1eb00005880307186b8023a5c144c0138233bfc012a08199f30003f0815e0821e9300047c806c08000a301e26c8004,
  0x8001d30d7bb0828a0815515001744801e04a000001655968c002a080009d121680800208007db02da54801c02652c005007f6c400661abe080004034d7000060c2db4002c01a9240072080183502615880580826a9b00016882600ac1c800d6080421f009ffc804e080018501e69080200800443059b7080a6590e8c0066b1712800d20802e0702fcc480e00c6f27700000481c010cbcc01505c2f5c003c08000e3026514800e2b816000060b588c004c0d3fbc0038080055102452c800c0812db7002d7c803a08001b7080057700bf410002080e791000f0480062999500118080715100288081f83bebf001aa0258fc001e0800269031500800c0252d800680b1fb59000008803c0807b2b003fe080540800cb3014d28805a0801871001cf481420807ba90003c081083f2bb001528b6a740060c0fe8400d808645f70001c4807e04e020003c,
  0x80690b0009a0800640816c007c01eef400fe1dd86000280368100056910fe4006a08008591fc050803c80e038000608007bb1f6404805c1dd8bc003a20b020003208199bb00008c81620801d69050a8882ec08009710064e082d2539dd402620800db7006f7880061173e4001420d2e40034028494002a0800c8900f85880121edefc0012080027739d500800215c4dc00c011d7c4001202c3d800644c3950002a079014006c19db4400120800a39005640800810000612417508048080011b2171e0801e080024b03befc8070080263f00504c801a0813711001d50800cc8b92800160800ac101a514809e1f8dd0064e6590bc001c080a22f0054fc802ab16bb800d208002dd059994804a0806ebd0003d0801008005b3230f108030080058fb76090801a071b34002e1c64a000a40804ccd008bb88040d4ee480024,
  0x8134050007f8800208025070053b4803a080001308000711bfe410002053a4400160907cab000030800608212cf0002948032086ee270000a0801e084840d000154807208016f728240080d0089e200098097b70004c14b06800020bbfc4000608012790060988054152c60000608006fd0309d4806606a0b8001c02aab0020a080491f00074483e60800a9300619083100800b7b4f95f0800c0803f7d000e58801e0800ce50d653c80120609a80008306e480046100045501d7cc803c0a08fc01b208052150006a0801208004eb00b5dc802808089b90027548002a3f25800220800aa900dcbc800202fda0000a080023b098f1c800208002b30163d88006083032f0000a4802408009fd00aed480f608006df003db8810202a4e400fc15b60c02380a9d70f00000c806608004b100519080c80bc200019c081762f0000d8802a034b2401ee0807ef1008b488004b5c17000303ef2b00008,
  0x23776800600801a0313f3c88014642a4000125c656402620b6f88003c08016db04fda0800c0801f0f004c38801eb44a04004e02bd7000a2080009501875c806208039cd010138802449fee0001e01ef7c004041df6c003e06d07800d62de3f40074085785300004c810008038c9024cfc809e0807295000cb882c839a96801b2081aff50014fc8132080001f1ff540817a08124b5002f2480d608003c70800493005d6100080815ffb002d508022043b9c002c080f0e90009dc802808007130b0d84805a08004cf1167908090080045d01d490800c08021c1005cb8801a080031d06953c8076632c880002080b5ff000ab4801c08001cf080042d007e9d00b4080102103b724805c09e339b00001480ae02092000780803cf7000830801022e93000360839c40054121d7c002c2a2adc027c03e91400c4489a4403b40800c7304cc2c826008004c7be222480701eeb2c0012,
  0x8019fd0034e880cc082cf5d000100805e0806b2700212483bc08014e301613c8514080215f0117b4802a2674b0000808003a113124080046bb848006e25586c00820801d210060d8802607259c00760803995028920800c087f78f0000788012072bac003c59cfc4000e080046307e8f08042c05024000608016970070408012c013940052486678003c5cec800024080006b039dc8800899dc28000608cc7cf00005c801e080d84d00196080e40197c8006a0801fe100129c803c0801d9f01edbc80860803455029b4082f40803d9d018d88812c08023f900f58080a208085fd002abc82c408001c19d9b64804201f33000300801acf00de108016080c0b500207c807204d4c0002a0800d6961deec804a0740c80028080eb63006cd8809c08001f31f1df0805a03b6640066460590003c0b14080012100006113d634803c0800151023fdc8036080046900beb080080801f75007dc0804c,
  0x81ae27001a6c82aa08001d300cc008018a46130007e54dbe400140800e2702a5148030078d6401f2d15718002a034244004802f68c00220420c00006019ac4008a0800a930195608020080164501b560801c081f2950003a88008081110b000578801c08002cf01c0e08168833490019e032874001402d77c004c06d17c0002080163d0502d0801806caa000286d2f300036080037100720c801823bc44004408000c1089cec807c5ac66c036089c25c01ee02865801240802225072c30806208005fb276de480b2080620900043880e0087ba8000a08005e705361c80060810a41000258803c08405a70000f0800c08183110000a8802008029f305ea48807e1f69540030311284003c0c78c4000a1179f000140806251016708801e080c997003fbc804c1d154c0074080016f075f44808e080c8b700201080320c73c71000004802a,
  0x80048b01b89484a60808a5b0013d0816018c45002d208024af0009dc8016080a913001440801208002390066cc803c0800dc900e8a4800c3f79a400144cab64007e0800a7f6bf738801c7ce15000183b2f80000669411c0032668a70000c0800dbd0036888016080083303bab480080814d310019b4802a0605f8001c08000ad10a310802c03d148001e08000d3b6782480ee08292b50000c083e00806e3b00b30080c616201c0178501954026408022030344f480720800a97125388804408004cf9d0b10800c1dcf9800240802c0f005870803408a8280006080355101ba5c800e15ce60003c08014212a1e28803008018b9001a688066081f4ad0000ac80609c6ab400400802d1d000f9c8132080015b055d58803c0806a910002a0803601d00400da080730300028080360da02c001008b395300003c802608021c70bf8b880a208000470547cc8118081d3dd00021c82480826fd10007b480a8,
  0x4d660001e081d9f500106c814207ef600410080006758784080f00800ad9034be0802408048f70003e880160812a99000a2c80260d2fa000700801fb502d240802a080357100848480ba080771b001068800c08006d9021c608044046208001c08059890004e0803c081fadd0001f8800e0805bd5002cbc802a0829ad30005088006080621d00436c8028080075701a9dc801e2b8ae0004e5bee1c000604b1c80060dabc68001402aad0047e08000c50a3674809e0841e730000e8848a08008715058fc807208005ad8055608026080007108c67480660800b5100299880240804643003980801e0800e9b002a1c8012021fa00024bb629800121450cc004e9a8f080034080fc970023d0803c106fc800146c5950000c080166902cb18801002b3680012080933b0007ec80600800f4356b19480861c93180048080686b0014c88030080033d08006fb006849005e08001194606d48024081c26d00051c812c,
  0x806b8700782c8024085f3c0102080599f000970809c044e480046080017f0fe274800c044ebc00020800e1d001490804206812c001003510c001a070eb8003a0248dc003c0800a976a8b048020b0208400acb1b544001e290d48000c080008308001cf01e60100120804339000ad48030080824500030c801801f794001e0807a57007830801e41a7d4004402a574003a067db801260be95c05b8080568300df7481ce08153fd003480801e080006d031254802c4871d400281b7494000e605780004208003c72da03480220215280014080006d08000c70251f1003c08000c546623880ea01bab4006c18a72c000a080127d02947880325a03d400167f08d800020801c81000b84800601f478002208001b108002410083dd0018080013308003fb0280d5003ca67904001a0e27c8000430fe100092080079fbc36cc809a114eb8020c,
  0x815a69000f4482a06bf6d40052080919d007128822208008a50060fc80200286cc0030034da40010080357700ba0c8006080452b03cac8805a080be0900369c80300803167011c3480b60808015000848800c0801f49001d30801208006f101b56c80363dd2c0000685a0fc00ea08d2e00460053b20000808000bf068a50800a026c3400062261100066596b2c003c08000b5080014b0d9b8500fc080017f08002ef02f7e5001403ae7401ea07b618004e58ec9c022a0bbe280006c556840016082bbe50002708048080d7a1006000804e08003370143dc800c1a8e2400062349c00026224cbc003604091800841a55800006080258d00710c8064080018502493c80140c03dc0070080048b013c14805008007f73612d4805a0802239003c708030051310068a112f7c00060e39900036080326303932c807606e9b8008a081ceb90008348044,
  0x18d6a4005008012bf176674802a01e718003608018c10da47480060274300042120a34007008004a923b1ac802a03a248001a083594b0003d4802208054e90086408032080f41300016c803008088d30100648096172fd000820801ec104461c81561270e0003613c8b4003e47790800a2685e2c0166080050906d99880680201280030080671f002f18807e1adc5c002e080025f90cde0820c08309801180d9cc801ee0823f990001c4800a081480f001728801ebd93fc000c080025100620480140809caf0006dc8028c8ff3400601131cc000e080019979354080185da9f000180801ba70045e0801602447400e0230c5c015a8583c003ce961cdc0016080019902d078801408005d11d8fd08018082eb050000e0805421fb080004080006113cf50804e2cd684003608001d306e718801208000e5019a7c8030081da670013748044,
  0x4bb7c002608001a300e558804808055790067e8803608135b30005e48046079ec0006008021e5001e00807808005cf8eadf080f0081dfd10000f082de08000bf08003d10174ad00220807c37006930803677376c0488292a9c003c0db2fc000c10c2440024080298300355c802a0883bf9000058807607e5f400080800239007f548138080014b2080b48052080323500d1e8801e08079a300b0dc80200336340010083c96700021c800c08012292d492c80242dc4ec003c080016f079944802a32cc100020080b37d003350800c0806c5f014a58810c08015110794408122251a1c006c08000c708001010b8dbd007c076f44002c41b09400280808f2d00156c80c078db9c02e22bcbc00060026b8000260808f1500088c801c061f4405b8080f121001efc80260813f99002840801e08528f100002c8048080142106d72480181bfb14003c28decc001005a66c00920800ae7008f988016,
  0x214e80034040dd000180816abd000180804450b5280034ae8d9000721ca10c0146087888f000020800a08003972a968480445d9604011e87d878023001d0a80040019998003221dcb4003a080024b08002770357f100cc0803367021828808c08024f5091a2080100800511c06840800c0801163002958808008059f30102e8808a8e355c005408d17e300001c803005b784005e08002f9296af080380800b5100a0a0814208051cb00051c8056c47f3001da1eac4c008804f20c000608004fd31f4a0800e081eadb000a2480780800e27095e64801078126c00420801e4d01a13080540801a23069c48808c08091610001f084684b80e0004c51f948001811a9a8000c01b9c0000e080064d01121c801802332c00ca0ae960001a0801ae300134c80223f4f38012c080002908006f707b5d100081686800006286ec4006a0800b47002fa08006,
  0x36bac02c40800c5f04125c800208d30210000208022059b740042a91ec800060802a8906c084801808003ad0267fc800e59fbc0000a30476400322cc9a8007e0802b3f00a5f480dc280a04015e080582b003bf8806a08000c708004ff015e6500120bb32000925425dc002e080adf90010e080c80d56b000de0804e350011fc836408011a1014ba4805c08000c7080013d3a70854118085e23d00009c80060288a8005a0204e400020800de7002c6080ae0872f3500014c800608006234b61a8801804347800288cf238001497a990009a08010e701dbbc80b608ad2a3000050803a28a5a4010408030e50066ec815603b58800460802c77007fbc803003092400540800abd0043a48012080004903ca5080360800277080037300a855003c08005d10800823002845001808002f900621c80140e145400a2080001308000970d70f103b8080038b0080a080f20bd0340172020e08004a080063d0045ac8096,
  0x80058f06e2ec80542808e40038080215f10ae9c801208155030003d08016b9f03400961800007303f4880145fd8f000d060cf9000c00800eed39f09080bc080586f0302088030291b48001c080079d012e40800c08000e508de2880f2080062b00426481fc080020b0201fc80ae081ed19000270845c0f09d80066582c84016e0288f00002080008901f8c480b802cd5400320800b2d03c26880122794640012080052f0055f0805408000950869c880060648d400640edbac000c08340c90003cc80800517ac0012081afdd000308802a20c2cc001870903c00240800e6b0014b4800c023864000608007eb00f598806a093b3d700000c8026080443b027b088222080585b0013cc80461af868000c08027c108fac080140802429037348800c080081506ee00802408387f100009880407c51f801d60804eb3023aec80d208002e799d0a8809c080005908000fb152991003404954800ae,
  0x8013450ac05080140803d19009fb880b41a0d20018613d6a4000c08000ad017d2c80ca0811a3b0022688134080033b02134080b2080017f09204c8048080011508002ab02ff95004414d47c0052080007f08001bb024ea1002c468478002808016330075788080421e2800580831e9700025880321b9c5c001e0800e27478808803401ecc000740637e80042087440700002c802e08036b9066738815c080006d8db04080f008392cf000060800e080354104fb1c802a080ade7000290823e0815a570020ac813804610400080813115000134807e08003710085a880b206879c00020327b00006021c64003630fe38001c08002235398e08008628a90005808000434972e08056b66ac402400800151020d64807c1486bc01160197500046080089f00f864803e080021d0ad168805828a9b80062081f29b00058c806c3a9654014a0801697001f4880b40808af500c2808054b991e80016,
  0x8004c703b814800c13992c008c08000490c077c8012080016700f8508012080f0d300503c800a856038000e3148fc005a0b0c2f900000880300f0008022e102d040058080099b0cd32c853608001334331f08048081c2770004a0809408172490026288020055d68004201e9ec0016962fb8006608004190069cc805a5833f8007e0863a0700003c8020beadbc001e0fa93000160510e4000e01ca0800340800377243060802008017cb02c320801006f780000c0800dc90135d8809e080302900223c8010080151136303c802c4637d401b014047400ac06519c0020032efc002e4bee20000c082fe15000798808475bdc0001e0b16cc000e07a728002a081019f00376480a2387af0003a08000e9080016f036bdd00a408000fb12324482a40804c6100648c804401bf040004426c84003808019490031e480f40fd95c00ba,
  0x1ad48000e036d0c001602b0200048390ff001dc019f88000c0854800040080510d008100803808107f9000730802a087e80900003480307bdcfc000a08254b1000168807808008dd0237a8857c08146a100246080d261c0bc0006080002f62f7f0801e080393d003444800e0806305000518801005a708004a080875b000c34802408208cf0015a480a208025ab0047d8801208dd24001e0964d530000288070080010111e4b880449fbb900018088a0590000208024b7ad6800340800c73250c5080081104e00016414d2c0146080371b00621880460b03340002085c8c10000c88022d0185c0006080015d08001b103a45900200802ccf006e388012080033700c4cc80dc0801d750cc7a48020059cd4017e08025730adfd085a037761000ba0801849001af48008080093500574c803c08001e70e904480de0800841018808801c7fc440002c0805f270119f8801008070570041e88072,
  0x946af8007c0801a87004d408300080021d08002870198c101c408007ed004b38804e01e85c003625ac90005a080052701b0ec819001e594019e08007510137a0800e0802a83002b9c802a0800dc9005ed08042080025703f6c4806651caa0010008015c10049e08056120ff40030080064904bc7c80420803707000d90800408009d90054188044063740000c08084af00026880664efb440010080017506b724800e2a17e000280ba93000aeb5707c013808004b103dd4c802a0801d351aba1080201c0c90009a0805d13005ff4800e0455200076080006dd789bc85a208005c90048b0818408008f50026e880260397dc0042080340f0163a880240800265049610805a08008290418ac801235e8f800480801b6b017188801e5a3ee400160800c41728400800c0802a1d000678803c08006cd159f30800e080344500268c8018083b2f30004cc80700eb5fc0024080128f042b1c806c1fddb4007e,
  0x8003b904f744802e0800b51301080806808027ef080a10800a0800a85038a84804e0800017627000800c08013d9051ac8802408002514eb760801805cd90003c081dcf30002e88008080007108000c78c7969000a08008ad0536c480260808981001738800c082c4970001908022080013d028f74800e03eff0000a0802b9700d77c800e986fe0004c0801003349a58803c080ece90010b0800e0800c610022cc80241647f400401430640026080b6e1000460801c01f758007405cd8000d87d78f0018a0801a51027b7c8242902a88021403e2500012744c9c003c0802f6f04f7648024080089f1a0034838a080019900b5c88014082966f000b50807e082ec400182691a4001c080136700b994804408001eb0bfb6c80300805219017f448004080a3ff00c50480b00800685004f3480220816811000a38802a6f123c007208009f502f040800203028c002a063ed8009cbcdf7000180800bcb0106008024,
  0x9b3ac001408ae84b000064801c8fba94005c08020c5063b8c80480804289022f0480700800fa700135c803008028ed015024804208525bb000048800c080259d0a0c80803e0801b23006e2c80120396200016093b9a900000c8030080050b44307c801203d47000b40800199080025f00dba9000e080360700487c812a08a77cd000078821c080004708003a104e2a142b4d86028025e54232c00460d6b90000c080006702e7e8800c08000d32294408008084464b000050803a080009d11e3448036061ef00066080015d03d764806c0744e4001e08008f9363930802002d470001e03c5fc002208009a91869f0803822acc00030083271f00092080ba08008510b81fc80ca35fa48004808061c9006af880380202b802f408534e3000070800a080006706971484f238d768002a0fdf8c00f2c50cc000120963b7300002c801008072d700ba9c809208000bf08001750523d9006008006f700444880b8080040f0175088026,
  0x1e084001a7ac428004008004b1004c38803008000b308002c5017ef9001e080014b09b0dc800c08007f70021e4800cc11c3400180804c7f000dec801e0800137217e90805408000b508000fb7b9529001408011270013a0802808ac289000030804210611c003e080177702341080fa081d473000f3c80c6872e5003ce080264b00a8c482d008032cf007e4c80820802d07000630809c08010910052388002080078b0024a48004080031d07a994801408531250000bc801008007090092f4802a08000bf050970801a080a9d9005314800408001a50dcaf4802a153c60006808049e7000ef08004033378003008002ef0317b88054080010f131e8080180800a970af1d080020800029080003b8146250004051714000e154af8008408110b1000320804e08000970c44a4804c08000491c3614806c08005290e8524803e10e818032a080269f002384858208010bb006140804006c9c0002009a880002238cba400420808bf7000d98804408033670004f08016,
  0x8013570eed6c805805a384000e08008a500cd90804c08001f7018df8803c0800f670088e0800c08006a30ced7880b4089be0001e94dcc4002a149070005a10c71c0078080fb47000c24806008012b303aaac85d208002b30800779006299013013fa28003010fdb8008a7fb26400029f0af000780800c6d0016c0807008008f5062ee080180800cb900fe70800e08094e700470c803005cd8c005e04e8e8001a08007270cbf84801808016af0b22c4801208000e3417f70801c02b1880066080260b00ae3c8080067c640018085f7fb00005c80b40b0764003002cb0c0028080008906c81c8006081ba1900064880140bf17000648ed05801b822fa080360021cb8015008878f500008881e608038570021f4804008225eb000bac809008004270067ec800202cc480004080008904cce08002c0fb5c004e06c140006608000fb017e94807c084123100039c8030,
  0x80003d85702880480802f81011c28800c08001c10cedf0805642584c00580cfb64000c0801b4101002c80440808e15000de4823208011a704b4b080c00a53f000bc09a1c803240802c170221b08040080002f1d59508032080144d04198c8016080199320d3c0807808006f16bd8708020201cb000e8080a993000e4080361a8be40048634f5c002c0816b8300047c806408024190b664c80960800c91005a18800608050d50052448002080207d001058801283557c0022080001d19ff80809c0a264800080aebcef00000880600801835000ec8804c080014b080017f0d3c21002008020fb00076080ca080019109cccc86bc0801a2112035c803654e33800300647f800520e82fc000c0805261001014804408083ff001424803a04be10002a2295cc00140800313007cac80280805d4100192c806e0b2d55100000880102ef3c8000c080028100af5080620800949008d5c81860af7e0003c080096b001da88036,
  0x8017c901538c80cc14e0dc01660801bd71ba9e0800c6565980078080043f08005b3004ed9001a30081407c0080c31300060c8002080007f030d60801008005993cbb80800e08085b700025c8010091d3400140807897001c0c800402f30400600355d4002a080017b00ba0080fc458088009c080009517a930802040dbf0002408007570fbdc8800612764c007c8c268c001e0237d8002c061c30003c6e102800301ca40801246b5d1000c60801979000dd481ee08141f50000b882100800ed10060c8807863d52803280801afb0960788008080e545000818800c080009d206a20801c0805d950012788024080123701afa0801801aaf000780855c4f0003008020080065b0759408022080025908003df0070d50006151710000208020e70043b48076080157d232f80803e080662900023c81785e8564003e2a37a8014427a3f000f609e62db000014801e083ff8b0001188028,
  0x57b6b00322824afc006e0801697000e90801e08d622300002c800a0800043252e4080e6cd09fc003c080020b007a74808412b55401a40804c0102eb14809c08002d707736c800c032aa4002837eb1c0014081538f0000ac80120a67c00004080095fdb17b8805a116184006c08003b921b724804408000e908001c103c76d00c6080011b08001670153c9003608004a90d12fc8030089b0c000cb4a97c003a26d54000300804465007ce0800608031030018fc806284b3b000160800f47002c0480780800f0b07c26c81621c2150022a08000b50800251101bb504240801619039084800608004a90971b8800c7e27f0004808000ad155a60802008057a1002fe080d808dc975000050800a6926ac0044080191b00c884802e0805beb00d938809c0800067080025704bb410044ce49f8000408022b70009f0800c0800b51586b4880620b42a400ac08000970800185071fc500742b86bc002a58c240001208030bf00422c806c,
  0x81c08b00016c8006164470002a099f9e10000148016265ad00050664b10003a0a7634001415555400360801247160838816e0f8e9400ea08003a102c64884c203266c023208002ab080035f01599100080803599026d80803467a5c8003c01a8200006080480b0022ec804a290300005e080004f080010f1ec84d004808018d101181480860a37a6900000880583500580024c6a710003207575400349dda3c003009df6ab00000c800c2fad8c004408192010008b48016a30db800620800c07011a5c805a080015b163f4081c2083334f00005c800601dc30007208012b502c66c804008029ed003924808a08001c1008c2880aec7245c00ae081248700018083c203486400660a209ab000010801004053000cc15a72800245e23300006ce376c000e136268002408917e7000040804c08027ef001158804adadaac000a0800a314fae808128,
  0x80011904080c849809b628900000c8048090aec0002722c08004239b7ec0016435558003c0800d130c1c50805c08052c3004c78802a180554001c131664004e1466d0000e080080f04affc801202ccb00010104250006086fc1000261ff744006408004070555fc801408124450002a480240f96c400541062a4000c0be2dc006469e21400140dd3d4002e0810127000780801e080079dc0231c80863157a8002408002dd01991080300802867005210805408069bb00488880301d0fd8009405bf20003e79c87c00fc1c106c0510088bdc3000044828e086c30002e0800329041a9c80a2080015d03c4b0800c406e48007808002dd0181f88042080276b005a24801e0815f3d000858800c0801cf30ab450801808003ad009c00802408004930e93b8802a403fa4003e080277300b48880463cdc74001207cfc8006e,
  0x80c133002b6c800c3af3f4003a08061550259c8801e08009fd277b24807a0a6f18007801f56800340801c99003b70807a0802cdb00dec4809a0803f3b00277880020800fad139994801c0800fb500492c80180836a0f0000cc802a26311800ae080010102073c805008018d70011fc809a7a3c88004802ecc8001808000250c12a8800208dab1b000064802a0802f0906c5e0801001ae80006002e740004a080481d0010fc8010065d3c003608002d7080038f00d32101d60804d5902016480a20800a9f00217080a201be3c05b608014d522e000800e1a90bc00220800a490016e0805a2be48c006608084f1007c20803808078fb00145080549ff2a80036c9b5c4000c142bac004008120d300011480420800527004380806e08000c507c39480b208044ad000fc0811a08000a726415c800c08004ff131034801a7a1040001e5d6464005a08014cb13ca50802403b3d800d808132050002a8826e,
  0x41320005a3c1f5400a002bd7c00d20801021166278804a080035903f02c8060080158f08af3480a21182b0017e05e10401f409823c003a01d148008a625674001208003d1014ca0800208022750169f4803410a40c01461f1e28002a0812e2f0022c4805e0800dc961d08882ba0587440070080143300c23480800800133029f3c8028084743d0002c4804408030ef00fe7480a80426ec0048082402f000bcc801e08000bf08001513388d1000a0801a7d20e7ac805408002950df4ac80060a69c800120809bdd00108c800608017ff0316088024080030108005db006db100687f5f40007808000e908001072e0e1100a6081fc0300030c800c2ef3bc003c081679300237c803008db6e300003c802cbb8e6c0150080b70500094c80361d6c50004c08004432051e8804e61e774002c08034d3002a8c8276080281b02aea8829e01fdac027e061a8000340805aa9017e38800c080019108b200800e,
  0x80031306b4e0800a2b616400ea739ff8000e0dd8640034781d4c00180800cf13dcfbc808a080071f93a6b08116080d8ad0043e482b008044bf04965c804208009233d1820804a081ad310009f480340b20d4001e08013270018d881ec0dd91000f24b2dac001808000bf02f17c80a00800d8535538c800e080103f002560800a0801733001efc806208eabe700002880c60801459001724800624e3b0008230813c00ea080047f00c6a88068082b793000068800c11f230004c080079f2230f880202305b8001c080cd670001e08438080ba65000a50824608015430361d481ce08034690171a8801a06020c0016086ad170001c880201b43e800100800ad900acf8802c0804a6b0006d0801202cfbc006610000290d0cc080220619ec008c080762100208c802e122aa80144080bedb002100802c080006508000831b0129001e080a10b0003c4801e08f4e8500001080240800e2f0011188054c8ecc00030,
  0x194d24060ea5afe800a804c97800160804a57001524804208024d70ec7a8800e4bcf04002407bbcc00820620400024080010d0bff888024708e10000808016e10072a0800a080dca90004148018093a76100000c802022708c0004071784002a08001f3108240803608151330001ec805a0469200006033cfc00621052f000f006eb3000541dc0d8009c0800c9520f450802a0229fc008e2423a000de080016702c46c808a37065003d20f3084006c080087101a0c4802abb8f000030046da0000208045bb006f0480660801607000b508010022f5003023f995c005e034ef000c0088f5190000908024080023b00c6488014023f0000540806839001448801c595da0000808429130000508030080b9150002f0802a0411f400660801433001f3080a2084c3130000a480c608037f30016408010039ea00020,
  0x8008f901b0a880540800527005e508128169180028e080230b0466dc80180800355006674835e0480a800180800097023838800e0aed04002e080f359000cf080140a78880028158d7800300876195000048802008021e9000db880420baf040004080092b002fc4801203a2d80074082757d0000e080c4080df550001f8805002387800880800b3f356bc8800808045490006c8800408007bb005c10806209eef5f000014812408007eb003a7482b80802c090a56b484022251b0006224f1dc008a08011ef09cbf8800c080089f0087208016b42934005a0804b25022080801414f5880076080076d00204c8062a9e6380016080e417000bc480260800053109a50803c093248d00002880540bcc3000360fd45400528c46000020080cdc1008e40801c04ec780044cc7d00001008001c10b8b608018080023b018090808c0726b800d8324a78023a0839bb70000448058,
  0x8433c100003c80783959f400302586e4025402bc1c001e0f98c0002404d1980012707d7402e60800089080075702d5290044259e80002e66bcac009c08015d702f01c800c08000c5030384800240613000725c39440040c8655c000208375610000588004080664d005ca080200802dc5004420806431d41800140801f7513c8b0801601ec3c003e08000e3089258810814835800880800a130031c8815008001cf010d88800c3f2e50014c0800ad934a6c8803c0803c5b0104e0810201c684010e01b880035ab47184001608008713f7fe0801421ce48002e0800025080003d131185005a6e4798007a080166f000a3c80360801d090c4a48802e04b7bc001e35a5700036176874001a08001190262f0804008010f310fcb0802408024df00cbe881e202aa0c004808015110014ec804c081a1cd0000b4804808005f37ce5c4803c0800af3029c7c804e,
  0x80c487007f6080180801fe702bdb0802808001f70239a0804808108ad000210801a08001070634ac8046080137b014eb0802a08001f302c85c80500917cc0006080e2fd002a1080487d0140001c0bb218000ea269ac00c043bd8400040800b2d01517480c2311b6000dc0800f530682c8802a08233d5000084801a0801529000be0801c0818e830002e8805008002414685f881c80801b05016ca8836608098cf000d6c816e080008b02f7b081bc03d58800365e3dcc0016100004fba3d80803008057890016208002034abc00c0080016101495c8016080014b00d95080304ffd7000500801cb500c610808412e97800100800581c63888806e081e199000104804009e0fc700000c80061bf8a000fc6b7ca8004e0800443006b1c80120805f7b01e4c8801801a9580030085e89b000258806e08002410089bc802201db6800240edb70007231fecc00d28e489801da080637d00048c80c0,
  0x80c575002cd8800a08005290581c4804e08033ad00c2b8803e080384b061ef4801e08015cd06cd90804e34cdcc0046080062b062418803e0cf7c4018008026c90025b480720801945000b4880040800b9301c4408006c9888c005c08044db0005b4807808178df00051480347e6b4c00026056e0016e0800599035174830c020a4402a05b7bb4001c0808d79008b74802a258f60001409ea58000a4b1df4002a08bd7cf000090805408058a9000918805608013f317fe4c805e0804d1b000540803c04a0e800480807efb0017e880080801e2f028588800c07a710007c0672180030077f28002a080222b000b6480a43266b4002208017cb002dd8801e08005d500f4bc80385a353c00cc08003f100e32c80060801615000dd8802408000a708000c1588141002e0803cdd00594c833c0800d2d01cecc80f60801f0d001500824c080097701144880c0080240b000798801801ad48002a839c1c0062,
  0x802a7301082480024d8660003a08002cf146f7c800c3142bc000c080275306db248006080f06b0004b0803008003f5816cf08048384b40008ac90024004a08015051517c8800c08001a508001b70aec81000a0384fc005045965c002e08000e908001f7020df1004a08001af02a9bc800ac4681800f882ec88031808003d7003988840e567254014a0800c2f004fa8805802b458003605c91c0006170070001808004ff00a56080600802a5500852080120809b270002348020503b9c005a3ed7a80046067ee40054081a1d1001674800e059608003c157300002801dc70002a080353b002f9480c00803145019f4480060806e9f00d170801e2bbfcc0002084d5cf000050802805b2c0004e0813f9900015c8048080006108003730591b500b4a7475c034808f580d00003c800c080077900258c80c8080002b0ef0bc82da0800bdd242dc080200801597000f80800609cc171000014801e,
  0x8008db752f488040080006702e398802a0801b2306abe4801808058b5000c9c803c08b44c009608003355389b08050082307b00025080580986400074080033d162e18829808a7c4b000018804e08001a5057abc808a080085d069f4880021e959c002a0802ec3000ee0804808001a3080027700c4d1003c0802419019c88802208001f300d5b480200816ab900017c800a080071f04998080d20801597057864810e080085f02e2c083f202132c005a0800059033478800a081fd4b0000b480144ca194001608006cd0036c08006153bc400140803d9705829480520801105001f688002080042502428c80e246bf60000608045d9049b54802c0804453022b4c80220cf138007a3c309402e0080024b010c5c8020080079d004b94809c267efc000c080006505c1d4801211c870003608003f5043b4c80160808f530002e8803c08000290800115056a0101b808002693b19d08414220f2800b8080a0fd000228801a0817cb700013480067b0178006a,
  0x6f627c002022ef34004e080011905e258802a02b174003a080017f04a4f080b415469801a60804b1300922c80120d34d8005408059d10006b0801e1ad9dc002a269540004c089236b0000788020048bf800523703bc010808013190084b4809c080621d0003b480b008ce53700001483ea0800089080010f428ea9000a081832f000354803c0805dc70193ec80060800151029cd0800c0eb93800fc083a00d000060802408095b90001c8802c080017508002ef01ca8100060804ad500ad54804c33ba54004a0867c8d0001a8800408005b30057c080e6080661d000dcc80a807f1fc02e6080fa21001b188134082719f000190803c0802a4f0183f880402c641800062367840008080139109a1548064081c1b3000084801a2e01e000300800d0100c28084da0c5b6f50000048028080d1030001d4805a08002dd11d3d880182ff6580002082a8fb00008c800a08054b3001680802a080109d01da3c804205fbf80038,
  0x80483d000330804e094e0d900000c803e164a98001808000d3a583388054080297501cc4082920800283cd4a2483321366d8026807414800ba0800f591266b4802c080b9d100640c807e08000d30357a080580954f000900802e85002d90800604f3ec00200800fa300e95c803a081088b000570805608a4bbd00002c8004080f5510002c4800e08013930281c08024030538002404a5f0004e08011f500187c826e1178b800441adfd0000a66c33c00080802c590013248142021ac8004202bca4004208000e908ce8080140800c41002e588076557fac0042080de97001458801a05ddfc0094032cf4003808008270054d4823e777de000de06f4a400a408012230c643480f427da7c018608057a10009a880020f3eec000aa039500024080191b09562880ae0802e3f03150c800e08000ef6386f0801e5316c4002a08121b700014080780801dc505a91080ee,
  0x80048101ca20813e08004bd004054823e057a380200082bb2b0001d8802408014711ca020800a32328c007808001c142390c802a080ad650007c88104056980002e0b8e24001e08003c7008e9880380d7888006a080005308004cf096295010e08020ed008b38800e0562b4003a080139f000c1880247cabb0000c080028100ba188054080052f15fed08026beb8b400b2080031309dbc0804a0800287019a74800a26a978006e08000a723005480720a20631000008803c025160004cd5a15800540801445003ea08024084b55d0002e8818e077aac00a034745402240af42402a608002f9d09a68824a3a911c009e1d1058004608070c701df6480420801ddb0066d88002080102b08bb648058d8c75c0002080dae90025d080de080cf4d0002a4800c156bbc001047f1e40044091684000a08015050041408084089508000c0800053080011b1435e1001a0c1bf4011e,
  0x80092f008510801e0802db3033ddc803c250f54000a080019903ae4880240225600014084ff930001b8807608035d500612c8006a8960000500806dc3008c6080420848b990002e480360800083080050b02e3d1000a080035504656c80060800aed09c27080320800e9b002774805a0889780388080038b0fa8d880d8080023b00b748802c08048e50003e08064080153d0147d8800808e0813000038802e080c64f0015e48032082ae05000478805408016d30009e080a8721c30001226b294002a0800595083e788066080af43007ff4800c08437c004025ae5c0024082f9170002c48038080107b004f9c8082080e8750018d881ee08431f30000c481140800c5f102494809a08024c50725408056080434f034a4480640ba504001e08000df0494d08036080028113d46c805a891ff0008a233de4003e08005d500f52080960801c450228dc809608000b3033d2880040d6500005008004270375e0802808003fb00459080500664700228,
  0x1b18400720801ecb00dc3081f20801567011cb4801e0896b000a80a0f0000d2080a32b005f3c85fa058e080078080044300a52880580800dc914c928802a08001b7080025f02b1c500300d94c4004a080f583002d80801e0804205000a6c802808be6a30000548006958398003208007eb00388c805e080055d0b83c8802a0670ec00620804bdf00067080420a888400663e9ae0000a2c478c002a081193f0000d880300805261000ac880a80800c0b08cda8800c0801edd0275108066565cbc000608025e10023e8806008b0f800ae080bfa100611480062a84f0005008007bb03547080582548e000420800d032c2bcc8006086b9050000308018080001708005511d75a1020c144a78018c08008bd04c750808e1e7a1c000c047fac002a080032b118e78806c081741900033082582407e003e00405a00004125d48002408008294cf5f0803808001150ae2e0800c0800d8d31c4f8800c,
  0x627018055a169d8c0004080625101de44810a8d25d8001c039e100008082235b0000a080de081d5ff0012148006155698002e0d37dc0012084738f000048802602957c00280e9dcc000c08021f10c1e0c80b408004d500df74807e08012c1000fc08054080480b007578801a0805b0f00928c80520ef4c0004a08559400300800599003e5c808a03ffe8030c4cd1a00096228cec04e010f0ac000402618400121e08e800180993c5d000018806e080112d070c9480ae0802dd301276080182e46b000280800d21020fa0800608003d106173480a21581f000ae0e3d6c00120802ed300acb0800608b1c400660803d9d0160f8804403f130000a080073703ebbc8048080cfa900030c80028fa20800348833e00012080cbd70001ec804e081ef290014a080080844713000170804c4e78a800080220b8004c08000e30860d0803e,
  0x801f0d01dcb080240eb9e800729d4f1400121f0b800004a8ceb8001a08013f30029cc8036047e18006a6eaa8c004405404400049006240008141874002a0800dc9032650809c5074e8007e0802cef02446c8036084dae300007080b411f8a800cc0802627020e3080a0323f10006208014bd012f34802848860400a22846e8009c08009eb0031208114080015d0372d8800e0c2854001048e40c004208001bb2a3528817c081735f0001408306c941bc013c0800029080047f05bfa5009608f0700008080085d0094008036080654d000274813203ea5000360800d69001bd4803a419970006e08001a50d62f480be0800e2101e61880260801f1b00101c806008000df225004800a054828003802e838000408e3e0006c0883f8000645060c003c080232903489c801a0a8470002808029a704278080ea08002590246b480ba,
  0x8084650010bc811608013570552a08082080c14900171c804208065fb0003d88002053174004601b46800200801c4f0be058800a080312d0036cc800c062dfc00542fec8c00060809b6300bb688072080594d00fd7480c008002ef01de5c80540800c894b8f1c8186188d900014080183701c28880300a0261f000008801e60cddc003c08006653a1c3c806408073e7003114802623c440001c046ba800020800fd10145b4802a4e1070001c08001f30108d8802608005cf8a5b3c8042080b0cb0004188088266f88000c0800d03029280806008003593ba6c081a4083d5df000138810e1e64bc00600801b050035c480d20800f6b0023e8830002a22800260abff4002804716c000e23e6c000120812497003934808a08031210006b880120800d8d001db4800a7531500002081ba7f00008c805413707400120801fff080e0080c4549768021cc753c00312185ea40026,
  0x805beb000d1483da080904f00878880107fd98800020800fbb00985c80881821fc005c01e334003608075e5001af080360801b9100760480040801b7f0009e4800658cc5000740511d80010084cb3d000258800808001cf0e3cc88004080002b0800035bdd0b1000c0833acd0007c8804e132da4005c0804c1b00032c80820800161163ce0806e21610400280802597004a7c82060800d2d00e738802a0806d0f00851c8028080073700b6f481ac083d66d00004c8106027c60009e080004320b9048316080726700d0f881beb519b40048172b2c00045223cc000e08015cd00fe78802857865800842e3a10000c08018fd003d98800641973c00540215f4000208003fd007360809c0800943793f88800a080121d169554800808063eb00109c80fc080b387008aac812008021c7097c24807817bd9c05160851a330000508022080013904c0bc80681bca3c0054080070908009d90020d5001e3aa9480016,
  0x256ac001f808107770001f08262081495d0036cc818c34ed7400260806c6701e5d8800a0a704c001e08005cf054a08808c0802c570005c08006080824900027480100672b4002a0800185080069d00f9c1003e0faf24009408000df02058c80308f60c4005c0cfd4c000a1b5a90006259900c006c040a2c007202d250002e0ebb9c00720800d550d0d1080f847b1c004aa0800061080006723312d002e08009f54654b080681abb4000ccade86800040800443007b608060020220018806d150019802ab600004080015b0193688014084e0590002908076080c8f900533480980353440010167c1c003207bbf000100800bdd01f8f0809c0807d3b0009d8800e080894500facc800a0803e2f01e94880500800b9b0030b8804013dbf80060080029302dfd880d80801733021318801e080446f010a04806c2dd73400183bf58c003c07947c0240,
  0x129950007002b1100210080025f016290816208000bf080014b030aa50012080049316fd288084026580003814e310002e56ca54003808027170a67d480280813a57003da48008080035574a19c804c0800115011334806226d958007837f55802f8080595d017bc88288081178b0016f8801408000950875508034080025700b80880080809d610001b8807805ad480076081b8db0014f480240800b7b0058bc805403aefc0014346a2400060221a8003c0800d8d011d8080d60815ad9000aa480426c1b90004a0881d6d000034801657e4f00014080010702faf8800a0806d5d001b6c80e40cb61c00ae080050b9f7c50804208082bd0001d480020801c4b000c08803a091824009006b0dc00de02f5380056022d6c003c0806ccb002bac80180800df303af6c803c085e54300014c80100d19ac0008081505f00149c805a01c7480048170a98003c19816000f0,
  0x8001cd0f893485943d1ea400209463c4000c01aee400cc159b3c002e04287000420805afd003d2c81260803cdd003240821608006830656ac80200804061001964803a0801a23058620801e0259ec00140806ac9000224807e0803f6504e680809c01b8c8000c9e0230000c08041ef010f28801e1bf0040046068fd0004403704800ac08002a5d06a70804410ee98006408005cb0afb6080067eaefc00328c91b0000c0800761009cb8803a0800e0900f71480c215c620038e033e3400f20800a63025f6083d0080008b38c70080300800fef03f96080187fec3000200819f9d000290805e01b21c0050190d8c00660800071020788801c080952700165080140e82680028080006d08000970232c90036080a4270003cc80780800f6b06e88c807a01d398003c344110001808168530011208016100a7c003c4425b40018090264000e,
  0x2359c0028080011b08002b305f19d00440800c2f00165482dc0c9228700000480062b54a801a20ffe1c0050080bde3000464801608002ab097f6880120804c73000fe48042075780000e080ad5d00962c80040800d1f50f4cc803e0c1d20009408004eb05f23880140c8150001c7a4b5800300800f590366a8800c082984f000d20803601986c00063ecf88004e05037c0006080005308004190c45c1006c27b358001401bf400118087630007401b1d8007802afe802b84e7808012a0803f8b0188dc8042080018d08001bb011791000208003f50080d48004090bc400b40cf90c000808145c9000a1c81420896bc3000018815c0802cad039330817a7eca5c0030db6aa40020100013905d0ac809008013eb00275c8024085bb0700010480480835b430003c48012023500008e0877d4003e1a9cc8002808000df1c537880380800ce5001a68801e2f83ac0034,
  0x80098f02a888800e080031d00d02480360800419063ad080840800fa13605f88064080378d003180800e1329a400342b9ddc00260801b41000df080369bd61c0096360148003c08000e3087620800a1cb1d4004409c16c006c080006125f8ec803c080122900a7d480ca02ce2001022557bc0054080673f0004bc8048080078d00d19480300808c270017c48056031648001608015490026ac80261b9260000c0815623000578806c0802113002930804218c5fc062a0ae868001008037490031c88018053b68008a0800be9001734803e08089ef002668815c10c700000a0801b2f002b5c81167b8ec000b80821617000cf0803229c86c000608180410004a0802e06c15c001e473b08003008008513045488026160d3c001610000a717a150802a085fff300024c80420800b7b18df0880f201d12c004c30cd8c002008076db0004c482b20802f0900ca588252,
  0x85437f00024c80c210eff805a6104d2c001c088d4b5000024801a0628c0000626c71400120c9eb000480800469033b00801008031c70320a0800c08063410104e880e40800f6b467d00803c080425b012c78801201ff5c00180800107116cac800808083510003d4801c3bf8a4003687c480000215595c003608009551e6550804c0801369037638800639c11400801151ec00f002b97c0028033f3c006e0802af10c83e080c40822ad700028883441092d0002808000e302ee008078081810d0000f08014080114503fb38802a28d24c001c08001a302b14c80260808edb00031081d247346c010408197c000608001b10377a8800a06bc4c000c1922f40014080049d02cabc801e207f28000c08287fb0000b0801053ddb0000804be800004d7dac801286ae27800fa01c0a401a4078dbc01b05c2efc01da,
  0x8002ab00ea2880640802be70253e0805408150910005e8800634da2400240e5614007a08915001fe495d94011acd4900025205a52401120804eb50137288030084fbe90001688030080222502eae8801e080158f0019d480248168c4001e0802fdb001998802c0805273000560800ad0932c000208001251624e880700800a5700e3b88062082034500008c802802be6c012eaca668033609d96400040876c2b000084800e08025310037d8800a24ea2400a2084f57f000090809247c00c01300800209016434819408008830ef2e4819e0849e470002c880fa08045f70003b4803209be900006384cec0016082589d000528805008001070606f8801608001df99e06480420801aad0acea88050100003d08b1688016434c3400c6080017f059c70c00c08000e508003fd0137b9000c2b6d40003801ef700004779e68005c071450018a0b856c01ee1b00e00052,
  0x46f6c80014080004707aff0805a08033f1022ab4804e08010f10424a08048080152906bc90800a01a8d40062080640300b5b880281798c800b4080004708000fb1fd4c10374080215f0516388196080092300396c8036053c4000360827be7000c54800611c5f8001231407c006e081bb9f0006e880100f7908003c0803dc9005850803c02eb78000c022ce00008081c41d0000d0805e500844001e21283800065339940018080493700366c802408004cf004bcc802c08006f779f4ec802e0afda000060800d875ef97480363337f800380800f6712f068831008005db2c8ea880180ae6a800080a007800040802429005bb08032085226b00039480060802e8501c8e080f008023e30085c0808224edfc0048080348b04217480d808010fd02b53c802a080fc29000f78801461850000125b2e0c008e08001d3034bc08314051b48008813c18800260805827014a04802a,
  0x268fc019802c36c005804af1c002404c59c0060080b56700387c8078080080f06cf0c823001e26c004e0829e090002d88082080a0010011ac800608542e10000488092096f577000014805e080ed550002e880560800337006bbc803a24edd800021e071c0034182a240020080184d019bc480400800f0d0093b480060aaee0008635c764006402d96c00b60800f5b0bc6608072035a740058082c20f0003b48188080e5210002cc82acaedd5c001010878c042e9f81f800d80800259b59078802801abf800180801525033b288044080017f5cce90802e0cfce40018078d8c005a08003d114cc7080fc080015b0636a88018134cb800240426000078080d4e3001e30801a080002b05880480120a1fa63000008809a0806b570052a4800c0fb7cc0018530b5c000201f1f80022098eec00240802ba307524c80140800b3fb302f48016,
  0x81799b00022c80220800209025c8081a608d428500001c806c366b3c003a080be27000f78802a019e3c001208150610000f080080800d1311c260805e08002e721ff24802a0800abd43077080540d6a580054080670300f60080202cd5c000d80816d71000190801804a96000540e4a18003c08015c5003c40804089754001a008029ab00110084de024aec002408014591d5524805408025ab00b8bc802c1db4d4001608013070672f0802c18ad7801f00225d8000284f3c40042080025908003a10086f1006a05c1b4000608008db2d1950803c0cc67800141641d000125fe55c00520a4448003ec4759c00120809cbb0025a88018082a3c70004b8801801d468006a080429101257c804e08408a70004f880241fc29000a204932c0096411ea00176159c2c00ee08013f307d9b881b80d16a8000a080081505130c805a08098f50077a08032,
  0x80001738ef60801e08f27bb00002c80240800c7332054c81540801999000e9480c008001f772879c800e0800d2102a118802208000ad080027708751d001a08000530747e0804063d3e0004a080370700090480a88f32340040225b04007e08007731d100080081f9c10009c0db4580046023a0c007e92cbb0003e080e96900010c800c08000c10ca51482560803631008310807a0338b401006d932c01d40800d4f01698c802c023d0400a80800883005294828e08017f50009d0814809a80000481551900038080b31d000500800c4e5f380052080acf900078c803c28a19c0050073c7c00220801edd004908804208003010984e480620205a00028c774300048d962c00044080010708004d5022709001e086dd40058118adc001859895c00261279f00006028f5400e8a77ccc013a080016f080024b065781017a0262fc03dc0802c2f04ee1c8008,
  0x5e0b00014917558003059e6b8001e0802e37001abc80fc0800bfb02d884801c021eac002408000c707827c801e080b8070007688032a5495400f03880fc003c4127140010080055101523480b6081be990000d082c801e480001a0a88a4002a080030506fcb880a0081f5dd0001c8805c080187d02290080d80833de5000410835a080013304241c805e080024b049da0800627f1bc000608038210008b88060080050908005ad002c8900980385e8008a0a2036100001480520800419009c60804e08020b90099848044080561500daec801e091ca6100004080646b7f48005a07c314000208000471007c080ee08fea1100005480684576dc00760806e950174a8801208028bb041ff4824608001a3009858801e19cf4400a8080102b0c234c802c0800aab710974800c1d80fc004e08ec777000020801c080d343002148800c0800a2100e4f0801a08d5cfd00007c80d2d1dcb8047e08284b100018c800e,
  0x4c61c000786cead0000a0800a630349a48030082266100008480140801537028b7480220824a490002708060080006703fe10800e44be940082080144500b5b080ce03e1ec01604b7a9400c008cde400c020f19c0056098f0801900820c1b0007f88008124b38003c13dd200124080042d0c979881080800bc3321e58808a080ec1b001b0c807e0804a870006488188080074b0e55388028025a58000e0a4764003c082c7730001dc8054081672f00016c801e1c0ea0002a5e1744003654ac60003608048ef003d1c804808217d900143c801208046d3030ec08046449f34001402477c00e80440ac00d4081e22f0004fc80421dad90000a02478c00660c0210033c08111df00271883a808001750800241020bf900c208b038100001c80180801f1b0b7074804c0cea0c000c080031308846480120802eeb006f6080020434a400220802d9d000c188024,
  0x33d358009a08046b1009dec802408021850f9a74805a08001b71195688032c07664029e07528801bc080067912e5e080181c34d000140800d0f0015e8800a17a48c0194080391d0067b481aa2ef378027a080065501422c800612e1a800380805f47009e08801c08001e71cfad08006025d940050089d51d00001c80060802395001f88801c170b20001447e478002808005bf007158810408226f10011e080100803103045840801a0800ae51828cc807208005fb011d9880160b1e7c00540b882400a431618c017450099c02e2080b5010048a080042ece18002402dcf0003c0800097080035f09e7a9000c080038b6ce580800c08e681500001880aa0801e250012448058080056510e21c838c085725f000044805406016400340801d9901cd648030103f5c00420800af1061fc8803804e538006c082fc6b0001d0800a0812a870001d4806c2a9054000c08029a105bb0c8026,
  0x8032c9001f90801e080904300337c8016080010f2c182880020806e75012c94801006b10c005a080008b08d09080ae0f6a4400360e8068020c0803b8100151081d8246900006c08003f10be4b8827c08053e9003f9080d80800529267a8080069b1504000e0800f31008e488046402d14002608015b5020d8080062d09640046b40888001816b468005a068a84009208016db04d7a0801e08000e5080060701e58500220822d51000420801a080422f0019548024080159702336c80581122e4001a080016184f2008018080089b005e70804808069c5019340804008001fd00da40804a0800a6f002f54800a08008ef0074e8811606ca3400c6346ee004c60800a670839dc80a4081dc402b60800d8b0012608002080c3070036ec8016215a300006080169f00d344800c64a6040030080772100c80480320809cd7000f888006082b18900007c804e8ec7600132080d3b1002aa4801608002390107708014,
  0x52b54003004761c0014080061707975c806401a25c00d208000130800017ce4529002a17408401920340e005640801bbf0da178804e285c84006608005db006c90804a0800a570aeb5480220800779002838801408019790696d080460800f0d03dd94801a6f5570001815a300002a20c884002208002690800425007c99005a08d1f0f000024807843b57c000e1262f8009612c2fc004c080edf7000144806e080b4dd000b488018057988000cb45240001245b174002e02994000381327900022113ed4009808016f700134c803408195a30001d4819a08003590d42c08150cd3e2004ec115f280006080085d37d64480100829c5300030c80542e16f40054080045d037fa480240fb64c00861b7f1800be0807ded00246c811c0b9dfb500000480b208000df08001a30268e1002c0a0948004202df1400161b982800380e8858000c,
  0x8001850a83a081ae080044f01781482b8502c74019208003fb009db0803808006df00c20080047b3af800a2080011908001bb01152d0054080269f0017dc803838087c00b2040f080006baacbc00560816b7d00268080120219d400640809b2f000504803251c5f0001e06155c003c0803ec30015148024023bb4002a080b1e5001ea0800cd01968004c7daed0000203364400a808007b500401c804608006c51aa1508066467bd4006202e6c000400814491001740802a56e254008604f8a003c60808747011e3481a213a550002405ad38012e152f0c00ae020090028e08018f505bde480180c9d1c00165518f8001a3dea6400b808a225700006c8024080385f007f44802a074538001a0809ba700f6ec80340811a790006cc800e0800dc7067d2080400d51e0002a08008a5054ccc80aa08026b30031d881f2a673b40004,
  0x8000a702817c802c0478fc00ba080004908fc00806c0802e2d00d43880180804efb01896882f408d5f00222080036d00514c810e04e1d000640800d0115e838801e08037a300e4e480b00800b2d02f9cc80ac0800a4966d22480a80801fe102835c8026080063d6638d8802808d6019000018810e080040900615c803608035b7000a80809808002b30f63d0806008029f30bb99080820a42a4005a0802cff000ac8800c1005c0002603454400340803263028f2c802005408c003003d7e4001c08000f1080018d08ec75012c16a4cc042e08096ef0089808070080009d313c2081fa9a813c0006094b279000020803a0800053080026928fc75006e080783d0088d080104b61b00020065bd000180533c00010080c8db003de0808a08001f7008634800e0e4590005a081258d00055480ac53070c00240801e89003d2c803002550c0042081a5ed001cc8816208000ad0251dc808c0801b7f0009048040a5d704003e,
  0x1ebb80000c12ebc8003c0800ad9006690807a835bac00420803631012db88034522870000c6cfa38006c084c29b0002a0804408000ef0160a88666080738d0015ac802208002a5007d888024080003d083ac0802c080036d014858806c08582830000508004080467f030d98802670c654001e0800053080024103128100169d28ac00500230ec00b238b65000240ee4b80006b15f4c0006080020b05f730801e019a640018080015198c94c806c04ab2c00f00802e0701f854811602d6e0000c080006b1ba6b8801008032cf052b788006081ec55000aa4805408004690056ac801808001c901317c8080080384700f2e482e64276c8006c080092365cca0804e08001f306429c81bc7e648c007e08001cf2723d0801a06f8e4003c0805cc300bd7c804608086cf00040880080ba8a80076080394d00792c806e02d8c000041202880014a4e030007206c7ac0070,
  0x80398b01306880740801079009290808a2e47dc00526b983800080845df700027880100d2c48001808028490bc0b88020080275f037e38801808004bd00abc880100800989617538808008002f50096e8819c08002cf0e7f90808a080085906861c802008a30400d6b30130013e08089db00993c807e756a3800020801633000f8c803606ba3800640873c550000608038080067fa903d08058080026b13f2c080de08008db17846480020f7e8000780851ca1000070809c082588500012880460dc8b40038080ab5b001d3c821003f80c01020498b8001808021350d8e0880643957c0003672c15c00c24d9ad0004608006d3042e3480a2080006708001b10c10810090081d66f0006608038b33ff001c80cab20003008f60000100800bf530e8e080326848ec005417fecc01c808003d104f124803a25b6f0000c08003a9072cd8808a08004a98e8cfc800608098b10003a8800c,
  0x804e0b00035c822e4d94b8028e0801139001b748034081bc770003e4803c08001910498fc803c029364002c35914c003609e5425000010800c0442a80004348390003c118e48002a16632c001e1344a8008a08087850035f4801e053568002c08115e70009a080100802cdb002e80804a0813faf0000bc80b43c408400c60800371008cc88226044dcc005c09319c000a080116f195660801209d0bc00180800017118bb480380807a1500b3ec801e6654e00018080811d000bf080f6080006d071b4c829e157908000c08030bf0058b0803c430ea80032019a44004c01f47c020c01e9d40064080029508006b9005845001208007cd0b2f98801e0a484400300800b5735f8d4806e08002591d6d8080249c11a80030025a98008e0a24d40056188cb000a8178940003408010a5077ad8832c082d07900040080100800a1303d9e08204,
  0x3f00c003008424ed0001d480200804969005b54801201e670001e1000025d7731c800601ba48002408001c905e4c0800a080793f00c24c80180da31c00381e995c00125f094800180801f91000d288006080b17300023c806a08000a718aba8801206150c005005807c002a8f99c0004e0806737007b64806c789a9c00e408000c1080058102b9fd006a4d421005940800971138d38824c0eff100014133328001cd8c3f000660949bc000208009e341324080c40423a8005c080014b08002dd01dd81002208003f1003834800e1aa8e0008408088030006b8801c080065b05c9a080320863e9500004c8022080a24d00a72880024417c40004027594000608003971510e0802607bbd4009c02053c001e788060002408002c5011d588024080002908000350958d10018021da0009a08060bb022b8480180802531002b7480204d468c00601093fc021c,
  0xbc32dc008808466690001bc80063574f8002c0803eef000b808016c5d474004a0801e130137c08022083ac9d000174801822cbfc0014082225f00128c803c080026b0494ec80100802ba500c39c8038081c4db00074c801c0e50140152085406b00014082ec08000a33f9948800c0800d791b21f08096080028390f4d480680c3f1bd000004802408004d5012bec805208006831bcd6881d6b5878400d80800e9b00efcc825c890d84014655aa0800060a8964001c2599ec004806851400062b49b8000e12a51c00720a5ab5d000008801e08013450187e48046179820001e08008695f8ecc80420801a870046208060081d0110001e0802a08017b90646ec80080801625005474801e04ba00000a080175d006d7480c2097a9800042291a000320816bc002e081804900012080ba080124109f45c89120801849002bc880e68e4884000a09b1d8005c0802ce1031af0802e,
  0x800107069330801408012df03c0e88060042458002e080acd900042c809e08491f90000b080100767d0000e2d26e4004e08f22800580800ed50dada882c0080011b03af7882800800ceb321dc8805a0820c4500006c801a0a02e0000c176038001c0804159001fb0808c065c7800ca0880d7d00003c812e0af00e300000880245bc540005a02c8b4001008004cf004f148072080668b01f638801a08005b3009a5480220dc890006e0800b03016eac807c107784000284156800a6081de4b000294800e0817fad0021d0801248bd4400ca62af180036080e683000234815e100001fcc4c30801608026d500551484c801a1cc00182040fc000608000c5024078803605acfc00920801aad169d08801c62bb30000c08080f50001f880380846ab7000118807210f3f4002808002a1a9d04c8026080147103c9988006080c2d500356c8046064dd0000c0699d80002,
  0x82f8150000dc805a08024190b8cb88076038bd4000c080035515a464803e08003c7006d48801208033830046648018d4528c0022080341b02dbd0800c08002a10a48f8800e0800517151ec4807e080003b08001395a4881005a36e084019825a99c02040dfd6c01c801efdc01bcab2c44001830cacc00280803fad000e1c807402780c002408001df9fb30c8070080004f08002cf0b6035004409674b3000014808204137000900801271038b50802c08032a7005b4880ca0805989001824802a36bc70009c0802359006318800c08069490003c08036080030101ffd4801806f12c002a46f5f0010e0807b7700021c800808027b30096ec80100801d4b02f94c81ac08378230005248100080da7d0003b481766c9a40019c08002e70c883880300800ed10e83f88020b65f880018689d28002ead45dc00240800e95019adc83cc02a3e4001e08013450018c0804208007f70bdb7c802008058ab000cbc8016,
  0x80120d132078808c03244000780f84b000460801af30101c481440801e710043ec81f80804a41000ad480020f8d2800880340f8001408000ad08000c50d949100280802a5f017340801ed8426c006e2dea3800960801b3114a3d481200e870c000c080ed4100079480300801ead0025fc817e67f63803246cf18000083f9290003c0ec22800240800e6b02bb70803c019a38000a080ff8b00408c801e080692f00b08880d808003f500682880ba0800c83007c7480801b7f94004009dda5700000c80320800083080035f0531210034158fe80038080092f183508813e81c7e400340d44cc0012080001f080018d59b801007408004cf43491880ae228c8c07720801a7b0a1aa880c6080ca75000144800c36cdd4001e08020ed002358801808028d5031ae880380802309006598806c30f380002e0800a3100c12c802cb81d04004c39d8cc00541e2e74000208003a9098c488006,
  0xace68c00660341980030d4c4b8000cc751a0007608058c10011c4800c08004b1005b2c814a080021d3ce80880806efe1802080800f671f7bf882be080017500e5748002080d2b3007c58801c0ecb80000c0801f850008288048087888d0000d880a408000251518b081860b7ddc000cb51e04002a08004b10082a880120314840004080413b012bac803602f88000600803f5f0375c080aa02490400c602b8200250248ac000bc2fe5880196080028700e544807a080109300179880900804ccd000db8806a055f140084080835100132c8078080067f0800761003c25009608008710154b080bc08015410020a88072080ea11000214800a08007790029a0801e065184001a080041b09e93080ac080044f1ac29880620862ba300008c800a18a38000020804e950062248016a7b71000120802a010283a48008115274007c1ad4ec02040807e470004ec80660819ce5001bf080fc,
  0x74a280042080010d1c5494804e08000ad09d3188060080442300803880780804e5f013f488042355264003c08018f50bda24805408001b1801cac80cc082b123000074819e08000df01b5b0804608026150182ac804e08a50cb000078807808000350c1638824e0367cc00e8091b6c006610000953a84e08050026080000a08629750000e4800608004490b50e0805c0715b8007653f82c00d20836be900007880085c8718003c01c21000166e238c005a02535000da0804679014c0c805e1448400026080006b03da54807626c41801b21133b4002e8060e8010a0d60640076080013303b5688006052e6c005008004930066ec805e080078b753ae08456080138100969c80960897feb00001880f60808003001f5c800e080eb81000400800c032d3800180800c25004fa88010080038f01ecd8801208116fb004adc8002055a3000600809d9f001a9080a80801bef00bf20801e,
  0xbda8d400468b6bc0008447bc9801260800611080d84803c080fdc900033c802a0800133227d60825a0800d3f2cc86c81ea06c70802dc08176030004208018080281f0606f0809808001b701b8008040080026b035b808008051350003c084575b0003c8803c40e6800082080443f0004d4801a18a1d8001e0866faf0000ac807809514c007e0450a0009008008db00260080340803059002328800c0800649005b8080740a47580028bf7b2800b00805a1f01a3f8802226a294008c0a9fac005a0adcc5500000880e2080406d00e8ec80780808e790010bc81d40801c8d01662c81a408008a52d174c8012304170000e07366c000608124790006b8801e0a2b5c00a22157e800be1082ac0318293c1c009608041bf00051080300879fcf0000308026080089f00795480300801faf00d33c8040081eff100026480ba0800ab527087080965a2c640032080edc50004008024,
  0x8000710277f880aa05c80c004233fa60012aa3455c03020801df9044de8824a08009f7001a94813a0800b5100718080ac08000a302671880800a50e8005826617800500e49f800300b435e5000008808808001cd080024b00e509008c0801145002ed0801c08000e50628f8803c5260e000f625f98c0038080146f10ea4c80647353b40014087024f00004c801208645000120379c4004608000110d5480828a0800fa3001964809a7bf1980032080040742ed448208bea52c019e3e86c8007408001a3052be0803a3bfa3c00487122cc005a08010870177a880720800595722b5c80ba0914ecb00003080c20800b8962220480060e6300001208005bf84104c802a6a2ed80024165440001e08006838b92dc8090023a4400243da48c0022084336300013880a4062e1000180804d33002fe0804601c0440066bf54e8001808092ab0002288086,
  0xae546800d63d7bd401a66b800002342faf3800940b6af0016a35452c00600800fd9002864803c51926c00760389580138108df8002608000490525c4803c0827f5f000cec801e1e3e68009a26345400300212640002080fabd001690800615f5bc002e8a48d8003c08006a1050e5080060801b55000b0480780805c4b0003848020080d0ab00022c809c081792900025480de080fa210037a080220f4af405e2080004f38cef8800e08074dd0048a480120a9d180060b08118005408351e90000d080f0084c3a5000070801208028070617ec80e8080ce9300255c800c0808243000264803c08019db08c8a4800e0803599001ab0801872e90000ca400cd4004405bf6c00300828d5d0006f48036252908000a0801c270d908c801e0801b05072a688024080a3db000780801805d2d0001808000f1076e608038080016f0182b080647832580018,
  0x820c6300010c802e082c5bd000108806c0800f2900b100803808017e90064d0803c0800ce36c4df88040044ce8006c08004cd81b6408014080dbaf000b688082b047bc00b6119ea800d2080bee700019c862a0ae79000400800f0b15483080a4080193100a71880046ef520003e08043b50050ec80061599380012379124002808030bf029c648048047d9c001e040b78004e08077e100114c808c332a7400520800be1186b40801428a578005e03d6ec0024077484006e8e26c802aa080027701992c833024ad1c036c3bd9fc000608000df048c60805c0800083080008b8cf7b9003a0607d4002004df1400280800f5b0131c48008935d64001c02b11c00ce023c000006080051b14b66c8030080074b37e3f4804208003357c73308030080034700d6708060019d30001608013911b9fcc800208001f70262c0808a0894a400e898e34400f2,
  0xd025b4002208177d3000198805a08023330009cc804208013691734008008080f60b0005308028080a1e300792080ec080c0b5002758802e022a4c003208250b1000578800a0800d87511404805a08032ed005dc0802060a00000a202681c002e080017f043260800c081c2310001c880240f7200000208000ad0a0384803c08043690006a48004bcc2740006080052f0cd410803e08009e317df5c828008013430334a4801a08005cf00afc0803cb696180028080383500367880060e2bb4005a05842800360895cb700002481460800aed01084084600800b9301ae808036026904003e08013d500e1c8800c02ee80002e4c1a5400b4080e43100072c8036080d6bd0041d080120889ad90000b48050029c84001806ab4c01900df7ac00242000007080007121da0500620802bcd02b73080840801645000f288058080357d0010c8803208005ad523d24805e0803707007ea880261896ec00480501440024,
  0x1bc0d80032081e15d0002e4805206fb400026084dd590002bc80180805ad300ee9480220800755c906008036040c8c00500800a63d95f2c803c0723c400c0080036d17731c801c040104000893709c003010ddd401307c46940066059e38017c08199130003d0809a0800e21004584802008002a541fbcc803639ff7000220f971400ae0803f41017fd08024083e95d0004f8809672ed240020080158f009f4c803c082996b00017c8030021e24000c080138b00652c800c08011c507a5c4803c0801ad50008cc80e208005d1091e18856a080029300ca14804201cb60005408000ad080015b25c1e900500803aa5001ef8800a0800e8f0d491c80120924600030236b80002608004250097ac80480800f296109cc80120213800096080136d01e5bc802a0800ce540880080340800355055ea881040247f001f62855ac001a0800a6100b9f0801c036048002c080015bc7f22085b2,
  0x800c11009324807808085ff012ce480304515b40020bb430c00480211fc00045fc30400188b0a64001e0800df30083e8802a06e45400420800281019aa08072085ecff00009c800608002ab080033b008d91009601bfe4002a2d5e50007a080658f00da14803c41d1fc00060a30e8004eafed04005401aa7400120801d3f05177080a208005ad03020c800c0816eaf000a248240080014b026f5c8070bc44ec03d40819e0d0007ac81fc08003d70097a480aa04eca0001c8d694800540800101015f00801a03353c0010080123102102480360804f75001bc0807408071690035d8801271f9cc00060819c81001b98803408018fd000b4080620801f6701764481121cf248004e0805fc50004ec80a43377fc001c08018130216b48026171dd0008408bf285000088808a080042777aa2480340805c290005f4803e0800fe9024eb0804c0801d89166cc8839c22ffe0036c,
  0xca950c002c0801e9504e104801608050c90005288078ba2598001408002930076c08028081186d0000f080263cf31c004c163344007e0800089080040f01c2f100c0080391d007a7080f80800f31005e6082dc08042b5002fd884ce05770400fc080031d08945c8004c2a5ac000c08273b90003848008080dccf000ac480160a5bb800300800a3d19f458808c0800b29048200802e085d8c3000054800e0803d0d008618802a080010108001eb0e5b8d000a1cb06000129c0e340050392fa400880808923000b348014080982f00034480100800ab5002904800c08028db02c7fc80240485c4006803829400100801f9d051114800623ac78004a33d01c00100299940024080214107de74803608000f1033e40805008016cf0062e0801017e08000b4032a78020c235600006c0800427053d3883fa0801bbf001a0480120800a7b01ff5080a408020ed003268803a04e084001202d9f00072,
  0x8005f30a45b880040814959000c608012080029308005990079a5001e080022301fe0081e008000e921ad40823005bae00058080268100a1d0801408011690025488078080116300579880421d4a7c002e08000b508002dd021e59004e0800971053724801408023b1002674803c08060ad010fac80220800fe9041838806e08005cf006ecc81726cf91801dc0801ff3000ac0807e0800517a0cf2480f4080243d00306c805606f350003a080144500483c80260817acd001270805408c783b0000588132080653f0063c4805808035710667a4800c0800a1303b04c80320801f85010ce88016445554003808d174900001c801002f46c001e03bf40003809dd5002a60801aa700352c84560800d551502d880ac080095f033900806c958ba8000c3efa3000660808a5b00057c80443b5e34000c3a73e400060800eed00186880360b6aec00a603b8e0001ed12a94000c0801e070032dc80123970f8000258e5bc0004,
  0x84365c029e080085d0022688056080033500a244801808019ed015efc808a0801f9d14af98803c082562d000dd0800a0802be700051c802404ded400380802947009adc800411fd84003e08035a1014320803c08079b1001108800c06eab000520800b5d001524800808024790e917c800a14407800060800f95000fe48048080be21008ebc812c080204d02ca24858208018f50040b0801e0800a7b320c1c802608012af0537e880184a5ef8002e605ebc004a080201d099148801e4c93dc004e043670003a5e5294012e080017f037dc0823808005930d053080960d0e9c001a61d81000540505e8000408032b3001d40802404bc780020080269b001b58803c57814000300800d3d003e608024080ff1d0002988028ccdea800ec080019900a870809a0ba8f4046a080c763001828804208008dd1cb95c801c7f8dbc000e025e1000968052d400160802dc50646388068,
  0x804219011e3880b6080166f0050b4808e1439a00014080011b064b288024080095f007bb080040a5c480024085869f000060805c08011f50028288154080013d75864080de08000b501731c820a0801a350092d08258110dc00026080164f081cac8012080281b07733080487991c0001e080050b5df52480dc0974ac300000c80200800b03298b7c80901637cc019608227990000c0818c080a5530003488050213838007228366400300800a8b0048d48064927eac003e08001f70331008040024a80003e080044f148e44800c01d3a4006c08045050007e48070080062399c6fc8038081d9c30001e480240808ff9002744801c0807dcb00078c80603a7c7c009c08006a10bebe4802c0800e1d0112cc806a0801a4d00ac2080960806641000bdc82423d607000d80800d692ba8c0801808072cd0138b08066086a63900005c80400800853046a3480246fa86c00a82a57fc014a08000b507b0a880560801fb5005df4818c,
  0x800241074a0c801e080042d004188800c0817701000690803c866c58000c080139f038280802a0e5af4001a02f828002a08009fd002cbc80460227e8000c08126d7000300801a082be73000064801c0801a2d00597c805a0808bf7000720803c051348008401e960002c28a46800885ae538005408002bd07f23080cc08140e90023b880fc080110b41f6408018080092b612bd0801a0a17c0f00001480580800b650054e480860463a0008e919404000802da5402d6080108700f358852e0ae44c002e401af0006c0438d8000c3bc22000200800871003620806a08027370084cc80240ea354004e0803fad000f488006080013d08d24c8018088d875000054805a08074fb001218808c05cb60002a08033b9000ca48040080003b08000df28a5d5001849f9740042080e419006348807a08006bb004cf480365d4298001c01e300001208163db00012c8054019d040126,
  0x8000fb0610dc80dc08001c108003df01b38500240800dfd010eb4806607ef60000808001b1080020905c99100040808b5d00ab788018080079fa3c3c8803e58cc6c0022d36c980042b6eaf400260803bcb0033f88096082c84011208013670017288204044df00462b05374000c080496301196480300800191cadfdc800214779000460813d9300017480082abee400160800f7f062658801408019cf0c0c408006082266d0006948006085c5330000f8802209b0340020081008d00071c801e080022d0c2d588082d82a8400b602d06800600806ff700738880360823fc500007c800a0934b9d0000188098080009d08001bb01d0c90042047644036069eb1c06fc080074f07ebd4800c08005fb00bb548004083f6710000fc80420c016800060800761037f14802c7cc754000a08001df01959080387e9140000a080214f01e294803e109490003a080db43000a14800e08b2a00010dc1400004e,
  0x8029870006cc80142f2d4400fa08195830000f080ea07df1c01e608006f101b21080c60c85ec007e09dbd41000018802608115d9000284806c3d8ac4008208005d5003480835608008f92d098c804c080134301271480361e0bd0001a08003774149d4804804a5cc001e08044fb000470800a08005c909ad6480621a7cc8001601977c00201dfe3c009a390e28005008065f3012d5880180801543006a4880a2077a64013e0800fb3002bb882620d611c00261a6f080012d8326c002a2713c0001c0579d8000e055b8c000a31f1b8007a0932a4008252bd2000421b3924001208000e52f5ae88096085ea3900011480720bdca801fa027ff40034086b8df0000b480500917c2b000014828e0801c270033d0819666ce3400f2137c00000c081fa870001e8809401aac00060080006d48ea0080140b6a9800f6,
  0x8010af0098a88078081d0ff0006b881d421959003040800397008fe883aa082bee300022c800c08334db0003ac801c08067510009b48002080028106ce80804620871c001e0801a891c153880a80802ce30035288056026fa4003a080004f080014b13bc19006cbea5500014025be800ae080a7fb004cc480ba0800943013538800c172d6000ca042d2c0008080032b627efc800ac54198003c0801459003db0802a0890559000054803615e250003204240c0084080968f0001cc80280800503abbdb48242080489b01841083a8080ce7d00506082ee0b16bc004c0e202c000e047870002e08098a7002bd4805c0801a17005fcc8058080038b06500480200ec9bc001c59ab6400728cceb00030085303f000030800203bc44000a0a5b2800300801127104748801a72db64000408004d50056ac8050080013906d8f4806c90ed2c008e0805d47021078802408015170018c0802a,
  0x80118133e4a4802408008515c5a9c804208004094f076880041e50d000a80800c9d0473408014080020b00aaa880701cdaa8001a080003d055ab4803a080098503d8308018048960002a0597fc001e080091d00d4708024296aa8006e0836d33000514800a0801e250008e8809841a4e801f20c55e400220800373186fc0846e76dc1c004808144c1000ce4806608015c1010ae880060845a61000324801a05816800040462c0006e25b9ac002e08101870002b88012080042700402c8066080112d016ed8806c08a7aa90000c0802a0800de507c92c8038d432940004087894003808000610e5ed4801c7878cc00360802221004f20804408004e103d108806c0804253008380802801fa7000364d8fa4004ec16e48009e03c3ec000c0806c5500024480289f59ac002a01d6d0003e084ffc300007c8010281b4400a2080060776c8f0800808000e501f7c0803c,
  0x801b7302ea4c8062084ef0b0000f8804e0a292c008a0801345000bd8800a080b8c10002f4802a100003d080011904cb31002a0803f0d00843c80c00dd88c0024080357d06354c802a2ef200009274afc40004085524013e0350e805b208043ed00267c80fc0803f0b058f5c808a019ea80024080316700f060801a2a397400042f1fcc00780a449c0014183f04004207389800180800b1500ee8880300805461018908805a167be4001208000250800029401aa10004080028308003b301da19001a4f0c54006608000e30800115031e89000608aaecd0000ac8028088fd4011004f984002a08001c908003df016a9900420800209009c748028736a1c002a12be20008698d69400300814ced001a3c80767f6bd8007a070ba400a8080051532bcac81b60800b5d00c5d883ca0800593227814801a0803bf500cdd08018083e1af000620801008023ad006fc0806c080269f002d1880627c70540120,
  0x86b5600002080018500975480160825d350001b080780800b5d275ac0815e08047230009bc800a0800287041f10812c098ed1900001885101766b800fc08029bf04a10080180800347007a7080180800283056b2080540323b8001aacb61400420322c0004e1378e4007e14e598005e083a21300039c808005b1bc003608002e369ab80805a033e5c000608005f3019dc0800c2f826800300800f4300e0d8803c7467100052080051703e64c80ce0873fe5000070803c081b9830000b8800601aa340006080041b1199008004ad269800441b05b0002a0814dbf0010dc802208002c502b338805c0492a0001608029d70040d4814601f40806b40801a3f01e700809608034970040cc80240818b6500178480ac080028d0154a48060032f4c000c08001a523a384800e143a40003c08005ab014978801c08003e502f910806c3000003a1f6f8802603de94000a0800abd46bca88006,
  0x3944400780803f910386ac806e07b5f8045408106eb0002a0829608238c300068c80640800ffd00258c8024080010101f11c80120315c000023c4984001c08078610156548018074c7c0024025074001e0837013000390802c10002f900f9288060080042d46c658801008001e7009e2880260aab240006dac84000400591c0001e26efec007408e815900002c801608007cf013fb082a8080058f019820800c0353a80654080e423000da080160c5a0c001860e40c002c07cdec004807abcc00120800e57004d18801008000d3081be880540801a2d055b30803e1d72a400641b6384008a0800cfb003b288006084b26f0001ec800608000df1f08c0800e1af74c0042cdf9a0001e37e994002e080cc41000d988054085920002c3a03a8001608000b508000bf01faf5002a058a28006c07bb10003c080163d1b3ca8802a08005d10086dc8042,
  0x200b8000c0800449638a30801408027170011a8800a0802669002e2c801818ec7c001a68245000be08001f708003fb02277d0126080017f05f658803607fcd40056089eff90000b08054080179b0017a8800a39be5c000210f45000360806221000284800a23cd90001808010bb0125a0807e080033d007374801a0800bb90dd950804e9a2844006a03b94000a4081fb0b0010a88040080013908001d302218901046774d0040e29c00c03a201a95000a253623c0078080003d132ae48010080708d000714801e01f0800032076184001008013f90043ec8036080018d0227d0800c085728002602846c000402190c005a2c535000de03687c001a020f80003008006ad0059e0800c08002399322188004080037121c300804e0838249000054801e08077ad0004f880082ab548003a035acc0084614e8c004e72ea00000c080024b08bb7880ea,
  0x80146f000f8c8028080328d0006cc803e02eaa800100800d69035a18802a082bb2b000b0481040800ac101bb5c80540beae4024c08055b7000ae48046080bf5d000900826c0459b803be08709d500003c811638ff80000401de0800300801cf301d7188002029e340016080020b11b5d8804208022670015cc806e0f5c08000a6014f4002a0800dbd04cda08008122e10000a080d7b30004ec8066084b3310000308024037338000608002b3020b4480140de11c0004055be400c80802f0b006e0c806a08004ff01a8c880680a91c9b000008801001d05800620dc33c01020800a1f20fb7080280800aa90783c080266cb4c40018087374010e97b1d8079e0801343000bfc804808050e3000cdc80040391ec00b408033fd016554801e0801843011370800208008ad02704c80340800fb3436284803037c83c00360804b650384a8804e737214009e080095911c560801c,
  0x80023320c04c807a0800d0304bb988016086b771000054800608008f91aaae0800eb9e87c0004766b540090081df8100024c80120800b57002d78802c0668e0006a0404ac002c080007106512c8036055298004693b964003603fc30000215bbcc0004080058f0b44bc80782f1fe400c8080298f005944802e0c8e680014199b40001008006a1002760800c0802c0f0256f880020800b4713fdfc80040800751007c2c801a83424801443abf400124080006d0467588002080e717002e9c858208071db001ab0807608004d57e633c8036057a3800a80800355004968805a0804efb00197480d44aca5c001008004b11baddc802c053f24007808082fd00128c80120405e0002a042854007608e1707000060803c080045d003ac8803c08001bb010530801409bc48004608063e90078fc80247bb79c008c019ea4001e076fa000420801ad704e7948024,
  0x80006b080009dcef7010042041e2c0042080058f006e2881b00930d80332084a64500006480c00846d410000ec805a25040000060800a85205124800a08449750002a0804284e9340008da0b54000608acdb1000040802e1cdd0c005a0801ac900ff3080120867e400261d6140000a0801a1707371c80e0080933d00038c80880804d5100092481ac021f7400ae70f94800d0080009776ae0880e02d2c9800ba023ec402bc080860f00434481b60801c4b042210809c09ce7130000188090080657d0003d880f6b7ae84001402ddc400460801b5500d5d8801208007f700708c80020800359034730801801d0e0000c06da3800660b4454001e0801091027a00800c08000950364a881360803bd7057b7c80420800cb50040388030080083f0ed7f8801e0694a400680eb19c000c0822e3b000cc480180a40b400ea0f0070002e08033ad06d0bc861e0810a83000a688006,
  0xabe6c803600801e6d0061e88060046eb80006080037300f604802840cc5c001e080112d17acf0801208058ab00563480901414d400140801c2b046b14802e1de7b8000c035d90008413cb1800245c89e0005c0880dc10000c880282f311800cc080281b008a00803608000e30216fc804808fe44006c080a80b001b3c802a08005db06c7c8801e0801855004c2c8032122ac8015438fc7001022bca1c008c08011470476cc84020800a6315e6f0800a08013f300a1ac803c0801efd00a14c80121db740001209cd7400aa08001c959d2d8804e0857a510001dc802a08001c104f178808406fb50002e081608700258c801e080029308002a50065290014af0a90014e032304004402443c00d20800cc7720da881a4c87f80002808133cd000c30803c038ec8003c0800a67023dc0800c09d260f000018801e08007570020dc80260802b3102eea0807c08000e30100988054,
  0x810339004b48802408002f97b89a0803c081604b00016880860801529009d2480fa08839801da84b51401a408000c50f1f8c808401c8cc000c0810be500018c8050080038f082edc807e08da8b70000708090080015b1195d080700836cd30002108030040ad00002cc263c00240831819000064801c10e2ac0054848cc4003277d20000b21b3d5c0062082090f0013b88046080efc50005ac802c0fbdf401de08000bf080022311d439001408fa700046d0ec2400bc0800bc301183481da0800b476cc9f8843e04731401329ab06800042a69f0000608022b700867c803c080b5c0032aad268005e029f4c003c08000ef1ac5a480242d366c000e4a18500052080029503a32c80121e2208002473f62000060807781012a5c8012080193300b850802a059de4000e02c0c00024080061700296880340a00b0005a080f91d003e7c807a,
  0x80016f3ab2d0805608077b300040480c00cf1fc002a109ab0001628f044002408032e9000b7c803c4e942c000eafdeb8000a080217d0008dc80120800c910044108078080047f00c0c0805c0800977230af8804c08001a30ed21080da08014e70066f4808405030c005a1edc00001e0598e40028080247f020cc480141621640040080a291006b0480ae0801d3f00ab30805c0801169002828836454969001920800065080046307bc3d0156082608100006081be0802c570184dc80061a5c28001208002cf1b4124802e043728001e01adfc002024179c0022343ba8001208012790027fc8008030a34007c0804e3500062480380802b7b0702ec80544cb2a400d808150df00206c800a080004f4c0ef0808c08000d30435588048080dcb70012b88042217a7400a607dec8002c0809991002980809a080ca370007ec800c0800f6b0d5414807408000e5080016f018075028850a7cc006a,
  0x28d4b400380819b0b001b44801808005db6dda6480280801381001bb4801a0800745d45508803414cbe000a2080091d0d17248026080cb9f0002b0812a0800b8900dd7c80de080015b00bdc080d80807ca30013508128081a305000ac0812c047b28029808005cb01642881d611bdec001008083cb0154ec802606f8e0001ea2fd5400300871b4b000064800cace254001608169990008408018082df1d00009080a2022c2c0026090700009008013870074608058080052702a5d0800202338c000c081c3df000aac805e1f46e8012208004190cf67480cc04120c0052080115f010ae880320800b29001b648012080134501a8d0801c3e6ef8005a01f374004402ca9400347173fc0192343710060009189b100003080240800d030022c880380800241036e4880480804b490013288024cd9340001655394400184753d4000e08030710006c880ea0c2a640082,
  0x8022e100e1d8827c08000c735a300802c36975800062a76fc0006528f70003035e8d0006a4c1e8c005c08000a708000b510da7500be08022bd06d7b88008080486b001af88034080003b0800257457d11002c04b2c8006a05efec0012b1d920000c49b678002c0803821005890837608002e301683c804a0811a4f0001108042085dcfd0001f4800a080067f0228a8804a08018550046cc804e0802be701c65880061a21fc00040e988c003e0801087009898810002f23800500801273002dc880b40800ec303a1b080280824c4f0003c080441440e80064080467900045081501b2190028a8a91e400e281940800501d8e680016650c04003808006410988248046031b9000500f6b5000288025c0007e0800eb703723c8054080545f0041ac802458928401ee08f2a800400807c19004f088032081bf2300031c808408004551664fc81620519b8002e,
  0x81370b0004a486802cfad4008e01eff0001230e67c002c0802ce900241c802a08011a547f300800615a9640018bf687c002808004a3002ff48068080bd4100050c800408307d50000fc806c08045d900335480180c1974003005f43c00140800511118aec801608007c30502e08012269ff400d4d70d640022080009711d03080f008071c9001530803e080a8b5003afc8064080dd7d004e8480140801d211af7d480220c444000441c5058002a94d26c00b803210c0014080022300c52480420800c0b0112a880f6155d4c03be080cbe9004f20803645d914004e026b38005a081458b00099c8086094238001e3226c40012080045d038bb88016087b03d0000248006692580002a0c0a8c004e08002390186f0800222a20c000c080149f00db0480041449b4002055846c0046231ae00036081eeef00009c80180a7e5c0306,
  0x80076d04099c83ba08e6653000038819c0800e8f4c6350805c10001cd01cf18805239e75400081f31440084175414002e08000470367e0803c0b56f80036040aac004e0665a0000608013bb00f00c80780292bc001a0803fe900367080d84a2f40007c08231010005e8810e0332dc00440deb9c0024080161b072db4800a1862b8001a08b787b00002c80306ae4540058021f0c00022f6c8001b40802851079bd8805c16e5e0008202cc7c00440a72fc00c00ec98c055c0801ac900336c8150080871d00042c802c0e38f40010080035f0a51bc800e080564d001f488034080002f08000bf04e0010014151d4800041f85d00006080248500a2fc80060246a800269690f4000c03dc840102ce2270001e08135d70002cc806008003ad00a3c4808842147c008a0213f000c20803a6304168c81500801e8f00b2248010,
  0x10858800e4080d159000f6081a631b154045a080029508316080aa0339d4009603ffe000060801c0900643c800a080003508d180801808006479c5f108026714b44000a08129af000330800c080b91b002958803c08007eb01f9e08122080071f080077900223d018601acf00012040f8400460815623000120806231234c004e03f500006a08000c501412480d808008cb2b410c80840800fd90136ec805c0424e40006089d50001601df9401ac343e4c000a080fa5b0009d8817c0800083060d60837c0965d7f000018809c0802a8b00abf080200800089398690803a080303701479c800c6b1d2c00a460150400e208000c1021f4880500800f0b0025a8802a08171770000f4801208003b30bd1008034081317b00277880060800f59063e1c801a0811a3b00071880122b8c1c00460836a0d0000488014022a80002a08055b1000b5c807208028df000d58816c703bf000e6d5f1e40084,
  0x1e4080006087acdb0000848168080085d04b9b4802a0800be10162d8802c11942000540802c35000f88803c2f0ec00160acd280003e08029c30008cc81fe0389480192d7b984004208003590442a0801219269400360803d79039970802e080050b0d67ac80200802da10006a48040080044500492c806c0804d33005db48024bbcadc004208001cd382fb080d80221a00030080008b894c008020081a57900014080b2080063d0081e4808407fb8400cc04dcac054c08cf6a300003c8078082150f0000b4813e08000fb1a90b88014074a7000349c6648002c08030fd007c70801e21061c003c08008c30137bc801808000e90a0544803c0801c73054ab480460801ecb01d2c8804a1c6f040030080075707de9c803c081889f002594806c08006795bf21480660801ddb0009388118080006708000710403f9008004a4c80004058e60002405cc58000e080169707a9ec80c6080329f000cd08064,
  0x8004270ec230806008055510045108018204ac0005408015c51bb5b8802a0800425182c84802223778000a424d3e803d61daeac01688749d400200dda1c000c2cbf9c00040d5ce4000c186dd4000e204ad8000a08008e907ca6480380351ec0054080b3110003bc808208083530014e8802622c28c00105dd314001a0809a75003a58807c080139d33de608374080605f001f28802e2ef26c000e0800d1f0b9b00806acc3234000208cf0fb000028804e023fcc002e0803f67026d3080fe1fd0fc01fe7720e800a6081bb1d000b1c804408028d50018d480ca080005308001f31dfeb1000640df94006e06461800408bc458012808063d90002a880169c474c00742bc11400180abf8c002e0ae64801585ea78801fc291030009895efa0008808125a1000270802c08013ff0515f880120242fc0016,
  0x96c600002080b7c016608010af0191d0832c08003b9420058840c08074150178e08014080010d00d6d8802a0803f5f004e2c802e08000bf11c0b88018116298000801e5c80054266720000a01dc94001a9063980022080019103c2c4807e0808c6f001e788062086d53100019c805a144520000c080023b010bf880220802f510435fc807808021850010bc803c0802b6d001b54800632ea1000660800119043884802a1557f0001a033f0400042716ec001a081517f001180801c03d3c800420409bc002c342374001e4a16100046906a2c0020397ed402bc08006d305759480320812811002c388082080074b2e197c803208007bb01efa08118041eb0013e080396b004fd480b40854c070000cc80240802921014afc80c2ab8a40004c0801de1017ce8808608385b1000094801608033f100285080500801e4d016030801c080124106b0288056081d587001904801e,
  0x805723008dec801246b63800460801583008acc8002082d8b700036880121328840052080c3d300981080080804ccd0005c08010452ee00002cd6324001e09e020011805307000140801b7f000898800a08016971c0fd48008d6af8400340274d4002a0a73e8005c08006fb088d50804208046d300143c8036080010134ac8080f010282001d2b0034c000208001f308002330097a9006c080fc4f001d6080480800259015bf0867e0991a4900001c800408168400183f9204009c0d068c0042082af59000c6080240800fad19db388008080103d0062a8800602e87c003c03f6940046060e88003c0800611930540801a023b54001c0808fad0064ec803e0800a570037288052080122b057aa48044025f9400c018be84000a0803cc702ec08804e0800a6120c13c801e080014b00e4c0807208050ef00a0d4805a0806b05006f48802c0801ead00c0b080364715140082,
  0x800265116e08805c080ac09008260803c0842a3f000098804e0a025cd0000148094087b93d00002480200801ab90012d480760b7438000e02c924006c0801b3700c4cc8004c15b3403380800bcf001f64838e081b64f000e7080060805ebb0002ac805a0801237008670806208097b7000db4801208050930015b88048020f1800e208012c10bc49c81380808ac70010a4801e5050c8003208001b108005db013b65000408024d7001adc800e0a9040001821d1f0004208000e501595c80160216600008d57570000a08002e71b5fc4800c0801051434a54804a09df94b0000108042048bd400780810a41000f64805822ce24021c49b84c05340693fc00bc0801079120bcc80060800a1f00191880187ee88800840801df5118c30803c074b5800180812ea5000a88800a156ce400260a0138001608cbc09000024804408297a10002b48024084f32d0000d4800608021af0ce20080423ccb840018,
  0x6dbf60024e080429700b12c800459369400e408027a70065f4813e1d21b8005408095bd0019b0803808018b916a6e0817808c285700003080e60beedbd00000480060804bb50098f8808a4b1ea4002a12ed5000b4080069d87ae88815c07eb50003c01e808005e0cc8f4003008007bbc28b0c80083d1bdc000608005c95504e08072031dcc0072082492b000d788034080a65100dfb0801a080017f0cc39480640805d41000f3c80960800b6503577881042407c0005e0800d0f0439bc821608046b1002c28802c406d000100080018501bf00814a083c8b900006c80140bb56400a060e3dc00563c5e1801b4080033d08003b3004bf1005a01e5dc0228375f9c006c076a34001e081d51b000bb880082a7f5800ba0ed7cc00069e90f8001c13d7f0004a086476f0001c4800a08014330336d88050935f68000a40d0dc0012442d70003c,
  0x80017b013f5080cc03e1180098165b4800d0075b88000245b834028e08001190432b8836608002b3ad6c5c8126080b7ef001690807c08271cf0001f8800c1034400080080189b039a4080420bbd5d7000004809a0cf0d800741fed6000180274f0003a6f974400120800c2506b62880200934c93000028803602a17c010c080260b03303c802a898a40004273e09c0036080009701a7f0805408001cf08003c7015b29002a047e14002a040f8000620805d31000a6480ca0800e171d4378822e0800fd30030fc80fc2dffe403f80893e4002808003a901fb24800608096a10049c880261fa854003c26da1c00466e7c780024046c500092080220f0eabe48060080076d811fdc81260800b11056840803c0802a8b004c88807c080003b08000590f0db1002a080689f01f734806e0820f75000460801e080006d08000e902ec85407c08006b9099bf4801e3852f000180800097118f8080f0,
  0x85a214005032565400a2080031300c0c881fc06207002c00804b07036110801c02c238002401fad00014080013300c368807c22d790012243207c01de0800089078ff0803006c690006e080085d00dd8c818608003ad544dc8802e0806b11000edc8012028c98003010bdc8005408000a782800080420800eb90140dc800e080050b0042a08024080cb0500048880a26cbffc002808005ad0b235c81100bad0c000a0344100038672320005425c56804f61b282c009e0742f00058080064d05bfe080f8c18a7000481fa4a0003a09d19400241ee10c009c03537c001208000e9015fd880180cb7a800f0080019902b48880120a56cc002017599c001603e688001805c688000e081612700028480960800107135910802e0a77cc003e0801c7303ff9880520859eeb0000e48038302f5c006a,
  0x80266f06f6308032080011b033a0480dc080c4a500963c83f60800665005958804e078624001a08007c9884db8801818bc980060080028303a2f880040ac2c00020082b849000080807e0800125643c64802808004a900927c8032087a83d000190804854fdc0003a0802fa5002724802a080924700ea7880b663fe8c001e08002a108002e70255b10022499074009608010fd03726083b00800c25009400803008044a500442080d008e200000e080238f0019c4802a08027950eea5080281689c0001e08009e30112d48012067ce00060184260007a0802bf309a7548066080285d006ce0805207feb400380806ff7000dfc830408001370f417c803208001f30171e0801604659c006c09b9e1d00000c80c020b9ec00080810a6f0012bc801c0822b830013ec80205ea854000644b8c80010080329f001968804e08014590f5a84800213a9a80018347918004c081016b0011408060080020b079680805a,
  0x81ef0d0002948002039fe800161eed9c004e080033b0800683008d61008a04482c003607b1e001c2c2a0fc03c0080e917000114801417cc0c00420800059080006bc6ddb10106081dec100009c813e029298004ebe6e8400420bcb08003008018b90c3a0880420807e41014574801a0494b000060801b6b00152c80585d872400ba746e8000560b019400120803daf046b50801e0e8eec002a08031a901a720800c0800a753fde888042080bff30005d480a2080175d00244080300399a0000c0801a87058d6880127b89e4004221112000c6995ac401d4080227f00323c832e05295002e4080de0b003518814408549b300004080460800bcb0117b480182d8fc4001e0800a8b00c1388014080047f2cf620801eb35fdc003c05b97c001008b8b40018068f040006080161301041080060802501094bcc802401bbac003208000df08001330c5a090064,
  0x1e99200052081fe53000b948050080095573d95c801c08005cb2519948030755fac00ae95e698003c081abcd00027080d27a8a3400620800371005ed88018080187d018e6880580801bc5016c08809635985c001a4bf6f8001e020614005471d44c001c33839400140800aa902f65c80be08005776ee128850008010e70014788048080ba5f0025e881f208000e9048a1c8058080f2690028d480a205ad20016a1278ec00100dbef4000c04d54400120f9f3000ce2bafe40018020c2c0042080002b06302080122883c4002a17a988003c08079cd0014b0801c0811cf50003a880060349d4000e0800409c23bf0805222ca4c0014080258d0289fc801c080029300de3c8006189a8000363ae2f400300801f0d0d16dc803c01d8bc000e080c013000b20806a0816b3b0001a4801e08008cb0149108078176a600026083c6550000ac8034,
  0x5feb00000220126c00d208ce18300005880821241dc004e020aa8001e08b09bf00003c80720805a95005dd88030080035f0049088050055448019809e818003408050a1005400809801e01000220800161080021d0eefed003e0800859003a7080463b964c00c608bbc21000048807e0801c4b007cbc80300de93c004208018b3001c38803c2561a00006083be0300006c80269a548800840e84c004181246b0003c06e9e800141179500012080aa3b0047cc80161df5e001200256200002080062b00970c806610ccd000f0341450011808001510f0c008018080033d06e430800c0800083080011b080959026c08031990713e0802a02530c0016080063d3a5d20800801c1f000125b133c000a0800d2b0a4178805c471020011e02b17c014a036b700146080651100253481de0803dbb0253f880fc08317a5000090801431eba80024,
  0x173e14000808dc67900005c804008001bb1f875c800c0649d4009c080031d009ccc80c20805d410112e8853808015bb0511f883f0792eb8001808066f5004ed8800c0800511004da0800613fa4c00020802c930609108042107d8c000a5860c8003e082f1f10000dc80360801a05003410800a0331ec0042080014b00f7f88044080445303d670802a08003b301da4c804e0806f4d00784080243d5a58000628364c001c080152b006f6c800208000fb1d1410800c01fcb8001008002f501b8588042082087900018c80ce08d32b900002880a090b02800800802db503d5f8813202506400e208003cb01c4d0811008004fd1340b080ac080074556dd3880500878f800ae512b1c01b0038fcc01620801afb00a6e88076081b655001b24802653bba0001609597a500000c802408172790009e4800608092c3009d208030080246b055d4080240802bf303aff8807808004bd01a868805416f4a00030,
  0x14dfa4002209d535b000018800208119a700016c802208739eb0000c0800c10f7e80026080033700587c8004163a94000c08080ab0021e4800e2f4920006aab1434001808015970027cc80360334b00060080e135000450800e07d1dc003a102a2000360e31b4001e08001b708001c1017e39004202a59400722f4750005021a5d000044d39b8003c08001a370e5d0803e149204008e17ce98006208000c5080069d024f2d00ca080008301f140808a02763c00a8029afc0318ab28a403f608754000140801ac90080c88078548158001e04e9740004b5d4b4003208002337e500080540801f4b01584880300805d47000488805a080183b00aab48082026340000e08000ef00fbb4c03008003fb068dd480524c2c600062081181f0013fc80067a4370007c080003508000f15a99d9003e58922c000a0825eeb0010988044029e4000b2,
  0x8013f3005eac8016080009d851bc8802c0802dc5054a00806a080008b01b7748014083d64b0000dc80b40cadb400a807ec94007c081131d0003e4803049410c003608070c70008b8804a066934000404050c003805a854006638261002880b6e60002802b950009608011c511d774802a080040708004a900573100120802beb0036fc8032af4fc8002209b52c000c08000c508000e364a755006c093dec00061c5798006e080170f00112c802202cdd8003c0802e07000cf080480802267064c208060080004905fbe080080803b23044690823201b8dc0084080032911ab9480080266ec000a0804d2700078080180800a8b013530802c47dd1800fc080008304c90080b208011a700114c800e1cfa8000340804eb30005888006080030500972c801408002d72c6974805235a6c000741de238006608097390002448082100002f0bba588296cde26c05340800683042d1c8054,
  0x80100f00cecc805e1f2780001e0801ee300303c801e0f05b8003219bb0c009608009eb6dec8880360a3964000a080038f0069a88090080091d0c0f1880383d4c48013202f6a4011808040df017874804e09285f3000018817a187d4c0080080eb9d001514808e048cd800c002281800022360140090036314022608000a308001cf04450901a40cd6b0013208043af005094805018e5640028080ca5500186c800e08d080002208031ed03a65c802608017c902cfb08028062520005a08002810868bc800e080189d0012108030080403f05b7508006080b7d300160480544b9d6400f008031430963448024081cc9d0002fc802a080051b012d4080120c22e79000004800c283c640064080106900ba54804403116c001e1c8638003c08008bf002600809051c9200076353d9c0036080035b177fd8801a080007f093f948372080154900f71080a008002574b6b708056,
  0x1fe5c007808005170095fc8010211cec000865b87c004208001c194123080040324480024073d40001e0840a1b00009c800c850674004a1c499800223f725400c0080015d01278c803014280c012808006a1004504800408019ab068d8480ec080025904a864811808001cf00f4bc82a8b3c12c045646da88002253ee8400200cbd7c000a08019490030c08050046820001e08cbbcf00001480340800469c5697c800608071d1006c30800c08000610800083026d19006c08000f107ea808084080b8a500133880204b1678002e08005c90b9dcc804a0800b5726cc6880601cd8a8002a4590d4011808884d100003c801e08045c701399881e808020c502fa88800402fbb00168081c0370004e083fc08002c50105d881ca0801505010b44805406c014001808fe429000034800c6514cc00300f047c001e050548001001c0380042080024101863c8014,
  0x1b21000122703b4004a0a0a60b0000088016080008b03147c80360818b6500036080380d8bf0007204d4ec002a0ba4780022080091d437a5481c8080007104185cc0680802eb102af7c80400ae21c003c031b9c021e080d0bd00046082f8080102b4b8d90808a03888c002408001fd46fee4801e08003c7008cb88006086e7bb00003c806e043fd000584b2280001801cb90001e0812aff00087c8092081dcb900061080180c004000c058e8c001500801a03004060800a8e24d4002c08a40ad00001c808a7716a0003c080653900cbc8803c019f7001720930fdb00000c847c860aec005208001330362108188081cde90005208096302434005808cb1400060800ad90243a880500800d0f1dc27880282a79c8004208382ab00054c8042080017f01464080c20800455005f0c8018068ad4001e641330006408000a708000b3aae8d900a40836ec90003408006,
  0x40dca00042080015b141e648018080052750a2dc805608002c5027ec080120800d03843e6c809a15103800de5da1ac0636080001d080005309a2c1001446bf380358086715f000168804e2c4b34002c080031dc8e82c800a080f8ab0031208032080134500130c804e085f3d50000a08012197fb40028080902300f084800205a848001e08065a10172dc807603e4c000b00598a0002216935c0042019b480042770b8c0044028e640004192564000208000e303b2008060080166900b540802a34016c007e0953b00036080e7670003a480b408008db008bac800632a29000040b20f800140e97e000340731880038082513f000b6881b6080241700fc1484f011f4e4007808015bb01428c80060800481011040805c080010d049c28801208002832180bc800a0d5090004a89adac0024029c4400fc08090c5000514804003edcc0006,
  0x802c930007388014045a40000a0804f870034a4803239ac58003c080afa30007708022084dfed0000cc802a171e280042d4853c001e0b14680048080da7700496880bc0800047090290817e0802047000d448008080e76100017c800a08204490000f0802603e96c0018080016f08004cd02b52d00100801da519d01c802a08018d900df20802c208ef8002e0210fc00360801db3001ec080143d6298000408013570408f080540bd348036e0f265c039004d9ec00665d5ce0016e080045d092374804675bd18001e080384b012d2c802a9f1ea80020661f180030080228500387880820802d1f007464806602cfb8000613f95c008a08045ad049f38801408004cf01177080600ba8f000420801acf0048bc80122669a8005203ef1c001808000fb0526ec8036080024b008aa8802a0830d4900012c803c622974002a08001cd0877988006d09e84007e,
  0x9f48c000e7326880114594e90004c0819585000258804808139510023588008080119b0011a8802a080a9eb002624806402f06401aa09e058006e0926fc000c080416b04a20480ea083712f00008080d00f6a2003f003ed00017a080386f011ff4801804740c009e0804337022a6080160cbb8c0024080075739081c8002cf0e6800ae054e2400428e7858001239d8a4003c08864fb00010c8048215f84003a0803841000dc8800e02714c000c080088310f75480060802bfd004d0880180800fa10029c880a00800a1f03c198800808a4f2d00003880b4080048b01ac808010080006b0a2420800e0800e1d6741dc800653820800368c1bcc004e080206300311080fc163a0800760800e3b07ca4c806e080134f04f5b0801e22694c002a0800dff05cd20800c06edc8005808e202d000048803c4b4fe0010a080ef9f0009648138080b49d00132485da,
  0x2a3210004a0800511235fe4805820bd04005c08346ff0000c480a8086629b00008c828e031fe806e828f4e800060813729001d7c8054b53e240008235fb40030080156b05bebc80160fee98002a080013d013df48006096b9050000188014080266f00a58080240f5a68000665c0840046664c2000142d3a48001c080008308003470939c100d2d92fe400361d409000fc08053ab0032e8801a8415d4001e26a3b80012327dfc009a0edff0002a0800977191d3c80743b35e40018043024000408398e300057c80741aa724003c0801d35010b7c817a08007c306f1b880a801f47800d00812ec9001668802c08014330057e0808e080846100134480d2080060d24b2208006080135d1ad90c838c0803235016504806624dab0010c044ad8005c02d0a00046098724003c04a57400200811015003724801c41ae4c0018,
  0xe172400d80801d8700172c80ee03b7000002080011b0dae3486de08079d9000340801c07e7980032080259300a384801214798000360800e872fbb14805803a1c4000e08018f5009ab88058ca0db800080351380094c6c4e0004808000f1017610800c0800dbd003ee8801408016ed02d8b080300800f5b0356b080720800da30013dc8022080015b01e2b880060801fe700c4bc803808004070800463011d6500120d9f88003408002f9772e0080ae3ae6240032080fe9f0002c0806a0802b4f00d2b480300800c1108772c84bc08cd0c048c08016cf06a71c806e1632e0001808079670012d08054beb2a800100805f8002008116dd0003e8808a05921c001608001d3044ef88014239b00001e0206d4001208089270005e0800680769400240921bc001608005cf0044a08042370df40036080089f0036f080321e6ed400246103e4007c04a67c007e,
  0x17e24c001608058f10014b8808c0800d8b0caa2080d8091ee6d00001080b47ef3e8029408008a508116080109d98c000140801ff3085f588012c9ba2c021001b0bc004e52ba880010080808d016518801208468550003b4806210a450001e08000b329d664801c4cf0bc00d208008ef007b7880244d9430000608a6c8d00003c800cc60d140042080084104c9088036080025f01adb480080801ab1004a74804e08012af2f849080180800b5d1be8a083640801aad057738813e054c6c01380809f6100c6fc826608006850025a080360a3054000c1dc75c0046bb7d30008008001a502a430803c58b2d8010002167800cc08001752a78c08020080003d10fb80805a03082c000408004eb09b2ec801a080024b202b50801e085fe8500008c8028020bd4000c08286150000848002081ac350016b8801202475400101d99f4002c025c64001208004cd004498804e,
  0x77ada0000a08012af000d14810a1e0a58003608008dd00476c8012042338007205be7c004008001510275ac832008477970000ec8126080d5b50005d88264080e28700011081080818fb9001be0802a08000470a2c74801e16eb3000a00800371012cf0802608007cf0038fc8028263cdc00023c70300034081b81700058880060807db700036c803c24033c000609e583d0000188120111ca80074080f4db001c3080f603dc7c0028077ea40060080049301d394800c080032b00c714800c08018a719025481b60800de7002fe882a6082e32d00047480960792c0000e7551140060253ec4011a080086938d7d0809604295c00240805dc100079c800c085d931000154801c30bb4401a00801d53090e6c801e08012710301708010639570007a080006103d3e4800c0583240010080089f00b61c800c87b4cc016e08010f300a170811c08175850003c8801608016b527dcbc8074,
  0xdacc0007e0eafac005e2346a8003e0804751004d0c80a60803c890030c081cea0c77c01d4082ce1500012c80bca42f3c007801af24009c0b1aac01c2658e3802a40846e2f0000f0807208022090ab5c48030080195100b7b48002082654f000a488010319ae800720e712c001e0801d23069288801a09c25c90000148018ad43d40018054f040010080016700a134804a049b400018080f5fb000110805a081195300073c804601e21000240800269145bd8802a0800841002bd4805408018d9006bdc801e1d69d0003c0800db70380e8801e0817945000d8c80ec04496c00dc080020b08002a1032c1d01ca0803acd0021888390080089b006d8880d60803c11001a4c80baaefa38009608004d500cc24800243d098002a0677fc003a3140400096050a6c00c63ee068002a0808f9900801c8042025d10000e1b32ec000a08000651320008050,
  0x624730000a6ff02400140804409018eec800a0850e2b00006080240802acd002ad8804e0882ed900006c809c0951e400e6265f28002a0800d8b24764c803c084509500049c80beb3a150021e0845caf00043c8070080036d01535480900803551001adc82f4069324002408087a100021c80fe08020c31446e8808801b37802e208011690bb3448006b45ad8000e37b8840016080003b13c0e0803296a03c000c08017d513f79c802402dc640010108f0c0042080007f17c7a8804a080ae9b00040c807e0803847008228800a085d6b900003c802c1e847c005a08651804424ac4cc00780801237038b1480080ac754002a080179f02ca508120055070009c1d8ec8004c01f92000a408004ff2370c8809a5bdfdc0132080035b2451c0810e0829c470003e4801821f114006e022ce8000c04a80000882e68f0003e0853611000044805a,
  0x80009d3477a4800c70e32c001e080008b49d1e080100952800032081c93300007c8006080044f019f10807299f20c001633450000200c3bc00034080062301af288006513b6400b608006d304586080241c8c38025c0803d330022e0825a0f9fd4001e0800233454670813ca73e38001408099ad000b90800c08012292e7e4884ae0801a030031ec803c0256d4000e08001c101dc3880420805b3d00161c8016530b68001e12f41400240801d87096f548014080010702800c80600809a9d00c2d4800a080595d001ed8802c16cb400016080337f02db7c80da08016f71abae0815a4bda1c00ce081458d000d7080cc04adc803e408004073aae30801608205ed0000fc80480802a0100141c80960804a450306a88008738c8800060fd6ac0004a5057c005c0800043045b5c80723ae8a80016080007108000c1049f5d002a08106610002b880961d2d7c004e1799400008,
  0x8035650009d48036080cb9900070080880804adb0016b0800208201e900053c803a0810b89002568800e7c2cdc009c0806c8f00098c803602b378007624afa4005a08001af0090d880627e8c240024080062b0042ac8040180000728002cc00e0817c650004d080340800509020358801201ce540056b54d3800640800dbd12bd9081ec875f28019a08003cb3a528c807006bc040218037c64000c01cf0c003ad147980060093f1d5000018804e1655dc023a0822a09000138806629cc9400380807a570006a4802aad1f28004208002ab0ff5d48010080076d17e4c480e00800ffb014734802407b34c0030082f74900007c813e08005e70380e080b2a4a9b402cc0e9f9c001014454c000e080008b026758804c0870f00018080038b008e208012080219500780c806608024fb058bf0810e061cd4037803090c007e08069c100bb38803c0a8b70003e,
  0xd9944003c080018500b3f480e402925c00ae080096b25ae9880180808ad70006d8800c0804a0f00bf40808466f498001a0800c9500e444809a0800eef3df2f080120800851076ee48210408c0c01a608013ed003340803c04b7a802280800cf70021b881f603420c00da1a03180048021148003c0807d3f009f50800a0a4cdc00060800a49005eb0804a0810b790005d480c62c909000064eea04009a080c719001ad080b03889f0000a0800e2700174c803c01e624004208002a10310e080380804c8d000f508046081381d0001a4808a080356f002d30811a080005308000b3133ecd0062100001708000590c19b900063cbf74014e18a4100002078424000a08119ad000ca8803209da1f7000014801c080062374289c802c01bca4024cae3454016c0b736c009033ceac001a08086f50009a0803001cd800058870c30002005095001d8b6b260013a,
  0x1d6c407ac08063c10002fc8054080096b049b44803401b18c001a080152b0099e8800c08000a708001250ddf01002409f6303000008808e0201fc0002042ad8000a080454903051c8048095b8bb00000c8014025b1c001c046cec000c2d737400120803aa9062628802408002f9011f70801a51c22c00100800cbb004d1c807a2072480082080016f06c8c48038080694300151c80280803df30005ac800e0202a800160281940032080876b006f58803c025ea000ea081429f001ebc809c0803f3d006184809a08002bd036c6081ee669c640498081a05f0005d48162c0c610000637375c0018080298f0aa8c4802e146238002a08069bb0038f4800e5404b8005e70d1fc0002080b14d003368803c7cbb900094080157d264d68806808010030023988010092e18b0000188042097efc0042080b46b001b30800202848c000a1ddd08003c0800419008b20801e,
  0xf5958007e0839040042a744c800c601dcc4003680e41000660814107000684800e080ba790003388034080010f00d5c0801e01cd04000204c480008a68978c005a049778001cd01b800188082cd1d000b9083dc4fdad80014387ef0002e08001f3018c3c80d27dd030001208005fb00579c802040da1400640cd0740042521ca0000c080013d00dfc8803c0800b030e5e3080f657363c001439f0ec00a00809b2f0002348110c7eb7400e8034d1c00089ac2d400186a229c001e34f8b0002808002a508002b3009841001206a23c000808afd4008a08003e50388b8805e0c8e2c005050f954002a08004a907fb38809a40bccc000205de30007808023d50957e08022081ba15000084800e01a8c000de08004b1019064801c96aa4c00f6076c20006c0800c5b623f58802a,
  0x442dc0012019e280430023f28010e080178d00189c803c9d17b400321c255000480877f450000e0800c06ae9800360804a45003a6c80660800059052b708034377b08002032f7c8005eb1bea4019a01efe800dec0fbd401fe08003972e07c08034080202d001848801e04ddfc00240520a400247b984c000e080089f4255d080060ad8c400e208000430c102080804b88a001aa080cf4d002b5481da33b9f800de077d4400fc029a94001c034f440018026874003808c2521000014803a0545e8001e081b18d000d2c800c08010b15558348030a0be04003c097c2c00547e8154001e1200a8011a080033b9634a481e808cb8df00002c802a08029230059f08058023d0001e8028e10001c3aab980036be87ec019a09d9480138441e08012c081a02d0001708004,
  0x8006f109f3a0800625ff9c006a0802ce10a8cc0801804eff000180800449045de0808c0ad768000a08004c152fbe4804440a07400160800fef001c80803c0800f25001a288044080031d20e180808a0800175038894802e080490006036baf0000c0803c1f003498803e04165c00c60831c610001f0800a25c65c000c0802291017664800620000055619488018825b58002c0800f17003a908048548da0005e06522c000808003130257fc805808026b30015548030031e9c00180800cfb1af154839008002cf00528c807204b270014c0803a0303ac7880b808013430042a8829a3fb0c4016204f3b0001208001912b9d948020082c8e700039480540800dfd02624c8004080068352e7748092080141b00800880040823bc1000810805a06a1f4005c7de0e400060f6658001608abac00320b4e78000c133ab000240801c1304346880181112180006,
  0x8002330668c4802a206598002a080043f0eb4f480420800dc906a710803208084ef004ab4803c080153d013fcc800c08015c110a0a4800c0427e40030080059300530c80120802a970497e0801e08fa4f3000034804882337c001e08f4f090000288262080ab730007bc8018023dcc001408001390ed32c801e0800c11011480805e08058a901ac4c804819bedc004a08046430043a0809488daa8019a08de6d700001c84180842ceb00003c8062269db0000c083d87d0003e8802a01d1ac00580870b4001208009e3035c1080180b8e60001a3fe504003c025c7c003c0b8ff4007c446694000c0801dc501f7dc8060080bfad008b74802a019e18001ad490bc007e08007db0216c880b80800dd5080aa880360622440002d00988001c0800da3004ad0802a0361ec00560801edd067bb0801c0800b93005ef8803273101400220800a8b0623d0821e080550d009c1c844a,
  0xf19780030081c9c7001c1880420dbf940012080013348875080420858a09000134803407e14400782a0fe4003004982400a2080059f64f0508044080812f0006988040a07bc8001404a620001612c27c00380aee84002a0800e8f00ca1085080801f99001c2081d008001075077c0821c062e78000408002e71bca80804a084f04003008000c101b47c801804e1f4004e080775901a140803a0224340030080015d0294fc802401f0ec0030080157d034e6c80142026fc0006be1230002a080096b00f33480120f90b8006a08005c901cb0c8012080365904086080141068880006080243d00155c80460baf60006601f89c031ecedfa8002008589970000288624080546b000d908030082df650000508028080011b0800455027ba10008080586f0020508028082097b0000c08024080a18004e080017f02000480120aaf28002c0318a00022,
  0x2f5f80030080188506c6188032080207712b37480720dd930000c0800d69390fe8807c0991e00014155f3800dedb9f5c0004ac755c0036080006b05dac8800e01ccfc0114080206503e21c816e08463030001e8830c0209500208080077300f6c080904f54e000327d7f74000c08003ad45a36c800a06a1d0006c08006a300226880b0065be8002e080a1870053ac8096080026b00c3f0803c080029303c1688194064310001c080b8af000588801e081e22300024c8020acc4b40064080fbe30007d4807403857c004608007450021c08026080775d00022480182b5344006608002d700d898801c3938400078080030500b3d08012b6afe4009604830000620800edb0c910c81a8080010d08002590bf88d018601b1e001c4080139d0012388018041188004843f8c8012403b8500258089fa0000c078fd800320857840006,
  0x8016752c3de481b211e62800b220e0a40612080092f079500801860cbd0002a08028c00080814831000284800c0800a7f0e0e34804008013df0013d480b0080685d00238c806c081a7850000ac805a0800b57352238801e08003fb015014801e666e90001803d0c0001e0800977155cbc80a2025ac000287b42f0004e0801c2b001134801e019bd800260800c11003e44808e0837243000570801406405800c618d2740058083db3b0004d480f20801f490ad63880340adb80041a0254640032580798002408004eb0060a0804208008e9003c7c802201f308003e08aee5f00006480be0cf4e001da08096c1010ecc800e05b4300016080eb090005dc8008084b1b70000448006081ec3b0003288012080078b002e8480120801915000c80802a1e47fc000c07a974002408d6b2900001480b408002513f5e6c8034080084101a934803c7ab74c016801bbc4004e,
  0x80050b407b28815a02e2240026109588000c080059305b3708006080057701642c812a0822e31000390800e08025730c93dc8114138394001028c02c0024080009d23d0fc802c08013eb0014e4802204c9f800180800647009ac880120800097023dfc8014019b04002202aa6800540800be92a1aa080540801c2d0229f8801a08038d70005548018080069d7ef224808a080010f040d8080a0079a40015c1b06d8029016e4d801b410000070800047891c0102d02d8160004e05ca240006020f280068081df77000358803608c71a7000034804808097870005fc80100801c45089ea48014095820d000014801c081952b00018c80144a4cd40010095514001a9c62b0002a038ffc000c081bf37000934800408001c1035cac808c08183f50009bc8048080bd8b001144805808001fd174c84807a0809a13000910800a04ddb4000e1dcf00004c08008dd2213e880d40386c0006a,
  0x8010f30b45408006499cbc00c014b02c005a08003f5004b00803208045e300157c80046395dc00560897ec50000288108abc4b80064101f700008462b00017e41cb2c01621e8640054608039cd004554801435d58c0016024ae0005a08a26400020808ba900f658800608053f500298c8016080152501b9908014333538000c4719d00010084f1d5000030800608499870001d4801e0823641000108800e38b21400ca08053150046c880f0462cd8000e8f6df40006080490d0041f080660801a2d0018dc8118037a7c009608339ad000408805c0802e930034f080180814327000800802459a2d8004c080013d0800295024721002a04137c00565f52200046080038b0126cc80240a60b9100000c8086116cc000fa03774c04dc0806db700c16c801e0801c3d000838806608007ed05be44804215b8780004037b0000a40809d2d001a988078,
  0x35428002e0808b57013404802602a560001649bd5c01ca7c4aa0048447761803022e7d74007007dab4006208018df04805080063cf094003c03e0cc00101ba56c00541790c4004208001b7043da080020239bc000c215b0c0022071280003e0d730c001208017090048a080524889c4004808533bf000054802a6107b8005a0545dc000608059ff00061880480741d80092c0241c00540b71c150000048016080191b040e30800e080004799c1c48006080139f31ca98802e0801e95029b4481fe08000a308000f12ab611000c04ca8800380808b91003c98801008000a7020658874008efb3f000028801c080ba5f000810803c08001f7016068801e08096e5004ecc806e0800329cf75e08006a6dc74002e080184d114e28800208a48630000a480160801da7032bf88050648038000a080064909e5ec8044080035904c76c800693e4400040,
  0x4d99f0000a0800a8b0077c4801e2d7bc000540816033000a3880240802af109c090804e0862f3300002480a4080161900158c80100801ca3007b9c8174082197900012c800e1cac18000608003a9006af48078080580d00080c80302b7be40078080068300ddbc8048080010d022a248070080005928e5ac806e3dea90001046bb70000e02a52c0046080093500aff88002044c6c00100800af3271f8c804423ddb40048080006d46481c803c080055d0035fc801608375e50001f880304d5b48003c0537f0007a0802f11000fec81f0994e840146080010d143150802408008db181e8882100805ea5000928835e08001a500d6ec8036439740002408188050016088018081212b002838801a0800c4110b0bc803608018b901b428811810a5c8001e0812ce5000444808c02ccbc001c410ea4003c01cf2c001e13e7f80012b4b61c00080801b9d01a204800c764c9c0012,
  0xae4c00052264f84003e0283600088080eb810000f080a20800d130467c48218080074500fc74802a1f4fc80016080159b0295ec80140801c450273dc80167c5bb800562025ec001c0800a930017f4807e08001d30627a8800604563c01040820bc900060480f40803095000f0c811cba4d6c02be08700e500002882e8080328d01d8488046080ab0b00cbc48042ba3d08003c08001755249a080660801bd1003a7480568109680004080083f009de0800662841c000c0805213000b7c80aa080a6ff000398801c0313b0000c08008e906b418806c08042d3002340804808036f70004b0800208003c711fec480520800199098088800e082857100096480be93dd10004a0d9e5c003c0a7aa400100800b1b004e3c805c080173300f85c805a4152f80018019dc8010c030f90077c08078d30016b88024035fb000040806c29016128802a067d7c000e0844ae50000e88024,
  0x55f644000c08007e1d35d2c81044cb6ec0184122bd4005008789310000a4801e019e580010cc7098002a05dd2c00304c3854002a621600003e04b97c00060551f80028080674500e9b880d4248d80000a90eb74003e0800647026b7084240f00d8021208003e549e334802e08005952e2b58801e01a58c001a080015b011588801808000671c43988004080026b02d180800608011450879cc80140803b4501cc7c806401cd94001e2f2c98007a080188f000dfc80120800d691e1250806009b6b0003a182cf4001221bad80020074788012408003d10d1850820c24a288001001db38002405f91000500802ac500113080120800e87655034805a05942801ead6c32c00ba2f325001d008013af099a908024084a0b30001a88078080cd9f00018880060813b79000eec8018862fb400ee080085f6ecfa08170,
  0x800acfa67e00801c0800161080040f017e09000e0800eed00154c806c02e30400f6080028d059a68801003d48800600800b1b03202880a2080112700ab6c8048b36e2c02600a32c4002e334f98001e081126100450c80de082db350001e08018080538100153080800800e091619508160080048b0bebf0807209c544500000c808cbeff34029a0800665017600802e0801c13061b0c806e08001f7051b088034080cb3b000a208012080d9810004ec800c2e86e400144c60b400766f9870001296f0fc008c08252f70000c4801e08009a901b6b88004418d1000202a6a90002271bcec000c100003b4e555c801808010a502868c807808002f9029d5480442033a400340801c551d4c84804a64475000d2080103f0a6fac80a2161458034808000f10213b8812c080038b01018080d208030230051a4800a08029030854588048080008b0222a880480808ebd0055988024080060dceee60803c0802afb00106880de,
  0xa30cc00160801d890013b0805a08027b90c8c9480a20803067002958800c0800013180000800e089b9ed00007480400803d2d00c4bc807a08041ab0005308504057c0800f408012b300228080780801a0502bcb0808c41103800101cd4d8005608000e908001b1032e55001c080819b004ddc8020080c719001c9c8004080013d03a6a4801e0b93d0001e082f77f00005480600e385c017004c4e40010d6053c001a034840001005262000c639735c00c80803be30076cc801607a41800500800277016a08804608001910156e480440796f4002802a3e4003e0bf248000c0197c00030087268b0000a080220807861002ff48144080038f57ca44807a08002c5005aa08018080a7590053b0852e080010f00eeac803c65719c00281c02b400140231f40046088a071000078801808121570003d880780800fa73fa8a88072980afc001a08054a9018020802e687c840002,
  0x7710c800046103b0030213ef94000a08003d70bb9c88038087cf8001608010690012e4803e08005d56601a08010080051710c2008054745218000602abac00cc081027d00273c800e036ce8001045a18800bab44f74005c08044f900298480b208001eb047fb880122142fc0014080045d01aad481500814be70001b48100080007f08000f15ff515001e03174001a6049f94000a4bd92000020c9cf3100000480720d7af8001e,
]

theorem S0 : RSFrame.seg 52065032000000 52065032998064 0x451440000111550115400115510000455451015451114514400000111004411004514400554404400004551000440444411111004510000011451550114440011110110015415511451004550451114550110451004404510440000011004440554551040015515054555405555510514555455555545554515551155451555555555515555555555555155551554155555455555155451555455555454551455515555555555515515551554455555555555555551551515555555415555555555555555555555455555555555555555555455555555555555555455555551555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555551515555555555555555555555555555555555555551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065031991808 0x0 D0 7572 = true := by decide +kernel

theorem F : RSFrame.finOK 52065032000000 52065033000000 52065032998064 0x451440000111550115400115510000455451015451114514400000111004411004514400554404400004551000440444411111004510000011451550114440011110110015415511451004550451114550110451004404510440000011004440554551040015515054555405555510514555455555545554515551155451555555555515555555555555155551554155555455555155451555455555454551455515555555555515515551554455555555555555551551515555555415555555555555555555555455555555555555555555455555555555555555455555551555555555555555555555555555551555555555555555555455555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555551555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555551515555555555555555555555555555555555555551555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065032 * 1000000 ≤ n → n < 52065033 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065032000000 52065031991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065032 <= b) (hhi : b < 52065033) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065032 52065033 RSData.cov b hb hlo hhi
