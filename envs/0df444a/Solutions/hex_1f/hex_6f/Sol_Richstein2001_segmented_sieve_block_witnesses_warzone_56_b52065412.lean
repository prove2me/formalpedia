-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065412
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:35.961219+00:00
-- url     : https://prove2.me/submissions/3cc5beaf-c522-4be6-b957-462bb8306c71

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065412. Every even n in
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
  0x8002771c929c801408000e90800283010325003008043330013fc8042080023900d4d880423b9e94000a144420002008014cb0d05e0801c08000ef58c3988014080c8ed001cc0801c08197270012a880fe080571f001754801e0813e6d00121080062f6474001e08040b1000ce8800c0228d000220800aa93c7434801e0261900012605d0c000809642400be08067df00ce40801207d784007a84a19801e408008a5012ba085e2080100f0a66bc80c8115f6c006c08002dd37b85c8018080032b0abf94802a0800071219bf0803a1800011143f4c8030080063d10feb4801801e93c0014789c94004e08001c100b63880482d9fc8000a27b004001a088d04d00005080220c71f4000e0e71100024080258d0017388006d92b3c00520804ac30074288012b272bc00c0082f1c100024c800c0800c8906339c806038e4c4000e08000470d0ea08010169e0000a801cfb0155c,
  0xa30bfc001e0804955000510803008016970d49108092b249e40048096950100001480340b3814001e0802a13000c48814008028310143f881d208000830701648002080059301199080e8885de000ec77bce8017e01aa54000c047cc400020800d01034f90800a2e0b84003808042550003ac80360806dcd0005c0806a08008e90345e4801e0800abd001b30802a07058400840800dab1babb4801a585b60006408001b1097c988036070bcc005408149f30007ec80b008000c5bccdec81c239cd60005808178cd000450801e0808c0b012bac801a7f67c000100800137577aa081c808008bd00da7080182c5f20008a08001915c5c5c8044084f44008a080349d000a30804c7724e800420802581008a84c48c0803a030038c4802cb2e8a4002a0800cb9003110808a08000670800241065705002a0800c912dbc98809608000f101a324803c0538040054080142f24583480120b55259000008803a,
  0x8000f10e196080120800c6d015bdc800208033d307aaf880160d08b4002a08002330305b8801a1723ac0076080700f000c18801e0805e45025b3c803c080d9d300512480ba0830acd00015081f4019768004608019b5001f14810e01d0a00044b407d80024082068d0001108070080051103f750800c49a32801be0eef9402da08597b9000048800208002e7049da480a8080a6730001648036082c5870005488046088998f0000e4800c080268f001df480120865459000120804423c008001e049e44003c08015bb000adc80b80467f4001a183f80021c0817f4b00084880c6080050302bcf4805e080033d004e0080967e450c002008002e3007124800a08006a36b6880805408d32b3000048801a0802e5b000a0c800a082925d000750801803fba0014a08001150140f480240805f110223d48032d245a000be4eb0f4013406d73c0132080202902837880160805ed9007fbc80844378a4000c,
  0x80387d014d0c800209f578001008000bf09b77880180800fef0015a8805a08002ef0b76b4800c0e0dfc00361de5900032a43b9c007e080033508003a901e67101b40db94802b208010790e9a848320080472f030c8c80301604d4006a52be10000808002d708004d5008f010010080319102592080200800ce5398e60801c3cc3d8001401a140008408030b900c008803405a75000020800c9d024fd480060801b9d09ed40806606857c00100801bbf001224800608005d1003348800808005110a19a880060ecb24005402a6c4010641b1b8006865027800a00801cf303e8f880a208032290050dc81ca50d8f001ba08003fd009024807a0a24dfb00000880060806c6501c68483e408000e549cedc80a84040cc00c40d6fbc000608000656ff2d0804e08007bb017c4c80020800a130af810801008392b70000f08054080d69d000d38806202d28c001c046f8c00360802ddf000ea08060,
  0x486480062080085f001b04801e080753d006e38800c051130005808000d3b247c080020800d010166fc82dc0800c8300140c820a08ad30001cd4bed800c0097ff150000188032080144d0483f4822e031c880046025f1400421852380084080010f08ade080b40800335037a2880480802f51047628800c080100f009f9080120801279013c748024d419cc00140807a27006c1c80420800829003a18801027bc58000c081b09d000900806608003ad00537c805a01ff800014088c2af000088801e0fdab40018021f14005e080099b011430803825ab40002808271b7000210802a06219c00120800503120618800208003fb7709d480e8087d2190001748084080028300ebd480a808005c9002de48060ce4e04018008003d100509481160c59e001dea156d40050029084002a0aebf0003608018a706022480128f27e00024099c68002e0801e170d6af48060,
  0x92cedb00003880f003eb58006a0239c40096c67c08003067549800200801e4d003e08803408001e7094e90800c08007eb0dc96880181bae7800240800ce30063c0805a023ed4001a07d4380372785ddc002a080010d0800185013ca1007604cb0c00480e13b400300802c350018b480062687580084080060700e970802a24aefc0044080029515eb7c8030080013dae499c822021cf54003878585400340805a9d0004ec80e60802fed0009b0800a080ea5f0023648032080b10700435880160a420b700000c80140812db700085480960815163000ba8818c08005d5056f00807016c92000300213c0002c08123dd0001a8806a0800d3d0cc7ec801408000470800133a259fd402405a2ec003a080c289005fd080260e91ec0184082667b000e3481140801ab11ce024817c01c34c004c18fd44002a05a1b000a20870f55000024800e02dad0002a0800b4714602c800a,
  0x80064d050ebc801e080017f041bf880260a9d44004e0a2ec0007e87b794002405030c007206c0c8001c225c60008408003a106fe588014447a10001e08012af0037ac801c0805e0d002eec80560801a930010d0803c0800089080033b0522990036080d2650037cc8052080085d00a4588054080006d08000a33e9521002008006b9b57de0801805d2b00024ac09180004080016f013da08012080079d002ab480920801e170bb3b88048080121d04bb1881f8080b47700072882200800ad905b0c88158029198009c0801517026bd0804215397400041658f400241ce4ec007e080b7d1000d2080180ed390007808001cd1f41c082cc08002410110a8801c08003350209d080060805aa100555c802408235cf0000b480541cf974000e080160f18af188018089e28000a027bac0008080552b0023148016187698007a1b3694001208001f308004a300754100de0849ac00d208773110000208294,
  0x91b073000010808a107b24012402067c017c080083f5ef39c800a20d8b800325797c4004c3e91fc00d4080008b11f6fc80640a5ce4017008fd1c014e121f800012083d1290000b48026080189b011d10803c8e05b800ba25bcf40012bf3e00001c08150350003488068030e98001c3129c000b61c683402e008019990d56248110081773500041c80dcafbe94009c06177c00060820717000678805615575c0028080076101e1a481b84c4e240144c9d454003a08183cd0019b0801208004bd01898480aa157ef8000c4d678000101f0020005408000f1080051b018d39001a0800d3f07cacc80c07d792c009a080007f04da908050085166b0000d0806c0694a8004ca031400036d8b0f400200801f4904f94c8040080004f080010d8ef615015615c7c8020a0de90c006c0807bfd0012fc812c2c59d402a0,
  0x97976800a22fe8bc002808046c70107dc8026b4d838003008059750003e8800a0810be5001f2c80120807f390058808042080f56b000d748006080e5850004b080140801241001888801c5c5e30006606a914002c080aed100025c8064063c84004e08001a500f378801a080052900863c80705872bc006e11bfe800c608002d71164dc80a20447c800be0801e250707c4802602bb8000880800d3d6a00508042080010f080018507577500de10f47001464404ec01c2096b50b000020805e403dc4002475da94007e080013301c1a080300804be5000cc0800c0803c89000dc8805a01b57c008a04caa001100881d6d00004080220800ef90c66b48072088a3c500004880300fc918002a01cd1c002a05d03000065913fc002a0815fa7001dd0802008011f5083ad08078080157d0b4b00801e7ec1dc00640696fc00a808008f902e6ec802a3750480044,
  0x8002c51da3108172825ffc005c0804a89001e64851c033f1402160807efb0027d0811a0805bb100187c80400803d2d00068480180c0c84006c08006b91864ec800c08007450855cc801e080110b197ac08060082ff57000a80800e0805dc700190c802ad36f1000040816c2d0017288006080571300060c80060809665005eb0801e0ec784001e0872e450000788008062968005208009d916e57c800c081036300087c801402710c0048cfaf0c001c0b9b44001a13e268000a23f2a4004808000290800517122b2d0012590f40000c087f9d3000078803c08003df00bc70804e0800469045bf4801e171558000e080096b69ef848052080038f0198d8801e080003504286480421dc0b8007201fcec004a329120000a1347fc0092080015100cc6880240806c970004608070080006d0dc8008012080341908e9a481b275d3d80088080094313d418808c40975000de08000970bfa4c84ce,
  0x64dbc0016080004f080011926c0a140120801993000e1c800e081e94d0000e08064080335b044628800804f8f802b602ff04001a46949800700809b77003738805c080283d0010f08042035b4c000a08117df0046c8800e05c11400125df6e8002e08015f702b44c803808c8cc002e08000b3080026b09de91003e020f9c002808000df01335c8002844580000608009e30100f480f408012290e0c4c80300807d9f0067ec802004a53c010c082a16f00042c82c408001afd020b48408080128f000ffc8006db309000e6019dcc0016080037703e418808cc47de00004058ba8004a0299a400663ba08800540800125015e90801c332208000208025010c208c8010080015b00ede480020805f95003670803410a5f8008608a900f00004c800c0807140046080061f09b118810408188090005f0800c08207e900143880820800071d69af480200802d89000c64806a58dd600008,
  0x80010f080015d0283ed0006080052941949080e416d4a800204d31c8008a0800a6f00658c8010331f5c00e60806d930014d88004080bb3d001bc0801e0807d03009da480301e0f3c0048514e84003c02b5b4003c7295c400060311e8001e037f740018082b97f00027c80060800599002be0805008006fd025700807e081b89f000e1485920801b410409208072a8c6e4001e08082bd0078c0805a0802ea300081c8032080072700c208800a08003a1004f2c8008672b840070022f140032d93040016c0802135002e08803e080015b011134803ad016e80020151be800e808403d900004880320811d65000224801ec3e978002868dd6800060800125017f7c801808002f900ce64800c161a54009008b4689000024800e0854269000088801e024104003408cde4000608016af015c4880ae78edb4001a5c000800780800b7b00c1e8813008074b9003fa88446,
  0x474680002a0c7c540064c8dad4000208015c110f3a080280800a3102385080841a98f8005a08431ff0000e48330d4a60c019847c3dc003801ea9400420800af1008e3080580a87200006081cc81000204802408015370033cc8018893b5c0014080033b00ae448006080009508000ad022da9003c51e7d0001208041bd00079c802e08115e7001a108026092f9c00ac6a673400803b27ec008a08085db007be88066080017b00c8ec80c00800d1300562480580804f2d00381c801a07b53800100d27380096080065b00356480926fa798055276be54001208008050046f0807601a574007401b1cc000a1df3b800367395540066080153d0071708030080071fba843080241c3db800240801b31005dc0800e68ed44008208000671f0ce0801e23eeb4002c024f74004008002e700b034803c045a44006e1df1f8002e,
  0x4443c000c0801f670077c4803c080195100e04c805a080da0f0025f880140800bf500e65081cc080158f001068802a08003e50b3d5480c63946f801d008016690cd5f8825c2103c0001808001b709e010801e0396e4002a080003d082b0080300800f430179a080320803aa905b654800a0808eaf0008888038080026b05d9c8800c02c1a000ae606b54011e080045d05e4e880aa0800d8700224c802a8d3fa000280801f9900075080020802987003be48078c6c184008a0808fab0010a8807005d85800800808d29011858801601b804016e2ad6e00048387090038c083489d0001b8801c08019b104104080a206282c00bc08027c5044b6480360805ffb002c688042080136d07195c809c084a66300003481542458bc008a081423d0002a0802008eb23100002081260800161019d24802837c34400481bfd8c000203bad00024080082900a6e8801e0803b5301121c807c01a79c001a,
  0x80060d00250880e60805ced02777c800a0800da304f5d8808c06dc9000040804a6b0004c8809c083869b0000f08026102464008e080005303cca88030134928007808005150b4b88800e08209b700046c803a0800e21001ab88018080059f007848801a08015d702b4e4801e026908014a03238400e4084aa4d0000c4804c01998c000e11d9c8004608002ef013fbc8140080a2c50001b4816e0813e0d0004308378139dc0001007c320002a09980400800ff22c00041c520400a80c19bc000808849a300001c800c12b204001c0806d2b00036c80de0800b031cf368805acd896c001e0800cf7525af880801e31e8000a0802db3002bbc802a08004ff007f80804e080402b020d0c8128731e4c004e0533a801500c4138005a01bc7c004625d8c8000c509100001e23df0c0002080010f805f4080ac0817a7d0000d8801e0800bcf00294c8018,
  0x805f65000cd880020808f3f00134c801c080052700705c802a080038b049278802a043a3400308e2c54002a08006a302eaa08128080032b009bb0800c08001850148488040081bf790015d880560808821000dfc815404f2540014090326b0000148016085cfed000030804808009c7026580800695eb9c00360efef8005608e17390000148052080071f01417885d808d411f000038805a0804ce7007a848022249ab0003e12b2ac000a080127d001f808006180001319eeac803ed360b800127e771400a216ff10003a08050d5000a8c803c0800b2d08ff34806c117084003e08014b700221081060b934c002002c284007c080076d5489c4805c542c5c003408ce5f7000024805c080075128d77c802e084e20b000078800c08a4ac50000c08032080309103f07c80c048732400be081edfd0002a0801eb30d24006e08005b324986880b403dfa0014a0220e4016601ae80015c,
  0x80055101b54c804418fa9c0034080a49b0098048066080134504b5888054080023b5b3e9080140802a9d06b1c88004023d000006080a247000b1c802c080065b046b64808816ce540060080a6510002c4806e47b330001c04eb28002408031c305a63080240855ca90000488014daa100006a08033fd0215ac815801dd1400cc037724001e25c508004008006f10bfc8880240800d4f1a9ee080e008005090048e080880801d63141cf08048048a80003c0869d2d000168805a080230b001194802c08992330000c481c0164d0c030e08022630021e0814401dca80022042bac001a30cb200052083f01300003c80cc2e716c0024021e1c000e084c400076080051508006650031d5000831d7ec0034080016702a2f4806208004555ddec8803408439ab00009080ba080033708003cb007c5d003e3686c000460ffa8c008608043f100fc388042080b6470005b4803c0805abb02e504803a,
  0x66f4400be08000b3240090800c092678d00001880140893da9000110804c08074890030a8800c11a300008408043a500079880080806a93000578806c0801fe707bb5080c478295803c608020ab1372d48002180002543c028808eb02734003803cdfc000c0805a9500bb3480820809f43000510802422e3a80084080003d080008b052801002c09aaa8001e08010a3014e34815c080135700181c81840243240054080093500342c806008079ab0021848032080017f00ece0802208024dd01410c808c023314002401a98c0012080457d00977880047e6a50015e080010d05bd3c803436fbac007211476800540800e9b03e0a0808c080042d00fb98810208001cf00ad0c82320805341000ae080ba08016af27de6c8002021bd8002a08aa41d00007c801008005d101a994800c08003a11d4da4807201a898004a0800469080067f006905003408000b3016a94806817c91403f60800e17681d40806a08105670008c4806c,
  0x80377f0044e8806808005a70028488090796dd8037c080009d0565e0833217e0ac0016080002b0800049806011000e080673f000ca4801817bf1c0082080006113b600805408014cb012708803c0833be700066080208c10a00030080083f001e40800a01a0dc001a0391b800b8024ee800420805beb009e4c805c08294c0012099088007e0802b4f06169c80220800bfb2670d880560801d53002a0480940814d0b00104484220b1ad0007016ff5000081bce200034588f48002403c93000240803eef0398888056080015b41657c803087a66c00f608003cb01187080d60800233277bb4800208008f9014140801c0367f8003852755800182f86d8005208001c12bb0248030cc672c003e0445480064080c7cf000d2080de082203100009c80060802b9702ef38801a08003f50307f4801208186cb000200804208008bfc1501c801608008210031b0808c359be80366,
  0x3a548003c2467b00032140b540054080033700644c802208003a101ea80807e0275dc000807f714000a147ba000480800481326cd0801a0801ee300116c810e080078bcd8e80801e084a2ff0000dc84f0115c8c0104094ae2100001c80540435ac0046046ea80036087a2070000cc803c06b994000c0800a850027b480ce0800acf00b090803408108eb002598807408099490002c0804086d2400060717c0000200427c00082ab75fc0008080467f02abe480160800e7d038b80803e0800a4930206c812c082366f00010c80060275e0004808013f3004150803403c6a8001e0800d0f00390c80421694b8007201e5f4000658f6c800540801b7303baf080840807ca3000318803608015290222e4804a0994d80034081600900036080260823cc00061aa368004008053e900187880120835dad0003848072033000002c0810da70016888070,
  0x8018d103c52c802837d25c005429bd1c00320277d0002808038470006c0800808040db02fad0800a080388f003ffc8002080305b00059880640215100024083beab000648800208021af0126c4801c08023bf023a9c8072b59908005c06c190004c0800dd50c226880de02a6e400380800ffb594e54800a083064d0000d880021d9ee4001608014bd002da880420814155002d6c80240804eaf00045c813408007d3005a44802e0806521003288802a080121f040e84803c08002f9009eac802608006a314ba00807e080059361bb6c8012d08e60000c03a2e80036080049d1fad2c8036080044f0551308070080527303483080aa1befb4001c3486e400e60800313031eb8837c08003551104c0827e08113ab000ed481660800edb0039a8800c0801cc900216080020804fcf00cd34804c472ee400960804a5700b0b8805002f00800820800089080036d04fefd00140809a910016e480300811a73001364801e036a300034,
  0x2eda0c0024080051b007c748048860b2c00200a2d04003c03b50c009cb4fc1c001c080022300f4a480026716c80096080018512bfec80120368d8001e0323140088080df1f002cdc800e0802b3d000c10805e08831230000248380080463900451480248201ec0012080092b040c78802a3f22f4004608019a9000b8880560800a8b19e3bc80220ee4b8013e080164f001ddc82f40801ba701134c806001b74400081e7ad4002a080081503f9b0805e80cdcc002c0806c67000c6480061d02d000240802cb3019888800a10000131bf1748044044e040006847ca0008408003f5a0fd4880a0094368000eb3161c0010080094302333480620804a5d0007b8806a21df4400060800607083b0880aa08007ed0353a4807c0283a4007e1f1a3000bc209858002e0800269c6141c802c08079730014cc80de08319af00011880a0082c10b000078854e,
  0x125ef80026087381d0001248004086ffe900009c807a080253d0032908006025864003402bb3c012208077f90051f8804e0897f1f0000dc805e08003f1062c40801a0800e6b1cbb3c801e619bd0000a08001c103be5c801408002a5139e44805208002dd00fd5080061e483c005a066c30004a082a4a3000094801c08000890d8cfc8336035c8801dc0803b7b000bc0800c080a0390002a8808e0803edb005bec80f6080002b080013963f6610038080219501499080180800191080800800c04d0a8001e3b45d400cc080d1950010348046080035b5116c880e060861800340f582000180801d1b063f90803c08005fb00e89880260371b401c8080359b00b954803c08011f5012dc4801008093010098c4803608007eb130b4880a405db9000be9e445c004e31cd88000e39fdac004618a1d0005a083b075000624808601b4d00160a578f001ec07e52801b60800b8d05805c8090,
  0x83e5ff0000b4804808192010003cc822816ac6400540807685000954801e0808c39005148803c3fe8b00042081f8a300033c80080800455003d24800ccb74dc004e080715900e918802a08020ff000d7c80360802f75005288800c08003b3010090813e10653400040803db503cf9c853a080035f1f7c28803c1e2580003e02af140066080290509bc78804e08031ed0070b4802a0951980010080139f0207d88014080003b04150080580800883009690802c0800529014a588016080015b08002dd05f19d004a261d180010080317f008028800e08080230059fc804c08027b9002c1c80724f5a8000b0085c600028519810000e0772ac001606f978014a08004811198ec8210080378d0166ec81280800a9f04eb448018081f2b50001dc8010080194900c54c801e082158001416b0d000ee820bfc014c0b8d1403d2080b16500032880b216245c00120819cb50004508002081aa67000104800a,
  0x801c8d012bb8800805c4f80012082d27d00058c803408017b90029648020081e6a100064c8064748df4025255e27001045832580112083e7e30003248020234cdc003a0849843000030801408007eb53195880ca08004a301cd6480320801885048d7080120802287001474801c01e0b4003c0800a21008dcc8030080025700903c80500801ff300135480d808015b50010b4817a0801faf000c988138050b7802260800745002acc804402971c004e58c9d8006408001330982b0802087229001b001df900028080001f08000670c4381000608048970024cc807a080249b000880801631569c004e0800e955371388030551ce8002008009a31045a880c6080008308000e91480ad000c0801aab16afb4801c0801471001554800c08006852e275c81a608000ef08002bd08ebf9003a0800a97070e0c820608d9c800ea0808b13002f3c8004080001d086064803c1e4ecc013208de3c5000060806e0857d9d000044809c2371ac00a0,
  0x25765800600335e800121296cc008408040db00048c800e098c00008808029a100597080720370ec000c07560c008a080007f08001eb060a21001a0ecc4400240808f5300bf54827a08010c900ea3081b2080268103c0f48480080021d4c14f4801808024a10aa5fc800a0941e800440800f6b196240803a0800565002cc480666123000024084da7d0000488002350e6c001c07f82400ae0803c11019fe080aa08e744003008176d700017c80160803bb705cdc08002080d65500014c80400802ecd05793c801e075d80003c035568001a08000bf08001a5033665001e080d685000368800a0831fbd00006c80320805da900c6e0804e083b0c5000134803c118f9c03be139890005a080e915001af4808609ab1fb000010803a024594023c080658d00325482623e8560009c082a385000078804408036e9001a20801e05f05c001608027e3001068802abb2d1400383a6154002e,
  0x5e8474006808044530003dc801ec7903000a00f2070002a0a4a9c003e01fa8000160800f29008f7c82d608008719e167881880885ecd0000e88136528a74012e080016703be90801054d53000080b10a0004208001bb01dd5c80dc085990b0002ac8056080062302db68803a080122300122480a2127500004a5b00ac001c08013d50010d48062161390004634d33400320c9680008a0800fd9485a5c806a0826a35000198800e0801a7d000a94801e086f62900004080160808ac700c9cc80c00842deb00009c81ac5feb1402bc03438c02a22f2480020201b48c002a484518000c051210003c080154900ab7880140e0d10001c1c0f98000e080065554df9c804206f838008a0e8894001005bf44001431938400100800065a442dc8012056508000c2030a000501c3540000c08007b500beb88010,
  0x8506cb000188806c031fa000880801a2f017af0806e4442d404000809b450064a4827e04634800220800e9508cb74803203797000a808015171ae10080c008030550005808012569f74001e08001371d3020800a0801f97113ed48008080326b0394f4802808001cf0578dc801e080811d0068108030081da0d0005d0802c33d918001008060d9001c68801e08004eb04f1f480500806c9100032c800c084101d00015480480805fc500277c802805397c001a08003fb01b77080d60801391000d7481fa0808c27004df0806408009ad002f8880480800883003c7880e05ba78801e02356a801f008006fb037c0880c0080d4f50002e8800208069df00032c80284a591400860802627038788805e08041cb00638480084ad1ac008425b2fc005806cad400320806ae1018790817e080002b0800251056ea50014989c240030a02f4400468741a000c005d120004407848800400800fb50c8a48801e,
  0x48324c000608020a1001098802408000e55735a0809008000350800167117001036e08006d30952e480fa0800d2b008a90807e08020b9012c0c8074083791b00004c803c267454006a01a4000062080043f07189c80721d22280034080010d01b870801208001b73805148008080247901b5e4804e0800c5b0081e0800a08003ad0503f4806008045050009548036083683300006080020234c4005208003710184c880145b0fd0009c08049df03e3d881a408007eb14eed08016080103f260e4480123435c0003808025b10e3450805e0f08c4005c0800f7f0030d481ae0803347002d00807a080207d001d0c803a08005b30830b881bc799fe000ce57b14c0054080345501a9bc805e0800fef0022e0803c08071d1014d18809808034bb000ed880fa31635c001e4eb8080008080576101770880100801a35000c7880aa0d95ac007c18c06c00601d958c0008080199718881c8024097de5300001c806408022030195cc801a,
  0x80006708001b70c0be9002a052c2c006c08c40e100003c84e20e5d08001c06b2e00018080336b002cd0800654ad34003c0869ee10001ec806e154e5000480805945001540803a0ac9140086027a40006008001c1080061f017001008e0e741400440f6344000a02b33800240804e9502ca00801e03feac00b008052eb000ab4822844a47c003c9a4c24007e080035f08006bb0073610022026a9c0044080412102fc9c801c08007d3007944802401e5c4004e0802795011cb8800c082e237000060801808006d3021450803808006c53ba40080b2087b94004e3e3a000012088b4050000fc8014c2bfcc00e861e144008a080e045001530803220708c005e5ba010002408097d3000cd8803c081aadf000bd080480801cf90178e08078080d981005370800235a85c001cb03484009808042b50004dc802e023f88016e0805a0d0003e482a201c8e8000a,
  0x29a7c40064080018d42f024800c08061cd0003fc800c01d8d400660802b33006ed080f608025bd03825c8300080441700123c80fc4bc06c0162080024b027be880900808d9b0007988054566400003203823c004c0802f5700206482fc0214ac003008009710c664c801801a61400102dbe8c000e05da40008a080219504265c800a0800469325e788008b433b80022080004915d3ec801e0800cf10086288014176da0003008000d308001bb015a01003008000490429a0819e0801e6d00328482a6080518f00c56880280800089c34b188138080beb7003f18806e0804b3b0090a4800a0e1f180024082255500096080b401e348007208039290011348060080059f00aadc801e0f1ba800440ec290000a080028d01770c800608000950886508146033c5c0022080033b0098a08074be04d80102081367900296c803c03c0c4003cce067400823ef2800074080062b3ff5a88088,
  0x80049301926c8090c002dc007e7102500020531df000245bef8800420822e7300115c8024080276d00bb1c80a0087837900003c80c00800fd9462ccc801a02b738001808012df00122880120800eef034594807841e36c0012085038f0001608060023620006408004ff06976880ec0800067023000805807ec30007a080361102722c800c1cd8fc001c0800eb10c849c81d0081767d0008a48060d920c401da3fbe2801f808cb7ad000068802203be1400600801549059d84801e08052bb005808802c0a612bf000010806a080188f016a7c809c080065501e15c80180805c5100132c804808005151316f4802a08105430009f0801408000a701ea58801002152801860800a4935277c8038a6cae400540805623002e8480162b081800140800f4d03c5f0800a080001308003131a3e5d002c6d6cdc006c1b79dc004e02017000220801d7b02a45c8036c2ee00007ecad34c0068,
  0x800f5300a4ec802a0800755003938804c3f3000005c0800f31128f68803c08055e702ef9080ac0ba55800560806e0300b434807008000bf080017f1a74bd01f4080cd090001cc805a0800779022f1080307df1b0032213070401260800133660960822e08002950340a4802a082f2df00027080140800185050968803619379c0064038c04001e080521500d6c88006080520900852c801a021ea8001213ec7c0010081d5270004bc80aa080227f085f40801808418f100007080d608002e394ce0c8056c08908006a10a0c400380816f6f000c94803c0802831018e5c80362bc390003650836401e669768800ee029de401aa080235302a078802c082266d0000d0805a2aa85c001208000e31924b880180803f67006db88024080007f080017b108381001e0efdbc002a0801a21037fd082620800665599d848002038d080100592e7800a20b082c011a0801ebb0c2490801e01e63c0024,
  0x2d00c00180802d1f00159c802408000bf08002d701a1b5001a075350006408036e90151f8802c339bf00046080f0010038ac803c080caed00090c82e208080230004f881c408004c104760082ac08109c90001488022080102b0e12dc807464952c001e08024f502aac0803605e7e4008e613ea8005433d050006602f0940018080446f0353c4802c2d621400b808033d300e81480240ecd8400020806f2f006e00803a08008c30da8ec80180800dfd00357c805008d0819000044802a1165b8004608000610e3a0c8032080059f080a2880062ecffc000424dfd4005a08a0b8f000030800808e5a0005a08063e900b314801601a9400186080029301041c84b6081ad5900034882481cfee8005a080080f01a69c80360800de5009db88006080298f0006c4801208054c5000f38800608005ad0b077c801002954400600c8b2c00120802e9d00c1388036088df4001a067b980066,
  0x36eef4001008005177dfc94808a0800c31003960803202032c01740fb3ec02b20827b7b000d70819002de1000187ce72000260802f0501eb14801e08011d1449df8801c38e6e0000e08007f701b94480f008003130435048022080009717af6080320806f9b010b34805a042e980040082bffd0001f880500803ec9024c0880940800e0900a5008030080167500bee080c004ae20000c080d4050001c8808a3f47c4008a91d7600068050f900124080246700bcb880aa639a9c01320800a8b002e9084500800b51004a9080f60800a81001fcc803a0f8e500068080026b04c4c0805a0d3114001c082d1ff0000b4803c0800d1f019bcc80300800fa70e868c80320805e7301a7b8804cac7e80005a10b1bc002c08004cf10b164802208003d72481308024416d78003603c0cc002a080002908003b91bdf3900688d8318002a080771d01b2ec805e08215c90005e88012774d5c0084,
  0x1b5cc007c3d2fcc0018080091d02affc803c08078770057fc802408006d92120948002a3ee90006c0801c1311009880400800df34e364880800800d03017f4880520802fcf00069c80260800a85001f188034080264b003cc081220874da700002c81ba0802c41000918811c08086870008f080a0331890002c0f866800b208007135cf88c8110c2aa0403a00840f1900003c803027a0d40024080634f000a44802c11b2c400224491900050081028f0011f0801211128c001e0800125ac427080160800fa10019ec800c354b64004e516ab0012208006490e79c4807e080011501481082ac75e75800300811a230006b880589506e8001e0800a5708c31c800208033f10014c880040800f4717382080420800407010eb4800e0fd6c000101255200036080071f00c87c80a4112904002204d0e8005c08002d700b0b0802e081ec910001a4805a041fa001800800dc71a2e6080e6,
  0x80123705cd6080080804289006a9080460806caf01e8ac816a0803eff003af0803452f06800f60802db30010a483140af10c02b208013d90049f08006076ccc001c026cac007e0401d000a2080248504b924803c01a694001408000b30b534c801608007dbd473c08002371e0400d0339cb4006e083ad03000040800a08000a302e6d4801a080026939e46880060239540040155f4c00f2080142f1cb718805a03979c006c08026cb00065c80be080033b029e80803c06faf8000e04480c007603930000662e0584008001ed840066080f067001d98803a080018d150fcc804433c08c00d20800427096a4882080d55b804ac0808c6f00152080060804e9501b1fc80280806d99003cb480bc083398b0005e4800a0efce80032080247f0007cc801806742c00060800e7d01bdb880160802ea500111c800c080003b0a2b6480240742ec0002081b1810001188036,
  0x1a03700018030900000215ce5c003a094488001a1a01dc002808005db004f14800e0800469003f38808a080151f0a6aa4801c857dcc006e08065ad01d84080180c46100024020a2800340349e000080800065080018535d9b100183c1760001e0800a750ce1f4806408199390003b480141662bc004e4c0bf8005a081a9d500017c801608007eb0031f8824c0800071400ce08002b6602c005a1955380030080045520000882e801ff58025e0800b3f2c329c80660800053033b50800a0801b4f0156fc80b62a8cf000404d1c3000021b8744000c0801537217c4c80760541c800d4080051b00aac0801c65b698002a18f1740006148c380042198a8c00c85efbd4000a294d8000260807b17000afc804c963f6c002038336c00820801b9102a288805401ecf00024023898001e080202900837c8066,
  0x800f0b003ee0803608000715084ec80342db70c00148ab4ac00582caa8c00140228c40066765e80000c080a98b000188804608002953a00a4816a080122b001f888004080017510c50080020801bc501354c80a801aef4003408001f7080023901d04d000e08003e5003988805e080894d0008f480024029c800ac0801b4106fc3080aa08051df01335482fa081b34700009882b8080a06100089882c403adf0008e32f424000e08005511781388018080b8cd006688801e062984002e08a6c21000090800611a51c00082318a400340800edb009f24802c082484002e0fc378000c048780001e01ffbc000c08016d30e49fc804e56aab00014199c78000a9b36f40056080c27d001418800c0815bb1000230801c3d1b0800600800e5700a008803608137e30001d48006080021d013b6080b408003470069a8809608059210034ec849208001cd027f1883780719b80024,
  0x801a0300124880200801ca5001b88802408010b101efb0803408023510a67e880140271000198267d1000340807cdb00a0c881ee080007f05cf8480180809c6500016c802a080003d08002a10d5c29000a0808587000924804e08011a5001c08802c07ac00004c03dc08000c080016f6a59f08090023d9000265466dc013808061ff024cc481a85bfcbc03da08001cd009e90800a0888f2b00002480182c05a400500801ac90052b4c03608008bd3c06a08046215a3c002a0801d691bda408030bba520000808001f300767080400828c6d0006f080140800223010df8800408059ed0007e0804a080188f000964801604fb6000360206dc002030550c000c0800a8100246480f084c65c002a0800b9900aa688028080fe9500103880080803307005608810608003a900de84832a0800ad90290e8825805bb48004a0837f13000094809008168dd000cc48052080615501002080380f34d000be098c4c004a,
  0x6184700010166d700014080cf5f003a18802e1ae35c000c0802c770025148038073c7c004c01fd04006208006cd10f028808227a71c001e44c8c8012e6eab8c005e080028705619081400800a7b013fd082f421f718001e98c23c001c08038d500153c801201bf30005a3e30dc005a080017b00cbe8807a081a639000754825e080006d074a3880ae080d9b50002fc806a08243cd0000d880182634180044d902b0004008000c1015b70804a080396b00fd1c80160806fcb0002d08048080429d000360800c0577680056080e74900274c801c023b14003e0808baf00354880360800737020524809449239c00d80854ca300008480020800a750021208028080021d008f70811aa33f4401a4080036d00c93c82bea4914801263495fc004a08000a306bd588048022ce800060801f9d000b2c8036046fd0001e0810f73000254800408055e700606c802a,
  0x46e3d8000e08003fd0121fc80460807d9f000720800e02a28c00ca080802100baf080d2080118101812c813a3829b80088080a535001e18813a0801b4f0d9244804216d650007c08004bd68d1388024080050b1cb090823008041ab02827080d801f180018601deac00484258b400101aa954003c0800e6b01dff4805a080035901cb48802408004c10860d08006037cbc00a40802573010f6c804e08000df08002a50785e1002a0814855000754808808006cd0067d480480803f7d00075c8002080156b003058800413d52000360800e2f5eb27c80120800167093d50803e0804c07003f04812c91190c022c02967c00ea56f0700002080811900385c800408017b30033b480a20800025080005910d881003c0801d71002aa8806c0800f4d24f7b08138080003d08000a327aec101b805ec9001ae0800089080079d02f88d000e0dd3780018144ba8006608012fd03a55c805406d354000a0802ce9018960802c088138003c,
  0x1433e0006c080024b360ae880165faec400200cb47c004c52e1a4000c3d8bdc007a082afa9000268802820f988001226343c004a576ad0000a0800cfb0039b48024080108701b51c8048080877f0028d48014080048b00df9480340801d53001b3c8012295b90002621979c00d208104ad0038e08046080001709dcec801e1bfeb8004a08b1b8d0000a4814a021ef0003a1846bc0044b67efc000a0bd42000a4197158007c019fe000360dad0c01d608f9c802a408002dd033d80809209616c0082934578001808efa53000048804a084cb1100004c8064080004f04659c807e023490001a0800119080089f00cc6501aa093367900002880fc0800737b7db5080480814e750002c08060080064d0e56008028b59f50004408022031263e880821df8740024080033b005fac809c08058c7022d948080080944b001244800403795c002a,
  0xa8cc4004e7b248000100800a6f0049e08066163014007a0800191028ee0805208078bf0029ac80140800481862bac804608009a9006138805a080268304fc44802c19480c000a7d28a800389c40a80042477f340004081d7bb00009c807e08008f500c5d0808608019fd0026cc8094316cec037831464c037a080040700827880e808013670020e880140800b6f009c208030080025904cf40800a08000b51b68f480483877ec00380a613c000c0b9c44000a408a80008c0804bf7004ee88034080008b1d6100807a0fabbc002467d234001807d354002208de100014027848005a0802753010b7c8024080e60900028c806a0800d2100ac08812e7071f4004c0a47fc002c231c1c000a080fb1700181881c4056c3000a01aa2d001e8033be003004123a00174080d597001c58802e1cf404002cd111fc0012,
  0x80014b03b0988028088ed9f0000d8805008004cf020708801c0800a3d00edf08020080023b169b50801c081198d0004088078380b6800bc080273701ba3081cc051d3800e00800241008df881b4080999100d4d0805c19d4b80076082258b00111c8002170218001c6b3730002608008e1540c94802808030fd00420c8056080035f0080d8800a0f1434002c080120d000d24802e08002cf073200803208368c0046084f073000030800e2caf44002429196400240800295059f2480166827280006080e73d005c7c8006080119b0997e080320890f770001248004081169f00192c800c080012508001a3049ee500b665f93000520479040150b3298c01100806a9301a8ac84ea0800283837d688008020498002412db200022242b14000e45fbc00024063a18000c1fa0e0004008004ff0038a08008043270001e08401fb000274805208013f9007110806209106d10000348048,
  0x80114500c0188056081ca4003416faf4005608007d300bb88801608036ad01f64480a2336f1800060803e7701c53c80680810a2d0003bc80c608001eb0275b0800a2cb6a400a40800c2f005d1c80540b43ec016ed9c0d000f6a3b8bc0046138cd8000c0800e570eba4080062e8cfc00867320380052080061f01d6f480600806065001f2c800c081069300018c80e40b7804002c36e1dc0022153198003c082d6c100015081d00803029000b5080e4085ace3000208804002e788001808003b90670c8802a0800d3d00648c80180307ec004208006850db8d0804408021b500401880220802185001674802a080015b81a77080a8080156b028740801210000896d842c80308b2c54002448e094005a080006b070ec08024080060d00d9f880300396a8005c1091e000780800821952810811a333f440256087586b0000f080120800107688a4c800c3a4364000e,
  0x1a3ce0015cd86c68002219d154003c08013ff000c2480140801b7f049f04801c268be4005a120138006e0816dc003a08000a30800283091db9001408000596ffaa080480bd3d001a8080068303618080e62f617c033a042cc0021c074fb80078d1da08007214a5f40062188b900024080048b1d606880f00800fd9588c388024080262706260080122e60c4002e0803095029280802a08a232500003c803e121cd000060829a07000b3c800a08004250afad0803e035d04001e0e9138001c08b9365000060803e0802881039b0c8076080a931008388805c9f3f8000b85fde7000300802a830181b080d808007270d5600800208054d10010f4800c0980b4001e08049e1011758800c0801f9701d6b0805404ca7800041e0a2000020800175080027700c4dd009a080efad0021d88192080001d080006d118a6500c0084a32300009c827208778db0000208180080012507cea080ac,
  0x8047a5003528809608424c100008482d20271b8022c08002e708aa2080140800335004678800a080b82b0012fc800c26c22c001a08003b30050a880280802be702c8988078080131900cfd88054024b700008035a2000fa08000490558fc802c080028700653c80040800dfd0201cc8050080103f0a3ff48024180734027008328c1000364804602d9180084080008b07daf0802644bcfc000c928e5c004643e18000980800599010f70805a0829e33000304801608001c902efb0807413fad80058080e6ad0006a88014080010108001df073d3104c04215f00090080006105e17080420800565014cdc802408009fd00daac80860807441001b88802208010a50ec94c800e080dd23000b38804e2d3214001c0374ac00022c290000b808004fd005c108038080017b00cb20801c08003a1006b2880540812be9001740801208123fb00030c80840895441000024805655d848003c0381b0002a08d6a87000064801e,
  0x655794001a788678001808054410003c8800a08615f10000cc807e1e1c080042083e3b300030c804e08084af0025c88002024464006408017b90a0adc80a808058bd00bf4c80180810e4700366c8048061fd4001e082f1a30002a08014b63d58005a1f069c009a0800bfb001a10800c0806d93000438801e080b7a900279c80321b54680016069f6c00120874e9700007880487fbbe8002a07d4e400300800d552008a480a208001c1cc2a008036896484040a08009a3010e8081b6080045d080069d003b250004081b905000084807e020a3000e608014cb00265c822057d3740006080099b004218800c0801e890025e080922e8ddc000a8af1980032080404300f5fc80040562ec000c13ded400420fd3e000120bf484005c01e80c004006984c0026122e5800120800053046244801808003d702228c804c0800089080017f0bbddd000e08075b5001b108094,
  0x8d8e50006e080e7fb0034f480040811a40066056520000808007d3006bb0807039bfd0006037d610004408021a1000ce88010081df99000cd8804a024f4401960807381003a3885d608cf23b000024800c0411cc002a36b5b0002008018d90667f080220808f6900087c803c100002b0f19a480140690040078080058100851c802a080085f00ca58805803a0f8000e08000fb0221248064080028700c5f4803c879f8400020801307003cb8807813ae1800cc080020b08002230840b1000401bf7800300800c9d01132880320800cb9001dec80340807c070027b4801e3231c00020080815f0011008024080101f0646b880d2290144000408061c900abe485ea08038d70326c880b4080ae67000ad080de0b0734000a08000c508003a103fc0100020804c0f0027448064080065300e64c80265ea588003c1f26b0003407144801d40800167119d60803608004b12d17dc802c0756440028,
  0x800125049f14802404c98c0020081a33b0000d4801e08001f701b700801c080031d005e38800e080008b0800115598445004208002d702811880e422ee600024080d6c300711880ae0800515024efc80a60bc310020c26645800d6036d1400140800ffd023d7c80583dce6c006c3deccc00de0803c530003c082fc0800d2d00d768809a1829c401c40803f3d04d684800a0802267089058800c1432e0003001d10000020800c5b01a98480480800be1047024803ca2f4c4006c0b24ec000608002f900899080d208110150000d4803c08a51fd00003481a8080058100294c8074083d4db00046c809a091c2070000188084080345502a78080ba08004a384f7ec800c082498b0002648062080065b01c4308336b2a6d400ac0806929004374801a080020918cce8815408003adb85150804e08016d30036cc801acd8bc0008a080033b1c666c80a808001fd00bf548048321f34003c28f14400280800305080033701cefd00ba,
  0x800935011868804401f0c0024688424c04a2080199717ead08012080095f001fec80240922d850000248090267b34006e0393e800460800d2d0cfc3c802a08000c10a5168800203c464000a081cd23000090805601981400062d1d18000a89b3ec0024080072772513c804a07ceb8021009ede6b000008803c080017b0c7f70800a08035d50098dc802408c82c005a08011e7385d4080320803bd706a0fc8078339394007810decc000a0719e80002056e3c0016140a48004e0818fad001d4c800c12cbc40006080b4130057d8802a08088610069b480120801a93014580803669c98400140923f19000034831e56e55002e2080500300086c80100800959003c9c803608000bf1894208018080b56f0007b080aa0b3bfc00661bb050012605ae3c0004278a9c004e080b66f000d20801e20763c000c08011d700270c8030080d48900099c8054,
  0x8004d5008484800e080e0710008688024080002b070bd080de0815f97001d24801c4f4bd4000208004eb6e4038805e049d4c00ae0800f0d0015c0800c1b0828008c085cd6b000230808408015291e068880e4080385702bac0804804723000780808cc50097c0804610f05c007a0377c000a8093090d00001080dc08e0903000018801e04719c00a808008411f7fac80025a4d38054408151c3002ee0803008010e7026940809c083b9050001f8801208dc74b00006c801a99a850001608a825900003c801ea12908002a2a8ed4002008063eb0010fc80280dc3bc001e15cd08001a0cfea400181f36f400062b9828000a29906400020af2a0004c058cf800060807e9d0003548038080035902d3d480cc080136d03a964800a080015b010b60804206fc8400b6080007102da7080240800b1b1540b881960800653002a0c8008026c44004847b82c000a,
  0x80597500125080040d6c98006c080014b0570308072042d5c00300800ae71c503c800c0800209007854808a0800d8101326080c00d2720007e08071e100b4b480b408279ad000654800e092a7c9000020810008000973a99e0818608070750066e481040800a750018c48166080b327001f8081f4252b38009632c584000a0800d03030f78802a01dc04000202750000160806f9b000aec802c36a3dc00060aab30005808003f508a3c0800608000ef0392f4801e0800cc7001e188092100c7c00ae0ac3e8006a0f89ac00aa080020b11cc30807604830c00140c2f14007e080022d007cc081a4079058001802c008001c0800065033270808663c2140054080959b0094dc80520b0478012007b0d800140e5ed000040800883014e688098330a2801c00803c4f004248813e4ed73400aa12243800de354f5c001608002330226208216,
  0x1c39c007032f88c00a808009f5018f54802031288c00ae709d98004c082aca3000060816e0804555003534817a22e21001261e98f4006208000430eeac0807006762000446bfbe8003c080108500712080e4080024b00de3880182caa58003c01bcd000240e0c4800cca94b7000280800925998640802008001370d040080900c99e0009a40ae7400aa08129e500014880ee0819fc003e080428302020080060c17d4000608030a302e4688004080020915bfa0803e088d9c000c7bb11c0010080035900840c801a0823c51001168800645f95c000a087f9b1000078805c080319f094960816e0815af10001ac802811c6c405ba080bcff000680806c2a7d480034080095f0042c08060080020b88608080260882c400420803c5b018b90800408002330a55e880860800dd50c3ee4801002a12c002a5678b8006e0811cc50009ec804e,
  0x16b59c003009af887000014807667d5f80164239f50012c5161a80030030d78000c0843547000380800408001190db2288036082df7900009c80080e6294001c08000a310542c8020080616f0083cc8022080006d08000bf0806410006080011b0800445036d4500841c536c00a2080d2bf006768804e1a841c001208023a7004d5880180802eb70044b8806c7462e0001a0800a9302c354807c08000833521dc802a080e96300012082d00800be1006c008050cab220003055f30000b29d72a400980800bc3001e4c81ec110e4c01a20811d4f0003f0803e4681ac004e08005b308e6b8802e1e2934002c0bc628700000480120800aab211ba0802a08047e1000d4c804c080038f3c6954809c1292f4006c08000d3080039702340d0002080396b0274a0801808010a302ad30807c1a185800240800e1d2d9b108042046914005608012d100d840801e0bed5c002a580450000cbb7be8008a,
  0x5bf3ac002ad7fca8004e080121d2d830c808e0800f4d00816080480d1eb00084023538001a080132700427c8078ba6b5c008a08028d5001d30805a08007ed0160cc809608020b1009710806008028c10164f0802e03b9340026045418001008000596d1c88807808009ad09cbe8810a073fb402e61a6ce8001a0802c2f0013ac8016080028d9ed6a8802c08001b1032ea08088080032900da708188080a457000940810201fa5400e4084953700011c808808009a9064a04801e0fc1080024080280d0b8ce080363ed69c00060800a8107c8a8800c0800b9385f650804208535f300009c8054113a240032cd51c0002a80071c005e084107100015080740fb4f8005a03c41c00240801247005e4c801c21e2d400560800d8102e118819607ae2c004e5cdea0003608042cb000c8480660d99c804ca1be5cc01022b8fd000048827f80032,
  0x552e00002e08334bd0002ac8008bb4e7c002a3e50c0001c041268007e0806b9300de3c803e08000d30374b080dc425fb8000cbe7040008c4c5d28010c080038f01257080d2047f040020080994900424c80c00859d07000034801e16e0d0001c085d8350000a8802a080d16b003a14810e0803f7d00055880620818cc50005e4802a0812e2f000470805e081a1f10000fc81ce0b29f8017601f4ec00be133290008a0800c83143d8480d4072db4001002e2840026080033512fc38807e080be5d005bb4804204df080078080026b006dd8801806c9c8007e080ebc10001048046080006704cfe0803c080085d5300e8804a080085904ef1480406f3a2c019410074400a2ce16680136133d9400060800cbb0310b0805a08064f70115bc81ee350960007627c44401ac123ff40124536154001e08520ed0000a880480af998000e,
  0x80003d6e68d8801c080169f2a063080ae0801a3f00165c824c01d31c014408005090107048054080392900075c822208218ab0006d880861c23f4006008009fd001e5c8024c31c3400122406b000040394380020104d08000a08009074c07c4804a10f6c0009c03eb7800b80800f590fc5e880fe080754d01489c8078080ee7b0008e48384080112d2accdc801208002ef08005bf004d81004610de5c000e352f48007c08002650a656080247c21c80006080bee700279c803c08001df0afbcc802a0d9a40006206f89c00780800259005fb480841b51ec00c00801fff00347c81e404ef6c00a2046cf8005007f7d800280800c61014d48802a0800d2d004df48074ab463c00ac8b214400c004d3f400fc08231470001d4803608090310042f08002080050908008a5003ebd003608000bf0a02e080420f2e04001e332de001f2019c6401740806c650003d4808a,
  0x1cb9400046acbfc002008001cd0253c4801008002e30317f4804408571c3000214806608002573bc428801c020af0001a080eea30007b48040080641501761c80200801f4b0ffe74809007b31c000a274128012608004bd19b09c800c080121d00369c805a701f700134179258020808000c7ac153881dc5aacc0004204315c00540800af337498c834202b0f001f808090af000b2080340819cb100010880084ad188000a082050f00090c8006080556300aea8800c0a4790000e080078b00418480100800ae7b2f7dc8018080085d00306c801239af20003c1fcb18003c08017b3009b108002083a07300004c8028024d8c001408079a3000ddc80b208005d114d0f0803c080672700220880020c5b9400400b1aa400360800463015ee8815e0801c81008bfc801c484a7c00200831d23000754801e043a4800b4080058f00e3f080340800827001bd880a803fbb80008,
  0x5d7840058080081520e7948014080623b00173c800c0fd394007c0801a2f012834804a4bf74000280800011080006713cb91006604e8ac006e2448f80042080119b00d9e4810c0800251d6107c806627bfa0000e08000970ae5e480424234c0002a03e564001ca263cc02ac443e2c029a0827b95000078802662012c001037be1c00180850341000054800e1f5d70001e14a254001008090b900041480360805e5702788880626fe8ac000ca271cc000c0c2605b000004805a0801c9904db0080400de48000380812a370003b0807208991af00001c8018080052f1ba504802401cc9c00340edc9c008a4cb1f8003e33c82c0202167d4800540625b004fa080155f021e2c808a80810800169cfa8c006608eb90000608014750120fc806608022b7001a58800636c354002a0804937001338805a081bb9f0002948080,
  0x803857001d58804810000c717b308801808844670000488032053d14004e08001c9012118800611500c00160801c8b001e00805a08bbb4007a02cb88008409b7100012023b9c002a229a080010080010d0800359015e2904a608596350000648144d2962c001008178df0000b4804e08031db00be088050081956b002228802a2c018c001802b6cc0024080150b004a9c80340815bdb0029948042080015b136e3081220800c83020a2c80be04b9300104073d7800ea0806f2f0173b4800a176ca00030c6ffc00030080085d005d608014170c0800640800137080023b01e1510038059200003c3145b80064083a1930000c080e012a100004c0800115269178808c08006f72a22f0803c08539d10002d880e2021174020a080006108000c57e2d01010e028314003c0800eb16b24f48308031d84003608018132299f0803402cbf800920800779068ac4800a0802051002a30804a,
  0x808341003d20801248aa1c002008077b900091480ca0800683af1da8804a080708d00211c80e20bacf001c808025cd011d0085666a6edc000c0952ac005a4440880022293dfc00200f9a9c009002309c000a01d4f00018080059f0baa80802a080031d07c25480121d6838000208001af0563248034080015ba0167c801a08050d500816880840801253003160801c0802849008898803808125e7000628809cc79480000c3b6f0800160801fb50024fc8032082d8d50004e8803c0800907004720800a13335c0062245d08001c08001cd0101d0808602e06c0042080118d4cedc08066125b8401560248a8032a0b828c00880870b400aa08007c90267508018b59b2000580805701000330800c080138b00b86880960806f8f00c75c804e080035f2db49080f64b95f4017408006df007bfc8044080047f142b6480220702f00008068f600094,
  0x8316c0134080031302822c80240801871004004802e0800097080025f090fd9008408080a500051081a00a26e2f000010805208001cf08002d7020b5d0122123fb8008e076e0c01046a63f402460460a8001e324e8c00404a16b4003c3c0cfc001a069130002201d1cc0048c6c654000c975f9c001420ba44004c09b4d2700000c80f0080003b04263c805cd55aac017208d3807000078802c11e870000a080a59700d7ac800e080109d009f20803469e44800fe08004a9146f14802e0814db30001e0805a084d7a900003c81d60802e3706964080dc1a083801f4080025157a120803a086c1ff000024801e0800185196f5080c2052ce4008e528f30011608001011664cc80a0080189d00e334808a01ee10002a8d744c00020347a800600801b250b6468800c08000b508001cd122721000c029d5800060800db7610d3c804005208c000e4576600040,
  0x800a7505e110808c08001018ad6288066080d96d000884822e18b33000100800481003ff080180805639000480802a080006b080013304194d00360800cb306f6c0801e0803d7b0057548024080009772020480260825c2b000bf0801008cc445000090801808000b35971e0800602d95400121acd300012080109111b8548030080151100b9f4801a080079d00b468806c0800097080011514f9e1003023d98000760804d290017c4803208001f700a450804c1ea338003208049e100bb54803c05054c00b808021d705394c805c0a7a1c01a808026050801548206dc0228012a08009ef04743c803e08061ff00402882a40800bcf00b82080e60352840024080636700454480040812ff500063c802008002590f4204801808003c700ae0480040800b2922d934801a0806a870015288018080448f01ff88802e2ef74c0018b0f1cc0038080452b00380c8040080043f004aac800e0803fad016010800c0a6918004c06dce0008c822aa80172,
  0x7b5168002e08000b3080028d0a878d00c008001bb3bea4c8026076b10005a4a126c0070080222109cd5c804e0800e87008ca0803c2aa00803fe080f7e700122c80ac0646d400260800107018f288070172b48004a080045d44902c80523457b000c8aebd20006404738800c223da0400640801f850033fc803203c7d800040800955657ea0801a080035b05ac2c805a03719801020800b5101c9cc81900216b4003075fbac006208007d31f001080b8bc2380000601e1d400205eb67c005a08a9800028080337300f2d0800c0800151737a7880207ee69800a60839d070004ec800c42f15c000201c69000a808107650000e08184080044302d078803e08672e30000ec8034a4f58c001e080103f0845b88038080cfa9000e38800c381e5000580807f150003c0800e080017b0dfa148024080a85f001054821603b71002ced391ac0042,
  0x80624b0004488024080370304f990824a13d55c008c03586400640439d4006008021e50318e4801e080467900276080020390a400100800dff15501c800c1721f40032080033b03df40803014bc60014287f6cc014cc082cc0226080406d00b7a8800c5b3aa0001a01d95c002210651800360800cbb037a4c81ce1a982000aa08006f7d123c480167741e0000225283c004208011690f2378801808018c701cbb8800617a7dc003a113fe800c81c253800a602fa840186080004778a5c0800608054fd014ab480a408045550010b4801e08007e103125080a80801f99000b2080e208001af0e1b64812229bf4800a2cc133400540818a750007dc804208004fd004d08809631df6c00dc080102b09969c800e08007c908b928800612811c00d20883d9d00002880640800bc3009c90800c0807121002cb880426b1b1c001a080038f08007570040a100b4,
  0x8002651447e080261fa8540054080d6e10004cc802a18419800463168cc0024080283d01988481620363c000321197a400040b4b340048086318d00003c806e080127d05e6288094069e400020080001708006fd10e281003408001256ef7d88084080004308005e70500d1006c377928005c080008302068082ce08002bd00984c8066dbf2e8016e5729ac00020818f73000e6880a808013f9001108807208042970132c4802e08004a30061f880d401c400000c080d7bd002f9880ba080364f001acc80480824e0b000f7c81181db7c40008080183b00157c801c0800ce3066ec4800e084070001016f050000c0804bb300886880142eb0d00118080109308a0c080506609e0009408007550021d8803815f878010008017e11f885880c80d211803600810ca9002df880782699f8006440758000302f016000060a1ba40002080227f002710809408000a702bc388068,
  0x22828002a06ebf400460804e95002508801e0800cfb01674c80540800bc300f66c80ae0808aa3000d6880ea08000474af364801e059868002608181d50003d480e40802ee7003b8c80e8080332f01541484741881fc0168080002908000fb55baa500180d78bc007408052c3010d9c805e080d32b0003a8801408007cd0ea1d0800a39d5cc001208084830004088038028da8006a08012bf028404802c080169f00b86c802459fef400465149f800082c3188000c0814999000ec080107d0be000140800ce3024b08801608054c50029ac8066088200004208000b5080041b07af1d01b208002b304be488150080035f1b9658805827019800023282640012089e0e700002080100e7d800006084ea1300003c80080275d4019c2694cc0080080098f0024c4818c08027e30027d481b60801381005e48803c084ddbf000130801c080095f001ba8803208049030039948040093a23300000c80960800ffd0040688024,
  0xa23ad1000008817e30b664000e3e65900030081a8ff00053080460800de705004c8006797628002427b070007e345e7c003037953c028401f8f4007e0805b4900a430806408152f30001f880ce01bc7c01bc08201a1000494801807908400105278d400720e14e0005c080094d0432b88006d78da40070080003d08001190882e50026080307d058f70801c02bff8000c0801ba70ab720807201fe5400120803f37001bd880b401d7f0001a08011830038d4803441c36400ae3c274801940801877031b7080eaa2c2d40208054834000c07472400ae08077e90003d8804816f0f800f8543e0800423f206c00d00803001001a34814c08294d90001ac8076037110006208220910001cc805208021970006d8801208172d5000b7c800e069ab8002e08006491a5374802601c5400096d4203c000a0800a7f0099008014,
  0x809f73000344800a0402480014289c30002203993c000c08001011a6e14800e08154d3001a98801008214e5000768801a08053830032b480b4cd44ac001814006c002e0800053ba49b080140c168800049cac8000060800fd1093e7c807808033cb0273e4800229b28000520800223080026b0740c5000608009a31bfb70805008084af00aa5080b41815c804c8d53d78008a080015b08004d501521500a808002830a576c80a0080016f4dc40c804e214c08004250ff1c00120ff090001a080403f0020148064452f34008cc0091c01da5e1f68001c594390002a09b0bb900000c801e18abc0003c080f2b10004688024020700000602c3dc001408025f90443ec8004080002908001cf0a005d004808010a304a66480c208046f9010370816e030854004e40ea580022080020959492480660850b7300004880060594840080088c41d00001c808e3fc00001ac,
  0x8057610183d08036080103f028024800a04abb00012c56c9400140aa0cc0016792ac800d87caad80020080224b000b988006592f9c002a53bad80076024bf4000e0800119080013d1dae0100280b3f70037a029f6c01860fa430001c47ede8002c080078d00862080540802e0d002818811230e33400a81aa84c020a23df30000c3484980014c995b00096085247d00002c807c1ee034007a13b6b8001208001c1080026501b98d00363523a80028036c480002c2b87400280225540042080026b050460801808f4f49000030802c0812ccb001c78801e0f6584003c05090c000608024a1000c6880a6085d58f0001a48018081d6db00045c802c084c6370000ec808e44bd5800c0084f00d00004881e2035e9c02ac081295b000754841e02133000080802a4f06cac0802a08026050c9d6c803a08000d3070ff88026,
  0x806a3d005320802208038530105e4806e0470c000b208001af3f882c802a080071301d3e8809e08a7c1b0000bc802404bd9400e208027b9002f40851c08019a9007218807801e108003008016150052f8807a2eede400240800dab007c0c801e0800c610275c080540802195000778802e0800e1d2768f4804a9e8448000c08002f502c1d08030b4f470005a0830341000a6c808a60cae8000a094a3400d2023550001e0439a400020800a7f3eb37080d80883a85000040802e1b44ac003c08011050038c4801a0828313000d48802808002bdd535b8800808000c13fd3e8800c0874bd90001408016115e0c00620802e1f023c30800a45e82c04e20ea268041e033354002c2dd094000408010a500af4480264dcfb0000a08008dd22fe84806601fd700020096c987000010807c08772cf000138805627b11400040802ccf002994805608003d70086a8800608053fb00e894801e,
  0x33cedc002402e64400c60800b15c1ff0880ba083e15300015c802609cfe800ac08002879e058080e608319d500012480b208007090350d082543c9c9800180800c310043d880be0730a4005695b8d0018602e714005e0800577476d188128080446f001498802a199114001e35afe800781031c8002212acbc003808458570001548016080232f0043c8800808088cf008728800a080002f080003b0dd16d00c20ea9500006080076d3737b4801c05b44c000c08002cf01287c802a0800ceb548b808026106bd4004608003714f25b8805a0801a2d00369c800c41529c01404de574000a0c84a802900245c80228023e880136080006b0308f4801408017ff008ee48012081a7470000e08006049e7c0004080f2db001e0c80320801ac9006178803408034810396c080180806b050010b0802c037fa800160806023000a14804e08023f3005010808402aa080104,
  0x800a7f0100f4801608003b9151ed8802a08010f3014e5c8018080085f06ee448066081dd97000348805a2576dc03b0460b5c0010787d64006c08005990611c480f621771003ec080431f0310a8807c08008530120608032053224002e0d18e00014081a08d0003c880ac0807fc30001e0801203db3c002c08b684f0000a4800612daf8000c07e7c00016080538f00069c80140352ac0010c5688c003e7940f000dc08002d7017ef8800817a57800180558c80010080138100efb8808c01a6e00208046a100098a52260012408aec0d00001880241315b0046a0c440c000abcb3c8001808001910aaf58803030000037eb28881040802fa50005f0801863b86000280811b130023708006080017f0383c4805006377c007208022e1000ac08030591ca0004801ac30004e01cc7c0066098bd800882d35e80036,
  0x8001e7a1b39080160a3cbc0014047fe4003ca017a4002417f80400ae47438000241ac318005a0828bc50005b480641be4b400905e4d9c0018147654003e0800089042e50803408315d90001f88084536e800008724ff0006c080210d01812880960803b5f0140b4801caaf6340038081e1990001e481d20800b230f32a08068080050b20ef70801208050ef00046c804c08004cd136d04802a0800e270d23c080804fd2c000a008000ef08001b11a28010500021a0000ba1aab9c003a0579a8002a080ec2100014480a4aad2a4000408015650138fc80420336f0003c09baa800480800f0d3c67988020106028003c08084e3005630801c047fb8000c080077900fba080060de7a4003e051ce800480803b590180e880c608b7bc500008c802a0803afd00f928802e2d621c00140d14c400700801f9700e22c8026030e38002a,
  0x343748005208002652e8204824e61b278000c0802f7d0021b080280264600012025b0c003cb3ccac003208005cf022ba0803a0803c1700ad6480b4080015b01559480560801ec5011038840c0801393130b00801eb357f4000c0807d09002964802408133c30006b480740806dc30005cc800a08005290eb9688008080026b00fe48801e77d3ac00240800a3d00158c8010149ba40038c06c8c00583041f400507652bc032e9b3d48010a08006492328bc8028785f7c0002080027705de30801c0801795017268801402c27000040800f7f0014588050392ff8001222e41c001e6e3818013606e94c01100c51c9d000004801604afd000180809a610002a0804213ec9c00262fe030003008026ad0014508054080013d10c298800608073ab00024480400807879000234801e08000115088c0806008010c901158080780800fef0046508270080067f005d308260,
  0x80366b0199e080da45ccac00040316a400e40853171000054841c4c045c00180b24140072bbc730004c912a3800360809e5f000324804207b168000c080632f0002d0800e080099b1a2f4c80360800b8990234880060a4adc005808047fb035e2c806cc7fb3c01406120c4001808088030048ec801826b47400c406a7dc003008019a30a3e84806208070ab00e768801e35e86401300409bc0080084b7270000a485380802c570050c4800c04077c0036080003514bdb8801a0800101080010d1a075d00360a5611d000008803001d7580034080033d3b6df0808008020e708fdb0806413a9b800660893e8d00011480320da998007e03de64002202a7c8000808ee98001c0800335079d10803c085e9c9000258803048f7c8003c4ce240007e0af524006c098c43300000c801e080bd170001b08012082b9ab0000b4800892fa74005a,
  0xfaa78018004cd7803069230840022033d08003c01bea0003209baf400345d768c0006382818006e0806f4d000dfc80300800f95026c6c801608002090481208014080690b0002f8801c38ea40007e1ea20c00800b82dc300000480ba0800af30185908024298838004605196c00e00801471011d4c814208004490034f8814c0800c9500f3e0800a08104210020048012080001f2e894880260800cb30086e4802e081c6c70006c080300244e000ba08003050d18ec810408005fb080083f002f8d0372080f7cf0037008012080009d03565480060fc1f000460ae24c006c0804937009e0480fc080d96f0056ac80aa027220005452bf3800cc0801c3d17a6e080281140f0004e0801aad000dd480c608003d108fdd880b4084000002c0800fd90f69e8807e0b2b44002a100002f13d788805a141e8c00409b217c005a01c950000e02f494009a,
  0x419280024080bf870004e0801eac6e9c000e7e2f68001c0801445023eb0804e08002698e20cc805006c01c005e078d3800f20801537015cf48064922b3c000e081a8d9000250806a01d5440162080020902b21880141c7530012408001cf9762d880f80800185009de88006080007f3ce224806c03934c001c0810ccd0005dc8014080c0d300035c80460895215000078800e0804bd90022dc80280800d21001f8c804a021c380004080282101df4080a814091004b03bd7b0000c5b3068001408011d10021108030080ede3000eb080ac0800989087af8800808005f31af018800c80495000be079df4008a08019ed0a032080027e61dc001202a4b8001c0da400007e0c2c1c007408050fb006bbc80ac0808e690039cc80bc2bfcdc00c6080037704cc40801e080156b0185448022080052902784080a80800293008bb080a492ce4801de0697a40062,
  0x802af10082088020080021d0070a8811814926805b454c6d00142aac994001a0814bd30005d88024080220910b770803c021e48005e08025f7003aec8018025dc40014080425300f68c8028080163d121f4480060389e8004a08051a3000d6c801201c57000220800de5007f8c800e02093000460ff6e4003c086df2700018c80180801349012dd4801e08004c7021e40801e08006bb0c357c80500805d0500e3a4806a987e100038374f2000a80814bff0002f08046080a1c30001ec802005635400222b8840003202fdbc00186e023c0034080016f0ed5dc8036537768001a080158f110d7481bc0800b6538a0d4820a08002dd0165f881080800dcd017b1881cc78333002a808003370ba6a0803c144208002408019db032d20803a080d84000c1388dc002c080c3bf0089cc806a08098fb0003488018081ef170000d8803c08003d100930080540d5fa80018,
  0x800cfb006c3c82e45d506c014e09955800124f63d400320800de50015e080120810895003a6c801604eed000141da628001c39dcb0007a03721c00660572900042871fb40052057558001408434050000a0801c0802659022ed8800c0b44b000480a47c000320801a17144db4801e9407600006082a7c30000ec805235f43001a621dd5403940810bd70001148306085e6810000308060080019900f570801898a1800050081577b000a6080065cc0b4008e0803eef01b468806c7d1c60000209b7e29000014800c08371930002ec801c03861c00020800c5f474688802a0ead84002e05d13800fe080015d15b794804201b8c8008a08088ed003374804c157f8c004417f2fc00242752b40016056e5000140801669041668803c0800095034a30801e0d83740048081333d00310480423982c000dc,
  0x80051b00b6648068080ec4d000fbc800c080491900472c8012514b38000a081215d0001448006080269f018eb8801236c7ec001aab9760001808000651da5508006085217d000274808208032cf0185a08068135cd0008e5fb47c0054080cdf700374480cc0803095000bc4822e0824a3300007884c20dab2c0068032194000a08018d900f090803c0801bd7001cc8807408216b3000130803c080cf190082b880186beb98001208008058ed21c807208003f55ea4a08010758280005457157800621ab2bc00420808f45001af08010080036d00f630801a3919e40054080be9f0013f480180681a4005a0804b2502173080ca027b64004408015110cb29c803423625c009e080b3c5000950805206ed84005423186400f82b1a5c0064165a5c0002038818000a048da40038084fb8b000154805e06028801d60986bc007c080055d00348c821c,
  0x6d5c000420827eef000a8c80125d049800420845caf000084801a49552000220aa214003c080683f0006848062350c6000160829c2900006c80061fe1680048039798001e48921c001e0800c310b78a0802602b87c0102967cd003ac0f682800982d5258015602863c02380fcef4005081e3a4000a080009508001a302a559003008501050000488018080033b27793880320c21ac004c0800ef90038dc802c27a61c00ca0800515003600803630000037ec92cc00c0ac1340002051938006c0800043080006b096aa1001c076e78000c17d45000080800d0f002fc08006080aea7001624802e080b0bf0040388036d5204c005a0d7b98007892cd7800ba11d7bc02d81769cc0024083acbd000274813c0868bc00c20800c6d013720801e0ed07400040663e4003c080017f12200480e03329fc0340,
  0x17b920000808026cb013ff08034080022308002e300c739005c080023b027cb0801e12d21c007008000ef8b800c80aa080094300620080ae0ae994021c080704f009f94820a0800d8d0e4fe8805e0801073003234806002bc1400302432c4002a08160250018d8803e216bd40094041dfc0180080a913006bac811c5034a400c0049354000a08272e1000bb8807808004bd05ce68806c0d0290003e08006a1018ac48070068a5400484781340008094abc00a2528a10015a1b9edc007a08069830052d880461f37dc01340803dc9005d34815c080074f01f664802e93e70000500800abd0c1820800608629890000dc801c080266500b01c80726172c800327117b401382f40d4000403c444004208186130001388012080c71b00020480600805707000414817608068e1000428829208001992b230c81ee080760301a8e880180eeb28000608071c0046,
  0x806b39001680800c08001d3012648802a034fd400184b791400020415a0005a0800de7123e1480340f033c00741b498400a00812ee70002c480780805e3900042c80e60800407098ba083e40813c910003b8804208000890373fc809a12cc6000301fbc00001a02f48c002e01b4b000365cb3ec003c02177400845f481c0014084b9e30000dc801c078d8c001806438c00500b401c00300801c550d92ec80700801a0300f69c80601f290c004804b834002608072190007788036ae380c02680d092c002a080438b0019c88014080020905e4c0813008019a9089ca0819a080ca090057ec80940800a930067bc803097f89c0054080496d025a64808c08020e7001124808208011d10028e080c208199930006d4804808062d7020c9c8004020acc007e0801b4f005d48801e06822c012e228610008a0801231008aac808e01aa000030,
  0x801eef082db8800c0800b5100cd5080083aa740000a653d54003613d640001e0be47c000c097697100000c801a7f280800be080017b054bdc80da5a6ea8037c08004fd003b10803c90157800ea08010a3225ffc809cb6c6dc002a02e69800083be0480034260f4000120b933400b60800f590016f081ea08e140700006c80b01c577c001e07b1c000240c5848001c08006fb89dfc0806208012c120d60480de08001df014fc0802a02fc3c005a080b8850006f8805ecfc21c002a0842ef3000348802c024cd0004208034450005b480280800ae779abbc80140800b1100689c807001a4840062080008901da10842c0afa38002e1a469c004207a328005a08139bd003174803228f1e0002808012d13ba330804e6220bc001a0800f47005740807e08d3ed300001480820801567001a4080d2081202b0004ec80d417a22c003a,
  0x2b6dd0048c1a2d2801da08013430d2084802c08043b501087c80064a6840001e0801db3057e74805a06019000ac0800c0b914cb8802c0801a030017e0806a0833d4900030c8032080055d067048803608001f3080092b0077a500220800e8f012c1880840800d2d4f5150800e08013400460b5ea80014086e791000020806008002ef0d84a0803c080d211001388803a0575f4003c0802b1302643c800e08002cf080031d0141a10024a17ad8001608000610c6f84806e0405b0004631b12c02de0393680586ad949c0042047268001a08063c50057bc800a08174d30000f0800c0ddb680008087de8001c08000b506c510800608428db000174801408004c1004dcc800a50c898003c080f5b10029d0805401b1f8002488ce60003033a44000080845037000050801e0831a4b00058c80a8080e03500266c807809f76400840800b9b00330480c00803335001eec806a18fc480078,
  0x2744c000820800eef00179481d03d995400460802d490118b0806831bd40000a4fe30c008c038ad4004c2ae6c400140800ab504e7cc800c5441ec005808126d70012b4800c13ffec001e239e9800680801b4100fbf88006917684003c029a0400460800cbb02d258803c08008f5d128608090080275501bb40801e0c708c002c0813b6b0007c4811408019310075dc802403fc140202293688036e0808243003424815a08003ad0078a8803e09c46ef000014800c7e51f4006c057a940004a51d0400087a8cf40006068ba800960805e2d001aec805e0871bb1000030804208046cf000b34803c080061f00735c80aa77ffe000100809f9100144080120802975017d84805c0800199b87534800a080217d003db0807408011d107e1a880300827e090006e88046119bd4004204cff8001401e850004c0207d80048068838015c,
  0x801d950062cc80781d4d84001e0803f59026ae0801c36e958001208051d300e27480140800dbd00154c80460802d1d0045f0802408021d70078488068925c88000c0808885006d60805a0204a400b29a0068000e08022f7009ea480160320400026044404000a08000e515c360803c08005510031f8801208003b3019a64801e024108005c22bef0001604020c00180800b6500278480fc50ed94030c080013d0303cc81b01d535c020407ac1c00240809cc1000dec80260d6e280078082a665000508803a080b4b5001b6c804a0800c89001d3080300805b19001010806604b874000a0783300014080021d4a9ed8806401d7c0001445b228002e081a7af0005dc803208160690000c8811a08a8bcb00002c805208028310057008038087e43f000050800a0806c5500a3d48008049bd4006408001d301527c806008037c900b0dc803c02e5b400d2080075505590884c4,
  0x96aa9400300e616c00322d88f00046080075500c44480a802cf4c000e0808c99008f1880d008026dd035ec881380800a99002028806e0802f2900400c812a092d5d7000018829a1851fc001e08003b31b5b688020884ca800340802e2d000c008140080050b015580802e0820eb50000fc8042080020b011fa081040371f8004e08005b30b581481ce5c78200040089e45b0000608042b5416c001a08006f103ed28801208011ef0016048064080208914235c801a0802cad014b4880420b7c8c002208155c30000c0804e1edcec00260801d7110236880760804255020304807e08001a500d8f080240532c8001405b40000960810c33000154805408001cf05931480a03a0b3c03f83c90ec01d4080f5cf0008ec807808df8c011aa1f3b0001c080b7f500184880180800139080025f019c9900089a044800643ab330000c0f8088001e1aa3cc00b00db8240018,
  0x22744c0070080006703b4848012100000d08000c1808891002a08770b700003c806e4bcf8000de08033250011cc803c119c14001e09b52bb0000108016028af4000e08016a9002458800408029c30069c080b00802345005720802e080325d001d34803c08005ad073cd4800656ec8000140800f0b0099e8803a08099af00062480aa020f50006a094014000628bf900032082f55b00008c8810442f9400940803b1100078c80120785a000081e46d0002408012c11e0358805e08008bdc39e04802c080064140ff64801c08c2a1100003c8002080033700fdb8801c080006d08000b36b9401000c100003d772d58808a7f7b14005408007cdaad99c804408002cf08003cb015755003a264f300018080082101fb00801e0802c410082ec8042495fc000320969a4100001480b801c56c00260802da901652080160800955059ebc8006038748001e5fbcd4003e0bc9f000100804d5100e910806608000436d3ecc8018,
  0x37d484000e080ee810002f0802a51359c00285a2bd400660a6320001e0899c400505d4874006a08019cf035c70807e0819df900075c80062e07e8003207b55c000a07cfb000200a3c9000580802a5f00c300806c0f0eb8002a02943c009e0a1681500000880640800b3f0032d081380800089027f608200138920009c44ea1803f64ddb6c00287e8c940020a3c304000608019a300c7608028080b3810064508020086bd43000070809c02f6f800660804d410013c4800a080051706fa68805c01bd40003a07c434002c11783c00580a446c001e86d31800061b435c01048a80b40024a268d400820c1ab800b408005f300b940802c081934500030881f001db6804640800059375d4080dc1f03c8002c08005ab002f90801008000951ea4d080200809cd7004d30803008002230716f0801e,
  0x7afe000d60802ba505e62c802c08006df0ff5d480120f840800942d00300048030fc001702f46e000160802fa500e22c80440800fa303bf4480900828a0900013c80060adf80007c080064119e6a883a401e7c0020208196d300039c80500800c25430f7c80181750dc012a4775e8001e0800f6b0067d4806803119c00180fe354000a0805539012d98802a08070a50005dc8008080572300442c80be087a9800240c0f60003c08037d50464b880380801f4900b608801e08029e90c1cb4804008099e50008c480b423c40c0042080005308001df039d51003c03e418001408000b5027dd0800a0800f4f003084800e02f0c0007e080042d008624805e08016d901aaa8807477006001f8084cc1f00011081a2037704003009405c000e08281ab000170809039c850002a0801069016634833661fe50004608001b733a7f4814c01b61c000608000970582a0809a,
  0x1ef87c011c08026cb04a7bc809404572c00025628c8001e082527d000274801208031db006298804008000e504ca88802c0807b5f0002f080e808000290d386080204aba20003c0800aed4dd9c8800a3538bc00145d5e8400120949a8003c0800679031e70804608007b50b115c8002080da150031c080ee0f05dc001e0a10b8003047608800ae081bacf0012e48062080442900a618801cc7e2d0000206da9c000a08001e70d02788062080006511b234801e08007c308008bf001f59004208016db0010fc81d4076de404600800259a539cc806e080120d1a3ff0802e163c5c00361146180006080020b01313480380806467002e9480722b50c8003c080078d033710800a0d013401262b2810010e080006d060954804808004a31584b48024080033d006324801e6f9d20000c0832c6300022880080800293018c688012b0b8c4003c082106d0000c4800608005ad204df08078,
  0x8114a7002038802232f7cc00320878b69000080801c080099b0115f880a28afc54001408448790003a4816688d79000aa052e2c009a08000432bb5b8801440a5a0011e0251ac01a608005170aa1e8803008214450001b8802808000610aed0880440294e0001612a6ec0020063634008208397000a80800f671b8fa08084b2231801141c86f000140811ec9004618808408018f507468081980800e0902ae50813822682002160807759003b6c803a080004908001a506fe41001208e2ad500003c80620d25d8000a4baa34001807869c0024065fdc0048080010708005fb011ae500a20bc8c8005a080020b0454a4815c08058150007bc80140432c4007204c8800004097ddf7000018801a01d71400588508b401fe180eb800260801567000eec806609638000060805917001154802e143f280036080137b00cd7484a608002f9080036d01fee1000a,
  0x74127800280810b8900295880de08072c70031bc811c058b1403d012ecdc001e08000b501ea38801a56abe40048080099b172a6c800c0803c1700263c801c080014b080019900cb95001e080051101009880d40801307020d80805e08024430935f4801408002c5023fec8052080003d08003df1324c9000e080059f1d8de480882f2074004e25b69000360836755000114819208001cdbe13a0801808a813f0000308014148448001e4ec6bc00540801349001e44801e01bed8000c59b1b0001e2b822c000a08090b9004d4081440824bfb00022880d44cc430028c0800fbb031ea880020bc32c5000004808a08056330009a080340ff888000e0800a9706acf4804c2424fc0056080621d005f7881f20b5a3c011e080dfa3001188800e04d09c000c08078790021ac801c5725a40050a43dec00820803923001bd88144080207d11eaa080c0b759a0003808000290acf30809a080444502706c804a,
  0x800133309a6880420800727006f8480080826b6d000094809c080363b0031e480480804459001e1480189b9aa400c6080f70f001a30800608a7cc0018080444b0006ac80a8777c5c002a080187d00ebd0801e0802573003914802e080408700b5f88090065208003c16f0200062080684b00c10c804652431001080809215000c0080ba03636c031e029bb0005c6d7e780070080201b025818803c33d2c0007a0801afb04995480640b1b4c0054a9551c018003c51c00f008005ad0044dc8008080032b00b84c803c058534004e0801271415058801601cd7c005c667b04009c080051b059b7c803608000e3080012505db5100300800a61001e508012d1b22c003c080a3010001dc804206cfd0024c0800611416348811808007c3175fc8800608002ab080049d0058a5005c05ce7c0012087bba70000e0800a0a4c340066071340003c0804531000528809608010c91ddef48002,
  0xc259800600800f29525378804811b2a8004e0be62c003ebeced000280a0f20006c081aa53000ca8803203c6f4000a030cf0000c08002b30c64c88008080962f003818802235951400d821c3fc002a336ea0003008000c7021fc0800e8e05f4001e083678002808004bd08005ad003b5900060816f61000e4c8012080a9c100772880d20801949000f0c80ae080156b00c9d887460e6f0c001e2f8a6000040809e6f00a7e88002034ae4000a080002b080004705910100201a7ec00058080669501b03080145effd80004022c200012080058f0065c480620801565000a7880122cf8b400820d2750001a03dc24003cc04de4002220aea0002408355b7000318804a70d3ec00220801c731071c0804e080891b002b5c806808aac390000bc847208072a300a5908138080144d2f430080240803b210007f8805c0800aa900260080de9c9a04005e,
  0x80178d10a98082940800b2303ad9880c0022ee80018784d48001008009f70095888044035000002a4495e4001c0800d4f004e9c80240800d1300d824804208000d308001f3012409001218e2440006080010d1bf3d8803c08004c747b20081080802fdd000f30802a0805315002d3c8002328288002e0804e19004a1c800c08025f700111c80540c98dc0012086bdbb000108809e06b29c00300802e9304e664805e080132d00480080ba054414000c08000e50800167168d5d008c58fd2c005e03daa00012080010704d94c802a0800a390c274880749147400052274a4c00120800773c86ec8800e0816e41002494808a28c86803c00544b8034e05546c00a00800685003474802c080109301a3548010080413f00cc6c800c0800a1f0bca84805a085ba990001688026080a4e100032c80060800fbb00e2d0800a07b564003243c378000408002239439b080368c7dd4000c0bc664005a,
  0x800cbb0de59c810e08009f500caa0800a08036ad02cebc800208000e30191d8800a080010f01308c80900802c3902a2f4801e0833605000768810e251e14003c0802ae3046c8c8014297544006a08ad8ff0000188042080123100137480189bac3c004208001fd927750803c08b1367000078802c081ff2b001640801c0250c80006081d00f000774807213b6d8003c0872fd7000060804804179000cc080124700dde8801e084411100005480180cca2c0014165824000a02fe50005a14d6840024080648d000b94800c08c064008601fa5000760aa874002008af0130000c4801806289c00481b47d4003605ab08009c080006b338ce0837207d4ac009c103f34000a0804091000450804205b104004a0800a1f0356c8802e0840361000054801e08002e700edc0800e080033b08003a101819d003408016130599ac80360814ddd00117080140fb6c8003a080afab00c324801a,
  0x80d321000494807608009231a3268802a0d95b4000808040db00bf2c804659f4480324025230002c3fdd980082b00de4000e1d763800280805afd000d388044028be0000aa12c8c00320801ec103ad688028080002b080005914c329000c080000b080003d1f0201001408026530046588030086d0850000288162284824015a0803139003c008228019a70012c08007cf0535f88026080832d009a24800c080218500089c8030044fd400720911abd00001080f408000610800071296dd900c272a91c00700801faf0011f480c608021f101d598801a092d375000044803c64ac3c00061b412000b80a93b000d808000d301f2008024080568f0065b88188197f4801fe0800e2f1e4a2c806a2d865800180800c258246588038080eabb002b78800606701c000a2fc988000608008710047f4800e08126f7003d70819850efc0003c0b72f800e486998000a013ac4001e2,
  0x802831007ff081780244e000200820ed9000be0800a082dac00aa080b0150001b8804017e0c8003607140c007487a8dc01a8080025924c7ec8056024ef80042070abc008e0812be30013f8801a080023337ee54801e0800c41029d0880240a8bf000040815a0d0002e8800c01ec3000121af49c035c06b89c0016080014b0425b88366089833900003c8020084004900005c802e080001f0800071382141000c0800e87001608800e03a4ec001c02a8f4008008043330047a481561cbb38018c08000bf09b29080d875a6a0001c03f378002408007bb00a1a08018083495d0003308006080045d00ef7c807e0800259005f58803208362290003148054088003f000034800c3f693400c60d0d08015a04e03c02a2105e80006005e0c0008849cf500048080014b19ba20800209b024000442e96400786f6edc003c08003a9080050900720d002c,
  0x80056500327c80260800bf5803338803c08071050078a0800434e85800362bff74000c0f297c004a0800c950bcc80800608028ed00d7b48066040fe800c608001b7acc9ac804e0800bcf257480805e08067bd0129b48048387aec009208004491353d080341307880020080071f015b38806c0800c7701ebf0809608028db008c9c8138871f34051008043e700060481480876cc900011480203b73c400160905719000018804204368c004a0804b430187c080300ae5600018080010708002570f4e110028046c20003026bc800014080070903a328801608001c900f4a480080503b400641048ec002a08000fbbecb0080060800e21003b4c808a01eba0000208001cf080035501e1f500481e00a400460800067080024b04dc4100ce08001e702686481060b281800180802b8d0013c8802651e3bc001c05aa8c00720853800266080634100317c81420816c390000f0808408a3d8008c,
  0x23e74c00740801ca507f2ec814809e1b40372080008b08001bb06ae01003e080103f015794802a0800bfb002c50803c080267b017e4880360800dcd00b92c802a08003051682f880480802333003388802808000ad08004fd0390d900120863b7500003c801808002cf023de480121e2220003809c7611000010800c01a79800540e4bf0004008001fd0800611006ff1003c61d32800740be930000608003fb015a7c801c02f49c005608013d505b8208006080281301246c80a80327a400be080024b0675d880ec2526100042080982f0021d480120803a27001fa88004ccbac000c001b9c000f00d8d20018c08000ef00f258846819ccf80018523ff80008081dda700011880b80801ef700235880080820580012080029300f8d4800c41015c002a041008004c0591f00014080335f01cf488012080064d00a234808e058278004a142b2c002407835c000c22ef140028,
  0x840cb70001d4803e6b3e880016080a8a9008e8c80d20800ceb0097f88120a01a180206210e74000a0800ae7b26848803c08004cd009990803808022e501af60804209bf5a1000014800a54c1f800900801ab10a04e880420801931008a84802018d324006a134c1001b805f860009a8e755c01980819c2d00218480120800cb90ff798800c08001af03b100807a54ae94007814659c003402a6e4002c08299090009dc800c0808dc50026d4805a0800a9f044a7080584e5220021808008530a7dd081d2d6a04c021c03d7ac00840980c3700000c80aa0213f800060810d890026e48010029a6c0072080021d046cc880a408036070015a0801c08013190036d8800805bbe800be0800d3d2dc114800e0ccdc00006026bf400fc09b9ee9000014803607eb5000060980775000014805e080544100cb8880127f27d400c8364e8c007008660a90000fc830c,
  0x805e85002e88801008002c506c2888014080222b01f5b0802e64b75c00cc080139f11d7a4801a0868a8005e02cea400149b510c002822229401585348fc00bece38380096169f14030e04d3000012080954b00c73c806a08000e302c5c8809e0265b40028080378d006264818208034a50483e8809002c248013e080035f0e3b0c8016080092309393080201a44300010080048bc198f0809619d28c0072085c36f000240800602c93400ae0800397665f28803608001cd08eeb4804a0522f80076081723d000b04804ecd119000385586a00036669a64002e080035b35d1c88038080069d002828812008002cf007888818c171050017a403324001c080035500693c800ccbbcd4007809910dd00000c80121171c8003008005fb015cd8800605db04002c089292700001c8028080179501eb64805c08007eb00dbec801608006bb36cc008006,
  0x1a5364001c7f308c0036080c02f0010c8804e083d54004e0801f75001680801423ea38002a08162df001a74803c0801229010024810e080d943000290821c026b4800280817beb000318808a02d834009608001df17ca788044080ea3500506080640804ccd0004088024080017501d9d080bc081b383000278842441c190005c085fcf5000158802ecf2c7c001e8c7300004408250090003b880280836e8001a08099cd00d8dc80460800035080013921c2e9000608005d100477c804a0804f6300054880780800ef90064d8806008002770c62788036db854c000658d4a001ea0c5094000804d98c001e0806c31000880802208003cb1d49cc8006080006d0800269104851002a080130d00f83480c603c6f001da08150f7000d4483da08075b5004a68801602531400020776a8004c7f8a20005068bd80000c1d288800480302a800100804555001ff8804a1a710c0006,
  0x822aa7000098801e49f724004076ca94003c73e744002c1b86e4008208006f701765880b4080002508000f1206461006e04a87c04ae091c080258080008b02d43880480a669801402dd528007e33283400100804adb01d60480b002c0ec001809421c002e0803fe905cb20807a4258cc00128c4b78003a0820b6900168c803639dd88002a7df7cc00683ef08c00420801b830041c0802408002f9080035b00c1e90070080061f0030d8800608091db0001ec8036ae19e0000208ad98100002c807ccc61d401222cfae00072082d35f00055486221ba068002037c6d800ee85704c003e9c91a000040807d090001f8803808000c10ae938802e080f2650010a4800e8c2910008a08006a100ebc4806a028068002004f1780052080f445002f7c800c09cbc4000e08056ff007eb0808ed21fa4000208074e1002d10805a,
  0x6dc980042c08013df00e5c880380646a800cc8a2120004c08000e92ab208802c084e35300013080060bade40016d4aeb800260800c11005e6480540833a75000134802ed160e8003e08017f3000c448072068f980012080038b0157dc804e1d52b800480800841005b88801019bd68001a0816da1001364817a1d90f00060080059f002ab080f615a46c002208001b1bd474080140276e8004008020510513a88024083b21500009080242e4c2801e80803413000958844a2143dc005e08d8aa30000188024080002f19b3608066080250100612c80420800e2f021690807808000830dd520807e0803a270019ec80960806e7701bd0880060800ceb070cec801e0825b770000f0801e080166d04787480087187e400041defec003e08001fd0df5a0804203631c003408002a50156fc8002047e10000a082554d00024c8012022338001e239e2c006608043e7000510808c,
  0x801b47008e14804213b5a00066451ecc00561e5d580010019a8800362caf54000c080028d025d64804a089191300011080100da7f000180833131000060801a0800f0b00204480220801b0500d518806e021d1c00240843117000064802808002510061bc801e0800aa90053e880720801f7b0860f48006080243d0273a8808a9d374c0156160b48002c081fdf9000b508028089fd6900006080720a43dc00ba6fe268009608000c749db1480b00800b1b0feaec8186083143b00005080a02fffd000d4080374f001208806407b600003c080022d0311e880ec7fee9000420806745000cac802e08000ad0618f0809808291550000e0802a02618c001e08084a90007f0801c0800a8b00d0f88098870da80088080ea19000ca88198080028d2d6318816e11f40c002c026fb4002e01f0f8005a0a88c40008070874002a1550c0007c9148680024,
  0x800e2f001a08800a052a64006805aac4001e14c998000640e164007608006d30021f080120800d3f08ff34805c084be0500032c80060ca658003c08000ef7963d08004041418008401bfc00024080029300e26880d208005992254d4811c46a6b4006c08225430007fc800602ec880082ade58400b008165b9002024800a08001f7080020b0660c1007403851800520800cbb038904808c3e54fc0048080121d01b55c803a080b819001a8880300801c3d03040880ae02e674018e0804fa9001ac0838a2841f40016080009d08000df079681001e08054c500adac804e08000590458b8803e01a734003408007ed068d24802a080139100e2b0804e0800c613c6e34806608002bd005da880080515f800340800061080014b026cd10054065058004808001c90ed918801808057ef00c5e8803c5b82100012080009505c16c802608006c500bcc0801e021f34004e0a36e4f00000880a2080291101994c8040,
  0x818c9d00026c800a080096b02f940804808c7acf0000308012080215f005f64803e0800047080006d08b7f1000c0800241007bb8800602c36c0012080a4ed001b8880820801cf300825c805002732c00240800a3d003d94800acd26a80086080309100b9448132080074b0045b881f2080085d06905c852e1d44b80078042448007c221b500002080b309002ac4800472fa8c0054062ea400260807973002990800c8734d800122e3b6400161c6e1800420804963000534802a0487b00036030f54002608db35500003880a808221c9000c08803408038d5002280800608008dd009414806008000891dd90c8056081c06f000208802a080044f0060ac8070456d4400900372840024083bea300024c818e8fef70005a0800a7b02fda480160800cb97cbc90805a080f48500435c802408001510281f480140801b650008848028084ae3d00012c802a08dd3cb00001880b0d60a98011e09e52c04e2,
  0x8032770764f48026180000b8a70c0c00a0806dc30007a4802408008bd042eac800c080005914625c801e08008db00d890805408004930046388042298a4c0002080c3d1002fe0802e08000430f3ec48002430580001e03bc54000403c87c001e080008b060f00801a08026270011bc80400897ea30000cc8042080c317001068800c08039a1002130802408004bd36e808802a019974003001dbbc0048080003517037c801834ee4c005a08000e30248408012083136d0000cc8008621b3c00c03bea74001c080017b1c7d84801408000610331e4806c021e14006a081cdc3000d80805a0d5954064e0801ec5030630814c0a93a800780801a7d18d468804ea4a85c000a080065b0114a8803c5aee80005a095dcc0042099830b00001880500803cd101fef880100802d1d007ff8800226d38c001e08005d178663881140756a00022800b8c000801d5c400040805aa300051c8038,
  0x1ef3c001415366400fa0849d9300007882120806073000c948048080135700202c802e0822a930005b8800654b5ec0032203ab8001c08020ed0048c08032080074b003e3c802e8f8980001808000350800277049951001a52ddc4013c1173cc004a02c2100010082ca2500009080382e3880003a0800a97029db4830206dd3803761d178c000608001af080028d082b91003c096bb80036082341d000264806012fbc40032563ee80046bcceec00080816b0d000af480160d8cc000323ddac4000c0807087000584802e03f018010808010730462d880020813c21000224807c02be84005408010a502c5bc80440556cc004e0a3cd0000406d6980032d0dc3c002408d7f8900002c80fc12dcac006613424806ba2ae05c015c7b5dec002e08001cf0e9cd080020818c7f000154801c04c86c000608004b100ed78801e,
  0x4a1f3c003005cba400560568f0001c085228f00004880ec1a92a0004873fcd00048083079900070080b44934d80060080b9cb0041988024080002b080006573aad100108be5700032035e6c007cd9bec4004e3bac48001203384c000208155dd0013d0813608002a100e6ac8296080444b039748806a080062f0051cc802c0800089123c04818a080b2010009a8811c072a4000120800e210025e4809a01dc280006019adc004a2cc2b80006080038b01480c801e0802ce10046008022283b5402ee080d6550046e0801a52ef7c004e08016690078108016080159127eebc8014121934001608012b300b3d0800208006df00d7fc803a09212e9000018802437353000380801ce102fce0807e080035f0062d4803a08055c9001b9080fe15de7401320800599043c90808447a6f80244175200014406ec88000604796400268100a00106,
  0x2485c014a0803aa9001c90827c080007f42c568806c0237200024d51e3800340800d1f01b5d0802001b0b0001c101c88004802f3b8001208111e500459c8066090356b000018810a0803e57006ee483d8080055d02332c808a048ee0003c0809f6100048880040379200018032c1000420819cc30003b4803009a1940006160740003c080152b00b8688006080ff0d0001d480246d257c001808078fb0042248032080102b0153e0804c08003fb2ceea880860808ce900c89c82022586d8000212a0fc00540800679003cac809a089222b00010880500855dad0000b880100a4c28002c080038b0b614080480800301b8dcb0800a08402f10004ec80500800305023b54800a0403f800324f8f4400280f59c4006608001bb08006b900805905c00b0b88004c0875d7b0000f08014080019108001a5009449003a0807e9d00509480860359680012080670300062c80460800277009768801e,
  0x83be2b000080820e0d0c14013e61a92800180803653037728802abc315400680800c6d02f21c8018adca4c0030080074f2e0e6480c05a86440034081520500014481e00800b5d08229c8036080102500891080680810cb7003760804c0802fd1003f188002386fbc004808003c700e8348012a65e5000ae033ea4001808003d70b657c802e082a799000408803003e1a8006c080010d15dfb0818e080a937001844835808008c332b7f4801a08001610b815080180801ec110cd808004080290300169880780800a1f128e3880b00809ca3002b28803c0a0957900001080220800f4323b22480200aa17c013008009eb39c75c802608001eb045b8082bc152f5800b4080287500c7208074080082312fc6880100800ae70072488050080760f0051c88030a16248001008112a90019388018025e48000c4d73f00036080937300eb74802a08001cd011850802a0801ebb11d8c48074080eadf00167c80420800b1501bbb08036,
  0x803a2b002eec84d008016130102ac805e0c5838004a1b283400040800233032c4c801413058c002408005cb19fc0480060abb60006a079f2c003e065150000a0805c6f00096c801408004c105fc2c801c0f57e4002a15f288003e080729500202c800655ba4000e8069750000c0800125d7a5e8805017b3b8004608053b901350c80c810f574004608331cd000450811c07650802580c1528004208034ff007f348288080137b06b7a4807e0801afb0055d8804607a6f400780803f41000d14800e07ab000016268aac0024731b44001e05d930006608053ff0316ec804e083cb83000348801e08024fb0024cc804e06c7b001260801c8d00504c8024a20924001a3a983800baca31a4000a080094d1656c0815e1da0c40046176cb800180817077000ee8801208085a5004c5c816a08005cfce5210808a08011ef04efec80de,
  0x800eed0064f8808c08564b3000110800a01e0fc008a01fba8003c080a82b000690808a0896c41000024801e080035fd61ca0803608529a300009c803c080205f078bc4801201a478002a2f784c001a080226300c370800c0800e4b0183588004080040f149fd080bc04da6800649589b0006c032118003e1ae81401f60811093001b90801406cb68000608005110100048028083d5790005dc80aa0875775000028804008022670a4c5880360a48b9f00000c82a00681b403ce08015f7001fd0800608159070011e4803008004a3071504803c85ba0c004c9459fc004e77bf68002a08000c12981ac801a08001bb02963080120800fe916523c805e2ada70000207a11c00220807439004f988050081b5930001d880460c03cc001e080059f105c60800c08010f10054d880500802cdb0acd7880ca1be46c010a648640008408161210004d8828e06943400c4080279501d1b48120,
  0x80040900434c80120804d590003e880040810fb50005d080600800c310be2308032084cfb1000064803008008bd06222480360800071029a80802a080258100713c802e051630003c0b8b78003208009770022c48022cb4690001418000130e80b8803601a95c009a026ec800500b3c08001c02913000f8085179700016081129d6a04000c4c8834006e0800407d9b488807e08281d500088480a008026dd00407481c25ca91803600800a310092588014080410b000520802408000b5080016728afc9008e09140400500c68ce500000480a2080332b00cb188078080296f07c978803a080042d1e804c806209ba5000040317e8001a76096c00160800175014568809c0743d000740802b970094d8800a080004f08004090d6b25001a4dc7e00052080082906189c8002128408004c0cdaa0015e5a4e5c0078146cfc01980800209007ec482f4023c5c001c08018a718783c801e,
  0xec8a4000e180f980016080ca2500084c80904e56f4001a12ff0800106bf6e8006c080017b54eb50818277894c0276d6be00002e080247f000c6c803c080078d4fc824800c081289b0001ec800608007bb105fd8802c5ad2d00016368034000608001750800337014989004e051c3c000e081ddd70001c0800c03a0a800be08007db014e8c804e080015101221080300800fb3289830800c0fd578008a01a70c00020802fab08d800804c27bfb800480800cf10035e883b602a81400a823c804007086174400120804ded003528802a076a3400022b54c0001008007eb211b60805c1558d8002807f6980030080016f6e72b8802c098c200024029188004c0801b310a9e00805a39b5a400140802db301109c806c056f9c003a0805149000348802a080375d0097ec835408000c160581480aa08002570125c88544094b000032,
  0x3d3b0006608001f308861480265ef6780040082b9f90004988042b0c994053c08339610008848028080bd0d0026ac801803990c003008001cd1bcce4801440402c003a994bc00012080788b00066c8092066b180042356f9c00e4080644f01f89480060801a11000da0801c15502800020801a23005b34808808001b70a323c824c080026900e55c803c0800a9f015a748042080025f68a6c080382c641000540801105003448800a08137c900015c80080806f7900167c801e1962f80016080014b6fa0bc80061e6bd00020080b39b005ed080120fac6c000466689400b4080009d11930480780800c254e0384816e0467d0027808000675e8e00827c08000e93aa64880240800737031fc0800a0c56040006103920004a0816361000b14802208044db0041b880742649a0002e078654004e562e7800d408001f71606c081860800ad900b1bc800c29dcbc004c,
  0x918ca4000c2a4acc006408031a90029f4801e12103800449e9180004608004cd090dec819401d804042c080060d022a9c80820802b990035708018080003d9d17c0800808004bd020d70801001e630007801b060003209017c00460800bcf6944d080420800be9103674804a08bcd800be04cd04001a0842ecb00005880100cf46800bc0814b49001e10809c0803eef0017f880229f5afc005a080919d0004208060297d20000e08061e100e624800a4e1f50000c0801a051003388020080098f0099c8801c08005810682e0800c08001cf12541880ba1099a401400b870c04de08c3b8015c026d60005c080076104b5a880040250e0002c059ea8001c08000b32cb9b080aa08081df00166c803a080766f00259880200809b95006338801c2596b0000e0836de10000448096900188011a08001750f247480240800a3d00696480a01ef03c001e,
  0x2f14e4001616d6100156081ffff0002ac803208014d500998083480e6930029e2fee6c015834e08c001e084bc3d0000388034041460006c08010a31c1ec88066081ac1d0007bc80260801c4b0009708016080bd170001a4803c0a49ac001e02a99000081aac8000180332f0002e1074cc000e877948003025ccb8009408001fd00d35080020800ed5059524801e03787000180802bbd000ee0804c0800043080029305eb79005c02147000640a6db8000c0803daf00e85080d808001c92c790084bc0800137276c788012437e5c002a08170bf0003308098080138700a520803c66f4a8011401aa4000c008002c500b6c0802e41f46c007a082e5bf000050800c0827b990000f880e8080481d002388803632004c00c20800b930c09f8802a08000b503eadc802208002a10552008018085ce8d000030801e019704002404d1cc000c0ebc440008,
  0xbac2c4002a080020b08004a301c4d1000ec2e2a400121abdb00028080026500ff608062080016108001df0cecfd000a0843c3f000168801e08011d1001554801208006a30036a880603b7588002408000835efce0803029b980003c0817dfd0000d8806008006c5092988806c0805c09029eb08084080100f0179e88074209180036ad9e51c009008012530da724805c0800edb0178cc800a307140004a0801871000a9c802e0810213002490806e0800dcd02d94c800c0800151333f3480700808be100a65c802c080057701d444801e080bfdd000e98803408000077e9000800e041fcc000a28ee1000120800a6f09eb5c815e0807b350034f0811a080499700050c809c096136900001482200801f01000e9480386b1fac00160937c800260e82c4002a080a5a90035788066521bdc0058080a4570015fc8080080042dcb069c80120800509060d78802e0800b89005694805408005d5a98bc4801e08002cf0ea25880540800b470649808062,
  0x801b4700b4e88034080402b004800802608007573a862c8172080128f0068708138080274d000c60803208002593818bc85325227380074080723b00785080dc0803aa9050e38800803a01800480800b7b002008800c01b3400016080800300036c801206a17000260839f5900049c8016081c2830018788014081580500187080a008439d5000090800c297558000e0df6f40066028730003408000d3015d08805cbf5150016867126000544f4b48000608024d901402c801c080020b440a54801e0935e8004408118c70004108094080015b01a3288284080067f0e2fc0803c080629f016498803a3cff3c00a808946bb00006c807408204fb0003048036080eaf50005b0811a0800641358874835a0806fa3001028800a1111bc00a2daf9d0002a080f5f9000174800608000e93d51b080320440e4002a080c1730002f880303f4178007850eb08005a080a3a50005fc8004cbbcec0024,
  0x3f45c006e04ccf0004c08023ef09f7f880da106f5400489de17c00c4528924006608017f518ba6080b00800923005b00826e022d1c0296080a56d000458814a0810a11000a5480164b34c80024029c70000c0cc138007e49e18c003e080a3af00082080180804783002890804008002ab4f95f0809008017091c63b0801e3cc3fc001a057920001e080078b72f03480183cbb2400e20803517055cb080ea2597940014af03b4004202dfd000c4080044521046883920803c1701423482f801fe9c00148b50f40040117edc00085821f4008e0800bcb005100800808591dd00023080284b10e000300825bdf0000c0811a0805197013e84814a0800515008d18800e080185500311c800610c570003491972800020800b5d0015ac805e95c8080068081a0a1001ac8804223728c000c080016f080017b01f34d000454f2ac0026,
  0x800335d99fe4802224be20025402bc880388083450b00037880065024dc00060801d990a72b080140801eef006658802a0800101080015103061d000a191c400020080046902308080580bee30001a08002f907e2748006092e02d000010801c2945b8000208250db000e4480240203b40034080045500bb2c803c0369cc00e4021f84009808009eb079ffc80940809f9100eb148020091bc4003008205b50006f4835a0a20c800240817f510024708088adc0a000c008141b900156080786813300042104e14001e69f7b0002a440f34005c081b3430000ec805a0806601007d3080280f9de000060879db900018c80960803a5b003168820008009a92393f88090082827700042880e408012410de1008024080a0bd000a5880f6ac2dc4001c08003a12d696c802408ec14005a08000c14b5ef8802a076f5c0018699084001809334d500000c802a08016d9007e908012,
  0x8000470e5800801a078a24004c08004c7014f7c804211a030003c047b0800300801999006408802a0801807000b04804404a42c00180800b8d01935480240801dd7026c448006081c8610003c8800a0800e090037ec8078030d14000801bd8400606e5d740018080062f018e4480a6cf3588012e1035ec002a08125ad00051880780739a8000c77a550001008195850002d0803208001c9cb98dc80a05ad76400808e9f3c02dc06a7d400c0030cd4027c080059303ee348108080f877002524800a3f9a38001e01c56c000c0800a49016164800e08003d12cb1488082080dbad00624c8084081412b00074480800f4ea4001608007eb03edf0804a080da050045f4800a08af9c1000018807e08049030097a4807a880538000a080ba0700048c805c0803e87001114804c08006a100297c811612c92801d808058df005118805c080163922aea080340be9f800aa,
  0x8020ef02d4c0801e1494ec002a0804cf30073f08058080673f01c800800c05d7c8002c77bdb0001c159678000835cca8001e101bfc0018082789b0006ec80040d11e40056083300b000128810e022534007e0804bb30012708058080194907a820803e027c7c01680801aff002cec80fa0ed4e00012080678100f714800cab831c00480812889000c2483aa08000a702990080d008ac2eb00006080ba632d8400fe080074f00305080100801e4f001470801867662000025686dc00482bb044002419a0a4002808080230001bc800e0b532990000088024028250002e080460301da6c835018caac00100803a870003e4802a612f6000a45ed068000a2d0594001e08003e500439880c20812503002b1c80be0803c8900076883849e6d00002c080025f0112a880d80ff2d8000c0802cff003ca0800c0801c8d00519880305b6be80034,
  0x5f870001695ceec001a3d1cf0008408002951000b881302ce39800b4062280013498b948003a02952c003e050588000602186c008e3273000194610168031c0806ebd0014a081927d5764001a104d580006047b8400182c134400840809e3b000ab4803a05e6b0003c08000df0c1068803e5cd604000407c80c005608b413700002880340813c1b00018080aa83c5c400580d767c00c29bfe78019e0248b400422de0c800ae041d940070080016700a6a480320802029020d2880220812d73000c0c80360802605038d18800e0802e7900614c822608041b7035280802608040bd0006a4802a1305a0003a100000b1e76d48054080dd1500615c801a0801b251ad0b080c64c92dc02084461cc0180080ba790028ec80300800259011ae48030036ffc000e0800a8500162880160a45140356,
  0x87e5110000c88022d7895c001a0b64400016039d5c004808002e70157148054282e94001ecf28e0018808001cf01301080662e52cc00246b46d400360a7c50003a080008325173c800808009079414dc808203e988005a02496c001e08007cf015678801801c2d8001208144910023dc80540804e8b0056ac804204fc68001408058d300e470801601aed4005a0578d0003077cc7000120807c490007ec800c07d334003e08001c1080040702ce79002aa1e00c0076080004308000c50358c9017c08007c900214085ca0800dcd0056fc800439ed0c004a0e8510000a08009fd07f17c807808164110000cc80261bb5c000340800371004d88811402b410000e0553f40052049290002c0c64b8002218e75400148cf854006a080107912fd0880240809e0b000570807e8512a4000c1be3f4001208017230ea6788014,
  0x914df700004882360800d81005dc4806426bddc02460803f41025f08802a08d7bc0002083848b00029080120800ac10039148096081d71f00008080e8080009d02aed080180800fd3001c808096080016f01bfcc8002080179f02ce70805a0811a3d000d8480120881f3b000038800c0800d1353eb20801e07484c008e03ac3802180800c890082d880fa08127610008c4804808003fd00d584803c045204000816339c000a08000470800061069f19009c0800aab00198080a408002ef0127588250262de800eaa2b1cc0144a792bc008c06d1bc001e058ce800240836600012080279b00104c800c0800161080016f018ae5001e028c88001e082824300019c801e201830001c0dd3e8004e0800d85001af48030378594005408002690164c4801404387c003c085dbb300016c80c6080a2290009888028080028d0072d880300e7ca801a00c80d8049208071d10040cc80f60823ea30004d88078,
  0x80370701b530805e0819841000354803c08021e504602c8080bb729c000c085553500002c8058086968f000084805a08002cf3ca800801a11e7b4002e080078d00405080621dfcec000a306f48009c0800757002e20805a08049e5017c1c80240ee7940008081aa53001e4480a2080314b041ed081320a61e4003608002090448c0801c08492a30002888008080269f0025a882f209cf2b300000c80b00801069017a5c80ee080595d000a9880e6060214004008165f70005048038080545f0049b4802a080058f00651880a008013f938bd28803c08169870000f0800c2d62b8002a080019100cd5c80720804577000cc0800628629c0060080161b19da0c800e07800801180f5418016e081f9430007bc802c0568cc00b8147da4003802a2a400045f4a5c001a01aa3800300808d5b000728803a0ef574000802b9cc003c080fa07000664805a0232280018766a080118,
  0x723cd0001645333c00180804c67000984800e0800071203fd88042074f8c001c5ff2a4005609963cf00001080820d46f40056024020001e26a40400180800463006fec8034080004708000b528f44d0008083e83100043c805a08146690008a8808e0556a400260303a002fe080035b004314804a2af05000040846f61000498802acd9cd400182c019c00200806ac10003d4800c3289ac003a028668009602a7ec01100801a2309d92482da08003770064988098080cce500510880b2244e54015c0539940026091fa01000020800608000890295acc00611a7d80040025b7800140800db70044e0805e4d5ca402e808002f528148481200806fa3011274801e019ed8001450fd700040080011b05f5b0801a79601c001e0801471008200804e08033a100085480180802225083134802808021f50271bc806e08228d900036883181631a80114,
  0xc74f700018082728d000060804e080044546406480420800397080086900498100540809acf001848800c0807beb013440800eb73c8c00600801df9003164800a08001c95a6d508078080009d0e77e08080045fa0019607491c024010000973b0184802c03e2f4002e0802d9d0163808068164290000c08001f7080028301286900760642fc00840804751002e2c802c080929900293c8054082258b0006ac80ca0a3c5001e87de340009c081005d00177880124c17d400120805f330008c0802a785bb40006080230b0bb960805208d12ff00003c800ec001600060020c60002808000250bc430802c0808d01007b08802808806f30000a8801a155c84000401a55c017a526b48030087b298002c064160004e0c06440012080587b010ae0801e04e73c003a0802da1006330800608003f100600c80e6080ef1b0001a8813c0e51a00248031ff000783ea5e00018,
  0x8005c90d1c04803e01c06000240b06d8022616bd74000e81feb0001c01d808001802035800620845ea100019480d05b6bfc00cc08000c705403c822e03de9002e204158c007808069e5013ca480440809395004a3c800c037ce4003c2c09d4001e0802d61000848800c080872f004f30803001c570001c080528100577880500a5358001e08c1dff00004c800c1f0f7c001c095bbc00200800e4b002a94800c08048010043cc8190080021d0197ac802a08008591b960080080802683002b30804e316f3c0030080b70500058480182ea23c001c03dcd4002612ac4001544726c800fe02749c01b0083774b0003c481da034a68013008983cb0000d880f2080215b006ecc810c080207d02957480b00801fe100c0c4802a080663b0005c8806408023bf00357080202641d0003c0804c07008198801208037f301d36c807608e638000c,
  0xa586400ec080b32d00039481ea0479700006080efe900171c808020563c00160b99b80038080566b01b508806408002d728f6e0801808070c30153308072080134902a02480480260ac001e08000fb0cc9c0803c019758001408008410028a0804e080018d027c6480a6316a5801020816e0700048c802608001750a4b78800c58c130000a08051a7032b74807e081dcd500054080de0800ce302646c81c2113a00000208029870adc0c802893bc0400d40853b91000164803c0809d9f00af24805e08011c3001fb0806e08194e9000284805a02e640000c08af835000028800c08003770751308046080025708002cf00c54d020608862d500002880189eb9b8004601e66c000ed2256002580b6870009c01e18800b40f42d0000a0800a390049ec801a2e41b8004008008ef00b628805a080486b000c9c802c081228f00010c80360926edb000010800a91c35c002a19d7a80006,
  0x800599007c588078022c48003a0801069000f9c80c6080005308000590a63390062082874d00078480fcb9f30c00340808b0900174c802a080468b000540801808005b33ffb70802a080d6e1000474800e08001c9009be08022080006b2f5b6c806e0801021034b8080420ba27400460800b29047cd0806809768190000208090028d8000d89c39b000d831226002a63614a402680800bdd52464c80320800c25113f2080100bb980004e0800bb901e894801e0845c83000048800c1dcd90000e0d96e40066080569b0002a880520869b9900017482122021e0002a080e2570011d4802e083879b0002d0805a08007d301e8ac809608005cb00ad7080180388e0002601abcc015c056dc4001680a8d0003808115d900088081ea080ddcb00243c81283103b40076080019908002770159910092c5f3d4000c080a44d000b54805e0800edb136e18807208189010000fc80d47e415401bc3892cc001c,
  0x8024670030dc801c080042d00a4f4802a08000490494708024080474b048fa8817a01aa0c005408000ef0719dc804808103a30010bc808cc63604013208002f506cb6082c408018b9000c2880ba8517c4035a080276d00317080060800ffb00310c8004059a6c00060801afb081f908150153450001e6c2994002c08017b30f4b7c80040801393037df48012100001d2cd5d080840800a81080d788006081753300009c80027334f8002208020e70847448012080f413000450805c085ea630000b880367063c4002e0801b3b00411080260a98ec00160801387039948803c054a8000181c2c90001e08008e90a245c80660808b2100052880120806a7b00075c80920800577017e00801c0539b8001e08002393142d4809602502002b2080016f00fa5c82ba0800833001d38803a08003f101376480c0080341901359c800e080163900c448800418b4f000a408301fd000128800a0f57cc00323882d00084,
  0x2a3bdc00321ca170003c7933d800060a1d4c0004080004908000b314f095009608031d5060be8803c2a4440006801b61000364ffb7c0094081bc370000b4823c03b40400ac01992c011c08097b100b7748018080008302e424812a3453f003b0083e2b7000130801c03ca08003008010254a58a8802a0800209038934807e082425f0003188042080092b0046a48062074d40001008012b50046e08014718f58002a070184006c01dad400a610000070800167b97901401a0854da900026c80647eefdc00720800833162720804408006fd1760c8802806d758003808523f700017880a2b56bd400969e51d8028e08016d900301c80600845f1d00010480a01000059133bfc841c0345d4000a0800043266400800c08d58e30000188014080015d00ae4080301cd020000a08001990217ec800c204da400565d0368001c1a4810000e080069d069d9c800c,
  0x244b0c003ed57f00001e45c5cc001c17ff64000e08001b10257f0800c08002339c61b8807621b0dc0024080041904164c80380c1c3400540bf4ec001616cce000b6080049d029e04802408006850bfdbc800a0800af310705880c208202930005cc804606fee8000217aed4002446ba04003c080049300eefc80220801b6b04f500805008002f922cca08018080b8af0001708010080240509ced0808a09b7f0d00000c801408129d90015d480240801069002ec4801e0805e9f011bf080460800e8f06ecdc80a41a4824003a056dd80014080040f0cdbe0811a0809e17003f14888206885800123226dc00288482ec00360688c80026a6d344001667c6b00092b598bc005e080057764db508020088cf00006080fc43000154800a0801aab02931080364534bc003c080b80f0012b48026080810d0002608064138528003c0377a00066,
  0x8006cd10575c802c08000e3025784801801c984001e074528005408000a302dce080240a56963000008809a0800653158f04808056804c0102346720005e080169700e94c807a01ca90007808017f5006d00801c0801a4d0051d8801e080031d01aa9c80b002241401aa0304e8034e08004b1009f7480d6080033b1005308038080bfd5003f20805e080a03f0066fc801e036048005408001b1080026901848100503f112000160837bf500012c800208001510193f0800c0e7668001c08000e314f220800c4e23b80062087254002e0800c6d00e2988020080a7ed004d08801608005cf151efc80261883f00004a3a4d800e00801763082e2880a0080ea7d004c388024080046978bb2080720822409000dbc801808006072d85a4801a0243080018080075532cee880241f02a000d804fa50005a08023e3007cb48208288c24054608006ad0049e08030080121f00c600800802c470003a,
  0x2865c002401fd4c003208000e50132b8801208041f90210048010697d3400145e39fc00241684c40030074b3c001e083f989000098805a137bf4006408007c9004d7c803e08006c502567083420804aef001ce48334087198d000054801e0804b31011f2880080805e07001118808e09915c002408006b90035ac8032080003d088db0803620014400d008329870004bc806c08004691c4f9480200811a3b00113c801601dfa0000ed43b340010518ea4000816d5fc001208004d50140508076082578f00009c805417358c00c608000610a45b08030a0ad90000c080099b001ba8800c080aefd001f8080140800bb9011db8805ad0793c00160851a97000198806805f5e800f602320400821ad348051015358800180517f8004208050c90015cc803c0e561400120800655009d688092080bd4f0080e480180530a4002a08016af007b20800a,
  0x53c32c0024b07634001c08007c309adf480240f6e4c0018080d2f10018cc803c0813eef001ddc80620e814800280800257080028d0081d9009008284e10006488042506f04015c0802d490176048002080badd00296880b80906a802400b1378009e16e49c00be080010d025680802a0800fd33660b480200d2d9c005a0820a3b0001a881360960b2900000c837805f60400260800557194630800a02b4c400180805f110181d4802608013ff02350080660800f5b0096ec805a055a800006080a283005e548028080300d00d86c807e53bff80050028ad800460843e2300008480da0807f5b002a2880060822df500045480400cf78c035c080099b201284801208054130006e0800a0802911002cc4806e0808d7900d39080ca08007db32f04c836824164c002e0800827025cb08014957a1800400804dcf0110e8802408002870b3c40806c0800dcd1af1d8800608002a55b8684801a0ffe380022,
  0x4d1d84000a169458000c080061100cb408146d7df5c002a8e24a0001c08003f10151f8803603bba4012c080008905c5d481800805d3d011fac80e01c9f04002403a1fc000a2ffda8001a080413b01d3d4804008004e11dcb74802a08012370012c0809008001a3016860801801b630004a02daac005a080023b01afc882220801a03000fc482b21fff0000160804031002c4c803c094e6c002a0804d59001c0880060800dc922be6480062363d0001208004c70bc70c80204bccd4003002027c006c080d91b000e9c816208024d700403083100741f0006e03d4fc0022b55690000808004690238c08004080064920c5988006080057700918c800202d35800280800a9f27a48880c00836d6300004880ea50304c014008033d3002204802208010b115f9c0804e23bdc4001408086990001cc80549a066c027008053ff00e7c4802a039260008a,
  0x8017d504f6f880aa0803a27000f5c8070087be630000848018080078d5f7b04805408006fb00897c80980801d21009e14801201a858011808093dd000858803c0800071050e50802604135c0018080169f1769b480300807079009dcc804e080102101e2088208177168024819b218004008001b100c948809208019ab000c1480be488598002407adf0001e080005308006c5050155005a0bd060011c080801d00047880406eb8a8003209c35c00280933e401100810033002404800a08000b301d10080081d2a3000243dba4800040266a00024080023b00cb88803c080011902d060802c04446800160802b7b003804806808012af15b6bc812c5c7dcc018008001a5275bcc8048970d24027606c818026a080ccd100013c80160801877014b6880f008008e9045b2880080802359001f788010085aeed0002e8802402bb60001808043bd000390803659c97c0014a75acc0018,
  0x8e5d0b0000148034162624007a080030166484080b405e138005408018d9013630800ac04134005c080019101fdec804608007eb00f8e8803008000958c218880020922340022ae1fb0000edc0c4c005a082b951000160816e20bfdc01a20800f4d0258c0833c0801e2f001ab88012128604002408055f30175a4803846d78c00540800337026ccc80c408002590104648050be625c0046031650009e080006b055534800438c8440020082d00d000454801808049690004b48004bae574002a06f78000140287980024080de7700019080340800a850536288002082ffe70000ec80420801d1b001d60802a7b53bc01f2080d7570002f88408a572b8028609b219500000c80420814b7b001ae880540800773022f20800636c0b400060800425167538802c0802267050e90800608046e5001a2c80120800199042a00800608013c3001bc4802808045f500342c8006028c0800c0,
  0x8006b93a04bc819e080052f5af700805e1706f4001808000d30800257018505000c2fb4f40030080013d09138c804e08000670cf30080081830500048080036d0209e080460bebcc013e0f4968011c0800dff3fd5a08066d280b40042ca6ed002468990e400b212eee0009e0807957014024809c080bfad000b1481de08000b32bfb30807e0262d4000208007cf09899080161ed9a400380805cc9009274800c083b1d10004c48076080044908004a900729100180800871129720804208006830226bc800e080009d11bc40803a0894540002215a08000a080259301005c8078081c06f00036c801e0b3e3800203204080058080039700bef8807e031e540014080139f05083c805409182c00e8044c340498d215540048080277f02a87c80264844f000160803145003a748020083a8730003bc80ae084c0210001a881d813fa88002c08030910023e0802e080026524e94c8014,
  0x8002f508dd5880760326f400800801145021664804c0800a8500258c8134aa635c00760800c110b9eb08248080010100e000815408003f10e7a98803612ac44000e49fa30001c607548006e080002b080007fa18d6d00580803d2100f8048014081a64b0000f480040caadc000608007b5021030806e240e2c00220363f00042c10c5c00200935d39000014808e03b7f0013408b2e7f000028817e6afb3c0012080009563ec28806802117800d0082698007a2af19403a80800e2133160c80c60802e2500ca18801608008211448948096080a7290004b08030080019121b8b0800c08001616fe20880a808005776e0ad8801a01ee1400c6466b68008a081c433000ab4807886ebc40028080095f00eb8c8054080023b07b54c80560800d3f006b80809a0801a51000fe4803608002a1009360800e083bcdd00023c801608001190793c880f00a06980194080013d03a19080040404880026,
  0x7619b000420a465c00460803d9d0070e0803c106c68002601fabc003c0d48ac002a3834d0005ad3270c006c08009c71dd5cc812406c4ec011408034c900f7bc805408003714288a4802c0802911009454806a0805567025980808c0808837002fd8805a0360140042c01430004608003f1004bb480207c6edc0046080acd9000198809e45d10c007c081432900230483501dcc8c010203d900001608000fb20294480060808b130038888164080c7cf005600815a080003d2760b481a424cc3c003c15230400540802629027abc80240802443000a14803e0800e35091c6080122effcc00120a905800700801633000ca8802658004c000401a3dc0002083071b0007a08024080cb53007dc880ca08ce69300008481ca084a3001240800a61031c08803c0805f3b000450801a0f13cc0036053f90006c01da38001634e9840032,
  0x2ee7c029a31d3e002b808e58e3000050804601b774002a0808e25000b70806c08008ad117a38800808005db0251a88082080bbb1008b14805608132cd0001588012214a0c003c0800af3006e6c805823544c001201d6880066080049d00b00480b69b7a10004608003550aacdc8096080016f080019100fdf9002a822d5c00184239cc00060806d3f002718800e080015b877c3480162727c0000806ffb000160802ddf00c60c801409f1dc0070080033dc2ebcc802a08026b30013c8801a0803fbf000c1c8046565ab8001208317ab0001bc806e080033b12596880cc08e5049000010879c0b3718003015ff780014087fd0004808000bf080017f0acd010022080147501b72c8006080049301c2f080087589e0005e083135500006c80240802173000894802a0826d29000078801e080004304428c80da0450280006084e6d700013c802e0807267001950800e05a2cc006a08000e90800125023a010008,
  0xfc6900002268c6400ea0805f9502048880ca080189b02079c80de289788008008006530022d8801c080064d012870804818df80003297066c0018113ca400040801871035424800c04aa9c002c080181d00533c80827e3bd00092080479900152c817e036e1001b60b35ec03b408000f13ee17c80685227fc006a08033b902200880b4089086500003080140688b8008e080c4bb001af4800e08004cf013a508078c390e00012b42074001e08018c70d1fc080120250940004080049333c8948050080103f3a0d5c801e11e208005401ca3000100731700080080619d0008b0802a0804e0b0004cc800ab850a8009c0582f0002605ed74000a0801c1301ee70800ea611c4004e205f58010271bd2c0006081b1c9000c8880d00dcff80008b67358001e0831bf700006480220805d0b00ec28806e0808ff9000b848144,
  0x1855c8004238bdac00023273a00052087c1cb000024801408008c32fee94800a0801073170f408048085aedb000150806c08000e508002ef012fa90026080514900116c81ba3acc6800203958a8000a080119b018f54809c09d13403140803463030c7c80540bae8f9000004812a0801159001ba88048141528004404a6f000a0b202f00050080059f0034d0804806c560000a0809bb700122480380803143006f5c800401b8ac00c6080115f017ef8802a0800a678c9f64806c05939400140800e570016e4808a080023b080041b01d32100de02734401c6081c7630000d8806c080015108004ff024b4100325b5244001003b784001a39998800120802beb046de4803402894402c6080e4eb0033b082b8041500002a080031d8a25e480164f9f8000300805fe700192080080845d1f000410800408009eb08113880420800e3b00666c80120800859035fa0804208004e106744c81585dc9d4005e,
  0x32ed68002806afc8006c59ab400008080006d308db080c0080534100557080ee080243d000a148072084908b000090801802ba400048080030100609081c414481802f808021590edb8881e6266004000c08004fd003e1c8068080671300101c801032d62400020802a4f092120800c0800b992bad2880c40800649105cc0803e0800ce30092fc80062062e8005406511000340800e9500cb58804443ff60006c4a6c08000408000a71e1ec0813208019c7012534806e021e8000180804409005bd0801c11b8d80048081053d0008b88182080145904eb24832a301d300252085642900004c80041f844400c208000df02d400802e03fbac001e0801723000a388006d02e7c0026080b4650001f0801c036768004a0552d4002e08051790016f88026030b5c002e080139304dc4080f002bc200012080006742879c80f80c8834000a0803901003d688048,
  0x3f085c00160628e00008468f100028080003b08007d303e28100140805a4d0004588078098548007e33db74001041fd84005a0edfa800a8d503d8000e080048b00c26c80300236a4004602e2c000d40803d370335d8800c53ab8000720d2d3c0006227dd000120291dc001608020ab02c1c0800610000134b5a3c802a029e20001e0804c8d02b5b4808c261ebc003a080010d0109c880300802a5f012d9880360f636c00488a31a4007e04bb40010249631400320af359d00000886dc08002770dbd208056a41fdc00040cf81c002608002e718e9e0808405d128004c55f50000020805777001c1c803408016eb0307d480060802abb0053e8802a60795c0012024450005c2023d8000608041e7039424802402879c006c0898083000034800601cd6000540800a3d00c548803a0800cb50051cc800e,
  0xe367c004a1212100100080008306633080b00b7b3000363321f400180793b4002a0810aff001a00802e17d93c000e0e79080090082d08f000ad8800c08066070093d0803008e40910000108004057d08001e0cc6cc00560802273001100802208006c501d3c480aa131c4801a4023260009406592800e40a82d000e094b670019008003590d4a9080f808003050780a0816c06b6b8009c02337000b6031f540058080075587083480440812e4005e047490002003bd50003a38e1ac002a080113903dae88030082e8b9000228803808007b5021d588046080062b01a6c480145ff6fc00360801bc508184880240811c2300133085500800a9300b9d0800e4df024001e08001e702dd7880f01420d8000a3e40fc000c08149c500264c807202ffb800b6080067f08bde4801601dfd0005a0998940038,
  0x8341d50006bc801c08025ab000fb480180801e07003fb48024d22ea4004e08004690102d8805013506800040800aed54c660814c0805bfd001bc8802808ab5a7000018812602ff64004a1155b8000a080166f001cbc804437bfa4003c099d7c003a08044230026d0808c08010f1071d08800c08012b3006d60800c02c6f8002475598000fa16b54c004203d3c800ce0810f030002e480120696c8001808007cd16c418803a2f720401b20800287080065b00874100822c06ac031e080050ba26f0080480917bbd00003080862a38b4003608000c5021fb880460800f5b227f348008080258106499c80ee08001cd042d8080b0081333d00362080120806a7b009a3480b208002f508002f90082c9000e0743e4007808000bf08000e5860c5d006015895c000c02d3a40046ae6eb8001a080585d000d04805a19bc4000788352d000106c8610001208000a33aff1480742ba8e400a0,
  0x80f8e70019c8805c12a9000058080003b08000890da9d100b6080073700a0ac8010279cfc000c08007131b5bd48152080177705337880c0097053f000028804e1a14b40156252c4000ca3e861400aa08020e7003238800c59c3c0004c18000055ffa78808c080574701f3108022083a2e30001d480180800b8912e1548036306f90005008000df080059901573100160800bfb0141e4805a0818a490006308024135768021e0c653c006c1c030402e20800cf709a09080160800b296cc564806639cf1800d20801337141c9c81020800af300a05080121786d4004a1921a80028bce6c80012080230308c334802c08026d50302bc802408029870102d4801e08034a5006a18805808000835c71f880380815da9001448800a04fcbc00260806dc30094a880ac1ed95000300800cbb00b2b0809808013f3069200820208996a7000054834a0800463008638800408000d301f3e080c804381001300800b47003a50800e,
  0x3799c400e8080172319cbfc80623ee318000608016af0016648018080ff8f001d6c803608279d10002e080580b8470006e0801a2d00871480300801cf300207480ba080006108000c517384100221f80cc002408008c3021c9c80620bf93001aa08034c90020548388c810fc00260813f2b000140802808004273a6fb0804e080017b00af2c80e0080682d000a0480fa08071f500042080060800c61920cf481b201f3d00012066314005e206c70004e080285100093c802003bf8c006008007cd0ee7b480540c8bdc001e080027732d73080121919fc0028ab7a64006c5385cc000c0305dc000608001b10744608056708bd4006a0802519006ae080fe2edd7400ae01e1d8004c12f8100254080082900804880d008029e9000978805606b83400e4925f3402aa0819495000360801435049800400910d71000018803e4d1124006408f73c001e,
  0xc95ac00120802d4d0061388026080015d0800281052c4d0036202540002214c07c002c24a04c002408022db01f2c480342651c4001e1872480014081bee7000190802a06c51400702ea01c0018630e1c000c080962f00102c8002081e03b0000b08046080014b04a10c802609cfb8009401a5b00018080232f0055e080a80dbe700062080116340a884834c2b649400380821f6500007c81bc08022b700192482e2084a7290002a8800408000a3080012512fa810054080032b00d218800c08000c7080044301c5c100324fa09c000c0facf4003a040a10000ea34a7c007e3f9b4800581050d80024080346900e7c0801e080b14d000b948012080058f0685e08042080aa59003fe4803834c874001c08207410009b48012036ab000a2092b2c003008008bf00ad348282080011b03697880b40800ce301740080060802e1f000aec80361da9a80002080049309d8348054,
  0x8107a1003ff8801e2380e4000608830390000208006444fc4001e051908002e08020e3044afc80a2086a7cb0000d880f08eb168000c08145070004808012082d9eb0002f48042080103f00c3d8802a0800047080016711ac9d00200806ef90002848012080056507b3e08030080015d2b34c08010080823f00a1a0809e0800de70bf36c81b003a204005e08020c5002ad88528080183b038e3883540d6a10002c081f2bf0010d880583282d8001a080340f0030c4800c0800685a5c4f4800407782c0008027a84008208002ef00b8e08026080700f01241c800478c53400321aaad800060897717000104800a0800853c28698802c6139d0001805d0800006084e6df00018480460800f532930b880080809a4b007e288012087e04100008c809a08001cf00c780803008000c1107be0801a080dbcd000fec88a60826ac7000220800608001cd08002bd00b3e5002802e614004204dac000b406a218000608001eb0082148018,
  0x41694400f608647db0000e0804c043998000e02c234001808113390003c4806c035ad4003a89d15000180800e9b04a400802408050ef02b398803e01aeb4000a08003012650988012080729b00069c8066081aad3000348806e0445ac008a08020290025888010027af800084d0248002408e1eb9000070802e1d949c00ce080b3450039f880340802d650007b0811a0802a8304a694810415059c01cca81e9c05cc5f5a24001808000c5089494802e1d79d80006031cec00122f02f80014080564b002ce0800a3828e40032,
]

theorem S0 : RSFrame.seg 52065412000000 52065412997162 0x410400000110500114000114100000414410014410104104000000110004010414104004514004501045514400451514550514554514101155554551554410514515155555155555515455515454555555555555555555555555454555554515555551555555555555554511555555555555555555555555554555555551555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065411991808 0x0 D0 8019 = true := by decide +kernel

theorem F : RSFrame.finOK 52065412000000 52065413000000 52065412997162 0x410400000110500114000114100000414410014410104104000000110004010414104004514004501045514400451514550514554514101155554551554410514515155555155555515455515454555555555555555555555555454555554515555551555555555555554511555555555555555555555555554555555551555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065412 * 1000000 ≤ n → n < 52065413 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065412000000 52065411991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065412 <= b) (hhi : b < 52065413) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065412 52065413 RSData.cov b hb hlo hhi
