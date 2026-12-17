-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065297
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:15.370187+00:00
-- url     : https://prove2.me/submissions/1e3134be-653e-49a6-9eea-97ba38d028c6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065297. Every even n in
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
  0x809e33000bd08026052c24003c0800dd500a03c80e40801ebb0013b480180801df9001864801c08000d308001510cbf35001e495c00000c08005f3061e78801a239a64003c0b530c000401f41c00140800c0b001cb48030080065309e32c800a01c818005408003477325708014080149f00104880820bbf2c00388e53dc005a08067310073a080d0080134318c6008248080006b159d9080dc1140780344236710001e04418c000c080244d02263c80180e98c4001c080030513476c80120801ab900af50804408027ef0046a8801e080193114443c800c125a34004692cc280068066188003c0540a000ba08002870076ac80580801a9300687c801826c2d4000c080833500045c80241afc340086082043d00062080060800cb903d61c802208001fd06e3d080242e53d800080805e1b0202b8801808b6180016030d8c002408000df047b4480b4080f821000474955a,
  0x14439401680805567001964817e3e7210001a08055e700329c800a0f3978002a0806ee30004ec800c0a671c000c0800653003bdc801e08001cf02daf880320e5cac000409dbcc000208101f5002738809a2962a400380849537000104809a0802e2500a740808c137408000416866000321bd36c00e808000f1080015d0a7d3d01c21948f8004a11c65c0180032374020e54826800388fdce80054098a8b900002080300800ffd0743c08052084a509000054815e92ab2000ae188f54000c08355ff0000648022080074b008f588012047244001a080007f080010105c411000456f808003806b548003c01c0a00036c6c05c007e0381680034080045dd847d08012117e04003e0809a7500d570801ccf1ed8009c081042100318080122dc93c01be5eb0200286080ade700081c838a080112d3da7c08036023cc40012,
  0x800cbb086c588002080e5a50055848096080159b00ac28800a080257300084c80064caec8000832c2180180083f8530001a880161a7aa4001407ffcc0018a0b6c400060808d0b001ef880060800779031e5c80120800043277bc880660922813000014805e0214e0004406edb801560807e9b0001c4807e0801d69008c50837e3ba7c40010080d93900012c81040802b990081ec8016080165507abe080421c76c4001e206be000920805f350093f4804c080071f0107ac805009af3bd000014802a0d3d90013c0808bf7000648812e08003fd050c4480645e86840054080153d1e330c804208264a10001688030085cf80018080080500ee38801408017c90ee9f0801c036858000e0bf3f5500000480040802cef0025a480f62c0f2800f80802029009bf88006080a4d5005cd4802e7f8ed000c64fa994002008013452beca481c276960002d408050290005e8801808f9d450000188026,
  0x8005ab0157c4801e65c0c8003c04cca0006a0801085010cbc801201a238003223c5cc01c208018fd00524080c40823797000f18800c0709e000020801cb5001b04801c080024101e74480180848be100009c806c0800083027fe48102108678020a0801bd1000c0c804805394c01260801f4b00175881ec08131e70000f080a20803463004f14801208005ab00caf88044080011908002f503d521003c0800ef91e738880540806155006d00802a121c64000608004a90040608012a2496c00f008001cf03888481d808003c75a2364800201cf58002a08060530004cc801c080024b009a1480080817b7f000d0c8094080002b080ae481beda2dc800360808ab5008404804c0810b8b001b24807e08005650282a884da0babdc004810545c00260354e8004208341950003048006082fd2f0000b8800adad63c001a08042190017c0804e10a6a400060800e5d022ac8802e0809635006dec808008086c5013f84809a,
  0x80089b0019f8800e0803d030023848010403ac400c6080048121210080200cbb4000242b15d8001e01c5ac001c2499540032a18ea00088080010f089970805ad6269c00720802c09000828836002644802f60832d5f0000648052080015b01a208803e0267f4002e0f7350001805592000ae098793900000c8006080524b000af880300810f73002bc8802004c77800e44cc370000608af12300005c800a080006d026130c05c0800061080055706b8790036427f94001208d53bf000088800c084699d000070805e08007cd01c4ac800208015bb037550805408011a1012748803008060cd00797880d2049c54003a0818c6b0000f080c80375a0008e0801795087eac80061b4e180018085cb4f0001f880d89968e802120802f830051d482e849dddc0012080bfe10035c08022080028d080032b030d5d00ce024fe00058080a1b7001050800c08087850016f880024c7e340060,
  0x800bfb12ee28801e5a90f40064a5f774000c0bd11400c20808bbb0064e8834608001cf00db8484d60800049080062b03b1510004151188005408000430b1600804a0c5324000c7adf2c003008148a300010c804e081a7590000c88066500f0c00100802965000dec800e080453100d4508016bfa99c0030080e1e500501c80604d5c5c00200801d390025948018080148d00316c809c08001cd080047f01a2ad001e03e62000180843b350000d0800a0945edf00000c802408006cd00236480200803b110005e4800602c6d800400800a632a04f8813e86b53c01e8030efc057a4a52180110080501b0014a88078080e4a9001dc880283dfff8002a08006f7037bb4801808001b7028614801e080016108002b3068899000e023f9c001608000b5080010d0166e100241c21680002082ee5b0000bc802a5bdf8000184f4b30000c0800f0b0bc5488046069b7c0068081b6e9000e0c800608505a30000508004,
  0x806f17002eb8803415d2c0003001c02000082bd150007e0804c6701a6b4801c08004090800551005a550024080010108001eb010bcd00140805245003d648010080921500039c800e085489500007080220800a9308f8ec803c08037c9005c048006080050b002cb880780802a73009c488006cc9294004e12f330001403de68002808025b1004a28800c08003fd08005d10072010006488f6400de080130d006588806c080fc61003de0802a0801567001c2c833e0804639004c30838ac0d9ac002e05ade000128d1df400a88d07d4006608008f90035a0801e080163d003edc800807e4dc0046080319f000bb880440814dcb000580800608619a5000034803c080006725bbe480d00800a57004a0480600801e2500413480180818ac0020080316d052f24803a0b3a18006008007270a34e88018080006105a91880060d8d14001a2888380082d72d4c00381c17f4007c08002e72fbcd48006080377f0051908044,
  0x808a4f001c5c8008275a2c00161fd970001e5b29e4003c0b1954003202b7c800580e776801b082a5c8000e4915cc00585f2284008c094c9c0006081a8570014a8808408010bb011030805ece1e4c0060080006b080017f0a7cc502c0080b43d00171482100550e4000adbbe2000920814f950000ac80286ab08400f00d6b5400140479e4001e384698004c080268106b3108014080107b007298800a08006f1025c1480120805045005490805a17c454002a217cc80024170ca0002c080ae9b0074088076080056500393c8062083e5150002f8800c0801b8314ed008042080399101271c807e0d268007da54e52400044a6964000e08010250917988076080ba65000924808402cc9400660271380006022e840012084b3010001088096080283100086480742f3af4004208344350000a0803a0802f29012e348002,
  0x5eb54002a080930b0008b8803c1b5be0001204a4cc005a0818757000a988030319bd8003208013f3000cbc80340801505000d4480600806fbb000ad4801808005953b7d14802608016f902a7608040080031d68112082c024b0e002da0804a1d0143f4821c0800ec3013aac803e0800aed34a73880120e4d3c0016021e580084952ce0006c0800cf10986e8802008005e766fba8800605bb3400360800409073db08046082734006208006c572b50080640b01a8000e0803a4b00598c801c08011051009448062024d60005e31209c008c080b069009e8c802808000e30a5684801808008050036b480ce028e5001e0080013714ca5084ea08003e53d04348006080486b00303080c00c5c10000e080215b0032bc801810225c0064168aec002a07e798000c0569d000500bb7900030080187d007a30811a0862afd00002c80245b0bec0010080116f002b148024,
  0x80006d025620802a5c2374004208003a9013278802a0800029080006107abd5024208003550b9770809a08091db0003e4801a080205f000a88802a0815a69000d34809a0800c830b664083f808042cb005d70805a080023908002930461cd0046080387d000ff0808a08007139b421c803c08057e500048c80ce0801079016b58803c0801b25002630808a080535d01e5e4801e4bbf60007616e3240030229c2c00a4023fe4002808169df0003cc8012080017f0730c8800e08077b300ee548006034fd00028083a67f0001e0807241da7400180800083080016f0de75d008608014d50bd40080be080010f080019904487500f008027c10807e48084062a6c00aa019ef803f0080132701ffa8825808191dd00014880b408111d3001a30812c04ac48005826eb480026089691900002c8028080241705b71c801ab783f8001c0801ec7001740803c3999d8002438e080000208092c30118b480300801d990676b48034184b9c006c04a94c0018,
  0x8018b31712bc805a08097b1000ec88078023608001c080015d4e01e08006080020b080037302a505002a0804bad0003c08120c79c8000fc0520f803540809e230034e080140807721000e98801e573814001e0814c650004408024027e18004608101c9000c24801e080035b0800527006931000e03ead4001208000e308001b1030111000a1f60bc000808001e70090dc801039d734005601ea00000c08013d50a530880064a25d40060082dfc700009480720801ea101be38804c08149170004e080b00807087006f408040080023300864084100bb520001808006a10029f080100800f95016110803802aee000222f7a2c0036080801d0005d081a00803c890037908030215210013c08036bb013cf8804a0806be100027480f615243800400801d950e94d8801a01a0440048a3f78c003c0800a130d181c801e0399e0003608138c7001b34801c07e30c00120805db9001068803608026690785348006,
  0x13805c010c08024af00063c80bc02f1ac00be06900004620d977c00381be81c009c08024c5001eac8096080274d0ca5b880180c09280054080063d0036508042080092f006a0c801806e8e4008a98a698001c08007c9128370809208000f108004250126a5002e0559b0009003177000600801471004fb08020037310003408002d7005ec880540835a73000060800c082ea15000078804e1b0204001a0827b3f000bd88294091a34300001080060801ab900170c864010000110cfa44800c08009d945f9b480080818b59000dfc808201e9d8001e08000e507fecc802cd54624007608040a3012af8802a0823fdb00054c801208027730e14e0803e0809c35003acc802e0324d80014080015b08002690672a1003c080ca550046788034080dc93002c408008083c121000190804e0800df3012424800ac13c8000a2030ffc000e34eaa0003a100001d08000431ad48d003e080ce15000970802e26747403ec,
  0x8019310049ac802808002dd080037700daad005c08085a500416c8024080085f0daf3c802a083190f000280800a080033d0b47bc801e0800fd9009e708014080391d0006b8802a085941300002c80120800293868a3080f40411a800260b4fa4001608001b100d530803808004430eb64081d8080b4dd00123080120426e4002a080486d02dc48805608021b5003604805408009fd0ca744801e0802753088598807e0800ce30139cc800a0800355021648802c2f9d20001e08413c3000134801c080019101674c8050080871f0146cc80040808405001fd480e00803445001f64803408056d50187a480620802ddf00126884840800e270e0a308114080028d016c3880c23ee40c0030080984100799480e2080003d06d8c08020080406704808080040800035080005910dd7900420808951008c64805c0812373002f0c806440dab40104089f79700001c801e080059900575080124614dc0034af0b3c006c10485c002a0804cfd0350b8800201dd34009c4a360c0018,
  0x80476f0012a4800c080346d001f54801e019988009a2ef1c4009c0800d550bf8748486080c437007c2081e6159b94000808075a1003b8c800a0801b3b008970805026b4b000107d8dd00038080169305ef00801204f06c0024084f54d00004c809008018d100149c807e080f0bb00030880180800a3983e718802405ce00008244472c000201ad38012c08002c50765208022b92e9c0012080006708000df1df5990002080135701e56c807e08077b9015068808208062950035ac8014080136d001b948022af888800a40801c8107b28080660802a4f0829c480760800577476628809c0809161002790805438b218000c0801f4901e69080140809b63001ce8806c0800c911fd7b0802a08154b700051480640800a63c5eeb4800e085268006008004cf003fe880640800445055b9081701a7f50002a4ba244000a401988007203767401a40f2cdc02f608008bd1223b080889ce520003e,
  0x80145911ea2081b4080004309121880aa09994c040c4d59a4003e0803d7901ed90806a0800557013b8480687e8a64003a6f3768009e080505300af9c800a2685780018093c3c1000018810408004c703625080a20800eef023024801e0800cb54d015080125649f40046152640000c08007db016338801a18c61c0046100000d080003d273559003c0395d000481a016000300801147007800803e08ac207000044806c8238f4003c0719e402ca0803ff100322082b8080033d061c10800a080f925002ae480122b4e08006601fcd40018080177b12bcdc801e314f4000ba0800f950365c4805c0800c77001474802808083ff00048c8048080554f00063c8038053804000401fbfc005a0d63c800ce08095ad0015a4801804b92c00be17e14000a40bf528002808dee8008408006cd0295e080120c0d5c002c08005a72421a4806a0800185cf5f108032,
  0x80018d0800371009e4100144444d800a808003d1005618808a11971400100801f9d0096fc802c028ef4000a026d7800180dbb5800120800a8b2aa9a4801208009775d51f08002080f653001004809a10000b3320a48802401d1f0008c08033eb00129880ee0800025188e8c80140801837182a34811e4a53c8020601aa3400ac086a8400fe080321d000bc8832409b1b49000010800a06c68400620803ea1000398801c0f3d2000a402fd58002808003350ef6888002081074700019c801c0801b9d000fcc801e10cd70001e080029300a9448060080227f06aac4819e08000e3066ac8805c081f20008a026e64000608004bd03eb0080042c2008000205f2fc002408b7e6900001480b80800083543aec8072080001d08000f12f32390002552d640016706518001408045bb005200801c080017b13ec78800c0810a83000e708026080ae9d00b75c800a08000a708002a10cbf7100322e7a5c00c6,
  0x806b8700653480b00d5f2c02626f264000ba0a9c4400d208027b3001ff88120080f0d3000228800808004ff0057f88036081c495000df4808269865800240801e2b002760800e080330700c304801208282050005208010080254b03f9c0800e03515c007e08000f10ffa48803408001b7013ec0850a080038f02cf4c801808003a90936e48038080e875005b5480340800517bf297480260f16a8008409ded0000c08119ad0016b8801e0c35695000004801c5380ec00020556c0008808002f52953b0802c0800359132458801056cfe80020a2cd78004808e438000408023c50082e0808627db4c0030442b2c007608127c9002b6880561421e400240245cc003c1c0ffc001c081daeb0004a48032086f0370000808046080da5d0003e4805c0d5cdc00cc080233301874c85c208004a95914e0811c08008830901a880700801d21030be88068934bc800361aa6dc0046,
  0x8032e9000fa0800c0819cc3001858800c0800ae773f850807e08005d500652c80ae0805bfd000c388004057cf00002109a3c001c08008a502e2b4805a080262701cc2080980800cbb04123081f208070a50008b481c2080031d0800a130048c900c40213000006080006108001392eda2500300695f400020805fbd00a0f080400275d000263d34cc00521d8560001e08089ff001bfc80541a90ac000208005cf3d4cf8808e01f3d40008080503501de848022080020b0145688060062fe80014456be0003c080037384893880660800eb701b50c804e0801b0506f400800c02c068008805bcf8003e08acfe700006481ea081354d00160880da08005c93b3494816c0800d810fb40c82b80809b1d00108c809807691c0072080738001e065e24006a0d3e78007201b174001e08057d3030fd8801a71107400460802a2f05c7d8806e08016131148ec80c60800a1f00dd6080360804a8700bd5c8028,
  0x80457d003c48810a213ff4001855b64c00240801645009c048028022d1c006c0810e4d000444804808005fb012ffc801e08008835cb098801e080002b08000c7101bd500862916d00004080055108c058805008029d7000a48807c12f15000027da4ac006008027c500d64c803a080050911a79880380801f7501064880d60821187000f8481bc084f903000054801427a8ec000c02023400060800c6d00f2f8801802c248007c08007130021f0800c0802c0f014898805c25f46000760801de102376c837e0f8d7802400d28e8003c0c15c000320bfeb4003601ab90003008bc300006025cdc00820801ac90f4200801e087f4410000cc80200800bc30373fc801c0941f4003e351470003608036610035a4800a0800f070039f080440806a37016d68802a0800815011d1c806c080253d01348c816e08007450034c0802a2b13440058085c273000174806608003f500861082a8,
  0x2cef6005520802ab90012c4801208001bb0560f8806a3e5af40036080020b020e0880d40800fa3106f70807255f4fc00160800a85003de080080801e49000830803416c6c80036080066500a524807885e18c0012084b8e9000048804e288e1c00360800cfb1234208036104b74003c2100b40072080032908a1c880a2c9dcbc00c208024cb0f0110802808000671218c08020080002f053200805408000ad080016101a90900060834dc002808026ad00119480540838783000084801e082642300013880360800dd501bdbc80360800fa7003240800c0800df3055c38801a0809073000974800408238e500035480720800d69004ba8809c3c2c7003b0caf3d0027a08111eb0010ec806e081489f0000e080300838dd700014080b20800e1d00a734806e37cf00003c080772d007868804804ca680046080017f08001c908ff35007a046fb8000c0827fcd0000e080040810a8f0000d880180801b4104084880060800f0b1c28648042,
  0x48e37c000e0a60100046080084100cb1c8014083bfb30001b4802419e9ec0018080775f00c73c800a0804cf3000b70800c08041b7007d2880960800e7503431480020446a8000a424b0c00920ce1b0007208dcfb700004c833408000b5094164803e08001510a2448803608d4f2d000074800a08034910005e8802a08002930156e48020065a34011e1792c8001402d43000100805149001050806c67f78800121c31940104080976f0005b480be08012b3002a30822a0a573400a608005a763f150817408018130adbc88026372904003c0806fcd01d7a4805a080181d0185b080f00dfcf0000a03eb5c000e080012500d4e0803008e33d50000408058081ab000b408000a740bac880140802c570014008198081b3430005908016a65504000c0801867086724800c36bbd40074d0aa5c0054080085302572c80d00801039018d14800695245800180801af30011288014,
  0x9441d900002080ae0ea8b4001e080e0e30028a880fc0472700046082a87500012c801208005930200a0801e02e4f400780941bb900000c800c08079b7002bd4805408017e1015ffc804a08139190000e080521cff5c000c0bde04001208001f3008340802a08000fb02fa3c80201d606c003608029f30194c080040809f430006d88024080028d00c630801e0804087016524800e0248f8000a1169c40032022ae0000a08002770c483c80380824c3d0007f48052080373f0016f88002198acc00a6052908006e08054df00695c8010080015b00ba0c80e48471040038340cdc0036080ea19000328803a08001f7095754806e080078d00f988807008000ad42bb3880a87955b8063008042cb02c7a8814408000d30ae5a080b408190210002b8802c0803c17004460805a08010870161448024025f64006001c184004e062978001c080006d0293108012188a540050080bc6f0003ec8010,
  0x203d8001610000c703bde4801201f4b80048084278b000078803c39774001ee7771cc01e6b50ec8024403291001b01d253000140800bdd24f35880420800ef900991c80a608025e100e598800e9d1684002e0800d3f0fbac0802c0812095000e688070080015151f4c8801e06a37400021a6cc800581ad588008c0803acd004100805e08032e900261c800e0271e80018054838002a872c6c001803676c00360a140800100804945001ff8814a080009708002e7047a3d00a208007cd74829080020800eb166514c8042082969b000ae880be080003583d1448032c92668001e081246d0041e48088080166d00186c801a7444d800120805eb70006ac805e0800ae507d86880660890d5100005480ce05c1200082a4ed7c004a561758000608001c907f01c80040803c5300e94c80740808e690017d48078080076d0044fc80a2080035f0109b881b6d30c3404e6,
  0x3d8b4002c070c1c00940800047242fac81520800b9b0c207880465938d4039c5a177c00f00877207000054820a080102100d23080c602fc1c000810a6e4001c080028183e65c802008337db00017c803608000b303d4b08058039ba000080813157001810806c0801df90018f880ca40509c0008086ead10001ac8006080085908277880d60800d0f070c8c81260fe19000384aa860000a0a3b3c003802699c002e080003b03c780800e0805d790004048118942024000e44de08000c08001a5384a008078080024b0081b081b00277f004fe080185500a49c805a0800e211405008082b64a2c002c08009d900286c80103101dc002a0817065000150805a080109d438bc4800608011d7011c70805a2b6cec0014d9129c00a008002ef0272dc802a18f600000e080cdf70003f4802e08015671b95b8803008018eb0064f880900801db3071c88800208007130b14648036,
  0x800449018a20800e1d4cec001008000c5080013d01e205003808000f106ca84802821080400624d60e0001603f714002637ee3800100d2d6800eca3a1b000ea9eec34002e08001cd2be6c08054080a26b001398802c08449410002c0801696b07c0012080883d0132f080021e6bbc002808000fb31ab8c801805b14c001e0d09b0000608039bf03348c801202a780001e08009eb005e8c8048596eec020a0826fdb000f6081ec0800557017c888036080d6550075b48024080cbdd00126c80240411540018080051762e824806e080696b00914081fe080186716f96480580f081c00ce2319b80036a5fa8400300d262c00120801acf01898880880331c800560800f0b001dec8082080078b4fe13880a408005db004e8080460f00fc001a080019101c340803c0783e8000a08001f3035e4480201b1aa4004c08003a902a84c80060bea700072,
  0xad904008c08001c91e3664810008001c1167d6c808c630c2c00480801b4f01b214801008011a7004a64825a080057702dfa082440800c5b3f5ef8802c080016f0644c0801c0945a80026c9ab1c00228416c800080800595080062f00489900640440a00066080009d1f167c8042080033d0800511005731003254ba640070080615701af4c801a0806fbf00236880400801733006b288032081e817000164806c080c85700850c803c0800db70ad05c8046080006508a408807804a088002a01e93c003e9a5428005abec9c400e43e2d9c0058022efc004456b48c004208004eb8d26e0801c080051504507880481f3ba80152080105139a4ec807e080d21f000128868a080413303053c8006080029308c4f8803408010e7003b10801e084f93700003c8062644c30000409af20300001880127886c400140b2714000a08001a59cca98801441f5a0000a0659dc000c08023bf003b04802a,
  0x80037102125c8034ca829400780e2c5c000c7f24a40008080033d01ccdc80d2080079d001db080040818ceb0000a880441c92e000845e3e0800a66775140002080655700a4188046080024b03b7b48042cc622801ee03409c0064b30874000803e4f4005208006fb0040e080a80800371ac5f308012543ec400cc3a019401a008009f5110c6c813c080095900473480c804f61c001c080491900a95c802639ac88006c0808c1d0001d080180824e11000bc0800c047858008808018770f43f881e21310e4012a0801f7b003c00812c08018490012488018080024b3f79f8802408004276e2cb0800e3e506400a80803dbb0014bc804e08011d70042b880300805aa9000ec880401086d8004405dac0001608006a302c91c8092080044306e510802e08012313301d481260800d21273c4880b42b67a0005008708bf00004080460800d3f00368480aa01c8a00196,
  0x695ac8001c4ec5400020364c00015608003f1004f348042095164f000010800408015cd21d0f8801408043ed0495e0800a0805e5700aa94809e08002c5005c30805e3de33c001402d7b400a00803929002424806c2b5b6400b0989df4012c08036ad0095fc8082044fb804a6123754009008001cfc6611c801c0825939000834801e0800595426af880180800ae7021d38801e7a717400126b28d8001e1f48140096080164f2a4d40801e4790f4003008028310024cc801208021b30126008054080116900af3880200a6258001e32885c0046081551b0007b0801444741800540803c53007e8082ac08040db00056880340802803036fc0809e1d2064001208000df083860808408035330089188028158e08002408001c10c9b408078080a4ef004890802408000e508001150119890006aa26d4001856418c001201cf680494218c0000280803925000bd0800e,
  0xb23a10008c08091bb000838801009d368000e080015d150a64811e080094d040b6081040800827540ab880e2031f140060021534002608001cf0387588004080001f080015b13df410002043b2c000a050e68001a080058f007b34812c8f305401080801fa513574c80a6080017f08002a1010a41037a041a64000c08126a7000664804e0803b53008b888016080094900186c804e0800bfb0bde70803e0802231000ea48052527eb00030080038f08004fd00891100141089f8000a08012af01385480140785d400a07b7b84009c08003c75edd0c811073fc1c00480801df500ca0c8024082e5e900013480187b83cc0024085bf2100005c80420800dff03b4808186081129900016481b40232bc01940805f650005a481a4b1346c018a120b58000c0831e4f0002d0803c0800b9b713bf8801830625800600bd3a80014080040f00c9e08028080001f166e30c0180802659000de08072080618b0026f48002,
  0x8003470288b480120807d390113e8800c08000fb038c108036109cd4004a0b79b00030972070009a55a664001208002b3649548800202584c00400802531003e64801817126400300800c73019974800c0f6ad4005c383b0c001e7a967800363892fc00160800d2d0d2b4080480854dc7000150817c0804f0900852882746713d0022808005d50c6000801a080386503bb0c80521c83d800480802513051ee8816e01c56c000c08004931d112c803e63ba98002404e2e0002a08f51a700001480161d72a0004409b0c8005408018fd00437080240812ab70022d880940800853008c4080a25a80340008081bf8b0001dc800c0804ecd000a3c80460801aff001f68805c08018a700c8908046034d34007a0803aeb012490825808137f50010a080100369c0006e080886700178482e607972800485753b8003c084e99b000030800e4bd4b40022,
  0x8001fd00756c80fc060f3c00da057fd000a80ebc00008408032ed00db88808202c6dc003c1764fc00680f657401d2080019103c8e8804e1f3584006e0826777000b50801e080047f0229c4808801fefc000834c834001c080001308002690eb2e500180802f05001e84801a080009d122f78804008001eb0800455011089004a312e740340080017f01a43c80b6080018d08001b1017ac901900802239000be8803e055dbc004e08005adb7b1e08084090c280004080040909d65080060809581006a14807848b81400141497bc00360de7c0009608446b300016480464ba518001a4d4aac002808008dd487be480080aee1400060df4c8004609e97af00000c802057c1b4008a08005cb0092d88088028128003018f8b8007408083dd004eb080780814e75000440853e0802ac5006fcc812e0431f80102111c640004037c5c006c7fb864000c,
  0x79bc34002808017d5006c9c8050104fec00348eacc40044087913b000044804806fcac005e080043f99ea60801208bd88700009c803e08009a3049400801c0805e0d004d888078053ec8019a360ebc01540804c4b0002f4815e1ef5c0028609e4fc0018080166f00755480a208043a50015c0801808be1ed000090802c0804e850228e880160800b99256a94801a0803c430004888054082b0bd000170804203b8e4002201b34801b64a745c007a05dba800060eba14001808012c1030e5c805808007d30610148014a3bb54002a08005ab02992082b60800313b1357c8452130e1000100802ce90a7fd08036080033b00c804807205bda0000ec8b09400523199e00026080f69b00171480100802a6b000e3480200a0ca7d0000148028081dbc002a5fa6f0000808031d500fa00800c0800649010e88800a0800305019404800808000e90800359041dd500280805d13000c6c803c,
  0x80071300267080804a5930034e01fbf4007e080187f002ff880cc1a672001f2080345700a634805208264070000d880f6088be40078080402100585c8008a59b24002e0268500018080345505d8a0803c08039b30049f880241e342000143ab1180054080024b080050300eff1000408001a31f1f88802a08013070079bc806cb0c6dc0014080d42f000b14806008072cb00595c809008001b104d0cc8166083c3a100007881e0100001f61ad78800c02919000120288fc00080efc2400722c48480028082753f00067880380812ac70023d881f037180801be0251d4001e0808ad7000a00801805dfb0002220f73c01500823207000144801865765400180804ffd02d4bc8038081c8e90004fc805a023a8800c005ead80030080080500984880965d3b3c00600432d4003a080c8ef0052688008080801d00a208817a0b46ac00a226c1e0008a,
  0x800dbd016594809a03b850033e2b0324007818173c003a080010d0215d0800802d460008214bc5c000e080064d009dc0800608004fd0208dc809008062ad006bd480121fb050006608001330800449014ded006c08ecb40034055074001a087a437000050800a06a55400b608e1c2f000070807601cf5c002659c7c800b40fc230017e02d8ac0014c7615400220320e8003c08051b9014f108008dba9a000c67f2074002808002c5080042500ede500121666e0004808700910000f0802a4d742c002608000b3051b3083d201c8dc00dc0800ab5002bec805a1d0820021e0dd054002a080bac1000430802802ac00003008008330457e0801e080150b00288c8068092423500002c80a008006cd2e5f24801e080071f005b08801a0808f65001e8c803a0800281219450800e0849e010000748034960174003608001c9008b8080680d9a9000d0,
  0x3f0228002008016150101c8801603990c001e32d51002120836fcb00021480b2045888024e19141c00520819c1b000318805a0804a6b000414803208011c53d291080180fba800078085dc710000708060080875b0001d08022080277700b46c8264080012576f3a480449744d4000608004ff3163d08028080a0db002fa080542039e8008c080051500e020805e0d5ef4015c081003f000b04804e0a1490000e0807d5900230c806c090f4c004608000b5080015d14f191000e080811d002c848072080ac9d0037708066080156b0fbcfc810e0807d4500ec68804e08079d5002efc80460802a010b98808096080040f48be1481ec2adf140020036b44007827d1a40034080119b00324c803c080c325003d5c800e080005908001610359f1004c021af80032081f463000364804201a9500018618ca000402b28a0002008001eb162ce0800a080051503816c80680bf1d4005e080247f0225c0821e,
  0x392a000980f70d0001c01f9f80018080005922edf88006080033d0ba6b4800208003350c924880340e0d900060080259d000750809c080067f118ff88018056da8000e0814e8b000c74807e246250070e080044300b174808206a65000181594800074080051b2440e880763256ec000c430e6c0032024cd00012044b7c006a080025f00db1880200802fb3037b68805208006f1016a7c80021aa0b00018a8266000160809a55001e3c8014020d640040028f5c001e13fcb0006e0639f4006c080a9d900406c802e0800065024000807ad5f32c00fa1c36f803aa0808495001eac801025ed8c00300af4ac000821dd9c001208a82ad0000b080702c0b50004e080386f01d3f480fc0837d6300012c80320800373004a38807cb66f400062082af2f00007480be15960000983d08d0001e5c8504002e,
  0x800373056f4c806e086774500011080400800679080091d0026d1008a026bec007202ebd8004a08025f7009a6483902c935404780800aa90646d4801208001a3119cd0801e0800e2f510d14803e09ea68001208159e30002fc80420800815014090800c080a9eb00921880540800e750674f0801208000713d5ddc80520803659020fe8800e02026c009a0446280012077fc4000e08509e90001d8800a1ee79c001a8feb70004008003131e9b70800608000c707d1cc808411c544001a080028d080079f008619004808005fb0f1b5880900804f190004b88094080181d0336f080e408030290008e88026080157d14665480faaefcd800320803d910003a4824416593c00e0019cdc03d2045038002a08028ed000d9c803408004c71daaa4803cb4d4c40038a14f6400ae7567e8009c1895c0001808000c504f0d08010aee6100008171fe000102c1840005ac114240036,
  0x800f5b006f00803007f32000020801625014cec83421b999800460804db300d6a48158219c2c00701e0fe4003810543c001208093d700149880040c55e0001408265af000088803008ff9950000288076142c1400065767e000920a2ecc0004080051b3ce73c81940220fc00a2ab8b78006408002a5009d8080180800853008fd080182c52600036080481d0007ec80480800841005b5c802604520804b64ada04000a22c218003e22db0c000c0c1688700000480882c4cfc000e6632480028080055daca59880600801253009eb8801401d6600010084e9a90000c0809c08006230082c8805c78d490002830b7000030270ba0001e08859b100012c804e08007d3046428803e4f07cc002a0506a8006c0803c65000aa0801608031b101fa1c801208001a502ffd0801e021624004e0800301013ab88032082445d00014c8064,
  0x1049880294080467b006450800249315c003c080377f001eec807801ab64001c0a6464002c080e6f3005534800402904c001413e814002ab0bf3000300800a63002270803608004fd1889bc800c08195ef00122c806008004eb01d254807654fd2002ee10a97c000608004a3135e888062138b540028cd4784000c0248dc001404a05c00242ba2dc004832a2cc002a2e97c800c60802267006014803c02671c004c080049d018dd4821c080006d03054c800c08000a3113424807a074e88004808017a5030a78804e080195b000cd480420556d801a4194e60031c04ebb80042080993d00506480c00804613000cfc8030080eb9d000924804a5dee7001020803e57000614807e08001b107cc30800408002bd04d59880200633380024899720000c02b58800a201ef340004b10bf400321bf398004c,
  0x285dc003602bcc0002844b2f0000602aa4400a4af7194003ac65808009208001670128d4828c028b54032401f94400929e7a00007808001cd0c7f1080666bdafc004e0726280022080025f08003c700606d00180800853013f5c800cc0510c00260808f830011f0806005665000227029cc00540ee19400260805a770005788018171e7800e2080442900b7fc803e08006bb006ae881780804ed700112880eacbc0c400320f59c0002a19e6d400cc08028bb021f44809a080009508000b50a0f21017a0800025080032b3bb26d008a08002830111d881e00803ebd004c98801a08007517f20a4801e0b3758002e08a44130000b4800c17f5bc00263ccd28005808132eb0004f88002bffb6c00ae080232902e8f880601279d80034165870009608011810ee5e48002080044918f4408006083aa8700017c80543f89e4002e0819e67000690830c,
  0x39b37c005a0807c19001c98801e080277309e73c802c0800b9900b35c823805873404341d4454018c0800419d1d1cc800a439e3000fe1ff94c001e08007bb1fed78801608000b3080049303b13d0086552c800006080076d018d1c803c080010d26e60c80180815593000d1c802e08003592852d08012081070f000234800c497154000e0800c31012d78802408013d500a37080460982ec008408005cf058bb48066117bd0003ca566d8009638e2cc006c0804847023afc80440807267011abc8070080015b7b6ec48096080028366e16080fc0822f87000a6881b60870fb50000548198b226cc00900800de5007d9482ac15cd8c001e196698001892347800020844ccb0004fc800603a688006633ca1c003c08002a13510bc8006028288005a0422ec002408135c500077c800402c7b4002caccff400d24a757800dcb68290004408011a1006658810e,
  0x80014b080015d02fef9000c080d96f00072080300801fbb02b8008014080148d04a198801218388c008451c194003a080010708001bb111c79007a080018546987c8012022ba0007606c9cc053c38673402ee5634a000100800101032ac08062217dec0010173bec000c08018ad039c248002080022d301040804608002bd00900c807e08006fd07f068807a1df8e4000403021c003608a894f00003080540800445b73fa88020ba3368004639a89c005608011050028f08070080006b2e27b08026080006108000b30c01fd005a0225b0003c08001b78dcef8802207299c00380376f4000c08137b90035ec80300bef3c000a1800005080006d51b8c9005008011270311c88052080689f002ed4806c081e79700021c800c0800cb3001254808a08008f54feed0802a09fb4d500000c80260800151019e1080220a4f95b00000c8006080029520e4a0801208001a30208bc802c080438d001fe48034035f7c001a0800959033ab88046,
  0x95f004000e077530001e706dbc00de085cd80024021d9000046b5db80014080263b0008808022080017503c36c801a0804e0b013c78805a0801e4900212c8012080443b001370806c094b44d000028801e080179f003674807699aad0003e08001fd00c3dc803a080c103000cc081fa05821c00180665cc00520651a8000e83d23c001221cce8002a0803cc704a7bc806a128130001208075070005f48036022c80006e056ef40102036560004808128dd000d3082640806ee90003c8837031b6a800062336c4002a08099470047e88026080102b00f53c805208003b300cac8803eaca48c003602c7b0000a08009ef009c8480540802c170017f48042065c100042ce7c84004208001cf080062f00fac9001295b1c4001818b01c001e158a480030089359500007880080804639014dc88048080ba070032c880400803bad0004988030,
  0x81d0f90019b480c611f7f8007008052810047b8803202581400840406fc00340609e400240e8b0c00502e3a240120080d0ab002ee480420b77b8004608000ad1234bc81800307ec0290470a14001e075a10006a0801855015144800cb38734001a080567100089080180800e6b196e8080280800107154fb080c83d42a000840802d4300095880040803d00054080018d027288806208016d90077ec8084080048b49afa4812008de2950000148250082328d0000fc803e01fc4000221022ac0036081dc510008d0802a6025140014041da4004e08008e100d528800a3724bc006e8317b80030080040929015880ac0cf75000e4080114512d7e88008070c5800160800449042dec80120cf498007a08194f500049c81720ef790022408011c304014881720800119011ed481ce02bea800de1195ec0030a3401c0030,
  0x8001b108002ef050051003c08004a33c8b88808a080100f22b91480900844f4700003480242da33c01921a1238021420673000d80d8fc0000246ff64006c08001cf01004c80060804a2301ade8801c0aa5e0002a117d74000e0800115080019101553100100801a7b0135f080304c80f0004e08023590d965c803208019c708a9d0805213067400aa0b6badf0000088010116dd800680f53f80070083270b000228813205a5dc00ae0800b23111c18807808002ef021e88807808010bb01d2c8800608005f300972c80262b3010010e98e06c0048082ec130004c4802a0800e3503ac9080b4080015d080025f00cae9002a08001eb43ac5480240805a13000794814408050e3002bdc81360801609258fa882fc08003a9017e008064080100303ded8804801baf80072080fff1000354809c04cdc400fc042984001a693be000480800a7f08ca508054532fd8001011a0a8002a0a1c1c0008,
  0x4886000ba76db6c00820f6c48006cb78f10007813b7e000921c2644027008005a759fbcc8004035de4001e0806f65011d4880608a68b80036038d6c002408053e901b3cc80c0080017f009984802a0802353000ab08008180000773e4c0805408053ef0002d8801c08019990167a08014080a3e7003518800cad0ce000100c5580000c12ba7800aa01d5cc002e4da3a80014081dc5d0013d08046082982d00045c805c6c0944001c080388f00471c828a18fa0000540800281006d48801647aa8c005a0802507005958817a080a02100054c806c08016e1085df480a808057a9000da4803e08622250000a0802209e31b700000c80125e1a4800660800a97003f248026080009d060da0802a0800617030b14805a080a1e3000e1883b2100000b196fa480269a0e28004c0803e230010b0801202328c002a0801cf90046f8804e08169e70000fc800c080202d002acc801a,
  0x1abd580002080110b0732bc801e0801bc50a52f8808e080ad65002064801208004a94585f8804e080005308000a7bf5f15005a0804eb3000a68805c09af10007c080017b00e0b880fe089aa7d0000348034153eac007a034cc001360800af32f8704813208305c30001b080ce083e8130000ac800a08003e501df40801a080004f080013302f685000a080134f002b98804a080645d01b9c48082033de000140becd801200802077000d1882be0801df90101a4802408000350800455123a7d000451657c007208002d70815b88018080567500c798802a080013900e154801e0800eef0010f88024080524b002940806e5bdccc020a0801343012910802e089ed4700006c806e06a52800664c4b7c00a20800a970060e8808401cf0000280800481007b90801808a780001805295000062bf6bc001e08547df00004880920836ed100050c805838be6c007e080021d01c2d880a403599000b208001010800527029f7d00de08028d50025508098,
  0x63ea0002a08005c90454bc8012445f6800300fe9e800180d2198004a3178b40066150ce8003a0801ab9000b3480b6080202d000c58816c08019cf0054c0809e03ddb4002872f7740044c5aea4006c0809b9300377c80f008005938714548010d588440024080002f080024b1043ad0018068afc000e143e400066020abc000acf882000500877e1f00014080280519f0015205668c014e0800713011790813808004cd12fb40809208003130be03c805a1db348001e08029ab001c3480165ec080005a2dfaa4000601bcc00006aaadbc0078c1923c00f6082e16b00007880c6080943f00048c803ec327b0002a1288dc0016080baa3001bf080b00bfd10026407a128004808034c900bdc8802208008690dd514817c07e77c000488b114007a08015b515c820804e02cd64008e081ce8b0009188108,
  0x340c3c0286082b14b0006188008510c38000408981d30000908008233200000419ddd80050a146c800cc08001d300e0c080040801d410b2518801e08043a5003a8c80562572f0002a028064001ea4bb4000040800b4729f208803c02244000140316e8003ac00b7c030008021c70006cc814a03ae3000120302c40020b29c9c000c08011590034f4803c0ba94400587dc45400720e85d8004e08005b300b94c80bc58820c004808011c516adf48006084b8d1000308802403c130001e084a44100022c801c528dec001a0802f510008f880b408007c339d300820808001bb01125080020800bc3009de4806601c1200046085e9c005c080139d01103c80300801b2f113e64804605b5f000b00816105000cb0811408000710203f884200800af1001d38800a94cf8c00e60e5538000c489410001c083fe05000078800c,
  0x800137012614804c82e02400e0085d6ef00003481da09b0f31000010819e62c98401ce034b38008201c3d4001e7f2108001e0808e7900066c80060a5e10002c185d88001e08089110012ec80f40817a1f000fcc8032080039700421080540834c270006c880a608001d301623c80200c2894007c0a2b04000e04c46800729e7e0c00820818ead00090080320800b5700c64c801008004430688ec802a0800359026688804e7eb064000e080aac500017080a0080015b00c570808a0800b7b01d04c803c080064d04347c80260802bf9000ea88010b7a96800247b84f00018081ba390009c080da06b62c0028080359b00be2c8098080142f00eaf480e216d4d8025a32b31c005a77eea0004c0802303059328803237a2fc00520800c250198c080480520b000500219b000340be368004a08051df000bb4808808093550112d481280817acd001b448180,
  0x801d7b000ee880c0080025100cfa8805c09e1d000a60801d0900b544810a0807051000430800a080051b25e45c80920814ac10001b8800406fed0009059e4100108044d000008088270027a0f5b7400e60802f050030b0823a080059303574c801008015bb0f4c2c803e0800ce50956e080602735600028081794b000210802408001373318488006081417d000b048018021ef400e6139f400006080062308410c800a08206650009608068060e900012c682f4001e040910003008001df016f308022080016f080022d0a761d03140800e1d016b7c804c074eec000c998f7c0002080089b00919080c40b15b800680800b3f03cf888120024608012a15e874002c05093c003423a42c001e081d9f50009a8804208002e332b37480e4087505f00002480aa208bc8000656e094004e0804f6301e7408006080033507bd64800408002950ca644806c05df0c002c,
  0x8043af000958801202dadc0072080398b006b0080460a5624006024b5bc00149e339c005e0801807044370801e08000a3020424809e52476801420873e9b000144829c0800f1700b14c804c0840a2300023481080801d6302912481820295d000e2080015d08103c802c0800da3092f8c805208005e708d8108014a33b580040083357b000738802613150c001c0800ffd1c0c14803c0511bc006e2d2e90006603d184001612265800321eadec001008012533dd7cc800e08732fb000058806a08001f70800233052225003608006fb01a6b8803036a668007a080215904097c81b61f6c48040c080d745002100809208016af08bb44801252362800b4080029508002ef03ded100100800ce30b2170800c19bc48004804c2a8006c0d10100008b548a0005e080038f8c147480301263e40032080065b186be08022080300d00273c80740800b2d010cfc803a0802abb0bb680803c,
  0x808b0900b1a880b40b9af0001e0800a13492dd4803e0805a95004bb8800a080387d002fc4805a0801f850bf2b0802a2ef29c0012080892d0002b880c0100006112a428807e2cd4a4006603339000a202e854000e829370002401ad0800dc83dc30017c0afb38003c1b32e0014e0800fad3b3154809c0800233035bd48006080004308000b5116701002a3f3ec40062080041974cf98805a084f9630003ac800a08004e102346081761eca9c001e080051700d3a8803608248c00040800185bbc9ec80060800841001b1880b4019e30002c05ad58001208e80090000148054080b9ad00023c800ac19a28001a089b3f5000064802208006fd00ada086680373d000061b8974000a0568b00026081e34f000254800a02e1700032037e9400360806f61012c408010080022d009ae08002080363b00355c806408021d7003ad4805002eb9400703307a400e6,
  0x2316900006080281303a6ec80660201d8001208005ab04ee1c805a1b28800050a44f20000c08048070468c8809608001fd225af481848b1f64001e080609d0002588014085462b000050808a08012b900160480402af744001e2002e000308007000078818fd0004408006fb691678837c08005150395d0811003ce90000c1beb88007201d39c005208004eb07b39080e00800d4f18a69080ee053b5c002a0800161067fe08014080034700d888804693ae0c001a08002a5015ce880960802c090089bc8030c064ac00ac0801ec510d9ac80120801fd3004770803e0804b3b002594803a080014b06d800807250676c00c8086243700004c831608003375a22e0824e0de20c001608053db01552880140800617022130800a085dc59000054800e0800dc902194080061a5bec006a080101f00f9608050170840009608003fd16225482820802fc3000ad08006080070900a72c8016,
  0x3b9a00020080004f04f0608054080028d05e3d8800a03b4b40032039140001814cdb000823adb8c00aa09f1a8024408057ef00a890816a0802ce30011bc802208017c90058f8804e2eda5400120800191080058f015889005408013570018f08018080044f393c0080060806521001e5480440a2a2400820832ea90001c8800808000610ad098800408002dd2966108044d5d4a800fc080246b0182508054025d4800700800059a72038808c0292700018cdd30000241afb58002208022910011ac802c063dac001e5e3ae0001e08001671632d4874e08000e343ae38800e08006a3d0b424802a0803ed70366e8800ad6a67c0024abfa2c003c452d240026080e08f0008f8804611514c003e08258310010908040579d50002c28dc3800280811d11000dc880720328ec0060080017b018234802a08154510013b08020bd00d0001e0809b9500793c8052,
  0x8022bd01222880480a1d1800b617d94c000408002e3006114804a0804b0b01f490802a17ba140042461ba80058080067fa554a880180801b7f00ca3880620818d1500085c80160820741000df8803808021b31328c8802a08003f100472c80a04221240054046b3c00720802b6f0179b883cc173f4001620297cc003c04a97c00140802cef00101c801e09346d70000208036369efc00062553980288028108001c566ee000500d2640000c15e738000601fcf400822d39d80078afee88008cd077b000420800f4d00b5e4801c056cf4008a0800529583a408008177890000608083b101337c801e055688009a031d0401100b219c0084080388f0007ac828c080013701d72480625d7990002808026c901b7e0801e0d09a40044051be4028c0800b3f001ac4810208868000080810a410006b08028,
  0x806f7d0025bc801208010f10025508086b482e4001208006fd002800801c080110b000eb880b619e1dc00fa02adc8001e0800d697920fc8002081e4e500012880100815c7300208880860804a89002dd480304a9f8400a802cf0c038e084f4410000308006080b01b0023f48006080055107ea6880c0080010702f0b88006080078b13b45c804a0806c550002c882fe080285b008c4c820a11965800140816a77001040800c0802fed002338801e08000e507e1c48016081d84b000e408038b99bf00012080009502260c80040801a230054e480142818640012203168003408010212c2a70800808103a30017208046081e60b0000b4801408003ad21c67c805408005991c3394806a080033700e790800c072eb800482f38380102080230b0009cc832608037f703e09884f8179a08006408001cf15ea0080180801acf018db0804408038c5000d28800c03d5b000460809ea10002dc801e08012cd00cd988036089ccaf000024802a,
  0xd62c0008608074a7001304800a080041b004020800808044c9006770806c080f4bd001e988052083b077000384829c080092301d554804608003770a59f080fc080092b001d88825205c934025e08a3bd1000078802c08095b900026080040801c330c3018801a08024bb01c83480120838c030003408024036ae80060669818003c0802b8d001dc080b43332a80028080136700d5a880720865fb7000024800e0891a77000058801c0800c77007530800e0801b3b0318ec803cb3b86400b820df84005c6bd6a400124a1e5000100356d0001a0802ba3077c54800c08006d90070c480d808024190516648372084c7f300005080120800fef006f1c80102824d4005a041ce8001eb8091400120753480024b79bd0002a05bbe4012228a93804320c13ac003c1db6b400229a03c8003c0800665015960801808000ef01fa7080120800305080040f013ac500309fcccc000c,
  0x802a83035c108014080033502f708803408010254cff2080262104fc000a080878f000e40800c080bc8f001de880560857f5500010480842e34a400307f95a40028caffbc0008083ce4d00005c805401f51c001213b5780070080003d165c7880f2192a0c00300800ab50099dc80301542bc000a08004a904fa10803001b330003e197abc00043e71ec00300802135000d14808a38d2b8000c08003b90413a080b62757d400c60c89c8010c0800e1d0177f08486a4454c019a0802ed300e6b0800c02cc1800220803b7b0016ec8012022b30008008000590b8150800c08000490619a8805a0bfdbc000c0807ed3000ddc80427183d8008a08151510000ac8006088e880018080006d080044f0a94c9001801dff8002e0801169013b548006a87740002612260c002808001990161648012080020b06db0080262cfe6400ac081b005001a7c804e,
  0x807e2f0043bc80260a06d000b4039ba80040080166f0723d8803c091d1000300800f590121b080780800b5d003fc080900801d230bcd60801e08001afc7eec4808a080004f208fb08006825aec003603796800380808215002a9880f406c000004e08002931e8afc806e2c4778000a1a5a7c00c632a82800380a620805b23e50540024083fdb500050c8138082dfc000a080004914f20880320b6d8c003a01c5f0000608050030023ac80ec08054a900e77c80ae0803feb01bd70801c08000ef08001c9056f2900240800115080033505223100425a19d4005a2d091800ba08001eb078564800c4dc064005a1866a8001410f330000cdae2f8004c08000c51807e08098086c49f000070800c08001390179d8803029c2b80016502fec0086832b8000d6080010d732b7c80b00800f950f4bc48010cffce4009008019ab00356486e0081906700011c8022,
  0x21802805820800b29246c5480f0080d559004224807a0e5c90000c08008bf002458801208a5fcb00008c803003ea04000a08001f7289140802c080bd9d000518800a08633af00005480b4080059f00669c8078080055106900c801a15a408007803f4b8000608019a9001114807e11bbb0006cbac698008408004e10b88d0800455e3d8003c08001a501d7308074141dd8008e097651b00000c80740818ffd0004cc808403e5e4035e08029230009c0814c636dd801bc0285d0003608000d302d934810002f52c005007373c00ac0804333012084801e080438b00645080540e4ac800420807621000b04804ec8b4b800240801613002880806c02548800063f47f40020080763d00058c801829675c005a08106d90001d880040729f000246495a80018080009d1c6338805c082cd9b0008c0801c0800133080060700d3f9000c080003dd197f0803c08706af000078801e,
  0x80002f10656083784b42f0016a080180720708c807603ed300030052e9000c60801f0d0067bc801408006bb5b5e24803c11e094005208007cd006cc080080852b3b0000b080ca08c4f3f00003c80200800c0b0e1bd48048023074000a080017b07129880060fd14c00500800c8300986c80a208003b951e4b8804608178f100009c817c0800bb914d66484c20817ee1000640813824aaf000280801181077700803c29d888008a08145c003644c1480054060a20000e056e0c000a3210f00074087862500003880660a9664000a08000c708003fd03dba900f03d2e58000808dcf80006081cba7000bd48010080110b25ee64806e080268300235081ec08213790001788016080041b021054801e1fd7f000ec490e5800164d1b1c003c667cbc003c0800dc9079ac480068ce4100018080006d04bc00801a080bd0d00047c801808075bb0078d480425b9f180028,
  0x8054350011e88024020d00007a0c769c006408052ab01695c835a080128f000c30808a080013702ae1c82820642a8002c0201a0001e3d93f400581d814c0060080015108004c700d3ed0032080f517000650801e0801d2101c2bc800a08000d302dfc080320469e4003609e5213000010801608025f70037d4800e083ff800ea080161906ced480b20861eb50000f08158080013302aec0806a0e9fac00300c2964004a0917ff500003880a85d293800f00801c4f001c4881360c482400980800c3106451c80be27879001920835d8f0004bc801801a37c002408001671e89c4802c080d50b004f0c8048080011b083d4c805a085d52d0002a880cc0801051047960808808000650cc3308062838304002207291800b6019c4c003a3a10580044029ea0002a0800fbb02df5c80be08030d7053f1080022a5d4400760803acd00eca080305e1640005a13257c0036,
  0x800cf11637048014080606b00d1fc80420800ef9004fd8800c083b7f5000110803c0801a03001208802808002e70d012880aa082a1970009ac80ac080007f16889480e6080d06f0003b081fc0c4938015c08016f7000d2080c804aab000fa08b60c900003c800816a4ec0016476ee0006808dd3c300001080421339cc002808002dd018f9c800217255800280a1628009808058d30051088046080011b00c99c803608002ef07ea80808c353fd80162805f6c020e11623800020801da7000a64800a080ae8f0004b08018080001d08005db09f0c1000608006fb1e4fec80a80801223045ec4806e080025f013e38855c080120d0bfc708008080a0b70064c0809a0fa7ac001a0800c250048e8800c0800101080030500fdc100283ad8b0000e03bfa4000408000c560a8b4802c6f281c0010080332b09338480860889357000038803408048f70139e080ba080742d0032dc808c9bcb0c017e080044503da88803208012b91fb6c48016,
  0x812e23001cf881041962a0001e0806997005e34802a08004d557cdd0804606c3540050080023b07e784801e080001d080048b0914390084080076d004c6080d008000df033cc08008080069d0aab7080f6224edc004e0a929803ca080109d00a5e4816e080570b0042a881bc080017f02e5c080800801acf023140801e08221c00700807bfd00255c802a080029500edf080060800eb7001914804415c44c004836752c003c0802fc3011f4480640800061080016131860d005a1b3ac8001e08221e90006cc801406d04c00407917e4005a08001df056520806807c3f0001eb4803c0028080383302472c8014d81b2c00106b11a40080084ff400d0080008b0221dc820c02d6bc0360080983b0035cc805a08007c900b0f0805a0805999000f04806a1564f80060080023b0679f880da0802a5504267c806409726b700000c802a4bee98004e0813b1100024c803e08003d1554920801c0800d1f00efb881aa,
  0x80085300f0ac803a0800dab19fde880aa9c818c0004d4400c00248cc094003008002e70347648066056568002c1981a0006a08015cd009b648096080092303f660805c08033fd04e3e88070080010d32cce880a8080036d0040f88272080a7b900082c8090034694032a083e33f000260805a08002a50bb964c016080503f03474080560807b1900c10c8004080e3390004a480240801aa7002db4801e0800757018d08804a09f70c0006a81ad80046048a44005008013d50c9eb48004080074b0e0424800667b768004a4a164c002408002e702248480ca211098003c0777c0005664444c00100801ac9025434831408042830005bc80300800b8d067c64803a08000c1223c088564d08990000e5bff1c001c080098501c41c801408000bfacbebc80520800133225ed08008080746b010900800a06d9d4001808731ab00006c801e6f0480005a3a440c00080811d77001564806a,
  0x4433e8017408000430a98f0801a0800025080006d918a35001203c0e8007209ff640042080006b06127080965ee47c0090080496d0005248064041cc4006008f15400200806751000eec80460801367004470802a7dec8c000c05f934008c08005c9009644818c080094d030674828e0a74f800102203080018596bf800900c8e08001808001af4e57a880601c2c78003808002b3010e5880c4080b25b004560800e034f24027070976c01e4080335f00098480500803d03000dc4800608000fb013b1080240847a530000f880308da468001008041ef001b488042090b3cb00005480060804b59004218801208154930003cc82180980d4012a08009e3064350812c0d3d580152157fac01020a6ec570000108042080082900595c8088080085901638c80186275f4005a05f358001a03f14c001625ab08003e081aa37000cec800405afe4002c,
  0x6f358007e27bec4005a080082902ad2880460802ff903e10c81d00800e950017b4837e01aed0007e57332c002e08000b302a0a880140800ce301cf70807008027d108637081ac080038b04f3a881b04451a8001008011d700478880020800cf702bafc803608013d9082da880649a4400001e04c134001acb51b0000a081247500099c8030039a7400020801ac9113438805408020fb0013d0800a0971ad500000c803c09d23c0018080e8eb00696c802a080a7fb000960800208407c004c7b7824001e0804801019338800608004a3162ffc80b40800dc901503c80ea0801c0005408006a3005958808008007cf4e6538803a02496c01a4080a76b0015e4800c039864001e08b5961000078802c08025d9015a70806412e358006001ace804b008005570052088044c82240000626dc64001c097159900000c800c08005a707dc7c8074080010716231c80900800c9100f1e480b2,
  0x7a853c00500800dd318a54c805e0800133026b08802c0859e73000130814e086ba404ee08005576737a8804c080018d1310a0805008000a3242980801c582918009019ccc8009608020e30034d4807e0800fe9057f00805029e7e000dcb8fea800a26977c4000227fc200024080708d00317880400800fd905bc6880087877380036085e445000094801e0800295068c20802824b79000549659e8003e080016701366480940cb25c0056c1a1580024b9573001c60800ae5cb64b481c8081d4cb0000b483e0120fbc019004539c000208007090251b0805824f06000086a74d0000c0801cf30114c8805a01dd1400100c75fc0006080221b008b68801e08043e7004a34801e08009d9003720800607308c004a080564b003580801205cb04001c080220f027aec80d2080001d08001f7137b8100689d6db000185c9f80001e080ac1b000494807e,
  0x1da90c00680806ef900059c8018080042500614c8022034f68004e080004914eac48008080061f1ff6ac80640800125012c54801a0801433003aa083c608397ff000604801203b350000a0d335c0036240750005607c3ac0022080025f470580804e08005bf129774803c0813b6d00056480080800dc918136c80040800aed024a4480320801159002830804c08007791c942880984adb98020a261584000a080dabd003f00800c090f1800060e0844000808058970002ec802408038c503f42480884156a4000c01aae402360237b00006080038f00b1d480d002742c0048a4c844007e0800cb900124880021798ac00a025c734013e08000a30bc958813408019ab1a5670803c1a34c800fa0808eab00a1948122027fa000420802135001bdc8006080024b080074500a2d1006473a98800180802f4d0005e880180800f4f0c4f088018080b9dd002628805c1d89c0002e,
  0x800f2501a4b480080801b2501a614834c305b5c0042024d50001e1bbd84000c080146f058e6c800230102800780198c800161c7874004202ef68004a081aff50015bc813608463030000488182080083300e63c800a0809d61005460807a0363d4000c081500d0015ac804078a11c004a4addc0000c0f27f8008208a9f13000024821cbebd5c0006081732d0014a0800e0a415c003019759c003a300000394f2f080b608e934001008036050594548048080102500c864801e083c2ef000078801438bb70003a080037701346480682637bc007e0585b00072080127d02279c807823708c02d6080075101ff10810e080311902774c80b40819a270002148048080e25700418c8046080560f013830808a08a8709000054803e505780000c90e3f8005203a5cc0008081e0f10006bc803c080033725cfcc802a08001bb080059500aad900280801c99137f888006,
  0x80af2b0002e482325b91e8001a87d1cc004648c468011c091bfff00001080520813747000444801808023530766a4801e08001b7457740801405eaf800cc08030e5031780805208003fd0050348134081f2f50000d48094082b8e30000b4804e08a7a01000030803208d994000c0801c8b008d04801808016550163248154c10d640086032210005208026b307c5248008d8df9400340ec25c0036080dda10002e880e00800e3b0143788190a5e598005c080018d068dd0814404ffa80132080a855000604805a08035bd02cbf082dc01acd8003a08010a3026304801207be40001801b6f000b00807f6d00b1108022080f02f001ecc8006080015d00e52080060823df500008480120800de711ce50805008010a500319080340808231000af88038080029304c888816808234f5000a28814a02042c001c0a095c000608ac900018036960000e8f800c0016097878007e,
  0x8002ef09db8480140b4c4400a00800e95018a7480140803701043f94804608ac7800080813751000148801e08051070002fc806a08341950008b8800e080014b24374c800c084c74000c0800fef006f4c806c0253b4001e08000df084d2880480804eb3015db8801c08001672f90408134347db800a60801e0b001fd48018087383b0000248072080276b0a5738803208022250a261c80780807ebb00182c80ba0804ccd0003d0802a08049690073b4807604a490003e10c08400721b1210004e7f9c1c002442f1fc0070080002506cd2c815e08006d903ba10846c08097d30001c8800c032160001e0809d9f0004a480260415d800340326100086080003b0e376480246d56f400280800d3f5df51c808c0800be901d50c801208061e10005b0801e54f17c00120802f450025d0800a08003550dee0480720d7238002c02ca2000700801a6b14a3c0807808001bb51081080480800089044dc0c1ca,
  0x5063c020a697bb000c408000710800251040c690054080130d002dc0801a08218030006048028045dbc008408003c724c21c8050070bec008a085480001e08000b5037334801e08031a9004538811a3c9a1c008e080076d002a18803601f14c00b611116000160803cf70004148056080030502be68800c028910000401ea080012105f6c0012080017f0817e08020087b7070000e0802a05153c0076080006d03a62080420800277053b2c803c0800bc3003d44800c080230b01ded4804e0800a6307aeb0801e080059501770c800c08340690005dc802a1028e8001a0800377011d4c806a0801471007ec08008080020916b73080160801ad7002fac800618a3f8003008055d9003018804201d43c0038080ba7f002b34801c03b73c03609d7e440474095082300000c80440800d1300166c803c0801597000d34803a04593000868ec5140012080004f080010102de61001c080429d00109880a2,
  0x80b3a500a6d4800609e86f9000018815c1380c0005008d494b000020800a12abfc000608002f9005b808066c84b64005c0837355000224803a08003c706295880020253fc001c0820a110004ec80c01faea400260a618000780865de3000230807c0800db70d3fc8801e04b7d4006c081195f001d1c801208000c73dfc20805408001b7080022d00a9f900120929d0300000c809c7b9e3400c80e7f1400a209db9801e408009ef032f40806008000890cc60080e40d2b28000e0805e730017148046040b9000a808016bd060cc080120805a13024564803e058ca0001cb2f668003e08051c1001234803a0845bad000048809601cefc00205b4c44002a08002f92912f8808a08164a700049c8028080632f00468c800202957000640ad8c8007e9c6c8401fa0800f4d0013a8806a08001c1037104802a08094c3003090801a08006110725cc80281d29a4002c08ccacd0000348348,
  0x805d3100611480322be728009621dea4001608086990060908084d0b79800200800a615519f880c6027cbc002e0800d3f02ce8080060201cc00060801c09003f48801e05fc9400300801a4d0027fc86f8080c25300a3cc8094081992700074480149c610c007c08012b924c9fc803808006d30805fc80040800bb7003c54804a08009a306de08800aa18a1c004208085510004508042080121d06f23480da2aea88000a080349702fc7c801808007550567e4801a0801d7b002a408022080565f002acc80604fff440020081a70d001e8c8048080017f0d6834802a08b389f000058807c081a497000660800e056e1c0052080a897000c60806e08016330385248058080107b1e4a7c8002265f900054080d549000f08805e01f1f4007e08021a100d77080aa7d0d1c014408041bf0078ac8318080c109000e54800a5c61300042090a5e700003c8030080425b018e94803608000b506e700806608032c90006e48018,
  0x8003cb006930801e082179d0002dc800e080010d2018a8801e0250b4000608001f702d77080600210b00010080018d0d467080440d01180024080022318d18080be080ff4900033c803009738c002a08001a5009090815808008cb0081e081cc8703d804ac1a2df00076080e0450039248012527a60003612bea4002605cb58000a3e9bd400260801337001c4880182c3a2800240800b9b016b7080820800551330b9480360801b3110dca0802c959008005a0803c5b00f9f4802e32c178003c2a98400026080184d05a584803c080144d149ec4803c138dcc008a08005b33a43f0805209156c00420806dc100f6a880420800097028ddc811402943c048017d1a4038657a3d000601a72f0003c08007c900e6c8801208002d701eacc800c08002a1006af4801808098dd00144480120800acf020d08801008008e1016c6880060800c0705550c800e0800cf10d5f80800a,
  0x80266904ffe080020800a8b005e9c803002974c00883b1534004e08393e30005708050221990001208f118d00001480040800c910cad7c801a364b100016082e7a10007a48024093e1c003c080555100138c807a080013d5658b081debae754005c0800727003c14815424d4ac006e266a8800b825cf08008a08246400087fd30c00cc08100f1003fc4803008009d9004f34802e0279900038083cc3d0001a080040800a67020088800e023b0c000c032c84003015efcc00486c32b400760bc658001e0815f970002f4802a0bbba8001208039a7002bec80420800c61052ef0808408013f9045a3880840789c00132cbeb6c014cbaf34c025201f5a0010813b67000ae08094e7000a7c82620800293074850809e0800dc902f9cc8048080af130008bc801008003f513944c803862f024000a08040b10015008012c9d02c0006,
  0x800071029d308032024fd4001c0866fa90001a4806e088978015659642c006c04f31c02b0080293f0217ec801a0800b6f016180802805241000e40801529006408802608014e71870f48030250054001608543290000f0801e033fcc002605e40800400800d21483558800608003e5029fc48002080562300665880120800d8d019ed480a608001af4e68b88074080094d0b8f6080461ebff4005a081289b00366084aa080119b00381c80c20800481015d78801658569c000e08b4e4b00004080040855e3b000048800208046e500760c8036080d55900242880182f79b8000c080078d031100800c0800e7d001f2880ac080241902b050814015e81000f4aeffa8014c05f5f00016284fdc006e54924800060409dc001e08006656c4ac080ac08ed28004808001d308007cf007b7900980801acf003d88825c08645ef00009082e4a00d08001e0880640022080157d038e988024,
  0x25800013802feb0007e14b95c029624d6780064080018502ac608002510d34008e080a0e5000180802c0803db502ce78813c08000c52592f08062080028100b1c4802e080aee9000270813808093b500186080860d5074003a08082df001da080a2080006d060744802608019a9000ad08042080120d000d6c8124b6cb8c006e4c7db8002a08466d30000ec801208009e38ca9b080480801e25134420804809cf10002805a480008a93d22400fc0c102c035a080630500f2408204111d0800a40804b0d000770800c08034bb0035c8801008008db2876e88002032b24001e129da800606efb8800240808eeb0021508006080559700053c800c0800869009d648060084b24002808010fd0049ec807e0804c1b00c9c0802608077c5000484800a0800ec3002e2080ba08036bb000954816403a784003c0802e6f01739c80d60800805202500810411a6b800f00800ef90669088004,
  0x8212770002408030080235304b5a0801808018c1067bf08024be3bd8000e45c30400280800f0d00435c804e08007bb004aa0801e04f4dc001408004c700854c8046080021d0324f0800801ee6000669f0194000a080003b08001258f6401006202eedc000c08f38c003a080013908001d3083a91007a209164003408016eb02d08480960e4258002408002f9029220801e15516c0032080002508d04080b4080ab5b000208811a0800e87000ff4807636d78801b6089ed83000024800245cb08008e0801a930018e4809e0304d0011a0d841c02fab8281800a808054a90014f8809c080124102dc40807c0801a690041e88024082619b00030080240801ba71246c88030048f1800140816a3300061080163b20ec00061c2ca80036450b04007408c018700006480ac0800977b4ffcc803c1368cc000208009a3459370801c080013315fb88805c0802fed021220809a080115900b7548156,
  0x807ead00088480fc0835b6900014c802808002951c763480bc080006708000fb5e1e4d00722242a8000a08003fd04fd64800e0800241080032b03df29007c0a572000b40fff48033236626c01440d344401800cb0af70000048156080485b01a360800408035410249d880244571d000360a8684004e09f51c9000018802a080403f01c254803808c72c10000648004109e54005008214ed00012480060801b5501de708082819bc4002a35398800c80ffcb800dc167a3000a808000951766a080180800fd105b650800823c360004c080006b04c188806002a2e800060807a9f000a14803c080109d576e94801405d3f4003a0803c8901b1c8801808011a103a3988002675844004c077c040104080004708003591e664500780807cdb001874827a0892681000030801408006fd0812a880240804d59018ec0804632c904002008132830009bc804c08053450209c4861a080080f6ea4d88028080c383000258800c,
  0x810ab9001954800608002ef006d408052080004903951c800c09a53c008a026430003c08001993f40f8801e14de1c006608970b7000030804408001b10b72788112080076d049dc4809e3408f800a202a3a400c4762a8c0264081f493000fe4804424d13c02320800a6100b3b88032080724300047c80060807c1901914880160e45ac003e3ab710000c032e78007e0804aed036d6c805e080081590d0e080260a615c002a080658d00220080460ce76c005005ab3c005e080170902df4880ba080443b015864813a080dbad005ab08100034290019808291f1000300810a080386f00d39482ac08011a5006a3c801e02b208000c04f940000a04436400080304cc0076028410002a09b588b00000c80de080004f1a69a080240a84080078080058f4f6ed8802c02aaf0001e01e724000a0803b9f0060c080724ae9ec005608036590004708042,
  0x800137369c6c8282080146b0c7290804a0816ec100100c8012524ca8001c369c00003204e82c001e02332000be0808a49001284802c0365b4002208003a9750948801802812800560803a15001ccc804054a89c00f2080044308009ad00344902341d7aa00070080003b497640800208010f10f8594800a0907489000018814608017230014d48042085afef0002c8801008000c1044a4880020a3c0c0006080588d004a488016c9d2cc0078080006d0e4c3c803608018b30040e0818e06fbcc012c2431f4024608001bb222ca0800aa3c584001e125af000904f05f000244b2b38006c084191d00027080200801d6301e8b080360e262400100809c9d00f1d4802cd86e240016180000508001752c1601001e0800ddb06219c80080b7ac40034080044500c2c48048913fa4001e08030bf01cc80807e08057770243e4800c08000a301613480c604b8a0002a080634f0004748020,
  0x800083077334806c08000e903260480da854758005e080bc99000324804209f7cbd000018803218070c00660806a93009e988096080124100b284807824136400481c1264000601abc0000c03c2f8001608002651e41c48032935d3800480289780088d93938005a0c4194015e088f18012008025f700585881f8080a9a3000f9882865e689c003c0806ff5000dec80de0800011362748802c02efc00018052250000c0802f6f03275880660c9764001c0804603000ec48030080a289000a748032080332b03f3108006081fac9000b5c801208000a3080021d0f2e01011e08aec4000208011a11570c080229afdac0050080016732e88c8004083f01300015c80c0080080f03f96c815634dd78018e14e90c020801ece4004e0802e01009ae0807e0740dc0014176374004c319aac00680671d4002409eb4c00b4a06b440058,
  0xb6738001c080cd31000fc080380826405000310805e08002f9008904803e0336f800d6469c44000804a2640010080169f00177c80180b394c009c0804bf1019a7c8090080d3b1000f54807a080c9410001c0812a0586140512080b663001b588018a8a6a8000403a53000961f2a440002081643f0000a0809a13a0ac006006587400120800119033b88808c2357f0005a3eaf5c003c4c2d4c0004080224b025eb4806008001a502979c80247c476c0024a553340020080137b1ab69c808e0b0b500068084dd8f000200805a080a3870005548016080002f0baea080321038bc002a3ca7380016080102b05c394801ac699b8003a080024b08002d7028d4d00026ecf3000e42a0248005408019b50026e0831c05c2f800d408030b9012ac0801c094e48007e080de59000f84809608002cf07b1e08018080038b0d2810818c0253080012,
  0x8018f5001dd080d213aff400660fe220000e07c9cc005408020770114d4804829dddc025e85f75000464787f400080800c4104e9ec8090084973300012484f223cf50000608025970020a480280beb3c00060801727009c18808a06ef4c001e18ec88003803006800280b3778000e2c3e6c004c08052ff02397c80300800f595cb08c800808362330000648066081ebf5000268806c0800d8508ed50805808000292b3b00801a0cda5a7000004806a46fde8004e08001750141e480602a069c001a2bd5b800300800407348cc880400801ec702b42880066e2944000c1cb45c001e080023b0b560880540ae78000e438000038ae35883bc24d0c002fe09def8700000c801408001a3008dbc80a80800125048c44801e08001eb0123d080b22f3424000208554d5000088802808151510000d8803c080003508004d511baa1008a080045501728c808c080e621002f44801e,
  0x88cd010000c08060080705100348080440227c80070080ab0b004998817c080003548b7a080fa0382d4002a0800af1041ef8801a08983e70000d4804008001a52f132480b0019dbc00e808001eb03b84480440876b9500004480701b77040096080094300762082d80801ea116f250803c06aee80084089e3a5000050804002fcd0004e080061f007d94801a0800283044d208072644d7c00940800acf00ff3c801408742f100015480761d01c0000e068494000c0d5c1c003c080529d000374801c08037df0318fc8020080067f087b248018086495700002c802e08001b701e030804e080050304227c8008286d7400a0738cb402060800301018c08807008001cf01b1988264080f7e70001508006087150300008480860cd10800c401dc7001620b59ec001a026398007e095384002405c7c4001e0816c670001b8802808008ad0bcb38809e080102100a4d4804c0801091001df48012,
  0x80015b013390805e080146b0ca68c8066109fc800de0856e7f0000e480c8080410b007994812008019ab00dad480760801d230010b081f853d840005c083391f000158803013d638007002b7b8000e19f57c0052058cc8003c487a1000780800abd0ae7e08020081b5c5000920801c083922d00070880483d3278001e1bb04c003e080021d020ce0804008098dd005a60800c081cf850008e880262a3c7c002e087a06b000120812602238c002c0821b7500066486ea09042800a26a5184000426ae040014080a5c1009e74806008001e72e0e4c80182ba414001608002f9151ff8800c0802ec300c180800808000e50800101018d3100040d528800305bee5800380b8a180022080042d0c29c4801208055a90071708020080047f3e7050801c07ae68003013ef180072080023b00bb5c803c080018d3209648042080010d08002e30680e9005607a7dc004217cbb80004,
  0x800d8d04b8dc809204fac8001e09aa59b00001c806c10b9bc006601b3880076080ecc90019a4803258eae8006059e50800ae89300c002801d87400440e6104005a080085d014aa0801c0801ca3001fc8807e0822a09000e34806c080cd67005afc808a0803b2d001a40815e08000ad038c5c803405a0fc0006160410007208034e100513c81a61f43e0000608098b10107fc801e0800a994d55f882f20800cbb001854812008008294323548012080006d09b910802c0800833863d98802408002d707eef0800a0803f5f02565c802c0c0734001e01cfa8002e08ab4c00181e093c0042052c38006e0800287007d3c812a075e2800682c9648001609ddda300000c80447e67ac00120800cfb04baa080460800b6f04e5ac811606356800c421bfa00060082b9a50001e0804a427054025e080b2490010908030024df00036081b8650000c4802a,
  0x8018a7005c98801e03ec6c002e0804fa5002c40807e08161210008c480420800137017340802a1ed89c00e620c5a0002e08057070149ac816818780c0006080110b043b188014023ec00010532aa001441e0018006c0800a9f00534080140811f39000328802a08085db0002d4806c080102b06631c80c404edbc0048dbe6c40020086224300005c8210080105104004c829e055fc8000c080058f01dd60809e269ef40004080493d002f04803208095f9004bb88006080059f004b1480960801e0b0008c0802a0800f6749932481b608058d500b680809a08003e5172bfc8018029b14003808050fb000f34802e684b1000141f33580072080285d024344804e303ad800e808005cb00424880a82bc818001408006bb0162e0800c08408800b81c47a800360b0124002a10264800240803db5003cf080bc0b1e9f700000882aa8a933c015c080134f0ff54c8078,
  0x986760003008000950dc380801a72ad14004608036b9001bc0802a02270400540408b4001a0800df3002350803a080044308006170051fd0024080058f002b2c8060180000d69ef4c801808044170223ec8030080013d0389ac80300814e8b000d5c800c05be0c00c808092d500694c818c080166918fafc827c01ce2c004608008830029a0803c0800581080062f0052c900180801bd700ac3880020558ac00280800fef102cb48032657980004008000893e400080600801ec5003fc083023f181c00dc085a2ff00003c800c1d7c3c001208004490037c8806608008e114cbec804801bc3c00e409c92ef00000c80320800427004f40801e08145c90003ec806c08005d50672648016080067f0ca680805c0ae70c90000088006082ed2f00067c8058080013302fb8c80742dfc7c00cc03830c01b0080090700a67c81bc85e794018c0807f1500319c8004080087100318c8036080be790001988014080078b002c008034082ee2f0003488020,
  0x8000ef0800905011a85003c0800233107fdc803211a5f0001c2160d8006208380d500007c801608001f708002ab01a83901c403256001600800565009c608030085aa330000c0802a0800e21004ee4805408125e700090c8096084c8a30001f88036080116903c954818808026dd07ed1c802e08001150cbac080080804fdb02eed08018029a80008a6ca82c005a24d858005a080116300f71c8064025f4402c456f9ac0002080503f006b3080666a13240010027c8400180802441006a5c80380800ddb046d2480160263b80008273128012408016552ae220811c080c623000458818c0891dcb000050812608047fb00268c80426b4b8000588a4dd00096080127d00bb8c8042097320005609f1fdb000014805e052278004a0bb0dc00f6080014b23dfb8800608277b5000064803008152b700031c808408002f50439cc801c1779e400a408017c9000f7481f20e0ba0002819a1900018,
  0x59f724000e080079f0efb40808408004bd045178800c0fc9a0002e026b8c0056045c38004e219304000608018350022f080240800b9b00cdd880065306ec005a08009f500fc08800405a2a0004408024d70012288114049df000e208013df0049448006084726f0001e0807208016330022d48018081b7af000144821808118a3003a2480dc1a529c001a4bb77000909e635000240802e190addb8809a0804333000f5480ba0801a69006360802008001af080037700b12100061d3d34005402a17c00460800bcb00156080ec7885d8031010d7a800060806155010ddc804a3809a8002e097874500000c80180875e2d000024807a0740a8001008004b1422c28803e27df9c01aa8d3cc8013c4a14e00218080002525e130802a083966700032c800608131a1000430805e31571400124f92f000140809ba70058488022449de400320594a0003a,
  0x8000fb0ac400800c0a28a8004c08000ad02de1080980808f71000620842cdb5ee8022e02ed2c00040801bd9000b6480420289e0008c0733b8000408015c11d364080b6539084002e02fd7800021ca9cc00520800aed0574b080549500b800903fd0080030080e8a5002f5880986b3af8002a081619b00091c807e08004070275d8809a08001f3007164800817840c000c3c781c000408006cd2acf0c8060263fc4006e06c388000a028af400425626b0003c083d007000168805008017b9001658801608033d30005ac80d80810e77000114805008008e92e0334806408315f700039c802a080003d08002bd0e9ca103c80801169001d3080400473d0002a7bfef400180610a400141e8c74002e01e22800600800175011d7880c8041668005210d61c02760be15801c80803a5102fd4880200800049080006507631900300784a8002e,
  0x27df84041471f95c0006dbc5f8004008c21bf000018802a08008bd00cc9c801e080121f01579880f0080346303ce88800e080065501348c801c16f7040006080f911001cc880ae08007b5035a9c80660800a75075b40800e08044fb003514800c0838eb500008c80dc080118d00371480140807edf001a5480340800a610f450c801202fb2000540827c1f0004f8801e0800ae703b79c801a1358a80048088996900006880d22b0244003a080bac10001e08032080103d009cf48046059d30000c0803c6b0003d880746c553000de08016f902662480644c05cc02c0080364d00ae94808a02b8c8017a080d04f00017c8052080030503a2c080aa080033b04582c80a60ac560011c167e58019c0800067080036d06c9f1002c0800647013c88805e1ad4bc0084052a64002c08d5ec009c0e950400180939fd3000034800a028440002a080357b001b6c805a0f0e880048c237a80014,
  0x800dbd03a6b0800802cfe000646ff858015e0b123c00e20813a81000d6881dc08001df3e9c20809a0800dab0b94e4807486342c003447382c004201ed38003839a2b80012090374006608654fb00006881da090df4013c3bbf440104324e140012080571f006e2080581095f000300801fb50016b08050082c8450003d0816c08321fb0000d8809602a1ec00a2511ae802a60abe7c00120801b4f0f4998803c50dfc0003c1895e80020080080506eba8801c08000251cd6d080020741c4006008324fd000214812ca743f4009a080065500eb80808c0818c7f000788808442a7e0001e54d804001e08083dd002d98806a0800f4f06264c805c01c76c00a808039cd07222c805a086cb5700002880762bf80c006008004430605dc808a0820af10004c8804e081956b000474804e080129712c660806e08005db036a8480280800025080006dc1386d0164,
  0x7ea94000065eed4c000c2394340004080055700638480060836c2f0007f880540e53e0007e08068ed01d57481ec08016ed000e94803203aad80058080023308006f700c289002a02d354006209fe20000a05948400200c51123000004809408013570189fc809629cc28016204cf5c00e67a946800be08054710057548008080017f31cbdc8028088c8d30000cc8026080aa39000500804008007e12a888080920443cc000a080059986e818805008011830137188012080c7e100022c802a08001a50c9130806608011810033ac823a66b3300120803b3000480802905000860803a0800527004344800c080371b007e6c8060053ba400720801db301ab5080320801d7b06077c81200800e9501142c809a13f0f801bc0802ba305ee6081ee8bc77400123e2f60001c087a18b000138802a080362300a80c8008088b31b00007c80168780e800501fa60800282e8a38003c,
  0x801b3700a9e0801ebd995400680800a7f021cec800c032924001e080416b00d480803008016d3006e60805e09e236b00000c8704084dcc001608085b7000c30801408002870800355011dc9001c0801a6b1f41308048080020b08002ef024cc1006e06737c003a960210002a0800a9f004164800808027e30264048024091994001c08022090fb13c8080841624000c137854000c0821107000124804c021da400180804e79006d44806e066de80022080c89300239480560800bcf173e58802e08003b327e3f48020080032b00a0ac80301cd5f401b00802e37000844801e080043f004df080880696600182080096b05a8a48294057d1c040c184674003c08781e70000b4800c023a9c0020080006102a494804208008c300d778802808000710de0a8801447ab3000700800259859230806c094ae80002080872f01127c8052425bb0001802280000840803aeb014d488054088e4a50000308008,
  0xa0808c008a08172f100272080ca0b580c018208001fd8f987880220382ec002c082c6f900031c800a0801f85092628800208013bb0030d480280800e210092048090080aa6b000bc48126080747b00cf48819208007ed006dec801208073e500123080de943e3c02160801e6d17776881bc0f3e10000e08005150b288c8052080002f080009594f9b10008ad43200058080f70001405d54800120a907c000c024644006408008712c07cc80200727640006022e3800820247a4002408000d3080010f021d150038080756b00d28c805a19bc9800300800cb9049b28801e01b644003608039ef005600806678f79c0018086a415000034800c1209bc00220800b57b54bc88026300164009c9228dc0006035c68001208ab3c00c6080085f0fb10881380901b4f00005881ec0e4e600022080071f06a9a4803c08002bd05f034801e0800d036dfc388020080031d05da488004,
  0x800f530513d48166084b39500003082f6080599f001acc802808009890ec964801e08013f30137b8835c167ce000360225ac00240804115021dcc803c0583cc000a054060004e02be3c003c080624b012d4480726b9688001e04353c0014081635b00018480600803c6b01fe448006080559701980880100887f8b00007880860804261001f0c805802f7e400801fab94001608168df0001b080080452e00048080016102093080e86be380011c08029bf040a7880ae4d6b5401180805d55001e24802a080a1a5002928804e08012b50010bc81c4bd877c01b408002412539ec80bc04c55c00f008009ef00b68c80460804a890111a8802a60a2fc002c08009853844f480940907fbd000024802008019400d208000c708000ef1a2941004c0215e8003012fa68001a08027b30a75b4804e080285b009c88801608056d500780c80081827440016080127101d490803608003d10064448038,
  0x80018519e7f88042080243d0071f480080802911000ebc802e08010a5000f1880600807151019d588030080f65b0001088030087eefb00016880fc082ab8f000090810a5d0274002e33d020003609bc7c00388862340022082988b0000c0802a0801ecb01acac80860800cf137c9608010080042d022740801e661df4007805f58c003c0c45cc0050077d1c0018080193105dfdc804c4b6edc0002080cb63000310808262d44400a2080151100187880c87efb78004ebc830405560806f65000b1080e00846331000290801c08204e90000788044080446500cd7080900801bf7072410805a08022f700340480e80800fd102132480060800e4b1d1960804802e2f000382103a0002a087eec0034505cec00420809d31004e60806602f3dc004a080006d022e40801c07f6f800200b0dd6b000008811ed1cff4000e2d21d0005808000ad1ed2c08092702c5c0060,
  0x80024b1cc6d8805a046b740006108bc800ac039d2000de19aff4002c04693c00160802fdd0050a080c00801aad03f5a08104080759101860880464db9d4000608000ef097d40801a46e424004e0800bf5007c3080a2080065301eb44800a0d0e1800f607e75c001e08004eb13065080681cd920008a0800e4b4206648600081dfd70001ac8028080a32b006b64805c021a0c003a080019103b910805a080c5d70001748024c08dcc001a080f7ff001360800ccb6728000c0ae6d0002208098cf0005f4807885e6e4000608000bf01377080144c3478009a080015101fd34802c08db40f00001c8010080227f01725c80360802a130943b0802608006c504edf48004080006b46e78c800602eef0000c0802ab9036c78806c036f60007208013191bc66c801a0800ed1059e48802a04c2c4000a90aaa00096081b4b7001d9480420bb6500038070f400004,
  0x32e6500012080108505820c80a2052b4800e608018c100fd0c801c080024108007e1009a2d00060812211000a088018080069d10b858800e0800a3938ca64812c01b80c013e06ab58001231d0d40016080092b0098588002095b6c00880861a6b000144800e47ba78001c08003cb017ac0804e036b4c005c0cfbd400ee0800e21003c30805c0803ec3008db8802804e318001e080154100c15c806608000df0864008152067124016008000c704b1ec802a022fc8009c79365003d8082bce5000ae0827029e0800002083532d000064800a080022d0088688002273d54004608000434a14f88026080275f00e0248030080521f0185d480163a890000083b4550005402d9c8000623678c001e327e0000281517d00050182cf0005406fd18018c06e1100010080739f00153080a80803c85000ba080021acbac006c0809535001b5c8066,
  0x800955239f28805c20018001ae026cc4017a53bcb000bc1ae20801f68a210c004208001f757ef2883e408010210b2f80801a09e6740022080038b2cdf18802c594d70001e08004bd00b314800a0801069011d60800e079ae4003c08000f100f5a480120817b9100089880340405c000140807c31001348801008005fb0032888020496a380118080010f080017b1170d9010844fcb800f6080d60f003174820608002570e9780806a080035b00600c8092033f68003a0800199012fb48056053008010228f8dc0052024b40013a73dfe40084daa55c013e127ec8004808003df0269f8801c052b00001808008e90099f0801e080340101bb6480021b60500028080a243006b408006db377400680800d87002c2c81660802777006c7882283d5288004a024a9402681b144c006e3c143800d2081711300012480040784a40066,
  0xa22f100090080042d08004e100b0d10338080374f00ac4081140ff2180042080138100d0fc802208010930175b0806c0811a3d0007c8815c04614000ccb4b32800548460000002085bdad00026c801201b0b80004080004708000678b5db1000c08001a50107b8807408045ef01e05080160f9534002a399930004e08bb057000024806e0806cc70020c880240893b2d0000d0809c080669b0007b88036080904f000a4c825003c65403a20800089031f38808408001bb098a00801a0800fa1001424800408002d701f9a4c0f819729c003cada05c000c0ec834000c07945c00a86ba05c002a248f4800065669cc00120800c77001778802a02123c00160fb4d800060800305004a94803e080486b00ca30804e0800a85033a0c8036080259d009de8801001ad48002a08000599e979c80a2080645d004d70803e108464000a08000970f6300803c046db8001401d4e00094,
  0x80001f080003b0db8a1009604eabc005a0803f370033c0807e08007c343ba14804a0803533006a70803408001c1579f1884fa01ae6c02ec0e8df4006c46fd34000214f0e0004666de3c002a0805a4d000e40802c08003fb041af8800623353c000408003a901f26c800e08001b708001bb11a569006018bdc800fad14f3c0086467b58006a02befc00200804c610085ac80280806b9f000ec4804808006c50434c4802408040df00072c809c08009fd00c21c80560819841000118805e08012730072cc8008138b3c002a0800a631126a8805a0450bc043803f4ac01200c1ad4f000004806a0802519002a00817601cc3400a005214c0002080089f021770813c0812b57001ba880300872799000138801a3cd634001e078388004c0c21f0001e0800a6700407480140800dab00440c805208fd31f000048804e11bc8c00e60800cb30269808066083cdfd00005c80940800059080016161128d001e,
  0x29e5000080800599944b60802e080749b000a7480061451b8004e080949700e2ec802408030fb07431c802658a398003c13c7b0008a08045f7022ccc808a080040907f228800a17985c002c0c72ec0006080008b242810805a08090170020cc80100803121008a9c80060f5730012e08002f90055e4801620dd38003c0801e2b0c0c3080860a270c008e0800c731a998880a2080075100525c807e09bbc801ee441bd4000c08078ad00c244802e0806e9f000438803279519400582e857c009c0804a7d0419648506080013913e5c0804e0c7aa4b00000480040809f7700020480260301100012080349d00070c8070080183b00639c8018080c853004f2c800e080098510100080545eaa6800063ab94c001e081450300013080280800f0d0267c080de080130d29d3e4805c08001c10fb834801608aa0710000608026080151714c3bc80280887c250000cc8110080076100d6e4800aba90900018,
  0x9ccbc002225c1100038080050b7e5fc080780800b5d0337d0805e5d4a04002a08010fd01eb40800208002c5ce60a4802e3659a0001e23d09c001e04ba98000608000618fac0c80060512700002080c311006c8c801215fc9800160801115000d44801a08ecb8005e36477c00243ff81c01402a94f400b845dd4c00f84f35bc009428b954007408354250000c4800a11ed40005a3040d4004208078250106f880aa08001df08006a100e86d01ae08008f5004e4880e408002830091b080b40c41e80218035f780036052294002808c3f650000248024074604009e01bbf800be01974c00441569f4001808108cd000a0c80100800d7901b95480e6af700800222ed34c000e0800acf003c3880d607c6a4007808050450227dc8008080098f2de114801e083256f00005080de080fe69000d6c801e7a2ce80634,
  0x80411101dbc0801e1ce854003a1800005080006bbfead1008008001df120bf08090080031d00d670809408008f90651a8801408042050006e080120eabec005a0802fdb00ec3880180800449010c7880588ba44800180800277012588807408122d1000190803a141d8c00cc0ab9e4001e0813aad0001f880600d24f801b254994c02dc01a6fc023a0806917000f38804c080015d01a5e080a80800af30158708002019c6c000c0801273319cac80100802f410005c481080803bc304e6e4805a09cab0002609199c001c0822a2700027c801a08030b9000d7880220a7442900000c80720801ecb00a4d0803808dd00000c0803b11067958804008016eb040c088060722dd8000892e9180040402ac8008c08002a1018e00802809bf70000c986d4800309aab3800960803d430262d4803c031c7404940508dc031208068b10061a880940801c810f2d60800608004d505700c8050,
  0x81aaf7001bec807e0926b03000010815603c49c00160937f800060823f1d000bdc81b812f3dc023a02bdf80186080582b0005d48156080110b0084d0800a767064000c08013670027fc802408006412837ac807808348530000fc802a177168001408007090cb2f0805a02293400043a45d400c67a80f8001408fe000094080002f08000b58ee79900b40800b4711f0d080503d66700058080006503a9e0804a2b87c4000a73b348001a081ef8900016c808805b2b400240853a1300021c804e029d90002c08000d3080052f040e69001202501c00340800119100344823c0800a4922681c83660809355007ce88012083514d00037c80520707a000c6083c1750001ec8006064ae800ae0808687002e74802402f13c004206b5e0005a08d116500002480360800abd01488080186637b0001408016250239f8801c01f1d0006608002bd0640d4801e8749080014,
  0x800f174b1934801208023ef000a8880dc023d00001408003df056d68801004c5d8003c0805b2b01584080a413992800283c51d8007e1a5614007a080006705b888803a2e08fc001e08cda8000c0801949002670805c0225e8002e081ad2300039c802c81e37401ec0801acf0e4404800a021438001201eda400306ba77400120800ac1005fd0803e47f504000a080bd8f002ee08018080019108002090a0bf100060801a87016fbc803e0800dcd058798802a080015d020bb4800a140f400024cee2a8002a0800aa924a4c4805070526c04c60800fa30011b8804208000e3035f348026189f380004080b051004020803e080284900272c8012c23000001682e9b40090d3e804001401b4b4011a10d858001c08183d9000120801e0801f9d0040a4800c0e07cc001208893f9000108802a0806a6700030c801e02ff580050080017502e6a88156,
  0x800ffb0033f4801e868dc8000408018fd0009f0808602ec040018bec934001612a9c8001438e0400030751720006c04d3c80016085ca290000848062088153b00002880d20804fdb000e9c805808004ff019e0c812824ace4019608003b304b61880360802a2f00375c809c01c6ec020c0807c1b00c26c800aa39fc8008aba0594003e0803e770006e880300801a170075388016080046300627c80240802c3500111c803617ce0800184d7108002408009a300a1708080080d957000670802e08136b10019a480060801145053568800e08014e304ad7c804c0f8ea4008608219f10007b8802e0747b400ba080098f0091c881ac25bce0010608003df080061f006145009608016b5012048801202886c004a0802c69001f10801e83045c0012034210000c07f6a800de07f4b4036c2ea054010214222000280d3650000c0800bc3001f68800e,
  0x80316d01d7fc801e4bcf4800361529c400121461a8011a0800125022f8c80b4080add500096c811a0800d690134b88024080118108c91080b60367fc00760ae5880318070998000208008c30118fc801e082190b000d88801e0b042c00186af624000c2adeec0066072298001e080045508004ff0047e5003406cb64010a080701900a6408034080ddfb006ac882220802d3b053dfc80141aa79c00240802353000664800a0bf73000f6081d4010001a48026716a28002408294ef0000d0800a080e5cf00579c8018080576d00ed54805008016ed01a01481e408000df251b8c815008034a5000e1c82c60804c0f0004e88024081061f002050800a0803491000444804a0809bf9003cf880060821085000124809081c18400481390ac0046080002f08000c50591010044d8552800d6080179b01f88480420804645006858803c9eca90001a97ca2400580809a550002c48060058be4014c,
  0x1000025a604a880120bcb0cb0000048006082b1690002788004080040f08005ab009de100a20b751c00c22af728002a08910bb0000dc8040080009d0cb904804e45cd08004208004630ae1a48054080025f0186fc800808046270008d480360801733037400804008000b5068280803e7f89ec00b40800061080010d55e31d002a8572d800460a10c4003008020ab00297c80c8080067907fae4831e0802f7500097080a008e6275000030800c0803be10109c8800c0800cb9004e608030b895c00002cc67b40016080085901ba50801e08006df057c3c808ca4d8fc002408058970307dc8288080007f02f5dc80642f98a4001a080027702bb5880a00800119018738803c080013707f0b080961242fc009208c320007208016b503978480600c84740064080008915660c805a21cb400032080042d00a384807208001cf08001eb00ad1900900339b8003408021af03a2f0806208286490002248034080875b000564801e080013d282eb8808a,
  0x9535db000014800a0c0be8001415d01000160cf6240012080018d196a40800c0800b510015a8800608007550b21f4801a0aa81290000088006251ad4002a0e6248003408000ef125a60800e07460c002e18a5180018080211300e77880060a7dc8100000c804a0801357002b58800a0801a3f04f05c802002392400ac03ac4400d25e0cf800b408008bd26e7a08210080064100690081a4d7935803b00dcf5800180806b41015088801e0ef4c400480801fb5038dec804e063a40002a0800b1b0090ec80040800e7500528c8026080b9a100a138803405d7b0000e0801181185a14802a080009d27ac4080a2082fe5b0001648028ce42c4000c0813d2d0006e4801a143f20007203274c0088080088308bfec804803144c01100802ccb0067f4809a08002230095e8819e0213b402ae61bc10015408006170145f880023998740018080681101273481fe,
  0x800133056640804a0805cf9000544804836a06c001c080090712c42c80d80f5db400680800305d7e454801c08005b33e592c80ae3a68f0003212ee3c00460b832000420802d1f00279c81080800139016d7c8126081397b000300819215a4640036080065b2c6fd080141951d800362c1bd4001e2822e000541b5038001e0c94af7000004803c3c49b402084c266c0044088f431000064808e0800445119bb081200804b770011d0801842006000260bd1bf300000480300fda84005408016d300287c804e0a6ecbd0000108058080201d0007808032080048b436e4480300aa4140028080002f224664805a0c1d88014608ca55500003480103bec8c005c02d3940012025c10007608034e10133d4804208006d9005ac08056081b6c700008c801e029888009a19fbe4002608012d142543884ecc2d980022808017ff0069b0805e08002f900584480d4,
  0xab9b40018b29a4c001a1cc28000e80800d550019b082c408a4080180074f8800da08002cf00c704808489717c00061b77e00046119e8c003008000292147ac804824d8e4001e040038007a0b33cc00120252b0000a9b28b4000e46b0a000281bc090006808000d308003d10686c10042153acc010808015b50012448022201fa80164080229f0117e0808201a63400562b927000101db410000c08001af00ed18802605dafc005242b6b8007408001cd0222208178080008b07a4f0800e08000f104d6e4804ca44c8401820804f2d028f28800c08000c7054fa080ee0800241167a9c804e08001fd00b148800c0826ffb0004b0800e080649f0003f480a072b91c00b00801b4100646482520801777276d10800403118800c0084431500007880fe04253c01d259cb08008c0edfd0003c08000c7080015b03c0c9001c,
  0x1a14bc004e12202800440993f030000108016080006d063d4480e0080023b0800377031bf500060801b3b009f38806c0843a4700004080427096b40004080688700057c802015f02c00460800167009fd8808008002bd08c69880362844dc002e080044303e2e08036100c8c003e3e34b8001c53bc80001a0dc184000c08003970190dc8018087880f00007c809008002d7011464804c0801d6902c964813a08294c7000058818a082734f00024c825e79ca88005c080058109353080a808000ad080021d08e70101e0036dc0006408123cb000648807a591bcc000a08000291a6c10801e080025f0f7a9480120815a99000330801a08006fb3a99c4804203dfb8002a080055102a6a4801c05b82400722be048001202cfdc000c0817a8f00059480720803b59000af8809cd58eb0008c080169f000a5880d2080a09900046c802808072170054b4804e080141b001c08806c080018519b9f080542062380042,
  0x8026150589608118080689f00075084ca0800dab00644c800608002cf04fc90805a0800eef00508c8004080215b05f5448044c923e4001e306fd00024080007f0754d880044e27c00012080007103a14c8080086111d00013c8004079e240048021edc001e08016e1003bb88068034e380070104028000c0900000056b9087c00540802a13010b648012080166f2c139880120805281009124802ab8f8d00070080004908007bb057db101a432a978018c7b2df0024e0813679002f3c81ba080136d0a5b4080c20c4b4c0030ba8a7c00640a476c0020446a1400cc080349702857c806482596c008608000c701e808803a08027370a0cbc804801e624000275736000cc0227080034a145a00014c279c8000c080ad65005f6080701877400006080145907b0fc800e0800bcb00347880760383940132087678011aa0e9840570,
  0x24d33800960801f39034b6c80da023758018a08031db000c0c80c80800b1b02423c80280804f91003384801a080be6f001a90801c99c2280006080030146707c8018080775f011d2480960224d000a203a32c00140e9494000405651400560800b2d73ad70800a08080cb000474803c198c3c000208003fb54d72080c0024260009c0bb8c80054080134f071b4082100800bfb006aa0836615605c004813d1dc00ba0848bb700005080120819cff00019481c808007bb0154fc80100800c1146602c800c0801003039a2c8006b6110800a40800b57005bd0804e080011b0278bc800a0803f3b059a60802a0e74bc00080800ef9003c8c80220800e9b014bf880721945bc00021bba7000120d22a4000c48ebe4003a080007f02f2e08048080064d231450805008008c31f81f08052085cd970000fc801e67fcb00060080017f0507908042080732100b67c810e5c86b00068,
  0x814077000414802408006074b88a480867cedd00054084050d0000f880240803fe9000e808054228398002268e7c40020019f1c00580803fcd0188f480202ac124000a0804bbb0010b080140c32d8003c08000fb05a1d0802e0800095030da480440801b4f0076c4801e15fa10005a080259f00494c800cc4435c003c0800ae5004114805202f98800140802cb3083380804e420f2c003c08013c3060a7c80720808687014a68801c0802a8b0b6610803e080017b2c294c80180803401007dfc804608004a91c4d4880506cd2f800900802bcd002758812c0809bb700b000824602b3ac006008009a30c28e4801e0806e770004888078081e347000578803c0802113019690807c0810e49001188807204301400240535a40036080015b07de8080f008003a10282608084476f58023c07cd20000a591774006e10dc30005812a9800026079244002e0801bc50014588030,
  0x8007c397fefc800e081f9b500008880464a859c004208000530edc48801e08001cd017dfc80180809fe5008544803e044f90001808001a36fa960803408000e9753bb8801808fda800240806c65001a40803008001c9173160804205322c000e0803e0502984080e8d737f002c659ba1401840800ce513ee3482a0080067f04158c805c022f840010080adff000bac803c08d18c00ba0800d3f3baac8804a02a7b4000a100008939159080540801835000948801408003d79a7c608028089f683000030803801fd20002202046c0062ccfda8004e08363b9000044800a059e6800500800347075da8802adb4b4c004e1188b8001608927850000b4800e03d25001125fc8ec01b81d8ad4000c08002a10fd5ac8018154414003a0800b4700594082be080023915d3ec82940944eb300000c80680869a4900004c802408005cb02be74804c0547a400320861ad70002088022,
  0x2d794003410428c0066083442300051080a408016bd06d4388024268e4000180d7bd00022080743f003a4480320801639000d8880b20803d9d005244806608304510001088012080947b005b2c8008080d15d0042bc80420800125a36f00813e08297a10000f4801008033ad00d02c803c080a7e3000234802a37e4980080080df2b0010e881c208220610002fc81d2081cdc50001b0830c080018500b2f8800807478800de3dfda40006080016f65f680803a08024fb0163748038080337f002d7480221d13180014692a1000d20542ec00226c4c08006c36abf000080800b3f0054e080063cab8c001c08072f500068480120802a130a408880c808298f700011880340800f4f0141008042089f03b00009c80540801c551ad2dc800c5d9c6c00b008f80db00001482c801fb3c009208008a500224880a2c3d2dc0192081a81b00044080fc8fd0e8007801b4d8026a4606b40010,
  0x8001070109208038080083f6392f0801c368088000e08002654cb514804620d15002420930d9f0000148016080003b09c4e0803208006b902f0b4800c0ac4b4000678714800823181d400020801271029930806a08009c73a38fc81b215299801ea91d00400380856dc100007c80ba080005903eba080e20802ed30005dc81d63bc3b000700825bdf0003908012725cf4005a080d181007b488014072dd0000408003290bf32880f80800ad9002ee88048add728009c0432b0003639db740012080057713f3408048a4f2f00046080115f004ecc80367075f8000e0813a170000f48016080931f000390800e080067919fc64801ea57fb8005202b58400a2957e70008a0801951004e0c814c080286101a61480c0080c691001a6c81fe1090a80310972858001e080b79500225c80480800d69154adc80180800e35082cec804a029098000c13c040001e,
  0x823b801a20800a57026b74819e08021a100634880720815ac30001ec8038080329f0023a48024080092500a7bc8054070bc400120800529003fd0801201cbec000c083ac2500039480783060040184081bc43000654815c08000d302057480ba084f82300003080e008003df024830800a081d35100024c80060800b1b43cd10804408054d100a478800c0368f0001008000891d21d0808c02a0f8008a0800a8b0059fcc04008003732ba40c800803c2e400521778d0001a0a53ec001e0254800052083cfa30004ec80146ef3fc000c0800bcf0014d4803008006ad0153748012811738006688d5c4015c0801c990085b480fa4bde60013818321003900800a390b12d08084080b5870006a88080242e180084080092f0035008018080036d02edf0805208009a93c1eb48048080713300069c8012080009741cd788030163ff8002acd54ec000206484000300344e00040,
  0x800565003834801a10439800300800647003158802a080f86500274c805808009fd03966c801e03feb8001a080a247000b4480040802fd102dfcc80560ceec000b40801cb51c25f8804e08282e500007c80100801bd700135c8042080118d000e588024080092b3ada908068080154101f600809c08046d5000c588004080013308002e705724100440807f1300b1688012026c14000c4904cc001208a342f000028801608005db01838480440f3b9c000cb2098401b6080a3870015e082166fd73c015c1fcb9400420800b8d0069b88072d33384004e0802e3f000b188030082519f000368804003721800060800f0d00f5f48024080023b9be22480600804bd9002bd4801808000f1080048b0405fd02cc080157f005834816008011d7000fe480020801e3d0095f8800acf525c0012080008908c400802404c9380060120af8002c08007c30069e0800a01cadc00503699dc006a1d9088005a080102b0c92048116,
  0x8008e9002a1080f60841fcf000454802e29bff8008a08000c7032634805a04a1c0007a95070402020818d57000c4880fe12035c004c01c55400080800f7f0031548028080121f006e7c8012087618f0000f0802cc1e9c80042080004f080052702e965000a08009d90021c080540804b1f00394880180800b47060df8805a2b9e0c00241d0cac016208006a30340988126080694f000f548062080055105714880120e00fc009008589401ec03733c03d008000610cf33c805c08200830006d480105f4e94000e019798001e417a7c0046080bd9b004c20804408007eb002c38808e0800a8b0047dc80380803d1f049544801e67f0100028080026b00dc8080060abe940078080042794914c805608e97d9000028800c532c40011402a458003408022a3023190806208551ff000074805e031ef000780800095080011b07d9410048c2ceb005f403f918007809afcd5000018816e,
  0x1f51c8003205833c001804929401d8080065314016c81c20800737063900804e5aeb2c012c0800af3292fec819808080ad00a08c80140804db303715480360e285800421439e4000c01a27c0078062cfc0048080179b070de4809608027c5002f00806407d658003604988400320ca74800163c8a8400aa08002ab127618803078413800700800e5700bdd8810408000e53fdd6082320459b4009e045100003008101bd001be08040080223100b6a08074080683b00186880a0a093c8005603170c02d4353ea4006808050d50011a4809631b298002e0624fc007a0801529004a3880160800dbd060ffc80300e20a400960800b8d8a98a0800ca356a8001e0801f990a68fc80204b6e2c002412bccc0058045bf400840818ac7000384804a028688011455cc1000ea08000b5080049d05c1f5019e02bcc00078,
  0x80e6810037fc80b40802e7f010294826e07fb6000140800493004798805e0800c5f004b84807408002e3015404800a0800047080006b253201000608025b107991480260801511009488802e02f1e40014088d175000044805e0802d9d085fc88006343fec004ad7a928002e01e054006e0800c898823d0809a024384001e0802c930016e08098080062b029630801808018d7024dc0802e2e836c006c65b5b400065b8a800008080357d003950803005d07002700800cf72e391083be03b03400b4080033701d70c816808a1f8d000054802008005570087348006080790100b2708004083ab31000498806208267d10000c4800612b708002e086a4ab00006c800e159ee0000ab0b32c00203923e400d603c8a00038080002f0b5f9080f40814aa900193882480801b6b005f48802443f2d0004008012bf35b8f0800c264be80002468f4c003a0349e000365724b40036,
  0x800e3500542480120800047148740801e0800b230056c48054418404003c5d054c003ca6b80400200daef4009c0800d1f006a04800c0819ce50008a4800a08003470fcd38802006f778002829bbd80078081924700019880301dc778002408013d904a2208032579ddc02ca0800293066718833a080011b00d4f4810e116ec80054080010f06867080b01237d00016a4b79400900296ac001e08001393308e8800808005d103791880160801cb70eedac803c055b8400600813dbf0035ac80a408011ef000c4c801c094824002a0fc3c000320b8d3c00540800371092efc80240888e010000c480040800e7d11f0ac800208002b300a4608040080001d1517a080500802c09009640805408027550ad9c880220800d2b04a064801a08058f1000620801892407000700800a99003810803c0800aa9070d58803013177800de51d8fc016e08007450e952082e4b3c108011a,
  0x80672701cbfc803c080036d06ec34801808004b1055fec80020a6700b00001080a8135d60004e0801a17155f54804052d6640272821ea005341653e8001e647dc40034081e35300008480080819891000b24804c2946fc000601f7a00090090f0000320800a130bf5848034080621d00065480200800683003d2480a008477d300008480b008001390b5724800a080010f080020b05fc4100240c2e380014080102102c8f0802e23ba7c002606b52800400800df3010578801e08001df00d554801208002cf3ba0d8801e529dc40014088100700006481180808ca7000564802a01e1200030080015102940080a8081a245000b10809608009ad0019748096080355100097880de080026b01746c81f4032c4405400ef04400900801f51077ad48018cb912c005802394c000e08001bb6aa12880540800d2d009a70803408016150184988062080100301fd3c8040072a14001a0273100016,
  0x80050b05e81c803a0b5cc80194019f30001008026ef002070809008002cf0082b0807a0807859016c6c806c080cc8b00064c804c0396cc0236043f6000122a890c001208026ad01b2d8812408016f70374708012081825100030c8014080059f2bb5ec80300800d8b0305a4804808006d9058b4c802a0804679000340801c080015b08001671b8c5900cc1cacd0004a03412c002a080024b06b3c8803647ad1c00b2062e6800b04019480082be0fbc04ca0837400040330240001e0800551002e44806603d248002c08a04b1000020804c0803fe901ee88809008004271e97c880a809c34b70000188062080098f0c353c808ece4cd800f80800eb70525f8801c035130002a08004cf08005930056f5003e080049302f480807e04d6a4006a08a8d000260c07357000004801608079cd0092e880180870f510000a8800e08005293dc63480300308cc0004080222100090c801e08036610012d88036,
  0x200a8006606be4c00460800cf7002be082d237622c0004080143b03b4b48006b9b93800680802ba30008688078c20f780070231108004a080513500e054801202a9d001720977f400480798fc003cad142c000e083d18d000308803c08020ab0132d08054080022300b188800c080029501d2f0805a0802501002a5c8058080971500063c810e08007ed009f90801a037ccc002e08001393e6640804a6b6bf400ca82b888012008000c54cf818843207d61c005a0805a2f0075c08006080746b0011dc800201bcb00012080024b017fa480660809fc7002bc0807c8d6e8800ae080268101617c801a08015c5000ad8801e0801d9f0035e480181f89bc005402c8cc000c0848359000074801008000ad2e50cc800208086f5001408807e0d85e400240807183019bbc8022080010701fb60804a0804d270076dc802e9add30003208007612845548022d7bc68009e,
  0x8002d700db5080300801ac9002210801c08022870220f88068080029502b50880580800455919e48818808005a77be4c8811806d788015e037954002e08006f1024840807208004fd01b714800c0805b2b00156c801e14e1b800140803be30095208006080b281000e9c80a2375290001e08009ad0f10e480a855885402920800e351864e0800c081646b0018d8801208077f900471c80c802e40c002a081af69000140808a067b5c00a608002ab010ce082a80800fd13cd4b080240926a800f00803775027ad880220800f5b00f1748006080477d001428801e0803eff03a3a4808a3ad9e8001403e02000780800a75089bd0806008000b50c5630801c08006a30041b8803c0800fbb0432c0801a081fe8b0001b4804007a58c032a0802353000d6880f60a3e9c002c080082305ad64802e352f68004a080038f005aac801c25964400020801f49079d68803c046b70000608003e5020b048048082b5c100008c801e,
  0x71e38000603d4ac037a09cd017000008807e080355101e76c833c0594140024a332bc001e150be00054080188f0098d880b8144888017a3ee82400540800f29121adc801e0e22f0001a10cda4000c402eec000a41a630002a0506c4005657adf0000a08036cd000924803c08006470363e4800c18ce7c003c080fc97001d7c807a04c4c000460bdd5c00562667b80030080521b005788800a0800449280df480f0045c0c016a081a693000320805208004252ce884800c0a8414005408f3dc0054080588d002c94814a080042d00d8c0814c551408003a075dec004203cf3000200803c97012f70814a080134f004a74800c081efcb00118c80ee08013eb01060881ac0808e75004730800a098064011008039a10007e4804e0800649057d40802801a07000380800059043700801e5a6184007c06d56c000e,
  0x1a9dc80006030b2c001c235efc005a0810edd002520801208005170031ec801242ccd8003e080c7ff0002e4801208397af0001e880285bbdf8000c037d70000201d954000a08000b308006df015499003c0800119080016f093b41001a080cca70027648010424c1400144b6ee4015002191c003a06909000020800fa10010f48106042a20003e04c864000456d1a400964b5d90010827582001400801fe7014b6084d808003356a72b0802a0800dc70071c480120d7aa800bc0802033033a40804e0801a7d00ed2c819c0795cc007808603ad00003c8012082c9fb0000a8803c088ddcd000060801a080cea5005ee480040803f3b04602c803c7e8d3c000279dee800040800281018d208038082c50900019080040800b290202988006080041982d03480020801a9303ee78808416271000120d87b40016080007103a7408014080011b080058f01e4e9002408028bd02bb10801c,
  0x460e00001a1c3ebc000408000538e79c4c01a0a2650002a080001108003015b9745000c167be4004629be78001215e9c400440800a9f15124480047c06ec008c0800269aa885c804208009230bc93880100271f8003c080e161006ff0801808017c9002280801e080063d01140c801801a4fc00263d4de801600802c09013248840248b8ec0114080004f08001e7039c6d020408010f10087b481ce08003fb003c1880744eea700004080497300442880060803001007e0c800e0800e9b00c4a080060808285000544802a01c340002a08003290bab9c8016080005905a540800e0800b3f00bd64800a08016d3151770806808000ad0800191073341004808001a508001cd00b0510012080184d085dbc8024083728b0006dc809c02daf4000a044028003061cf0800020b3e0400960800067237118803608111830001c481a404837c0162081a20d0000d08106628a34027e082421d0001588376c61c140032,
  0x800943076f0880020803ebd0033f4805e080143b001bd880c608005272061b480668c9520001a17e184000a08005650baa68812e08028ed0053b4812c083329f000164840208014e301156080225819dc002a30b238006e0850cf50002cc800a080044f080047f00646900060b6ea400620813cb500120880040800017080004f107401001e081595b001134803808075b50020d4807e5462d80010080766300034880360806f11015d5c8056080026b06aea080841f224800dc756f6000420804ed70355a4806001f5e400120801d89009798801408001f311bff081247761d8002c5b85f0005e7a91cc001e0804c7300b2f8801e14b4c4002a0ff948001a080027705800c80760672d800c00800dff0d5b88839808005c914507880be2decf4001208001f30767e8806e64bc7c003c080f30500010c802e080ab5b006e8880a40f4cc000c00801c2d01a2c081020849b7700038c8024074f8c003a,
  0x8166e10011a0809c146c280200d3349802820805c87000274806023e6cc00520800bdd24ea00801e6656340036080030108006fd008149003c048a20002608003d1031604801c0800c3105e3bc801208a2bbd000018807a080008308000b367c475007c0803bc3023a2480b4080145900c7bc802c08009ad2f785c805a080395b0059a88046080d709000c9c8084080307d000bf48002080076d00a7c0801e080ca4b0011d48060080050301669c802208023f9000900801e08028bd000a74803e0800bc30092a880100801f010009d8806208030d7007ec481ea04c350028e08054410011dc8030076b9c00d20800593010950800e08002592a41fc801c0a041c001e080275f09fea0807e0800bcf07a33480020800a1f00eba0808404536800d80830ef50000e880ca25d85c02c608007b5053818800a38a0540032144f10001208a98c700001c800c02ceac005408344dd00070480783c665c00180b933c000401e51c0006,
  0x673484014e08009e3008d488098080085129afc882380800e755c77388026080613900701c801e0800e57042a4080480a6ed39000010801c08581f500007880080838813000178804608186cb000264801e0806053001260804216104c00261e4370007843e260001208002b30088cc801e0803a6d059380805801a730003c0800905007038800e08000430800049abf9f5008808001f3177b64802008016390083cc8072387fb800040800115080037106d501000646efe4001a08016f7086240819808cfb0005408035dd001e0881ec64f63000460b4f0c0018080280d0006fc80cc16f97400b00800e8f00156481500c379c0180080356f00a904806a2f27580012a8003c0012081e4450001e08014a78f280082088266100003c8078080010d014604802c040b2c00ba08bda80048028378006c080235304321081246d7448004408000e3029680801621729c00480800dfd001f448012,
  0x37e54003c08206e10012248066195ba0002c08007d30fd5f8817426d9a0001c08002dd0402a880482ceea800d2080044f2b3eb480d408000652ae63c81b001edcc0004080305503b2d480320803c17000e80800a0801381121cec8018c5d534002a082f6150003a8804e50277c006208007bb02208880460800d030017ac8012080203300184880568032cc00281682dc011408115a900021c8068062204001c1628c4014a46f72800f008023c90cec5880b60800a93009aac81e40ef514008cd7b9cc00c0080144509291481b00826d05000524803438c784005008f69a1000044801c0816ba1000aa4806e0801e3d06dbd080948930280012098ec5300000c80020505a0002a4ac1dc005235b36800180971e8001e13ba2c000e080aa7100062080881c4370008c083b18900027880dcb3694000fc08006d35fd40883a20800071075c9c8080,
  0x8cb4a700002c808801bfe400180800c2f001a1c800e75c11800c4080003b04e9c080085bbeb0001008016bd00135080200d8d10004e553c9c000c080ebd50030d4800c080003d08001a31037fd000608041ab001ad88004080199300e55080060803a1f0011c480b408006b9008784805a08011a51c58e880680cada800ba081f7590008e480821aee00005c0859df5000118803a07ec9c029008026ad0052cc81840802b4f00758480500807885004d2c8012080649f021548809a08067c100291c80140823efd00029c8072080138b0166b8801602c84402ba080015101941880342f4ae0000e08002330076b4800a08006c50173d0803808000fb5dd9008004080091d02ec3880122147040078048924001e1f74180074080006d0381408078082598d000350811e0800b23165dec802608313c3000128810e161e0c00c65ceea002d00811c9b00280080340406f8001a0857b7b0000d4801608204bf000078802a,
  0x4299000038080075113109080420330ec003008380cf000584806a08b698001a0800f0d1257f480288157e40042032eb002e41606e800ea080041924bd7c815c087bce500007c811a3d6568002e080017b08002590b44ed001808001011c77fc801e08005bf159a8080240800cfb12b17880500895b630000c8803c080102b1ab7608040088da0004e080319f00159c8030084f51900012c803e08057a100213880480804d830009088010080009d044b388026080a5d9002b94808e08000b30a7fd08014080096b00d6d8803a0802c2f00114c804a9fc62000460800b65027744807e43bd98007e595e2401c808002e70800463007225063020c5a40018d13c9400500c4d8c000c4969fc000a02c0100014097928001c082d733000750806825d8400052080235301923c800e06b4800054a24a98005805c508000e140ddc00180801e6d10fd54801e0f4d20007e,
  0x81e4eb0013d080400802b970019b0800c0803dbb0048488008082f7af00005880240cea20000c31cd3800405e9b180032a54234040208040df0006e0804608039cd03cec4807208001330336908044a9482800ac08049370003f0807255454400480806ef9002b5c807205fe6800180801c5501d32880506eb6d8004c080011912849080aa284a5c004620e53000060802fc300198c8002084d9230000e0800c0800d3f08be3880a609b51400480241a400560813481000e00807c080033502e6c8808008000e505282883fc08009d9c1831081b00800a93078310803c12dc7800dc0800ac1625f80805c021c080028098cd4b000018801e08030ef00225c803808004551b4a2c801c080123700393c800623923800a40805a0d00074080340822a2f001158800c0800c91016a4080020bbd16f000004801e9b9f80005a08021950334ac8082082887d0001f8804204e1ec00502a85dc0052,
  0x8c244003e080b0cb00b170800c08d862900003880b4b29610000410efa8024808d78802b008021b3006c48809808087dd000878807e2f82ac00deaa2a3000f0039e9001560463dc002a081ad310000d080100801e6d00753080441a7038000a080014b08002dd00ce65000601be5800320303dc005e080181d0029e880740409600004080061728c908800c7fb0c00066087c4db00006c80120caad000129b0904006602e4a0001801fbf000140802b310062d8807c080047f353610805a091a7a900002480cca87fec004e0362b8019408002dd08a880803a0329ac009e038090005828ed200324556908002408014b70480f080141faee8004c0800557108d508080080510d004450828008005c900b55080020803f8b00952c80361890e000600805f7b00206080040801b590063a8806008003a1192798806c080059308007450030010038,
  0xad994000140801c99000988801605c04c00c00a2a83700000c80e00800d7902e72480820800049080015118c169000c49791000fc08072170073f881b60800c9d026a0c831408348e90003ec802e08080f5011da8800613f8e4002c081505f0028ac80240804ac300260c803001e544006a0800cb30041e8803844b178004811571800102c2668001a09b5c4001e0800683005a6880404cccf80078080007f056f588158786e98014a27e34400c0055a9c014a0801a21074290803a08000c1080016101509d002408052eb004cd4805408038d504cb24807a08005cf3a5928815410000251deb908090080edc50007508020020ad0001c2944f8007e080008901bd448054084db3f0000fc807401a29c00280816bcd001d048044029804000a0805beb005b20803c0800397013668801a01d2ac008201d370000c0800c2f005f28804408005950fadb080100844d1f000150800e04505c0034,
  0x80013777763c807e08003b900a02080a4080bce1007598805e66353400142dddd404540805e3900083481760b9920010c0c9d0801820208c4000408003a104d8d4801208006a3d5dba8802cabbb00001221fe540024c53534000a742680000e0802f83000554803c7ffdcc0030080055100303480820833dc700007880ea0800b4700213c80302114c4001e080071f30790880601a9928002c01d500002a12bc6c009c0800a8501555481ea0800841001c20814c0800cf1411548841808006d9009768800e5d4eac00420800d030012e8801c01bc00005c11a1e8003a08048310442d48050081b49d000304805a08010b1008c80800c01a428004e08006a30317e4804c7a697c00420393f0001e045d440020080387d0119bc8114ba3dc40010080061702afcc801e0ae3f0001408333890000988064165b40015802b3d000e8,
  0x3d384007608391d50004f8802608011271ff694806c08000591bbe64805405173c001c0800f0d0042cc806c0804ce1002cdc809c08006df01038c80c608047bf0223c8836e080033d00588480460800bfb008bb08068121660001c080136d3ecef8802a080504501ab14801a0802a89002620803c0ffc5800040539a0000e1d94dc0082080438d002f4080420828b0d00095480084ea7ec001e080085d3e2910800608483ad00010c800601f4d80108049f880048080016f0752d8802208029d705a5c48032080721900a8d080760ed32402180800e6b0016348478080061181c9cc802a080032928e030809c080008b40dd78803203244c00660fbeb80138047378000acc843c00260bea68002801a9b8003e040e64000408001c101e93c800c5a9dbc005c032a340042350fb00024080092f7d9918802e080002b1e657c801e08003770415508036a4e7940054,
  0xc44130000208000c7080029504fc3d00881aa66c000e080c2d5007dc080040800b51010c08803608001a5025974802a0804d6b004638807e9a086c002c0297f4007e18e81800580807b55000648801a043e4c000a080122b083fd080121cd0ac00920826c27000368800418b3a000500814b39002740812c0f9e38014210f26c00f6080092b0070f88120b3950800cc0804dcf0003608294268ea8025e08150fd0008c48050089118900001c803c08020b9002bc4801008a19b3000024800e0801d7b008008805e08011470171b4805c77ca64004c08002cf010a048008038dbc0048932eac002208046d30005888008080031d042908805a080ae6700494c8076087bb8000205377400600f49b4003c5ac5ec00060800b11075e00807e0804fbb00779c805408613400240745040298080048b679a648008080a295000674809c080044313ddc4806a0804fcf0063788032,
  0xd3f8540006080006b0319e0801419f14800600807d7700f02880349d6a100030080156b000c30803608018a700132c803044e4dc01ce081f2fb0000d885a08f5b7800925c4acc006c08061cd0170a4806430ce34000e4a29d80016081503500015c800605e650000801bce000047c042800020800b6f00199c801c080115f0caa4c80260800161415370808404aea80030081d201000988801c027450006e08008231cf5f4804608000835228b880f60815eb3000174801a0806155001d38810607fcbc00140800c070569fc80162d03a8006e64fc24004e0954100700082021b0001b08030bab25000260638440016080001f1b9dc8805a080106901abec800cc0bd0c000807c1240006080576d0067d08054080d655007528806c5537f0000a69ad34002609628ef000010802208051a1000354800c01f7c4000e029b280004,
  0x800c5f07baf8802c81d7f00018080061f0076a0803c080102b1002b8801c0800a998f949080f80800067080013914e901007e33eefc004e3aefc8004608bed41000024805608004691f86b0810813dde000640800dd30043c880380800b3f03e168800408002397462e080060787a4007208038350048908008080007f0800089036561002a08000c704e844800619ee8000100802d61039060809208dce77000014802808004bd0380f4803e08000b308003f10256d100e4080025105e8f881020809949001a0c80060800d2b11f27880600800bc3221ac88058080009508002870447a9004a03051400a208013490010d083000808b0d0092b0804208046df0092fc8064083c1b1000444802c08001eb011f9c808a08036ad000e388072078134003a6693c0001a08457af00007c8088025e84000801bff400de080092500385080180804fd9010300802a05961400e4089bf51000034800c080079d8b5574800a080dd530048a8804e080ba070001bc803c1a9ff4003c,
  0x80259704f4f080280802a6d00e4608084373728000c080015137950080381929d0005444dc08008e0801ddb000cb4806008000c507e2ac802601a240004c080045d3a6578800e4c996c0034037dac00900802681005754814a080020901c770837e085df970001d481a433270c0006063ae0009c689fe8001426df40001e05f654002a080138b06bfb0801e417194003a46e60000c20802077001f34806a256f9800080802173002ba880466b05a400d4080114702a56c801203ca40006608004e1017584800a2909a0005008001f308f5c0808a0800503052f34808e0cb250003c080b08d002f58826408015f701647080120341ac0020080521501501c801c022c2c00020802ed300b690803a08022e501de5c8002106798003c0802beb096040800603463c0016081f0d500052880122838e4006e0855d3f0000b880640800293010bc0854c,
  0x80004fc233488034080c8e30001208062081042100550c805a08038330194c880c0080025f0b991882e2056efc022c08001250fee8c80140800409080055700d1cd002a08039bb000550803a080063d385764813a08017b3002fc8813e021bec000a08c38e1000078801408004bdbd5fb080220803c6500f2ac800651342000540800b1b05623880b40800529039ab080540800191104bc8803e08001754591c4800a08000b5080016f0a7c89002027c9e8000c08014bd033440805e08020fb0053048006080983b0049f880445e1990008e08001f302d93c802408001990256d4801e0801d89028050813808004cd068ee0803e3621d4005a08005bf009c5082d401dfb8039e054aac0010081a02f000744808c314354007208335e3000250800a080387105da748018081077700015c804808001e7080040900c68500260803d0d018af080a21d45fc004e080242900c190807808007f70037408054081772b0001d8807e0803143018b0c80280365f4001a022d780054,
  0x2bfe0400341c18140086080dd69006370805a2692ac005e080faab000900806c7ec1380050037a7800b408000350a40608040c6d6e00030d7a0c00048086a2dd0000308056088f54007c08002c5095c94804e736a1000200809941000670802e042c0c00480833b4100006c8012318c6000360801d4b00339c803867a00c00300801aab000934800a0800a5705595080420800a630a929c8026080033d01690081b408006cd3943f8832408037030039f081aa1a3d5400d2080035b0bf59881fe1b225c003e01e32000340818fdf000318801a08035dd00070480a608006f782fe18806e0803d7900200c802208023ad012648800e0801471004e14800c0800e3b57754480760805c750047588014020a1000422f16dc00040572ac00020804e53000b008006080008b1504dc802208034f1007110807406bc380058080033d4eefb8805411b0b00008487420000c,
  0x7ee42800040344a0007808000e3080019105f071000c08022250008588072123e0400020817161000230803a080adf3000c0c8048080b05100029481940801693000d4c816c18678c002a210b8800080802a1d07f718806a080035f0f3fcc80320a1bf000540800af3046cb8809a23d654005645138800ca7a5f440356080129707737880460801a3f020124802405a21c00441e0844001e460930004608002697f4724803c08009711526f4802a08579cd000168802a07f95c001a2e21d00036080300d004034802e0801087000eb8801a0801ac9001ae48010082a31d0005dc80e0582584005410609c00a6080006b0800095117b410240080008b0972c081200a3b00002c19a8d8000ca152d00030081136b000590806401e85800bcc0e63000160801ab9008c34853c08201c00240800c110023cc8018b95eac000a080035f05bec080600800bf50a2c00800e,
  0x645840020080022d06c49482ac02635c04ce0802e25002920801204540400b20fcdc800a8080009715d008801408000e901366080704ba500005c0800e4b40358880280948d8008408a00ab000030802694e31c000c08016750023748046080085924c6008030080028156a660800c0bff28001a08014cb025b34802a060b000006080069d20221c802a080013300e4208022081a1010000e48006080017f00de308036080194900138c8042087960002a049b6c004808021e909141c80740806c7d00085c800a08000a70800185031381009e2ac4940052081c20b0014a0801e0800df304482c80a2080007f0316e080480800061080006d02e05100260800be9003f7480b203516000200804adb0003a0820e084cd5f00014480fe082ef330005a881b6080049d1ce0bc808e0800611012f008080215c00005a0824f7f0000dc805aade37800940800a670d04108054082e9b5000378805a0200ac0038080051501243c801e,
  0x23cf8c0024082156f000074804008ef2c001a0802e03010ac0802401a218007c668100003c524f88004202dfcc0008082fa4100004c8132080e6e300397080fa0472ec003ea3a7a0000c7aedf800c408001cf00b880809c03613800a85faaf8001a10e614001e080008308002570571d9000a080edbb00465c804871fcdc002c11c1c4000a12b388008c073a2000580800c0b0a6350803208003cb04265c8006081208b0014c0803c08018d100144885040801cb7032e4080d2081ac150000bc8016056df0001e2b530c002440ba14005c089d165000094805208079930002708062080b46500022c8012054448000c33a03000700912ccd000030801a0941467000014800a177438005a19e114001e082cf800440801c811117d080c408006550024488018b3d5e8003c080758b00bc40804208058b500fda4800608328d50000f0804e,
  0x8246480006086d9630000948024081799500205c8058089604002a08020270435c0801204c62c00f2514a9800045aa8f0003834cb400006a1df4c0004add954004208011d1000ca8805a04c3ec002c08020ab0081648022038898003818de98014810000c502aa6884d0088aa800040803e57001410803c16d56800423afa6400cc08005c90f1344802a08073e5002e68803c26c910001e080016105feec80440879d9b00016c808e0800d0f001d10819e4f4d3c0014080028709aba48028127fd400500800d855f629c80420801f7b045538804e08016f7000de48048084e1430001cc801e0800ab53b3ad08052080047f01af1c8008081ae9900017c803c30a084001e081723d0020088004038940003808003fd24f6d0803008001390242f08024524d280058080630d007db8805009d6d8012a0812faf0038f483180803b89007884805c9bcaa40030,
  0x2190000da0802d65053df480a0091d34004a0800151032eb88162179fec00ba080795d002140805e0822a050002dc80180800bb9260e14802008091c9001e1c801003b13c003c01a52c00360fac5000189cc7200066081c7fb0004ec8012084f93f0001b080180800dff3075c08224136bb800b2080bd8f000abc81fa08f720023e08895af000054803608102590006d88014080026900cbf0808a14f88400b8080029300eb2c806008006fd37f08c803608004812035208026080019108001cf02389d00420806c65000250802818fcc000aa2c35b40046b3c16000ec04ea2800109cac98003e18a544000c08253670000f480040271bc0006d142400078080019101d730808a5d11340140028b6404f20229580258080d63100026880044e702000300801517019140801803de90000604c5cc0078196e3c00360800b11012ca88008,
  0x5b60bc003208002d7020f8080220802d4904274480ea08025cf0006788050080082300b528806a0be5e40206536318020808003d10689b8818e85550c0292759738000603eba4001208162230001f8800c041430006e78643400220807d33008910803819d6c0007e0802add00c27480460805cc3018fd88050bb8208004e0600ec000a3fbd48001a08006fd13ce4c8028080c2e30010ec800e0e08b8008e08000b3034cec802c0800e2f016114801e03ea28004608234190003248086170800018c1000029348b48836c0802dc5006590811a5789d400280801a89003bdc8042100002b6612188006080102500405c801e1694400042027f9c002a08011e7198918801e080055792c70c802404afdc002a15d470029643481c006608004d537dd3880104a3f5800020825e730001c4804235e8100048145820001c61cba80054,
  0x800bb70623cc807015c4a4044c4cf00c00100800b89004eb480140803259000a3480247cb0bc00280f306c001a245b30004e08042530093ac802e09556800540805471003330805a054edc0068044044003a08000c518cd38801209178bd0000248018080094f0223a480560815aab0006f880bed23f9c014c080120d0030d4806c03196c000407f524002649e788002829d2b800547898a0002c0801367000d88840240ec04002e0800b6f0076988008080927500ce38800a040f2c010a0801c8d0058d0800608184e700017c802208001cf2aff60801e080103f07b3b480060800337009858806c08001bb080022d0b7001000c23cc880062936f040142080095f021a20802008001fd8988e082040f2f18000c080003b080010d3f6741000c3412a80070322e48001e0d802400ba089502300007880320802a8b0bb0e4800408001cd01fb24801808016450a1db4800c,
  0x113d440018081395d000134801e0aa45800100800dcd032268800c060180001202d6fc00060825ea3000090803894462000360597ac001e777628003a05145c006608000a7080015d03a7e904b60806ebd000fb4805a9c71880012124efc0038054c6400780803983007b6480220804f810010b080360821fe900078c803818ec9c000c1ad9340012c622b800542078b000240806ca9013bf8800653b34c00e40803b03005c0c81b0086add70000348132356bf000dc08010bb00232880a227b48400140803fd3015704802a0b3d9af000008800609545c005e0800b9b0d1eb08026c33f14001e08013eb008938801608003b3026ff4800e172760002e1fffec01a0080283103cd84814a0810cd3000f50803c022fd800a01889b800bc086715f00010080280750f000060cd3bc00242f3d0c0018080bf71002f4c8038,
  0x802f83005a0c802a0b1e40032a01f98c0398041dd40072b5460800180801e710055a8801e080093500af1c80360800335008300804608036cd010ee4800803c17c0070029cf400080aa2e4002a080037738a3a080a80801f1b00299080301f00d0002278e97c001a08883e50001488004080006b08002950911d1002a080230301aed4803c212acc000e40a338000a081d4d100135c80500800fd9012e8c808e080010f024888803e212234001611b35000367632cc002008114dd003ee4804806ddec000a0801ca50027c0805c081ee9500117880121d4f44001c02045400080bb40c0034080020b42f39c80e40807dbd01833c801408015bb03e26c80480803b7101336c80220803a870340b081fa08001bb02303c81ea08088370043088086084a3d10002148028080467b000a74806808042dd00424c8054080a35100151481020800ae57922f0802238f0c4036662a240000e,
  0x20db3000a602a444001808832c00080c48c400180800af35d187c811e0898c800080800e2f6d0b5880064ab804003c6411dc003a5b6c50001a080103f001024803478812400126601b00014580cb8008848e8c800440800607006cb080580800445116160800c0915d8012808201fd000188802a081a737000fdc8148,
]

theorem S0 : RSFrame.seg 52065297000000 52065297996812 0x410400000110500114000114100000414410014411145105051451510455414454514455555045555554551550414514554114544510554411514511514511555551555415155555554555514555555555551455555554555555455555555555555555555554515555555555555555555555515555555555555555514555555555555555555555555555555555555555555555555455555555555555555555555555555555515555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065296991808 0x0 D0 8057 = true := by decide +kernel

theorem F : RSFrame.finOK 52065297000000 52065298000000 52065297996812 0x410400000110500114000114100000414410014411145105051451510455414454514455555045555554551550414514554114544510554411514511514511555551555415155555554555514555555555551455555554555555455555555555555555555554515555555555555555555555515555555555555555514555555555555555555555555555555555555555555555555455555555555555555555555555555555515555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065297 * 1000000 ≤ n → n < 52065298 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065297000000 52065296991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065297 <= b) (hhi : b < 52065298) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065297 52065298 RSData.cov b hb hlo hhi
