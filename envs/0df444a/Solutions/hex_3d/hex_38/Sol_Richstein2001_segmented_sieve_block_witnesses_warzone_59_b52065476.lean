-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065476
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:12:40.022296+00:00
-- url     : https://prove2.me/submissions/1fff4fe5-db2a-430b-9173-954dddf5e4a3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065476. Every even n in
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
  0x80035f00e610801e080c9890009cc80240d38e4000e08002834302508004080038b0682c880200802a55087f0880120802ab900133480ca08e881d00003080420803d9701cee480360801087002c40806040e480005c0249e80070080006d080024b04dec9009e080cedd00032c8006080051108b96080160800b5d03c654808a080019108002ef060421005c080dc310002088040034f3800d80816ab10002588386080040f017c6c83b28a7038006e2d93340024080819b0160b4801e08002a5263cd8801206a0e40010080632f00192c803e080058f5e9e588030080b8b7002ae880a008b0327000048805c08072c7000910805a080d1d7005dd4802203d30800360800851129d5c8050081ee57000f5c805a081aeab0000e880522fc6dc000c01d064002a2173c80006646be4000808047c300b42c801e080008b0b23308004685db80044080118d0019a0800c08008ef0b59a8800a1249bc00420800a75009810807808000a3080010706b4c11624,
  0x20fb5c00122989e0007aa7df8c0076080017facfec0800e06718c00d2080743f00128080de080028d418e64803003d9e4002e303a98004a0804681004ab480300989a690000148004080010f014664803c721a0400a82ab814014c0810429000854805e0800c2f001c50821833b2c003c00800f0b0be840801c080668b00031880a20802203042fb48062080013320e000801c4d23f8001e08008db0077c4806e71c870001c09d63800025caae400042fa0fc000608002d7079fe0801408000ef080013914d81900a8080098902f608809a0807489000fe4811608035d5002cd880843d2f800102080162501929480480a30b4001008eb487000024800c057774000c1559340030081a6bf00021c809608000b505aa5080e6124bd40334080112d11d5dc839808013ff002954801cb000c4001408021f50bde3c800a7420f8002c110ba0000a01f434007e,
  0x8011832e1b98806e080812f013c048048082ed530003dc80b203e8c801400dd15800780a4c180040065598004a082b60f000b14807208005db015740800c237f38001c08001a31d9f10807a01bf04003a08000ad038208804e08009ef00209481ce08414a9000090817c83901802e6084e1b70003b481d60804973011660803c0804091005318801e0dd564003a0800f6b0236588012266b140002080b5e700a3d0800a0804ec10114248056080c98f0002b08018087ca000640803e0500055880420801337014cac80020800107013d3081b608013870033ac8034be02e40044086898d0001b48016080071f06880880540802e930004e0805491a3b801ce17ac3c014001e35c0160162954023c13a534007c08008410021e48072774078001e080032900e79c800c0bf55c001a08029a10067c0803a08000b35d9fcc80060835ff50000c0804a46b37c00060802c9f034be0802e,
  0x805b190097a4811a0800209080024b015601004e08024d71192d4802c0231dc0012028b080030080903b0001b8803408020a10a18e0802015e3e00022080260b01c73480b00d7aec009c01d95c0058b3334c004a0800e750802c0802408c88800ae093dfc001c088e6fd00003c8066080031d1029d8806c0803bc3010a40835c7154a800120321bc0064188f4c00b608254930009b0828e8eed1c000a0802d1d092a00805405b4b800fc082fb810001e080260811435000ae480220803d73023a908002d1f6440046cd38c0001801d850016e080070900dc5c80320802ac50035308004b7e62800060814167000504801808109670042b48038080007f080021d025a150120195ebc012cc6372401b00804ed703c4e4811808003131a21ac800608915ad00007880a80800ad90017b880364daa1400383193c401e60801541004a50800408002390d4bf8807e0382bc00ba,
  0x8200950003d4809a64d10000a8080083f00b67080140805bc900155880301d8be800660811fd10000ec8048056f740076083975500006080300801b731b738080260801f99091034807204e49000d8077de0005437cfe8053208009070078548084052554004a08017bf0a6288811a08022f700fdfc803408003591c1f64803c09f474001a030130000c052eb80028080021d715728800208025b10c5e8480ba549a3001ae3c6ec400920a62100022080128f098034801ec4b4b00020270dd0003a08253d5000a4480241475dc002c1be3b4001e080353b05d740802a5dec2400160d7340001408005ab44d088800a024084008a0629d000200802bcd006e90801c08010e70035e880325bf69401a808010510644dc8434093c7400047a111400080804e1900131c801e08010fd003e78800601fef400d208025e10012c88052,
  0x800427044200803405e2480042055314002c0806ceb01501c802e0800599195c6080140801c130d2b78801e08281330008b4819e06d340078a31aa0c002608182830015e0807602e56c00380880a9100005c803c08002ab5678fc801019cddc00148ab89400480870d4005808017f509b154801808006cd00b2ec8018b80e24000208580090000a08048080101f000dd08088080021d0330008048080110b0b17b0800c08000fb121e18801a08033250276c480224247a0002a080f2bd00015c80060800833071e80806835503000a608007796a94c480801e36d4000c08005bf03857c805823441400f2080132700b7e8829426e67000f40801433031b48827c0800f0d013fb080aea25934001219cef000240803b9b02b0688060080025108004a900d6c9016e04e714002008001c9080050b00ce3d000608053fb01df0080100801f9d0068a080080802ee70098f0800603feec0010080021d04ca348038,
  0x8002f9a7ef2c808c081ce9700049c8046178068000e0801faf022d2c801003a32c003e08010e70651b0802a084995b0003ec807208000e50851f8801e2dc3ac015a08048e501c668823036e1580370080413f000be880e44e81000014080e537000c38804c09b7c000240354d800e408036f70056108038051140007053b560000803607000400421b000140800d8d0056c880780800b8d0020d8804e030dcc001201aa98003c02ae00004824293000481539a000160800e2f001df4800e08042e304793880400800ddb00b2c880121bd3d4000e0edec8017a0810edd0021bc831808026b30005d484320fc0700036025714004808000a3018bd4802e080d405001338803e0ee204000a0800e9b06d0c8802a027f3c002471181c003cd37ebc00180800f250033848030063534000c01bdbc003005a7ec0026,
  0x3282000501ecd00001c082c359000858801a0801021217e9484ec0802dc50091ac82f20478080072055044003008016f7003264801408064f1016fe4806c25bf4400222dae30001408059e900414880240800b6f0138e0800608000dfaf187c80040213e4007e08005150b01f080560803e77044ffc8066680ed800943bc130005a080075101118480c008005b30216b4801e08008f50042c0804202e53c002a6b44c801620895117000024805001ec14006c08006d902927c8082084de790000a880500df9e8004c11b8f0001a0800281009b6c86e4081cc330000c4800c07a2c4001c4ff92c0024082f59f00045c800e0806e15000ec08024082a673000268804608012b9001ddc80740b58ec001e01e1b80028077cb8005a08017e9001fa4800e090b480018080026500d8088042080092b00697480a8164f9c001201e28000760800949001ac48084,
  0x800bf5002e6880a40334900010258ff00018080028d052860801e08011c300528c8060080003d1cb114802a0803517004d70805a08032b3037764802008005f373c73c800a08031b100067880060802f09042b9480843ce6c40084080019900d5548014080296f008b6c80468b3de8001a08005d16244cc80223b64c0007808000b30881708026c1a9fc006a1c34d0001808008a5002a00841008002d70189e0832808002f512129080f80259a0002e0805e27001b3c800646da480098080464300f3f8802808024050d49e8806c080016719bea08020448060002a0853eaf0000948082c360d8006e029efc001e5830d000040ab588005408004cf017b8080420801a2d021ef4804a0ec188000608001af08008bf00aed5002408167110002fc8004083d0b500024c801a0800fa3003668801c1ebe20003e51fc74003a0800b03009d50801404dba8009404c0e001025856e400de,
  0x46cec002427d794004403cf7c004e0822d09000fc8800408012710436e0802c08002d700bde8801e080375d00fa7c8042080057700bcc882f2086c3230001ec81b003701400f218f0e0002a0800251211264804c0855b3700003c806808255e30001ac804c080035f00657c81f20800fe92bb0a8800209419c008eb85eb8001e11bb8400b00800a8b43d8b4805457985c0058081f6eb000294805c06148c001608a810001a0800469065194803408079af0041ac801e08001a519f5d8800c08016db076e00802c08d342f0000388042080443f004c8481842f904c0014094dfc025e4026c8009c080004f09340082d60800ad9186f1482a008003b33de46c8012080177b251ed0800408003f502191880bac1ebac0012080033d04c4d080060edce4009c083a54000207b5c80048080062f038bb8802808000e503f1f880500812c53000178802e5544840012145c680048,
  0x71af8401040bb63400a8083ca510003bc8192081732d000550813e0b854ab000004802408008e101c4d4805834b57c001e9755a0001a080009501a9248054abca7c00880805a1f012b04801e08012310a0458800c08046090005a0802a0c1ecc006c080028d00b70c801806675c00420802b2709c900802c08000670800125102f59005808085d3008bf880262479e40208080009508000b302450500f208299c90001e881d4069d7002320802c0908b44c81b608005c907b8408026238cc4004c083e3210001d480a4b1f424001e2b8578004602ff4c006e7b1430000c08019ed0725d8806c0803fcd00068081000800b3f00c780803c2c0d4800061182e4000e08d7bf7000020801c08000fb2b453880380800463003658801e080061f0c4204800c01d9d4001608002650ab1c880b097067800e808000c5080052902afa900e436cfc001e2080575f0060f4803c634bec004e085af83000038800a,
  0xb00b7800a829ccc8001c0804945000c9080180f3c6000600804b0b0008a0803e08003fd131744817a0dd150002408643800046b4420000e08004e124a87c8010a1e8b4000ec67c180016080017bc67e54803c03f8dc000e28c298002210fee40008030fac00ee0802735031428800c08010bb00168080660800b930f6384800c4d502c00e408175490001d4819810000132b0df4823c0830d3f0003c482e0080319f01ee3481be080975d0003b0804202400400040a3d1c00ea080587b00369080540801615000a98802408026f5027360802c0800e5d0100a88010080c34f0012d880325a0674002417017c002408057b5013ed480120800b23032210800c080205101f018806c08010870024a0800c0806c590009888078080327704ca6880225a0b9401205c834400326e75f0006408000e944e218801a0602440082102d5000ce08002dd01297c82a4,
  0x12a1e0003c0800097067988801c080004908b5908056081f541000f2c80280c90b4000c0802ba306569480d214e128001e08002c50241bc81b208022f701130880404ae158000e080bb430069d48012080253d07b1d880040812ae7000810803608014cb18003c80ba08017e9000b1080e408017e103c82885e4080276d020120800c0b4f38002818dfc8002602d88400220893a3900004880b00801a87016918809a08042d300093c8036ac54c8004a0e53ac002e0801f1b06d758802c1e1ca0005a049a4400300817e5b000104804e080136d059050806a0af644008a023478006012178800240801229000cc0802c126a58000c0817371002170801602a45c00e60807385000698807e04ef8c0004080a91b004f14803c08043570387cc800c080085f015dd4825804479c001a083f71b0000a0814806fc90003e01d204033cb0231c011e08000a7080049d01c5610044,
  0xb698d000960e0b0c004c08341db000114804219426800540811baf000d80803608023511144d48036080015100d06880120801a7d0112ec804833dd6400c00b193c00aa090439f0000208024080013d0a51b883e808055510034f880900800a3d002628812290256c0028080006108003f5031675002c037ef40052080143b2442a88044080e9950006108040055a70002002c5d002520245bc006608001eb00afa0803418817800b406303000020802acd001fb4805807ba8c003208000a308000c71c6e090088080059529bfc8801e0d1ba4002c080098524bbf4801008005db0089ac819a0ed6400264080142f1d52b880524fdb2c002a0405000012080048b01a58c8006177b70014449bca800ec080151101ded0831008009d9005b50807a080015b1c7c14800a3c66d80056376cfc005a2e0bf8003a08001fd01b9b480066e64a8001852990800ec,
  0x8092cb0019e4800a0800aab5d2238803c08017b901dca0806c080052f043e18800c88ce90001206e514006c08000e50800101038d0d03c0080018d080047f017c9500ea1812600056080129709aacc80400867240002080ca390005b0804608005031a309481088488440312105c30001a080296900637480be0800241008e80809008498bb000060800e027f0400160f8ef8000e3be39400182488c4005a1677080042080468d000b5c801c08001010243e4804410aa2c003c08050c00cc0c8e4df000004803608024790010588004080003507c9b0802603d0cc007208067c100322080240827b11000b1882a657aacc0406080040f016980801a0cf95c001e031a90002808002e7027840808c4ff3d800a62000005dc20ccc1040804679001f54802a03a90000160fd92c0018d780a400d40822f2500049c807808ddf3300001480180800a9704a674802e080010f0c73808008,
  0x8a6c0008a236cdc0006045c60001e025b3c001e10b348003e29c714004e080050901ebf0806605242c005414b564018a08007eb79195880063ba294003008007ed00b10c81980805219007fbc84265935e0008c08271750006e880248a2e40000c08003770da9a881902e3038000e0823e8b0004dc8004083956300039c80180829d350001ec803874a124001e08b0989000058801608000653f7f14801408037610128cc805408d00c700003480e2a04e980036080022d0315e48072179b680050080dcb70003888078118e6800780215780028059a7800060801f0100dfec807e080258d0376e080360907b9f000054814008035c300212c822e080134f001f28804c0803d97017dc0806e0800a99c5a8ec81fe08036f70014f882460800dff043d8c800409558c000653f3b8002a080327700c7bc8014146134004e08002e7094ed08084452b18001e,
  0x800257012c0480120800067080014b064899002a080738100299c8046080020b1b991880020801a51000b3c801208104990004f0800601f99400100804e170016d48152080011b022ae08576080a2bb0084bc80ae0800ad938d608801e081ca71000fd48064080015102634c80120803611014490806008046330007b0800e0800bc31e943c80460800ac1006bb880422529e4004808007139d8b7c808c08131c5003dcc80821024080050080027701cc78803a0440c40042493f80002c01c4980042084345700005c800a0dad3000680800a7502a340803c081ff800160800c5f0bd18c8180183c6c008a0a4058021e50bf4c0396141e60015c0800af1450088800a22d01c00020774d00028080012523c880804e080091d36eb74805008cd8cb00006480de083813d000188801014ede80078020d1800180800a9904bcd880420800a3d0085bc801a080094f033fb0800628c15c000c1aa3940016,
  0x80011b080085100cf49002013731800540806ca100bcf080840816e170002a880046acaa0006e0800139322ff480222e1dc0002a08e304d00003c806c8566d4000e082723f00027880246e369000104e9ed000140297380006054614001244d72800660801a89001694802a0ae80a3000008803404b39000380800aed026d4080220805999000aec80b0080195106971c80300806dcf0054bc852c08001bb080024b0417b5003c0804c0103c98483b44f72d400140800d790519dc80300801ab90021a4801e080061f00e8c08006bab89c007e08000b5025828800c0279e0001005880000200800853004240804008002ef0072c080060da3f4000276f2b0001c0a7148000c2460600008024770005a08006b90063c4800a080013704b9d8819e0800043089d54806e080195b000bb08054080351701a3188016bb8564004a0ad3ac1000008801c55ee1000bc07532800de,
  0x20d280070080582b0036a8807808037f1000c1880240891123000090801a027cec01aa08017b901385880041c85a001160861ec048a0827d610004e0802408057130007f880e6080199300cb84800c0803979001dfc801c03ac8c000c0d5abc006c4b47f4001208018c100217881080803091081f78800c0805ae500084080060805f950006cc802c28d36c005409cdcc00240c6c04004e0800dff002590804603d4940030080007102ddd4800e0198f800240500000078ace3b000de0807ea700059c801c08005b34b873c805c5a95a400340808ba300b19c806e0bc120002e08024b50e79b480bc08001f708004c100956d00100800dcd007374826a01f0c8018e01a55403e804034400083beacc00062a56500022080085319875c80541ba674006e0800b8900632880522d8de4001e04b4680024080e683006720807808021f10b9550800c,
  0xccee64007036e3c40140080e8a5000394800608007b5008b8880b20814183000204804a0800e95022f408064080017b08003cb00d219000c6e3be000502a82c0001201f3540016634d70003608008c31bb094807408457430000ec84ce080013300e90080b80800c5f056790806eb7d3b400107980540014169894009c1a4604001246e53000a609fc27f00000c800e0836de10006f8800a0b3e4400ba4f0b60001808d1fd5000030802a080227305382c803e464a200148080ecc9000a508048080f155000600804e0941c400502d332c0064090dbc005cbace840012080003508002d70b69e100b2b229cc001a09e038004c0d0890020014d0d0011a1e4834006a0800c1105a34881860802fab04d4cc8174083acab000114803808004cd3459348024ad2c24000608021b30064f080040ed948001236125400441225dc005a,
  0x2929480006080006d1eea4c803008760af00010c801e081ead30005c08022bad1c4000204d038007608049ab00114c8066080012525a640800e18f9640066057058001e6b957c003c489d4c006c080130d003394801825a01400ac11c67c004a46c070002406513801080e4b68005a03e7bc00481b7d44013e0edd48001617055c05e409e8ac004264376000040801ca30024a880b40827101000210800e25a6b4000a080098f19cc808030036420006c04e7980036775d4c0020d9549c001c0c15cc000660be08000608040870003b480cc080136d005ff4802c37da94001062cf7c00140a663400067ba74800220802a2f00569480420381c000540801f9d0984a8802a88e8ac0018080156b248ea480780800805002a9c804e9bb2180024080103f254c40800e,
  0x80588d000d38800e08006fd2255e4802a083047f000068802210ba2c005c0800b3f005bf4800a08005ad381378809008021fb02a9a8801e080114717400c800e3ae6400016106cec00c6080501d002c58805c08000e3080023904f971009a080015b080024101932d01ca08000f105382882d056a988003c0800e27029ff0823808000b3044700801e04ad6c0030080018500a0a4809c09231c008608091f9007d20802e0a0746700000c81d00800503024c1480226f8760001406a6e8004201e58400660800137058598807c0a4bb000320801393024e7480040805b67021dbc803e08001752860b8802808000d308001eb0333d9000e080d20d0005ec804c080043f01a7fc801208001d3080039701e061001a1991cc024a280a28045608023a7003cb4806835176c01120d8d9801c21c45ec0096910d28001a0801b250022fc8018080326b001d548006624e7800061ac854001c0800ab58f18ac800c0ab054004a,
  0x22ac34000c08022210069b480140973b4f0000148046385338007208006833bfd0c8038080051502df14801808026810006ac805a080150b0019708004ab0b28004808d3b3b00007880d2080001f09c234801e0a8c78000e4bea14001208004bd0063c8803429fc100026257d1400a0481d94001208002f50d5fc080e603be0c004e0285e8002a08000a308000ef43dd35000c08031c7035b7c801c080098f1f21ec80020802ec303adb0804c05da08000c0d458000d2080637f0013ec80a80800d5500c474805c081141f00049c81ba257160003899265002580802e190009408492080af750003bc801808001c9b4662c803cb9a4540016080033b031338802cb785d000220801f39009bc4805c080ac2700269c8004081e865000084802a08005cf22b07880cc0829093000c00804e08033fd01047c8020d5c094000402b35c009c0807b1900054c8104031aa400dc080d06f002c048036,
  0x377a8006408003df0169e0802608001e7080094d00810500280800e5d053bbc816e0800d8d009a0880120500c400120c0120003e021dac00240be75c005e080317f00b0a080600dfe6000ae0800923075a8c80420802b330021008084048828008a0803f5901df94801401ace402b60800e572a3d5083e60800dbd02722c803a028530001e0800e750404dc802c08008271f963c80061558300006080397d0255c480248a866c00362c7b500064566208009e080049d985964806c0801675000b5481ea0800a85011d0080080803067001d908004083c4d90004c8803e38d3ac0028080c0d70069fc801a36cab800520d6224001e01ce78001a048a4c004c5a4284000e0807039001de0800a7b52a400c202bf18010008001e70974e88014080a3db000da0806a06ab3c003c0800a63015e3481280832f2f0001f4819c084324003e0800a2114d5b085fe,
  0x88992f000054800c030714003008007db8dc654800623a6c0003008084250003608012080059f586d1c80860803509000d90827608002dd01c7fc85c40800aab0b10bc80341e5b74001e388e7800b408001392526308020081370002208028210a9ee4804a08011690040a88010226698002a0d71cc0018bb33a4001a08012b3216c40802a53e2f4003a080002908001991f9849009e0802c0904c3cc80340b043c001e0825f6d000078806c08001150dd940800e0827b21000d9c804c080013301142480841975440002370900004e02ba0c004e0800d85021c88802e081c687000084812201ad6800107ca9e8007a16e24403660800d2b5547e88480134f08001e0801c090ea91c8006143200001eb0746c001c0ff57c001e080d5370002108018083cda9000060802a109c5c006e037e700004082c7c10000a8800611b524001208002bd0d50a88008,
  0x800d552721a8805a72b9c4002606b6680036083a9150001dc800c3e2b1c003a080001d08dd50800c0800c5f00aea88014080006513be508010654e100008642820002e182e74001405d91400240800551003fac802220109000060922f2700003c8008b6df7c0048080049d02004480720d4d80000a08031db00048c8026a3f2e0004e08000d301214c803a29ff70001a08436a90001348006080050b18eed0809608012df054664804e29cd28007e08015b500a72c85100800fd101b4548366080263f077ce080700838a190000c0800808000c1080015b109a5101181f9500002c0832999000688801c0800b471030508042083248b0001d4800c05ba7c0062575ed00010054b10006e0856e810001e4800a0801ac901da00806c8583180002af721c001e08092c50002188006080185500814c80120802e9d004208805e634a64001208001e70c0648806e53a19c001c,
  0x80031d05d9e48014080133701ed3480cc1171ac00641af94c00d243cd70015820a0e00010080038f0054c0801e080abd7008cc48012080033b0044a080140efe18001e0353bc01ce2837e0001011544006620404cc0006808db0000a2389bc000e0c94c000041ee5080050037148002e026814004405118400281b6bdc00b008004cf06f4e4807008017cb10fb6c80fc08008e900a7c480300806791000294804a080027708003d100a569006408008c30036f0801809b3400084081482b000f7880123c26dc002c3fba1c007802c5940012080011b03c20880666d2704000a9938e8005a042b4c000c4864d4001a0808fb3000898803a080015d08002e700a3150042032d30009008016ed04d5b0806e0205fc03168b9ed806e0080138124cd58800c4a2f900004080007f6868088056d2a58c000a,
  0x80a17d0001d0802e092e8c00189c720c003808072d9000ab4802a0803f3b03d640803c0803dab000458804804cd1800e207e39c0012080056579f890802a09b9c402a212d04800be080025701e54c825e01e78000a808000670231f0806e0715f4024637a708004605f1cc003e080037701b5c0803a6d53e400260800edb0214008010376b60005408175e5000408802008002bd0541788066612ff4001e08083e9001e10802408007b501d008800a0308dc00020800049080008308d1d10018080a83b00b1a0822675798c001a0804a6b003b6081f603990c017c04f8040010080161501595480680694ac007608000bf032460801e080003d0560f4807a08008bf001ab0845403e7d8002608008c3007cf4802408025d90007dc800a080149f0ca56080120802519000c9c80060ad490003e080030157ef54800a329a600084a297680038080bd670010288016,
  0x6ff60002a49497c00260800257bb1b408034065298004e08103db000114806e097e20002a06b77402ca080d4890002c882ce78132c00ba0800d3d198558813804a71801ec0800af10265e0803cc324a8001408000ef231b008010519720005608065fb0002cc806a080016140c8608066083ab770000fc80440803be300049c800c080051101e0748006080475d009b0880700800ab507b7c88018080fa0d0001c880060b96f400080804819008cd48084080035f020b34805e53aca8002605bd6c00062488a00016080078d01811480080838a4300007480d80811ddd0000f4814803b6c400120800dcd3a020081160a0ea4033608000ad4be678804806b3f8033a01a9ac02000808bfd00049c8004022794000e08000b508002a10c6f410004053aa8006001e1380020030598000a0a0bcc000212b5a0004208035bf03e8e480042c74740002,
  0x48f040036086cb030001d880880696d800560804d0f00036480b408016bd10d35c800408017e1001c1480665e16400012080116300c81c80540212ac001408029f300089c800c3a22fc00c409a5240194080130d01455480a02adefc00a4080017b03dd84807e0801391003b8081980691f0004203a09c004605874000660800cbb0e8d6480860800d4f012ba881200801b91172a98800a10221c001208009c7bcdf90802a23784c00440805761017714802802360400300816bcb000b94800c04b3fc00320801bd70431988070080071f00ad5880667137cc02720801979007f58812a08279e5000084800ea2f188001c080035900fe1080c224e2040148a2c6540296080a2310006b08064080033d015ac8818e0802a6b01748c804e080007f444df0804808000b3213f20800c331fd8001c080015d0800509019a710006080079f07fdac808408001df080028d00d41d00142b2014003a,
  0x8006d900cb58809608000e985158c8012080018d00b7d8803e2331f40058082eb790000548014081e39b00025c804605185802c4ce69400066082042900023480060833ae1000048808ca997b00066a3b394001e053f4801ec08010c100c770829ecfe9340044080046900e63c801c01bdec00d40e962400122c94c80070080015b17a04880868ab32c000611d5f0000a092e61700003c80080816e050026b4800a0320e8007e6189b400420800e571405c882e4d6367000480804a1d002ea0802826a450001a08147b300011c802407f414002208024f701e930802a080065308ae94802c0ae6ec003c080719501a8ac81660800e2f3e9820800208007f70237c4801c0809991001164801a0803e230004f080522a501c0126080008347c4c0824c02611800b00800e8f0372c88052080015d08002590116ad000808009a312bfe4801e1d4218002e0cae3c002c,
  0x80079f027e90807e0813b0b002cd4805408001370dcf4c800408051e301c1dc8038081cc8100016c802208049e102889082543179d801f842bf38000a080009d07b5c4800807bfac001c047d3c0042527988003c0275a0001404d5d8002e08128bf000834800c02c8d401d60f5f980322093e82100000c807808013ed00702c809c02727c001216fc0800960853399000114803208005c912c238802a0800313080050b00580d000408033d300c57c801a08025b107be088012035f5401aa0da830000608000ef0800137117a9d004808001bb22d69c80ee080a88f004c68808408ac0c900003080060801bd904394480180861e2300005480c60800029071e08807a1a1d2401c0080202704be4c80201edcac021c08025e100136c80420866a8100005880c05a57080226098274006cd55c7c0002080610f008a70800c044168002e0a14e400600803c85008874809208018d1001c488040,
  0x151fc80080080022308002ab022629003408da93b00003080120800139026a8480c60800ed1000f6080d23a8bac00b00e92340082be5498002c080cd3d0007c080285aa8f000d2082041100078c830e0801f51000730804808257d50000e080580802033000c30802c41cb2800460951a7d000024801208e78270000488012027aec005a0804e1d001ef0800e080151702285c80d208f618d00001080400ecfd0019208021b300abcc804a080619d003b4880720636ac004008004d50872c4813e08006fd097158816a080205f0033ec8042ad5420003c8dff0800600801d950019d8801c088a083000090801e67a04c0032105670002e081edf90008948138080a5cb00029480aeb0e608027e082cf090008cc80a0080f2770025ec8020080d117001994803608002b3500e40803c080061f082a08800a0804193006b4c801408002930086b48040029724000608000831d6d008018080009708000bf018cf1006208035710056a4804e,
  0x2162d00078081436900144080e6707864005e080061f0ac4888138080082300b5088026080263502a80c800c342fdc003a092e725000030805602ac9400fcd8b7ec00ca63e628030e0800fb30f118480060800bb73b6050835e0804633001dac806208020b1002ad0809a93d7ac0050601964003a97e0a800020cfd0c0006021ae80004081db0002c38d7d80004081f09d00009080120219e400963abd8000180800175019bf08038035a2000540a4cb81000008807c0805395000540801a0822da5000a7c802814e734000608008153a9530800e0806661023044801008070ab00e1b481ca080391d04a8a081fe55d224063613ca0800064661d400060800d0f0013608028080546b000e108012084ed870000fc804808011390b32a480181fadcc001e0800c89009990800649023c00185a36540032080329f007570810208001f300d8bc800a,
  0x7b3ac009608009fd481010805e080a421001df48074105514001e0ceb70002808002096f51008060080312d0008408074080364f018038807c08001394c90e0801808000a7080031d05e3b1001ed4a69c0024197e440218041b7c01b60800ae7003a3081621956d401c2080da150028b880e4080013d428600821027d8e0000c14cd28005e08003551f4934806008001c90627b4802a020e0800120805bfd0010a4804e01ad48002c15ba200016060624005a499200006002094000120bcbbc000c01d4840048274e9c00060800f2903ad8880140800737a0e340800405d5b8000c080d6c70002a080721f4cac00366d4fd000504b96b000760805c05003e9482120801091081e20820a080c031000274828608014331fb000802001c84000b808a388f00003080600800065129d50801e03177c0002235fd0000c0800b11c0cd188004,
  0xb25c800061948f4001608001f30098d0801e080001d080007f1ad90d003c54d74c0002080011501e1588024369df00060b2e37000246c801800220800fd34f203c80780800f7f369edc8014023a34005478f43400cc080b6a50038bc80e20800d21005148806e56c13400480b88bc001608001cf080069d01221101fa0805323007d0c801e4170400060080493d007780803608e2f5b00001c80340800d2b00fa148110080c3bf00037c80b20e611803480801d3f0336a881a61db174004208050ed000a18802a080011b1af5cc805a085ac00004080016f00e3e8803606c27c002408089b300a94480b412e25c0164086d8b90000648058855aec005408000e508dc24801418cc94002e09281f500001880380804165009398805e10305c0002927908008a0805fcf005bb48064080092500dc2c801874bf8c00128d5ce8003e25db94002408011812863fc803c,
  0xb961e4004a08005c900e7e88004080189d05a8a0803e763b9402460c5de800580802905064938803008dde3100004880743819a0002808008690c2c708024080010f132b5881a608d7adf00001c858c1b474c000631bdf8000c0805e2d000b40800e080d0bd000b6c803a08000d308001df0a2631005c0803457006898801208023ef08be8c80420800fd1000ef08034090768000c080c07d0009308006039f84003e080085d001ce8801c092550003c0537a80038080158f1ea8288010c83b380014087bd3d0000a08022019efc002c01fa7400a0080f2570035f4804a062bd0007608041cb000d5c805c4bfb24014808016cf004efc80b452b87c010808038d700192c8078080092b005b74860c04433400780804ecd034bb480020800515011218803608018350b8234802462056c00540800dcd020d7c803c08011c5016b14802a08014b136826080480805045015730804808001c1060e80806c,
  0x83470300018880280800b29075f788060080040716e288802602a10401c0080064d51075c80080804261001b04800608080ff00bd20807c03aba8000608064a300d20c801e08004552ccfa0803c080521502473880ba0802d0700e2a480f20800617008f308064080055102fe9882fa0e6a2400a80800e3b0050f4821017316c0098081ee1700022c80160801f99051c788074a785a0008271e044003e08007eb00eda0802e0800f4303f21c803e1b8ca80066081e60d00020c80065c2f70002e080139100849c8012080003b0712b08024080092f02af18800e080194503d06481320593d80132080132714cc8c80240925eaf000014805e08098cf001f80800e08016e1000d04804c080069d2fbc2c83bc1341c4017452216c00100803b7b0012e4803e04f5100058b86ce00036080011999756c8002081bda90006b080280d6c20001a5c4dc400640801d630032dc802c080059500b704803a080227f0a7898804e,
  0x8003ad05df94803a0800043542388802657cb9c002227fa68001a03b764002e08238e50000d8804a08041350004e4802a08a186d000050801808ea46d00002083f60800ed101622c80160f59880084081503d0000c0802a080006d08007ed02b6d502f6080efdb00310080fc08010c1030fc8802e0800c910b50a4803608052270009c08024080063d010d88804e03da34000cc7a5ec000c0801e4f0d2054806608011ef02f0a08024050118000c08037ab0162008012705d14002608002f504caf0800a0804db300309c805c0440d4006602d7d80088081b4a5001ed880fc1fa8b000260806a75000344802487223c0024054d1c00d00802a8900066c805ab3d2400048080013305a4b080140800595115af8801639585c014c85e4b404e00811abb0000f480e4080043f0322e4805a3a96e8007008003fb0327488006080042702d75c803e080022300cb2080a0080005302d5a0800c0800d4f027d388038,
  0x80189b25b31c801c32be3c0014a8a78c008420b32405200266340224080122902a71c81d20374b800920649fc001e080127900245880405244d8000c08027b302d4b0802a0801669009414802a0805a110002b880260801f1b016e14807608082070002d0805079a630001e034724000a080002b08000430b7c010026038e040024081762d0023ec8088080457f0008348068080138100914c8022080e2f30004c8800e0c8e0400120861f5b000028801c03b37000480201c000140800a6756afb88016080012508004eb00dd1d0062025058001808010f1003608827c080285b000a00843623799c03b004a24c001c0828f630002948012091698002408000c50134108042080045d7725548020082e7b700072480120883c41000118806c038ed00004080013901dfb88030080009513a3588014080005305e4c080220809a6100026480240802f0b00a104804808000ad08007f701e93d0026c7d3780066,
  0x831cab000240800807253000520801231453144804a080022300a49881240800151022dd08354380e6802b2091b0ab000024801a8b039000100806367003ab0805407ba08004a08189a1000cec805a2fcd200048080022d008d5080061eba2c0022080072707dd0080ae080d8230003cc803208001fd0077c0800408004c1007db8803269d9cc002435a01c001013a904013408002f51a1aac801c0800e2702d294806e080fccd000550806c08009f70596d882266e870405b80800ef900144c803c098c01700000c80320800053030280803c1ef0b80006a933f40078080b8c100158c80421342a8000408003b9255d8080420b4c9c00141c0b2c00121f01b000064447f400780820a3b0003dc8022080582701fa70804e04f2cc0012080f63700027080d408025e10488c880280802e9700214880140801cf300109080640800ce5007e188008080026b033b688060080f8b3000e08804e,
  0x802395001ea88024080005905c640800608006df0031448030080019104d1248042085533d000030809612045c05104fe774004a080048b7ce4f080100466b0000e1e5cec00bab0cec00004097454b000018808408002699730b080f0c5e5900026080078b00716c801e0802543064a688028069b2800200800511006ce88018b4acb8003007905800160801567000ad480560802d61012c5080523ffc54008c080004905ba9c815008000f10a514c80ba0baf80026a0807b190002cc82760801d5d0029c0817a08527ef0001548016080b1f100ba60810e08002b30b319c80321353a000640800d3d17a9d8800c01f8c0000e02bfe4000c08012af2cef34803408017e100122480120800cc70016808066080113900c87c802a080010709522080120a851c0042180000b905e08801e27b3c4002a08009071760888096b1cb640044080033d08003a100592d0064095018d00000c80d4080018d0f4d448022,
  0x1c3b000260803f3b007e0480187db26400c408012b90074f4807808005151f872c804e0800af3004440806e0820cdb00014c800c080015b0141a480a80ebae403120809a570001d8814408006fb05239082a0080115909bb90802808007eb86a9c080368beaa4005a03b760004a08000a704eae4800a0805e8b0051a880f6b4fef400120b5bd8000c0320100054080630d0019f8800c56e410000808006bb006f8080161d22fc002a083005b00090080126019a400c80801bef01043c805208031f70222d8805a4e3a5c003e2bd678001e39936400b276c4b80030080116f4daeb8801208021f1013d7c8066080116319b978800c087bf9b000030803c0dfff800660802eb1000eac8006680a60000c08053230004088002080af2700050c8064a5c21c008030f65c019808007bb0260fc8016594c60003e07601c0028080b1e50002ac808c08016b50d016c803a,
  0x1e08180010080006d5fb728807408017d5000c2080041d17680066082789b0000b480080800fb50022b480340800a57c1131c800c0803b89000dec80300800035054024803e080007f09d2e0801e29e26400280804b1f004e9c8014080f485000cac805208004a329bdb880360807a65004fd4801e08000b508001bb03cde100380576b000280822acf0004208092db865c00ea0800c5b655718802e0802a7300b43c801e08004091682d0803c08002e307e3d8801e0c3b040048065b2c007a01a998001c2a20a000060808ec700066c803808045bb0048ac808208004692125e08026080121d005fe481c00b2764008c783c14038808228c500033c804e265f50008c08003d706000880e2023544014c250d1400ee08009f504aa00800c08004b1075828802c6429d0003629d2d40052080001308000f125b4810030084ddbb000060805008008f9023380805a6ff1c400783d06240060081b5e700022c8166,
  0x80009d0a3ed08066cdf16c02100a8674029401e8d400dc081735f00012c80080801885000e4480161000011142968803c1000017bb03508048080026b1dd780808c080293f0015c8807e0801237006c4c803c723bcc00c439c57c001422b52401448f056c001608679000023453440028075e1c002409330f900000c80140802773006b7480643f43ec002a080137b002df080300800107033390800c080028d0080e8805a0815aeb00128480660804135054f18800601a1240096080509f00798080426e7054004e08002690064208084080555b0079f8803c0873259000060800e22956400162e7958000809c53a300000880161101840014081a0ff0000dc80b899fc540060080092fa3aebc8030080266f007944810e01b1c803c208001e711303c808240ce00002c08001eb00869880280800623016068800608bac4003e0806d610028d0809408006fba443188020,
  0x124a70015e08f0bc02680800af3004ca481d008027ef000c64801210706000520800443309ccc80720800a63003dc880c2023054004608069d300f4c8807e09b43c003e08016af1509508004109068000801ca78004c08142630004e0804a08054a9010514801c2bf50c000e086a4ab0000388010030f48002c06b540010806b0f0000a939f8401620805803006dc8802008002d7012ad880300704d8001208017e916790c801842f3a4002e08032b30243d881c278648c040a080a8a90044f0804008097cd000450800e1b161c002e080b6ed009f7880020c245c00660801cf906ce48806a068bbc018008000c5080028d02183500d208002e7004ef0802608003770103248012080092f003f40802a39072400120806ff7017ba880161fb60c003289ec480016023cdc00321430d800960800e7d04e7fc8136089af000483c60000038,
  0x801c8b024c788024213180000808386570000d0801e02b864001e57f9880010080a3e50002e880564bbedc002a087648d00012880060801b4101bdc4801e0827b29000070800c080017b080055d01074900543855700004080368b000b88806e08112e50004b48132080191b00abf8807c08000fb06e5b0801e0802267008094806e0800bcf05a8f88072102dfc021c4abd2c058e1826c000280800d817bebb0800612d464000c08004c74a613c80080808a350001cc804008002f5080074b0072fd0042340698000e115aec003c080398b02c53c8024083247100044c80520800f2512814880200d33e8000a054624003c0abffc0012080123700f55880dabd1fdc009a0800119143820807e080010f9b8674808a0823575000390802a08000e90199ec800eda5be0000642ea14007055f23c001218d530001808013c30040e080186a5f30004a2ee54400104f9ca40006,
  0x1e59fc009423ba340006080010f153e10800608073ab0002ac800e18318800a004bb88000208018fd0616fc837808000b56280dc8010080016f097b9c806c08046df00dfbc805c082e4fb0000bc804208045a3001040805e029a2400242de1b40002080a1110003f880300876ebb0000c880300b24f0d00000880340c8af0000c08ef1010000488048080092b6421f88008080e1cb0003b8806c032000000a0b6c4c041a417288020008001670132e8806c1d70e0001608882bf000024803001eb0400500a5eec005e04e67801fad2c38c0118084d8fd0000b48018080003508001015b5925001e64a868000e086d31900002c801849a2cc000c3045d400120801e1300826080c4031c0800180809355000ee880920801b2517bdcc802eafff3801b608000c7049adc844a508bd8014408001f7930de0802401b55800140800bb9020cb080540800a3d0018e880a0,
  0x80055d12c924803cb6ca9c001408009235a5ec4803c080652f0025948016080230b0037388006080092f0056ac801e0814ced0012f080500828bcd000070804248def401540804553000e1c8108080187f000b64803e0cb04801026cc46c00dc080133701b6548066080075517e35080680802275001280805801e750001408000890683988030080052fc602c8800c080033d0a6330800a089b6990000e4809e2017a00036080070907b1f480360800ffb0015f880a201a20c00040dfbb4007e0c3b40033c0800083080032901fcf901ee080550d00031c800a0ccb88001a5ccbfc00ca08000970f69f0804808012fd014d00800c0914859000018802603a8ec0052276eb8003812ca780022080235108685c80085302e400120800443003f7080540800335007268801c2d05100042056b5c00020801e3d03e3c880307e8e18027c08025f700301082b61a2cbc0092080042508005db006d41001e,
  0x8001b70126608032039f44002a0a4b881000008802e0806f6100cdbc80423596b8002c080012508002a50288510040076f500044080023b0087c8801c0815a57001a70802c081a9750000e8803c08182000100801b2f05e8c0805c0800f7f2ae5b883a00804b0d0072a8800e91a5cc00100808939000a4480f606cd20019408000c101b5988160081057300052881b82a9298005808173d700031880604e1608002c080051100c9808036080014b08001a30b4f450046080010f8e7c58801a04ed240022080041b08004bd00d771001a02e9f4003c080345500730c80b408000a305365c801e035540000a1d8a6400020800107028d48801808011a700401880a6570bac00a801d4b4001e0801d890031e080d4b0eac8007208006cd422fb480b2081ed63000150824e0800b9b108034804e4607f800a01a281803e6080684500130c806608003df08006c5003b61002a09193c003408002cf26e5cc80bc0c851a10000048058,
  0x8002f50207f48004ba08f4001e08006d9002688805408024bb02b92080060800a61005f3480380807f190019c4815c0414bc05340eb21400f602ad28009008006fd1c2748802e083b70500029480980829b190000bc804602b1a0000c080954b0006d880180802867006fa8804802f5f8004801e8880020080008b0aa198803c817d00000401ff38000c098ee000360803ffd00222c80680b770c00700ef8bc007808361c007212d65000060801f0d0b57ac80323b768000163168240032029a500042050e6c01060801639002b20800c08001df099828806c03ec10006c080add500028883242e17f001d6207e440174080091d0dbb5c82d0080094f03be94800a03ee980006087603d00003c800e080375d0004a080047212d800240881edb0000308026133b2c002e0801ad510b978802c08002e3070550801e08856cd00001c803a,
  0x80071f6051b4803c6e406c000608051e3001ff8805a4296e4000808079c90010dc808a1eb950010c83b9c801880800be10104c8807208016131415d4800404cf5c010a0802a97000ae88030153a2800166aae7400420804e850009d88066038d0c0122080428500a598815012a328002a4c183c00e40c99bc015608000c517dd60803a0452ac00480800277080058f00747d0036030c900024062fe80036084aad1000324847c080555b00c8a4800ace1e70003e5dcb84000a1423e000181e18f0005a153ec40032082132b00035880160803c71007a94804e0800aab9843f080922f413c00760809bb7000300812e080050b0069d480be0800115080019121307900560804031000794808a0801087003838815a08025cf00171c8072034290000e081538b003134801c0800025084ef4805a0802fcf007d28807a08055b7007a9c801211c0b0005e08047bf0006e48014,
  0x825543000168802c08000f108001f716f481001202ebc4012408020ff00168c80440801f4910aad481f008002e3027d2c8146041c200088100009d0b39708086085ab230001dc8004289284000608000a7080015d074d910030080058f0f3030801a081830b0000c4802a08002570fdd1880180214b800b808004550a2138810408ead1300002080c408006a3017898808c0803f0b00a04080e404d228028c08000b303d7a08050086832f0001c0800a1aebfc0006046aa000182180d0039208aa5400600800b1b00e08c803a0811cc50001c880261cea9400840a7144002a080328d0102d080060800a7ba375b480c00c8aa15000004802e024678002a5c5fbc001e0809e33000438800c0d64a00042080153700257481e29026f80226080215b015144826c080017b01fbbc800a304da0000e071884004688bd9800323027d40010047d9c003c080012501bf6c8080080d6c70014a48028,
  0x35fee8003a034a1c001e3fd3380030081890d00010880660a305c000e0800283080028d019c1100280878400056113ce4000413fa94000608004bd945480800c080326f002c5880260801d950b49c4803408024b50510e4802a080012596b5208018080059500f5d0801e1df9dc00481629fc002a06399000080800191041500808e50901c009208018fd004640834008000e9080020b01d4c1003e08001a53207c4800c0a3a8c0022c56808014c0b351000481024c000c408029ab0095e8800c4e4620001203261c000e0805903016d20812a08002ab08003fd0123cd02a2080078d012bf881080232e80004d7cc7000060800b5100521480060801d9907d7d8801a118b2c00cab135d000f80800f5301d56080e8080023900bc1082a60800d03001734818808002ab0be2ac800669b9f8002a08002090086ec805408022a3000db4805a0802bf3014e28800a08018d1001b848006,
  0x800af19bb6c88012080189d01de5c8072483570001a08092e700058c8016081ddd700039080480809cc10004e08036b8bd8c0038b7a40c0004080c2030008dc801a0804043001088803c1246d00088080010f080017b0e2e01001202571c001e0805551004020800c04d328000e0800265008414800aacc368000e080119b0cc3f481560810e7700037081ba02c1fc03140e9a5c026208012b318e7f081440817b99000c18800601ca34000203c098004c023d00000c06f1f8000e080251300318480be5e07700008080ee4f0007c080600ced80004208105a1001954805e0341400024031ed800549563d0002a080082100585c80140801625000d0c803a08011d7009720808c01cb68002810375800500801cf301b72880a00807f4b00fa9882a211c4f400660801efd0010a883ba080704f0018a481fe0cb468000c0804d6500668080a804f9f00054,
  0x51bfc005409d7bc0024040dec002e17847000920803f91008df4803003b33c002e0bd570001e1f1664000e047788005e080dd87000ccc80620809f61004948801e0800e6b001fcc8082080fa970008e8806e080112d001694804e080146b000da0800c0800047047a68803a08138b300015c8144a93fec007e080046300405083080a6c40027cd7264800e471a88000dc0abee8003e080092b14c8b4801c08003cb063654800c0800b8d04446c804408038c506167c802e0800293012f7880600802e5b027678805c3e9f20004608001cf00eb2c810a036d000078080abfd0035b08018080281b002ae080060801b7308781480040643bc0002081ab43000a8880281681f800ea072714014a03123006080803d85020500800a062b440014080021d14b3ac80420800e4b0038c08016087c43b00012c802c080219502737481080cda9c0168a1dfbc0022,
  0xb86b0000202830c00225d9f1800d2081a5ed00033c80081daf2c002a0801069002540800a081db61000e1c80125e63f8008a080f421001cd48032080e0b700041081980805029000f2081ec796d7805a0082132900020880040804ad50330c08026080049d024ca4801e08038990701f8801c08001af01a400800e080043f0255f4802e080015b0431e8808608052c7000454802801cf8c0030080b21f004824801208000ef023c588012601a34000208001070c6e8080040801e71000df8804e0805633000d44808475a584000820069c002e50e54800480228a8008c3d70c0000a51fdec0012080e177000108804808023ad001608802a43863c0014081c39300040480167546500104084137b000088802806d3c800141fdcb000fa27f15c0014039e8c002271a4b00056437a5c014805ebfc058208c0df300009080a804ea200062,
  0xc0176c000c0800049048454800c0804c0d0023fc805a0800119399f8080ac080089f1b4368801408000650800071063e01004e0802b4f016eec80163db2b80018080018d9bb698800c0800e27478830802008021f5000d3080780814400166075c9c022e090d3a500001880a208003a102a1d48084048834000208001f708003cb00cf890018080127900137880280800871001b18800c08001a503a890805008607510000508012080023300f18480ae03d490000c0804d950036e88006020d64003c1cb77c00120803dab04f1b080466ae5f40002213a40001802bc300006132644001c080179b00785480140806a870011ec88562646a8000c08020770123608014041218002208a0cc005c0801c3d0880cc80185046d400460a5900006016ddc0004a48391c00540280e4000c080095904612c803a038c88001808ac1800609e25a80020067a48001c,
  0x25ab7006fc08054df01e928805e0800a6700fa74803c082378300008480120800065267780c020080440002e0800191234edc800631d028000e0808477001b34804c865eb400380a4d1c002808016db02cfc48012029ac000024de93c0016033f300002080202908e36c801208001390c7688803c081310002808001e701b2a0807e0810fa300051c80f003012c0174620f34002c08003011f8194815c04591c00280801949061aac803c08048a10003b481bebcedd80108080667d003f08805a0c89a401062b1988001e080137b04ba2c809c0f7b8400081086d40054080a0ab005284801008001bb08002f901245d01080800c610dd0ac81520853cc500011881d408001910657b08016a3256400aa080065300307080160800c0b034bcc80060804d1b01bf18803c04f860000c1687f80068037ad801a40803bd1001fd080b2177b6403fc08cb5c0038,
  0x80003d080009d045df900d208009f5002184802a040ef0003808001fd080029304d1a10036082e357000284802a08002ab00f5e0804208001af00e8948012081b6d3000d58803408000c50f96f0804805484000200803dc9006700804608277cf00086482ba080be5d000700804621a4f400020800095080042d0536f1012a08001cf08002a104aa550008083ffbf00008c805aa363a800120292e4001e080141b006de880643bc3d0005a08112370001bc840a0a1e4800dc02e2f000060800115a633d48006898cc8001a3292f4006c0807163000db48090147efc001608194a70000c0805608016e100826480fcb36aec009608047cb00359080280800ae702dc60803008062dd0003c080c83052f0001608019c70425dc802408001f700b304808c2147e4002a28fc30002a080671f0014cc8082080b8b7000468815cbab94000146f8c6800043e04f000300800191119eb080803416b0005a7aff440096,
  0x89e25b00002c80060c89300030082635f0002f08010080b6870017d080900801733001890804e0e2464015c08002332ed5bc8278080153d00431c8016080010d624cc0800c0428e8002c0e8a90001608045110408e4803608037a301ff9880080249b8002e3b9a3c002c02434401900a10a6d00000c81560804d0f002c5880ce0800427080042d00d1750058077d24003e0802eb7003160804e08022bd02a82c83d00828bc10002f481b2080183b007fc0806608024dd000d0c800a3e7f60001e08011fb0065f480200800a315c98e480160818c5b0001f880f8b3ac280088080aaef000198801408007eb0db410802885adc0003e0800a57005564800440e41400180800049077ea480020b47a80028270fd8002c025660006a2801f4008a080020b03466881bc06de00006e1ca3fc00060803e5704e5088016d3c41c008a08002a508002b301fcc90002080ec4d0008d483640800557017a9c8282,
  0x5b557c000811acf400065899a0002408002e319b748801c0800be94cdfa080200811cf9000320801c01d1a8007a08003c700c22480b4080006702c9fc800c0edd9c00ca593460004a080032b048614828c0c2ed400680808baf00073480b49194a4006002434c003a080038b039f788024080189b005d00800615cb4c003608000ef67d2f880fe051adc004817ac64004e08051970009a0804c0803e0505b4b88012080092f3844d4804e08085630052f880e60809ebd00017c828c080024b1fadb481b86b2274021008182c90001048004080017b0922748056080002908000a308aca10028080005308000e3626791001e3b1474008408f66950000248006021b4000b0082b200006080830b000d84805e081f3fd000108801a0b6ddc011a053d5000c00800b29037e5080240800251a1cae8802a15553c00828765d0009c08000e5018708807e38471400080567bc02b8,
  0x1106fc003c4e12a4001e08002b3038900803a0927a4500000c83a208002e30051d881620831c5d00024c80142f5294000a0802629008ad8800802e838003c0800029986840805208001850d2534801a0253580096080727f005c84800a9eaa68001a08247550000c4803c080173318431c805a08001d300ad688004080016108004550246c10048022470000804a4e000240800dd3001258801c518160015c08008ef01c27880fe095d92700002c80180807901002824801e0800053080015b02f20100724ffe7c01b009334a500003480d0080002508002590e0365007e185fa0003e5b331c000a0752100044069038005a0801a350633dc80ac08032c901aa54814a08002d7035b388342080080f0035f480b0793934000a08066d101a4f08018080052f00bac080320618940006b8f330000c0800185015548801e0668cc00640243cc003c0800f95050bbc837a0800e7d0c7898802810c398013e,
  0x18723c00147285cc00240802e1f000d6c846e080017f074aa080840800ec3043af882e204b59c001e080068300d4d88070140f280050a42798000a3ec6dc006c5acd44001a08f694700003880b4080060d0051108022065bec007e0800b8d01647080060c2fc4002a0801c3300219080240dace8000608060bb00320480120807beb004e188006087cf2b00006c803c0801981000c9c80540ae8f40042a3a0b8000c080062b0388b0801408032b700fa28800433c300001a080006d08001f702e9b5001c5da4640048080009d080026b01c32d00200cf974006a08029750083d082121472a401a408002f5032e548010080074b005ea4801208004b109f5408002080655f015244801c08634370000cc801e0806ae10092e880de5ea94c032a082736d000c488086249aac000642dd60001c0801039019ae88008080015d0e5628801e132d9c0016080125f0a7f70802408000bf3b65f8807a,
  0x2c5b0002c1a049800c4479190000c0816211000858804e08337490006cc804e084dda300012080de08000c70800337023dfd02f6883048004618942c00544aff6400fc6b8e84006e0802f05003c70805a142ce4007c08002cfb8e1bc80366e857800068a89f400860c7fc000240804ce101cbe88004080892d000ab0802402a3d8001823209800ce2d9c640018378c94000a080023301a2f8807e080555b001e6c802c1b30c4011e1c12c8022808141ad0035e8800807fef8012631aecc02dc0ff3bc01f00801d0902d83481b8a3951c003a0800313010e608018150030001208009a91641e4802a0800c258d4bd8803008b5d80026080064d4c1eac80343d92e4008a04a310000219a5dc001c080872b00d3ec807408029d500761c800408050c901ba74800e49c318000c08156f1000ad0800a080e7470030e48018,
  0xb8d754005608008bd05a238802a080742d001e14805a08001a32ace2080340804513025a28800c080003d05fa6081020642240024080a9870002f4825a0ce720000412e9580078029f8800086e6198004608002570277ec805a0800c9120bf08801408009430517d0801e08002771654fc8016b536f8017a0809fc100024c801a10322002700802a13002ec082640d4668005e0809947004b84800283e988005a08032b300049c8004022554006c093b66b00000c80120800acf050a00807a084ad4700004c80ba08008dd1180b880420c04e401d208005f3002fd08008080238f000e208048097090004008006790ea870801208023ef01140c8026080107b02aee0805e457854003002384400c8081da07000c348190080366b05e1c4802a080022d038c40804aa7938c000c0816c63001aa48034080084102ac8480800805093034f1c80967bdb80007808016d90018b08078081cab70003208028,
  0xc441400180821e0b000d04803a0800a991d5068801e0808a7700ac7480085fadac001604b840001a6ac22c0034080037701a8ec81a6137b180042080009d0b947c80840d495403a2080036d006d8882161ac26c00be08bee9500006080420801d39099714801208143c30002e880b42b0e900018041ca000202edea0007c0803f65000588800c08002591574d0800c080062b071568800c08002a1007c2080321c1a7c004008071950014c480543609cc001e08005d500a368806e08018ad000c2c82b2084c93d00008880102b9ab80006082a9f70004d4807887645c000e025ea0008e0a7d3c002a499950002631a09c003c29be2c0004326afc005401eabc005ccf8e9c0018080134f005bfc809c08d8ec00280a7094003c084dbc700029484fa084acab0003e080780bf870001008012b52af03080a808016eb03a1408036,
  0x801a2f015348808c0800d8b683ab08274080955f002ce881040800fe91b0e2080840800b6f030248801e08013f900644c807e08007eb18e660800408005930151388078084b4270002e88030080801500058881a608552c02d604fd3000764c502400481dd7ec003c080062f772a7c80322c6c08001e57c95c003a080006b08000830ac399000650a39c001405e97c00100808f8d0004ec809008b77bd000024801a1612a0004608016b50c93248086080b087001b38801e088a5ad0000a4810068fc7c0026981e0000460449ac00901a2014000201f0d00400094afad000030804a17b93c00460801181011eb080327fa3fc0064233c1c00b0042a4c02b225924001b0100005320e360800a080017b083784801e0802aeb000690803008026270da910800e54b4dc00a608008db01ebe8806004a59800121058ac00240800b6f010c14800c081b68500021c8014,
  0x246e94004e1365f00026b19d34000cc29aac0076080016f00ff60804247d8ac002c08003ad6e70f4806008021c1001abc8186080ebc10025d88090abd8e8038808030230730088006080d5c100027c800c02f1fc002c08009773325c480a017943c005a08016d9006828800e185c14001603723000c01420b0001208003f508006d90056050080080042d1a945c8016c8eec00050084428b0000a0801261e10400368d9f10009c0800b9900446883d00800025080033b0786d900602ab1d8008c08017330dc1e0801c08005511ef9788020083235f0005c8805a03037c007201a69000100801c8d007cb080c208007f7050fe481120816343000a3880c2089059b00007c8010204e7c000c056e140098085028700038c808208152d7001ff880c0080f137002a18810e080011904afdc801a12fcc80018080303b0977f8803009a5b800a813535800280805f0901f1588018,
  0x800257047b44827e045910004c0800b29021f188062080420500172c80dc0828ed10001148098284884019e08020ab00fc1080cc0835a2300015882920801ac918ba3c800c128fac0048083187d00009c8018080219706db6c801a08009ad0029c88028081590100037880324d6dd400583e406c00f8080229f05d64c8004168174001e042c300014164b88007608043ed023c648080049a0c0082080115f3693188020144d880114095a08500001081bc0b333800a209490030000348024080000b66ce5c80480801e3d00b40480c4272f4c016a08092ad0004608142154fbc02ae0800337103000807e080044300c4c4800426577c002a08002c50542b8801413fd80001608036cd003d14800c09d594900000c80b4080283d00510c801e080138701b8b880c608002e308ac5480240805a77001bb48036805998002a2a4b84027e045de800241198400006080006d02ae5c8094,
  0x2240402ae0807dfb00faf0800a08007eb22a0c4804e08001190166e08056025b7c00540800d4f45d36c800c18955c00960819f030000c88012083259d0001248016026778005a0fe6dc000808023d5000a048022080034700f6f08006c9e8a400900a4526300000c800c07debc001808006fd009fcc802a08001c924d998802a1ba2b4000c0816c670018b480ae080260502c4608036081ad43001a1c8026854a08001201d194003c25b4f4005408048e50007048114080963b0002a48136082f749000090801e01f5fc020c0800fd11af33c80a82db414045408003c7c2e46481e604cb480012080312d000a2c801208004c116d9108002060fc4000a0813967000378803c08000531b162080120755940020080041b0a26a480120803991014ac8800c080015d0845c0800c080028118261880106b1b880036080ce2f0054fc80aa03e1680060080026b080031d022cb9009608008e1664d9c8118,
  0x8013810159e0821cc873e8015008000950542d8805e08d69c001806b37c0006a09a70001e080fdb70000fc809c080006705406c8008381adc00644ebf34003208005ab0080e0820e0800ab50167f480360813e9b000c4881e008017b90033a880660800bfb012d14801808003770800737008095004a547c2800a80792e800040ab510003008019a30032d08002080a3b700e1f480400a21bc00200811ecd000c4481b0043edc003408004ff0090fc8312221be0008c08002cf0157e8800c080d2a3005ed0801e080c0d30004cc804c080017f0f090c801e081e6370004e0820408b087f0000188008033cb8000c07c03000400274500018222000000c0800115026208806801a78800c00812f35000118800408000b50800137015c9100265237cc000c0800b15020dec8028080619d0025ec80ae08100610010808020316640008a04ab040048053bc400ea6b6848056e,
  0x800029080011b096a8d000e0c40c000be42431400188a6dec002a046140005008002bd01036081fc08012292eaf28805408003c7039780808c080443b0083d882880801c4b05ab688144189dd0003c0803f67046c48804008004811b9b2880180a6b4800020afc7c0046080082300790880128f7cb4000c0fe70c004402bd0c005a0eb060001008007eb50748080ea0440dc000c086d68b000054807205d330002a08012cd00209480b4080144535b6148096083636b00007881f408040a9000be08004023058005a06d1c400180800971076d1c8002085e3730002308054080bb9d006cb88060087e80f00002880a827e8d802500801d710c613882120801e4f0080848022395bb0008c0846cdb00008880183ca688009602429c00221e7bd8005c439fc000f60800107af9c04802213671000123fc84c003c07773c008c13ae3c007e,
  0x157e70009a08005ab392964800c087b61900002480c808046130066f480241956f4005e3a8210001a08040eb0008fc804e01dfc00006815e9c001064e9fc0044080052f02a14c801e03df3001ce083b13d000334805892154c01e6a32a08045c080014b6d2180800c04ea08006625089c00320607d8008a2fb15c004e167b28004e0f4d240082080130d18d48880180803599001b78803c0aca40006008000efd96c80800e0271f400ee08006d3011d78800e0817e970002148006080259f01c66080180802033004ff08010080069d0357f080480808cdd00648080c809e27000a808006b90641e080724f0c9c03c60246d0009a08044ab004df480322c7e3800ea08007b50cc904833099031c0006cdc8c800162b29e4005a0804c21005d1880141c19f000163eb7c400120808bdb000600800c08033eb013cf88006,
  0x8002690817f8836002ea2803720ac92c001e08489fb000078800e0803e5700212c801808009e30e5624800449f79400080814ced0012d480a804be3c00f464e80400960800137080035f04908100200800ddb23c9c0803608006cd0023fc80061176e8000a082356f000204801a080023903c280805a35f50c00544fefa40058080178d000d44804e08001c100b658803e08377d10000748012080444b00129880520805afb01ff44801a1f7da0001e085d3fd0000d4802808089f5008454805018ccdc001808064030178dc80d20aaf60001e8402fc00244e88dc057a0800fd900bb0881a61ac6bc001604797000121db59c002a08360110001f88042080427d0016448030029184000c0800d01002c4c801e082c7290003c08020039e8000060801ad708080c802a060c2000d2505eec0022c51858000608008c346332c80500753640012080281b000628803c,
  0x1a5d4000207f3f0003c081605b002288806408000ad3e7c9080180800b57001500800e1e91040052080008b0ea2408012080014b0afdc4801823ff1c0030080158f0161ac8084080002519740c8024080035504830c807a0548f800040839b6f0000c0806808004c70035f081720803d3700123c8056b5dae000fa18e8d4021c080d16900152480d808b14af00003c80cc08074dd0004bc840e08005992a73b0801a08017cb0bcefc802a080648500aac880160668c40014080240b002e3480102ccf1c000e810b48003c087abab0000408060098b0000040804cf100109880260800c830019b480760cec4000c89044f000be262b6c007e1cea68001a09347b3000014800c08008f52e6f3480300747d4000c032e0c000a08059f5005160803c0c58980008120188001208021af01780c800a0c3060001eb1f72c004808102df00371480481dbdf401ce,
  0x800e8700179c80044a814c00383c9a9400128bbbc000100acb6000c803c8f000060b225c00220822cd30000c0803e080a0e500125c802208006bb830280807402be58000c0230800028081393f00135080508a41f000460801b41016c44800c0800fa30048cc800621d860005c08024cb0120c88094080121d04380080e00802975002ec0800a0802fed0006e480d239286800140806317021fe0800459d07800380800bfb0216c8804c2ffc1000b6c2f5b4009c080514701e10c83ea03cb1803d80800aa91e0838804e065ca4000a8749c8005a169e9c001208194e90001e080120741fc0032023738003408004bd12f3908014080112d003548806c5ac9b000280801ac900f720802a02c5ec00a4081427500059c802e08034d3006a68803c080146f18e43080300879f0000c0800883032e388054081bc61000b708042080051102817c806c,
  0xc4b61c01f80800685022f04801c08029a7002c4c800c08013190073ec801e0812ccb0033d8805a081b0e50000cc8014080983b008c5c80160890e4100003080141872f800240814cfb0008208034080099b01a958808a9192cc007252b300019a31a674022e08001cd3442d080700d21b0020c0801f51000a188304080094300393080bc09f67b9000008802a08061e10005b4801c27780c002c036d540034080861700255c800808003f505a194801612b6d000180800a3d04a7c0804208032d10067ec80260816d2700095080780802a65006580801c080048b56d678808a080114500921c807e0800c2f0042a8800e0802e190006d4801e080059902ea60805e04767c011a08045110056d0808c534368007623220c00140802e250005a480160a2168002c3138400036bf407400240800d1313644480ba0803235064e6882e21e61dc0460080011501527c80080800a670a463c804608df40b000078800e,
  0x800b1100f0ac80841da68c00360881b000180803fd30005e080180800139080017501f1f1003a08099fb00558c800c08001e700ae0c80084ccda4000a0802ab90030c0809608003fb0062ac801e08004fd00f7f8803eda014400be08f67d50000608050080f4a3000c40800a080184311a804802008020ff0007fc803c08014750057a48076069858015008013ff02d2e881a602876c014e289e000012080e25b0071dc803c080a649001614801e08adb5500001880b05c9b7801ec080e329000410806408028f70014288068080ea11004b6881ea0c5fc400ae080fe69000b88802c0800d1f1ceef0803a0ca13400660803a6d00c1508038126e60000608007617d7cac801040b03c005c0ba6dc006408006d98038a4801a080045d00e5c08004c725e800f2421fcc008808001b18c265c8306139f68003202ba2400b21eed900170080001d7abf7080480d910000a80cf2b0022e,
  0x92eb0800040802c17003540804a080240503c574800c0806863006a84802e0800107017e08800c0800b2d03e2e080060a24a3b00000c80600826b9300006c80300530040006974238004808015830090d8806cd05180004809b37000a8081bcf5000420815e080137b002a5c8190080204d0062dc8006080029317fa18801808002690714d8800e083aafb000044801c0800d8b006fcc805a7c5d8000080948500372080786100d46c80123c414800ea27d414016e080044502c108807c0805a7f003e4080c608009f700a8fc8036080057770d1a8804a03a544000408036b900afec80200800e574952cc80240684ac001c08006b90144548048047bbc000c8663c4003e4e426800940806629000f6081403033a000820231fc007a08006fb080071f002e79000a0307d4009037032c01822aa9f00010080037700429084823a9994006008000c701e3ac808e08094090074108056,
  0x217bc00027dcb00003002f960000c039b780024080004f1705c0802208036350070ec800e02072000641fab68001a062f8c00b833d2fc0038067bf401aa08001d31ae0f082da08148df000474800e0800b51867620803008e8800076509de400020807f190009708058080006b08000fb0538e10086080c45700754c8420084605d00010480ee102438002a2ea52c001808000b50192b48008cc7b8c00660198b80006100002b3df16c8016080020b0083a0801e5e6dc4000606e8c800540802b3f006e10801e0802c6907edbc803c080b31d00b49c803e0820d01000100802e0813d9b002d3c811c0805c6f00037c813e2e49f0044a064d0c01864b5e1002344e9cc80012080091d003f2c801608095890004f8806802bb680034080033d05b0e0803c08000130c96a88044080074b9267a0805e080044908004c70035c5007808000e508002230a8fcd006ca0170c004a,
  0x800139102e888014080102502a59080340802e2d0058988194a6e68002160800a13a54e64807273d8f0001208003fb1755d480160629a0006c025ff800ae080039701499480f6080001f08000350fd2010446052f9c005a7ea840000608013c3022dbc805e18f318001a040754001608020a109589880120800cb94a723480020805d95001cf080ee080006108000e50407050014082d0cb000104810e08007d358d77080346d1b080006080083f029ed4801e071820002401b018000806f17800120810c5b000a3c809612bd080040171ac8003c0f0c00000e032ee40072080264b001d0080be080044f00c92482f403fb7c01ce08016af034800837808032ed04d7f080180801517175260806c080018d48a008806e137a2c0012175d48000a58644c00242cfa0c00081d4ac40102080006b2adca88034097ad0003e3117ac003c0802717004a3c801c,
  0x81fc970000b8801c0800bcb21d8008038bb20d000e8080063d00294080660816da70002dc80ec080402502084c80843926b4010e022ad803fa18b6c401f44870e40088080103d15b0648014701284001c081371100183c80b608007eb0682c0801002fb2000660803dcf00084c802408020ab0afcec801a033e4800360d327c002e0a8ff000080804223002f00801c080562302cbc8800e054adc004c08001cf08009050080ad02060ae578000a08004c11266e480020823693000190805e080244300090c816e1408980488080a6b5000b68800401b9c0001a080521b000dac808a55ff480006ce7f6400420e9098001c0c7e90006808009c7723c2080a808008db04489081900447f000020f1454000a7255c800141688f0003a08001b108433c80185699ac00120806ffd000ee880440800db7079ea0804e086b0c00222146800024,
  0x809fe5004a1c815e0800300066080719500062c80d65886d806a808403250002288290192c98004c13f290002a170274005008010f1004c0c802a08023e3001358801e0802b690605bc80460800067048ea0802655c444002a0801445010d80801c079b180026085e22b0000dc801e08005c90139c08012081dc5d0000ac800a08000f10f9eb880246858c0004e081701500135c802074d0bc00a8083f8530000bc802a08df8f1000040802208006ad00c74480481c4db400320886bed0000c883f05b350802700852e3d00003882762e64b4001c0800047080085104dd3d00120cfd80001e08090850008f480d805697c00142514ec00b8081b947000c3c802408007270980648006b316180066318b1c002a0ec418005a43842c004e08028db00103880024787d400128a79d000a809ca400034084032d000288805a080062307b63cc0963437280020,
  0x8000fb034350803001d5500264080341300052882880210a8006ea11b7400340809ce300b8748234080004908001d31d715d0012080ca070042a8801408004930a2b00804282ac0c00068585f0007808005cb01558080067dbaa40004080b6b300081c802c08196f700137c8016083871d00016880680805071001948801825b1b8002e0819e77000504801a302ac800f06055b800a21ca68400e20801a69172dd0804a0f483404260808c81000e9080e2773274002a322cf803aa0800d0111461c802a0811327004090806032e130000a0946e7900000c800c0808ad1000654801808396ad000114801a0800035167380801e0820a110001548022080108500660080540800949014c2880068ac504000808009258d9bec806a08013270a63f88014080245f006c408040082920300084080080764300048080095f0274a08088028cb0002a0832ae900012c805c08130e10001848030023a14001c,
  0x800aab00e65880a83710e800bc0800b1bb4ed8081420e74a402642feb84002c55e76400160802231005370800c05eb180020143c380004080015d2c4db0806008111790004508024d96db8000e0800b3f22c2c480060e9b60004e0800c2501535c81560800a496475a8814e0807b550133748044d7d224006686fff802620801ec7176304807e0520f8003c08000df28fd70801e08023f303cec4830283ee10023408112f900411880120d96cc00160820680018080016100d158804a080026b056fe48024087240900002c8040080a1870004148006210960005408000ef0292f88078080161b0408d88032440f8c00642f580c0132084dbd30001f8809608017f505ff04803c08007b50036cc802c261ff4001c69927c000208006a100b740801e324cac0012052c6000040802b3300b9b88036080346d026f04802079acfc006424bae4005a,
  0x8005cf9c322080be0801af30308ac807e080002f07408880600803aa9020dd8809c08046d500b130801455bd8800580800cb5007f6882b40807781007c108082080279504dc4c80bc0802573000a4c83422a32900192854974001008002dd40aa9c800e080076101d4d0806c1000011402da8801c0800d790227408012080247900467480140b8cc35000004800a080024b455460803c08008a5253908803e01d2cc00641f28f400486720840050436c8400dc080010dbeed8c80020839a150002d880a60800cc7001464834871db940258080018d0320dc807a053d88000c1949e000060da2dc0016080103d0269e88008080164f272b58808e15a26c006e08020ff0086e0801e080657d00028482100802f8101877c80940807e35001524814c081d9400220800259073980800610755c0054080009d080051502c7fd007827bbec004436dc0c00640801d2112ac44801a2fdae8002808001cd0139f88060,
  0x807721000c94803c08001df037c9480340800acf001d34804808008e102b53c80260811da70000f88058164b080096381e04001208000f14e5da880021b934c003a083a00003e2880ac00666803d8002a44ff9c008a01b8900042b6c9a4004221726800c40811fff0012c083021177f402bc038ff4001209b76000140800c31002278800a08013c3012c5480684cabdc006a0267c002ae07eebc00400800e27029dcc806038e044005a080040f0083708030080eb00020080391d000830802408002ef022ee8800a080246705f60480200314b4001c08008ad002904805a08004b10fb0b880080942a69000038800a081374d00027c802c080f0350003948024080315d01496c80420800a81027b8083a8080cc2300181080e40b5c5800960804c4b0205ac804c08046f900033c80120805e8b00798080240800853294888800c08010932b5660801808027c50ddf108008,
  0x64fb4003a4d8200005c080016f015bf880160800853051d8c803e097ae7d0000208036bb25140028082ac190006b4801a08000650bb55080b20c1fa40050677f2c0052080221b0c520880440ee880001c080038f00aa2880b40800ed10b3a6080020804b0b000314804e4dabc000900800139016960807c080581500139882705be5b802ee08005b3177edc81c4080599901a4ec8060082955b0001048094092a77100000c8050097dd400f6028390006008013af0356b08022ad6ebc002c01c8c4003408000fb00fdd4809e048910002223e6ec008a0800e5d001f68804e08041ab00f4bc805a93220800203087e8001e0801bd9004b8c804e6beb500040ab80d00056228eec00280804f85001224800e1c50f801500800d8500185880780800db7772fd8820e08192830019d48116177ac0021408005d5b449c8808608009a9008e2481e40800ad903a3bc8008,
  0x801855000c3c801808052970023ac8044080044500a5dc805e0277500036ae19bc00c8082f5130000f48024067fe4005e021870002003eb70004008b410018e08033670229cc851608002330c4fe8806c080b885002b1080600800fa30031f08010087c42100003081140d4c88002c146530005e01a6f40072080007f0234308096074fc4007e08efb31000018801e0803d910010bc802a080008b08000e90d29d9000c0800647029b20800c04150800624995f4000a08000b308007550234f1002a0ab02400240803b4500dd7c80e40800be10026dc801e0800b5d162cf0800c080041b8c2008802601f2a4005a20bd9800160802629000b7c80181e627c00140804ec100a55c806a080184902f3a0807a08002f500a09c80ee173e500158081c1bd0000e080720807bf10005bc81a408ae2c900005c842a080630d00cd2080c6081af030015b48114080078d0318b4801a1b3c38001c7eccc00026,
  0x8004810be6f4801c0801d0917937c8002041f50000a08005e702a8dc8072080315d010c0880540807dad0007b0805c08003d10ece28806408001f30491108014080048b01e9888096d9a77400343afe0c003eda4e4800102cd19803420804807000d2c807429179c01b6035ce0013c52ab68015c0803857012510803c08004e1120c4880620849843000064802a87d6a0000c08000ef0f39e880220804c210003e4800c0813f870021fc80c608018e5036d2080900814ad30000c08006090b04003608141f5000c78809e2c87ec003008009ef052dcc8006080c5db0002e0801e02dc74001012e3640030089ae7d000084803608bb8c500001881d660b09c007803e5cc026a13cfb803ba08004d5718034800408065210073bc804a0800751001fe880b225056c00320800191011e90805a08081df00751c807002099400300800047058c8c802c43ae3400e20d70a0004e,
  0x12f5940056080ac7f00018880b20801e2503d32c80b608013070096588004082f9e9000150803e1b6b7400040671ac001208001912d49f8804408014a10c72e0801c14a1c800600800c4100139880321a4f1c00400d092c000e0800c612876d8808204532400083eb87c000408009c71264ec806c21c20400483cc30c009e4267a800d008054a90009d88122080d4a50008fc80be080020936571880020c74cc00a8203c6c053a053900000608006c500c07c802408c46bd00008c801ea273d000341fdaa8008008007c903d2e8806408001c901fa40806e362e64000a08004cd026bb0802a080007f044e5c8012081d0800363d3374001e080008b05bf50801e080142f00534c800808000ef072a64803c091e27100001c827c0cc5947000004816c02544c002608000650d9df0803c0e2478002251d044005425a43c001a4362580006,
  0x6da94000856e2bc001ed2ee700052420a740032080005302b2b8803c3442f0008eb9aa5c001a394f400004080366d02a888808a02ab04003002072400a208000b50451808024081320b00091880a41ded5000120800f29001414872a0929c77000018805a0802e2d04db7480242f3dfc001408028030ed36480040810f6900026480440919cc008210ddc0000208020ab0036ac802408020c50033f4806601fc18002a0802d1d01b944804095532c003608240d90004688008062368000c08cec7d000040803c0c4328000c08005cf005cf080360800fd1000e84802e0518e80126023afc0032081e521000428803408195ef0004b0800e0b7f74003c1d413c001c08003f5080041b0086dd001a0801b6500fa70805a3053ec00fc080008b0237bc80a008b965100003c821e080244d032db8855201dc5c000acbedd000a80803f790218a08006,
  0x80018d029ea0805e2c9db4005008006410ab4f480040b265c006808020a1000cec80ba269f78006ab7486c006c0800e2701c86c804832606400560800af102305085ee080033502170c80be08362110001988084082501b0004b080200767b0002a08001f3080035f01460d001e080040f408e60801c0800dc907c398802008b4f8002e0649ec004808008db1ee15480a80dba740008080d0a3003d348022080319f012c18801a10b31c009c44eab4001e08002cf08003ad007071001803e840008e080013d17a69c80c622d0880036080262700aa04803e08024cb0b0ad080cc03e6680064083219b00015080ae04989c01380929dc900000c844608004630626f8827c080074f35dc80801e08033eb0040948040080cb09001164800208000970420408048602f50005209c46ff00000c800e0800d8b001d90802a08009e307e07c80720980680088080040f01240880260800dfd00b4a4801608001df09f330802a,
  0x800cb51338c8807c0801cf90048c080320358b4001c1e770400da080033b047810802a157b7c002e1deec0002c0d6e5800167dabac0018097983300000c800608001df01cf80802607111400240816ae3000484806008179fb000404804e08a1f0011808351af000060800c0839d430003188008080812f0061d8807608025ab000d5c8018080c0310021b48044b0e684001c5e419c0050088b9db00008c803472f0cc000208002510237b0803625135c011808001af01c98c811a126d80000c2f76d80078083f10d000138807a0800241049004806003e29c00720689e0028602565c013406292c02161aac400024080068523382880280800a63013638803e081e9ef000b5480d22167b800460804b130281f4801801b00c009e080307900655080160376bc00260466780016080008904d6048060131d0c00481be3ac009e,
  0x1a43080004083319f000090800208001c128f69c803a087a8430000a8801e0800ce304b81c801a08057a1003218801012e11800440800a63225d40804cb64d08003674040c006c080010d046a6480663d378800380801949032f0880ca02961c0002a16e70006008002b30e5190802e25386c000608001850250f8806c081cb3b000330801e8f8e0c002c07a27c00ca080d55900148880aa081634300032c810c080094d003a2c80b042c38c01e0045b8403e40b69ec00c40816d8d002544808a0801727003a6880500890d8004c0800b7b5286c080900801a89007c20800c0805f77000438802c08002c500a150801c0829155000c1880080806d610121d880ac082de7100099080920800773027634808275b1180054080249b006e408026080014b0703dc80161280e80008cc17a8004608004eb00560480860c0c20002408000ad080035908b859009a1498a402a60800251019ab88350,
  0x80051b01c9f8801403b24000040801a17000dc8800e30c004002808000c7016434802408b28400380804f7b018c2c81120800259006cf080f03a4af002b8080015108004250187e100e4b82be800900800d3f1dcb38805c08010a3001c00804276172c001c23ab4c004a0801c090097d0803a08189400e409c36bd00000c83f620d8b8000c5ae9100012080803f000594802a08005650112f880265d691c00a808022390a198c804e0800ac107eac0807297cb7c00240468a400060804ed7026e7880886853f800860aa7340082081183d000f1880ec033590007208045a30018648028081d20100018c802c5c6ddc0042a481800004197fb8002a0814905001be4802a08006b9002b5080749a44b8000c08015832df730801e2a56fc000a08007cd00348080a80329d0011c01f558006c0803805027a6080f008005fb032b40848004384002f4,
  0x8014bd0015c880240800a1317cc30803c0fd958001e08169e70016e480520bd558004e080002506444c8014080144d00193c801e200f0800283ea468027e3fdab4017e0801ce1006810803c3a810800128e42bc005c3d25fc004e0800ef904c70080220831e490000848002033848009606a63c000a42a6c8004e069d44003c3b190c00e60807063002bb8819208039eb005d1c806408118b50014ac81fa0b286800c6080c9e300285480341f8ccc00a451652c00047456ec0018081fdb9000084806c51507c0018b29c14001a082a3fd00011880d23d615c003a0d6890003c097128002a08078fb0026ac813e0801b6b006b88834a0801f7b046e7480364b12f800c608021f5113174803a73b798006e03136c045a072558006e080358f000cec80120465e8001e05000c000a394c080030,
  0x534e4004808021a10024848024081a1e30002c480960800bcb7b9318809c080058f005ca08104019df8047e2890d4032409b364000e0a7608004e08002aba7542c8052062748000c08003a1064fe0801e0801741000bc4805405df6c005c08b685b00001480167eade8003008005d50104288036080035f00c744804e08001af7c8cf08056538c9c00483dda4c0048061234000a0821cbb00015080380801b4f067be080180800b7b820d908048080189d003ce080d80815ce5000b9083c008380ff000190826a08063ef000c5c8216247010003a0811ce3000474801e030c0000300800dfd00522080720800b2966be2c807a2fa3e800186418e80006095234002e08089ff0004b0802a0800649a464e4803c087c7f300002480660637f8003c08000612f96a0808c080325d000508804c0804253031650804e081762d00024c803e087ba0d000028807c08002a589b9e0804e080f7310020c48476,
  0x4dad04005e080161903b02880140a09a0007e08003d700f9d4800c08001f718ade4803c08004b1002ef480180ff21400880cf1d4002a0807bd3004500809208000350800053166b5d006a1c15c800720806e45004c74806602b7280026280000736eeb480480800c113de424801289b418003c08010f302156080220800f5b001254801accad680006480a54000429cde400ce1694a800120cdb94007e0539d8001089fef80006080012508002ef01827d000c2af8ac007e080037700916880d41977b00094080c253001ea883ea0800373608d6c81ca080a8fd0003a0813808039ef022d3080302185700024088f03f000068804c080b2f900177080800809bb70004d0804206e86c0054081d651000b3c802a01e550004e08008ef0235f480400800de501b84c800290979000584076a0004e080197900738c80020800e3500ea8080280800cf7012c3080780803cd1001bc08012,
  0x8012bf000f00800811efd0002e04dbec000632caa800bc08022bd0007f080360766f4004e0800035043288801e08bb091000014800408438c10003b4804e08008dd5818688044080051b01fae0814e0ef43c0240080227302009483480804aed001284816208010512e70d0c06c0800907c9cd988024b61f900090559d7000200411500042080085f5cc2f4800c86a46c002a0800955a29340803a15f1d4000c0811f89003d44804e08003d1021618800811df28000c01e67000280800ad9001b60803c0850a6b0000a880560818d15000124807215f4a800602ef7680018080b705000c38806a0800e3500e4e480a208018c1011a308002065dd40024083cda9000044804222c0c0004e1ad4dc002a080156709d25080e408010a50049a880a0177b58008c080076193bff0832208022e100174c824e01c5d000540ae368004608003ad004044806001d43c002c,
  0x567cb400861a3c80000a08011ef01392c800e081badb0001f0802a1fa11c002a3f2f18003411f7c0008a31a58c00ec8e2f94002a080006708000fb04ba01002a1f1174002a082c20f000298801c90df20000c3c9138000e58c60c004c08007cd8393dc804e08016ed01ac88809e057db4004e080009d080017506b2a1002a176d44003c01f9b400780ae86c001610ed080030080010f0dc2a880080645f800182c36c8005a01cf7c008419057c0036289490003c0800a1f0e80d8806608030c70176748102083d7050000b8831602d354027008005cb0a554c80260800511607070800a08013931728fc80183000003aa885c806e9e27b00040041f100032083456500087480480805e570020448082080518f00403880e00800985001f58814a0271fc00941e43ec00140271c400941645a400900802875070bcc8006,
  0x8000fb04d774804e080c56f0005a880a60801acf03cfe48018092fb9500002480186a398c001e080019100aef0806c0800049080006b9576a9001e0810d530006cc801808017230a41e48060080214f002ea4801e022a10002008010690f6bb0802808001250800329011b81000c0478c800120847a410002c4825e08952c3000018816a1336fc003008036af0004848022080006707f4d0806008034af01c770802c080030101bb78803a08002a500729c8086397378022e0a0cdc012c0c49cc002e2c656800c02a3d98008675163400e20806593001e7881201f3158006e0800b6f0ed43c803608007c90047b0803453f02800547bfa800020081786100014080340805149025578800808006530031d8801808035ef011d388028080044f5cfad8805a08001a302d054802408011fb05463c8162080259d00556880ce080076d01b1ac8004086d54001438c4ac006408011a5008754816e080006708002d703bad9001e080003529007c8528,
  0x80119b00a544803606080000100800115014d6080120809095000bc48008220fc400520802d49002538808cd44b5000340800a75001c088014080025704cbe08072972074002e0931e0006808479003ae88c264037222e01000d209099e500001c800c080446f04ec04803a08000651bb760807e0813c430002f480c208092f30057a0803008000259a60008016034e9c009c0817077000f6c801a0e6888004c080049d6a6170800c0299e800620800455009344803a08000b502e3808018317070001e79a8bc00240c276c00560805b4b0076a0804c1be47800cc081d2970009f080300b1cf0000c0801525001ea880ba086dccd00003c81f4080122b2f99b48198043844011a01dd58000486bcb00054054d6800320815c310004fc823a027bb002ca08004cd089ce4801208233270002a8800c080028304cee0802e0816087001b9c80900802cad0786848008,
  0x8013ed004ab080460802a6d00128480300e136c000c100001786cb44800e08046d3003170809a68e02c005a097c38018c8abeb0000608038e30037148012080032b83c3a080c2080265906042480460823ac50008d08738080149f00492080a8128f10003e5241bc000407f2b4001a080101f00d138800c0800c3100dc40800a44f39400260800e1700226080360aaf5c004208007eb0f019080120296b4001e06f01000046b0e3800ce04de840016034bc00048080058f2b713081c40802ac504d52880280803bd1012e88800e0800b1104a1f4800a83fbc8003c0805ae5000bd08020080120d0010908076080694f00054c811c08060d901b2fc824c5345bc003c080700f00bc0c83dc2ccb8c002a080ed790011d0803c18d0f8002c0801b550075208076c92bbc006208002cf339b90808e0800a492a585c800c020ebc00060805d0b000870804e083c0670005ac8074,
  0xbbf300078080019908001a501e46100e40d740805aa02186400360802593034f98800c1ab8c0001e02337c001a0b941000220800f95001314800e02e990004608010c908e20c80360800649002dd8802403f630006809514b7000020806ad7a84c00fe08006c52f0410800609d1ec0036dbd958000c08002e720098080240800f1728c0a880167d2ee4004203070800202e3cb80016080396b004a9480245c2974003603ba78034a083844f0004f482f8080044504fdf4806805450c020408025bd0006ac801c0c4bb400980801855005ef480220800641913e60802408020ab001c68808607aefc000a080047f003b588036080017524261c80ba080b467003978805c08a69130000a08028772ef0001408029ed00246880640b8ce000d40276f8001638a62400360293a00002105d9c003449038c002608000df070418803c,
  0x3071800820800061080035f0663850008080708d000c4c8016080007108000970351a900e4047070003c08c62d1000048800697d34c002408006a3002b148012b14f20003201a99c008408051a3000ac480220222f0000c07ce4800120aaf04001e6538380086059d4c00a698e320002c0800a8b0572f88030080a83b00b3d880041d5fe0004a089c79700001c805e137df00012080099b003ffc80360800c91025b008102c5904c048808074fb0119ec800c0d08ec00c40bbbfc000e0803d6f000770803c0800af3001ee8804c70eea00090080040f08b20080740800e6b01e848808e0803455000a44814082825c01560833bdd0000b08004d9dcb8002008ca5e5000028809419a8e0000c08001df151a58801408001d3151ee080040396d8000808012cd1837288006080062b0a837480040984aa100002480200801cf9024c1c804208007e18eaf30803a0808cb10016d480b6,
  0x805bb10005208012080172700dfac801e01bd000040083abcd000480830210d794017202df480012097cde500000c801a080550d00814080520802ea500cef4804e080132d13b6008018080028d0141308008033f40004813513000460870cbd00015c862c0803bad025d2c800a0800e712cc3b88026082107300053c800429f75400240800b4700efc4801e01ad600014080a80b008188800c0805d6501132080062d94dc006063af0c00121a44f0036c080509f000bc880160802719004b3c809008038c900e0048032080585502204880460803ed7000b94802408f3bd100003c802c08004a349a044801e080a99300a840801c02f0280272080024b00dd5c849808022e506a48480100807a27007e54801425295c004e08011a70b5a50800403b41800300802c57011e68804e08396970001d480ae082af5b000b108002030f1400640d710c00740839eb10003ac803a080b40d000288802402e4400014,
  0x80066503fee0806008064930147a08006080036d0eb5a48342080047f009c10802e080016100d884804208000e91475d0802c0804513001538807e7e0fa400040800b7b006dd48086080127d0014a880a20801529009b3c8030306cbc000408002a1bb3674808008032d1012ee480220803a13000768800e01e72400540c94411000004802e7b5f58000e08029bf0008a4801c0806e75010b6c8018080de0b00500480c608029e3000b88809839a988019808001df00cbf880280810c19000108800616bc840072080f827002a7880300802a890375788050db4868003c080046950cb7080a008009ef005eb080ea08017a500501c80620800a93004b88805a610624030a08b65000b408132d9000f7881b608002ef0abeac80f20801a030010b88034080e0350001508014080048b0dca08802e3886ec0050595f94002a08037750004d88112080004908003290dca4d003003abcc005c0833fad0001dc802e29838000da06cae40036,
  0x8014e3144eb8806c0800107017010803240b124002e0800f590336f080068a8cf4007e08001cfc7e7c880b40803ec5026ca0810801f9b000c203e564002ac782d8001c04884000680800301080036d0222d1000c6eba780030143bb8003408001a5010e3080320206540046267120001a09e6740070080024b24801c80b608000df08002ab0106a1061e02bafc005e0804e17008058804e03e7cc001a09b99f700000880706871f8000c0800df30019e080320724cc001e08019c7016040808421a8f800a60800a7b0092f4802c080175d01dfb48046080045591b528801a369c8c00640800be90122dc803ca5f30c004a080cb35000580801c09020a100001880440804be500064080282915d000620813163003b1480160800151220380804e4f3d1c0014082f21b00014c809a136cc8008c080013308239080240b44de5000008803408021af001a4084740f2d78005c,
  0x967e4006c051584030c090c8c008408067cd0006a4805a08002cf0472e8804608034a500047480f006b4cc000e08009230029f08028080060d01f1a08050080014b080045d0349c10010080006705d2a0804808005170684f080060800c6d20b9ec80ae080082900e77880480805a8500082880563530540234080d8f50078bc816810310c005abfc18000460800fd31feabc801e032e680014080095f117250803c399ff8001c0d1220001409c0080016080726701473c801eb9c9700006087711d0000b4802c0802309000904802e0800bc301d010804a19973c005e02cac0007208158e100087c800802bdcc00520803cf1001218807893d608002a55074c00567d9b28001c029580003c08066d101c7b880189165d8009c080380b005ca08036080ca6900024c819a080665b00100081020802a7306566c84927c6b6800520801e4f00f954804e08001b700a9388018,
  0xd0ec4003603dca80016126ffc002404a13c003021f12c00f6080020b07c78880240bc16000140666e8005a0800e4b015be480d20802807055d2080ee08d3223000024805426397c0042183768008408000494e381082a608022b70fc81c81f808919310000e482e408a728b00007c800c6e55c40028d801a4000e1f53e8002a0c48c4002a0800c250014608052101334000e080d4e7001de0802e0753e4001e127608001ed0593c004e08000f1137d30802008018c708e390802401bd7800660801d7101a92480606e5f34002807c7c400329bdc8801bc05d29000d003a4d00002080064d06967482da080683f0008b88026037424000408001c1016344801e03d5480078082bad70006488072080c509004bcc805a080adcb00804080980811555004150800a376dc4000e08004cd0883a0803c1141180042,
  0x802f0b00062c8040080dc9900015c805a0878d0005010cb50000608087dd002bac80460800f53008868800e1a49ac007891e7ac000a0802db3001f3880126c821400421c743000200bae5000540801a8704af6880e208177950005dc844c031a2402b60324c000360811381002e74808c0808ce300ffac803408002f901566c803c081129100012c80ea045dc80072080103910bc548018082f4eb000a448056081b227000478802e02f6c4000e68d0100018078e2000a207303400120807a11019a188070083efbd000198801805bc68005a0ab2f400020800b513414d0801c0811435000888808c080e7d70009a08010070200008a080020900f90c83440804937021814800608004e10568a8857ccafd20000c08005d11f13c88018080016f048488800a233f64002408003971ecfe4801820aedc00740279ac003a08053ab003150801408001b102a9f8805a,
  0x4a51c000a23fec800de08011e710e06c817a08000c1013908802a747cfc004a080074b0037d0801e065c74002aa2ce20009008020ef02f60080c606bb5400d0780a140138080004935eb3c84a4082008300012c806e08002b32aecc080180801d3f002050800a095a3c00b00808fab00067c804e09f800002a15ce44002201a2f800241ea32000440240c800420c1afd30000048036080116f0021c8802402b5a0007c08028c10008b88086088d84002e080023917df00803c08009f5010a288072080061f1e4e9c805008009f70036bc804603cfa800960c12e4000812104c009608002d7009970831e080010101361c802803036c01be262b980268c8cc88001232c244001a080036d2f1fa0802801fd70003030423000f80800125085fc0802a72e654006c080819d0001f4801608012470ee308802a27a56c0038,
  0x50a36800780800b7b0086c880be080260505019c8002044f9800040808ac7000d80804208008c314141482dc08050470089348386081b03100162880ba054de4003408ba28300009c804e176c400050080006d0208a0800426035800feafcdcc00060802395014b70801002139000f213c814004c08006473b3214802408013af0eabc4800808001eb3d648c80be080011b02b560803022d1c001b208001e76ac96480a0107ba40030080121d0074dc802608003a929ca7081cc08002393a7208817c08197cf0006e0801c080654d016248817695fc8c002833f09c002a080230b005dd880060808413000bf480260863c000180846c61000130805208009230f93fc817610708001da070da4002a080c2bd002c48807c134b8000560811c0300361c809a08006a1c5136081a40800493003378806e05b4e400160800f4d002670803008ad411000090800e3a015c001c11a24c0020,
  0x8007d31345b4807808021c1004da480dc28719c0048080083f4360d4803e0c7a18001c080003b23f91080a8080009754de00804a08cd7401b00f24ac004c0805387002cc4820608008590cea38802208052db0011dc80140800581004384801202edd80102035bf400520800b1101b990801e0809a2500164480d40918a8100001c8028080fed70002dc818e08087cb00b86080c0019de0000a4c3824018c080da590047dc801e092f6c1000018803801b5780040080f1e70003d8801e080038b0493d4807404b19c03820811b550004e081641d98e800c408252df000090800e6ff574005e02953800780801aa7000888800c0412b000144d3c18004e080c203000b74805a0800dc90016d880a6290b5c010a061358009a080316700cbdc805408214a9000144804402d5b4001208008db008ad0803408002cf0bb3c880200805e490005488084135d60000608000b5045fec804e,
  0x8004ff0b733080b671e24c00280800239197634804410846c00520818311000618804a08341e9000134802e08033d30018d8800c0c88800044095c6800f00deb98017a050d4400460802327002208801a081320b00028480dc04b6e400b00754f4006408001cd0492b4806c08009494f2c24803216fe38009659246c006601bad000be1cc08c020c0f227c007601a0d0019808000d30d0020806e02bbec003a3d02f00018080044f0263a080060800d8d01e2648014099b8c001054e94c000e0800b230034f08018080296f00e980802eaab404024e0800b570402c881f603710400a403e3cc0058033bdc0026040fd80016080050b088ddc805c0391c4003a031e000056080021d27b83c80be1239a800ba080828100708c806e021028002408002391246c0806608024fb00098c806a03a4a00032,
  0x80477d002f2480c608609a70000a08048080368f01e110830008000a302f210802808016a9196e00801e04d904002a0800a39279a50800c08003d7007428801208000c7014a5480060874980042080119b040df4835608000bf14a608c15612c17c007008055b70042fc8032080edf7000128804e080017b153fc48034094b8df00000c801208001d3a13e20802c5db3980096300a94003a0820cbd0000a880f80801d4b00e998800a0800043080006d37844500360806ceb00f198803240a7940040922f74000c08001af0182048036081d86f0001b0802c069218001608002870cef7c803008003cb01349480c0079824002a080095908b7e8806608002410dd5ec81da6b6dd80272080017f00acdc816cacd88c014408001f302c70c803008084f7013344807a080123701214080480800b1b4229f08054023c680018081d3410003b880a0066708006c0800641016440801e08002650062ac800c08008e11b82ec806e08017c90280108010,
  0x8bdf43000078802c0801fa50052f0806a0801ba7043404803218000138858d88022080067f076a7c802402da1400840d5c840014032e3c004e080032908003590110810030080021d0b0c60802406f20801020b4d240012195af0003c081b3d90000c8801257ae7400160806b5901498880440b8c60029e0800409011dcc8066080fc370045d880020821e7500023c8058080025905cf9480622181e0003c0824e09000508800c08029bf098cb0805808015650116a0804208003591d2854802479c14c004a08006bb019840803c080468102c648800608033ad01a39c806c07963c001e081827100215880d8080e053004208800a066f9c002608006ad2985c880241ba150007e080c24b00022c81c8063d1c02a6539998001e37ad2c000408028df02a0b480600809d2d00024c80420804bbf000b708062080357b006a24808e080d5490008d0800603e5bc0026067358008449129000a2,
  0x35c99004b60800ae795ef0c80a8080ec210004f4839c08003b908005290058050016081f5d3001050805401c2180066080063d00495c801e08075d9002d0080480b499000320885f4f00001c80469cf78000120800355032154800c1b44ac000808006230d5bec801603b38800980801faf0046d8804e080cf3b00082c800a0c8e0800248044200042080014b082e548026ab8db0000c080b449003b78804c08013af24efa080144ba6b8000a499314002c080546b0004b4804608001cf445a40804a08802010000348034080009508000adc6339d000c080046900999c8012080060d007878801824340800120800bdd049614802a6dcda000120202a4004281d548002a080028dbc06c4801e080006708000c50560b90036939c5400120806ccb007548802a823194004401d8dc019ca1259c001808061130004d484e60800b1b002d48816e080079f0057fc8018c429b40080082a4eb00008c800a,
  0x8390a90001dc802e0800b9b006678801405b3c0001808037a90037308006112c6c00040800f950049148074af8ae400363b3668001008243a30005588044085a7b1000100804c08a70bd0000d8803c0802e5b0038708038478480001208019b1018cd4804e0826b37000dc08094082e4d50003a880060298a4006e33d6d0000632260c00d2064f000106044b44002a0dffe0000e03ec0c002e1aec6802300801ee3193c4880183a754802da0b019c01762cc8b8022c08006550350a0812e0835df70003d480340800a1f005afc8048080856d00e43c800e08004435d5a10800670f31c00240ef6b40078d52f14000a031998004e2683bc000e08012530f51a0802e0800125026f1c805409d464003803c3ec00040801003001a4c80480801e13000c3c805a08015bb006d2080080800815091e5080461c5834000808134d700071c8072,
  0x8157c300042080b606ce5c00fa06138000620bc8b3900000480b208000e3063858806e05b7d4003c08010c100238c803422ba2c002a174a6800bc058990013e1cde3c000411648400120800a6f24dc08803007cd58001285f284004208006fd0083a0801a082f3c010e122870037e080332b000ff4817a096ca000100d59c000427fd5bc007207aa48005a8db7b400320892fed000040802e15105c009e080472300b3188076093388500003c806e0e66e0004e01d3b4003408001a505849480200807295000c148010356874002a0a3908000c08007cfa525b080020f1f240082025998000802b018004c0801c3d000de0815808004550b6650809c080d9b5001348802801a7a8000c08005f3017430823408000970258d88498063ee800300800607023f588002c1f9e400360800e09035b488072,
  0x47b82000520800fb501c7dc803205a488000a123aa40020088ca77000044802a0801b37085ab0801202a7b4004208013670037b880160803b030084e480aa080030108003710065190004080023b03834080620800ec3026924805202a8b80026080c8db000bec80420800d790037e8809c0d26b0008a0800f4d0020cc81fe6ddcc0024a08001cf00a314821e08001e70914b08174033938001c08000bf0132908054080217300c2b88008140dc80066081136500011c80640925fef00000c80ce06d7180034080006b07cc808078080187d002790803004c770001837470000300a27e0000c0800c7305f7d88030082652b000cd8801e0807c930004a4802608028bd00992080180801391000b50801c897ac8002a08000b3080018d070e3d00800800ad902b724800601da580040187098001e0809ca3001c8c81be08038c5016d6082f80802ccf033c9080b008fb78500001081a809450000681817500028,
  0x80138100b358812612272402ca080cf5f008838800808024f508bd0880a20800fe905854c8046080040f00a308802075f2c800123cc2b4012a036ab000b696fbbc015a080061f0071d080200800bcb14ad70800aa8582c0044080f8c00482e1314004e8311d80010080199902a168806208038dd0005448046cba798031407391000220baf24006e08001af09d91081664a274c01aa080391d026f10807808003f5019e0080060838de900066c80080800649006f1c80485b95a400820822a8700009080080801327001fc0804e080484700184c8048080013901bc2c802808026ef0009b480080827e170009c480120802da9000bf0801008011ef11c6d080380212000052080e593007494806c079554014a08009fd00483082d812344000901d8220010c0800025080008b1272a9022e0800dcd0018b481dc35a26c004008018d100f3548072080044307fb90800c66be98002c,
  0x65916c00244bf84c0002ad1808000401aeb0004e0805d55005e2c80f20ad2700006083a63f0003ac802a0802fd1000b30801e079f4c001e673e080048080020b0fd0b88010b14ab8007a081ce5900028480420800649004fd081ce083495d000064851c928cc400160801faf00087080d401e248004c0800337071df080545320680024080332f000720802c39d768000a1feb6400d269e8b000480806a7b004680807816ab500026082cd1d0006d4800a08004250045f08006080016f01a57480b024107c0072151420001008001513324c080500884d6d000020801c04051800020800a8b0868648004d563b400060833700080080130d010ff080ee08019a900378c8198080189d0bf51480fc080280300083481b60a4be001040a97a8007208001997c3564802a2442e0000a080020b30d7c4807e08012790022b08002083f24700010c8052,
  0x86977900003c80500819f150000dc8046080c349000438800e02e5dc0004083813100018c80367414980008080099b119ba880220870e410000cc800605b8d80002db867400300800815bfa7ac800c0265dc0010020514000ea185d00024024aa8007808002830060f88082b6202c00b60800eb70908a882800801835146ce88030802818003c30bd90003c0803c0104f3c881b0080020b08004cd01c459008a019e5400901288a4016408038c903d5d480540557ec0058080bed900099c81bc08001611bc9b48006080b91b00a140800e12b794000605e9e8016808151db0016588034080016707aca080440d8388000c0807835001e4080060289f40034083a51f0001a48026064100001e27c364005a080350900067081ea08022090ca5b481ce104820015e083d97b0000dc80521bec40002608002dd00b20c802208000df03f0908024080903700043880a2,
  0x801cb7027b2880780e71f8000e061d0c00420810b5f0003e8800a784d1c0026505df800645394f0001808006a10261008038a547f0000cc7fee80022086931f0001d48044080287507d2dc800a0a759800481861980206080059501e9048106055830003c080ab9d0005e8804a081707b0003948022081d49100036080d2080659300108c80aa4bd948031808028c100b9d880420804d830039bc82f80dd5a40008080346d0031548028080042700465c80060800059080015d0535f9001e0803e0900a86c8008084a33b000284800a0b1b58000252a3e4003c08008c300192480240801a7b0308548004082ad8b000054802c70c034001004a3f4000e0805293016e3880342d3ed0006e083b76100010480160805d31029ef8804e080017f0666fc8216080002f1366208096080386f008e74803605eba8007408003fd348620877e0e3d240014095c9c00060deaf00016,
  0x261c080108080004708003fd043df901d408046c90009108022100614002608009a39660a080600801b9d04aae08006101104007611b8d8004208000d30127ec805a363ff0001a1b615400109fe5d4040a0829c2d0009e880ba080179b0011bc800c08034010540bc804c35982c005402da74003c026e74000c080382100c024801208000b302afd8802617e4a400e811253c033e08000e301be30800a61dacc00060806a69001f50806008030a3017e50801401f378003c08025ab0e2f1080880800653078d20808c0801af300bf1880040804bb3005880800e08163f9000fc4800c88a8c4005a080016133ebb88016534aec00920323d8008e0832a0b00012c801e0800d8b365f10803c080042710d53880080d42e80004681c60006e0800e3b0ae67c8046080232905e608817c034700046802a6700172712f8c0276080148d0050a08026080d51f0018448016,
  0x22da300050080059f124d508012073a5400240f65fc00420800fb522b6e0836608016f900346c8016080036d00559880080800e4b1845988142080049d005304809c080cb6300129c801a08003470051988022080334700a0ec80180800959c8c7fc800208040b7008770806c0806187000a48804c30c6c0002476cc98003607d8bc012c10f1dc000c0839c4100056480020800c95002398805205d57c0008318b6c011a0af130021c080c8d50002388298080c92f001668800202b19c003401ee340012084bbcf000348803e8c7c6400ac08004d501734c80860804393000b78826e09c05400260a5ab5d00001080660803865000974803c0800b3f67375c800c7014dc00282a9474006c080035900792c80ae2202f000302f91f00030080ca9f000c30806c080281f01b4f8809208f0a7b00004c808263d4d0003c08000fb020658809e02450c00703aad24004a,
  0x5b410003c03a7b800124758cc00080800c6100215c80220801ef70093c0801209003c0104026ecc004c03e7b400320adb48026206e4e40038768e74001c08051cb007434809c0fbb14000c46f5b400140840f6100058c8052080175d01755081500800bb704e6f0827808025e1001b8081ea0f93e400840a5fd2700000c8012080013701068080980800dfd00499080ee566814000e9384e800120b8ba6300000480120800949aa2210801808016130102e0803608015430f0eb480060815c1f001948804c08011a707a2b0800cce644800082936780142025fa40174080ba5300027c80440802a6b01024c801208004551b78d080300984c090000108022047d0c004808005997efef480f008442450000e480180802185043254801a08073df0015888096080047f5188dc813c494f1c033e048c380016a3c29c001a0dfcd8000608006cd01055c802e,
  0x38988010421f28001080700f00046080977f002e7480140851a5b000044800a080793900a218800601f95c001a97ef2800c612ab14012415a2fc029ccbd44c00ea0802e390052b880ee0889a4100003c803e080360502c8f0801e218444001e13352800340882c4b000030801e080085d00222c806c083e7850002f481704dae5400180800425003d248022080017b080018d0d3ff9003206b00c001021af14003215be00005e0801625000cfc803c027174001e2a219000540804d1b0031c880f2066b9c0078080017503d8f4809a254160005a08021d701379481a03b82a404fc08054710056f4802066e41c004e100005306cbd880700c535800320cc224001208018ad024b3080340804e370023e8803808707e90001788022233db40038089fdcf0000a4816008005ab00e40c80e62c5df800ae40fa54003612edd00010,
  0x802519000b94811a2ae388003e14e37c013e100360009a08004a90bcf0480560800251087280801808007c900bb10802808002dd02b800800867c9f0008808018fd002ca0801a03b5cc000608382f90000a0807609b55c0072378810002023b69000780961a0022608363d30006e480800800dc90122a4822e04dff8015c1ef740002808003730181b0803c869b08009c0804bcb00324080560800f5b090e5c805e0800f2500328880440b5570002e038ed4003c2105040060080e8bd003954801a09ca1800040800557006d8080360800c2f127344809c0802e9d057dd481700817689000bd48154086f6401e207bef0011417b8f800dcab7e3000200802e2506acf080280a5360000202b76c004208000f1080013d036cb9002a08007b500358c801608000c10800119083b6900d2080085f02877c8078139bfc0018081e6e30002c480f211a0d000f4,
  0x801835001ac880603c6c9800be80b95c002ad0d988002608009710020bc8172080094d00d728805408006a101e0908078c744c0044a8dae5402360802329004e40802a413714007808005f31bf134803c080109317cb04800c0802cff00112c802e08004c1a26870806e26ec04001e0800617080070900261900a6080c7390002048008a7e7ec00820800025148e78806008003f50055688024080d9f7000210801409e3c8002e080230902dec480b40800209a62bc4800cae149400240eb11c0018080082700261c80745d9ee400a20800c9103eaf8801808004492202588088080134506079880149d0a80003c08002f912dbf8814a1b466c024408007b55226b480e408004cf00f1bc8078080097700e9f4849e0bb2d80012b1354c00020813e7d0005f080360802a8900098c80180c3b7b7000004802408030e503a93c802e080085100b8b0804812330000441ef4d8006c0801e2f001420800a,
  0x802353000738809c61fd10000e2067ac00340833e1b00072c804437b85400ca108d500380080095904f0108046080018d01e56480a80faac4022208145430034b0800e0fbdd4004209ca1000280676e00032043fac008a08042d3013108801e0800c77003efc804e08012973f07f080120812e2f0008e48040094f7400a815b3dc003c080124113a7cc802a6fed30001a2b8a24008e8b3f80001809459000561a9a64003c06688c001c08002770106ec802098c68c02c4080010703338c80dc48ea84027056463c0038080033720383c800a0804be5007a10801a2dc694003005441c0028080cd57002334801e0be170004e059a24004a08015d70956c0808808007cd327b7080da3f8bc400180df4540052084fcd30001f880181d81b80066080041b029874803606c6c0000883d430000c,
  0x48a86000020802acd013d6c80220801a6b001e48803010a4d80020080004355a3c880d02a4ff8003e04b944001e080010f0800511011f61005846bab00078030540000c0eb518004a0833dc30002b4808208093a700081083ae0806f4d00083482580801a23003bc4803e0819c1f0004b88030064e3800348a6fc0002a080008901f53c80300801247001614800285af3800060800397a0850c802a08271c90000b880306af2e80012082aab500014c804203a120031008014450324008162766b9c010a0800419129548800c30eb70001c08008cb0020288038090ce07000038800408016ed0580e0803e08ea0a3000064800a18c2700078662e20017a0808003000a2c80f226d24800400802beb018b5880bc02a1d000480801ba70b7c80801208a2149000074806a0455e800381c688801aa08002bd02ab84803025049c001608002950234d88096080011501343480a2,
  0x36a3800480de888000cb26200005a0802b3300abb4801e92bef000380802ccf05faa080f02cfec00036a53f2c01e60811cf500011883ae0c15bc007e0a373000060800a9901b3ec80100821fa900030c800c31db74001e04a250008a02169c0018080031d0048fc80ba08006f10b0568805408fc10000e15c34c005e0800dd500aea880120801e49000bf4803e0805f33001028807808061b500a0b880586d6578000e08022030cf53c8022080738100343880de0808fd500297c802a425f58008a080009d1022dc802c28250c00880b043c001208001eb08003df008aa900540889800048081367900021080da08002cf10649c81d8101a2400bc0800b570019fc80dc080654b0003e480443c96dc0078373f0c030008002090479a4819608047bf00604880120809c6700b5bc800826cbcc000a0728d000080ea520009602260c000a,
  0x3cd3400ae05d8c000780800d555ce7b0806ca88a3801842863b0012c0801e2f0ccb2880a808117a90016988018080005908005db04f09900140804483015fd0803408002c5d13ad880262cb8040012359c3800340800fd3008cd080920f10b400340802ec3031bb481269172f800fe14c10400ba080151f003398803005a178005ab3fa5c04ea15cc00017c0d96480034085620012827fa30000c0847e970001188004080024104bed0802c08350f90004788004953c700032080228500a1ec801c0802e2d0152ac8002224a1000120810b9b0009ec80be080058f09add0802a080240501a31c80bc097f54004827f20c016e5acf38003408001cd7dcdf08012080463d02b9ec8002080abfd00cd788004080b839003540803008329e10001208062080800b001a2c803c5a49fc000a0813d0b001b30803c1f36c8003c080045502ca60801808033730062108024,
  0x80010102163080920802dc501bf94801c0454ec00326cdfd000181cc54000460803b5301749c81101a470c003a03b82000f008000fb0a14c0804401a0180094080098f001a70812c0801567004158840801baf8001e05337c006e01bc1000728c921c01180dc02c000833d304004208004eb005d888024041920007c2bdcb8001a1c1e94003a08013d5041100801408013f3007678802a08a29410000348018667244004209e923500001080060806b2300024480d00620c40002080023901072081b02e5ac00006080277304c40c802204eb7000083b7c2000a008303910001e081d05b738000d208006d307ea6480d008003010085148128024d34004c0d64dc0054852e34001408001010138a48010081d9b3000e1c80060800071269c88805a08018d90f5f64804808571c000cbb4814009c1a27640014,
  0x2219dc00ce08004a90458f880400840b2f0000d88036080033b012ccc80a4080123726297c80ca080540d01749082d631e3cc000e08001b7326788804e03de94003a08000352d1ab8802a1ae314009c08011ab02a5ac807a080085139005883961258fc00220806409004098809808002a13510c8805408022090016f08046031d64002a080006508001b7029a91005a08354af0003848002080adff0002388042bcb5bc002e0863017000108800e080166900344c806a0d8ca8003608002950b8a64801e080fc730016e08002728684008e0800481014c408062025f1c02ce66e3a000146fc0b8004c0800107038b20804e0800503013f8c800609038130000488032021634007c08041b7003a448042080006daa3568813263f2c400fe019738010808032c9001d7880300802d890011088022080080f0689f480c2037580009a08001071cb84c809e0896d2700005080460650f400440808c530050e480a6,
  0x803c010003b4800c02283c001a5dd298001c062b80000c08040df0111488012080a24700231c80141d50ac003408dafd700003c803c0808e2500918c805c080013d67a954801208018c11bba2080301000013bb0000801608024fb0007bc80020571f001fe6502cc0078080ef9b0005ec81489f70a400803525ec0478081006f0001d480560802a6b000fe8804808003fd04611880704234f80030080122b0089588012080509f0002dc8042080074f0800907002041007814907000d2080157f000d748068b22674000639ab10005809b3a0005c082cb6f0008a8801808a018d000058802406bd10000a087595300009c80a80830a6300006c8032db7a48004c086664900009080380800a49081da0809606e4ac0006065018003a089034003c080023b0b073c801e08000f101ecc0800e08009890afe64805808031ff0576fc80e408005953eb77c80186086f4006c080003508003d70812050018,
  0x14725c00462000007361218802a02b5fc001e0800059080009504a539005c0800e75004b20801e0802afb06f634811808007c30d448481c40be0cc0012029488008811b5a80002080080f1475e480160800043154e4880060a3bcc008c081044500018480246a52cc004c08018710083048068022abc0166080059f0351a8805ca1c950017808005d5696180802a08001df00c5f483800802e7f0ad51c801008f454002c4558c4000c8ba7a4001628bf30000808005931c1ce080041099f8000608bd94000e2c4e50001008023ad07431080020800a6707396c803a130d5800780805f4700043880bc0805eaf01615080721c457c012c033fd40168092a76300002c801604b58800602dbb0802fa08015f705fbec81ec3b9c940038165bfc004e0800abd00a8e082400cd8a0006008018770271a08052080368f0125c4800c0bcbd40030,
  0x52430000a0804c1b00059480ae1f69200036d9e9e40140331cfc00600808a79001c1c80ba0803a1500a40080dc28c458006e08166db00031c81186b6e14002c080115f3e3c8c800608a76ab000068815a08005950c6f8481b204f04002a40811a4d00061880500803f0b00327880040802975003f90802608006b93be694800c0800cf763188c801c06be44001a080556f002e00805208001eb049c14800e040040006c0804df9000328806aa8d6ec001e0da47800321830dc00ac080b131000ec481ee0800d8d0b7f40813e080d16900021481fe0234c800880802f4b0010088032080050b266d2c80162796d80054021f00004e06d5cc000601a268005086ef7800060802221009244809a08023030102d8800e0802921001e948058080042504446c804809643a500000c823008000891204dc81d403c01401da081cc81000220801c04a3e8001201980c0008,
  0x468700016080908b00066c8026080f0a3000118803a0802f5101833c809804fcf400767c89d801bc095bf9300003081700cadf0049c084867100007880f80787e80054121b40003c08176b3000148803408004075869e080080800851b73c50800c08027c106e0f8809a08077ad00291c80843054e400bc0ff364001608007c39ff678802c0802c35000680801c0800df300166880060cefdc00f20c02d8000a0800049047694800815970400a004458c00720800515014970800208001910a53c4800a029598007408051f502db9080d606c204003008212ab00008482780828f630001dc806008033eb0022c480a8080254f0bcaf48052051720048609ce0401b80cb0a5d00000480040800c8300b13c8050083601100045480304015640018ab7414004c30339c003c0829ec001e30ba60000c0aa0880008a79c4800300800a9700b2d88024,
  0x80006713a1a082e808026b30006b0803008072cd018730801067c3b0005018d7500034a178b8000c0825ef5000330803e01b9d40006020b480028043e18004808036b9032b08804208496c00ba080160f01fc5080184b1260007e05ad14002424e244003c1d97b40012080017f36eb80800608009710093b480680f6aac005a0800283062c90802a0800eed051784846805872401c20800d5500305880520ed6fc00120800b5d0271808048080238f000e108014080102b0f020880160806ebd008eec800608000ad08002570be53100060801039020d84807809a6c0500000c802608000fb0207e8812c0802a2f025d90801008025f7008c7080060801a03012cfc80300808f3f0007ec807e038418000e0803095000b1480c6080006d05c6c0801e0801a110021348028080026b0384b480120803acd0029108018080095f034020808408001a300a308804425a1d0000a115494000c08470ab00015c801a,
  0x804f85002568800673605c0006067b9000060801885051f54801e080d0810007f880180800223071268803809ce7800940d95c000420805f990002ac8036420570008c50f0d8009602ade400180801e8906de04801e0916ba3000020800c12a8c80022079a3400b6080044f008d68804008002cf01be8880063fe544005c0a208c001608017b30615d880a8080085d008ad8807a0800053080006599f8e500dc080349100e454809c0800d3d005eec814408047390008dc800e129f70004229d1cc00400800ad9003f6c822aa737e8047a02d8740016081a73b001338800c080010700fa80804420bd68001c405540001a08057c007604086000568cae6c000a0800e1d002be0800c0800c251a77c880444565c0006608003fd03ec7480b25e6590005614048c00288552f4002408000c508001df0f67d500360811395004b60806e16a66c0312,
  0x15a72c0016028de800c858c43801a482f87001da07c5340018084764b0002ec801608002230b09a0802608048cd00b3b48004080ab1100068480840807b5f00033c802c44d15400284f779c00c0080570700666c8008080491f006b84802205eea8002408002f50073808020080509f000640858e05f6e401560805ddd0013a880465b9ee4003608286af00018080542eb67800ec080016f133900802a08001610166348058263364001e0808d5b00f54080180802d8901a8508042465ccc00020d2118000c04d6f0005a0802c870016ac80100801b550035c4818c08044db01047c801201c620002a0801ba7000ccc80682f1bbc00066de79000288ccca00030080336b00090080120826f2100038480300800a8500fbc48056042f7000d601c95c022a080224f000a9080d8080090701e560855c0270d8000e08012c1027e2c80ae01d9f00004,
  0x291d800bc0945100064080102100100880080811fed0011a880dc152700005c0804135017a88808e18636c0038d7111c003a0801fe70405a8802001e3e8002820b638002c082f6470002e0802208029d7002f7c802c06440c020a2722f0002e4de7ac003c08000ad04662c804e0663c0000608003e500ef9482060807c310001d881387a5018027408030cb0029d0803008013df0559b0805c08050c9018d2881206076d8001833ff88000408020c30d02c0802408029a7024378800e041b34000c08004cd06ca34814a255710009a08017630012248030034b6c011608023f9002f308004082ccb70000a8804a0822553000c04800a2db6400036057444004808003a9080081500617500420db240008006bd4000be027c6c0192023fa000e40801d3f002b68817616517c0048147ee400180801aab0849c4800c33151c0030,
  0x821e2f000c4080220803c0d022a94805c732e14001808001a3080023b02824d000a0821029000300803e68900c005a028ff00034080d7db0005e88044083a5470000a080040808db500031880320809acf0090dc809a0812f010000c080560803eff00eb6c826a7429c0002808111e900189087440f39d8001e08004c108007130049bd00480bc3dc00300803121000eac8006080a0df00e37080380578c000241d1c58002a0800047080007f0dff550024080490d0429a4804c05a9e40068080187d000f1c801e8787b80034064d700026111434002406f67c006408001cf03c53480260800e5d2950d8806a08021a106771c80420802e2d006c908042080167522f4348008346724001632c85000308f829000383779c00022080b201004d7c828401d56c0060080123100fecc801016d90400440804eb3000aac81ba10ec4802a204cd8c000608161450005f880780802ba903ce088028,
  0x457bc0014080b0cf002494803008009c70ac10c80160803d730263e880440800c837becb08078080c43300104080640800eb701f428804a080ec5d0060dc813e109bc800160b70e40006066d50000c08187c9001d5880c654f36c010208003a90cde488048080002b08000ef091489019e0801b83077e8c811608015f701b770829a750c64017281064800aa0257b4000a0836643000090800e0802a4f000a24800a0800a8b0047a0803e08009a332e6fc80e40811713000cac80480800af11f489c80964f6e20003a421e9c001e080354100123080509a3870006c0803ba5002dc8800a03e97c003c0eb3d4001e0816b1f0000f08012042a4400540809b6300be5c801a0800f250088108178409b00043e08000710220ec8252021ae0001208007e100d434808a08001010dc758800c4351b00006080299b02c0dc8042224a00000e0801dd70153d480540555c40048268fac0036,
  0x80063d7bc37c801c086abe300003c8230043364019808043eb00fc7480165e63200018ab3ff00072081f3b100072c80020816fd9002cd8800c0a5850002a0281d40004052d94006008d1d400300804e67002f04800c0661ec00bc173e7c0678080022311338c80360b81a800160801e01087e04804e080125f0a560080422ffb14001e0876b230000c0803801cf3000041a959800562fcedc00ee080017b0e37c080da704af40030055144001604b00000620800a9f0928dc806a08004b102c3e8800819a788004619a5740096c2b1a00006080157f00219c8038035bfc004208000bf08001e707d6e1008a082adb70000ac802e08047cb0081f0816e7915bc029c3c86b401ce07a080011236b88c0032081a35d002338800a08683f50000e48006080d259000ca880900825429000318809e76051c00c008030fb0772fc8148,
  0x6bc85000240294180042cfeebc005608059f30008988018080763d00fe9880760444b4001a0800e9551e6a8800c0280f000360803419001ea4806a091f5000ea0805b670064748072310d2802e846dbc8022e080399b03440481260806d2b0008a08038113050003604a32c00240368bc0066080e12500475080420a906c00ca08000ad08001df1da2b9002c022940003a364ac4003c0942957000024815008004b10049ec8084adf73c008603c6a000309598c0002e0863d0900009c80360804a57008e38801a38c1dc001e0acff35000008801e083f62f00018480363fc020004e08035a1002a4480a82de62400d6d27bd800b61c3c9404d20818b8003608017b322c8e480740823ac500010c8018296824000a0fc5a0001e080020b06717c806e0800dbd02a0b88024640e40000c8bc4c8001806c8380012,
  0xa22c14002e080004308001f71a8831005008140dd0018b08046082661b000f3c803e081b00b000568801208007372f01ac8078061954001c03d76402cc08005d1096cf484500801bc500e71c818c0299a400460cbb2000440800833124768801208009ef190384800a0800be9499da0800208003f500b4448076080026b2bd8b08030589290000c1f01580030adb1580092245f84005a08027550676c0800609494f1000014800408041f300564c803c69e1e400060801813181fc8805405d180002604f00400160801505094d88805a01b504001a08009e38340a0801c19f7b8001e08103370054cc806802505401180ea8f4042e1554b0021c080d709000c38801008001750762a880721a70b401dc0827157000df4809c08001750437e480962af0680088029928002a08078770149ac80304f0f74000806455c00060b5d5830000088018081b60b000098807c,
  0x3057000e008008f9006010800a0806571004674807e0808a490005a080c80812c710028f0807808012790083e0805a6638d400c008005951048e484a4081619f000514822006eacc009039609c004208003b900d680802402b188002c01a120007c03412800f01ab2a80002cb97ec000c02d254000c080b9ad0011148058752994004408021e9002684805208020e70e245880243af5300036080ea2f000fcc800c08ae9dd000054803002472c008c07f7cc000c0c1ed40010080041b00d494800c08016e100153c8002204a60005408163d90008d8809608003a10ee47483c40803dc102412c843824357c017a08000c117c460805408f8b19000018801209dac400066d7598001a0809b93000274807e080017502ba48801851fd580030a1d508003a16cbb400300803d7b00057c802ac36ea0000e029bfc000608003fb0696b88036,
  0x800067080015106d44103b6030314004c0800713003b7c800e219b60000a0800ddb01356c8014080179f01049c800646ab28009c0795a0000a049e84009c0805b4b002634806e98df2801ce0801c2b00f85480d80816589001c6c8066080025109eb60805808002cf01131080242e7418007e0800c8304b47480543156fc003808002770752ec80a208003590096d0801608010790162cc80307e117c003e024908006a0254f400860f9a1800600f33680022080380501161c803008001df0120cc81280802159003664812c3bc68402d0081de8d00011c83ac0624cc000c08000fb08001f302ff95001e121dd0008408000970800209157699003e0801b91028d3c801e20ce900046bfda5c00300aa64c0042a1a420002a08790af0000b4803008009efd34d248020053584003c170e94000c0801505001b2c800a0800a63002178806c,
]

theorem S0 : RSFrame.seg 52065476000000 52065476997412 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000504110410144150445510455154414515115515145555545554555555511545555545154155451145545555545555155555154155555554515555554545515555555555555555555554555555555555545555555555555555155545555555555555155555555555555555555555555555555555555155515545155555555555555555555555555555515555555555545555545145545555555555555545555555555555555545545555555555515555555555555555555555545555555555555555555555555555555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065475991808 0x0 D0 7544 = true := by decide +kernel

theorem F : RSFrame.finOK 52065476000000 52065477000000 52065476997412 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000504110410144150445510455154414515115515145555545554555555511545555545154155451145545555545555155555154155555554515555554545515555555555555555555554555555555555545555555555555555155545555555555555155555555555555555555555555555555555555155515545155555555555555555555555555555515555555555545555545145545555555555555545555555555555555545545555555555515555555555555555555555545555555555555555555555555555555155555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065476 * 1000000 ≤ n → n < 52065477 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065476000000 52065475991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065476 <= b) (hhi : b < 52065477) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065476 52065477 RSData.cov b hb hlo hhi
