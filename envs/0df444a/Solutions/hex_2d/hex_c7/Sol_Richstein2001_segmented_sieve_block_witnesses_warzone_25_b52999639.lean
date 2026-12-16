-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999639
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:31:37.573495+00:00
-- url     : https://prove2.me/submissions/c7462af4-db45-4dec-87d9-b3042587544b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999639. Every even n in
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
  0x80138706cbc4800c0800199080076100a1c50014080276d009d4c80de13f780005e0801127001a948014084034005205cd7800480800e351a0aa8801444f540004e0801ad701a8c480de7af43800100819b35000138803c1cbf90003c0801a7b143fb8800e08000e9020734847e08001b1009cc0834a0800ceb0061848046082e0c1000720802c1dbc1800283a4fe8004246a73c004a08011ab0030a08052028884000c01db7400380802309003e3c804c0806a0700117c8032083177d00081880042a19500078122f40000e1a8bf4002a0803bb7008270802808000b308000df076801009c174be8000e08136f1000f1c80720800125157498802e0d1d9c000e085b46500013080160800377a510a4803603aab80026080848b00e7dc801608000e9212940801e0602f4000e086561500005880160808ebd00029480021be8580030073e38007808002f934fcd8802a1597dc154e,
  0x802e9300132880720ee2f4001e0b4458008e094854003e0803c170007f08058057c60003e38d37c002a674dd000420800c9d00260c80180819be9000544801c0815901000804801a080017f0669d0813002dd5002e208554d700003c80de0344100080080b76d000730801e0876a050000dc801808000f108001f3013a3d000408028070087fc803897dee40024080134f00a564800408039ef0014948026080e071000610805a063cbc01420729d8003008001010228188050034228001208c763f000014813627cd38000e080221b02492c80100806caf009bdc802009df84007608007eb006720801e08005b335be84800833565407140e833c001e080d96f000230801c080002b173a488006080bd1d00018c8074098bac0022080220f0363c080c2080166d002d2c80220846a3f000048803c0817e4300018080200800d2b2b58c0801855baf0004008018fd012090807808006550bb0208012,
  0x95b2000180800185060b1080d208aae3100006c801e085af110001508194032c9802b00dc0c800bc049c100022859f14000604c5c0002c16bbc8002402522000100be980002402947800840882300042080020900f4a4803c08025d9014d9c8020a7e57c03dc080d12f000d74800e494720000a09fa8c002608005cf008d408018033730004e1f69c4001208003e5799eb080ac08005c91bbb08801e54ee14003e0801ddb0d09c0809407369800120802b9904365c81a67fdfd80276295afc00100845ea100005480060824a1900063080180801e2f001da0802a080d1d5000ce4803207f198002a08028ed07f2f480161ad46800720804f19000a5c802408007730068ac807e316c8000264b647c0042bd24b000900b1970004c6ffd080312032514001808000490da0f4805a090c3d50000308014,
  0x33eaa0003a1ff71c0048084bc7d0000b48050d7aab402500d92540096022ef0001a042e5c00c42dbcdc04c20802e9701adf080201fb790000609b24a9000014803608d54800181b00b8004808005f300c238800a080011936ebec801e080ee63002aa8802a08004eb1623b480300318e4002a1129e0008a032b2c00c2169268000a33c24c009c0800b7b41562c800e0b13e00060b07020002808002953f14708020080642b00bd7080060800ad9001cb4805a23fef0008433e258004e0800557051434804c080064d00f2f4838a08001d3027600800208018d1000a54803c0801727000ecc80340803899001764801e228720000e2439a400840801693086434831e7da38000100801bd903d6e0802c080103f022af8800a99ef4c00180800ed104db2c804408037ab00a7bc805406b624005e01a4a80038032a080064,
  0x800a9f4002f0800e4b112400f0080045d00c80c802e2a595801d6080285d001574826a238378036470413000de080078b004044800210e830001008000471bdf508002291154000a08009ebbf3e3880140f2db0008a09c0fd3000014801c02b25400180802a89003b64801e0bf718001e081e7c0030081363f00012c807a2e3ce8004e08000b308002c5025c4d0036183740001c2e5eb8005606dce4000a8866c800322163640006084de800228277e4003c08009c700c714803e080001f0a1fe082ec571068001a5c3e84034842ec7402ee08436490000888088080048108006550047b9005a0be26c0036020d18000e0809ded001b2c80720801c8111d3f880280436680008036038000a080ebab0001a4800208003470d490080462f3ed400969590b8001a8ee0d4000a080827b000300803e17b2f400d2,
  0x801093007170802c140918002e08f408b00003c80720800f0b001488805a42cc6c00120fc000002a08008f5ac6bb4800e2360b0002e08080cb0078fc80420800607002df0801e08008e9237774804807f8e400060802a5f06df0880140803a630004f0806693b9bc0004080f7f10002c480d2253bd8006c08001911ba56083327590a4026208009a3007878808a0803f8b00072c800e08004450075988006083e6ab0004fc805e109440000c084d01100004881d4031c80010208b150f00003c804a0828bb9000c98807c0804613024b108006080bcab004134802c0801fd300343c800c0800cb50037b4805a03a0c0001e0802665000adc8022a0674000e608027550011cc804008103c3001f74800e08007cf0174388006082bae90001fc8082080018d08002090156d9005a08b6c35000024803c09ff54004a01d4880024070fc000480811f050009b08040082f8570001b08018080c4b700378080320257b400a6,
  0x3ebb240032d907d800166e22cc00380801a8900ab6480a00817d710005f4800e080545500e890800c08070bb0002188028080aa7100cc78802c0800d030017b0801008045ad017a3080180801607039000801808001af0c7ef080e408178ed00025882c608263030004c483ac0800025080023b40d2ed003c0801ca5002634802cd09d5400120801e3d012a3081360e74a400240801c8100af4480240800fb50071dc801401db9c005402e02400040802d1d02930480c002075400600801db301449c800cdd33dc000808028d5000794803c05a33400120805b9700ab28801e03df9c00064871b0001c08000f10ca488804401c75000040800cb5002808809c08001eb06e370805c0af918069681d52c0174906f8c000a080092b022470800c03c888000c080018d00ae0080181c8f30000cb4c19800480806c05000588801408006ad004300802a0800bcf00a8f481022cd088001c,
  0x95091d00001880da087282700016c800a08b110009e295f540012cfa15000d80805a13004ca082e806ddb003f408010c1137298801e08286d50008ac800208030550008d880060800acf15ccf4805207b9a800720802363003294805603cc5800182410e800940801051080a30801e080024199e0348012043170004a0801ea105a1ac80048bb78c001808022630426cc806e08e1a8008a462c74004093524400d2b0ce500006025e54001208002517585208068080e101000d108084db3d1806c608010b101b52480ba08038b7041338800408014e3001ec08006080014b080034703fded004e0800551004a58802a1db854000609067800d408000df080013d022fd100100822aa70001508006080f8dd000144800608056b10026e88044081de9f0006b0803c0aa728005e0815f53000aa480f202e55800061d293c001c080050b09876c8006080cd310002e8801e31af1c0060,
  0x80c97d0003d8803803d708004c0803e4100f690806e08001670800241075bfd0052080044500c93082d0027ed001e808003df52a2608130073b00005a0806dcf004fa48060167934007a0807d9f00b308804814a14800b4080069d067c60821c080c1ff0004488006080036d075cc4804807cbc4007008913f10000fc80360800017269e80803e01b134002208012c100204080a8320f10004205162400200803c9700206c8012891878002802b3f8000656fb1400440691ac00d001bfe4002a0800815031cb08038793540007e08043af01ec14802e08002f51fb378819e080031d00a3448450081251d000edc803c047244003e0392d80054770090006c0800d8b038f98801608005992789c4800608014b10439e0808a0800b290768e4801414eea400606abebc003608009f50d55f8802810b0d800668e84ec000c080d099000da4800808007b500d444805e,
  0x8002652436d8803008020ef000fa880060800259418c5c8054096f4a100000c8006080055d2eccf8807e064fa40024080202713608c803c08000d308001330182f5004a25ba18028e1a2eec01620b51780354080690b000fb0800608024c50085348034080b3f90005c480120817ca1000168801201a64c002a08038a7000d2080360815529000fcc80060801d5304a808806e08078d30089e4803c4535e4003c2661dc003459e224000c0bc6dc001808560e9000054802a080013983d3a8802a08009c700cfb480060801b2500bf288042636bdc001802c61c002005cb84004608000c508000ef08c899001e08002a5086a9c80442b77ac00d6080d71100013881dc0aeaf001866055ac00460814953002358809c08000bf0caec080684e2630004050e4d000440afc58000a6f70d4005a0b32e000140752380048080c7a5000188802e03213c000c0800115308a54804e,
  0x803853000d2c80a444fc9c0040080017f00a074801a0800a1f00c0a0802aaa470400525ffd78010208020c507757482a003dddc00087f47d4005e05da6800500800aed00338880185b51e8001008509a50000a880120808ddf000cb4802a080024b0063f0802c08035dd0343e8800c0800287009c408036036f14001008003d7073adc801408dff9f000014809682ea6000180801d2100439080100800779034ad0807a3704fc00300800a610398b48012026e88003cbe9de0012c08000c1038168836c2328b0008a36730c013206062800fc099e8000220b4c3c001208435a90000d8803008003cb1793288014080025f07f99080220c6aa400740800b23031a9c802a08001b708001bb07a6b1009c08076df0058d8803c08b61f5000020800404e91800121a5f2c000c3d36a4006214b1f8001c08a09b1000060801e1ce98400600378b4001e,
  0x800a39001e84807a022dc800540804e4f0018d081126627b405300c1f0c000c08018fd00437c802808296ed000174801a038e10006408004a900b4188002065f540034083343f000864805c081075d00181c80180801db30c964c800c1e779c008484016c002a080363b000bc0801817d7900004080011b90ade8803008009250048a880b60d310c00e8080340100a25480800803d3f000f94802a029ff80022080aa5d0002c4802a08000b508000e90b838100440800e3b002e788016080fd0d0003848014080a3a50003ac800449c0a40080bf3fd401f6080002b494cd0867808002cf2a7740802a080094300186c801a0801b5516b478800a0802669000a5c80329fb5c0000403520800129ccd2c002a347ac0001a0800b930026a480363ba9a00012080ba7900652c80120b7038003608afa40082094e253000018800808006170e87d880304e04d8002a58de640004,
  0x8001d32adcd48050021d64002e0801625094068801208001750bb7ac80d217e47000ec21e3f80016080c3bf00021c804a080045d746d58805a8a06440162080074b0048e081d2163614015008353330001a48062080008b0800611019da900700800043687978801e0804997020724806e0800fd311f62080760381cc01ce08580bd00016880a208007093534cc80020800b8d0186d08078080017f20ae2080940846969000048809c08280f90000c080e65ead5c0006080bf7b000b3880cc08001cd0df2d0807e66ed1c018c225614021c070724006608002bd620dc8800a0813adb0017648006031f68002a022524002c0950a1b00002c8040080015d372e34803205768800840806155003980809a220f5c0132080af13000ac880f80816eaf0022a8819c578640001209d43cb00000c802aa8c618001e08faa6500003c800c08000b502e2248032080031d2baa1080462ce6a4002a080184904dcd08012,
  0x8fda8002693a9dc003a0800a57004038803cc0f6c00098080161301003080160808c8900132c800ed7b808005a08002d701af8c807c079bfc00962b67d000b47c8348010a0801bf700bd7c8106079e7801d40800d693c2dc081044accd8002408036110757f080b832310000542943180026082457500006480641820f4001461984c00785218f4010e03061001bc874a78006c080013d031ac0803a02bd7c003c01bbac0012080047f03c5d0800608391d500015c80066f394800083950c800a008002930294a882a8ce45f803ae0801459041294803c080a09d00a0dc80040828cc3000084800623b770000e03fe5c001019bd74000c0800a7b0cbb1480021a0498000a79892400ce08c0e230000288016084330100009c80840828f31000144800608041590008e8803c08077e1009150801402bef8003a,
  0x95b3b1000028803c2487e0001c080002917bcf8829addfd84002457240c006e080565d002f308012080177b0056bc803608002cf0a3180802429d418000c0800ec303d22080a80801433144b308016080011508003f502c93500860800f5b0e487880d60a9107900000c8014080e4af0020cc80480803d3302ec34803008035e7000ac48018080e37d000b8c800c08004cf002eac800a08001af008fb8801208cdcc01020807a4b0004b080080803127000ac0801e089a85b00005c814237ed8003ec0802543000718825e3ea8b4004007659c000e080092f3a1c50800c082ad49000b68801c08023bf0f3f008038080566b000ad0802805d540000e9ecaec0064080094f00258c8098080121f064f3c801c15ef040020080020b03efe480580a9e3c002a4e7410000869386000a0cde4e00024045ac800920808dad00229c800a0800257024ea0806e2c63d400e8023f4c00c8080ffc70007b48016,
  0x2ef328000c080538f005660801242946c000c0850fe900002c801808212e700028480220800c0700525080c004a250025808003370fa5c0804a08002a508005990095b500062fe660003a0806661001614800c184f2c002c6e786c00b808008cb008394806e0800a5700611083d6080116300303c80ea047f70002c117958008a08049e1000ba4801876f7e40004046df40074080124712aea480a601ccc8003e0803ad50005e480100343d4003e08000c127dd00807826a4d00052951a2c002a08007cd001f08803609a06cf00000c8038159c0400a60800089080018508ff7100129ef1b40054090c0c005608003cb014218818c082e19b0001608088025170004e080888500660c821608000710547f8816e02724c000c08010c94d466c81400764bc001808090c001e0802063081b98800608070c3000adc803a033ac8005402a78000da0492dc005a,
  0x99c397000018805c05203000406c339000180804549000540803c0838809000318804208007c356ceec800e0682a8004c01c4700090044a3000062bf6a400120801c8b1422c08020080023bbfd2008042020bfc000c0fe65c0064cd020c003033b904004e0723600066080094900279c8020080b45b00040c802e54082800360800617082fec800201b358003008002f590f1a8802a0a5e8c00904ad3d40202353eb000240423a8001e097c117000024822a5cdc3800fa2b812c003e08009850321e880a001f7280038080079f010fb881540801ba71fea50800ec37994002e189c7800680805c4b001828801e0319b400781e59a4004c080151f0074f481d64b5d9800a00800d3d08de28804802d918000634464c000e08ac417000020803454f9a800120805c2f000cb4805c028ed40012,
  0xaa10ec04fc08015050010a4801409b1f40036080ae8b000830806408006d312b65880360801567015a44800291df9800160b1084000608000d315ba0080a204428c003c080092b2c4ad4800e08007132437e8807c100001f0800049b58a5100aa11195c002a0310d800280800b1b1c91e8801e2a25ec0048804b4c0024114f2400060d1688002608011a700406c80a6082f62300018080140800d2d0029a881800800a7b003f88825608000c70c150c8228084edb50000cc809c084ac2100039c803e0802ccf004a3880120aa86c008e08211b700007880084d67f80052080040f01136480c61e208800380446980058037038009e0804a6b029dec805a08006cd007d78800a89dd5c0080082a5400180800dd50ab3f4811a0e28e0000a08062fb006d5c801e0803d6f000e70808a08ae4c004408002dd061274805a0808233001400815c56a57800de04b0140472,
  0x805cbf0104dc82606945bc00ae0800b111e4e28803c04ee20000c195e780076356acc002a304ab8003057e17800060800e0906da6480c008029a10204cc803ca90a4c0002080715f00656080840801ec1000e688064080281f0178b08012080028d0179648024081a7970000e4806608009890417a8814004f1780048080cf61000a1880820800f6728bd2c8020072454002e0800d55005208806611e9ec00d20800c5f005b98808a08138ef00012c802c043124009c0b84d4008294f89000300801ec700bf10801a08000bf0f96c481e045a8c4018408000e5080058f018cb50096023ec800ba04704c005a0803a1f00cea0800c0345a800360ec13c0008080c7bd00074c80a026c90400603eb04400b6080485b000460802a0800b9b004964808e150c900026080c6350004f480301c1eac001e083c7db000488803c070210011a2fe4e401b0,
  0x99ff67000018802601b1fc003608005d10184f081480800185019740805008025e1001a20808e07e12c0032021620001e0801ecb07c1ec801ca2c44400e4177b04002a080253d000b7080b604b5e400a0327c3c003c086b38f0000548014083a28f000044808a08035d501127080a80801b3b076de082ac0656680028080089b00a36880a8020718002608611770000dc8016080747b0023108008042c2000a0080051b183c608030080110b011f4082c008008211e31c0808803cf90003c3610f8000208001f302c5248004a5b0dc0014557cfc0054029b7c007ed64aa00082089a5e900006c80262395d000701296f0020c1379680186127a0c005e1401300030080008301b3f08036038d6c001a08684e9000230802239318c00420864757000168808c04385001a408003a97924a880341dc4c00012080010d3b4e9480b4,
  0x16ef48000c454d400050080098502b2a080540fb2780018191a58007c08023dd0009308050080055701033080eeaf8c3c028a0d5ac000660800469ae0d0c80288fbc1402c40fa8fc0162088126f000048800e081b9c10002a4801803eaf400480800ddb01157c8022080133726dca880180a32a80032080710501dfb4801e0803feb02c75880600800fd3001c1880e21cfa4c003c03873c003613ef000038021550001e0809737006bfc80b408000c508001331cc995001814a674003c2d2d34002e0800295027888813e0803a6d000a2c815208002d71154188066086fbc0052b73af8002c079100000609827c00780af84c004e0898d8013808023bf008d088202b29e8400428ebb7000060802f0503a9bc8054b286b400a44896a4001e0803e63007c7880340807b9b0004b080d404592801480246a80048,
  0x80010f73764080e0024580007ecf84040010083a27900012c806208011a7024ee0807c397608020408009230dab2083201f6ea0000a04e144003e193b100028328980007208007ed2e1a24800608000c1099b1080140825a2f0002f88004080018d5936a08038083af510001908004053bc80024080063d2c772080300807a23000240805607e184007609daaf700001880ec080037100fdf080a20818df100010480126cbfa8001008031b102dd68801e08009f701238480325957c80024b799e0004e0803d21002a8c80de0800c2f00a208802a47dc14003a080011508008db00ec410264080452b0024d8836c12cea0009c263b9800ea08047b10032f48002080018d080023907e4f101b00a2f627000010803a0825b4000808023450dd2c4803c080134f09eb648018080006d080042702e67d0024336fec0078547b7c007008325c004807ee4c0008080004913b8d4801208000fb08001fd04a3990028,
  0x800c958a99a880b4080156707467080360800371bd5364808c08e449f00004480cc0802717004774853a60ba8000041b8bf8001e431fdc00120803a310058688014080094f001f30802e080b31d00180c800c080759d0044ac800e080c18d0002e0804e03949c002808007510a59848056080028d008678804841efd800280800a1f001ab8800808012b9008f78800a85c29c007a17c2d0003a080da0b0002f4809c21a43400260806989001d4880280816d800240800283089f408032080017f00a91c81c60803b53008e5081ca080010d0485bc800a08006a1062e0880020800bfb050b9480820830b3f00006080f008003fb19194081340801c2d003a4881ce0282340024080085300bb7c81da080092501d5408016080abd700bae480360800119080018509e92900660802627000fb4800848ee3400486e72ec0070694e9c004e08000252699408032a184d4008e0800edb0392408042080139102eadc800e4912600070,
  0xcb18f800120bff4400540806377004c4c8016080025111cbb08074087c13f000028804e292aa40040080285100c2ac800843ef2c018a0e9328036c080033b29d150804a08c9c2300001c80760d1d9000065c04b400721458000030080017553322080120807d63003a8c80200800d4f009434800c080035f0049b4800c08000a7060704801e0820dbf000890801e08000ad027184800603ecd800460b886c020c01e2b400f65b0e2800580801f0f0364f88054516720007a73f1440012b7c6e80024040640001e2e8ebc0040a4ae7c00ba0d0530009c080098f2fa52880c25ada14002a0805ffb01b800814208021dd00401480620800047080030103e96900300800e87002d38804c085440003c6e11980036080044556d66c8006080a3210006f080680800977003a008046086759b00006c8018080804700ee44800c088f8df000024803c0800cf726f9f4801e,
  0x801459112a58809008e98c9000018806e03ad24011e083c3fd00066080421c34dc005c0d312c01d4810844016208015b5018878819eaf64fc001601c11000de08042e300051c80303d76c40026a67e78000408009ef0074a0803238800c003408d06190000848168080322900156c803808054130009ec8108080006d021d4c8102087880001601c5240060080002b080010f0ef485003608008290046088006081d30b00198c803c04b99c00b4080044908a80481d01b7fac020e080002b08003d112a9810026083d7f900034c80169ca338000808046cf000cc88004022f5000020800089132fac803602138000720802a83000ddc815a080ac9d00049880360803a270019d4810e032a60001a0800b1b0d31d48010080026901224c803c7eb0c402587c50e400420801697051360805028b2c0005808b5f0000ecc9dc40060be8514004c064d94001a,
  0x51a9800500807393000e6880ac08106c9001a40802c082dbe70007b880820800c6d0423b4800809b164002a08002930c4a80802e089a11500003c808a0800565394a7080660800577013074807aa9b850006a0800481dbe87480721d749800980801e2500092880c43df4a0000e04ed9c000604db48002801b468000c080254b04a5508012080333505948480d2080001d0800371085ae9008013c4380124080472902a6c0817414c8f800260800a1300247c80526e7708005c080011500f1308040d4c850003208004a30f66dc8054080634100091480a6058ff800b008016a9002408825e85163c01740b206c00609d9d5400880800c9d28eb94804e080023b00ea78807e02211c000608052eb007020802c090ad2f000038807c08000d3021a5080240c925800186fc258003208003c7019fc48082081bc3500015080ce3180640072080128f004370804808007ed334b208064,
  0x8168bb000788810205eccc00304a49340046029148012808ed4c90000688180080036d01464880526dc824003c08771a30001a4802a080013915a9f8804808007e101c488806001dbc800500800239035ae880540800883002a20805808024cb00777080c80801f0d004d2080be08001b703eba480d210dac003000800f95012840804a41045c002e080003d136f5080020483bc0132080b2fd000908814a08075d10010c4807e15fe98012c055700000608174290000dc8016564a68004808009a9aa02c8803009a6af1000018802a080026b0374948006681f78002608044fb000754803408002d7080033701d0c5003c0800a670691a4806e080351d013f10801c056538007e08002a1109af480062b011000320814e610000dc803c0d6d6c000408010bb12147c804e080295d00c8d0810202475c009808062d70003dc821009275c023a212fc8000a1647fc00362932f80018,
  0x80011b08001af02cdd900082415f8001c716c100066080a35100120c81681e8f34031a08061f1000260801208000b308000e3067575002e86d420000c08000e501024880448ed6c000185b073000281f62c00032080adf5002834805a08017b9004bb88078079af801d401adb0012004d33000e801c98000f80800115080048102ae510004091261b0000188006d7fd3c002001b65c001e08058d30082008022553824003c082ae89000a2c80920807aed0024e080464c67c4005c35066c01b402753400fe080403f001588806408029ab027cf080de0a6e55500000c81160805b2b021c58804843d588013609e6ac008a080f7e7000678808a08005c9003b4c801208003f1009780804a080b0530006d4803c080092300667c801208015910153b0808e045d8c002a08011451208a0801486fac8003008047b100f958810611df0c024e080317301a89080dc9de2880008,
  0x8004cf3e15cc822608155dd001290800834c0600036080e455000784802e0805dd700043880260801d75000ee4800407037400140800a3985bf2c802e0800c6d00a2008002083f8e9000514801c080011b6db114801a03b93000d0087a92900015080060301140092d5ecc0020e08023ef03ed3c8138080139d06474c8228084bdc900042c80440800f25062bb4802a1c8a780036254ec4000c08031c30008d48012024260000628d284000a080043fa7cf40801a5e315c00040476ac005a081bd000bc080545301dfa8800a080b6ef003b9482cc0800bfb0d216c8072121c48001e080030100632c8006080006702630080540803373004aa880a00609a8001206552c004e029cb800560800b51099904808a039308001278fb5402700852631000224817208dab2b000030803609549c0024083f3d9000084801e0800257032c40808c08035e70027f8801e0800e2f0fa9cc803a,
  0x800a6336f4208096502c74000e01afc8002e08001b101c764805c36ef4400a606b088000c1ba26000140800c0700c2d8809609888f9000014800a01f9c80084c400b0004e0801d1b0a75bc800e080183b0f1408806008003b9006f68816c08e9eab00006080b0080de190019008096080068504aaec828e08464450000688252b9d70400180d80dc001e73f888002e52b36c007854a4dc0032c1ad8800400d567800a80800259040998802691af5c0034080365902b764800c081534d000174801a626488000a08005d500269480900824cb300009c803208026290050b0802e080151700381c801808059e9000954803c080041b00c72c807a0800905018f08801c01a3a0006c04e7c8003c080033d08acf08008080022302a20080340623b803d40805c390073f081a80800481189c6080c215cecc00040ce994001a731aa000280d10d0004a,
  0x8001af00d7dc8020080157d159944808a080008302aa30804608002b301c5fc811602abf8007208057d3021af4803a0803661050a00802a0802351001494800c8ce6a400060518880048080110500d5188024080015d0d8ed08054d6924800a20b34cc000e0834879000508809c08008230a77d080280808bfd0046e0809c0803457007878831e01ce8400f03c1224008483c55c01028ca2400020080208902008080c0080157f0bcb0080240f11780078086c0590001288010080115901c248801208730b100006c80141d94ac010e1c0dc00084ab3388007e0918e8b000014804e08b55fd000020809a08080bd00402c803004f68c005a1975f80054080062b004c50803204fd84002421154c00120800281040120810e080035f26aa1c84960802077009348802408011ab003bd080061351a4003c085734001e080033b05685080240800eb9004d588072080221b0097ec8042,
  0x137694001e08227110007f8822e025e0c0018093714001e01c4a0003c0975cab00001880600820f8003e609884004008003d70f1f8c802cc969d4000467f26c000808010bb0024a4802a0820cbd0002d88006080e42b00259c8024080023907e08c800a0801aff06354080080805213000e9080a048b0d001b8063c800066080563f02625480ee08078bf0064f8805c42f6200010080035b28c8008008080065300be30805405cc6800ba093052300001c80180802c77009d7c8546080093503c9e880425e6ccc00820c29d0000c0203280036080015d117c6c800e081d59f000c1080521b7704002608004a3008800814a0800b15008864802215a84800121ecd8c002a1e4cb000660343bc00360800a8501cd88802008f458003a08074a70005c4806e0804a570011d8806a10b09c006c04f9140030085bfb500003c80320801fbb002c38800a,
  0x8001b10119708030021ff00002437e640010083c4a300021c80300806cf5008bd4805402e17c000808001b708007c900c9a54022090c300006082166d000384805a1466d0005a0f936c010811a00c006861166c0084180754000404b114003284b8a8010c08031c30169508062516db4003a20db28002c6000002829fe4c00a04269c00ec080b165000464806a171840004208001751c3e3c80543e642401320801e2f0d60b08258040b00012608a13690000cc801408056170004cc817808008f95d9954814c0cc8d9700000480420801d1b066e8080a0080130d14c340803c080148d00c7988020306448003601cfc400240800bc3029c8480907e93bc00043b859c007aa0e088003c0834343000140806c0804273000cc88040080014b04a4188048080f4c3000108801a08003d1003f5c80cc08016af000ac48046080a7ab000900802408001b1cd4088850a,
  0x82d2870001c0807208e154000c06304c0036080365901695880100800c31007ff88018080079f003828801e0800eef012dec80240803c71000bf480b408000c108003cb02754d008c1062c40084080062f007c7c8082080056524f288832c08011051ca56080600801093191720800408028d900c7f88008dd8a48006caf57d00058483e4000aa080062300be1c81c208003b900ccf88010024348004208052b101db8c8098085fc4b000194824001fe4400ccab8c0c0058021b4c00260801c8d0b2d008022028f2c000608000f108001f717b2f1001a08153c50004ac8064d456ec001403caf40100334014005408002931d27dc801408000bf0de494809a0854efb00004880200d991800dc367b30006e08003df0fa424800a08016bd0a82a08036082008d00015c806017712c003e080136700125880e4080041b0d363082c4042b48018c01ce10005e08061cd001014802a080006106c4808018,
  0x8000df031a30802e08009490175bc808a080018508002e306d621006208012b5002c74804e08001d3072ac0800c080006713d78880400825573000378803885e788001c080d3a500318080320800e950015ec80524887a800300758b8003c16236000ce08003d7068dd4802e1849f800c6084a52d00023480a40e84ec01ba08070e500156081141bd488010408a1ddf0000508144080260b004ca8803c0800e9b04249080ba1a1db401f885ec44010808001b102f2fc8016388fb00002081230d000364801c080003d08003f505c97d000e0845d6f0000388018080035f01c168805e0804223051c6c806604de80001e08034e100537c800602f0580018080f63500049880d8080afcf0075a8804e080550d0297cc8066080002542ccf0803001aaf0009208052430013fc8126127e20025c05b09800840804e0500066081d408001cf08001f30b4f4901140a5bd0001a0800f430067e4806c0802485000904801c2322240086,
  0x8b5c2d00006c802615887000249a25780024080958f0006808046874e5402c408036b900a47c8002080044f2e71b8803c0a650fd00001080220801af3000b348002089b9110000c8801c0801039034650802c3844e80030268388000a0802a2f0546b4806e049138008408010bb0592c0832208005fb05315480305e42bc00aa08078e5001f2880a808ba0c1000028801c8baf4001566da9ac0080080481900070c80160800c950038b88020080467f0086c8806c023b90009003745000060800ab5025d8c804e01a36800a2285dac00160801949002298809808024f70007e881d2080ebfd00396c80729d39e000180800c91110d90803208006110137bc80060a10c0001ea2d66c007e03d2e8006c08000538349d0804008d89130000308204622068003809dc18005e099f16500000c81dc4c051c019608002f907e3d880020807dbd0043b480120805c090160d08030,
  0x1e6bc00280802225009b04803c084804002a080063d1c2f7880d20813ee50001a4811609c1171000008833a03b43c005ad740c0004411925800ac0a5420000e08097d90001ac80660f3a48000a0d4814000802a9140046143148003e9d5a1c004e3bf3f0004808003d119b0e082d434ea08001206c2c4001a037660004c04ff98005008162c7000db880287faf2800180220980090027e88001401e02000880879105000090802c02bb68004c080014b0129608078087e097000030804813a6a000a80baab0015e0805e850006d480d8080769f00d5a4810e47888800360800cb900548c800a3e5f98002a0ca04400720800083080040f03fff100140afa98004e03674c00c409b49d500000c811a0800e2f076890808408075bb0003d880fc29c7300230612e5001a208001190ad5448048,
  0x802113000d848028080dac9000ce48018080042d0800515005845001a08001370cd7808046029b440014026494000a0805989025f08801808111a3001638864408000e90c6e00800c02cfd800ac2b58d00006080abbb00861c80240801bd90136d480127dd49800f05c4168001a031f0c000608008290037188078256858002408001f70dcb40805e39d16400ce0397880102420424000a080004faa1690805a080426100126c800e08005bf0800653002c810028080b1050007508044080cbc300011880c6381df4014e545e80001402031804cc083034d0003c081580cfb30000a08092410063e4801208027c5005fb8800808001a306a3d880400802e9d027468800808000b3080072701da690016087ddbf0000fc80267b1dc00058079d10000e0a6c6c000408fe1a3000024803603b580001e0800a39067d64807e0819bfb0004688084080023b32d84080c8080047f733610819206ce0c009c,
  0x80010d095cac8078031cd4000c2d9dbc00360802bf9001230801a0800d69001784803c080483d00097485260800551004818806edb2014008427707c01c003e664008415822c003608000c174dd20800e08013af003f8c80280922bc00240800a8500663c80180be704000ca0dd54001e080009512676880320375140004097bcc002c01bbec003c115f9c002e0800dd50065d0806c08135e9002208807808025f9000b28800c080a4c5003ff08032080128f008254803003171401b060ef5c01e0301954054604304000e409fd7af000008802e080095504368c80480800d8703cbf480120827f950005b8801808069470005588008148a480046088dead00003c802a0c04f8001e175f140024081682b002f7c8038ce3adc000a08017330069c080560c182c0054ac738400240801bd700409c803a3064b0001e08003df00402c8020,
  0x23fe5000c001f29000321f68440046080019100f180807e08000711e099c801e080002f05fb68806cd3b8d0001449d0080196080099b06524480ce08001df01298080180801b6b1307b080dc94e9d8004a0bab6fb000004804004638c002648f3c800dc022380005a0812805000c6c804a08100970021688018bf832800be05d054023608123230024a08046c909840018032934000c08003e501f3ec801408002831d70f4800a0800c07037f508054080060d002ec88074080031dbfa6808034d08378005c0800f0d0c66a080a0a000e0000804265004183fd0e000ae0803a1500045c80122fe5600020080016101b8608006080108500116c80780800107038e3c80300800b5d001e1c801e0821f0d000b4881740815583000aa080280802051007e90820c0a4098006c080207d1202208034da8848002c0801e0b16c1e0800a08146a10000fc80540800511185b5c8060,
  0x80692f0155d0805a07500c014a0c97c8003028e1c8005c08018ad038b90800c0b89b8001e0cb15c007808002831c4884800ad7a498000e080395b003a7c805e080801d00318080060806e95000a5c80840804d270022ec802c0b6fec00360800f0b001cb880163a785c000e0800c5f0013a0801c08000c50e28a883ea080e3e10001bc801a0808ed30012208018179a5000040ac6f8005405bd40004e175fd400982dd51c000608356110000e880e8080001d1405c8802c03cf4000e419aba800c008030a3000bc8801c080259f0068408008087a45f000190802808026c30010e0800e08052c900478480640ace6eb00000c803cdd15ac0050080061f020a6480600801c450bc69c8072080b7910020c080ae0805789001f2480902e74c402b8081159300415c801618940801c408004a302dce080580802d1d01f9508036080012509fb34801a08066f50009b0803408014b70335e8803c,
  0x8022e101d028802449f4d00014080006b03234880160836217000054804812c51c003610000971099e0803c2a7c38000c0800089096c3080c0080115f003ab080f6080586d00053480384ea0b40004081167d0003e48018080541100204c80323fc3c8025e20b184000c74c69c000c09a444002a081c0d50003b8803c40d020000a0800d5500fa5c8072081d15b0016c880180c5448000c11fca0001808004e101857080901e3c3000063c8154000c08028070025bc8066080035f0aa3a0808a08000e308005fb010af500360801993120960806c6714a8005002a928008a077ac401cc0b241c0212080c5d7007dc8817a075e9c0096088208006a0800aa90087fc800608000b508006c5015979001204e66c000cd0aa8400fc0b352c00569dd58800220800281080064d005b15002408000d30127a4800c0800f31003da4800e08007cd801788803a0cfaec005a,
  0x8000ef04bc808016024f84008a0803b9f04ca40800808080e10004f0800a0800493146c4c800e080001d21df00801c081210f002148801208000e9053c1c802c6e275c0070080526d0368dc80540800fe90091a48054092244003004e2dc00b408001bbb57dcc8008080026907feec801601ab08001ecefcac003201e6b8001c1173c0002a01dd6c00e4aeae3c005405d414005c08008c3017e4c80e2189c00028e080044301f01481460a2148002201bcfc009223447000460b30c401520802b990151c0805a080d16900474480460800ddb38ef808036080645d00d824800608007e100b02880420800d0f00da648062080019126c84080a8718bd00012923ec400d608003290aa220809e53974c003a0800259c83970807a442f3c0054080affd00929c803c1ec2140492050fa800040a8510009606477c000285f4800004,
  0x926730002a0a4a36700000c802402c04c00020803b2d006670803a080035b065d2480d208019330165a8800c080380b02334080780293d0001a080456100c15480220588780096080599f00093c80062d19e000140800ed50045f88010080217d146178803c0803805001020800e0308b4002a08001c90109f081120800529005fac83f20e69480280080050b032838807e080101f001a7c807a091018001e082ad5700013480346a422c00800801c13001bc480104d4a44000208076b7000370801235120c00a202ab980004080042d007740809608020c501b0cc800e0800359114ad8803403165000669cfdbc0020080153d000a948060080345500051480520816ab90002a0802608004c702989c801c06f6fc001e0804eaf0322e08020080fb7d001360803c8ef46803185ddd7804b608003fd00edf48048638b0c001c0800f4f00aa1c807a08002ef13d99080b20800c890132fc80b6,
  0x811bf100359080cc080134f1107e8807c0805c0f01adc080ec0807e3500ab888010080007f0676988014dc7ae0005e08c3925000054801a0800a8ba3279080040858ff9000048804289fe14007e08000e308001bb011b99003220ba84000c92da54000ca3b56c001c0800c954f91348012655338003c93e7c0002a080010f08001c9019be500140add1c008a08040bd02251083be589944000c044a0c02ca893c88015008223a500070880260800607da5604805a5b926800820802fcf025a348014081a5f70002cc8010080848b000204800e0801319278f00809c88a69800300811cf9000358801608007cd00591c80080804f870156ac803c06824c000a01c0e0000629cd9c00240b92a4002c1b418c00480801e4f010bbc80b402ca740052028278008c0a34c000960800d8d3daa4486180802d1d09cc64811402a824003c54265400660801f0100eee88034,
  0x8002f9080038b008c650090a9f8fc000e01de3000461054a4000c08087c7000294808c08195d1000adc803a1d8d40001a0849cc70001848022106998003236754c00ae0800cbb014c988076080c575004e0c802ca76d7400280f0ad40014080078d3cd2ac807c080077917c9ac807422d4d4003608663fd000080801088a1600056083a7470000dc800409965400260800cb9375b2083ea78d5c402f808005cf0f00e481040800167080025906ace5002e08140fb000168806c08003ad004260803e0829b810001f4801e08161230001b8807008000b31953d8804e08178250001a480201c3fdc006008017b90765f480462d3f60000203fdf4000a4695d8002008023b11288b8803a50238c00085fdd3c000408050ed012d1480a2251e98003608001a3015e048020081d95100008c859e080267b002af0805c17fb88002801e528006c066330003e6715240072,
  0x80144d272700802c369118005a08001a5449bb4801e041678003c0800ffb0a7240803c14eb38007ed43bb4003c0810a2d00022c801008000f1017e74806008021d70131dc803e1a391800580800eb11ce73881b802e4c8070605c3ac002c01e194003a0800b1501590080080800337065c90800408007db3d4508803cb1339000060800b3f1701b4802a080041b0d1010800e3a00640004080002f1a9ed4802008001390849f480180801a21000bec800a080218511cce880060800851011cc4801e080059303f660808c0815ae7001ec8808437a900002e0ba6fc0002033c20001807cf30003002b79000603463d0001e01c67c00ca624a8001745657880354086a475000030845c08003370092b8802c0800da3048920804c080015b130998800e0800745076cfc8024127f64001e082403d0010b8803408026350032408032080a39f00103c803caae0cc001c,
  0x1b2e4002e080095f2a5a3080020800d1f009d84803008230bf0001f480663dbe000064080220306d488804808000950a51c880b40803d75005c4080ec0800e4b008458857c1d7050006c0801567046738803a0803b230048e480a2083a600006080033d00e154803c08261a700006c8006080179f0243908012cb0814001e06a35000620d04bc005a0800cf70011a88022080027708004d50165b500780464dc00240803e65042d74801e080007f053340800e0800233a0d3d4807c1468d4002a08024f70821b880360802329000714806e0801a05005470800a41d1a4009c1d1c6c002c080bde3002204800a2af49800680d0018005e10d01c00c6080002b080006505d8410090175fe004680803aa506d89081c2086d9e100005480b4337cbc001abc76b0002a5ef57400301a09e4002a02a0080004080050345daa080320800581031d3c8012144238004608098870001ec8006,
  0x7188000429e6ed40020080261503d064801c0805147005a3c80020801b37027680800c0800ceb002f78801e08016cf0af2c480ea0a3df800a6a6b0b400060800119177000809608003d7a46c948008544f5401789aabbc00261d294800480800089080025105a29900cc1070e00372080c56b00402481e008a0d4002810980c008a08008e1006e58802c08046f9000b00806a080033b08004bd00ba8500906614f400020a9cc63000008801208021e907b4ac80280803afd007efc8006080d1990088c880540a13a000140284980016081b4d30001bc80300801d75113004800c0802ba300075c80120cda70001e0800611632de4813e04f8a800480800335290f288002033f64003a3610b0000c080036d00fa98804202f36400020e2c30002a0801d3503033480820803ed700121880720c9fe400180807b2b004674806ec84c8800c4080004308001c10a65c1000c13dc88000e,
  0x8008f500db38807801e5780036490424002e080008b338010801e08008410039e480440800b99004edc801008000a308005b3045445002c080c04700a8bc8060080ab0d0004948036080245f00065880a603ae5400b40800053b2dd0c804a08144c10000e08028080b30300363080140807eeb00036880520800097080016111826d00d44cd56c02fe08016191a232080de08003e500bf0480c2080003b046420803008020e3000d4080100805f110284a08054378a38003e08321d30002a480060801279011d508018c83540001e0241640004bb875c005c07c7a40072100001d7b6ee0804201a2840004080501b0308ac812847a89c00521f19a0014602746c00060e2e88000a0802ecd005cf4809008001df0b3d9c80d40803745000bcc800c031534001208008c306e0f0817e080080500291c82f6190d980018080006b08005ab06c069006a080007108000d316784500960802d9d000528805408008210025b0806004ecf00018,
  0x9b748006010006f1007788812e1b811c00ca08001b700dba8804a080625300235482160808db50017c8800a0800071080019104b8dd001408000351039b4805208002e3187c38806c01f6e0010408004eb004ce882d6348b1400600295ac0042032c080016c0e57400081c7a640028080025f00db2480020802ff90016888034080dac3000450801e09e4b4004e0802263004ea88012c8e95c00c80801741003dcc805237134000061a3304007a0350c000340e2ed8003208040eb007b2c819629d19801640802f7d001a8080760805beb00033c80245ac8f4002c05342c0012086df7f00005080460968ac0096083afc1000078803602442c05464e6a2000422e244400320801ebb00467880828a3c84000805b774003439849c006801bfc4007e27619000160801aab004f14803e063488005a0808c990084dc8006,
  0x878637000028811808000add8e7a880680800d850026c8803a0802735000a2c801209e250002a0cbb8c00060957349000030803e08015410154dc81e40706a4000e08030e5002dd0823e080006508002ab07e5ad00620800c2f0052d0803c0802b1303ed2880dc080016700b5e080e008004c707ea6081801bcca000640816a75002ce8805a040314003c0802add05439c8002080187100a168803a08031210136448050658a2c00e202ab10003c08007790082088090ab4ff8003208259ff0000a4800c11501c01061c3f50008c0802ac5010a988046080c349000d44812e054430024a1c5cb4003008298ff000234806643c0b000122857a4000e08000bf08001150692b1003411a10800440dd6c0013c09b328028a098674000c08000ef052db4803a1cfba8004808048cd0009d880140634700036045bcc005e1716d8000c2e923000442d82b80010,
  0x8001a30117a880060813c7f0000cc802a43087800fc0812f8f000120815209b36cd00001480ae29b6600108043cf0017e080010d080028d0694ed000c080019900a77c8014080080f06c61c8028080242900fb1c801a750cd00090081d10001008003b3005e50803c0800a1f0199c8800e08bb1c003a7ac17800080817cf300024880280cf228045c085412b000150801808ce80006608007610025bc8068080052f08006cd00496d0196076908005a08005bf044afc80020800101038000800601dffc000c0813a69000eec800a080009d12e7d8804a2b1f4400960a82d800600800fa1001f1880040800c830048c0805608002e70884b4805e08003e50c41888026b78684006a7031e8027204d0fc04180510e4001a0801aab0b6f90804c08070ab002118800809f7e25000008803c08006f10b42b0800a080059f00df8c805602dfb0002a080432700e07480be08004ff08005cb005641004a1944940042,
  0x80090500706c80160fea0000260863139000064813808021c1004a0c803c0800dd3001fdc808885ac7c002008024af0015f4800adbc108004a0c03c4007208000610924d08078080016f03bf0080420810b7d0005d480060800a9301e050801c2d10c800b6080067f5ebadc8108080326f00f2ec809002210c00882b27a40060084366f00003c8066080047f157b00802474e428000603ce940062165248005808009ad2965f8807a0800b8900179c802426784400180801835005f5480702c8104007e0823a890002d0814c3c104802aa3b37e400c2964180016e2ab77c00100808a85002f948018023274002408000e901dfc480780d4544004806c6cc00500802b990028c4802a080380b000638803a0801433009c0c801e0cbe38007453ff0000100806d5d00216080c80cbd50004e3e74cc0076083b4650000788002068e540046,
  0xbf9d5400320807cdb01206880100800a9901f068800c1beee00002080061710f73c805a3fe6f8003a0800a2100dc5c800c08047ed00090c802c08002e300aacc80240a1ccc007e080019104e340809617a6c4003008032ad048e84804008000d30501e4800608863fb000048801a080008901b10480902eb37c00f40800e27364dc480020801039082a3880600802cb30b8358804008007cf7125a880440269e0003a08101f5002f1c837408007ed0638ec8094080020b25352480c00800a81082ca483840800db70925d4803001c44c00069f9df800569c236c00300800a57006df480300803119023ce48012118c28002a080065511b91c805405f9e4002e080003b08002a106edc100cc08679ed0001f88026093d59d00002c802408021c705dde4804208012b30083b08006037744003008232a50011cc80480825f1f0002bc832208005d500aa1080b60804031050e34803003ad84003a080071330edf0802c0806d27000ea88006,
  0xe8138002a080385f002fa4804e06609800423af3ac00340515f4003c08094b50092048018a1027400180801e2b00491480ae08032f30013f880380802a83001118805a8013f40006080062b01215880460c8844004208050a1000438805a031ca4010267c080007208050530003e485a822e944004e85fdf0002e0800905002d6c801e09f339f000018803233fa0c001208001f702e690804c08d0a4100001880c0080001d0d6f388054ac1af0005602d154002a08001cd069850805a08a004005808450350000b4807a080259301faa8800c09a188d00002080240801e4903cf28800c0824f7f000b00802e082e9c10000548002080013da5a460804e080066508e12c801e473378005295b71c00480800c5b00332480bc08004c700f49c807c082a4eb00017482d688777804c408005bfd4a2b08048081820002408013ff00357880226dc08c00020812bad001390800a,
  0x808eff00081880640801d7109f930804808dae0003e0d87c4005a5d7330002e04737c015e0854389000328800622e92c011e0802b99024450804e0803ebf00126c803216d7b002024f2654003808010a5000f4484060800c610012f0815604824c00022f1e60000c11fc180028080220900088880140800edb002390806a0801ead001be48002198ff8005208000f17df5d480e00800af3012814803c080468d0005e4800645d270002e08002cf0dbf24803e131d8800700802fcf0006a8801208016072d383480140805f9900041c8028085134001208001a3008e088050080002f080012506218900ac080703901116080aa3e479403180459c403160882bd700003081b801eec0001008004452f526080260813f070039d4800408191dd000ad48002726e18002406ce80000408001190880c880380a3fe8000a080010f0b7ffc8030063f84004813b99c003e,
  0xcf24001be02428c002a1117f0007808003130f28008022024834000808006230053a4801caa094c000e0806e45010688805a0800fbb080bac80a0080b13100071480900800233016f5c830c08043a502064c82b2080065300283880b0080049d203fd8801c01fe90007e8a77ac0056086347900006880103bb1b80050347a880046080035f0356c4803c0375b40002362e40000a080574010a081b4690005f8802408013d920d3d080420800d0f5ebcbc8012060b68009c9ddcf0001208346910000ac800a081e9c70000d8801a08029e300061c804209868000460d404c01b60caae80560080013d3c73e880fa075084002a0800e0914d480805c2975680016060bc40018069bc40002080913d0002f8803cd574b0001e08001c130cbcc801606dea80066080694f00a0ec801202137800260800b93113564802a0a900ad0000088060,
  0x8001eb018d08809803474802b008000c707fc3880120804d0f01676480060876d80012080025703b73c80026ca82000040805f95004ba880de0cc18c025a04d8b8003aa5c51c00120800ce50297308024047d7800680802b6f000a8880340800025c5e950802008040910009d0800a331014002a08005a708006df002989000e0803b2d0015bc800a08000b3795d08802025efb800a208004bd00679480100a2b41900000c801e08005170282188056081f31300019c80400b0d6c00c008074dd00038480aa02b2c800cc0ca1000040042480071408000d304dc88800c08000c508001f31080c1001a08005a71fdfa48054350d8c000c031b7c00300801849066e2480340800b11001854800867d59c000a0e56e000604489e00024053c88008a08006bb17aa44802008d865f00001c8030080c91f000814800a08000650355508048582300000e085cd6b00004480e22a7f200030,
  0x1e0094002a0958eb700002880360b942c0018081603300131c8154080271905c78481da085c861000030800c0f1e4800060801a2301e6cc8002036ec8000606d564004c811e0c00240facbc00020d6ca8001e1a8b5c002808006c50048b4801208000a323cf58802c08259c90003b0804e0802221001a6c80a20800209096d908078d0702000880800175080022300a0510018081a597000de081460b269c03426d1950037e3ac4d400040818de70005ac803c080060d2ad4ac801402c87c000a23a0d8009c0806a690002a08038037270002208062ff0201cc800e0d2b50001c0848bb3000078803025b108002a04059c001e080038b2c8a5880660808861002bbc808026627c0070080099b7f011c802a0e3e38000e104cd400824d293800ce080025f0541f4800608016330037a080909bcb00029a0800dcd00878c8048032314003a,
  0x268dcc01f00808e73000b04804a080085f1151e0809408026290801788038080489b0084c8805a08338c004c71a504001e080062b06660080380cedb0000c08009431f82a88060080101f002248809a0a7214013409509c01d808011ab021b948186169260014c0800cf7001f4880120284e400060811d110014a880340fb1300036ddfdb4008a1fb570006c0806251020148808c080033502fe4080040801619000af8802c080132d0013a0801e1ce70c0036cdbbd800241af2d00250080258d105090800e05653c006408166db0005f48024080386f02ff94803208000c114c6c08030080755f006b6080848ec678008e0801a7b00c54c806e082a6d3000220801c15c5e80032081ef7700017c80224ed80000140916480024081416700019080280800b89031740800c21df08002a037d7c061e36ae4800140808e69003d9080760800a7b003d8c8014,
  0x78ef94003e02d6a0005408000d32eef68802a0800b6f011d64804e0801e8f09740880886599e8004e06bb2c000656c910002008008ef1deed080480258800010c877e0000208066b900169480160800985029970806c052b4800bc2ae32001600800c77494760840803807000500801c8d00eb90800a0806f53003f3c80bc0e16f4000c07382c006c080066504dddc80d2080052f0740908156080a1ad0002ec801e202a68001c080b443000690801815e400003208002cf1310bc80cc080023b00b3cc809c0200a4000a08000b3080010f3bdc7900540801d89100a108018338d6000240519480020867ab8001c080030128b420804201c7c4009c03b13c000202e8e0007e0803277008b0c806014305401180a60aef00000c83aa202ee0000a048aa4003c08003d10599dc80ba081ea01000120809807a210004002be90006e,
  0x2bfba801324bf1a4001e03b718004869661800380753b8006608024f50d40e48004082775b00039c801a03e62000404efea00026ba20a40330585efc01f60806265005d4880480806b8901edf8806e0aa67402c4080096b00751c801608012310638e8801a01eb5c0052080017f070e90804a70028c0006317090001c77b5a8000e0e04640010167f94001801dd9c0006080013900eb80800c0800a9302e8d8803e08007cd00fe6c8016055a400012080024b21e61c80600821d8d000204800c080006105abf4803602ddc8001a0802d890045c4801605f5f800302bbc1800080801fbb005f38801808002a1568d6880a0098988001208001a301647c8012198c30003c1c303801282b026801ea08d09c001408006790d030c80f008010f1083c6c829e3d677001d4c32d18006e08003f122321c8028,
  0x7425c00140ec64400041bfe4c0008080009d08001071564b500241dc88400e206dae8004e04da9c00143d89ec0012080254f027bf0804008002231c71f0801a080833500edbc800c11e67c001c080061f378b4c805402a78c00425890800138080856f003090815e0802cad076564808e01d4d800da0800de700467c81ced7d99800100806e930026e881e2d9f514013c08017e9102c2480024e1ad8004608001b10b0e1480c252742800220800a631e02ac800c089061f00003c8008082c30b000a4c80660800dfd013240805a2c3c74005808003350538d480540812d6f0012248002080061f005950804c048198002ac51ef401a0aa87d4016e0817d4d00024882d6080069d23da34805203c8580008092d1a70000288052025104002a081ea57000210804208004c74376dc803c08007f704d184800e01dac800f42a6150001e083cf9500015c8006,
  0x80d70001e563fd4000c078bcc008408046090015ec800c1338ac00c6c8ecf00012080135d006fa4803401cc7400507efd3c000605216800d8080a7290019d88010080c119000ac8806e0cd2440012025a38002a085079d00008c802a31df20006408095b100973880080807c1b006568805408001672bc2e0800a082cf35000114808cad22040090653294001808004cd1ab0dc80240802593000f34801e4f80e0007c08004075147b88044040e20001c0d5648002c080015105b930809608324c500004c801613e2b8004e0858e6100009c8074ab7ef4000c08030bf000a64801e043120006c08011d10083c880240800e8f005ec08090839660005457903800640800d8b807b7080600f4a7000d20800119061fec846408024d9001ebc802a08003f5241f70801c080014b7439b881a0303c680096081a35d0002b4820a021098000a,
  0x80021d167f38834008039eb0004f88008080002b08001cf0756e9001e0800fbb000fdc800c99ff140028045e4c00b6080092302ce788012747634002a08007c90121a080a00bc5e00024080277f007ff8805a0800c73001464800e144ec8002e07c07400c608001e73a8960803208082b100754c8024020734001201a930004c08001390800359010cc9001809711f700001881640801d4b0010c080cc05213800fa084ad40032080363b004c10802e08011a101b96c800e080019905201880162dacd4009c086870b00003c83ce059068001c08000610d1ee08192080136d0131348060025d6401020801a17000b58801a080013301108480180800823012c04800a05de40002c3b82f800607aca5801d20800a8500270c818608006110da4d8800808000b51f4ee8806c7c9430005208000e5080013334680d001a08014330911d8800409ccf00020044690001203e504004e087bfa10000508030,
  0x858aa50000ec802e01dac00038080151f086270805a0808f3f00022c808a08064ab006db880640f93c0000207517c004c080010758eb34805a08087bb002850804e0802b4b0054cc800622a2c8004e22ca9400f6080b60900054082a216771c0058cd178400084780e400b80808ecf0015e4801e1f0cb0004846bc0000121be28c004212382803a2051864001a08eb9fd00002080540803a1f0017f880545a2450001208007ed1728ac800c051e84000c4f840c002e08007cfce90a0806e08e1c0b0000648028091c38d00003c8066080153d23c4a880440802a550227e0800c6d51e80012080241912a03481480802b4f01a48482dc215dcc000e1101400046228c54000e086fc550000b880ca32e86c004408041090009f4803c0808fad00022c806a08002f50054f0803211c7bc000a0888180054174e70003808005f30050e08114,
  0x8043f102c9e48034080082384fb94800e08004c10093b880100872bc5000048803002ab8800561f2184002e080629500f6608068080011b07d930802808000ad016a408014028fa8000c024b80001e08002510296bc807c200f7c015c90ca8c010ea3168800080804f75017db88126ba058c007c080101f0023f4802008001750168dc80360807895000ff880a63999b4006208007db0024988286080314b005e2c82c0081952b0025ac803408237e5000834803e080280d051368803408011fb05a630802401ace800200800599027398804206ccbc000a61a610005c0800551079568801e080085f04e23c800a080067f05c9b8800e0244cc0022080017b1d2c08806e0884ead000044800a0803d2d001668800203e1ac0076081a4dd000a08800cb50590022a06268c014e5851e001a60809da5000c1c8252081295b0001d080180804ce1000700800a08007bb01cb3c805cdba81c000c,
  0x2b66d0001640b384007a14eb70004834d360003c0497380004080009d5dc36080320807b2b00ea7c80180801307088154804c042b4c001a08013eb005d808006d2efec002227645000440802b6d0008f8801ed736bc00240801583000dc4807008001bb035a84806208576b900008081d208032f30005948146080013700e290804008000e908002c50bab71000609071ef00003c8002071e40000c0961d80042080019108001a503733500a89bfcb4001e0800dff0aef6880400a330800120800de700120c80260819d050001e880160800a7f00a35c802c08087a10010e480be0805243013a588006081018900021c805c466094001e08136850014688046131e44010e08005b3bd780081ca0800b1b02033c829e08002e722f0b080a427eb1800ae01d134007222e2980102080049db294a48238cb91b4000e042778001e08003b3181bdc804c0801237442fa4802408000b508000bf01eedd0008,
  0x8020ff0034f4804008000df10d76c80380810ca30000d4802404e74c00060dde28000402dcc000420526d4009002a234003257c0c80064080271903ea9080f8033b00000c044ba80006044da400280817761000474802c55612400d21b5d70009a0800b51009a5c8020570d64003c3b62940108080a07500016480ba24c8e0019e0852b6700011c8130088c2c006808006bb03725c85340800185052f7c8018084406f0001ac804608007f70056d0801e20ee0c00145e325c00340800293008ebc800208022850029c080284e729000060a5106900000c801a1afa10002808004cd00a1a0800e0b6614000a08caef100003080247f73b8004a0802ea5006314803c08897ef00001c802e08002f9009c0080a815795000c61c4db400bc0801fa50331b4808208000e9080028701c6f900600801475014cb883e408089950001e080020801cc908b87c8006,
  0x80410b02daac80b456b3cc0006081bec3000130804c0804609001008806e14ea2c000a08a146d00001880ae9cfdd4002a15457800480800c5b0047888012984aa4000e083272f0000f8806c0801e2505a0b0801e0891c87000034806481f15c00aa08039a700e48881ce8437c4034817d4ac01d4a11dc400709575c4004a080307d0007f08048080b465000e608030cebdc00040080b2810002408024080009d08001c92f0fe9002c03ca60006608005ab02c564803a082e15f00006080306637800084741078002a5565e4000608007db4e10388008080094307b5f880880804e910015a8806c080130d0877e080061ea41c00420800779005610800e08019a3068d14800c282c74001608006cd022950800c185a4800ce03613c0070088572700006c803c1634dc02f4426ce4032a894198001801e468002a0800a6f028044802608000a308002870208190006,
  0x1d3d0005c039ea8001e334784001208005951ebab8805e03daac0012080396b000fa8801a08323ff00005c817808000c10c71c4810a08000a7080011533f4010036084daaf00019c856a0800b93122140801c01fb18002a080060d0051548066b745d8004e08005ad00369c81ee1661f000060800f170202c480040d8a740006080205f060f90803208011c30010048066080008b08001af071961000a7d56ec001408563390002cc8010080ad81000fcc80d20800209080020b0644a1000e080121d45712c801e080e6b7005228803c353cb000820800449015834800608002c5018b40800c0b01a8008c080021d15e7d0803408073e7002178800c45eaf000c8080042d455680807c94f21800b63ec4d40064037cbc04440800503a1c484801e08000c70317d0800808005a7003e8080520801e2b005c7c81340800329050a6480402e4de4012028731c0002022eb00036ba047c00640825e4002c,
  0xa40e5c00260863c7d00008082e01c464000260801d75057b9c801e080018d09fae88016080ba7900026480420534a8002a08015490ca1f4801abed600007c0ab198004e03636c003208aa83100002881e40af2c0009e01f45c00d0085394b0001a480440ac5d4026e08000830800125065401003201deac00160800223348570800803c6e0001c08001bb0087d8801a080011500d48c80f4080144d0019bc802c0804e8b0003ec80420bc650008889bc20004e08024cb0bbc2c80fc17883c0038080bff3001f54814208003595f84288014080033715fad080843041a801d44943c0001c0800305659b6880bc0800d850059f080e808008a509eac081560800a3d112c7482426678d000768408c400141d669c000c0801999005d5c800c08025d9005ca480b4057b2400100827ee900024c803c0808ce30061a4806013988401200800653022be480240806f4002a,
  0x8005bf0040b080bc327b3800a6082bf670006248062081ed3f00086880963e797c019030b7b4038a08058a30191e8800e08a2d4005a08019ab0049788066080d08100068c802208049b5042078800208013eb01421c800addf4f0001824e04000060821c8300030c80e01db5c4002e0821d67000e88802c08d8b1500004080280801609000f9080440802867000ff8800a05fe2c004e20131800085fbe58002e408b040074080215900125c801c08000b305b92c80c2080068500c8f8815c8edb9001260812f3500018480e208080770005a08032100001f1036dc8004060abc000e100238001e080f95f0002fc805a080b5670008a8845c080142f0078b0800a081c853000b648108d502c4006008025b103b70c804e080302304a85080120448a4004a1ca6080004ac2c3000060800ce301f74c8026092a380030019f78005a0802a250015f480940801fff0af1ac8048,
  0x800fad0350b88044200f8000a00800515013ec0806e08000e500fd0c8294193d2c004e08006b96d2aa0828e08062a500db5c8042cc94000022080203301a36480200802f0504429c801808077a70005fc8046081d7890000c0803c511c980018082061d0000d880243706b00024080042d0abe58811c08171850000d080180800617a262608030080ba29000140808a040cb400160800959218b80808a2d7a04007e0913f51000030801208349a300024c8012080363b00d0988068091f48011e0800083080010103cf3d04f818caec00420801d090018a8803e0928065000014801e0800c6d4a69b0800a08004d50149c4805a0800e5d14f20880620800287046aa48046082ddaf000108803637fe3c002408024cd00966c808c08006d900b7448022092c28000208017630051dc805a0eff9000100800b2d70d19080143ca988005408006a11e9220804e84224c006c0cd8ac0096080038b00a28080160806ebf00024c8102,
  0xc3701c002208000ad080051101e6010026075914002a1444600040080002908000613f936100140801f9d000e08801008521870001f8808c0800445004280812a08029f30058a4818e9d729000b202d24c005c080082744157480180bb3f2f0000048010457cd4001410a2ac0022589cf8000808084470005988024080041901b5e08048d22530014e2904cc037808016ed004f2c808a0800097080009d09777100e01604b0001c08005ab111438801a0808cab0002848006080bdcd003ed8802205fed4001a08015c5001d00802e24a6bc0026080025904d138802208000651feb1c80500818ebd0015ac804808009590b9d9482f8d0782c007e01d718005008019db020e18801c0aaca000480440700008152380001e11299c002e095063b000018810e0800e2f0068f480e409b295d00000c8014080eb070008bc800c0296b4003c156c5c017a080074f0a93d880243e78b00004,
  0x276d8002a037944001e080a0e50031c8802c119b9000222d94bc004216063800b402ad200006080017509761480060800b9b053fe8802009f458b0000088060267a88003408002810311a08030045000004808036b90011d0808a1b3dbc00ce0817825001fc080c6091ae4007608002e306d6c8805c08005156bda3080fa24c30c000208002570102c8805e19857c007e53efe000a8695f1001c808010fd001b0081aa01c5e40114080003b0641048134083cc1300065c802e080d8fb002c4080563f44a400940cb85c00de3800003689ed0c014306178004e0802f8300089c800a0800b65174768804a3b9234002a30bd70003669ab4400600806899003d24801e08000e30148b88040080253100325880d84a5ea8001e081bbd700035480540804bb30014948038084670f0000f4825c080027705d42c81101c81e4001e08000b50273d08096,
  0x807e2f0058f8802028908800b4084891f0000a080180804e67018f70803a38321400320807d39002a88802e080038b0c47c482c02e651401020852c80228080246b000e0880fc2f677000040801e2f009a08804a08016d301ca14800a0801bd7059ac0804e385d4c0080080421900ee7c80d208830001bc0bbad80010080002b064c68800c439770000e155cbc0004080103f006b7c80484ab62c0008669f64008208017a5008d48802a080327b00855c800201c670004c080044f039138804a2e6f34001c080094d0be01480440800e870013648070080059f002ea4800e08044ab000b0880044125c000b42e7bc8011408014e7003d50801208024d70d2f6c806208010af03077880f4080b0cf00c960830c2d2868014609fc0401b6aa41d0002a0849af5000334805801c1dc003c4015a40056080e8070003688018029ea800360801079034234800a,
  0x801c7300b3408014325058004c06fd8000a808028db00f5d0802a141d2c003008007d3d0478480c8d6396402d63e6a4000d60a7edad00000c8012085462b0000f0802aaeb25c0020080028301c96480400801279001584801e08034f1002a6080d80801a6901b9f0806e04e1f4026808007c316d0dc801408028c1006c34802a4e14d800704ab3f8001a0802fdd000604809a080001d08004191eae0100440801b4f0be7c880fa081752b00075c80a20801a35000e40803802e8b0001e67c1540070080241901a8a480f808051a10002e482aa1177500014085351500005880300802e03000b6880480283b800a208031c300324480067384a800040822da50003008042021b4c0002aa85f8001e04318c002e31572000cc08260f30000a880924b310c000a04c8f000180839dc10006608030081523b00078080b62bd56c0052080138b09fa50802408013370439688030,
  0x3419400300800ed50b79fc800203ed98005a74a54400120801d9900cc20804e08002090ce6bc80287e04140072025e3000680800647094580808236558c003e10e50000046b5308001e080048199318c801458b16c004027c81c002c03ffdc005a08156fb000e98800c080085d003130802408013df258d488028440778003201f25c0018080166d000b0c800a0806983002e50801e01d46c006278f89000760824ecf0000b4808629bee800d808008a500ad9885ee08f5f5100002c8024d0d59c002216a460009c31fe180012080033b005b14803c08004d500635480060800377035dc0809c0802a89001ed880140800ffb0969e0805808009eb41d4508024090e49d000018800608133e700141c8012196ea800200800e5d068828806c08004e11b35e0801c19363800f22ca67c00462150b80044081b6cb0014f0800a08000c1098cc4804e,
  0x8008cb01dfc880040b799000360811fb300225c802aa03d70001808174070002a0802a0800d81011f1c80020801ebb003d28801e080332f0012dc80280807f190005ac804208001f30c1cf88032151d2c001647fec800124ed8840002080206506dd808084022568011808007b500550882d048832803ea08015970d0974819e083d6f7000318803206b77c000c8c4614001c8b3a64000208061b5016b20800cc22138009c080016713025080340a96c8005401bd80000808005ab0800679004451000c052a4800423b1f64000408010e714c06480382d5e4c000a08001a501d628808a080033d8e818c800e08122f90014f8803c08008710304a0803c080082100888880240322a000240697d80006c8c65c0082080dbad00331881d008153b900144881480afa5805e405ee70001c080130d04a778800e0800065288f8c800c0803a7900220c80420800b290bc6608022,
  0x8016a900421080061a048c007caa4264001403b92400ae080d7b3000b48800a39e754004808005d5061ecc807a0801f7b01fc9081ea01e05404b601fd70002008042c500307080d208027170028648012808d18000416764000a20e06c40068026974002208005a7d8ead8802608048cd000a3c807801a11c0040080c3d30083948014081558900098c80120800c91003920802a080602f004c34804008005d10bd624802a08d7da30000788026083091f0006ac802a052c8800280807051000618804810e018001a01c90c00062d24980006b82cac0034080010702559c805a38bf50006608004b1008184806c08002a1009ad4815c3c387c00e6080b04b000a28813e3e52d4002e0816a1b0002708026034aa4008e3957a80236251084038408002c505bc0c803c08011ef038054801202a9580022081daeb00014480020815343000130803c,
  0x83d55f0004a0805208000b30800445026215002c080446f000e0c806c085106b00004c80480286c400965276b002e2058e7c00a80800493bd4994805a0a73c8001c0805617010e90804a08015f706ab3480523e773800300df488008c0279e0006c08070270002a8800a2aae5400780802beb00111c809e0800e3b0059088028080012501567880362c1da400500aa32400300800241027ed480b40800443021a34800a2a4950004e08f6f7f000054800208d4ce9000050809008185ef00013080b21ac10c00f008001b70265a4849208008510060488008284c680004312390000e080d1570048ec802a454de0004e83b5d40010111954001a08006530045b0803a0801517163a94807e08198fd0021008086080049d00dbbc8048ceba6c00180860e40004662e4400420a25e8001a0800a211dad1c809a08030a90411c0805401a958002c0802b55000bc08048,
  0x8000c724c36880ea01decc00041e690c00540808159000a44802408017cb001b24801e0804c21015e40802409ffb79000018803207434400222369100006199f44003008235f30000e4803208198eb000d00808e08000715ee564804401ecc400160800b2953379080140802e3f056de8802e0912e4006607e4e000301e7f80001e26cab400a403557c001005a294004413081400ba0804a8101f3a080368e424c00220804e8503cab0805c031d78003a08017c9002e448506080038f080059500a0b900d80801307003128801e080565f0029848012ba9f58004c08046cf000db080c208122d50015c480580800abd016a1c80780800869036eac801497ac5c00340800455009dd480840c078c006235c210007685c014004808008411905548060080503f009e94810a64d780003608101bf004e648082245af0003c0800ac1b06088816401b8b00018,
  0x80011b080013d01061d003a086ff25000030800e0854d8d00005c802e08014990013688278081c14b0000c880c0615448015608903430000bc801c21b8ec000835f9e4007604e528002408000958c8a40800e080fd1900032c80546d23f400840804a45039374804e01c1f8001c08000c501ffe0800c0ce1480080080097704611880660800a850678ac800a08009f5002958801414420000126239b4006408005570345e482961217380348080645d00035880b25bd394001e031038003c0800257079a40804e08000490abbc480141a59e4002205b218000810b8c8007687a404019a230d5800644f284000f2080d82b00017c803608018a7004850804e08027550238f48012b46b30002875de600012ca7d24001873545c002a0804223029cb8805a9adfdc001208000830275a0830808002870c6fd0828e06b81c004803fb0c016e,
  0x8001fd00c0488012092d6e100003c806808137e1001de4806c040eec003c0807a4b008c4482be086db8002408001c104d44081f207da34020a082e6a90001b8803408059e30007e080120800517004f7481160c0b300016085ff7700003c80300800ab5001524805410842c00080819dd7000104801608011fb001920805a0804831000354804208b5123000018809808009f700d86880461d3db4001808008270041f48056083e321000050805408017c901f8b8801c03ced000380801159007e8080340800815086088805408009c76230d0805a2084f4015808003290352e480d208040df025b38814e080657d022d4c8110080fb17003f1480180535c400220801a3f0a8678801a045c8c002a08527ef000050805832d600006008017f5022140809c08030bf0007088036081cd99000c8480b0080205f0012d480040805077000d1483061834c8005093e698000c080006b22e7f080280801ad50014a080361b0cfc0038,
  0x8001fd07fd78800a070224002008531b9000094802e23e0c80024063ea0003608001af01fbcc80980800e090018748004080006d08000df0c408d001a0800a3100426880300381b8000a0801a6b085a64803613f488003808015c5003b188028097758005a041bec000c0800959673cd4800c080059500c11480b4057e1c002608025f70bfef081fe375ab4009a03b46001321b4f2c002c080026924a18c800408002e3041214801e0801b7f01e660803608639b900009c8048ae01bc0042080032b04c4a080140817180076081cd1b000aec800e6dc850001608001f3080028707ac0500e002881c0022080991f000480801e080007f08001330334a50060080040f00f87c80323cab200034080108704c248801e022d1c00da0802a730048e8802408001d3022b808028a6197001e68f12f40122080a27d00082080160802831000774801408057c50019f4802a082e1a10001d880540802ce3004df08004,
  0x81a3d100036c801208009ad002dc0801a02b7e4007c2aed84005602ea08004008028ed000a68800c080514901a19080380800abd0c4ea08004080049308004a300a369006c08009a3006300803e0800101010ab483480807f310017e480180da45c00a20804adb004880804036a200000e0801a8706570480340801d35000b04806cb06c94006e0800eb73db308823a0253fc011e080c2b3000d08803008003010272e880da080283f0025948034080077920280c809c8f5e0c00240827bbf00081c8014519304004208005990a6a90800a085df970000b4801808006c500780c800608002f921dfe0805c036e1800240800d0f2e646080880801afb0008d080064db5fc006c3ffaa4000201b2380036034bf40060080102500152c8030080811900ec0c800a01b6a8003602db940080080011900e4d48016080c21100819080c0080021dcc4fb081e80801877024b2084ec08a06e100003880d8080262909eff880c0,
  0xd9fc5000060819f4300057c80080812947003a64804c371ae400360800095999e7080502542f0008813a4600282085826d00012c804402587c001ea53c6800489fbfc8016c0801369001830810408099e50023a88010082be6d000528802601a2c40004080006d08000717ad715004e0800095049ea8800e0802ecd003ff4804e0811c3f0002208006c41764009c0871d6100002c804c0800b1525edec804e65d918001a030cc400041b8fac022211e2a8031408000b310c78080960fd5c402260801c2d0103c880800800f532b3fb8801201ab0c00060804f19001cd880dc04c0200006333aec00723fed30003ca06cf800180392b8001a0801a03000a6c80280800089043f74801aca517000b203e124003e0818a750005f081ea563394003651c7b00014183068009a6cde24024882b7b4003c080019901f6648034,
  0x8097b1000d4880cc56fad0004608016c30852e4802408026290007bc8078d7c814023036cc3400900e95c4000a07684800cc08000e90239a080420800a7f493cec803010b99c0044050c44001e03a4a800040800b51002310802408011a700106880bcb5d1b000840851d800520820bcd0009b4802008005a702a28480420bbe4000b202382c00ce0b00c003fc0800fd9041f08804c0433500036080013702007c8086c5c6a800220b9afc000c0855eb90000e4801e0f22e0001a04d8b4000a080094d007f088012084cf3f00020480660802b55001518806e0802a1d01a39c82740800c9500570c802c08010f302d6d4803a09a3080036096a72300000c8024080002b0704f4813402f7dc001e080042504670080840808ee70003e8803c08004e101888081181317300152081eee30008548118080013d00f174811c89f554005805a30c0012,
  0x1c518006684ccb400720800c250135a8801802824800240800c6d00ec1083800d9d30011e29ccdc01c467a26c0028039f9c003e099ba5d00002080d80801ce11597308138048e80000a0649a4000c02d75c001e08002bd005da88014c14ff000281a2ce000128cc0ac00260803635016850800ca94af8001003d788001a080019114aacc8022085442d000180807808004e1392bb0819408000a7083c68812a08028bd0290048200173d4403d00ce75400540802fe7000dbc801434560400280217bc009e080092b02fa5880043b2d700024080001f08001192c0269002a21c2ac000808002ab2a306480180d3754001008002c510505480020334d000a0222c30007408009e30689f8803c08004cd0048b080a607f4340014025e5c01a41e1b6400ea26672000c0082292d0000a08118080020b08002f5008bb10104,
  0x80064115548082d608fa24f00001c8004039e340024080134f08dfe4804e04168801c808000c708a9788042029514004e0802fb3001668802636ecb4005a21d5b8001601aae4001a4e35a8001003ab1800620802f4107675c801208018c700c490804808951e3000040804c08218ab000378800e038b84008208524800261d12bc0016080070961a07080622a0274003408b18d100009c8044080780700701c80ca6dba3803fe0802eb100101c8102600668020808000f1080017501eb89004203cfcc005008006ad06b86c806a9b0f40000e08005cf21a6b480060c8888005e08023c9025e24803608001af03bf708060060a50000e08003a1659854807e848a98004c08058f100120080240800e6b011aa8800ec94724001004a574003e49d300002e081014b0013148042080079f061320804a76385c00160800a3916eea0801e1bbc640066,
  0x91eb1c003c02f8ec005a0803afd000a688050c8aa8800280807861000498803808000d376536880463baf24003e0808fd5000340800a13097400b00806ebf00c0ec804608114df000cc080500800599038a20801808013073f86b0807e037e2c0028085828500005480200803497011a4481de01c06800180801525010278803c080032b00db00817001d0600252083bc8d00010c807c7e2514000e731188001c080245f0013b0807a03be7c0082080a62500217880aa080d567005434801c03d914000c1122b400603ff564009809b8ac500001480ea081e9d700071081120801fe7000c24800e080232f000850802e7868940002081b557000cd0800c86bc18006088c29800240826f000104da3f000a80800a9900a920800e08000e31566bc8052083ee0007e0378fc001805e0d400d237aa90006c66b8f8004e5b0374018e,
  0x23104002823391c001208018850541f8802a123edc00960886b5d000078802610e1340028080166f005a9c804208007cfa1daf8812608004c104931481a4043dc401be91380800460848dab0000e4803c08000d31d2254801e08008ad4d26f880a40832e310000e0805e09b81401c40800e092a43b48256080059500e4908014080096b00740880160806f850098f4802cc18fd40054095dac003c080e61b00272c8088d2d434003808ec5550000448036033d5800063a05bc00120813cb50026a8802e080079d02ac3c80488d06e4001408011ab2e1fbc803a0ea6c000920404240046080026908004cd014d91001e06872400620800989baceb08064456fa8008c0a0276b000010801c080aca9009c18814a08003f1003f84846e08006415950f882848b228000160668dc006e9a5f88003c080605f000500804e0eadcc002a085d6f500023080524890b4000c,
  0x80016101e0d8801e082164900009c80207588dc00a6197b20002a0802a8300a3bc806e661030008a0804e2b00512c800a54b2f80014080050b42d7e0803c06a978001c08036cd004410803608031c309768c816402e95400280800595a0b4d485720802a6b03e2b880a208013df00a54c801808046d30004048010d94d3c001a822080004698010c0032080011bc2cd10802208124bd0007a480900840e35000234803c080156b00e3f48024080055d82bb34809c08006f167596c803c02b8cc00621bafe80010502398006880c198000601c024002e080001731ae20c0a4097738027604dcb400f66ea28003420801b2f04ea7c804e08005030089e080ba08041f300542c802a080089b7513b8802245936c001a08002510271a080ac0804429001a28800c08b1703000030801e0a720ed00000c8042080002f08133080de884f0400e60c63880030081c735000a28801e,
  0x1c2f6000ea0800dcd03d04480aa08020470774288432890b640024080279d03241c80340814cc90001a480540800cb90f0c84813e0800059032c408008a84c10001601bfcc00087a2754000a3be3e000440800a816d39488124080009511e95080480800fd101e3008020ada4400010080035f03c5a0803227257c000a080521500214880120f261c000c080031d0ce874809e047f50002e171c24007ea624f8000cc450c0047c02375801660803aeb00474c8024080078b0031a4800808008c30072bc8028022d64003e0800bcb423b48800a09d074002608033a3068e88800a08000c10194ac80081bf3dc001c0800d7900140480e0a61b2401420804bb3003fa880740800ffb02c470804608044a50080ac801808014a101c08c8012080065b0a4610808cd4336800600801b5901c1488060080006b79595881504816d8003a16ffa4014608078590120b88058,
  0x8004690058448090047a0c010a5b7f00037e4eb2dc001cd292f4000208047ed03fc58803a08003016d55c4800cd5b28c00a208750230001c880e6080690d000ddc80d20800a1f0116388270080041b57191880640801aab212160805008005510095c080660585ac000a080346d007260804a08000df0d236480e40800cb3003efc803a031470002a04fb54001408001a501c814801e08002810493d8801c0800943085b6080300813c5d000240807e0806fbf000534800608251090007f880088215e80022080bd0d00456c80aa08389810005b081000813a6b001d70837e08031ed0137c482dc0816c4f000174801ab80e9800180809a57001e68804c489ae0001408032990026988012b55014003403a32c002c158944001208010a3079870801e79e9ac00240897f9100001c8070080002b080019906dd1d0014041fb40022289e60004e08346ff00009c812e2e17280030084f2530001488034,
  0x897b9500002480920823f7700066880a22126e4008e0ea79800080fe9c8003408001c90a176080bc08146f5001fa8825ed76ddc0036084c4170001008160080c88d0006c08248bdc3d000542aea580028684798000c080086900ff60802408008291eb388800e9a4984004c08012c100378c80fe070c78000a0801e9501c1f480ae719fe8002008400bb0002f8805262aec400240807e35001c14800201d308000a0800bf52c739c80260814a010001d88036025b64000ac0de480042080b7d3006c5483ae05584801bc08005d1028fb0827605112c0014086a3f300003480360a5830001e0bd9e9d0000048018c0977c004e0833023000488801206b78c0040080098f0034148026081f235000118803a08002ab024e7c800202972000a004812000320803d85002f44801e081a569000500803c080022d0b457880640fb7c000322195e40094,
  0x80009d0800259030c6900244a9fb0000a0808cab0004bc801208009ef2ab658801a0800c07018ea48028080009508000bf0aa82d001a105a0000ae0803c1f00229480520e100000c20800e2f034fcc830a08002bd04129880f023e7e8003ec55a5c0022b85138004a080003b0442948012345cb0001e0514b4000a0800be90af1408116082068f0004b4805a08004e102ae208066795e3c001e080036d08003cb0087c900281b3528003e0811a2500031c8010080050903201c8006080046308009a90038a1009008007090135c0807a0594ac00720214d801f008230f900007880d23ce0c404280238cc00220800e75013170807e1cd6ac00060800f31001158806c05f790000c080029302aa08803c05cb20004a08029bf006a9480360f32e0000c034fa8001208029d7047e7c801001f9d40054099a740014023764000c0da6ec001208018070030c8801e0822ad70000948010,
  0x72e3e4002a06c530003c0800649071e188018889948002a08037d50046b480a21a29f0004e127b04000c08036310004dc80160801c8d02c55080308c06d000480805f570024c0800608000f176b18c80080800a9f003544804608516fb0000a880900801999094f388048863e9800e48b36e0009c1ba5d8001e0e3c7c031a8655980154080154900459080443bd508000c02ddd0005808000430f9600801e080011b080027703f175000c08001cf10b71480663707a000060801d5d006fcc800e187088001858db48000aa3c2cc0050080d71500057480481f0dec00721eaa60007c31432800b40800a7b1f98008092c646240148080e60900066c81dc4f74040016080026b007c388032080008908001f70247fd0172077a600054226338012c0803ff100f8a0813e4bea0c01f2100003d132cc08002146ac4002a7240a80018,
  0x81d591001784803017c164001608001e7177168801e0809eb300056480f20800f8008208c60bf000024806602cd480036080d259002a248158080b9830036f4800618a6d00004100ed8000c0800067080007f06c871003808030e5062fc08058080035508003c7008af100386aa1a000463c4974000648efb80090080029300c97880d243b7d4014658f77801a208011814987448056080dc0d007d38801c08026ad04a610817a08000b52bbc5481b208008592095e880ae1188ec00062c7cb0004008018a71f92f08002262a8c004608003d14446c0802c0ff4b8000a080489700e54480380da41c004008013c30066cc8068082d763000af4803405d714003e01ec700064080004908003730e9029000cb7597000447c8ba8002a08000a3084914828e01d18803f408297b50002d0805a08002870bef1480c80802519013e5c804003d22400180263dc002a12fe580002,
  0x5a0da400840800ed50cf954809804019c017a08003ad0132408034623178035c241d20013608005d10305f480ce0801727000ea8803c080413f022960802a08006d91aaa04801c0802d3b000e6480f0080c9e300035480684450b4002a01a330000408007cf21feb8808607ed0c0016c04cb00008089037d000040800c1d6be8004c080010d08002dd033db1006631082400a2255d80003804fb500004080775d0099d880781854a80006080016185947c803051a52400b60869c000e40325a802c8081bd2b000168803c08001250555f0805016d0f00090158a7000786b014000040800751005b38807a08061f1005bcc8004080004708001a5210e0500540a362c003808002770267ac82ac080b5bb003f648022756378006208086390001cc805e344988003c080d8670006f08018080004f03cde0801442755800400808d91001ed8804208001250485348020,
  0x8000e90468e88046081d02f000294808a43bac800922ebc7c000a0461d004a420e308016a08002a10110b48006080dda10033b880766fc864005008025cf09cd7c802408089510043b48030080191b002014801602254800c2054464000c24631400400621cc0038080035f0098bc805a0806d93000f28802a08160a9000544822cbdf0fc002495aa2c00060803bd1000d98801276e96c010e0290e80068080047f01977882d00f794800e40801ff3000730801e08033470014b4800a08000a708000e90155410020638b00009c0823b8d000f38804c08006d903de9080069684e40026537748000a080044302fb2c8024023b14001e08015c1000e40804208016cf03717c800c0800af100579c800209b5a59000020803a0802ed30288e4806c3f3f5400360847f8004e08003e500866480ba0d58e800740306d0008808004ff08fca080780812dcf0000f08102,
  0x8007090169a48066c0a3f80050259918003cc16d60004671cd240012080015b0feb5080120800f2900852c80360800047060420802a6f258c001807e12c003c0800e1701b264800c0802c09000b7c804408005db008ac4804002cd5400380c4724002205f070002a08005cf0034ec800e776920002e0819b35000d8c801ea1e7b8017610cf24028208016f906b2d880be08028030006cc80bc6a41ec002248a920000c021af8001a08004cf05a104802808003ad35c24483660d51380012080051702eb848014083fd401bc08549ef0000bc801608000a308002c5027559000e080064701f42c8006087131b000020800408004eb39fb28802c228e00001008000df16abe0809c2a2148009608015670069e48072d4c2c8010e2a0a8c003208000b308000f134257900243d00d0007808001752d63208006026674002a082951b000080800a5b3df40062,
  0x80023305bf08802a6e1a2c000808051e30081bc804001c224007801b27c001e144cd8000c1a8170001e2a77c400380898dfd00008c81ec03d2ec019290ec08004608001b70086ac80060800595028050800e039de4006008e0f7b00001480160829ebb0000d8800810000292500a8803a08009ad7bb16c800c0802513000a14804808010790018cc801a08131950009c8805208001850d7b2c81165bfa7800040800eb7018ff0806e0858297000254814a4596e0002e08007613e0cdc803c0801c1300b9ac807e093e20b000030801e026c94003007398c00060802fcf0073988084024ae0001208109e7002afc80662bd310000e08057a10045dc8024080326f0009748078082177f00067c802247e8d800720800239006804800208003130342108028080023b00c4e0807a059464017a0854e7b0000c884fe3b1b440042d994a8006c08a0fab000020802a082fc710000bc80c4,
  0x8028df000b34802ad942980044080033d08004fd005cc100602c540000d20803c85002bcc80f4080062b0d5d14800c08000430d9ecc800c223164005a12cbd000740c8918004004498800420800c8306351c80540801b370533dc8074746794004c0fbdfc0030084f0c0008080163919c864817e080074f018db08092030a24019008008c303b15483080da79400060b81f00016080009513071c80b408022870eb7c480480e0a8400260801087570f4080120ba89c000a08013c3003a9880e4080019908001cd02a2410086c56ddc001e0a2214b000008800c0594e0000a03b4e4006204299800be08061e1009edc80da08045550011a881c0095d663000018813a2eb3bc004608187af0000d8805a03279c001410b44c000c0813157001394805808021e9017b5c800c03ad4c0062080127300bb48852e080d2e300356c80640800eed00246c8014080298f0005fc800a,
  0x25f40000c08000c70395f880580807b8b001008809c0800377076140804208007cd020b5c804408180d700022c810098d26401340802e930018ac81de08005abc0e310802c080100f3bc8a88012081d2d90000ac800a08000b37ad1808006080098904db2c803e28c9b800a80800d8106fa28801625c9d402c0085257d0000a480d00755340042080a24d00ed488014110290007232ae54006a31e468001e0800c6d144fcc8020030ebc00d00800da301650c80b6366af000e419a3c80016080f11b0004ec80aa5f6c4800360802329000bec800abf8188003c40f950002603301c00248f33cc00e8080024b4a310c81160765e001fe0804799009854819e01b95800342142000032080743f010d2c803a080095504e46880120e75f4003608012bf001878805408000b30800151106111001a2b132c02b8080100300a1cc80220800eb100c3d88008053e88002e,
  0xfbae400cc51378c004242cd38004401cd600052080052700705c8024080124101cf5c8008081cdc30016cc804608003fb0148f881be0cea34033008cf9fb00008c805a0846e8006c095bc87000010800a12b58c00480801b65002274801408021f5011c74800a08017230026708048491640001edbb73c004e080161500ade8804a08011472193a4800a1800007252e4080c20849945000074805208053fb004308802a021d8c0002080035b052540807601adfc006e0800883116dc8803c1f7f80019c080040f1ebc88809c080003d69b130802c01f7a800040f95700098046780001e080065b0424dc83d80245ec00a00800fa7003edc8012080025108002e300c45100200fa0d0002e0800655627834802a0800061186240800608017a500c744803e2573a800840803d91004cf0821468db28004ec13e2400080b87cc00300c2c9c0010262944000e,
  0xbcc610001a091564003a0c8388003e04c2d4003a080017500f5e8800215b06c00043db45c0068080c2d500089c804809930400040801d710074ac8032201ce000186da5d000060808e73000a24809408001cf11d2ac80260802197008890801e044cb4005a1dee80010608008f963fa5c80600707dc000c0803701005604800e080016108001af0b58810060080026903dcc080ca080010f01cd64813e7daa5000f255dfb4000a22e3780012276a140020084f60d00003480660800ffd1ba0d8804c0557d00084290148001a08155f5000904804020ee240026080078d47033880c6080008b028f04810808009590074b4821093664c00300aca84002a0800db7003098803a04b15c00500820dc500021481cc08002dd024bf480b07f212400be0800aa9019ad0801a0830521000154801e6e43800034080181d00154880120800119080082901395d0018,
  0x80099b9f25b080660801319054aec8020aa98ac004c0800161080023901b895000c0230dc00140be4ec0034282a8c0012080368f0376e0808401ba68007427143000be08009050374f480ec080a53500130c86220810d810007388180080285d000fd88014080107b003d10801e08a5deb00001c800c11b69c006608034c9022a30802808035d5065640800c0800419128448800808028df029968801208053830006f4802a08040f70075a0803a02ca24006e0800061ba2cf08016080042d3d5024801e080127d0cd9f880c0080066501888881080800133080015d0105d9005a080aef500c66c8032080079d007c40801e63bf24000c0829b3900008c80520800b4747e3f880081385f800782000007bd4778805e08de16f0000248012075c18005a25d8a4036208030cb03d5b083b20800fd32128a4801e0804483001650802c12ae28002808005f3c6778880180805bfd001a58800828b0b80030466fe80096080a7650005ec80a6,
  0x8005ad2e8ae880100825361000a38803c160d70020a08000b3076a3481a60800ed5048f5080462af3e400080804d8d009bb480a808002a1005f9c801008d7b9d000084805a08004b108004eb0059d100da082d6fb000344822205bb38002e09d313b00000c801a7a0008009a084800b00005480f008000df05ce8c80320c86f0001208000f108001c910a1a500280309cc0078080795d000354802608012b324b6c08082b7b8bc000e01f6600036080357100140c801e242d58000408023f9000b1080120802f51003cb480ae080300101fb9080e408eb19b000048845604f19400c81848740156053240012a080067900786c805a100008b117738801a08148e700353c80420806e150007008042144e84000a08dd195000078800c72a3b000084b244000280808a7900cd5080e408001a52bf0c88020192c38000a0800e09063f9c800236ec30007803aea0003412f1f8000608008270095c4804e,
  0x63e9800ae0816b9b001d5480ea08455ff0004a881bc05e07002a00809941006b508054082eb1100005880280829e970001f8800e076334001c080009d03ea6c80020391600012cfa88c0004d1f88c00382d3d5400b2080094921df2080540295f80030765408016a080004f0800167388565010608059d10058f8805a10b114003808018fd1ae3ac808230db30002c601ad8001c08001c101128080480800a9f04875080065f4e3400540237b400da070c28001632b254024808026d5001ccc805e4f37d0014a12c80401220804c0d0029a88030267b18002a0813fb70001e4800a0801633004530801203f96c0116081dd6b000b60801e0800277009554800c04996c008a4e0628008208044290050f48380024494003a08001cf00c54080260805d410047a48004057b4c001808003f1020034800e0800151018aa0801e08bc5ff000044801e,
  0x81173b000f4c811808006070058a48386106a9000400800b99867a50803803ce00005808019310178b080500801d9f11b6d0803008009f504ed90800402ef08002401a40000c20807e67001184801204b8c800be089ea4900002480240800b7b8cb6a4807a082a095000460803a03d44c003c09b231b00000c80420802d1f020a9080180c5a00004a0907bbb000034802a43e0e8001264793c0082255e70002a080040900b67c809e21a2e0006408002bd03bb38853408004550cc9f08114080794b0009d8800c0800a97d4d93080080842fad0000a0803c080159b040ad880400813283001bd8806203a0e4000a06f7b0002008025cf0015108024080089f1456188072780194001c03be74000608002090593a080067a5fd40030080984100080480e60809ea100090882c259ace4002a080139d2a25b08080cda630006a082bf0d0001748012274338006e0901840012,
  0x791868002ad0a4540054080a0ab0001bc802a08035c30017e880200806ebd0008188046036bc4005008029210038748082181ea800485c233800440810a2d000cb0802e13413c000c080006d08005090241bd00440801f3901c01c8018080098553effc80100800859001ac480380800971026f44803006a74405ca03604002f20800685005ed4800c0c25ec00120800287010f2080541774c80026081336900044c805208a25b3000018800809074890000288072080e93b001e7c8018a074bc0042089aa77000020803a080144d002eec8048042d8c001a03ddd800041060e0002c823b28001608000970c4c5c802013797400760800137013290803008030c70005d0800206214c00ae026dd0007602cc34002a0800c31242c10806229a1b400100d8f24000636168000a808006b90332d080120879a9b0001a480b6b9296000760804681032eec81c4,
  0x800a49005c6c8046080091d0b1300828e08046010268bc808c080098f08db8c80181bad44005a08075bb00035880060800805006f4c804e0800373020d40801c027678005c21d33000240800581007658802e2e3ddc000e080eedf000130811a09847c007c783c0c0140084ee4d000044806001d164010808178d500022c801cb26f5c00120806b2d020c88801e0801aa7001d4c8048093148500000c81d408011390058d48138106584002a1b6a8000500800e710012e0803c08155c30001588060080003d184c28800a95b104001207173000180857c370000c08062093e3190000148012080017b0326f8800c25364000460800925001eb48066080023b03655881d6080236b001844809605d83002e203738401a40803f79000adc821603e72800183118b8003c8f9e700034080001d097f6880303ea94800064717d4001e0804d6b006ba0805438fbc80018,
  0x80259700fb54801e08000c5080047f01844900ee0801f7b00078c8002845968001c0818125000210815e082811500009480de08000595534a8804608000293e772c834adae68801f208007090b665c816c08013d900999c808608023ef0526f08034040998002a080017f08007db00a9a5002008064390057dc80540bd094000a81421800841335300018080002f0800047229801009c0809b350046c88008080127d033cf8800408003ad2d4590800c080001f08001a311ae2900180818b80038091a38007203a8bc009c0802a5f00326c81da054b38002a0800751002594800c08259cd00014c802a0a2268000413836000501219400010080121f060120800603cf3c0018080038b018624800608002b30bf1a8806c06138000a2088669900003c83ea84cc7802461ae8b4006e0803577004300800404e618000c08001c106afe0802c08042c50045c88004075180002c03aad8000678862c0048,
  0x80586f01b9a4801e08000f100ff50800a0800ae757d17c8014020c9c004e08003771939b8800687a954009408b2f4b00005480020800fd100e2c080960802897000bfc804608004fd0d98d8820606646c003008149a5000154855008000f108001bb12519d00326da2b8006c0800ffd0041c0801653bb3c0032345e9000400812f8300345080140818dcd000878800408004a9146a00801a12b92400060885d2f00014080822df30c00140821d49000104808e1fc758000609735c009208087f7000778807c07c1d000c8a0a5c000a608052b1000f0c810a0802d4300d2a0801ca0f038001e08005290c11ac801a080031d009778807ec244e4008e174d20003206a534002e080078b0a36e080503c4e40000c0d9f58001c0805945000450806808001857b5e60802e0919a4005408020a1000edc802a08028c1015f788008629108002a01b5d4005405deec000c,
  0x1282b0001e08010af006ffc802a51b34000080821ab70002f0804e0800469008a5c811808001e701361484b208d4183000080801201ac0c007808039af0080fc809402db94000e080064d187e58801c080004f080025902e9510030091cc75000030802a01cdf4000e07bd6000ae080024b05d04c80460801231160938813208007bb01ee7c808c0801a6b04831c80360dd510000425c6080044076ac000de08025b1002764800c037cfc00466076e000540299580014857990002e080137b15fbdc803204615000100830c11000870802c01d4b8005a083bccb0002fc801e08003fb07e78884b46ff0000162080019913af348050080251300a114803c74e204000c080116301571c805a0800c119d92088040080bfdd000498802a0800083319f5c8036026d48001a080481300dad4801208004192af3408088080204d00213080080800095080016102516100060c0251700000480047052940080,
  0x8004d501d254802208003013b9e50808008000f11893b080b208002b30c1aac807a0800c9d00a41882567e543c002c3082e4001001a7840012080005303a230801e0800e270035dc8006029328006e12ed9400601785a4003608004b10038c080645289480018b690e800f636d53c0248125fe40126080040900ee00806608ea8400060bfc480004080007f151ce080421715c4003061bd74007a3f5f4800bea019dc035c080413f014bcc804872dffc003008008ef07afbc80040803bff0369548050080b4350001e48036080244100ec3080a00800d81016770805a08027af00153c80181c23b40030080020b058fd4802a0801b3113a5688060081f589000f48807e08010931bc834810808621c5000054807204a0b8009e08037f700076c8054090e8c006a08003f1968070800e0978a0500001c8064080028796915c802609152000240201580004,
  0x80183700cb94804a08040b7004780801608039010404ac806608efabb0000188186083c3f100023483140801381018254807030720c00440796e4002251e6e800120800653030c9c808c080122b0038fc8088080adff0047c482ee080917b00b880800e0273dc0010080027701b8f4807807a49c001a6e04e0001c0803f7900040880780801567022ae8801a128abc000a035670000e039c8c003c0801ebb0bacf4801c021624001e0801fa511a46880203bf25800782d1208000c0d792000180807e610002f080240801bd9007f28809a08024850af56c805c080c7570019b480460808e910006908026154c0c027a0800cfb20dbd0816408000fb04289880be080018500f324818008011c301268480b6080033d005380818c080020b072218806408000830800115031921004a080051515631c8042106c88001e087c14500008c80580806521012744800e100006b5a2780803408013ed07a2f8801253d8040080,
  0x8003e50039c0807234980c0074080183b00b1d4809a08196d50000c080141abfe8008e069ec400c2080fe7500056882c2080026b08550c8026ab8f1800900804bb30007e8810c0802ec3001b3080b60814aa9001bf4805216a220005601d59c00527e8250008c2b1408005a0be8bc0010082d7ab0005ac80060806f9d0002e880180de588003e0801e4f080e94804008007272418548014102b44003608008ef02f018800a080038fa4684480360603780008080037710ac48802a080e39f00442c8030080a40f00017c80a2081f6cd0009d0804e080cbdd00350c811891a334015e28c7d8001c0800955013ef080ea08028f700845480e64d41f0004608184f300009c812e08043a5000c88801e080092b005674800608000a3080044f01964101804afa400168080020b00c430807c06c2e80098114ab8003408012d1014e20801a080b2f90005fc800a089b381000048800c08003b9135d808036,
  0x80669500af84801e080095536d9e8804208005c90356a480161132f8001e37d91c000c08041bd008ea4805a115200004e0abb9400c60dd208000208d150300008c801e08752750000c8804e07c4bc001e08dbd9f000040808e08016ed00396c800203c620009c19815800486100a80186358edc0256080019908006790103e101ec6250980170049eb8002810f758004808182a500043880540818c6500042080626df244005808000f102268c802a29941800500803b450005d880a004ec180012085209d00030c80980800fbb0033bc807e08018a7005d68802a06cb9c000c080001f089d7c80307971c4005e46d820001a0810e49001e648030080753b002444805eb0427003d20800bdd4413e480ae0bd0f000260804efb0005cc80120801c13000e60802a5ff6e4001e08058f100517080060c310c004c46a094006c086de790000fc802a,
  0x34f5cc00a801dcc4001a1210b800700804e8500fe88801e080064100af8c802a08002c500c2e8803e026d14001c0800419b3198480420803373022da0806640509c0386b166c8010043849802cc08672a30001108028b134e00056090de400220832c0500027080300523b0002008001e78b159080580803afd053fa0806612027c005408001f322c1c480562f38400028080006504e810805a06510c00120802f510004c880620989cf1000014807008119990001ec8026a73c0800180332a8001e03cb3c00a8a16aec006c1a1c7400522d6870017c04451805b6a33c8c00545d23940050021014000c6430fc00345b7f4c00260811d25002968801808002c506f2f8801c2a1ad0002a08050c902a714806c13883400300803173014ba48032084f2e9000320801e08001cd00c8b4806408000e90218f480d4,
  0x88f8d500011082689e67c0001234d9f400a208001150c3468815e081a5ed000134801e14e1e001a2080b9ef0054fc82b208022e5004d28801e0285cc004e08006d33179a0802c041288006008004fd009c6880540800d8b0033a080121e289c0088080207d001014800e0800fd30dab90801c05bab8002a08051cb00525c800c08091f300033c8068023aa40010079c44000e1999a0007e0801b470101fc8006047c48004602475c0134bfa2a400480813553000a6485160876a87000038802a03dae400040802acd02d78c8048080063d0f6fcc801808017271c9b9c8012849468009805c408009c51f7c00012080050300945480ca080085d002d78809041fa1800240803d85021a208014092bea900002880820805e57000564803008003fb00e1848066080006d13846880b4080574d019aa0805a089a0750000b48020081042900016c80100f32040038280cdc0028,
  0x618f900036c5be9c003803c6640150080042d007c9c81de0800373080061700bc59004202dd140026082c20f00021880124a9df400640807bc7000f3c80200801d53003ddc8058080037108005bf004255004408000c1017954805a080269f06c71080d80809085000340803a08003a104677c80020c0388003608127f700019c80460800943003b70803804bee0002816db5000540c22980074040f0001008c730000ea0800d69001854830803ecec037277ca2800100383b80006080cfb300036c803008bdbf9000024800201a048005a077974005e66d4e8001808048cd0006a8800c2a2910003268287c001808770c00280336fc00023fd388003408010a3049920807e3d56240020084143500008c80340807f8700b49c8020162a7c00c6181810000a080095901f83c80320800a9f0072f880960275d4001605eda00068,
  0xb965c00061581c800342a79e0000808007bb02aad08040345e7002f402677801fe445854002008023dd01643c80760800175543e40800c04c1e800060800805006c24804a297ba800a638cbd402dc1d112c00900800581b1731480120800293469a408002101f9c00060802b550a0370800c08023270a5178800c08000c708000f102920100ee080088307a3f4800287c5e00042080261501dca480120800d8730fe68806008019ab1de7988028081962b001f0880c8aa925804920815bef00037c805851678c0062080753d003d4080b20859783000084800208088cf000fc8808208031a9001734801201fad0003e13351c0058804a14000e0f051800460800f3100f8c4802a051378006e0889cd500001c828801a674001e08000650cfe60800a0801d870122c4800c0800a9f003f54804208006cddb0e708032169bbc000a067278003e10441c0016,
  0x2e958011408000bf1a41c0809a0fd6a4002008eb14002208001f702a318807208000a708001191b60550012028c800020080079f0020c0808808b2117000030811a0808d41010be4806e080801d000820828e0f57340166322e780006080e7c5001b9c805408028df00defc80a208000b308001390dd1c1008a083fc8300006c80080804333006e8c8036080095500f790802e0204cc0186080009d08000ef9f0ee9004463494000f601e34400b80800655d585d4803208008f5003800802e28dc7c0026025568002a082d20500016c80ba0802c0f007210805e0800dbd00116480427480b00008080373f006ec08036080391d00124c802e01cc9800240800071096090807e66051c045844e96400be01a4a800560806d31000314800a0803a2700dde88074074d20001e0801f4b0015748006080051b003e08805808067310059e8801e081967b00014480360b4240004208064ab0004d4802a0800139080041901d449004a,
  0x800de700bd7884100852e0b0000f8804e080015d08002410102ad00720555f800280801b7f0312d8800e0805cc900119c803c0802d43004d5c80100802fb300093c80320b0500003608002d7061984801e368638004692550c001807af7c0020080010702daf4809a0800095046ea8803c15fa50000208000f1080019116491500165a318000060818fad0005ac805c0804c6700071c800409d10400060800a9f0147a8806806fd78003c080232f0419e081206979a0015c120db800f00801a6900336880640800e8701dc40809806fdd0063c0801fb5101978804808007eb081358801c68a0900024034b78000e0800089045d24800a0e1fa8005407a970002007177000040800d8d015c78800c0aa910003c08000a3075af8801e03d734005a0804f910162d8800e01a90c002e0e3a30009054c4b000301dcdf0003e082ab1d0000d480be0800fa7002d188008,
  0x802fa5036d5c80323a81480042081d340040047ebc00180800ac108a024803e08000e9017b48806c01aa1000300817e43000d70802a0586640088080035f032784801402000c00fc08c25ed00001480ca22aa180014080045d003b9080280801e8f1340a080240800f6b3ec38880324a9614014a0556a002bc038cb8009c2e6a1000baa16e2c003e08008c3524ec0801e74b5ac00788a2434008809474df00000c80ba08ebb7300003080cc08001cf140c88805408034bb000930801a1223e400666d1690001c08000c50e16a8801e3a65fc0018080377501a994808c08032150005cc80340804643000f9c801819baec006608000b5162330800208182e10012dc801608002a10060008026100001f6ade24808a01f720000cbc3648017e1a505c000e0800935019070800c08001b10174f8802a8ed8c400b2084c60012c069f7802a0,
  0x814b33000ca880cc27fff000c602e7dc039808070790119bc809445d83c00c6045360003808305ef0000b0800608009ef3158bc80a803f8d4006a0801279002040808c080033b033598815a0800c5b2ba46c80486200dc001408015650059e48066082187b0010308028080025f14a7e080561ca2dc00b2504ff0003e080cd9f002c74806c4074d4002808002f914ccdc803c3f9c8400aa08031ff002560809add87ac015c36b604021e11466801560812f9100088c8024081195f00053c8004080001d08850c80960800e270509d080748ec178001e8da52c005e0800e1d0054908102d7f1fc006c080006102da14828a0802a9d000c808022080049d00f2ac804e0801cc9004da0801a0804ee9003eec800a050598002c050c00001e0807b010005848010087563b00018c80665692f8005ac9122402700803637003c24831201c7a0000e0804283014dc48004,
  0x801723007fe080500ef540002808000430691508042080006103e93480380ef2cc01fc080031301635c800e08fc6c7000038800a0f90fc00840351fc00181ef9b40068080047f09926c80244fc45c00160801df5001ab8800c07d7c0005c08006651d703880640800653746c408042081239d00038480181ffca4003608000b32ffca08068248a7000060801a6b00979c802a1146d00070036f30052408003730044a8800c04e11000040431880006080232f04e1ec801e04db20004a0337cc00be080047f0f42f08008080109123f9c08046080035f01932c805608037a90019e8802eab0aec00120813d9b000738801408394f70003a080840a75d8008aa254c4006a08002b30058b080de0802da1018dbc80020804d8d00a8d080b208004250bc28c806c080066590b9ac802c1197dc00c608000e30153108036171964001c08004430d413c807469520c008e,
  0xa58d90004a0811cc5000314804002e5e4011c57f20c01f20800065080033d0292c1020a0bc22401a20b29f8002c08001d30e93f0806a080564d0014dc80a8120d140048059b140002079b8800060800c5b032df48034080da0b0006cc80186a51ec001a080080f010900803a08023630009cc800e3a1db0001007bc90000264648c002808004cf1b7fec8084811cd40336080257301bf1881280812deb003bd88342088e7f500002c804006ad7c006e080d0a300294880840801e490007d0800451ab78000e0804cf302b58c8004081d3db00009c801a457c1000340800a8b018c18803e046a440078191564003008083d70097cc801c08005f30c69248054080013301ef848084080163d0b955c801e07d1780078041bc800a808016a90020b8803c078720005c0252e800220800727030b7c80541af85c0350032c4401cc0803d9d0014dc8012,
  0x8452e9000070822808009050060e0809a22e0e400260df46005f80800b7b63b730802a0b63c400381c9dbc00281f79f4001a08002a505c068801c0801a6b16c770800609d194001808447c100008480a20b7270003808000e92e2980803c0800a7b001928809a080008b080067903aeb5003c08001850d5fcc801e01e8a0008c06c518004e08076b700032c803a08000d3044d1880082be7a800180800641019eb8802a186d1c0060080022d086a74805a0800bf55dabb080a0080085904b2d0812e819c04011e0b7be802900800ce302bbc880c4080254300e5b082e810000614c5de08018092250001e0801df9045dec80380802a970135dc807e08005b300ed58803c08001b1014f508046080019901253480020815907000f408042931eac000c0a89bc0012080004941ad008088290d300044c7f16800d0081bd3f000d98805c63cfd000460806ca900a914800c7e2ed4007e,
  0x1a72001ce0aa64400103484d40174080146f000e4c801410601c001e47f3d800ac080025900e940810a08021970010348112080031d03a39880060810007000e7c80060a40d0005a08005d100afd4803c080357b0005f480240800da30763a4803e314a800052080f499004f44807e08013190277e0802c81659800dc0800617004110808c08018d10009f8801003e7d8005c0203e0017e080773501760481b60b03580020b9b588003c1555c000120802c2f000c04803a080022d7980d8803e0804f9100623c807e08025e10756d083b81935c0004a08000ad08001df06f7e5002e26499000323b8c24001c08004e1008f64800c08029e901296c80323c3e08000c120d60000a0247bc009e08002098c05f080760801e070047ac802c145a0c0024048b240004359c040014c1beec001c09faec002c086e33b00002c807c080623b01d304806e,
  0x801591041b40808a0801d0903b12c80a6080014b0124e080c80377f0004019e2d0001e080e755000a74808c08038b7000fac80180ca57c0048646154005aa3e278001c0808065001fb0803202872c001c080008330924c805a0808f2d0115808116080025703bfbc80705f15040578044f84001c01da84002c08cc40300004480160800e0901630880180c3d38001e0805b0102c994803c08010af0569c4802a0278d0003208020ab064ce4802209867b5000018809c03f5700026095974001e5638d800a60850fab000054801e080252700cba0807e0801ee3093b348054094734001808008db0090fc800c08132ad0005dc80020800083080017b149451003c055d3800a20806db10070dc8006705238002823bf6800d4080180700869082ce0873f3d00012c8032130330002209d794009001cf14000e0806e29000c5080420806c65008c9c801608000f10434408050,
  0x8054e900703480280803db500129c8036052548000e0800bcf3db7f4804813c2f40022184d28000e71f08c001c023b2c006805db8c005e08002cf057018804808025cd002418804a02a6f4001e0801ead006c68809a5c043c00980801b910045ec8016496f6800600800a751c06688054080011b0170108002080d7b300031480540846f2100005c820a01f45000fa0800061346764804aacd198039c05651001bcae7358003a1f20fc00083cce140016080002b08000831126c9000e08058ab02c65c801c1707cc004208004c10cbaf08002080389906b33c803c01dccc006653c1c800640dda00005c05dda80004080031d0471c0801e0800a9f003c548024080769f008e748018a0eabc00661efb40004a57e1f4005e0542d0005408002ab00c5b883d472686001ba080fd67004fbc816e081cdad0000f080860806d2b0002b48042,
  0x700ff00006034214000624af7800220800c89003c9c803c0ea8ac00b40fd29c000ea08dd800880801af314a7688108084e2d100040885a80800503044368808a0811461003b54803c08c1c400662f9d100054daffd80064080157d06f1e08030080226300ae0080c6080030526b4ac800c28bc9c001a0800551d5a0788016548e2c002008197e100032c8034a9764c002632429800340291600042080139d2a83ac8002240098002e4317fc016e08020510760e0800608002814433c4807808006650454d4800811b384001e0800409007d48803c08005ad1f706080601896e0003a9b4e7c00140849bc0082080018d08001f300a7410066080e76b000144865008000e901192c804814390c004c08001d3080041b007e6d0032080035b0d6d388006029e7c003c1e2c6c00400802cb702d2ac8002c385c0000a080aee300515480da0800d3f0057888042,
  0x80149900181c841209ad7000148b32e800600813483002648808201ece4003208003a9007300801c0805d470004f8805c115a30000a080c01900021c80b41048d401a4084a5090001a4801801f8e400500800185080020b0310e50030080062b0161e4802a08000e9026f18804c0803feb0384f08018080050905d3008050080356f0036a080305000002b87534c04603831c007408038dd0004dc801608004270d7be0800c0810765001a288098b823b8006c040f400060064e80004c0a40e80380137e78003c0804b07016030803c08069c1002198801c0404400006080076d0083dc80301073dc00240800dc9014cdc8048060fcc006e6b36e001260803775006f9482da0800da34c10a08198056370002a08000c5080010f01731d002c16b5b4001e187a980018080009d3d74b88028080a76f003ee8801208010f3007cec8044080015d00b6fc802a703988000408006d30693008008,
  0x81237f000fd880b404eba002cc045aa80054080074524a460806a1dee840006080022d033cc0806e08000b50311b4801c083d9f900018c807e08052c700d9b0803208005990800773002e95004c3485dc00200f7d44003007b23c0028193aac002a0dfa10012c09ce2b900001880125be29400e6081b713000fc8812a080468b0404f4812803a5dc00220800287007a40800e08015b501210c802a07ded0003a0800ae7002004803008004bd39c54c8104080074b26193481020801bbf01421084daa82a8c001c08318b3000054800608000a3080016f01aaa9005a080928300072c804e08043af00de488050080d2c70004b88024c54dc00040a2114000240802d4d005d7880a25de9040032229070001203fa3c0070051c0c00020b8a08007008158e100013880263d8e140012b3f3f80016080021d038c9480120a25580026080009d0f604c80b803ae84017c,
  0x40cbc01580f558400161def980018c4e5580044acf5a0000c080001f0c6c088012117584002a0835ef70004f0801808002ef18bc2080a267b7cc00ac0806367009a2c8302080654b0005808010081180d000de0802408011f516bd388014080cbc3000590804c0803d7905c6e8802a08004d50067ec80080800e710c7894801c1b29c4009808003df033f7c80220af008006e080047f0037048144080503502b294807e0eff78013e0800aab00266c810208b145d0000c8805e0801b2f10848c800eca7e10003c162ba8001008ed75d000018804a08004bd0055e4802208370c7000060801a0804bb300040c810e080688701d75081c85ea54001f80305b000240800281011248801c01f650002608000f101129c8052080160710116080120800ed502628c802a0800b2303b7788030080029508003470061f9001808013f30999d8801808009c7002118800c080d4ab0062708066081b473000864801e12e2080060,
  0x8000a30632b480de08229130007108004080025157ca08803608088ed001014807e377400000c080003507f008800c08016150029d080ba0800133033204801e089c877000060802a080f2b30007bc8018d1751c00320cf098002e08000a7080051b019d3500782a5184001408000e9080017507117500041b4f5c003042989400240805c8900993c80180821a8d0002c4804e28999800960800c310e2824808c080664701372c8058080332f001bb4835c080172301f3cc813c26c3f400ce09c9c800301398e80034080146b002940801808027350531f0805a05936400065c8f50001e02e6bc000e08001df008678802439b6b0002a08007e176418c8066293e10000a90813c0024080008b19a0dc801e2992f8001e0b4b7c01080556bc02900800067626d44808e88065000480800373080044f005ee1000e080193101907c8018080913300827c804c75252c002ad5568801da,
  0x80010d85c17080aa1d404400a63c60300020080044f077e708082080010708001e700dd0500320800655026cc88046080007f01ee4c805a082e7b3000168808a080013d0f3324800e0801d95047a38800c080007fa838e0807c043b18001a0faaec003a08005db0123c08002c2e69401f808c92ff00001c818614be400004041238006e0805b2b000bb4802804a274001e080386500b6708048080011908003ad0444c10008084370022201a9d401bc085c8c900002c80e404c61c007608616c30000c08024080083f14ad0880245aad7000364e7074003c14865c002408012370f1af48002080098917eb80808208003df080040f006c6d0006460470000e0801cc9001fe4803c08187d900063480f6080245f010690800408193090013088062080020900b84c800c0806e45000254801208086f50140c8800a01f98c001208005a712b6d080320800f4300156480225e1bc8000c1be010003c0800dc904af588026,
  0x1d665802d873c378042c08a1a00144080696b003ba8801e0a802c00120fb068004607cefc001e052e90008419e2880050050608000c0960597000010804e01b89c0028037134002a020cd00006080815f014514802a046dd00024099d37d000018800c153e700012261654003c0803ec905aedc803e08022630f4c18808a08050d5013c3480d60809127006048809c134a6001560804fb7015414823c0258bc01b46bdaa4009002e5b40012080095f006450823408214e1000378805a05ee6c001a931c00000c0c3b0800060806a070010dc80b408039bf0015748016029b0800020801a3501b3c4800c89e0c400185fcfb400400805c7d013a04801a1a3cf800ca0800ffb2695448014081ab810021ac80581c33bc00020802a1d02a788801e080020b034b34801e08000e9276320822e0807baf00236c836a,
  0x10006400a80800641029c0c80660947c0000a080033702478c803e080e6f30001708004141df8000c08043cf01d1f0804408000bfb0c708c02e7adc0c0060080046902e0a4800e080bbc90005b080180804fff002ce0800a0675e4003c244fec001e080244300376880243785d0001204599c002a3d288800124b6f24001e5c8d5800126cddc400185d678c00360800f25056e98800601a09401f819e294013808018c712c30c81e0080120d352f8c823c0820eb500050c80060800851032b7882680c2028001a08017f5000d34803604ce0800060e27fc00660804bf1001f008078dbc5500016033bf4000608024b5003048806e0802353005b04803a080021d05a4c88060052c08003c080db55001c50801a080085304471480340801d890010bc803e6870580040579a08000e455cec008e08001b1795a8080600800517022740800c,
  0xa95b00034039a98000c08568310002108030080057709b5b08080080005908002651be3b1001e08019fd1792c4808408065fb00be948066678880007e080156b000d0c807808149e9001dec80360559a80004198ea0000609abfc003802b30400460822ad7000168804e0834c5d00051c81be2b9100014a2a2cb4025e0800095d506b0800a0801ec1000744802c9ef204004c3c3e94004e1903b0003c2b3c08000c2e338000080800c070033b080420628fc002e08259390000f0802a1b1e54008001c19c001608bb001000090825808005adaa06a0800cc784f8001206e4b4001a755b3000a60800a3d91190480500de2b4000408002ab011874807e0d050000ec080043f4d93388102080019100a05480c008013f900229c82e808001e7013cc4810208007f70051b08070080efb300027080120800065080014b140455008408001610f1344800608001b701a478812e,
  0x10743000445f6038010034ebe8002606056c0010080085f013884802c080035508003a101eb8d001e506d0800340883fcb0000c0815208001250b1b2c804808011830b731c82e008036b9002c4c802023c90c00a2089ba800fa0800119012f2481e00800943014c6480a408032cf0908fc80481286bc0016254df0000808067ab00c080805809291000a40800b6f005a58808e08f0937000024803608006cda8d200809008000df08004eb02baa1006208bc2d30000648018080ef2f0043b4801205d1a80064905d000060064a40002c0d3d6800161fb4d4001817cacc00420fc588040aa8ab0403240800d1309080c800a5cb6f800263cc01c004809b77c001e08c533500008080160800b997a3a54809c08012c100387c801e01d6a00030080b3f9000480802418bb38001e0802fd1005184800e0800655044c208040080062f0085e080d810adf00020,
  0x80063d857460800208005cf663cdc805204dce8004259d684003e0819501000f68802a08011ab027eec80600808e1500060480183ec06c00100815647000744800e0604880004080026950aab0805408008e90023b8803808000ad02643880340a23f0003c5330b800120b6514003808020fb0012948042022a60007208032b704da8c809417199c000208000530800745053a51004c08001010306d880365697b4001404da1403280800fd900caa4825808000c7153f0c82720804e3501490080340804b770152e8812608003ad008d3c80140808a850050e4800a9ff7b00032080094d0808c4801202c938000a0801795002d84803208b7d7b000070802e064d04007a08002ef0d80408004180888007e0801e2f000a1480260801e07011330800c08009890052a8800c080e7c50002c08034086467b000048800833ae380010080034702e8a8802c384a9000480b8ac0005a08000e90800337038655002e,
  0x2770000305bd62000460841a7100033c801448cf7c0048c533ec00600800c910e6d5c800a080010f02a468803c298830002c0800443004bf8801008006ad04792880c0080157d0500e880b60383a40030080011b72a474800a08021850023e8801e46b06c0026b3ebb0006604322c002a080f1ed0004d08010053070002043a8d00052080048133239481b2080013308002ef0722f903f6080dcf9005ecc809408003e505841c819e08548150002e88008a245e8001211c3e4001e080032b29d8a880be0801faf0365c4800c154164000830ffd400b802c85c0030080040903174c80140850dd100022c8046744e40009c080091d0880c8803c080655f001cb08014080329900f6c8803c080109100ef5080520809a0f00d50c8002c359f8005a0468640120be03fc07ce6449180004068430000c08000df080059f0255190006041c1c000c0801aff00084c808a,
  0x223280002e080064d00915c80fe08001c924c38880100806187001938801e09280c300002480140e40bc0004020f040096080de590060f0802008005ab0fa150804e081945700070c80100e9934000c08001b1012624801e0805dc10184208030094740003e0a1a7c004808d028500004c808e080006109d9f880420800cfb01cfd48012086a579000150802c0af5c3700000880c407965002a20800ce500478c81ba2022d8000e140ddc003c6382ac00463d0848001808007eb035808805c07c130002e0800061080016f1487dd007229de10029008010c9074950805a080089b0060f48016080038f01e21080120204cc000258e0b80034080107b345d80801208a29d3000024801a0800833024a7880960801d890a519481300807a270119c481b8080316d06e98c80a20800a310c8ea88022133a0400720786c000060800b6500fb34803e0800fa700660880d20a90c401a8082107300036c8122,
  0x80003b2a280880146d7c20001608024f7001a94804808008238f57ac803637807800926216ac004608068ed001638800654d92c004408004a904b91480646d0cd40014080b0ed008fe48034080221b039bac8036080ae4f000330809c0786180080086dded00005881ec08aa1bb0000a081600803ae501dee082284afeb00060239f10004a0800097080044f01e125002208065e301870880060d53e4005608006f70166c0810e0e2234000a08028ed01761080e42eeaf8000208000476bcd44803c0d55d4006c15c194000a65466000383e55b000e404ccd800660804e4f000ddc80060ab3b0003608712db0000c4800608031c70773a880dc08076df001c2080980e96f0003c0803eb9000da88052081658900048c807208094e1000db080c008001010168f0802c8f328802f408026690a93d0806c08008f5001d98821c0243a000166eccc400500e9534002a,
  0x8014e700250880c66004a400480800d8d0a38cc8044081ad190017248006d3b4580096080029514ccb4800608004a901d060802a051a64004e19979002641639a8043e9f4894014428a42c004c8ac4a400a20804223000d9880320800c5b2ef3c4800401a4cc0056075170000a0804fff00ea24805408110bd002fdc80180800ac10116dc80326d45600096088dfaf00004c80e21af07000300802d4906c9f0801208335210001a480020306e8004652f71c006e080089b1a048080a80df43000349eadf8007e080033729979c802057bffc0054080ac09000d3c80b209e580011a0801b8300ed2482242df1dc01c00d3554005a080013708005ad014371017008000e5012c708072a73e6c004e4fc4f0010e080038b030494811a04ca20001c0823939000e88803c08236ed0004b0809008000a3059c70801253b7dc0002548ea80010,
  0x2eb7e000aa03c284000a071ad80026080220f00100480480800e9502267c806c03aad4004608030df00bdd880e4081a94d00015082b202dda4037208002aba348c8800801e8a80052080037301eb7c802006080c004c08023c511208c8050495e8c001808000c108001252595bd001008015c100d644802a977688008c080001f080008309664100300806c97003460802808000df011a9080020967f3500001480220806bef0002e88074085d2c50000a080400808735014a60809cbdad58001e0803ebf0004ec802008008bf67afcc80420806f8f0002d88048047a68001215b91402b6080a7b90005e880c608026810932c480980965a6100001c80a8080032b00db4c809a08021f1000888802c0800b6f0cee108048546e6000941722d802ea01bfd4001c0d1c94001a01b778002e080006b04ec2480360817e150005108054081cc7b0001388044080006704600080a00d5fc0003203514c000a,
  0x3e02000e40800409262c58819e1d206400640a66c8700000c80bc08006830af7cc80a00800b1110dcdc801a0812dcf001948802e0c378c003045fb1c002a08001e707b0a8802c080003b08002e30d3c01004608000b302bbe4800608006490025c8801408023dd03734080a60803ffd02126480140900b6b00001480b409301c00584ac274008c031f1c00401e7464002a5efd88005608018d100dc6480963de5f00040100016112843080060863b6b00003c8068020cb4017813c89c010e0813153000ca880860443bc00280800cc715681c807e0807621007ad08174080e129005b988426080360500c264801a08000a70246f88018086cf8003018bfd800420809ea100092c807e08003cb08003fd00405900300810a830018c8801003bd18001a98992c00401e174c00200f19b4000408009f50079ec806c0802db504e20480601cbd8c002c28b41c002e08005cf07b4508108,
  0x800c9d0ac50480100800b6500be44801a080006d041b18801c08000e908001370ef34100060aa388300000c800607a23800083bc72800400eb4e8002004fa180046080164f00e034804e08003b90244b0800c0807e71000b5880120800445030414807a04dc80000603d39c000a14a1e000120800bb7002a0c804a0800d4f295048808408002230180a080402bab20000c080006508000d306925900a40800377037ac08004513b58000e08041110436dc80c40a935a900000c83ba08001b1061fe080b44b71880030080031308004d500d09900020cc19400060fb218006006f9e8018408003b3004200823c02a848000a6bb79400080825769000b44808a08001990179308004080e3270004f8801a06e92400820267f0002c043f78001c0803d37000480800808003733bdfd0802a0801af3000de480346f3aa4002608559d5000058806c0800959484bd0808e08044fb001a6480260bf3380084,
  0x58b0b00030080091d007cd0802a1dd7240046bd24f00098080055718d780803c2b6bf8007e0800de70246c4801e08002690f62b080040807ebb002ad880140800be905cf60803a080db730066e480f808143c300086c816e13a960001208000ad03b404808402fe94001e0800e7d061078807208707a50001e48520080064901ff2c80b4080429d027984804e08002239922b080680805dad00040080240802e570010a8801808fa1530000388006b1c6ec0060564194004e371ce000163e750400060802e3907b2288012080096b35985c80cc08067ab00129c8026041aa00004d54b780030a21f680024208770003e48a7ec000c0f4bbc00060802615103f70803416fc38020614c0b4003408000650c8eec80360824e330001c880081408b8001e08006bb003524801605397000261ad6ac008208004a902568080e608007f700f66481860802c390723b8852e,
  0x434c4000c09394e100003c806201aa08005e0800b5d00ec94800c86877c00b008005cf0166fc8022043a1000120937b5b00000c800220b28800280802983002c28806e041fcc004208001b715821880700510d80012080089b00ac44802608013ff000e088016024edc00021f19c8002a73cacc0022080c347000ba0805a080291101572c8036080006b080007f06ce4100020801a35041e1c803a08030a90143b8804e0800a39065694804889354400780c21fc014c080569b00055480400f3d1400020ae3d006e2081c7b70000fc80440800ce50063c4800408022f7004314804e08015cd00552080020802c870297f48006503750003008005cb026230804602310c003208003b9004340805e08148af00059480740cd75990000048006084bb6f0003b0800608024fb003d04800401af34001a080010f0b6c388064b7d6800090071be00014157328001e08275d50000bc8006,
  0x81975f0001b8806c0808e250001c080aea749f400be0800b650033d8803e7ad83c00b2080040f0950b8803853c6c8000a080021d00bd0c800208000df033680800ac33cb4001e08131b3000e10800e452e0400760801d2318106880260800f4303442c808e080363b063e4080320805c8900af048094086aec100003c86ae0800d85005c588050105dd8002808000890630d8800252b5e400420812931001c6080522ee3fc000865be14002202bd58005a0d15140008080024111164c8030278254001619ae38008c0800359695000807609b6c7700000c808c080de9d0026cc802a08005bf003f98805e080399504c3d4802c0800b9300bf84804c084c09d00017480180830c4001e0801633006b108032b619dc00480872b7500008c810e080006506fb80812008003f50e65c0837e451774024601b8d8006a080d8670007bc803608005990369d880300800683022b188048080241700c2288072,
  0x1b55400640a0771f00000c80687845f4001006ac8c00142128c400460802e93002538800808013490063f880c4071c70005008039a700431080160800a9723975481580c6dff500000481a808002f508004a900f44500fe080014b08546881680f15980006038344006a09b1480164086b23f00019080543ff71801f022873800203dbed800100800773042f488050178eb8007c01c9b00008080c031000140800408005b300d0f8803008020a1000fa880120344f4002a080a80b002e208098424630002811e260021c08ae089000018800e080061144f7bc803c08008c3011d94807c08003fb16440c80482c34b40132bc5f980120046f0800b00801b91009d4880ba6e7a94005404b8cc000a0815be1002178800e0801b3104aa4480060285d00096080008308b2348094080160f000fcc80e4062f34002023ef64013c273b7c01e2,
  0x8024cb056df4800408009e300ed0c803e04bc1000546fbb580432171b0c03a80800dfd07468480be08025b10159a880020805c1d008ffc8016081e9770000a880442eacc000c6084a25700013480462e75380092080457d0017448058080c1810004148006080a8b50006d8800c0804db1003b1080305d6930001408b8e80016a9ca7c000c11cd240008080b393001144804e01d6d8000c04ef200046080022d034134801e080128f0732a8809008036230004f880062536a400c002e50c01c2050ec8030c080136d0065d0831e02ab34000e8259c80018080019108008dd00b289003608011c5285f34801c0800a610300848014080a49b00017c803c01c8a4005e0802291002bc88086082e61f0003a4803404f0ec00020823bc1000f70802e085637b000084806008018d9004aac8014071104007209d95800a6293004009e0818d1f001960800a0b9cac005c,
  0x8004931419f8828e0ef6a4003a0803fcd0208c8803208001eb0609dc800a27eca00014b308a800460800083030a5c80362b4b80005008001af0dada08004090b71300001880240802ccf0469508030080e131001d708020080062f002c3080180800d87089a4080100803259013b6080143b24a80018859a38000429d3c0003e08700400040800e09003f548002080007f0800107267669000408011c50654908024080281f0009d8802c05aa1000d20b7f4c01a2080023b17032881ce08001a5019e6c80440802c9f03d514813c46374c030e08035c300221080460800b230b87f480020800bc315b060802a0802231026eb4802e02931000120801051019d1c80380800ec30044cc804c0cf4a400080b3f84002a08009ad034c608012080801d006e2c807803c79c0024b2c40c0024080ea850002bc8004096dbc00060801d41154c0880540800cbb0627c0801808031d5009870815022af70000e,
  0x810bbb0029b0805212831c002601c120000608131cb00055480182ec66400120800b3f045880803c68a268000ad40e2c000229575000b22ddaac0054080a153000d748054080048b00357c803608027d1005310806201b8b4003a08195a30005e880a408041cb03085080c629c0d4031608006a3007d2880de08021af02bcec82e2075cd8000c0800101018c00803c2061180110080549d00afd880040bbc20005c080020b034238805e0800859007efc8026465ca0002a080202900102480641669a40054029e74000e8f834000520ab72c0008082eb410000d4801008005770065c48006080010f113ee080800801e0b180f20803c10550800245566a00006227c9c006a314ac00002080085302f87c80a808002650148ac81ae08004a3199470800e0834c7300004480cc087a3f9000044805408001bb00868c80a8757a7400163111780308,
  0x20a57c00a2080096b00951080300802ae30d035080682266a0000c08002f900902880126f8b0c0010080e2c900339c803208000593cd46080040326e80008040948003a08005f30696e480540800e1d5053ec801e01dfd0001a7bda9c00344196dc00800802737027c6480220798f000020801ea1002aac8006080285b01b080807034ad60004e0807e35000ce48032095060003a0a513cb00000c80181290840008275d1c00e8080276b00695480020801e0702d658802e93a4f40068278c2c00780996bc012a08006851078f880025704b4009c041cbc003408017e1009d8c83c60f379800e608001d3080032b04373d024a080100f092778800e080156718f5cc8028087c073000174801a041818003a0801c2b0297e4806610ad4800180a078800020800fd100238c802a2def9000340802b6f035b688030025ab800804aa268000c,
  0x2b784007eade44800f00802acd0035f8838a081800d000a3c81d4263ce400be01f5f00002080824f0002bc809a08006df002e988050502b08001c51d500001e0808c470012248006c073980048173928005a0802eeb0597cc809e8040c800f00b184b500000880cc082ce01000340801c0800ffb0084a8803c081d40500177080361a4ad400ba1eba90002a030774006208001b100d138801c0805ea5000420801808000a7080015d41ead1003e0bae52f000004804c080015100c774803c06479403de084a6a700007880c80809b45008e5880160a809c005c100214003a080017b7cd880806c0800125666228801e01cb24002c54968c005a0375e0009ca022d800a0b13168000e02873c00a808016d9002914803407b6cc0096094bf0300001880680f371800420b45a400220800199079470805c18c8d801980803fdd006e9885aa,
  0x80b9b7001cb882c40800b990089c080fc082ad67000088804c6900f000c0246c900008116a20001c0811333001998805408069e5000540800608016f904fa7c807805ca24001a03cc50002254ae540032429a88001608007f7147f6c80180800fd1002754801a080059300408880e48b8010003409a038002a080358d04fc14804808012b51ee154800e2285780124d3482000680801fe1014ab0806a08018b31bec3482420512a80016080d6c300369c85de0952f0006a0293f4003e1f0b800016023cdc006c080c0910007448026025f70006601d8e40004080102500647480126b6ad8000c036de000300800de5004a4080084e935000160370a40038158144002a0800ec30e4ac0802208001330edc0c802c,
]

theorem S0 : RSFrame.seg 52999639000000 52999639997480 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410400010114500514510114110100414414014510104104010414114004410414514100514504514045554510415454411514515514114055455511545410414555550515055555515515555555514555555455555455555555515555514455555555555455555555554555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999638991808 0x0 D0 8030 = true := by decide +kernel

theorem F : RSFrame.finOK 52999639000000 52999640000000 52999639997480 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410400010114500514510114110100414414014510104104010414114004410414514100514504514045554510415454411514515514114055455511545410414555550515055555515515555555514555555455555455555555515555514455555555555455555555554555555555555555555555555551555555551555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999639 * 1000000 ≤ n → n < 52999640 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999639000000 52999638991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999639 <= b) (hhi : b < 52999640) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999639 52999640 RSData.cov b hb hlo hhi
