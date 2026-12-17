-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_50_b52065274
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:47:36.035686+00:00
-- url     : https://prove2.me/submissions/d5e74ac8-c435-42a4-910d-608832cba4b3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065274. Every even n in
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
  0x80205f0fe19c80140625dc000603bd500010080045d0f9b108032080015b3595b4800a0805e13000d0880380802e010013d88064081c91f00078080720333540108080151f03af14820a0800397087bb880ea030f9c003cc22fbc004421afe400480a0c34002408001af2d22c48016080010708003d101242100501141000048befcf00012080521900b05c80783e0614006070eebc007031eda401a608007f70f205083a8746ea000842248b8001e2db66c0046081e8bf000a5080320a82140126080189d06b060805825e510000c0854f710002b880120803dc1033da4801204ad30004808029ed0cc9008008080f223002d50803c0800f7f01d9488040080082300277880cc65d5a000022053dc005e1c8ba0003225f654001c080071f007944800236310000760801f990113948002080020b08003b300ab1100420b408c006481f11415e6,
  0x800d4f002394803e0803afd0077d8803a080fd6700090c80aab0ce0000040800161025848800267dd44000608027b30030988064080010f021a20801201a5d4003210d0f8000c080092312f980802208054d1000eac836e080a1ad00b920801c08029a7000708812609f8dc002cb7e2ac00480648ac00460803ebf004c6880e04c0d480352324534006e0f270800301e2398000c8e5d10003a09459610000248008080f78100097480040802cb3000594806802044c0028080e0b90038dc80fe34b35800b2087294006e564ed800525fca24004813c01400ae27ddb8019e08003df05d15c80b60867ced00007080360802f75057eb4801ea1cba800048866e0002a137064001e108b100008dae4c0001c08000d31d080880660802221003cfc847c0801cb5001bbc800c06d7140016080116913b30080d2080002b0800517110305006c,
  0x80134905a1ac81f808013910018d4801c08000ef0384b4806c0806a8700057c80060d53f00032cc0994009408003e50070d4807808009a394d90480069bf1d8005aaa937c01100800e8770853c809608002ab08002e700683900de080201d00142c8094396e94024e51e7f8000c0807beb0064d0803080c230000a080d29d00092480540e735400362ddd88008408cfa00018023a9000180802e9d044640801e080080506150c802a0801229000c3080301dc9700006097b2fb00000c800808c2b8100002c80102a77dc004a456100004e2155ac0414080078d007a14800601d15000340804d33001e48801a0b9601300000480100802c7700084c804a0a38a000820805395000e1c804808009592a33fc80540801d7516e51c80560801c45005f78805e08004495a2e8c801a0800e9b4dfcd880e40800265006d40823e09275ad00002480e408076c30017ac8138080160f009d148020020bcc0004,
  0x545f00106124b2402060ad72f7000008815408000b3080910803e9ea2a400240803023000e24800408000ad0c1a7c80420800151080027700b041005a080006751f234800ea1209000d0080201b0028b0815e08001fd0921ac81de085202d00007881160802ba30039348204071024003a08000e56d7f10800608196b10000cc800c02603400140314fc0018080228503afdc8060080099b054fec801c082604b000114804802439c0360567fe4004e08002832a73508008080015d2f7ec0809608067310010f4803ac97920002cc26908024008008bd00c44880660dacb40034089054d0000848026080073712450880dc1da6f0003208002870143fc80a0bfbb840030082512100009c8024084b7c0060a3f6ec00cc0217ec00380ff17c00700dcc74000868c644003603bda0003c07cb38004c08019db0379b080200b40700058080001f1474e08062,
  0x11a1080014023f30000a2a1e24010a08012fd005f68802e082914d000294804408436a90002fc80e201cda0000838539000c43e87e8011092b4680082080016100e7cc80aa7bb6f0027008001e712e5f081260b990c000a08005fb05b8f0802c0802d49000908804602651400485879ac006e080399b0004008046080495500054c82ae08025970006b880a80b5dc800185de398001008e2f5d000018801e1de89c0056080577d003ad0801c2931d8004e03951c00120800b6f01e198805a4c44540056388af80058080009d1208e880d40812f4f0001a0810c08731bf000048812005a70800141eb860004e1bc1c401da06e090000c0800c3100aaa881a80802c1708d22881b808004a337f0a8813c080003d08002a511a84100060802ed3006d74801808048cd0003e4800808077410003bc8012060ef0000a0815f430003fc802a08053ff000318808c,
  0x8005c900d40c808803e9f4004e0800821ca0ba881a482a670002a9d49dc00368abcd0001e5a0bc4008008125050001e4801208001f3080024b00e47100700617d001860800dab00405c8390131d6c03000809c65007a348008082f273000104802a080006108005bf04e861003c01b4e8003a0816249002ea480081ad91c002a083af21000050801208005f30dba0c806008025ab0007c4801e4a977000120805a2f0066a4800c08be9bd00004c806a0800557015ae08008031cd0002a08003730082dc800a0849933000438800c08000e30800779018b110002080183b006c1c805486d2e4005425381c003c0805d190008cc8012081a8ff0000a080304b3ec0006008010790746008004081045d0002b880020897ba10000dc803008017c905a95c8024080114505661480b4080111501b46480b21924800026086832f000064816208275001082954e00004080165501cd88800c43f140001e0894c390000848036,
  0x80148d05ea4082720803cb500170c800405c8a4007e140028002a080118307ccd4804e0800acfac7e98802a0800eb1022eb4803e081fab70001d880460800a9304cf8c808025526c0094b416bc003e08013f3001b38804c080085f00219080540800a3d175c38803208016cf06f58480b4085fc1500003480c6021e300028c42c0000a40b8f1800062bc03c007c3de63c00ba080493d001a4080aa053ad40054080149f02863c800a08000d30e4810810a08005db59f54c8052080b993000fa8803008002c5098b98801808000b5cf9cd88054080051baa934080860800d4f2714fc82a607c8f8021606d84c002208874cd00004880380aacc800580800f9500f6a88030423c1800365e0b8400443326fc0016061c680006080131900308480441c36840040083f33700035480140803103007b1480166230d0001808003f50f3240809c088c8df000138802c08009ef04c3d08006,
  0x2071e000300803d4300e4c0802c080003b08000470768c9000a3460ec007808456f700009c801e630a680062084405300004480240d92f4004608001c1080036d00ddd10180080065b154a7081560dd064001408000bf0a5434804c08140090000b480200810e1700032c80660806341012938807808006f719f768804c08022b7000ff0800e05f42c000608002cf005938800a182d9c01081f15140158c103640028106bb400500f9104007e082343700008880220c90fc007ed77978011674aa1c043e0879825000040802208124790028ec800208156f500203880240813b8b0003708004132a9800741309c0003c0800de70016a880480800281049dd8801c080077300960081020802a83000fe480840903c2500003c80aa08000c101efa0804e0804205003d2480ca08001df080062b008251003208037f7000a648022080090715775880ae0800a6f070c8c808c0801181004a6c807808042290041cc80a6080033701fc68812c,
  0x1855ec00c0057b4c00621dd1e800841882f001980801931050780800408a5001000018800e4462fc00ac080003509bf64801808018ad000b4c800608caa0f0000788036087d88100005481760467f0016008001391dd3f08116080035f00f32c8004082ebd7000444805a08001155760d880b00800175080062f00a139002e0800ddb2db22c816408001331b803c81540800e5902fe2c80e608004cd00839081ba0800095036b1c808c5c3fec00460802ce10076c88002080089b006184804e4e7e68004c08027b304ed808038080052900725080040800bc3142bd8807a088e1400180fb86c001e08069b5003ad880287c3338009008000b30bd8e88390214a58001e088a35b0000b480860800d3d025b5080100800d1f02445080360e759400ec0800071a0de9480120800ffb005918802408053b9001d008012080025f02122480280801115021bac801a080089f003ba8801e10a36c00480505b4026a0802f050671c8834c,
  0xd7f6080006080224b0054ec805a080139301b3c8810c02c8500096251d24040a2360b00132107224007e08113dd0001708040080cd57000330807e2e16f4004208004cf033f908036345b94005a753750003c0804e5f001c0880240847b550004b08096080166902c9ac800208010e70100a0801e08092c30034b4804601fa28001a0800233108d3c801e081720300029880240821a4b000f20806a08283b500012c80085f61dc0066080202d147ad080360a54e4014a0800773ab0d7081020802c770180d4802e0804de10231f08042031e3c002c080007f08000f1056f750052080089f001d10806e08000c5115b5c801c020ff4002a080079f033e28817a026c7c001808e3bc03662f272801a608001f701353480a808000df0805f481024a607800280550c80018904ba80044267f70002435fe88002e2f4624004a08002772f68e8804811ff080046,
  0x287540028080b1e5005ae48018080434f02811c803e08006cd00c5a880280b29f8001808004630032588008081a2730004a8801e2948a400420b76e80096680d7c000c0802e25001aa4801208021850b65408054083f24d0000388070080029324382881260cb36402185095cc0010087dc6500003c807a080bd9d002c0880245e1de000ba08038350031fc81da08003cb014b588066080059f2977dc8094080008303471c80ce080327500a0188004b2de20002a05de940054aea764001e02a40800d81f957800980802a83010898823a080037300f01c809408001070148d480440803a1f00059c81ec0ccfc400ac08000673b18f480748c96d4002e080141b10cbf08026080082903139c804627b9e800120650f4002c418814005e07b420001808d365500003080660925ca100002480c60855a3f000048803008029d701489881f408003e50a7cb080300815f350002b08024,
  0x8002cf1caa488008ba3478000c077c900012085ee5b00005c800a055bd800020800e950261c480526fa89000060800e7500480c8048080023b40d454800c7a70540026080decd000230822808004e1015140821c49acd8057608017b923b05480464087b0003c1af38800020825a2d000434800a080a9bb000a80800627744c0006279018005a9298bc0006080472f007c3880180802abb0005b88026080a175001064801c0800f4f008c6480020800c9106f670808853166000200803b81001d608018080e507004e50804208009c75bc624803c0800185012034801c0865615000054803c0800373080089f005bd5006e01d3380010080045d5283d8801e0dd2bc00740800c1100869c80dc2754fc039c03416403240801069001a1c821608004c1d0fec080c6080031300891c803c08017cb01386c803e080044f227b40800608060d900a0348006080259d000608800408001cf14d8a08042080580d003cfc8014,
  0xda50c000a01dd30001e08000611da09c802608000bf06890881300800071073db8800c08058a3008850802c398798003456e9b00048080d8230031808060034a40004a01eb3c01ae3f6750005601ccc4009a093df050000308006080222b0c0d2c807408005fb006a6c80900800eed0024ac81ba0800949012318802c0802f0900085080d0080309500105081a69115ac005408000b5080013d017f25029e0809b45003540805642338c0022080067901e9f0803608000a3080038b018e1d0114080040f08004eb008a25002c0cc64c001c08000430dc974805c08005cf0316c4804e073a78018a08000a70cd02c80260787e8000a084a53700009c8020080b71d00019c804627f8b8001e0804e5300d0bc8006087870000e023494004c0802ce9000bf480f008004d50b4564817c082684b00006480d20800371006220822e07fab4028603c19800d8080f2ef00016880360800f290020c4800808027e3003014803a,
  0x80005302e3ec8012042a20003e10b79c0012080008308000a304ff41000692ee4400220809941005f10801a4b1da40012219278001e080c22f00145c801c0bfcac008608019ed004eb8801008004bdd059a8805a2ecdf4003284b7a0003c080468b000398803a0bd2dc002408006a10191948006080060704d760800e023c2c008a080205f01c990808808020b100e3a080b40dfab800aa823594019e037748014808008db11f5f881103fb6f8006c08001c906fd60801e08005e7337804805214628000bc08001373ee388802a080058f01858c8364135bdc0086161aa00022212acc001a1300e8002849057800180466f8000c0803f910492f0803c0244c800540804789005fd0800e65526400640802ea5093fb4801815c7bc0008ad7a3c004003a194009208051710004d8807c02bf5004d6ab7cc40030,
  0x80035b032c44809608028030006688046080028d0120fc8018080069d02648480c608000fb11ce50800c2248f801b80817fad0005d88268080011b0435a880aa0da87c00ca088685b00003080020823789000134801272537800960550f4001e080391d049a6080483b609000180802e5b01412080a0c80160007e8ce5b402de0b251f500000880f608acec5000044800a080107b0017888024100001d9859e0801208003d7013aac8006080149f048ab0809e023b9c008808035330017dc800c21249c0018080029518a38c801469fafc0030080094d03c8e4802e0817a53000f4880560e344c004c16ddfc035a0800827047340801808019b50047d08014497d08003a080006514ce2c803e7655d8001208001a5240b6c801808ff0fd00002c800408001eb104cc480de08007db002b20800207675c06460448b000024e488c002208019150354d8802c095930000608005ad2901048010,
  0x8118e5000ac4800c023924009a087d3330000c081040f2c0800062af4f4003a082fa79000a9880061fc38c000e083aea90006d0804808007e1028780818408029bf00673882b8074808007e0800709228abc803e02b670000c08001c12cc52880220802ea30050f480b6080d09f000488802a0277ac0046041dd800240801e2f000c60805408013df237b5880800ca9b800540802287009130819e8a65b4022608005bf02a228800208002d7009fec8016046f08008a0801c3d002814807a14eb7001988e1f200004a93fc8005a08019a3020e74801a6f617003d802fcc00042080028700ccec801c080402b00114c803c08034190121148002080051b006568801645c4bc003c080065b7e285c8042080176319b0608018081b9bb0014d0800c246168000e04ef7400061738f0001208999c010606384000120800481005cdc801202cad800aa,
  0x802cb7002a248006081f7410006c080383f15100022091fc2300002480060803853000780800c294648004208030550029dc806802fe6c01c806dba4028e1d3a8803c607018c00be03d32000380806da5002a70801808004c70464c0804c0e66580060080193304a088801e080152506c69c803608017cb0c1ec08060080013391aa008020080722f0005c0803c08307ab0000e8804e02e61c0048249c2c0046b8e69000780828ced0004e080120f1af4003608004a900bcd080060445d4002a0807a57001170802401d7a80092080e98300010c8108080dd0f0006d480b859de1c02c408011390b04b4808a0e3cb8005607639c003c04513400400804d8302f52c833e0821745000508803408001bb144f608018080e287003c30803c080102121b9288050081d72f000fb88018081507300017880100d5738002699b5f4001c5347ec006e1b3d48004e,
  0x98d88b0000248092080110b4bdac0801e080ca0900067c804e080060daf8dd88016080170900155480440cac62900000480542b90c401660805a29007440803608175130003e4873a0800b1128f72080540825080042080621702783c8040027b4c002a150ea000120e1324000e0f11e0001e0c84a7d00000480420ca5e000540b278e300000880649a9fb0000c08000591e98b88054080457703d4d080680922777000020800608003d7019acc802a08001750f6400804808001850618d0804808176270000e0801c137448001e08025cf006f8480501f600c00100ce3f401080814e610001448002080ece700114880900b5bbc100000881c808004a3003128829a08032ed000c44816808083cb0001f48226a1326800cc7f1100001a080183701c73c802a0801327354f38801008008bd035c58802003a228003a082b98700060c80380814a4f002ee480580804d0f00b6ac80260566f8000c0956ce5000020806a,
  0x6162d800741950200010082c3e30009c0803808018711134b081cc0821295000168800c08000491499a080663adba4000e562eb8000c0daf200012287174008208005fb019ae88048205f0801580800469033a5880c408000d3107d9080661dcc640128021b5c0394082a05f0001d4804e8a7890000816f1c0001c4346b8002a38b04400620374500034265bd8007a41f234001e08e98ab000038800c01dd4000301bafa000526cf2340032048638004e080003508000b3044d8d006c06fbbc0030080220f073ebc833a08007e1003210805009f286f00001080dc3527e800360801b73074ed480420812fe50007c880240800137080022301a4010264080b71300085882600c0aa8001606224400201c2afc004608002510199808050080085d0186e0801c4c681800060800cb32c7bdc8048021624002643b940002e,
  0x8bc98003008009eb03217880780fa54805ac080033500a020806c0800ec300436880025f0dbc0064804474001e08000710e0b80802c0801e0700492880640804fcf001e6081580809acf0034f081d208016af01f67480ea0801d39180078803e0c05240012058a08004e1eebb4001e081c50b0017c0806c021ff8005408bb975000040802e08269bd00009c800c080107900dd04800e080020b2b6070804c0ddfb8001e080090500594c801407169c000c08006d3006d3480ba09e6ae10000088006593ec4003c0804f25020764850a330cd0000a08016d91058948012caa7180044080ebab0032f0805e0f9dd4001e5e8f180056060a540126080151f04be20829e08009894d97b480620467e000280507f0007409c3680052704964003008004d506a3a4800c08004e18660648026080008b08000e35830c10018043f70000a20fa24004405477c0016,
  0x8035090308f080120409f4002a08004491798d8800437c410002a08097cd009bdc805408754c005449f08c0014082c04100007480068df1b8001c0800fb301bea0805602ade4001e08091db000ef8805208051a7008ebc808a08020690090c0801e0800dfd2358b4803c080224b11f994801e125670005a08003a10083dc806608017e1105bd085f008030850248b080ae08021f1096e2c80e40fcc4400700800b5d7c38cc80180802ecd08c3c4807408093c7001f3c800a08044bf00b34080f80687d0001208027a7002684801853cedc003008046c70025dc808808092b900660c807a0800f29433708804869875800100800bcb0108788072080d28300042c8066617f58000846e508001c080145917ddb080180b3ac000723800003daa27c803e1000067123220803a08001a5c1d544800c081d4170016bc803e08118b5000218800a082cd6d0000e4802408b44c000608005cf0273f080440800fb5008ee88070,
  0x8003ad2509c08004046ea8004a080203300e06c804e3e66d8006608021730085cc806a0483d8004208059e3006264805002b834004608003050800445007069004204f7040080080015107e3d4802a0da7a0000401b04800560802813007d8c807808018b9069604809001f02400280820c2f00075c8672b1ccd8001e08020b10c04bc8008081de1f001534802408014450030a48034453ef40126080166f21756080a8080286700b910802a01ff8c002c0801f97003be4801e080dd69002bb880480802fa50024b8800ab5cb24002a1170f00056080035b0446a480060a562df000008801e080611b0003c48024020864005e06a578004e0abadd700000c804e08000e3080010d03e941003e201d84000a34d67001ca2d193c013e080160f01916080a60804f7b0013a480961a37d801be168e2401e40a119c00d815b97c021211f350006c01f4a80024,
  0x1912fc01fc08023f90254ac80420bd840002404864802d8080091d0364a880348035e00066084827500039c80560a2aecd000008800c0ee93000280c5d00008615de8c006c08248ff0000a4800c19aaec002208018df00a74080240800029061e78802c0800679349ee081d8233bb000cc1b439800500252e8005e17b2fc00860800373021670802a3c3f2c0028080193300366c80307573d4000805e27c0030084854007e08006bb2cf80081180807b1700219080a8080d58b00018084e008000973c6cc0800208123d30017bc804208042f10190b8802a669ff4001604e708005042ba68011e0e181c01ce083466f0003c0800c08007278d43688032080110b001184801006f9fc0098075db4001e080912700f84880306dd6a800700802e5b001f68800808000ef0461f880060234dc008a1cf07800780a8328000c,
  0x806ae100055880260800b5d0046f4800a080dd230004f8801208021af00198c80620831f7b00044080240a9a91f000008800608000b50d6484800c0a808c004c4addd40032019948000a027444024808000fb0cb344802a083dbef000220802408361db0001188070080f2f9000738831e080546d0004ec81fe169e0000da08002f5065abc8010080317f00b9f480b008040db0041b480900fe00c00121f06e800880801bbf0acf6880c0080055100331880324d524c003401d19c008413d13c001a2aa990000c1cc4c800642dbb500030081e7b50004b080c6080018d080023302121d015e08005ad89d8a8810e0800e7500241c829e04305002de0800db7263eac800c61e54400100848dab00012c802a0801a6b1b5268804e080bb0900155480020800d01005608802eb17b84004a080dd89001d9880060800241ba19dc8036080017501b040808ac3968c00040801f0f04f2b480182825f4005c,
  0xacd40002408001bb1edf68815c0ba3c00206092c5c00c04cffdc004e08001cf029c4880660811a3b0001b4828286de48014a50425c012c0e704c000a080078b002dd88092055064000a08001df7226d0801e084cee500003c800e08035bd00bb88801c080050b237f0080b0080445300f0208010415380004a080b69f0006dc800a3c0c48000208001cd0800283026ee501302326bc001808026c900bc64800c22b12c000c03558c0020a2d3b400042780f40014080380503c7ac80821543e0000c0f133800a408007eb001dc080360802159002ffc80520d02f00018071400009e1eb5dc03220fdf80006c082421d000288806213aaec001c080268105570480420800883008da8844a08028db0018fc800808d58d700001480ac5bcb84003004419c007a44675800480800151080051100fae9001008007092aedd8805008002950e99f88040,
  0x803f8b01798080360800fd30347e4802806755400320806d5d019420805a0af22c0012080568f00083880580800493194f888020080017b08001af0218c9005808000a32cab288014291bc0005408026530b3b588028c676c8000e0d4794002a05c0a800fa080122b3a6344800e08011a5001ac8809c0800fb3002b7080360805fb30076b4806001b09401da01fd50033ca9095800b402117001320984ac033408acc2b0000248018080228502a1a4804207bb70001e0c0e64000c095c040018080b449000f848012042a98001208000bf0132cc806e2b6b28007208032ad03f754816c080112705b08c80c808092a1007c7c80220539b80002080623b0036f480300801b6b03c1b4800c092f0c006a0800035322c3880180801a03094f08800e56e3dc0016080001308000ada8f57100c8058340002208001eb454a4c80d8bc721c009806e8b4002a55e1e80004,
  0xa39081000010801c081b9eb000a3880b633b2cc00c6025d80019808007db4eb830802808002efa0c800802a0801091055164800208000e5127478802e08002833c5e74802a04b018003c0800071031f8080060f753c000e0cd268000a0800c83057204801205a5a0003c084e61d000078800e0809df100e93c8058086342100018c800671493000380805107001060806042d6a0003c080a0df001ce880300800a990091a8803401b8a00036080d9d3004eb4814a08002d741412080ba08004eb02ddd4800c08003cb02148c801a092b600052beafdc001408083e90027c4801c02b47c0186080003b0800347077851000e07b81405ce01f3f8000c1af7c000b609a543900001c80420802113000830802e08002a500e6ac80383e1d7c005a6b279000840a3e3800580f4c680032045b3c001cbdf6240002091aca300002880220803e8702214c800608723190000788014,
  0x8001df28fc7480440802897071f84801635fce802ea08002396e2024838a0802875046160802808000c51b56108036080e4710015848024080399b00e3f4801287a2d8000208e1c8b00002c801808022e1041054801008018b3008784806c0800cc70174248026080130707058080540806e3b000238808808015970253c8803617205c001201a448004ec2310c009851fb2c021008f05c00fcba2cfc00060803d3700216880a00803e2303ac3880240802485009fc08072080277702dcb48002080042700d5e880460800649015b94803c02d4740012087b700018a198800026081027900247c80041e543c000608226df0001e0805a030e1c00720800acf11aac8803c67b4b0001402d6580058080002fa11ee8807808027b300742880d8793cc80014082a6d30003b080700674d000aa03f8a40048d9b97c0028cbb92c0030149394021e2f36c00408,
  0xe2c4003640826cdd0006a8827e1b94b400220802f800140c5ef0004c0e8d28001e05175c00667eb9d00042098562900002480906a5e34002608057af003700801856cb90001c080004354ff78809c082aef300006080480a04100066503f1c015208002a10056e08048080003b080010704de71001c08001bb010338801e080b0050014dc801e08009d916f62080da080663b000a54801608007f70279c080363f0324002c22471c0022081ea43001218801a080046901153480040800e8f520854806201f1a8003c08001e70260c083ac0e2068021222bab40052080020b024de08048427fb0000e060a34000a01abe000381105f0007203fe14001608009a35a58208008080096b076e7080160eaf9c004801d97c00740805aa901a90c80a25b29f803640810fb5000720802c03fab8000a10f9440020023d74001c,
  0x802dc5000744804e3b9f28001e0a74eaf00000c80180800607075b64808008006df5694c4801c0939d8900000c80508b2bb4002208007eb0029a0802408001070135188038089b8490000388004081df1d000420807808cbb0001a05bd8c00100801e3d000e4c802008023030020a4804243d54800280805d5b000af880480803ba500d188808008c35390000388046080155f2b1bd4827208001cd01662880100847fad000078800e6be834005a176af8005e042cb4003e0801e4f0029e081ea08005ad00288c82e4080b49d006a04800c46806400be080033502793080740802e3f0017d880100801ead119b9880120800869003edc803207bfa0001e0800f253e1acc806a1f629000680e4140013e0806ebf0051f4801c1e1efc002c08031c300b9d48006080034708005990094d9004c066e1000060809851000e4c804808027c50a0434803208006bbaa3cb0806c1eea38008e38118c00aa080b91b0001888084,
  0x61e2ac02fc08023f301586c807e06aea00118080011522d670806e080b5990001f4805a080077302eea0800a08000c5080012501f465402012a0f4014808000fb25d60480b69c521000be121b0c001eaeeaa80024080051b005a908006081aef300051c80360286f80002081dad10007e4804e0802d4d01ba8880040839839000090801a08bc1850000ac804809af9c00a094094400680da7a4002808002abb419d4810a080e903000118813e3dc00401d208023290841c8809e08013f3001604833608025810d6750803608e1eb9000034800c08007ed03a62480720251380010080135d001d88803c081b0b90000f0801e0803ed701d7cc80181c719c007282ad6000180800ab5017df0805a0800d8b14c1cc8074081814f0010c48376b8ba08003c0814f4500201080380800251093580800c080a2a90018e8806a080078da57d7c804808d81c300003c8030086b63500020482fc080c80300037c825e019f100016,
  0x80205f03647480569b4e9800cc0801849025bb0804e08028df003f2c808806b4240072a4b980003838b550000a0800d1300318c800643809000060800407235d3480125d06c0000c08058f90044e880bc081e4b70000d08016081036300083480aa02ac1000ea08004fd0047fc858608000f1080017f011c710068030400007608000b53fb7cc801e081430b0007f880c2061e1c002e0e3058003c08030370430808026038e1c000c12839c001207a31800480861a1b0000288018080142f001d1880900828c610000588048050848002273d48401c208005510078c0800ea6abf40010239c94006e050368002213b72c00360804ac3026298800256519c004c20b1c4000c0b05ec002404370400ce08071e100cbe080580803ae5007bf0805c311af80054a45cd0006621e224003608027c10081b8803a08016750128dc8288,
  0x80550d000838801e08012d114df74801003c2ac006e0800529014f80811e0802e3f000ce4800201eac00046081c139000174800809ec14010e128ba801a80800407015b288062080d2e90001dc80060801d750023d880a0030b280014754f0001cc08001a3009dc8802a08002dd0212648012080645d0005708068087e20f000020806a08000f11366bc80de04d490006c080088312fe2881b008005b3514a28801e04fac4001237c5180038022c2800180802089014318807e02dd2400a6163230008a08038d700ebbc805c0800b3f033bbc801e1807b80016114774004808022b700071480440883b3700001c800c1448d4005a0ffd1800ae08033ad00064c815008006a300280c82ca0800a1300431880e8080da3f0019c882ba399d6c00fa08005d100459080ce036a6400120806193010c308028080139d0040208030080002f080073707b84100080802ea5019b708010231570001e,
  0x53a280001e03940c0060080179b07513c8040da4f0c002a1eab9000180307800008322910000c08103390000f8804e5e108400420e744800a277c7ac024602250805460800fd31ce3948208080078d00ce94809802bb2c001c2f9c6400320802e03002f0080481252d0000406db48003c1000067486330801a05bbd4002e08085d30001e08018a042b0001e08009e3027264801e0800e4b14cc588024103fb0001806bac00030178ce0002a04056c00560d0a20003c0808413005488809a080163900192c805603d6a8006c03f65000640840a590003d880421cca04019a080030100c8b081c003f27001a4081c6690000d8812e0800fa1001bd4804c080c02f00567c815208097cd003050820406711800600936e8000a764364000c08066cd002a9c801e0803e770011a08060028fe00014,
  0x1bf92c00ac01d7e4045e080045500e03882e80800d4f0013b88072b26174005208008db066300804eb75f94002a53e53000120804c4b003384806608007d303b6a08080080028da63760807e0801db301d23c8090080092bc8b5bc805e080c95f000918801a080312d00167c801e3c19b8004c080001f08000291967410008139cd0001c0829431000078800c080074b9b8e60801e76647c000667729800b4080061737e5d0801e08006d93c9fcc804a085820003c080e3d1000b7880340801709001c80803c146598004e056cf400200801f7b000ed4803a042768006e08036b90039f480ca084ae8d000108801e080023901ce3c82d608009850050a0839008000c50800301054cc102c408006790dff98800e204cc4001808017e10b0bc480d6081627d0000c0800804e110002a0803e050032a48058080160905454c8036080010728704080a408b36b1000068800c3c87a00004081fe130001f88026422d5c0006,
  0x808447000748801608481970000b480080800445da812c800c0791440048080073700731c800c0812d250007348004081f03d000e7c8042130c200018080179b005970807806f300003608054350007ec81520244f0001808052ab0005c0807e08001510fa94c8064080052912816c803e033980002a01d69c00120808281000818804c080a231007410803e497c44003602dd58008808b6c8000e06a2c4008a0800a675fc99881504bf598054601a7f4002e08198eb000fc080060809fc100a8848036570528002444d900001205919c00b409bcc4000208011a10052d08004080078d0fd698801808389630000488018cb12e80066080b70d00041481d60451100184080416b001d2880062da92c00320325d800282cf11800180641e8003c08005b3013f20800258dd14001201aa98005a080f35b000f7c8066080035f00b9088006,
  0x17cca0000208a23c0040080a9df00018c80cc11b25400540801acf01137c804208008ad15de78803e0b63b400120800edb02219880160822a890007448048301584007807adcc008424de3c00f6a98918016808000a708001fd1fd809006c0802345000ab0814a080467f001b3c8296083210700037080dc0800257186438801260e37c0174051144002c01b6ec0018122bc40022080128f007e60807a01b0dc00ba080010f0800295032d99001808136ab0005988004080025f01a10080320800a610581448006158770003626358400fa066bd0009c39f678000e0800f250d6edc802e0800f470022808014080151702dd28815008004eb045808818008001a301fcb880102c79780642a41144001e08004630076f8800c0800653020f40804e0342540006463cf8005a048564006001de1400ae107d780006189b1c003c56d594000e,
  0x8006c50020d0806e080122301aa7c80280803be10057e4801e08004a31a2db88068080f871000e6880c4080102517ecb083aa15f8e40054a14d940120080115f0052e4802208000d303a0b0801a080158308f23c801601e090004808177950000c080860b4b3c00ac080010d00d1c480c876dedc007c0819ec5000174810a0801e2b06d24081202fe88000220800ec313776c80aa082b6e50002d8802ed2423c000c0803e090007bc802a04d0a00008080079d013b5080760e1354008c02144c007009272c500003c81403834d401566000002ceab1ac142080007102c7fc800e080263b0c01608060080c18b0020e0801808004a349e0b08054080040f008ca8802e08297e5000dbc8078080114701412480fe0815dd900038081420800b8d0224f48092080057709a0d8825208074c004008116590011048032080045d0049f08022055914000806c854000c08006bb00b26c80487cfab400043e8c8c0096,
  0x805b1f00155c803a6570900020075cd00004039618000e0803e570057d4805a080568900825880420801cf30241fc800408000e906bd2483021a28c80016080067900974480560800c611d87b0802805a3c0001e069c6c004a0807087000fb08100080684d0015908002086102700014c804e15a8b00004caa838005408000535cece0800208013d50015f4802a0366b800100283c80074082cc003a60808a5f007fa4804208000a308005e701b631003008005030a9a7080500841fe7000170803a08001c9076a3481560856c0f000030806208003f505ddcc803c0dd55400b2080013301deb080c081dcb002ca44142c001a08055f300057880660bd44c001008003471f63ec8014345fdc004808002690800985005c6d0022693a80000e3e55ac0006452bd800240bdbf00030080033b01cdb0800c027a88002a08087350064fc80064e54b8007c08000652b6a4080a8,
  0x34c8c00620d2d7000540801a6b002348801c083610003e02ff8c000a0802029000ea0802440de680018027108001e08f8eff0000248038080088310c53480280800f31002094802a0be96800020516dc00760800ae7028ae8808a080011b041f64809e083683b000278811440f2b0036008004c108006a10044f102b60b1504024c042dec001453b0240028084142b00003c8050020a94000c04f3240006080007108000950473f1002201e3e400481486bc0044080d56500014c80343db894006e02a2f0007e081cfbd00058c803c087fdef00008c800a0801c7300d908802008ea38004c0801aab007e30803c2b5f78019a080188f029d44802808004455e6404800c092cac0144080e61500240c8008a3778c004e0816727000118822608525310000b4813408007d300bee483e2080122b000ed0800c0398880038086df7f0000c8804002b8d80032,
  0x3211f0001c0802c6901b8b8800c08058d501308080260878be100005c815602234801ea04bb34002608030a90134d88060058178004808007d348ff5880f00803b5902eb088102085a58d00002c80ac0806b5f00a17cc01e080a4d10001e0800c9fe3280014043d60000a027c84003c0804297037fec807826724c02540f36ac015a541c38001e11313c001a0826053000118809a080021d009dd48126afb408002c08006d9bd80c0800a082f2c007e348b1000981c4300007201a69c003a08000a70b24b8802601df24008408002ef0101d4800a080385f0026408002090803b00001c803c08016db0085dc807208004cd145a60802a67fe9400586fdd4c00e60da870007c080116f03c40880920657dc03a20801a6901a150800608033350004648046098075b000018807e080139f225984805a080006508003a90ef359003e080064d3d3bc48258080cd09005fec8154,
  0x896f1100003881ae1a7d8c0042425b380150c830e800b6080023304bafc815a082043d0000d8801a26a85c003a379d4000244725d8002a08004fd22a5ec8050097595500001480a20801115058b408424081fff7001698800875a6e8005403b8400006024e3c00480800f590140bc801208004a30037008096080366d0084bc8004080d181001524807808017b901221c801e080049d72cde0801a08003b324cb9c80120800ed50efa08808802f1d800080800859005b48800c095630001c01d868006204d9a4001e08010fd020c388036081bb83000e0c8240b1605c001607e0c000120800a632bd9dc80480800427003ef4813e08069c101b7b080020801fbb03490c80ee080194507995082642cbd2803e0080121d021478800a0a43640014b5d23c0012040b68002e0291240036019e00000c07f428001a01a48c006408002094ad0e4800e,
  0x8014e3004530803808000610800277055fa1000a2f8c4400d20800443004e4880200800a7f003328802e08105e300015c80661f9c80006c246948000c080003d08003fd044bb1002c04c5f80018033088000a080127d0017dc80cc1291ec00d82ee77400360801f7500114082ee0800e3b00de3c82be0802335003b28834e024aa4002c0800f1704448c804c080033b010d4c806e05ed8000185e21f0001ea8caf400182dbdd40036080099b00456880060800cf7009094802a0800a750f9f8880460896f590000b480321f06a8005408025cd082a80807610df940002080128f2f97d0801804e5e00054080122300b0f880100ad3280002022114001c6b0de4005c081f2c1000f6480223521a0000e641b9c002a080160f14ef10800a0ce34c00507db7840076083841f00057080546b647800560801bef024eec81240800dcd2fdbf480540a1b78300000c80c2,
  0x803f5900069480a615727800180ab138003601cfbc0020080006b18004c82c809a9bc003c08023a700213c80b60949880018066f68001e08056170005e4802e08000c14c0440801a0801eef017534803a080359900ae488050310528009a081813d000e04812869ff94036a0a092000b0098d4000600815c13000880800a0801ca5014bec800e08026cb0033108010675ff0001208012b905586c800208364e50002c880060800c2f0274ac80646dd6ac00180ebb84001e880c08001a161534002207f0b000aa023c54023e0bb680006808007ed22c99084202d331000286e3d60002a3574740030080e767004764803cb2eb040024066f0c00a808001010603fc807a094a08000a080b3a5000e6480aa035f00017a2e2a3c00300881bc002a080c4d3008938806408019b105b2f080b608004b104750c800a,
  0x803c6b063b1c8050110f9c00060813379000140805a01b47c00be41b9500294080016700f078807a082874b00029c8010080345500762c80180e393400020803fad02ec6080a80800047056d70802a080531d003404816c1441d401e0cb034c00de080358d02df78801e08000fb702a7480305c3a0c0014081143d00259c8042080228506d8a080040801b4713d0b880320a08a400240800281080062b00a43d00d209abe8001210e454009402916c000e080b3f9005ae0801e0922c0b00002c8024a2a68400123763e800962e5c2c000c162b3c000c1c3bec00762069d0002a0801f7b001974824e080570100034081f606d6d40044080c9bf006c64802e02e71000ec08003b300473881a4080b9510013708042080080f005c44823208002d709b53880500813f3f001b68803a080001f08000952d3e95000801bdf40066021db80016080688700ac1480a2080bb910002b88032,
  0x6a8a140018030c8400a2279a2000840981d8009c08004490c0420802c080221b00a838820806352801fa08000df53d58484f8080041b00968c80fa072060000c067218005a08029bf01b3cc800cc32d6c00240800305004ac4800e061c78004c523140005008031ff000820800408001b10845e880320b247400460801025010ff8801803af3800060800eb700e1848024086a7cb00012c800c0808a79008d8480aa080ffef0019b88030019f78002a50bb040052641b20005007d5400006bf3eac005a080006d080011b02620100780800265c9aa90824c0803e63000a8881b45d6db0001eb2a22c008c082c011000074802e080c997001860806c28819800ea25e8dc02060801d4b0b33f8801608009ad00cd44807e4687800018075bd0004408038a7001298801808009490032a88006091046500001480dc081c9010008ac815268039000e2,
  0x800821005578801e080014b080017f02ed25007c0803a1f00aa3482c6274e9802a403c0f000488fe0200014769df800603e4d7800c402cc1000183ac740019a0807b9b0016ac806a08002d705d76880300800823b8bdc8801a08003a916834c807008004d50177b48054027edc000e881380004c089957d0000d88090080559701c488802ca4e2b0003c73d338003c0885e6b000080800c0240c80022119d3c00060800347006198803c4ed1a000500800a8b105d00800a20a71406f20802405005a88801605b8cc001808010c9007d1c80501a3c44007c0ad78401821562900078087f915000020804808059ed00b9f080183d74a00046047e5c006c2a15e4000c080085900b66480300803173002a84800201ad800058028a1000240808c390011e8800e08084f700199c801e3129d0001e29df14005808002dd01110c8018,
  0x80d811000344801008023bf0024fc801805286c006c0800fef2642c4801ec31b30007a9e5ab4009c080040f03aa6c8010d0ed5c00121443c0000c080a1350099d8804ecd72a400425b12c800242aa2c0004409ee28002a08006070db26c8012080ce210007c0802859a2700012080366b000f3c8054080135703c17480960800047269fb8803008015bb045108801402b150005808004bd009240804e08018130ee26c801e0800115b1dbd8802c080080565bdb0804808000350800161103781015c080235300a7c883b817dfa801980889b130001088056053fb4008802802c00a8087e7810000fc8044080062315ec6c815c74bffc00dc030ef4000e08006f71a9b58800c046b5000aea35b8c0070081ce190003fc801e5d16c8002c0801ce105c42080280810a7500063080085c824000160267e40018320574003223ae000006085acb90001e4807e,
  0x1b2e8000e08005997591c4800a0800c8901438880aa5c26f401a4080dea100023c82aa02c268000208010c1001a5c802eb08158004208000e90399b4809e0c8648001c12d4a00036424e6c004e02317800020ee7d40030069a94002a08002bd126fe08046090fcc001808002a1b6127c804a1e025000e80800b9302730082ae47b1fc009001f184011808021dd03261c80244de7340018082253b0000cc805408006850f6c24803e0ab0b8007695b86c0002080132d0f2198800408000e308001190672c1000801fe100046026c4c0026080015b095c688034080881f0001b0814c083b9ad0000b8802e08000e90338c4802608037a3001d90802408001b11b345885dc0e98f002583ea880003008173c900092080344b79c80008080f9b90003c8800a080026501bcb4802a82c2c0000808b48b300007080300235f0001c08043c701057880c2,
  0x163ce40016080f1ed0013f8806c0800611002760802609c3f4000408480f1000054801a08743e900012880106464b8001812862800680800233008a88808812be08002c0800a7b02695080820528e4016805d54c001a0802947000b48801e0a124c007e45d75000b80806439001020823a0abfe4010a080085900951880ee08002e7081bc4818608069df01479081fa080341b000af480160815cd7000e108008080004f15bb4080100800083032520801a08289d50002bc805a062138001c095b8000500801cb70a29a0800a0240e4000208005f30abc9880120651a40054030d9c001008000a708001370e9335003e08007610029e0804808000e908001c90c1f31007008029e9009ed0803c08943750000d880321b1c24002408039790538cc80b4080025102fecc800a0801b9d006f90802c080051b0bdb488054080ca75000130810e0ce1ec02260198180128080136d00332880581427e80048,
  0x800397021c38801e0800fd1003c44802a08086d7000268807211686c000c0800e75107e6c800c25739c002a0800e9b0fd1c0803c0df73803300800e17050078842642cbd4000a17c178000c08001991f23f0803808085b7000500800c0853ef9000088805a155d3400466340c8000208002810b164480062d30e8001c04a3a0009c0800f95003fd8802c08009fd0082d080ac080b82d00016880540800d851615508030080040985db5080848420e8005608031430088cc814e08010af0b84a0806c080085f005ad8802408003970cde0080141c2a5801600801ef70037c880fc041ca0002a08006cd01c1dc803808a9d8900008c805204b288006e08036ad000c2c80a008000c701b3fc8038080095f5769748018063b9c002acfde980054080008b1448008180020f0002641ec808018601bca4015c08057a100d4ec80640801e710014f480241cff7400060800907042af8801a,
  0x1d94540024096254b00000c8024082695f00024c802608379cd0001108016080078b006bdc806008005f303bde4800c080127d0016a48042080007f08000e501c7890018cca1e8004e080e753003cb480480800c07298194800815ca3400183f443c00280800dc901e3b48054089bbc0048080006b02a0e4803208000d30d84a0806602d9d4002a1d81800190100000b94ef60804408001152efc78803a12366c000808003f502b25c8040081683b000ad4801208025f9013830800c1378f800980814243000968872a08000e3080015103d765011a0800125080017b026161005003a0c0002ad25584001c12404400120828d65000cf0801a080030101c16c80308126b4004e080faab003020805e59307c0090084d5db0000548006080184908f3e8801208001370800493023c7d000208017b90eef3080be0809f5300036c807e049ae8000e040f54004208008a516ce988004084690006211de140012081c80b0000c88048,
  0x8bcb9f00002480140917cd700002c804c081c83700042c800e022ca8019209336f10000148012080062f0054808054ae7df800f05190f801c80801d690155a8802225e21c04e8131344000a07e240002a08303e9000474801e6ce2b0001e11808c0002080b82b00a1b08034080006d0800089080ce9001a08028ed000b2c803a08008a50766e080d40800af300fed880344c2d500030080007104f830806c08f0dc3000018800c08000838b560080900801d630d4ca0801808019db10e150803812de4000721e4274000c50341c001608112a9003eb8808a080474b000474803225c420000a080d70b00308480508e2844001c690fcc0096441a080020348848006c0a3e361000010802e080b08d00081c805408000fb02cf6481880bf7ac004869b9740024053e04008e05935802240950f9100002084b0080a64b000340804808005931b5170800408361ed0006a8804e,
  0x811cb3000544801e02d940006c162238002e143274001a081667b000158800608021730085ac853a08697b5000178800a080024b614eec805697aca800a60800185046a648066b0c400011608000a73159d4815c081aee700127c800a0d6f980002080028d012ebc80e80b5164000602a2e8005a0807ebb00aca48006080c2a7003378812625c35c000e08001cf014e0080640802fd1000d68800208000350eed3c80720805b2b000a30803408000f108002b30bcb39002010ef98000c08167350007708004099419d000018807207f85402f0a56f14025655f1e8004401a950001c08148a9000198833653d144003e0813873001ed0812a083a0a5000384805c08000a312772c80120801549078dc0800a0590c40018098d9c000e0963ce500002080060808eab00022c807809b2f40024080933b0006048004080e1cb000f54804e030a68015625fe84000e0696500046,
  0x65288006c0804b4900164080240805f3b002e88802808001250230e880c80aeb8e70000088070080017f00b928802601c58c00347a7dbc022a0e243000be08109c90000fc80960803b230006d880180800e95016818810a53ed7400c4080079f01926c822e084a6ad000060812e0d474c000401e84c010a21b678004801eb98003a026d54003004dfc4001a080405d003e50802408396a30001b88052096acb3000024803c08174c5001134807a2395b80036019d8c000619fd000004080189b022b48802c080684b001e2080640842ef30000a883d2733a340242173c3000545af1d8008a14710c0090036c44000a0800d3f010bc080ae16c6a40066058728012002fbc800020800f6b0a1b948052033a50001a4ad68c001e2ab3c00016bb77540126080325907075880920801ec700ff8c8046094818000e,
  0x8016250052f880aa0801fe7002954803a035640003e52a6fc00120800119043be0803608095e90007548042080271700397082862c9eec001408032cb00425c82d087322c028608004eb00a9b080205fd710000a093409500002480062d045000f608001b1700cd480620800f470209c0810c0803c4306862880200348f8004c0805045012330805013b25000160800049080011b1caa85003e03c628001209efd85000014804061c44c001808007b5018624803e08001331b0238827a08002230471cc816208010a5018f00811a08000c708002cf01665d001e0d86300062d08f74001e08000b3071170800c0801445006f68807c080020b031680803201bd4c01680800209080051b00b97500b208001c108002ab00ea79020a4e94ec006cd08ad400f810886c00280826a400200887a030000c4803c1268fc00dc0802ce90afbb480800458440012080dc8500071880420805e7501541c801008003370800419008a0d0176,
  0x804739000340810e21a24c00a6080b14d001d8881104b2018053203336c007a0800a9f022ee0801008285290003c080a805a1b0002a0809953000e4c8032080151100f39880480a44b80012094d80f000014801608806f900013880200804273000778804008026ad0006a880020807ed30001f48112080077307d670801a08dd240016080125f008a90801e08001cd14e7648026080093501ede88076080e12900060c800c119acc000233e300004e1ed55c003c28d8cc001802bec40024080d37b0081ec809408655d300006c8032154bc80016037adc0066097cb00264132eb8053c08022e5003df0801214653c003404ff44000608011fb02ee78803c0800b1b31b5a08050276a0000040730080194080035905bb708028080122b195480801e06102c000c042b94001e08000591c935080020769b40012029428003a08021af0031bc8066,
  0x8003c70243ec805a051a900030219290001808ede0002407c2080010080175d000c4880740801d95003d90801c095bfb900001880360263c40006029b20003e0c0e2c004622dc88023c08059750010a0800c08010fd0014688060086e0cf0001b881d408a510f000020840614c67c00140802e1f0010ac805208000fb08001b7013129004a01ad1c004608000890e320880180801c27014778800cda4c600032080005308006a302c115000432cff40078221ed4001408001bb01f444807e716f60009a08000a70762e4802cdac224001e052d68007c080003b441720801e01b9fc00060803dbb00763880cc02028000d20806dc1000a2c8060029c040140082141f000494802435c69c000a08002b32a44408014080374f0091b8800408000890f75f0800201ef8c0054be66cc0006080048b0355e88078351d58001e080004708000ad072ac5003403f2940002,
  0x801d4b0008f0801201adc4034c08012cd158cdc800e0801bd90038d8802e0809cbf00429c8030082b15300006c815c08001b1013ac480020802abb00ede080ac3b3f8800ae080060d009a14849217c1d8007a080044904225c800c368e0c00063bfcf000100841651000210800808027b3008240800a080164f00324c805c087fca900002c801e0805c3901a1e8807c08000bf01a4c0814c08000df026b88819e080c34f000efc8060119c0c00120808465003f5880240806ae70103c0800a080008b01e51c80240c1e6c005a3e4630000c08001f707e048808c080008b1acb00800a3becd4006e945ad003e871094000260849f8700008c80a00816f130000b4803c08000df0e18ac80aa5d11c8000c041950000a0800107080013d016435005c080127900affc80280805827003a7480540c48cc0216080003d08003cb0710a1022866e3d0000608010f30075e480c20800de503af008012051424000c08150e900169c8150,
  0x80254300144080320800737324f8c801c100bfc001a080133701b13080ba0899b40054080553d00cf4c804c02ac6c001480b24c002805db64007803488401b21583f000ca05c01c00500800665002774804e0894ec5000020804c080009708005770188b9001e0824bc9000ad480269b6f00003c08020a10006c8802a272a4c007c02e0d40278303784000a0801ba707a328841c08000473d4600806008004a30154c08034080068500e538801408019b103ed50800c08012fd002d38804c08007370800971002401003206635c000a99dbd80006080051500c324801e598ec000541f4ad8000c08000df018d8080d4080003504dc08806c0800199055000800a0800c11004e0c805a0800599002b98803c0800d031a8740800c0a8b28000c086dfbd0000308038080017500cb2080403499e00008233090002808153fd000240809c33f82800180800f25025d88801202b5fc0002,
  0x8007e11da52081d40306880138033bd80034076aa00152021dac00a0080005308000c53cb245001e75fc00004e0800b110014dc8026080137b0283d8806a080031307d364800e0801b3700537880340800ab50065408014cd9df80022080247f04f49480a423938c0018131354004c0801f5100086485b40800c83001e948066080041b087d70807208068ff01b604801cc715d4003c0c1c440012080a0f1000e8880e4bb94d0000e04e95c005a08c2d950000408052412d7c006009ef3400360713d0001808006fd0a374080066c707400920801a87003890800c080463900ee5880a62191ec000661dca0003801c9d0001c4d24b8000c083cb0b0001e0807251dc74001a2d07a801d8080079f01327880bac81d14041a0511b0002c69cfc8000a9b08bc0042080bf7b006600800c01c728003e08617c0016,
  0x80ed65001c208090340c80005008008f902d4a080880800565008f708068080013d18a40080048129b8002a08001cd01fbe4805c08254b1000184802ec15a5000c84faf0000d808002bd014290813e0801ba7000e84837008026c900123c801e080432700f04880246b03d000428a5334008608169f100182080480803a030055f0805e554d9c00ba3b15a000e607aa9402260800301006888808a0803fd30047dc802a0801d7b005be0806808020ed008d7080120813ac00303eb624002a083f4f9000058801c0800829046140802c2a1bb800360644440034a1958c002a080019908003f1013141001216dc9401bc04e0540092785780000a7797b400300423b4001a0800a93002c4880361f7b540052080183b06169880e0081e2d10003b8814e0804bb300249c816e086e5b1000150801808007ed4beee080320926c8f00002c802a0775d8002a282794005a,
  0x80de3b0007a880820804b31000c6c80c20825c39000b508024080081502532884d8100003d2b3068835c05bd60000408000c70800445011ec9004a063cbc0024c21cdc00c608003590100d0801c0805b2502bae8804a0290bc002424d844003608ed7f900001080400cc0f000600821d5b00009080122d6564004408072670007e4803a0800b150239d0801808000c11b0de0802a08095ad00b7b4803608012230070e0804a0f62bc007007f614000e0800d5500bfb080400800685136590807402e268000a24726c003208005c90793d0800c5b0fb8003408003772dc4b080260949e4000410685400900800dbd0081cc8140493d1406a819cffc01ea263b9800080409e80022080033501218c80120800f5b002be0800208bc69b0000448018080094300df3c800a0c0258000667476c004a36408800700801697000ac880080853480022081052f000dec8012,
  0x8000c10c2280807a6b6c8c00820800047033d388096080043f005c1c8062019a080004080250709ad7080421bed0c010a0805ba3001be882f20800da339c444800208004fd005230800c080085f1763d88012080497300508c80a221b630001cd69278003c1249e00054080149f19249880360569ac00d80a02b4008c08a364000608007b5d45198800c17d460001096b94000e0150800029a18143c0006083e815000040804007554000c00800d850021c08032080102b0366648034080018d06420c810e081af69000a3883682e4a58002e821acc002c08004bd916e5c8036665e58009608a94ef0000c4802e080022308002870515a1001e0800e35001d94806030f534001408000e555a8ac804618a47000120801675008cc4803e085e4b9000050802808018a708124080360801c8b00bebc80542c145c0020080169f000a3c807c18da4c008008018d9006314804e,
  0x8199f9000be8802602837c002a080069d0a0cd8802e18e21400620bad480010080296f09c078800608001c1246c24801e0806d2b0029408026080188500128c80700800a1300c42c83681b0eec00060802345042f888024080854b000b30803c08063d9020998802e2d74f400140dae1c000408007550031a480d270ea38021c080569b00039082cc01eb68008a080fdeb00013c80a00833b1d00006c802cd4e27c001e08009ad00793080820809f3700243c8030174e040012184b480020080f0d30011f88072080574d00083c805402b8740006663b5000361c0a6c0040920c4c000c080d6ed0002348012080092303d758804491c30002700800f0d01a660803a5d792c000c03cdbc01aa08017272126408068029e70018a08015f702028c81e208003371a1508800c063c800070136f2000080802d610096b080060c4b34002e080115f0079388054,
  0x2a37000060ca474009c08004d500367481ae080000d11c3d08138080534702d66080380490d0001810000a71a76408030080045502ed608058473eb0004a2d5a7c01503509ec0006080cd3f00487084b4b7e928000c08002830fa7d080540800685024cd88080542398000a0670a400020ad5f000a08663d0004a080090529bcf4800608013f911af1080220800455003e7c801e080010f73dfd080c008223bd0002d0800208000610966c480580800a573902c48018080011908006c5019c1502700800b892558f4805c080006d080008b1f3895005a08034c902242080300807895002a40802e0ece5c001ad598f0000c08002770137088058bcd2e80026030184014e080018d0800191029101004808001e71119f0811c86ddb80016080151100486c802c09e2cc000410000293ea264c48e23ca50000608054550118b480a201b2c0004609ed6c00300800053080039704c375000228ff300034,
  0x828d800020c142c0088963e9403e614ace800c00801e7101943881f8b59408024a080649f004e84806c051d4400380800f47016264804ec1ac2000300801d690161c0801202ce4c0004080041b00ce6480140800ce5001abc802808069c1001dac803e275c20003059774000160a301400260808b0d004c88808207f68c0012114720002a080188f12e82c807e08004491bf27080420850740018075c8400a208018d10109c880ea0805dad0005c481f208000f108000fb02b6e100ce1000dc00ca08010af036c9083c00802a2f000690820a044d9c00062275b000200802669020f30801208025e1000904801e4e0310000c08007eb0078c8801814789800222d291c002a08299170000f080680fda00001c04dbf800320807e470014a480420db8200016080070902b23c800e284638002e0800e9b1d6f648002081e45d0016488024,
  0x2fbb6c0002080048b007a8080760920dc00182d1b54005cb83424004608005ab00702080cc080d04f000d3882364faf84009608009f7024910804001a7f0007e2a621c00260b1ef53000008806c08002dd00a4b0809008018770013d0801818000290f710080600800977145540802803b4300114080204d0041288246083d3b70001d4810a05cab800526ca3a400440845c0100023c808e0df3e000bc083d86100005880f408000e501e1808200080606b00b380810202c8f40010396dbc000c0807fc9000a14800c0801697001c8c802a98f718006e48e03c00e40801c8d00712c803a259a4001160804b1f00103c8144444c8c00060800bcb010f00804c0816f930016688062087529f000044801608102bf0003a8804e342804004e20f1c00048ae429000c63264b400327259c0004808060f50006d0803a038b44001808001072bdfdc8012,
  0x803b59000470806a080000b46143c81b2080014b01a5888004052b30000208035c300097480ae153c7000eea23e7c010a080849100170080f02058200160120a20020a080181d027744807a081e1ab000688803604701400d64b2640016e08006c51450bc802a9051f0002006191000120802f81000604801c0804bbf001fd4803c02220c001e5688c00014076888000c080064d00fc80801e13a9d400ac2128bc003c761bec0026444e1800643139e0002608139d50004b4802a0804771047a40828808025bd000a90810659516401d00361e4003a492330010a08008cb5c0aa480d20800647077e888042080ec6f00016c805a4ccea0005e98a1ec007a080009705681081cc080019908002a10226c90026080015b02608c800688970000122ac5fc00d008016cf002f94806c08075a1000a5c803c067f440084080044f00d9448030,
  0x82c7df0004b4800a0800ef90092e8803e08aeec01080993e4700001c80fcd7b39c026408fb59700004c80ca9602880072080015100e82c8068029a74010c080880300029480c80806c9701627481bc08042050409dc813208007c30e1eb08004b3ec38008c0800397007bd0801c080002b08000717274e9002607a1ac0016d8dd40003008001b704f1a0803054ed00004808014bd008bb080141bc358001608006cd01f164802a09eeb99000018800e081735700064c807008132e90006cc805c0b81f9b000004803c0800eed00110c812a0a0de80104080243d0166c080d608e9bc028e080009504e61880d4088bd2300005080b208019b5025704823c1d527c0034081a2f3000a5c801a0800655b8d6c881187f7e68000c08000b5080022309fc9100483c198000321a431c008a080002908003df0e4459000408005a7dab20080140ad9a9f0000088046080443f00ea848008080092f5814a4811a080065b0129c8800408004cf91dd008038,
  0x800c5f011a54810230b8980032ad522c004c0802ab900084c806e946c7000360800c6d00e2ac8058ac920c00fe080047f04b8d880d8cdf348009431b540010a2763f4000a0fb0e80018a82868009602310c00320802acd012088804c08135fd0000c0801808007730084f0816a06d8bc01800800c770fc61c81e608003131fced081301faeb000120803bd103dc2c8026099ca000160a7c9400080800dc704211c808208001e700a3208030080006b08001b13d9201002c0b6f38005208016d30d425c822408013930ba08c8174080221b04ba0c805e080089b89b8a8802a0807225000294806608003df12b0e8803201b1e4000c0a5b9c0010080009525236c80840863fe50000cc80b602d688004e08003a102b634803a08007db00e35880360811abb000984801a25848800ac080234500f4e0801ea8c804007e06c9d8004208010af0021248036080169300211880fe,
  0x5651b4005408160b1000224800c05afdc021a081f14100009080740800ae500492881860802405022b94801c14b0bc006c53550c000c6ce49c009c2d609c053408001370388ec806208013490118d0800c08002e709d288809a061adc0026472e3800060801f390205dc802e080006b20bb3080385aab4000289b5b9000720803ec301053c8038080042700364c805e7988a0004216dd0c003605fd900018080009708000f125494100c20800065024ac4800615a5b0001050c7f0000e08108df00427480a2080029300dbb0804e080064100683c8006a30f58010208b75d500004c80c697c3180036080370700994c809c089964d00008c82440800377008a0c8030172c8c006e08038e3013c30805e08012df0a2ce480c8069ff4025028ec0c003c0816361000234804e0941d0017c259cb800300921d5f000028804609ebec004e071f100042,
  0xc975c1000004802a1000017080006b1c8e79010c0805c3900030080140b4c05d000008802a0411a4003c08012b505684c823408009a32728f481a20808477008820833c08001190679f8805c0802b6d09a3108012080143b06796c803634126000b808064210002708024080eb070002e8804a047f24007c100026901c86c801e08000712e9f20805c0593d800180801a870059988078835228002a08bfd1d00008c80520fae90000609704400064b62280012037c2c001a48716000b80267900020265b7001360801e3d07424482720832d130000a080d00803e0f010140804805ea1000481eb7600008933af0001208005e70a366c821c080095f0554d481f00801ef7001b5480244c269c005a060e28006c0802ce101c800800208008410af1a480dc0362f400300801db300f144801a148f9000180805c7d010880804c31888800f8081568b0003f880100806593001ed8801a,
  0xa208bc01569ef1e003be4065e40030878c640080136d6c0036080a65d0061d8800c02290000d608140f300027c8096b45bc800380803577063068802e913fd400140281a40022080038f009db08018026c40002008008bd0a2580804e18e0e400ca0800823198b108008080831b0002c0801668e85400480ed4d402bac09ef0007602af3c00d80804159008e2c84a430761400d8080007f762c3c805c9b0a8c000a080018505d390800208268ab0000f4804c0800ac1014b748092080b7f50004308012037024004c039bf400380e0d7c0018080121f06aa748070080ac2700cf6c8002a3b850000c0e4bc80042080048b02f5e4800c0ac4b4003a080019113c428801e7adfb400486fcef40044525404001e7ea1f8003c0ce180000a3c3b4c005402766c00080801cf90a56ec8024,
  0x80c71b000a3c808a080082301a8288010080059900cd0880180931b790000188002080033533f374800408002691fa0dc801a080026b01911880d6c5b9d4003c030a2c0012080050903f690807408028f7020d6880ea0e3f5400340805ed900603c801e08acf8d00003080141b986800281d365800381281f800160c569401705f521c06a2080317f0086a88034267a5000200801ce11c8010801ca9e8b8003e02ac640016056910000e085381f00013c800c01d18c005e0804d4102778080680800d1f00337080fc46f708000a4883ac006808024c5006a648028be11b4001e080164f000fd88018082a2a50001988072432d740078080019901922480aa896e700006080f859000314800a08030550054f08168080006104f500802c080977f006fc883a80283a800221bdecc0042080f697000bd0801a03a30c00100be35c000e08417a70000e0808a,
  0x56d1c8002a08033d3003f9c80141be0140010899454001408036ad00058480062e124800227f0614009808000b5028a3c8022b3ab10004a080591b0021ec817e59ed4000b6886c6c002a0800dcd541c0080044e1ae8000e080118349d2f4801c175e6c01c20800ac11db320860e08045e3014a148004080134302139c80140800cb903e8f4806408003b900b184801e08000b3337d108032031ffc005e0bb7d000060810f03000114800608000c108000f11082b9002608222c000c0802af100409c801c0cb2d40038080287500325c80b418dc1c00062760c800520801f9102301c806e39f9c8008e09378c0054085986f000054801408051cb02895481129b3f2800f2a19ca400640801f5101a7b480a408003a112b35c848a01ba80018814149000660800463052f34804005bd04003e0800acf002828805a0802a5f01403c801c0800751001fbc8020,
  0x801ddb04c7d080b008007eb0098b080101953f0001207098c00c00803cdf000a7480ba0800b5d73a5c880449070f0004808170350006e0814808030370844b080320802ae300833c806a080009575f408810e50e044006c08024b502aec4800208ad321000020801808006f703f53082fab5886c00960c733001b00800b2383597080123c07e40034209b8c00200800a57da0a7c803a0876f0f00003080981e7480006a0807a6901809c800e26a9500022080d31500132c8024020b7400780802e3f0095ac80e01e8c44000c0801ab900e7a4800a080230300fbb8804e86ebb4008c32f14400c40801393004af481d60805b97004b40801008000830221a0811c7b6c3804f00800e9b02764880241257c0012605499c000208079c9015130801216b01c00a2080157f22b758803468652000140467c80024080ad05004bb080480800d8b003520802808000e3080025901b7b1003c,
  0x4b0c400be080281b00d5d88026026da4013608016eb0010e0811604b9ac035e073b180012080195102316c807a083bc330000a0801e080008b020b0c8094080020b2d83c4801a0803623007d98800a08004bd0380c480ae2eef18005c06c020002805ae100068080527300094081fe08136f10004f4808808001010218f4807a01bf40012a0ac4f40014337ad4003c01b79c00b408004ff008a5c805a08fc1eb00005080ca0800dc9007f2c802401977c00780bf5bc000e08020e708f528800a3ba78c001e0802a83000858801e084f3c00c008199a500048c80da03390800a2080736100084480f6080046911c0d881126544d401b80800107080033d048d4d034e0806641010888803c08063710025d08046080015d04a40c800e0d5f0800045caf00005aad487c00140800745009df4803439a224003c851f4c000c2c56a400600800bb700b0dc80ae,
  0x560ef8005408007d3540a8080421fd52c004a12eed800ac080ae23005370801e1676dc0044080049d007034801608000b5080017b2d8161001e08003a90050648020158d2c00460af87803d47352b000dea8bc2400b445025c001008002592b8d74800c080bd17000d7480060458e80020be007800640800151214800802c03d048003c08040210466108010080094900cd5080300804511012b70802008020c50208f08198023e40001608ee73b00003c806208051d300043081d2170934001e0801feb0024f080cc112938001e080052f08ba34802c16c3c400fa08013d900459080420e3b140144050f3401bea03c8800341258e000f8080246b005f908066743024001c01c92c000c2e13dc001e038748008c080060d00d700804e098001700001c804208aa1fb0000208046080159b0017c48008080047f0f8b3480764200180002,
  0x149a9c002a0a7d600056d4a8740034080006b080025102bc15001413ff2400168e3548000c0800b233421208068090bd07000010807808046df007ca0807236cab400e84918ec021c0ba45c0026080253d000868801e07b094006402d8c404160802ccb0308a880d80804c73021d58804202a3dc00282579340012080072700945080180806727008a60803012a5c000901042e000d201c2e4004e0801c7304122080980263500060027bf000160cba3c006e0822c8002408008e9119b60803c060a58015a080042500fc0c8006083e60b0000788104065ae000ca063a14006603ac80006e625604012c46b10c012a05e75800f2025b8c01e450f43c01a608000112e7c00806c4333d8002a08001a3009d6c8022877410000e0f5e04002a019d20005808007133e8a108024,
  0x21b58000627dd4c000e08009ef0201508156ba09ac003a080161b0015f0806c04e4f800361a09340012080006708004eb027379004e08f9bd500003c80620e45d800f40804789003d20827806253001662c562c00020801e710035e0802408023530010b8801e03424c00900802ff901a6a4800a04f06800b01a1d78004e0359d4002808083a7009f0c80720803191000738817a08086c500396c80f0bf985c00ea06cb700078080068546f4a080420818f9d0000b481160800065057cd08018093734d000040815a076a9401c80cd23c00ae02f0a000140505e8006a0344dc0014046cb400300bb26e100000480307263d4001e085480003c1933b800280e0f88002c0bb0a000940a366800e610001390f9c14833c01fa2c00fa0800dab002d0080da0800ae71aee5c80780330140006080034753e790802e,
  0x800d2d4a0e2c80960800b5d003db0803805f440007e08017cb0db85c80ba025d50015c08010f101e188806a01adb400140803413024cbc80b4021ed4018406882c01c208037f707bbb8820a1acd3c0240080109d0deef4803e03fa7800120800d0f01ff54801c08008270043ec8038304bdc00360bb960002e42bed400180c43bc002c02260c000c2f0b1c003008012b501c5c480be080008b042588801408feccf000020803a08002cf4cebf480200341440142c5f3b800380800f3100c2388016024f6c008c0803c1100fb44806a01d16001e2081e94d00033484ce080002b3fdcc08142080160716c404803245a418005ad5740c002802ceec002a080d7270054008036062ea400380806be10006648004608c1c003608003e508006ad004ad1001e03e00400380800b6f0fd7748016aa7dc80086081f72d0002b4800a82ab080030,
  0x8003cb5419f48030145f3c00be0e02e000da08087c700f40c83160802a9700174080061d760c006858a324002a0803e650136f08070080016f0706508060c80c7000540534d8000c7d3a3000920a29f4003a080ee4f00634880200800373004538805e153444013208000a708001990cc2b9003e06473c003c0802029014d7c8010cf4c8c0002080098f0019a08156088b4e9000044803a080a3a9005a00803c08082070115f8801206e37c005c084b6bf0002bc80b2080085d00c22880180800c2f00b028807aa7edcc005808117f70002048272081eb29000170827a08009f500f354801208023f9005a7880a804d1780090080364d0375488006080358d0321fc8020080f4ed0045c48034709ee40066023da8006c0815145000db0807e054a8c006e0807d75008a8880160800ffb002bd480020f072800ee0800e2701d39480a4256b04002415a2ac0046080069d080089b002fd1002a,
  0x2712b000341ebd7800240804d27000d20805a0cb5d401c415709401980801273000d0c800c0210c400060808861012ef08024082c23f00006880dca0b870020c04ade802700b1548029a080e1d1000b0c800a317cd0000290d7ec00280b4ec4000245ee88001c1a2980003613abd400121b9e700006080028d02dbac801a0803ee70065b0803a1957d4000608000a704389080060819def0005048062064120004c328c080078080183b04f0f8800e080269f000dcc80b208006470ae85880c00800347498df880bc0804e4f00bea0804e278c440016799758026408051790003f08074b3ab1803ba0901bc900005c80580800f67002e2c801401d3bc001608005cb00a0b080846b04480024080438b01c7a08008080040901cc708018167ae0004608002511ff3d480ec2590ac006a0803071001d28801a08017770009c480fc,
  0x2f334000c04cfbc013208068d701626080b4080008b081a38873a86d404000a08002cf0287d0802a080028d058794803e0c8ce000540b7b4800361e20cc0006081c87100008080283f1350001edadd14000e04a66800120805c510164cc8018a1be440022080443f0126c080562296ac0028080040700411c80cca269fc00200821ee100134c8040518b4400da08219f100032880a008007db00ae48803008008f503bbc8826c390bc0002a0801bc5019e3480640e814c00429e92e003bc081ff0d000e98803c7f46b0000a08021d7001f8c80080800e0900a9f4806c08038e3006194800408007d329f94c80f61aa54000140805aa1001658802a274bbc00580800017143ebc80c6089b4a9000048801e01c9d4001e0a3f50000617a30c00360c2e08001408004c7005890802a0feca400de080092bb55aa080d8080e4530003d08090,
  0x8010034a04a080ac0800de500241880b60f24940156080157f0f6a3080064507f4008a08007db51a190806a0a5261100000c8024080134517541c802a0806109004b60800c0813fed000378800e0a68a40004148104004408002c5d2cdb4800408775c00545824bc001804236c00600803f7d00e09480480800191099f0c808c097414012c91b69400e802949c00980807bb300fc6481c633cbd000ce0c158c039c0b95c5f000004812c7aa0740070861a8c0008a7c4f40010080191b021a74808a08545ff00006080060472a40032031490001659946c000818457c000a1b20a000026bd94c00ac6784bc00c808007f700efe4801609fd68009208003a10098e480041624ec0006080011b7a1570806e28558c00120800dd304fd50802a437aec001c0816b7d002e5c80380805e2700029c80100800fef23f6f4800c,
  0x800805099ecc80ba01e84800280800313d988e8802029e9b8008808ac6330000188018080049d01a3b880ec080006708001af1be5a1001e1068d400e2080c8ed0017a080060800527005154805c080107900afc480301eb824014e080850d000660803609b4b3700000c800e6ee46800700dc4280162080101f002fdc807a08001bb07f3008012080b8cd0086548042d228b8004e08eae5300005c80580804043003ffc8192158c58025e513ce4006808002590be81c80ac09bea400b007cccc002a037f3000de080280d034f64800a080022d080028700a9810054080027701d328816e080010103485481140800a7fc1f14c804e04a7a8000208bd733000064805a09cb800090027da000280837f0004403d7180028080467f006678800202189c004c08018710052bc8002080430701ccd8807823279800c00c1b98033c076df0019036b9d001be0755d4005a,
  0x8193fd001070804c0802db30051d8801a198ebc0046080048109b988802616fc8403c4080e6ef00018c80a80aab2c00ea08003f505cd60811605469401f0080022d007bcc81aa08183bb000d80806c08001a308001c1011e0900980804c070027f880060da854001e102a7000280488a00008260870003c08002ef32a4a880700afc08000e1f465c003c080026911269c806015ee4c00182d77bc00400b10540042080aa59002310820408001510f511881c20403bc005c080016700d2d4820e0802e5b002730803e08c2639000014803a108ea001ce080004905033481ec01e2040002c112480028080145901b9a88014080036d1befb080240818e7d000118805208012b900ba2480081b24ac004e0803d6f0003b8809008345800d8083ff1d0001d880660506cc00580800a9f08a7ec800608000490fe640806202c3ec00be25908001f20c68f401d0,
  0x800029080011b0a008d0012080ee8100010880240800c6d0016208012141c9c000608065c5001170802a08ed0bf00003c80c0b889fc00c008003b303639c803801bb0c000405aa44001e0801a230381d8800e02c2dc002a080340f000d48805205b16400420ae5700024be0ff8002408001cd2e7340803608016a90009fc801a33b8a0001e0807ea7006be48048082a79900013480c0081a11f0000ac80040801993004dc4803608000611100a0803c080032b01a4d8801e8aeba4002a080095f009978802c0c8a8000540e1808026e13bbac01d62e655002582dbe60001008005cb0e1780807a081e36d000bbc8198080457700076c8046035250002c0801d7d1204d8801c0800dc7005f40802a05775c004208000f10205f8801e08021a1043224804e080017b079d7080200801025001630805808029e900fa20807a0800e9b01f84c80400802d61001704807e0800fa303fb10800e0800fa701abb48072,
  0x8a5c7f0000288142080146b0a6ecc818203658000826ea144000e0813405000ce080280800c898a44d0800c08000b301a6b8804409f5af7000010807e43b4640048baf1e40028080090703645c82fca44c4c00ae077e40003ccd13c8004c46c83000080803bad067f60806c080159b2475e8800437c2c00018634fb0003c08009050bd1f8815e080022d0157c4804608000a705121080c819e940006006dc0000a83cd21002b80820f4d0002c080161ffeb4005008009eb015194802808011450daebc801208000ad171c0080361c3254002a027840000e84ee1c00043315fc0062056a68005a08141b90000dc809405b88404fa025c28013e08005db092b948004080d597000864809279b3a00012c2dfd4005e313e00003e0803941000454801c08032590256bc804e4393b0008a037fd4001824a8e40030,
  0x88c21900011080043c6d9800180801e8f04e798800201ba34006424d8b400f82f414c004e1a46e0005a0807e730037b48022a9d118009608085ff0034d48356080041b0441d081cc080008908000952c6719000c0767a0001e08f930b00003c80145fc74c000c080102100381480c00255dc0010080004305184c817c08033f100058c804e08317000400800a81066570807e080199901f5e4801a08007610134808018080cf4d008ef0806abfe8cc0036096219f000030804241e88400e60873fc90000408018083a24f000290809c08000e30489f8805a2511940154041c4c001a04b848008e08009ad07f55481560800f5b50f400804a0b97d51000004823e0801345002790807a0800d2d625d3c80180804a4100043c801001a634001408228650001fc8022032940001808569bf00003080240807f15001de8803e4ec5b400a0080c8570023dc80da0802d49000e18812408014cb046b908104,
  0x805bb100b404805a07d49802d6087f5c00fc085884900008c802a02fc50001c14e7b8000c08053630025208014080050b054fc8804626859c0006078c600048031470008c06ae28009a080b2a9007b3c806208089fb00020080460800b57001f5c804e08110690048a88014033310007c03e298018c0823225000d208072080ecd70020648042402f18003008003df00e778800e081365b000f5c80c00cff1400d8a43314010608005932f4d8085a60204fc002033b47c00181ec64c0040080457d008acc800c1aedac003201a248000c054cd0002408006fb0065088040081d3cf000df880fc0805b0f0284d0805a0d69bc00380ecedc000c8bd35c0196084a24b00004880c008001c102aeb880260810fd9000cd480ea87bbb8000c1882d0003c26cb7800180806ae100062880784dab78000c3f1f600018,
  0xb0fa8c003a08000178fef80801e08004ff0107ac803208009495637e080640802ce1060d38804408099fb0004d08070080091d01b7b08080087cc19000130805456a4e8008a028fb4001c08078d90030e4800c080493700146480300803cc70006b480061d1a98006c068fa0007808001250a107080960800a13341e5c81e008028610062c48402080247905058081f8080388f00141080140802881004918803008006a1003ea88036065b64001008034f101a4b480120800b1b02ce38806e081951300014c8018d6ddac0006087c4000040806371024348802008116b9000ab88010080a17d00043880b608c91af00007c804208000ef05ee288016700d640008080007f08000ad033ba5000c0800dc90cb264806408005510ffd5c80aa08006b9005f7882e8973d78001e080217d00187c80429e342800820802c35004ca480a8073d64002a080041b005dc08020080044f03a900801c080e34d000168802a18f1bc003c325fa40050,
  0x8014750ddf4c80421000053081000804a080c0f10009bc803c262f8400060360e80012081e1ed0000c4801e08052bb000308802408008bf00874080dc08446d500004880207e15f8003a19cb9c00360809d5b00028880aa084b6d700007c8028ae4a9400c6307b18018e01ac44007e0801087001de08120080061f0044e0815402b0f802960812bad00010c80d00a53e400a20800191009a68804a7c7d040004080202700d56c800803212c0046962490002c080058f23f5b8807e08031d5028dd480520800ffb0a35d8802a0808425015b7c80680ac96c006a0801139002a00806020904000e4080026917cda8835608017cb00505c8042154d68009c4d5550001c07d6280026080248500062c8034080077300327c80080801cf300b1bc805e052068003c080006d0f2a60801a022c5400460805efd0203a08044080195b0015f881ce93e374004e060ca00036,
  0x80017f080025900e755000c0801087126a44802a080783d000ee8801406014000104b5820000e08380110003ec801c080cb87001d7c8084080067f01308c806802578c007808052c3006814808401c3f40030080033b07a41c80102f18c40008122aec00060b9260002a08021d701ce44802a01aae8008452fa9000220a7e44005c08031610044fc8124080094d00258c842c08023450014dc83500800419cce194802a08000596ad42080046080b8000e0808ca70003f4801608004fd4f65f0805a0804c9900038480de066d2000620871b910001048004251b140032080136d005470801e04b01c0072026650000c5fceb800581294080014ab2c600040080035b0166e080ba1038b400ce09146d90000108018076d2000ba65ecb401ea0803db5002268818c507a80018050b38001bc4a5f9800de08031db02c13c80801902ac0064,
  0x802051027c5482b4081095b0001c480a20800a8b001c3080ae0323ec00a6080ca37005088802660712c003a080926b0037c881340804f1900038080040801777002208807e08e7ffd000024817c56e80402460e0b280046080631700e0c4805a08002e324ec58803608098150018fc801406806c003a080085315b310800c080049d022d8880387e16e8002202d1ec01dc04444400b4085a9eb00008c801c08017ff010a1c803608029f302d4e0803008003f5015cc0801488722800308a48b8002808000f10b14f880ce19c07c00100800d8105321481080a9e6c00300803653007d3480a80b0b44000224138800240485e0005a02a80c000a08008295834e880020801d7d002a44801e6e3228018004914803b208000610a20e481f801c014006e08000a708000d302e209408a080061728a60c805208011a51137908014815b880018054ab800fc1293a00046,
  0x80007f09a758801808036ad011bf8803c056be000660800dd301f7ac80b40313bc025208013af004098817c67fff000d8c6386002d00800fd33de50080220601a4001808d18c0014047384002404af0c005e875b2000900800251b484c0800608393790000848056853ad8001208002770108f480780803a790004ac803a0762000018032790008608058ab0004fc800a2ac390025a02685400f0080b417003e44807008001e708003f502436d0024048a5c00420802443001dd08012069eac005063f82c02642954a40058083131b00009c830208dfb43000010802a49f2ac002e0800b6f05b680801405bfb800340807dbd0006308006934a4c000c080074501fc5c8048073374001a05b2380016080076d0122dc801e0801369017520803008001cfc2124080020800d8d002e04803608002e3044210800a0808d8500c92480121c7238004e,
  0x53934017018e434004e41af280034546330000608008dd017e14802008001b700d87c80280800a812ee4748012074af0001402601801d8d8e4d800f809e4cf3000008820e0802f8100081c83025bee1800222e51ec002a0b0130000808048470122e080480802eeb061b70805a0800ffd160bac801c08046c90431dc802c0e210c00a6080001726d000800c080022d08002c503cac900180800fd902e488800e0806a2b0013e480b808012d104107c8080a80c14003c02a8b4000cd2e3ec0034080611b0002f480c8080505300af9480b2080023b100ec0804270c194001e080135700d080835c08087a90005f88142080c7d50026ac81d00802c8700101c81689a73fc004e2260580046036e7c00621805d800160800aab016b248128082f29f00043480a00802cdb0009fc80140877e210000bc801e02390800a208110bd000604803c083e7a3000334800a08009431d0e988018,
  0x1041740024084952b0000448022105df8002008043e7034ad880d867635800460802db30094d4800e08007eb091a60804e0800a3d66131c804c32232c001805801400c6074310002a0801b4f037284801e031da001b608184490005dc82280a7e1404c4080099b006064807e080085f016660801867b4d0001c0800097320d4880809e336800400802717006ca880260b2c64009608006bb0026c0803a0800d5500fcb4807208005570cd4e8802a0638c400322a76900004205c98003e0e04d4000a0531d80008080065500a678800c0800a21005690808460ed5800841b0220000a288e7c003c1e1254001e08003a9031c3880385355e800220834d6f00006c804e080d6850004088060a272a80150080004f17ffb8803808005d100bb5882880843f80090080071f0038088088080ecbf0001f880420851e330002dc808009c6ac0070,
  0x8017b3000bc480360835f800120e453400544b1e540078081316f0008f4800e1189700040080038f0118b0800808028ed0136a0800408032f9001d28806c0d7e80014c2814b80198081f20500023880de8f6c74002ed76220002a63f2dc0050078cac0048038f9c0078080057731b2a481ea08000890fdb7882ba0ade34001608003f10122e8808c01de60002e080018508002e701a7850008c0e88400187c0d540088080064701643480749100c400760235e000f009b340001208003cbae3f6c8048080338308225480322e4c18017e05c37c00c6080254b004320801a082f85700013c80fa08017e10347b881d6080101f197ec480fc4f199c02bc674db4002a0875037000048803e5bca2c005e4b99900068080ff71000100803001c52000b2080103910305c80b00229c40022080259700370880140806b23012d108036,
  0x800083080013742709900fe096e8c008a0df2b8000cc06080003a080023900ee44801a3e1008004608043cf0008dc801a08047e1001ad887440aa4d0016208050e30038fc804c1f80cc0006025b480048133bd8000c0802c3909c480802c08162b30020988004080274d004620804808004270490b08068080580d0002c08070d4bb60000c1869a800129b7b34002a0805c7d025d10800612144c005c262c1c001c080337300078c801e07612800741926500060080327b00c5308022182fac004a0800eed0010d88036167d74014a0802cdb00ab0881420806a93002dfc803c080985100027c805608007db4bc67082ac0322d8026808002bd03b088802c3a80b0002808113db000120802c70859800b804084800120802267004a4c8078080399500a9ec81d008003010b107c80180800fe91bcea4800408d86400120800be1045a38808405d3c00006,
  0x8007790025d4800208002dd004d00804c9aa9e8000c080159117c2508050495e50003c2b3328004c0674a001260800a9906bcdc8032112bb0000c0806e7700f51883880800107017b688042a4ea1c00c80aadec00d61b5988005a08000671dcfc480980812c1d00017c806c08029e300112c80280800709002064800208001c903635880302fade8000a082b8070000cc803608007730059e8803808003fb90a1d880e2081b67900017480361132c8006008055fd0004f880680873ce700009880ae0809133000c148058080061777b884805ac0cdf800987955c8009c080266905d2c0826208286030000fc808c151d6c018a0d8c30026a1c81bc007a0800a9f03e938803a08010c9001b6c804a48ac00000615ef3c001e080029300c3c8810619cc14003895dc1c000a01f4880006080112d271cd48024080048b3ef4cc806201b55000060c4924002e,
  0x3df70800122a817400340806a87001764808a01aef80062080dca9000244800c3071d400e8080044900669c804208002590125e8806806ba68009c0818c5b0015e080f408343630000d8804408014cb00197083dc08018b303784881d60c5e54016c12612c004e0806305004788805608231d700025480160279c0002a196bcc002a081843100079880b0080021d0d095880300800cb3553108805408051070060708010081b97d000510807208001eb080032900dc2d001a053e4800100800a6f007d58818e18ac94008aa49b88005a08029c30242d4802208023c900141080183e0100001a080015d00c8e481a8cc0354021e01e8c000ea08000bf042c7480ba080139d001748821a080e2790001d480180a7e61b00000c800208000b508001cf03d7f1001c0800043080017f353da9007a09555400223d61a000480816a5f0004b0803e080138b09da5c81de2c5f38000e08097d300272c80060801387000eb08016,
  0x6b4f40001c085edb1000048802a100000b08000b5ad262d016808001fd4397ac806e08001e705417880540802141004660808a02365c00660801f9d000e0082d6048bfc03cc2f83cc0024080893900aae4800408e347300006c801a74991800340811fe30000f080121c5684001e0b78d0001a066574005e53ec80003c080002907b2b8801422b86000469cb7540092080a187001f70804c0803ed7001e78806c08000b508000e5330b410090089ba13000060804417fea8001c0802acd048720801a0800fd9000e8c804208eff39000028813608006f10050dc803c081ad4f0002948048080059501a1548852798ff0001a0801a87004cc4800c080055d01705c800ca0813c0076080010708bec080900800acfb42e20801e10a7cc0024088082500003c802697a930000a08005bf03d704802c08027950ef3cc801e0a79161000008802a0629cc00781046ec000a0801ab9012870800808008ad00fa408084,
  0x388170002a031074002c0802d650765f480be0f220802ea50d584040804de84004ec8a398000a5796e40018d6ddfc000e08051a300b498802e5dfbac0090023de4004208000671fff38804a0804453010904800c1a485c002828d19c004e028770000c08010af1bba488008080997d005a3880400f067800420800871026004809605cfe8001408330e3000110801602d21c00a806e63400660805c89013128803c080509f0004b0803605f3c4006e0800ed100527880540800cb50023e0800c081e0890002a880a0081387d00322880360d371c0062080bf930001d883c00803a8700ba0882da6a418400d2081a08d000180801208020630e928c80b6081eb00016080bf7b003e4c8012080033520646080020800119012d9c80361cb6700070080ff8f00069080265b0e2c0042051f80002808003df005a3080180800017080009709c3010020,
  0x9b0c64002a080008302e158804a36f08c001883b35400600404cc002806656400380199c4001208001a500bf20800a5997cc0078da1264001e08006b9005ca0800c080177b0028c880ea04a304000608009a9001c98802a0800acf00195c803c9b31840062071cc8001602e6740006080010101476080a20814dcd00021c80782fe20c000c20b284002a08019a301f8c080aa1027e400280879e7f0000e4807e10003d703606080fc08025930400f8826cb1ec500024345da80052041ab400720800bcf00a8008012081d8cf00015c8024096939d00000c813807911c00f20804d6b0052c081147cd6c800d608037070007ec807e0800de5071af0802008000e902e45080160f56c40008064b7c00780991213000014805808059bd0027fc801414d3d4001608002870bf40080481551f0001e08010f3005ed4803e08127c90000e88004,
  0x42e764000405e1f4000605b2a800547e2c70003c02fe9801a01453a8007208022bd01538c800a5c8d4000200d3400000cc8238800420802ec100cdc4800c734dbc000a6cc438001408002e30800373023a51003a0800a134d5e9c800c7326fc001e073de800181fbe88018c08000e908001330cb7010180080615500240085c63d375c00066fda4800240801709005a2080420ca86400160801bd90dff50803808004c7004300800a088cad30000fc801a05d7a8001c032e80003008002812b8ea0803e0c1864000a08064490005d0800608013ed061be4800e021658002e751ddc0060063e4c0140080014b1f448c811e0ae6f00032080141b00ba04801c0800065368e44800208002f50194b080180803161079ac081202e288004ce08008e10201a4821046bbbc001e08000a7085a488022100a4c004e0803c5b001ae88006,
  0x80136d027ca48004080552700fa2c800808007790304f4806cc5f224005e080377f036138800808002cf005a58805809af3800180817d970000a8800e08045e302642c80520c7038001e08087a90001a48036080009509c0008006080085d315f9c804865fa3c001a0805f11001930807c080ec4d005fe8817a080065518ea0c822ada28500376080071f005d84804808009e3352b8480600892c6300005480c8080046301159c80240802bbd0655fc803a671478003c08013370335d0800808001a308002dd02c561001e0800577087514803408001cf04814480123000003d6f808800c100025f3b1300800c0816a77000858807801ff98004e34c38c008063635c000c10535c0030346ad4008408375b500037c80c003cc140042027808000c08098cf0032c080420801877002624805e080110500798081a0080015b0a324081e008001fd080038b008c81009a088efc000c9543e4003212a81000b40d3bb803de,
  0x8000e306e370802a0801dd700cccc80b408405710001748048c0a3d404fa020890004208007d300277c800a08008330673f880320802eeb01f244801e08004c103e60880360dddf400460800977021c608060176d6000620800a391bf1c480a813720c009608637570000a0816c08000e30329e8802408029d70030c0800811575000222788d4001437ba94002808409270003cc80020a69d000ba0782e40012080335f0018f88052080202708889c802a08217df0007208008080152900dd9080280800649004380804a0f635c003c080059f004774816813d69c00040f3c54001e08ad20003608003c7169e0c80420800c5f0536d0800cca8e88008002a57800de080259d005ce484aa33299800901edb08001608000950742d480540cdc14000e0b9fa80046080008308008ad02634d001e08007454ba4d0801e080faed00075c805a0800151041e80802a0956dc0014,
  0x23c2000640e34480042223af4002c08028ed00064480460804c0f03b2b0804a079d54002808017e9019d1c800c6ffda400082a6d64002a08019ab025570801809b3e00052d8741c0134080025f04846c8228080307100134c800445df2c00900801e4900c48c80600802c0f001104808a16b558001e03e5ec0024081f9db000354805408052eb02c964800605d3f000c849964000ac640c0800c010000250800089161e9901a626b70c00964e2590005a0c74fa70000048040080009703ae0c80420804c0d00d998801865c508004221d35c0012080cb63008d60801201aa54004804982400088671e4003c0800cf75706ac8022853260009c08006ad03a9f8805c02dbb00028084247b000060818ca9af2801100801b6b04f9e8802208005cf00269480c208064db00086080482056700070080c0f1000270802a0d9ee40006,
  0x2ac38000a0dfb9c000c0801aa705b524802a2046d8002c2cc4b0000a0513cc0036700a70001e0801fe100ab8480388e17c4014e0803880092cd388c0010080028320b71c80240802c930437c4805a6edd68004408088210002c08016080128f000ce4802c056c3c00d6080021d4ea950800e083b42b0000f48024080143b0250cc82aa1603c80018340ae800188a5f28001408002dda281b0801027a530006c0800985007b78802a02b7c40044081f1d700032c800608020fb0593f08034169158000e4522240040080c367001794803208212f90007888124022ec000485beab003a87f79a00038082f2a50003d0804e10fa8400ac0d7cdc005a08053fb000648804a1efcc40006080221b060308806c0810e71000250804e57a68400280803cbf00056480260352b800c042c778007206777402ca,
  0x802cb707f080802c1065e8007e081429f0000dc8106080be6f00516080aa0800ac1095ce4801e080022d7b8f30803a08013eb08127c803208034d3006158803608424ed000094804c074f04005c080686b01691c80300c3d34009610000076c6dd0c00a0803ec5006d748050080119b02812c8016080062b08187080560967cc002802fc3400061c64280012080866300c4ec803808010c10096ec80820765f0006e75dbec04d808db4c04b0080bb0900104480020800c9504e200802a50363c00600850c2900013c802e080092f003d508026331ce4000c0a3b340018080037774b4d4806404091400020be2d00034080262708cd78801e057a8c0030072d440036080016f0c93c080080814615002690803422987800080217b80006080064d8388dc80ea080d48d0066e880a8085d81700002881cc0800409026250805008001b1561df082d0a080700336080fe2f002174804e,
  0x5e4db400321a27a8001e16f81c001c08004c10cf6fc8014a201fc00520803373009dc8802a0801ae3000cfc80420800053042720815c0817423002388803608032ad0046ec8084080009d42bd0c807e08b5fa3000078802604387400481dfb6405080465cc002c0809025004cc4800c081a309000d3c800408006df0043d4800c1d192400320808c890001b8800a081bd5100056480140801237002ecc80404d5f14004a08008e1001eb880160800251038c3480e001c274048c080e1bf00078480220800c61686f40800c08bb1d5000018805a08026b3000624804a0273e0000a0800191080035901736500aa0765880016080e04500012c80660821c61000180804e01cb9c004a08046b100b21080100800565067a708032032a6401c0022f2c00a420252c006c0484f4001c0800bdd00abb48056048f88004c76395000845bd4a8004808004a33bcf288546080158307b0248006,
  0x82591f000134802e080ee0f00591080680800151080015d0195e100040800053080014b074da900425620a4000e06a2c8001801ed180078080183b000ea8803a05fa3c0138029fdc01e2080d5c100641081c8080133700c26081c0b5002001ee080033d030f64801e08077cf001fa8801633aac4000e18ce80000a08013f9000cb4805473911c00c802843c00a008135400060818e59000cd8803658dd6c001a08004a3004a9880ba08004a92a37dc800a8ff1c00056081e2570001548016d5fa6800560800295016334800608016690869f0800a0800dcd2520cc802695d5f000100807e610099308156080043f0c051c815810553c05640816eaf0004848090a7f524002e02385000720f4194000e180130007008009553f7b3080540806113010e188002039f1c0040660bdc00060811b670043f88008069cc8004008069d30111d8807a446e94010c,
  0xa8ac440006cf7e6000ae29fcc4001403821c0310080069d1d3f4c8056579d9000422dfcd400ba05d1880004080061706afb0809e25649c001c0801cc9181dac8018080012508002dd03b64d002c22174c004c0800eb70046d481260802ccb008370802a08001af02f97c80021abee800240803c9700085080040d0218001a080d0210016648004080a2c500018c80320861b3b00003881a2c22b6c005c08daf45000034804e9b2f3001867077f4013608005f307b408824e344b6c02620800b03039648801408b8ee9000050801801c420008a080118101fe2c8006424580006a0800fa3048444801808009d9012834809612a950001e0828bbf0008c4803608037450045a8803c0802ce1007fb0802404b2e800540800ffd00d74080606cdc80005c08024af013768807c080003b044f10804e08182a5001b0c806608002b3017c88801e08011832405dc8014228d54003c,
  0x80119b00b800800408006fd007938800c025920001808012bf016770803268f66c005a0801c810d62c88046080dd9b00081c802a3328680078080637d00061881160801fe1000ebc803412a584003e1f2b9800c4b5749002701235700048080006713a040801208011d723657480420cead80020080312d00c2d88102074dd4000a080027700c0c0800c08016bd06b50880a4034720004208040b70012d480be08016c3006360832a08033fd01b24c8002042c08001e0800f430068cc80a208000b3048db880d2a591c4007231b200000c0804207003c28800a080166909798c8008080358f0063bc8006080059f003f2880120450940006080008908001f307a499000408024d7002e8080ba08000252141dc800c080b3ed003e1c8032444df000c00801e8f001f70836617eeac00425df940009622c99c0082080006104dd90803c3909a80078080438b0130f8800c08003710114908012,
  0x3680b402b80415dc004615a4a000cc08004bd00e3b88036080158f0338ac80020800481005438805802a168000e97ef4400280800581032c0480421f7e98000c22b960005a08b375500003c803c0e7fcc005a89e68000e4a52868000e080092b001e7c802e03f6c000500804e850021e080420801e71003a6480220800f43002dd8803e080004304255480f40457ec02b808078350008ac803008000971f85f48006080069d01864880305ec548004857cc780024080006708000df02e4a1000e08bb77700007480044312a4002c263944006c490e940018716854002288ec78006001e3a80092080a1ad00b7ac81b0373d0c01c808018e51e9a3c811a08003cb5b5ef081fe27a98402700815e59001244802e4c78680032766844008208002f900ef1080720810d11002c7c801eceb1d00018d93f20001e081df77000e348032,
  0x8009ad16f9d4803608468d300015080985e2f2000300800ae5001a0082c8518310000808fd63700002080c60800fd10012d48058081be1500015c801a02f1d00028085a0c10001208012080f13d001104809c08183770014c4803e43b72800480801fb5000c88804c0803be304c7a0808c2756d801060807f4b000834814c0800dfd003574818408023030e48048032080a5e9004948809056f6c80028080160701efa8806c23ead0003e23f6d4005a08024c5049a00c022080378d005904804a0b963800820815fd70004bc800203ab20004608058550035c483b60800d690089788076048eac000201bf68007c02b440001e08009e308670c800208002510bea00801c99cb58002409f780001a4b15a4003c08013af11c0ec80dc08164ad001e3c80d44055cc0012050c30002801ef000036080029301a844808a055680010a080017b012a5482e804be2c00c0,
  0x2b2f84001ad529d800b40800a630095b0805a0800b6f92acd48016080283d005a308030081bddf0000f0800c08001eb174f488014019f90002ab2c4fc00420794780028080038f93b86880c6061d3400360615f0001208004a940ceb480080801583000d54800c08006116bef7c801c08000654fea8c8084218a5400d408168d9001bf4801c08040f900074483727f46a00264080ac1b004e1882f4322ad001380800869c67080805008026ef0025a080120c48ec00401899540008c8d49c002408003ad068bf48006a293e8004e1796b4006c080035935ed14802a35e8b0004c0800f0d00cca880241b22b0002c080036d006f88801e56c2ac001e080b5a3001ca08004025578006208008400700b33f401be080080f0e81a880640806d7f0105f0808c01dd6800eab29d7400823b47800006088db39000024801a0804307001ac08022,
  0x80155f0038f4803c08004bd33309c80b4083daa700012c800e08002331140e8801e038294000a080e4530051a88036bd2cf4006655d610017401c398050c0803cdd02c890806408007616ac8a88042080050300434480140539bc00460802405000a5080325b9ba4003608002090083c08036076a240046100001fb71ea8800eaa870c00060803b39001a60803604a88400106718d400ce089799d0000688154313d7001260803d1b004a1c80aa08070bb004d9081ae0800f253c7014832008cad8d00004c808e08035bf001428800e08001e71fe85480280800287028464801a24f60800b808023a70007c88032bbe9ec000608006f70583b8803608095890012ec80180aeb9c005e0800841107760805a19c7ac003208011c5021088819c35f190001403c9e80076082cab90007a4825a08017950cda1884f233ef8c000a0572100048080051100f180800608000fb13125c8024,
  0x5fcd000080800a3d571d008114085fb800365d9d7c0022049038002094f64800124b55c4003a08002512ef95080a8080079f1062008050026960004c080010102ce38801a02dc1c003a0605a00056154f6c007c06762c001a080205f00191880e409a280000c08015430041388046c91524006c9255b400920811fcf00026080b4ca15a8066408784e100003081340825001000178801c080032b28a730801e08002a1283aac801808012bf0bc87480140f778400120b58c85000008805804792800187040e800325842840060080743f01a054801203ca90006a0800fd12d951c8006080127904eed080140805689016558806408012732059e08090080390100684080180801b59000bd0803ec3c904006608059170009588064080017f02070080560318340036972088001e0800db70fcefc803c16f6c400a608005f3005478802a,
  0x80064706a1a08020080051101aea080ae08058c10002fc802431919c024408041210198fc805c0a51fc002e0800b23001ce080061ab02c001a080071f008b60804601a52c002c038d2c007eb2b4c000120800d8d01ef3480ba02be68023408001a500b6c0811e1348ec00900b68a4000608001d3010cc8810a0800233b1c13c8246094146d000038800a08e58d900006c80920801541005900800a0800133080019900e4e5005402d36c001a0800b6f00851080ac0800d6900241881ee0761bc001c543084003008016cf07cefc800208001d300e44080b408025bd027a58803a01bef4001291b0c0001e080035512411c809c066714000e08017a500599080821c55f400864ad52000100f8580007a080288102aea4801c0800565012204802a08009d900c300802a0d941c010e080039701839085100203d00038080001122d60080dc06b0b8000e080f42b001c3c808e,
  0x9151dc006408a409500009c800c08081bb001584801408a86a70000ac807207232000a6080049d00c264802cc11adc00287a6d24000c080505300f12c80c24fd05000a00800d2b07401084700801b4f0034d081f208591dd000214800608027ef00814080400800029313d4080560803d85000bd4817a035060002808000e3065cd08042519c840018080032b069e348012080399b00688880020802fa5000fbc8024082c405000124803408039ef02ff94800c08010e71edd94802a0807361003a68805408037ab000bd0801a09839c00760800565116310803e0800509035a6480d87f37e402140804e8b008c34802a0815ef9000918804208007574d4d74804408011050023bc801608001f30095108008022ee001a806bd3002be080745d01a3348044080048b00ab44806a080033726a948803201f69c007c0864b400980f6944004284c5380082080037301640480de2813b800209d45e80004,
  0xa7628002c08006470028908046a78fbc015c0f03fc0002080ba65002cc880240810321002fc0800a6c723c0068080217d003f74802e028380004876c5f0007807da00002083cb4001921e907c00b4024a6c0256080017f0395b8806054bb3800500805e570017688006080e6750021ec802e230dc000320800d8b12ae44805403acc4001e0800b232a4b6880040805c330025b080500804be50018508066042ff40072b21fe0002e1e6144007a0806b05001cd08030080051b00ccb080303ab7d0004c2801e801dc0800dd50d0340841808000c507f3b08018164be000145f4ae8001c08003d121c0008002080011908001b7137c75008e080059389af6080440805cc300437880d20820485000bbc810c0804b0700111c8062080164f0b7c5880280800e9507c93881a008001670220e880760818a2b0011c480263bb0f0002808004cf098940801e0834b770003fc805c,
  0x8137050006d880183cb6b8011a05cacc00ea08001010d3560802008057d101d420803a08036e90531fc807e0f99900026080132d0025b48010082b22500005481c40803bb900aec4800c06f26c00120800b571a0cc0802a89153c0028080ed2f00014480a83698f4006202f03800b8151ba80066bb14b40006080020904f740801830c5700030080178d00d53084ce04be1c0222080050b0cc87080420e5b2400445c71ac002403d754000c80488c000a08018d10eb7d0805a97901400260802173000850800c08001b700db38800c08002234ddb6080781520b001a4120718006408002e3081d2080b00802b1300284080609c308001540819f270010388018080078bd758d8804a091b94011a01ffa000640802acd01e6d8808a1d0f1c000619f248004a084406f000364806608053e901a0f881960a48bc02ca0624780018,
  0x8004d5421e5481680801675055bcc840e0801a23025ec0809008000e504752080600800185036a2080a419c898001c080266901806080208f53600042081bea70004ac8022089ae7d0000d88026080da050011e480301759cc002440b164001e081307f000188805403e20000420800407c22ba480220802e19022518835402ffd0014c01ef58006a09d7a9100000c80020800cbb0132e08016159204001e08024af01daa880d2044e5c0008540664005a0806f3d006d10800c0800dbd1436f881c006a6f80068328558012aae3c0c000616f488000e0238c4002a369028000452b51000b408156950012d8802c080020900f8b0804e08000470f6f2c803c29fb1c002a0800985008338810c08008a5510270811008000e308001010216d1024c0de87801e4082588f0007508014080003b0fe91880d803513800540808a8500377080429b873c00220200e80018,
  0x801acf001970805a0801763001c6c801c11e77c004808004e1017934804e080017541af188066029154047a0803b89044ef8801203b52c001a382cc00036058fc400c008003470216ec8138029bc401fc5745cc028a161a98000c0800397237ac0803a080074f0038f48002266198000a01b2340020080e9a10006ac803c0800557160ab480060801369005a50801608004bd005bec80060800463004ea8800e3b336c0076080008308000c102bc51000c080501d00f0d8802a01b21c003808009c700238c8052964d70022208043af0031a480c20800fe9032eb8813c0804339017c1081dc0800be100306880cc0adae00084a56568001808003b9005588802e08006a10f8fac8014031fc400303ba374000a080631d00def0806668a63c017408073c100033c81f4080259d01783c802e0804c93001f088032023b6c00065428b80004080006708e680800c3b5998001e,
  0xb0f918001c15eaf0001808000b50772808018080023905bd70801a0b3d5c001c0803577000c548044082d9f70001048034080a0ab0044dc803271ce3000dc082dfad000108821201db04002a106e200006080060d0063c48058085baed00009c801408005db010034803601a710001008223270004508038326780000a080711501a9f4803c7c28f4001812f9fc009c085186300005480442d28e404180802e01004ac480f2253d90002a08002c5b2e5d4806408005ab4aa66c801e080bd71000be8808c08e280001065b62000120803995063654800208036af013538801e080008b080033501b1ad00f08067a4004e086d969000080805e08955c00980809ba10001b4804608000ad080014b1ae9c90014080511101d660805ed7ac3c007a01ced0019208001676080cc801c0800f95147594804aadf1400010030de000c0bc20e0002608003fb0197bc80460805afb004308802c,
  0x1de78c014e0809665007de8805460a6b00032045dac000c080032b009b8c801808000bf080022311b45d00582fbf7400324afef0001e080560b0004548016058d58007e08069a300056480840331d40078412854001a87f2c000640800e5d0f184881687c0518002008082df003688800c05fdd0001e0800283009e3c802408006bb37714480b808127c90004d4825e08009fd034e608204084b8e900004880242746b0005442a00800140f7000009c39f238002a08018710043ac802408001fd74e90c8006353b6000240807633006e78802205dc9c001a0800e3b0747208054080e9b90016488394044070011c01c7a8001008d44df000078800c020520000c0800119080018d0846a90024080042708008bd0038410014113de800040b25300008028d800030080bfad000aa081c20283fc003012498402220803631000ba88144080388f0006108144,
  0x80179500820080580823fc90001b0800c02fd78003008004bd0048788038c61478002e172104005408009eb00aaf4801a01c750009a08030670278dc801e080011b01404081681600b0004a26dbfc0036023fb0051a61e69c02120507c8007c0806b89014ee08038080041b07f97080cad2bf0400321a5798001c5d3c00005a189dd4002c082a2590000bc807e0800107014638802a080d235004844803c05998400048d2c04001408001f7007084800408adc2100009c803e0931e8003c02800000821e8f340008080cbd7002734800c049afc00126acd50001608001010b3f4c806625ea0800020802a6d04366480886431c400620602e000660800c2f00c04482260800d0103cbb8814a0800a4900990c801e08026ad0a4cb880fc0800067d2720083f80ef03000424768c4004e084550002803ff600026,
  0x673aa001c40d2bf8001c08018ad036960802a08068bd0020048006080087101464080020e497c0048082d3d3000394805808005cb718884836e08097a5000aa0800c55f828012008a06c100002880223d2aec00545c8a1c002c083c2ed0000ec801c0800517387bc4801408003d19a6e4c80840802a730207bc80ee080074b03c3c0801e02682c003691b258002608001df06be0c803c034f04005208547c30000308024058bd800180c3a3800061ec3b40002089f2c3000038802a05c35c003691fb280054b89f40007e24790c0036066de80232080927d0021b4804e05353800120801945096fb4802a08036cd0083a0804808006df136e30803008ccfc10000308002080033d110fb480547fa16401ba04d85000aa68d6ac02b6080d4330001b0819e1b2bbc00563fd5c80036080bfe3001c6480342ca2f400264bbfd80084,
  0x538d70000c0425e8007814ddc80068083f5cb00006880480d08680046080685700639c80540306cc005a08010b1007320809008035a100054080ce2bae0c03160e7558017c3ddf80002208001fd08003fb02cae5001e0b0d00004a0804c550003148012bfb0a8006c08003d1080330800ad2f06c000e0801b3100ff4080060803e290040548034058e6c03720801acf02683881380802513004908802408001cd03e8508020082cd9d0001f0801648314400260ae958002408010c12772d080180800a992a2000807e082c8190004e4805a022bb0000c08001e708002870269f9000a02f274005c0825d2f0000f480600b79f401900818ee90024e481c408006f1050d5c80469fd1e8000c08001fd4e5b20801411f9f80016084475b00009c807208009772a79688014080a80b00ac00802e094ea7500000c800e2bfe98005472fb200042080749b0007b4806667331001d8,
  0x56534000a087558000228913c00c608000df0a37d880703204d80078080006508000f10e08f9001e08000ef080023b02d12d000211382800780822b4f0000f8808a08018d901681480660202b800700800251045c48814008000ad0b1938803015a7d8001e080cfb50007048012080086900cb98801c080ae8f00792080060800c832679cc8036080cf3b002d48807232bb3c009e7a442800ae080254308d77c800408000fb08001a503854500ce082388b00038880e20804a8f022c2c80300802b6900399c81ee086ea80006080317f0087c480360854d61000070801085c170013808000a31665c0802008002ab016d8080300a8f200034080baf10003188048099708001208268c100006c802408017e912b61c813850b89c01e808110f5000efc8046085ae41000150816a08010a50019dc801e0800b6f0b91e0849683e4dc003209d2d000063f8cd400120888ab7000020801e0800c952b4c5480220800b5707da608078,
  0x800ce50046f880500715b8009a0802c350010ec825a0800af100f56080041a8278000c080000708001675eec01003e02ad24005a080d2bf0025f0807608000c708000df0276b50072080a3b700030080c8081aa55000bb080060823201000a3c80280800eef002274801e080d463000618807a08142270010ac8060091afc000ac35a90003e08043070009c480280800f250031ec80bc080acf900b29480360b272002bc071bc80204365d600342638a9c0044c65ffc000a08017e1001a408026080109100de74809608001a508001bb00d5f90052080413500099c8032080017f011e408048080006b08001370d3731001c197e68008001b9c80048023cf8004e17b37c005a149fa80016080385f027ccc80ae0800223080029500d711001a0800be9003c648004049cd4001a0806803000320802a4c5bcc001e0204d0002a103624000a0389b800740427c0019e0800119080011b1d410502fe4007b80026,
  0x220cc000608e048000a08002570577a48086091d08035e08009231918ec805a92b008005c08038d706c940803408557800929f7b1c004008014990827dc800606f10800200a4087500000880300531380108080582d0052e88064080254b000ab0810a080034701bbd480cc0f879401e4080015179239c806e080015d47b46080b4088d6bb00003880220807853001d1c80bc029af400160802e9d0063f0804e02bfd400ae583b48001a086c4d900015480ca080180722c0b0821e044554000a026d00001e1c56e4001e0800259007b18805a082c96f00027c803c0d09140008022edc00461bccc00012080383500189c8080081ca6900191c800c4b161c00484f837c007e8dab6800480941d800e8080637f0002b8812e086259f0001c4810005b7ac0392096ec800820a63a9100000c800e04307800100800dc7002b388018,
  0x802681000dc0801808008a5ace25080a60d947c00501cdfcc01120800b7b0ecd0080680802d1d006650810004527001b20800305068e2480f0565b74034c080058f004ecc807ed0b5280086080ba17000efc809608016250205a0801c0822741000528801e0ea3e4001e080001d22fdd0801808309a90000c0803808033fd01a090803408004091549f880060fde9c004a080184d037768802a080094300383c801874b8c4017e08006bb00d818804a0809733001e9480127765d0015608013f9024adc80120f134001780810e47000330837a080163d001abc8022081443b001638800607779c00482b848c0086311db0013e03851c002a0803f67055660800a08004d5015e34801e01ad30003608a8f29000024839c2506ec001a8e4e8800880829f23000108801408005173a61c080120808759006b54802a0453b8007c080006b05ee9080c008091f1000a508032080c86b00017c806c,
  0x8019cf006f3c802c080aa17001724800a0800a3d4f01d08048209b80000e138ff4001c08225c500039c80441dcedc0054cfe3140006080006508000ef3bad31005a020e54000a03c2580026080007f0b2ef480163d3fb00096080a5d30024548026080033b0063588046080004908008cb0307bd007210a688004215cb1c001802f48401ac98e78403ba0800493005c3880240804b0d011800805408015cd000d58807c05862000363fcf6c00480811d770027cc805a0801d3f0820b0801808001cd08004c1013081004208010f100339c80120803e290548888042168aec004825fd6401e2080004908003b303ef01000a0818cb90000fc806e93d2b000a80803ec501a540807608001eb08001fd01bec50014080e84b001334805e0800f3100f5108026083260b0003ac80e4779d14004010b9b4000c0801b4100171c80140d23ec0076080a9390063908030073050004808895db0000c080060804799036bac807a,
  0x800223036a94809008067190004ac810e0806f2f0002b08006339afc00040800281080047f01a1fd0008082c1350002bc801c08001c1080021d01f07500483b4444003c0e973c000c164a84002a0801b2f000de080565461f4028e081b66d001a9880280315780018021a6800ae080042d0d73c4801e08007d300210080ce5bd10400844bb5f4015c0b302c017208003d1d0cbc081ec0808e69001c9880cc0801795010c508030669ab00080080118d30eb70807c080021d160e7880440800119313630801e6b6f6c0084080044307c94c818a54340801640800dd30037d0808211004c0044080bfb9004a4480e4080010f011a1c80520805381001d5880020dcbdc001e0801b3716f108834606c684001e626bb0002408024b502f898807a080076d1651fc80e403eadc01aa0804031004e5880060851e390000dc801e080199902cfb0800a080021dc40554804e171f000002101fbc0040,
  0x80059f0d14e08546231124001e081aeab000298804c080015d08002d707db8100480800cc7048990805008012b520b930801808002090616a08042080671f021c64800408065a500048c8018080210d025bb4800202062000520828e4000c080006d0a6df480620800e4b0023e08082080103d0059dc815602691000ce05cc24005a080599f00032080640bba580096080032903069c8032080591b0003e88016039dd40014039884003a080038b04e840806e08004cd8131ac807072e0c4000208196d5000200804005b380018c08064ab013848814a080011504adb4815c08b066900009c803208142b1000338806a08040450081cc80fc080013d080025701bd15008608018d7001ca080400801ee30095a0803830c950003a08029d700264c805c4dda9c0018080ded1000db4800c0803551029464803608ed07300001080c604802c023a08000ad080037702e3d1021453a0d8001ac72cd4005208018b3003b70803c08013071a5ae88056,
  0x4b9454007602715000200830b000340802d1f02ecf88042080aa710039e4821c2e386c01c2080137b000bb880f00800017325578801408004630677008022523584001208087170051d880b00801127001bb8800475c57000060824acf0007a4806e080035f0107c8813603e244003e0e61e00078414a10004e080063d004814820208e2f0000608003b306357c8050080e41900013c801008026ef000a2c806808ac0eb00004c808403f46c000c10d294009695fc98003c0801a6901def0814a0a8ddc012c08001c900e764826e5a46f8002408001df10ffe0801408002d708008bf005759003c082ffe700014080342f4df8001a080c0050007fc8022057ae000bc080148d0b8da8802801beb8001408000295ce81080040800295014178803c080245f002cd0805603c334001c5306640006059280003608008278d7c5c80a427fcc4026a100007f08000e301d0d9000c,
  0x32850c02ba08001a55b937880820efe74007eb85f48010a082fc7100006480b2a41d8000f0080035503c360804203a44c000e0800e211aa500809c6675b800040802e7f04ee40806608002e7280bcc812e7a3b88000a08fac8700002480660e0b98002ccb4e60000c082be65000c08801c080009d0815d08038019a60001e090f64001805b81c00100810d8900039c8026086643700015881681b3dd805380c9a08006008f0b7d00004880380800a9300d4a8802a0800833001b14803a08001af015090800e0800d13892a0c805a19c540001c0ca9f8004208092a100024c816a086267100005081b00907ef700001080060824ac30000ec8010082ffbf00006c804474f114001c069ce4004408001c9008164807c091d1c002404b54c003c08287ff000114803e5bff18001e08006472f2ccc803a09479eb00001882de01978400600819dab000ff48090,
  0x820437000090818609265a500000c8110086190100002c80120395e0000a080a0d9006f6c800208198f5002318802808015c100b538800e3316cc00040783cc00120830ea50000f08014425e7800a008000472e4e388026080305900452c800604e13000280391e000380beaf000121c52ec000a09027070000488086338824002e08000df080023b036631003e036c2c00d008004491bfa74846e0802b6f0720788164090747300001080340800515080092f0035e90014083540005808016e502e0b0805608000e52691048042080003508000530e79a1008a04f34c003c0e791c00280804eb3000c248006080153702b6988008058018006488ea2001340b45c80082bf3b14002a082da43000060806cd0e55800184a7fa8009e080d0cd0048048028080059f0b6214804208276b30001c8802008002c5046e3880220802b970151148014b2b37c00900801b25001ce4806602cab00262,
  0x33a9bc001a99c4880028080510b0129a8803e0808a4100154c80161aa84000542cdca800200803761000578803c0f60e00016080c541001344800202a770007c0807cdb0007988002140294005e4cf3c8009c0801ebb0486c0805c0807b55000688800a08000c1018edc80120805567014550803c08005ad002e6880c038fe0801b6081178b000924801215fca8005408004cd07b36080260800ed5001aa4816608004a3007758858e20b3a4003e0804465009f7080480800aa94c2da0800ada4474000e0ce2f00016081b77500201c800807b6a4004808016930666ac804008c9fbf000054800e0802a6b000a4880220804c4b010b3c807a082093f000530801e08005c90079ac805e080004f080025f03a339001408006cd00bbf0802e04bf5400060800329006108802c09113000964cb0ec0058080023b08003590114fd0032082ed270001d0803a080001d08004eb0e4f8501a66a945004080800c5b0050e08238,
  0x800427ada0008030080020908d360801403e0a800660801c19112004809608080ff000e8085760805e750026d480de08019b1007fd8805238730c005608032990168c8804610ded4003c08000e3011e2c80180803cdd007e3c8014091960b00002c8036083b7fb000040804008003770339c080122120640012637278000645309c0030081c1ad0018e48152081008d00098880360810c8100050c8028279a14002c70d3e4001608043bd000d98804a080015104b41c81da0af3a0061208043330018ac801608002a11fa97080080268000006c5368c00041b4df40012941ad80012083438d00009c8054080060703261c804e0802975041fa080300803a13011a00801e081f1590004a480740db8b4000406179400360c0ee8001208001a3030da48078080094d238c1480180a0dc40008082075500091481422cddb0001e08059b10107dc80380809073002ef4803604bb380046,
  0xa64778002408368cf0003f0802048b1b0005a0e48a4001c080177b000d44800e6c7738000a442044002a08007c316272080181ac6d0005432b90801dc2d3a90009c320b48000608011e7008ee4806405724c001e035ef800900505680018080010d080059502a349035c080aec500128080280cabf00078080c7d5003240800c08015d70034f8804a080298701fa8480760808c170005588044080016f8eb16080546403180022081c733000c5481040806a4b000394816e03e9f0014808000471dab40800c080029302092880740ba7c000360e8dec00602f8fb40070080c39d0001d4807836ccb40008085d5401a8080014bbf454c807401e1f400780803517035e6c8018043d9c01361110900032080138109496481e42cc31c000c0801ea1061a94806207533800220806fe300d35c801e08028df00103880660a0a49300000c804e,
  0x80f9b9000114802a08000491faa7880125f160c00300800eb9301e84800c09bbd4004203d03800320808c89007de48034080619d00f03c801208003fb0061c8801e080033b00ba3c8036ba1290000c0345d8003808a9d9500002880640800cfb77de40812209e2af500001481380801bd1007444805a09fbebf00000880168736e400260bdca000b20812cd9000ce48266081d18b00053082ca08020630d4a7c82ac02b49c000a08cce5d0000308006080386503a70480180800eb101aed4806c93833400300840aff00057c80324b25e8000a0803e0f02d114803c080055700324c8002341f9800220800581002b4480360800ec300be0880180f3d3800d8021bb80072758634003e0a5a0db0000088004081fa6b000630804801b6c000143ea0f80012080125300b5ac802a08000c711d32080b80800905003b70804e08029f30509f4807808001c910ab1482b408d8ba500004c803002e4ec0082,
  0x80028700f51c802a08001c1023d90803604d7b4002c084752d00016c801c01c6740018080006b67a9ac807e0415c800082d80f80006080086901b50c803a080fe750001088024081019f000270805a0801b31134a3c80480800b5110910480260a4cc0001006546001320da2140230212bf4008e081d41f0000c0805c17837800ae080036d026fa48070052c7400360f8760001e69258c001a028eb0001608073df005094801a0801f510e31b0801e18cd3c005a5559e00004080064d002e988096080321d007ee4804e080d157007e90801814b920003c0800a4900c79880060807973002ae48078167394009608019791b120080440691d8034248e4a4000608005030d346880160804f6d0038048036080e5000ec080010d0e21a881bc080e79100110081c208044a50007fc81fe049880002e4f57a400540d7d5400240800ddb0065f4800c,
  0x8017bf002be0815e083c71b0000f481ce08008bf00347880cc08008bd52d9f0800a02ee8400660802ec1001b308084736bd80044c4a900005e020124002449a7b4004a0a27da3000008807e0808b5700035c80b8bf3004006c24efac005006de2c004c08016551616648038ba42a403880b6cf400723b3e98001408010c100382080520808a6d00432c801e08000c5080026b0f4681000e0815c0d000584803608001910a07188096021e2c00121909d8000a08000c14073c4800e080802300050880820809c01004b5480180805f7b0002f4804a080229f04acb0806a08035bd00110481fa080010d98a7e882a608000bf01fb148016080017f08002d700a171006e0c89bab000004802894da84001208008710f44a0806c2e687800140801f9900082080464976f4000c08000f1080049d027edd0030230d0c00960800065080010f0de5d101a60805aa300037480c623c6480120c426b8008e08008830ba66c800c,
  0x803b0300440c801813ed940022099425d000018804a38635400300812ed100015481e008021f1012b74805acb1e2000300801feb002d40804c0476e8002c0828085000170808e08000bf02ac24801e762ac8000243b2d40064b35aac00a8082d74b000294803c030a5c0072080fd2b00138085ae080658f0003f4802e1d4d98008a0fd28400204b059c00b40800eb90016dc8004d194fc00320457a00016080009708000d3b8059d005055aadc0052080a3c7000930800c0800b57002298803c93ae6000180fe43000ae080011b05d84c80f008032d107cf1480081bd30c002808b1d7500003c803004343400020804b6d000730802a0204c4000a029808005c0807af5002470805a08007c31ab9b480100800cb50025448008080b0150001c4803c0800fb30099f4809008a204f0000d4814808067bd00297c806e2257180090080365906e6d8823e080079f0533dc8036,
  0x80cdf10036a8803008154d9000828802a07c92c004208024f7014eb0800e0805f57019184801e082b5670000b88058080094d733c38805c5225500364080159700c0488002030a54002802d7740050028f540018025024008208010f3038880804a207b74002808c0340060080480b001fbc837408017cb0011b4801208436f1000050807c080909b001ed88038565568008202b8cc002a8d9e70001e33bf04003c080123105f0f48026080064100ca308078080006708000c110e6e1019c080009d08000e50c5599011404a940024808035770071b0801e08651c003c080b6570035748024080156b016afc804c34bd4400061a8650001405fac8001208001f7050d64800c03a37c00360e83c00088112a1000ae1bd8cc005408002d78972c480ea39dae805dc08041350404a080c603a494003e780518000609a334001e0805b0f011a70802a,
  0x807e73001c6c800c046d5c0018080928700049480722e74c800100800095107bc8801e080206900291c80080800c25034ad48028080048b174aa481ca5d6718046e08002a148b0e480b209bed1300001880266b0c240016080003b57ce4080660809085006534801452f64c0024056414001645f16800140813b6d000530803c08cd58008e5e9c44000802851c0048080221b01f0348040080266f05763c803c03cffc00b608010b10166e880462981640030083ce990001d4809c080aeb90023f480140802a25028cfc8130080405d00075c800c0806cc7015fcc80de048c78003c0805dc70019e08140080bbc90048e0819c08c68800620800aa900159482320800869016740819808000a30c98d08026081e58d00097480a20560800006085a18500014c809a0801d1b008940800213bc74004e089633d00002080580803ebf00177080e608019b100152c803435f13c0002176fa80028,
  0x960b0003a293e5c003c0800115026d54809e08018a7002a38800c127550003a08f1fc0050080006b0286c4800a0800b5db27088804a0804219000c1480120424f0003c0800d3d001dd883f638ffbc024c08979400fc080230b000854802203a1b80078034b18000622e0e400600800047701b748062031dc800fcd9c6a0001c080427d006858806608053450005dc800c1a2be4006008001e702451c809811bb4c00403b6bec00120801183018570800612c114002c0802c2300118c807e0260f0008808015252bce00817a08001bb060c6c81ce0800af10353d0814408982c700001880a20800bcb3c722480183fd434004e0802813026d78802060ccb8008808002f900520880440832fcb00010080cc1089b80058080398b03f4f8801408020290205d0806607d434002e66196800cc06acb001d611c6bc002a87925000ae,
  0x81fa3500010c8006048d000004059598008a080009d21e7fc800c084c3f70002dc800864e46c00120803d190007a880b225197c014a042960001801f1700038509500007c080013d0aac288170080440b04bfc88028080074f0c44288018056ef8000e108914002e03a7d0004438f9d80330080074b002368826857a0c800081ca1e8001c0804f7b024090801208000d3013bfc800e080179500103080280800755153d208030080001d07bfc0800c198a68014c107330018c0962b09000028807202e98400723ac03001da09c3d4003009a5979000014805ed982a000060804a23008a848012087a93f00009080540800d554b0d38802a080010f013dac81320800dc90089d0806c671058003c080011508001a30f1801000e05fe6c002a14ff90049c0801e170379988050092078d000038802e080561700567c804e10ecc000547293480014,
  0x18701800280860f0700007880663572ac006e0e3e60004608006d32159c480380806647000cdc80de0808851008908808e080017f026c34804e0801b3b001590812008007cf17eef0814a0800653003e04800202ea680360080b915003158801008000c1037fc88014086acdb000050800c08007e1041d58804c080045d0415208066689f3400140e1bcc000a08011ef130c6880180599b8001a063fc402140947ca900000c80500801951002a2c80420803ba7001208800c08003d1c403108004021d3800064da60c00c8080648500422c806c0804aef001d3c80045f766c006c08001010bbb84809ec96fe8001808013490c0da880120802eeb03d5a480660324f8006c080003d1c700082581f90f002e80809881000380801e18754c00a6080615500106880180805e9f0046088018084aee10001c88024080b98300015080540348a8002a0800a31051b9480120800cb3001ad08014080028701a878807e,
  0x80092b2294c484a0044794000415f0b4006002523c002c080173300eb6c800c0835b370002848006080050b07163880460800067080008904446d000e082de11000160806008009fd05f1e080de08011470022fc8010159c0c007a01f090003c,
]

theorem S0 : RSFrame.seg 52065274000000 52065274998730 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004104514410405115511154001555510504554514554515145555145541555555555555154555554145155555555515515554555155155145555155555555155555555545555155555555554545555515555555555555555555555555555555555555555555155555155555555545555555555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065273991808 0x0 D0 7560 = true := by decide +kernel

theorem F : RSFrame.finOK 52065274000000 52065275000000 52065274998730 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004104514410405115511154001555510504554514554515145555145541555555555555154555554145155555555515515554555155155145555155555555155555555545555155555555554545555515555555555555555555555555555555555555555555155555155555555545555555555555555555555515555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065274 * 1000000 ≤ n → n < 52065275 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065274000000 52065273991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065274 <= b) (hhi : b < 52065275) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065274 52065275 RSData.cov b hb hlo hhi
