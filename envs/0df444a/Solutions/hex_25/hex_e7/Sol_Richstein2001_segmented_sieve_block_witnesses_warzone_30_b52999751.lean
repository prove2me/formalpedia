-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999751
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:22.757268+00:00
-- url     : https://prove2.me/submissions/c996507c-488e-462b-a4ef-f9daefd6b966

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999751. Every even n in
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
  0x800283015538800a021fe4002c50e6e400700807e6701113c801825f17c004205cf88002408000a301bc60807a08013190109e480060e31a0000a01b87c000c0838a470001a480023b2550004808078e5000220800a0800e2f001a94800e0800d8b0026f080a6c23d6c00380804c0d039e2c80b8b85a8c00140800c952c7124807c083d70500009c8156080470f0053e880200801391005d68800c0482e00826084fd6f00012c80aa055dc00012083187d00025480289aa07c001a08008dd001d18802e53e29c0002068a98001208041e7044d048094c0f5040050080002908000bf0a7e95002807c194001ac060080058632c58001238f25c001808000e90b100c803813eb9c005e08000615b8d98802c08036610004c0801e0708a40034024aa401220918fcf000028800c08008f9003140801c02bcc800c008004d500b9b8804208003b908007130074dd1606,
  0x2f45401940804bb300070c80580801231004ddc80421b7c380084080143b04c0e0805c64685800120814927000e9c8046212e380026080085308c09c809c0803217000d3c80540898a1100001c80426d1468001c080017f032010807a03c3740004080016f01ca1c80020beaf000460818b53000a14800203e3c0006408000a35156e881e6085f55b00006c847409422400020800cf7002e40805a0800283028474803a08002a50d2f18801a02a2a400ba021e30001806b0c00010080016f088fe080260800be90556ac803c41110c002e33fd80001a080844700026c80b4080037305837c808a294130002208045f50003b4801a08030a30010888088b4fd08005a09b91b100000c800808070330002fc804e100020904aa88800a3aafac00c608f91c1000048801a080042d011aec80e208009a900195081e202a25c0076081e1490001e08096080011508003cb01d2a50488080017b014384813e,
  0x1f9f0005410d4280022034e0c0018080c18d0002348042081fa5d0003308038080152900544080280800071144c30805aa3518c0042080c1330046c880320800bf5536204800402c46c009c0800a850ea894800810580c004276c300056e0800dc732ea0481760969280046080254302c2ec8020081b991001f7c801208170d5002e288018088689d000098801e08087dd00038c803008267e3000a3c806c21c6340022cc3ae000440800821029f18800a080279d071b74802008008c303a84c8078086bcad00019c805a6665e00028094923d00003080260800dff0a85d480640ac92c012c0a689c003218a4c0001860ec90002e080008b09c5f480023b97d0004e08d395100001480163d3278012e080539500045480061e6400003a8931fc000c0a36ec007208694e1000030805434a0b8014a0800101105204811417c694049a140188003a,
  0x37f7b000282e0020001e0345b40578080cf0b00104c8082050d300102096d17d00000c8084080026b080062b00f35500ea37e03000020800bc30080848036080518f0142a080120f6344002a2e19a8007e0810fd90007e4801e2fdcd0000c0801efd023e48806c0800977bd43408012abd94c0004081067300032480780309fc003ca2cbf40006081bfa70001208078080ae9d00b1f08050080774100031083f60e449c00061eea58000408014a11872f0804e10197c001281bf7000660800283078b7c803e0803d7900063880a80827db10000c88004080001121a350809c9fdd2800b408010bb0055508026044594005e0802e7f00082884520893a5100007c80062f1c88001c08004690145e0808008022730e56a08018085c72b0001f0800408005fb02ea2880b6080076d064a8c806408009350094d480aa08002870800377007c61030a0800b510233948014080061f02576c8018080d91b0001348012,
  0x8012df01da10801c6d0cc80056488b34001c61449c000220383000180802867043420802a08007c332797c808e080922f00411080240803f7d00544880c2081870d0006148262088a02900006080063a233c002c082a21d0000d480be026100002649ef1c000a0800f530045608036063fb4001808000a703d614801a080c8ef0010108022bde79c0002080016708001b102343900ac080006503e07080140802da9098168804208089ef009adc80b80800f0b013b548566437b1800cc080a0bd006df08220023e5000960fed0c00480800949001fd4802c01be14002e0800e1700390080120800883361914803e184b20001e08558c000a080010d011f708018bd04e0000688f0140018b17284006616e888003608008ef002d9c802c084d2cd000034800c08003e501fc0c803c080a76f00148c80164be89800380800df300b2888066154c94002a0813895000998800c,
  0x33dfb8043c08006bb13b9908104080017faafe7880a2149efc000a0806f530024908002081d86f00043480060cb2600028096450000e080128f03556c802e158c28001a040904002806ac44003c16c23c004408016e51b5794803a04f1a0005c0800b650158f8802e0805453011eec8038053504001091215c00540802335007cd480780836bb10006e4804406a78c000601d6b005b6049764000e087ae80010053688003003e838005a0a4464300000c802c080060701396c802e0806c29001920807430e2a80300080009d05238880c6080163301106c80160771c0006c08014750152e88018041ad8003c231e40000e08416c0066027da8001cc90c60002008004a30056e0801c08058c1028cc880681f5968001605ea1c0068080bf6b0032848466080139d02991080600804423004830803e25f7fc0012,
  0x15576c0038080220f0129a4801807215400360800eef003d00800a082a8c90002f4804205d55800860802ec3093884802a1bb738000619b34c002208011a10785588018080ca5b004c388014080c51d00646080060800e9b0aa11c80460773e8002c0803d33006230804c312eb800140849d0006a08006d90034bc8156194f700386080618b00e734823e0834291000048819a08004eb0177a48054082c2ab00045480ca08009f50eb8a8801e080230b0c34bc80380827afd0002bc802a9cfcf8000c39b9600010080038f0483008030899460000c02de88009813e028001e8e922c0048080993b0004ac802e080848b001590802a029dfc0030060414001e080ea85003840805a0839b3300021c801e0800d0100e790801e08000e9037e248122086fb0001612e334009225bc8000720ed8d4003a08003fd31f998805008028bd0008488334080474d0479a0802c,
  0x1e29f401340ef2dc02d0081c4dd001b4c8060080083f1b7a8c807c0807b55003abc803822abe4002e080293f07627880149e7f5001a4095110300002881bc02fa5000a024705000240827ba700007880540800d8d0419a08096080071f00ca8c804e02c058002a08033470281ac803c08003f1005c3480e608000c708005e7026e4100220801237004aac800e08000bf036220803a08046d30004ec801e08125e70004b080180800d2d127e008074cb12180058082a41f00022880e608196390004ac801005202c008a24a2a800d80801d71000e288048080026500985880ea08033b900204c801208bacdf0000308044756548003009e908f000008802e0e2434001415229c0076080111503bef8806e080060d0025048472080006bca5288820a8a66cc0044100004349e10c801eb534c0009608011a51640cc8058080014b6bd2f4801a0801b3b003e5080423a4fbc00281eed6c008cbf16d4001c,
  0xfeefc0022080605301e630802408003ad018a3880140801e0100226080a0080539500186080b4071688000c08001911283a080780804e790352b080b66190dc002218b34000b40801d5d121158804208031c702993480f81d168c01ce0804561001fe881c8080056523d4a880a008010690039a880c00800083102e28800808053ff00fc0880280800df30242e8801808021e5001ed88050084096f00006880a00800aed001878808008007cf0031e8801e2890ac037008010a53985a4801456ef0c003a9cb2b000360800e754acb5c8054080673700e0f48078bbdb440006080156500bc4080740804d8d036128802208019a30038ac83020802b55000c508024080011908001b7089be90030080051700564880240803bcb003e208010087f0000082cf3b0000407408800141fb4c000b208000650d06ec806208d0f8002e08001cf073f448090080009705bbfc805008024dd00131c81301000035b1018c8032cc1af8003a,
  0xb81f4001e08000c704aee08042172794003607da90005a0976ec001e126e4000180807e35002e50803c222258006808024af000718801e67c90c001e16c6d000280800049348a8080ec082ed5d00023880c405fb2001260801e4f090e1c82522149b000d22cda7400920814c45001288800a0207cc033608000e902fd788008a40348006a0800d8701ee3480c69cc708004e0800a970f83f4802c080144514d704801c14928c002a08476800500800b471050e8802408410ab000190803c080153d0447288084081ca030005908078080026b034ca08034080036d006b288042cc9ad400260402080006180af4005a0ce5a800120cb24c0168081ac5d00011c824408017bf0d689c8116036b00007201d53c029408012cd173d14804608001c108002a500f13900440717e0000c076708001ead89cc00540801c33063ae48048,
  0x2941a00072559dfc001e047fc0007e6ac67c0012080468d0009e0801229417c0096d26310002a0806c5500eda4803408178af00069c802601cd98005808001d301d178805c0800a3d1afe608034080508300bcb8827c08000bf0cc600804808000e91320f0801a28870400527b9af800300805a67006a08809803f3b800660818c6b000c2c80243e203c0040b2d7cc000608008330056e881440806cc70017a0824e08001a31185348268080271900555c801a0800af3006740801008002dd011760802610318400280815349000174804a080112d0034f080701e09f0001a163bf4003008119330000ec80fa0d89480038827588006aa82a3c018e0807a23007c588162080e6b7001544800a08005c900279080ba036174003854872c01fc08237e500006c80aa08009fd0063a0809c32271800ca0288840086080010d40c0a881081b7138002e,
  0x879fcf0000248018080033d08508c800208015172affe880100415c8001e41ee84000e2d0c70005e08000658ebabc80c0143cdc000208000e3212c508042081567f000ac4805e080340f014070806e085f53100004c82560a1ce800200800125028b08816e890efc003c080013308001cf01975d0588047dd4001e08022a30e56d8802e10836c003602cac0001e080061101ec54801a080069d643750805e0803e330038948032080cc9b000170801c0936d800260b0b6c00942bdb8c00ba080003d08001df1920910018080037333e7608024080655f006df8801e08021dd004be4800e080063d09e3c08022023a0c00320800a67003a5880160800abd0c6fcc8006080b2bd0001e080fc0809feb0014b88030dc95d8004e104a9c010e080d837000390805c080555100381880a0802848020a03840c007e0809acf00ff48817c080667d011a5082aa080052f07f5e480020802c810049b8800601b34c0006,
  0x686a4400b2080035b09ffd8804e758db4004808001d308e8b4800e01ebf0004244456c003c082d9a90000dc8018812dbc009608001bb04d58880280802ecd010d5881c25c30940308904d2c00360beb08009430bbe0013808012bf0f45f08080028130000a6518040002027cc800d03760c8006008001510316f881680802077000be8802002b7c8001e08061910036ec807c080a0f30001d4806214557000ac0819d590001f8806002aaf8000809ac48000c080da510023f0806c0413a80126080a09d000214853206c5280074080315d0044008040485280000c03c49800060a3aac002c4de1fc00d208b603b000020801e01af3c00940c8964001a0811aef0001e88036083339b000074801007d7b4003c080221b017d2480327a656002080801cb50501f0800e0550fc003a080031d470f408012,
  0x523bac011a080058f0049488036100001393d574802216fdb80006082265d000cb48006080044505b86080120804b2500c174803e08007c3085840803c53013800a2080004908000f106490d008402800404d208019b10a6b48800c025440004408016a909adc88004178350000608020110050c4811c080031d8ef1ec8028432264003808093ef00028c802e0902d0001803c4e0003c0800a2100ee0880742c84c000120800bdd012a4c80960800ddb0134b08210082366f000370801608004cd02979c802608022850011f88034082545f000090802a13ffa40032080587b00a628802e080137b01881c80200900cb500003480ca0800db701744880ae27da4c03b602c140030408027af00340880440980f000287c31a000021278d400640bdaec00860801f0106ebd8804c080033bce53b08036074dfc00680581d40016080138b0172c8800c08005bf40c050805a0808ac700060c8050,
  0xfb84800100daad8003202ed8c00ac08001919f68348084020cf400080426bc00160801727053c58803c08013270026d080c60a800c00960803c650037c8800208078ad004a5c812401a6f4032a0947a8700001882305f1f88025c19344000ae0888dff00002480b60885c8003001d7c8002e0c00fc00540893eab000024800808031db000cbc801c31ebdc003c08007c93b235c802008016b51426fc801e080028125d70880180821d330001588096c9e194003a0803023002fe88062080d45900166c800c037a54000c16918c001c082abbf00053480500806f5300601c8016081331f0001508144080005308000670631090048236838006e18581c009034069c006028d4440094082cba30007ec824e0801e8f01f52880040801e4d006c3080b409f20e900001880600a1e380020081d93f0002f8802a038f1400f60802b9901140881f603519c0080,
  0x1a79d800f2176af400c609554800281f78c8007e08006410023c480920800fbb024548818606b75c00b8080ace10002dc808408054fd01971c812008033a1064fec82121871c00108080914f002b9080a8775060000a0800eb1001a0480080a01840022080ac57001a888030180b28008408080210006f08014d377680016080051703b1e480183d27a4000c1a2c8c00682ebe8c002408006df0168dc80480800a9f0036a48078040acc001c08002230177b4806c0a5cb4007208014bd1efee8804e2613e4006e03ef300202bbdf940092081363300089883b809c918004408917000d008003f50056d080200bea50000a947f64002a08c18dd0000488002b4d90c0042d4300001361198ec0054253b9c00720800419006bb88086780aac000c01aeac0012080443f00b0c08034081dacb0004c88008,
  0x80c3c70001608004062838003c05ce2000321d620c0028739c5c000608002771e6f608056d08fa4002808012bf001c5c805c08001f700cbbc805a080cb3b004bb8817a3377b400c0456ea402b01323240008037d14000614aa88004008019b5065c5880060800101020e148060081370b0029048044081b01100009480460844ced0004c8818c08030d1013cb0804e63b79c00a8080280d00bd9c81e009b244002a0800b1b03afb08050111b30012a080894d00120c801408026590025e4801801ebbc0024080a0c9000244805a081c8f50000c8801801ca080040080518f001ea880a41a17d00160037c50007e080044951a284844c21131c0012080b03f0010a8800c080036d019280803a0856f7b0001bc8072185838000809293bf00002880be0dc794003208001bb583b08803608000950295ac80e269e8f8007a08110400100800ef905bd648036,
  0x802ab9001da4805a03a91000ae15e3cc007e0424a802ce0806283013bcc801a08055e7023498800a08011a5003bac800208014e70cf5308076232e9c00360841897000288806c080005308001f3036d81004808000d3012f30806e082b75100023c828689ba58020c08004fd01de90801c084cedf00007880d208000e301665c800e060f38004c04e2a000a808001cd00ee5080020822da500008c8070083898d0000fc802008008a5001bec8036080099b021c808016080e2ff000384804842e4e4002a0800acf636510802408002bd10beb880680803ebf003ba880780831ab900006880040801a2f0c6c6080064a799c00a801c0440044a90664001e08000c508000ef2fc74100340800641012af88008087680d00002880ca080625f00ef64806ec16e5800760804c55002364806e08001070800493038bd1027681bd5c041201c08000245209f8002a02ea7c005a08010f1001b30803e35378c0028080a42100117c8002,
  0x618c000020acb5c001808040870099ec802e0809751004830800e08001bb385bc4801008019fd00308481f42f8c1c005458abe4009c08010251a9fb480ee080092352c8f0819a28e7b400840446740334080013700ce0480fe0802cb70ad69080462fd72c004208426190001e080202d8ba000061003cc00640800305005ed480b60800257600fe08018091bb0002e085f4410001a4800c080031d0379bc80020808321000a48804608002ef09afa4801e1ed710003204141c003016434400c682fd200018080b9cb00421080b4080223900119880300a1c13d000008801e123754000aa16ad800b6081b2d500196c813c02f54400080801c55005d2c8052080008308002690e1001003608000a305d54c8050496384009a08014d5357fc0802c122cc801900800b0306b3888110d7d3880064081c669001ce08014046cb8006008269bd000cf880305ea52800ba,
  0x82ac2500066c8048080d0ab00666c80a803e3c40354080716300a1f480542a291c003208023bf0d2c68800a01a3dc0006ac10e8002c0801567027c20802e047b4401f4080429d00d80483248cf93c000a08056ff02ab40803608071c9000594800c948e6400de0216000042085704004a080009d1bb7e8803c03fa100006080392f012664802a080007f6ea050803c08e2aa7000028803008005cf018db88034080085d069e10800c02d318001408006c50032b0809c4ec3280028080004f0fe208800223a67c007608017771a8e788002080348b0004c480400a740c00260803a790035d882b0044688060608018ad0037bc811611e4f000400801163200370801a08790550000dc801601e8d0006008134d7003ab0800c08031990009d88084259ad0001a0805f6301b1b48024051d7c001c08000fb017c04803e6713c000180416f000188aa2200010,
  0x802f050258a880c0080018d0209b8808a0800b15c1fbcc800c049a34003e08000b53d8a40800a9e68d40030080055126ca3c80d20804a390038b8818e081610b0001fc802a080161504580881ea15c8f40086081ada30003688060080188f0013d8803c0802cff0708a0803404b3a8001a080030122358c800608057130006288024081eac9000230810208114c50016fc81120809b2f000b2880666db90c0062080397d0041488028c4207800f01f0458000215513400400802033004fbc802c08122890003c480ac2713ec007e081c23b000168829c0800aed001ee080f60e0cd4000a080024b0091e080540803821005a488024080164f03f3f080fe0ab49400ea0d5c2002ee03bda400460802905002b388026219904001206c508000c4579f000dc080011908003fb00ef890014080102b035890803c0800751063448800408003df04a6708030100009d01773080140801ca502676880289eb4580006,
  0x8037ab009f0c81520802e7903df4080be01a5a4000221c5c0002488f20800340803235000ff0803e1891dc01a204e39000267fbb2c02aa05f19001f408004810052588172080352d0024cc805c0ce01400160803c0d01a5808030940aa00012080d3eb00542480803a727c000608047dd0009d0800408092cb0001f8807e080006d0302c480e60e3f2000a00800b51002a60804a1212dc002a21180800040221d0000e03ce8c000a080035f00e040804808103450000f0805008043e701cd9080180dd3e000040801ab9014a1880b6121bdc01c00804d41031914800e080139302b4908136080034700c8048008080148d001ff4850401cc54005a0801ee30008088004080165500a0b0808c16d3a8001e080a1350012c480f40a563c00020803b0004008004c700cc908036080184d004d048008080008b0b4424807008000df08ce5c800208088850008508004,
  0x43ea400540800d8b280544803c2291b402c21ed2f0028a09de5cb000014800c14b0b400120a960000160388bc003c0e118c00600800dbd05e5b480e607a0b001c60802ee7001f8c803e080052f0257f88010080048b0043f880200801025001088800a08023bf0120b4802a081fadd000600809e9e4eb4002e107da800380438680004081df27001050805c080094f057788801c53cd00006608443b900030c806c080038b2de19c8038073ae401981b3b7400f00802b6d00708480e21609080278080b867003d1880040839f610000608056080011b017e94809008001eb08002f9028e8d005808000e5080016701a7b5006c02c5740002029758000a08006f1005ed4805a08003a9009f008060046740012c2eae6801ee4aacac000a080658f005238803c280000390d380c056080017551d874801e08196f7000d88801e04d3540054080e3fb0063f48016080d06f0001f88012,
  0x80033501d3a48012080585d0021e8805a080ede500510480ac8e139400800800223080037101a28500b40801a0500e3448016080792b00931880023ff6bc003c024ba4000608003f5265160800c2ce0880114099fa6b00002080c4260e98027ed6c1ec03006efc4403ea0b4068002a0221bc00040801cb715acec8036080075508550080148022e8000a075e64000608116ab000828803c08001b100b94080780eb17000240800a310095e8802438ff4000324bd9e400300800a81019da4802850df240006080085f192ae0803208006f100bfec80285b2fe400180801ecb011bbc800c08003373b570480120801ad7001f808006080d343006fb4808c080d5b9001c6c8004b27acc024608011150c343881ac0802065001070800409776eb00001880020c30d400640801d350150b480080546ac0010080235100fb64802a08009230352c881bc08042970038a08012237bc40044,
  0x8007cd00587880c4210fc00018080429d04b51080120210cc0008482d94003a0a8378003c033b10001808001e72465408014625058009408018d702643080a204b5ac02000802b310342a481e608021c10b306082640800c410042f8808831e25800600801525004a288062080232f0007fc80ca0800167a5639081165a0bd4006a49a5b00074081b911000a88806a080173300648c802a08d172f0000608020d1d1a0002e080030100dd04800e08040a905a428803a06c114005031df9c0028080002b080002f08c7fd00262726f80022080044903fdbc80ba080147100a140816808005ad00da70800803aea0052c84c348006008051b9004e788036081387d0002f4800221c6e800043b0fd000840801a51002238811a086af75000054801408302650002fc803c051a4c002e086cf730000a8803e023f3c00045ec434004a5fa98000d20801ec500be6c8018,
  0x59e504003a036b880020177fb8008208297cd0000fc83a2080863f000b10801a9b39bc005e025920026a052af400b0081b0e50018bc808408018070dab4c81240800b57007d0480060635d0003608000b508001f3018535005005fe6c010c08016e115e24480e0079454001c080032901b7a48008184a0c001e0805cd10005c8801208538f100002c8010aef24c0014080010f0800161010ab500540800d8d0286fc80060800859001ee8803c06a990000618c07c003c39f9f4001e0a0e100028a732800050080008b02a3a080820800c891f04dc800e1ef4c004c20550c401fc58715400444bccac00480c5a1c00160801511146d008048080015b077490803610003550182dc8038087f49300001c800415c93c0006080075700d080806cc2fc280038057cf801ce022c7c007c0801bf700276c801a0817c03001090800a081f6ed0005dc804a,
  0xc51a9300000480600801ef7041294800a08022870306d880ae0fcedc00800e5c4c0562081b487001c988036080f8d10012e480740f40240058080d5230009cc801808003fb4f2954807e0201d8000e09145a100001c800c03626c0010a738d4000c08001c108c094800207b0f80010130e48000e080ac1500068c801e080003ba3fb50801001dd30007808007b500c4e0811c08018e50016b881c80e0b78007808ed82f000028801608003df0112a4807a3745a800040800283007e00806e08009fd00ed34808208000d30800265012d21003608004cf2e131c804213b750005604232c02ca56efd000780800f6b01c40080280804f7b01d0d080060800cb90486b48062080033b7ee420805a3f75c400c40801e8f0064d480424573e0010a08001af12749c8028534864001e0809167000780800c395748003805e0a80004080018d080023909d9510066115c2c00080276740084,
  0x82b0c004208001a50553c8801201a5740006388278006008026ad042a98804a080006d08005ab039c1d00060800119133948803c1085e0004c080004f0c59b88036080089f01842c80302b2c9c0030c7ccd40032080520902d2a8803c160e40000a5b56e4000c097710100000c8080084f4400400804261004dc4802c0800b6f0180348054c5b9b4003a2347e000440aead73000008877203a98c01020802363000db082b86df5c0000e62cb64004e02a968000a08001612b9f4480020d547000060800683327c0480060805093014fd8801808b7b8f0000b8806608fa5b3000014800a0a336800140800b15140d20803a084891100005480020865df7000028802897a478002c0802cad000b8080120805a9500a0fc800c17a38c0010080028306363c805c032c8c000a08d81e100001880500bfa98001c0802eb102148080080d6f30003655672c0084,
  0x800151032ce8808a080013d0b88fc808a21b10000fc2c308802dc0d65f000b453a5580026078e14002a02c488003a09e5a4006e0ed5480030080312d013e988012080144510d55480340849c5d00003c80b609123070000208060033560002a0803ae100319c80dc0800aa96cedb48110261bbc015a0af8000038105b900036080004316a95c802a147fd000700801c3d06a65080140849ccf0000e88006081112b00068c800604f130001c08002b300c9a88044084ec9500005080180800e350245c08010080007f033ae0800c08104bf004ae8854208001190523e480ac0801387008214823008001f32dfc1c809a0802cff004878801a16b50c00361c233800100802b99021a98800c080375d019440801213518c003008000e5080036d03f325001e080021d0592808006284ae4001a0800dcd0051408036080c3d1000214804208022a300aff08016080298f0006fc809808039af0020148004,
  0x803cd1000f4c8006040358000a96daac005a08005990f2df0800e08012af006634801208002c5014630804e0800d8b0e450c800c0800fb50025548010349fec0054080457f000f54807e08109f7001b4880de1b4fa4006e0fe92000ca05b17c003008027c10016bc800208ae9e500003880b406f880012c080a6ab006da883040ed9600012080142f0efa6c801e08008a50368408038034ab000903950b0021c08012b501a0a8806c0800f43001d608046080015d17eb0c802a5c61c0000c06b5c8001a079b1c001e0800fa100c238807607448400740d079c0010340ddc00480800b991149cc808469b01c00188547cc00380806c5f00025c8058080644300b40c8260069cbc00ac5a73ec002020d634004c080236b011634800e08201a9000130802808163c9000a80806c01cf08005a097e9c002a080004f16302080360494640006,
  0xa421b4001e0800c61004750802e0802cad00c06c800870bd3c002e0be8a8000e082913d000d94801e080048b0037d0800c196a680018229cd8008208028d900084c802605a08800fa0801543006dd481340800a7f0b228c82d479be1c018e084f8790000588330080b3ed00ac88800c08001f3080029305294100283f10b0000c080024166c4388012275e5c00180800d695a7284803cda4024009e5021b0000c1ad368000a43f1c400080e033c006a08016db2a2f40806e0933ea100002c80a00807e29000624800c08007130157d4808c0801183003d7c80f007caec004e081c01900044880d8080dc6f00227881f816b2d8006a05fa84004e0803afd000df8800c08004cf003030803008013ed2d0bd080d82a12c000fc080006d05c8c881b60a35e402303d594c000c0321a400cc01a42c009c08000a3d3e2e4803a080048100de608060095ca0006e,
  0x808f99000780802a080892d00447c809ed651f00084080010d0800397013d49003c0800167168a1080e82ed220001ec6a4640068086443f00011c84384c003c045c0801ce101156480960d5a40001c036258001a56f8fc002a0803307006680804008009350c9f00804208001f700b964800220d8c800240641300018080017b09e00080a20800653066ab48028042bf4003c08001df080055d00de3d005401b27c00362849a0003cda33b800260801af308483c806464c31400124c0f50002482a1d80006080006103cbf480180805789000774802403d4dc007802358c003208001011496f08076b470ec0042080025944d5a0801211c5bc000c08007450022a4801a0873700372080fd2b00016c814808001512760b481740c210c03f04dd564008a0811ba5003f60800608005bf082464801e01be88002608032ed0099948034ac70ac008c,
  0x74aa800720800d81003414800e080438b00eeb8800c0a49f000400ab7b000060804ab10007ec80081a9074002e08004c7026ad88002080030543167480120802c9f006c50803c08112cf00090880222442cc00206a477c000a082d3cb000060803c08008230800905001e49002408001d307a3a0805a08070910035348020080033d08004250149e5000a0839abb000048804e0800cb90411cc80540b13fc001a028460002808011fb00f8708012112be4001a0800be90177688030081091b000c6880be08045f702354480b60802fcf02f270803c47bf280154080377f0007b0824203b24c012c35ff5402260800ab502a97880de0800af3003e7c800808035bd00a40c8016080b5ff005970803802198000280d08900030081b7750007508014080042701bcf880040ee1a000064ae43400aa08bac0000a16dbec000208113170003e88054080183b012b8080768792ac006e0b259fd000008801c,
  0x842d370001d885109cab5800a80811cdb002518800a08019790009548018081d2c00240a56b400180800419004134801a027208007e13c37c00060800943016670803401cb4800300800371149358806607563c01400800ce502585c802e0804e17001da08024030a68003c08015410233a0801e2434140032b5f940001e080098904846c812a0826ab9000210825408000e30449d8817808049690063a8818c0801327041a0081ce08012df1dc7548080080044f00c3148048023e6c007e7470f80060030ff8001e0c2e80d000004800a1b10080006088970500003c808c3b6bf4001c0805cd101edec812e0800059080013d0c58f10028080010d01dc40800808004cfb9de90803608049630024ec8046073038000208097b70001c4802408001a308008e900ab2d00760800db7002b80800c08013af127578805a0e156401b208012fd0953f081d42b5f3800120803af30014b4830c8d47bc03e2,
  0x81a5ed0003c4849608004c7022440800808018550009b0806c080122934b8a8804c1d5d40001a44a14c000a08010870c57d8801808006170bb368807808a2a4b000048800808334800e2080103917a2f4802008028210091b4807008086d700096c805c5064d400581700f4004411227c0012080184d001190833a080e04500011480420800773002aa8804809826800501e3248001c0800a1f12b1f0800e0c8dec004e0b63203000008802e01fb8400ae4fc380009e08003c71a3a4c809a080c7001e035adb000f6080006b074d248008104d94006608328a90001b88072aa6bf4013e08053b902dd78822808093dd00ff98820e080018d03fe1c800e083da000280800f43025e30803808026ad000aa0804e027994006a0b72d00006a088f4002a08003e50800557006871002408006f100424880ae085a65500026480081f9c1c000413c59c0018080034702205c8056,
  0x28104009808a434002a080ebb70019c0807e03ccbc00a0204d7400c20800301006c8080648d988800180b5188002a0265d4003001a8a400540801b4702643c801e08013eb14d2d081ca028604049c584cc4003e1425c800060816c8b00096480060800f2910b9708040080023b1edef08018080285b0007e08026080166d003e6c801c2beb04007402eaec001e0800ab500fc6880400800709070db8808408001390546f080c220c05c009c080561501daec8058088772700006c802a0800043080016f03cc310140080183700a91080520d68b400020801c2700db08803a1094340044080107b0dc924801808010af0b5e5c802e09eac000b408f0e8002c0821a790000808018571150005e5b7c7c00200804c7f00f0f4805a3d15a0038a080283d00d8a480340805e4900deb4800608001eb01e5b8809c1d232000180814c75002c7080fc08008c3005b688026,
  0x2d1ce000600800ab5014820817008028d501000080b8080486d0138f0836208014bd064b1c800a0802a7301549881081646b80074080279d01b7c080400633c0013808007cf002b508150062070003e080013307ed6c801c190f8c000e081447f000160806c399d18001e080edd7000a94804e08004fd0057d0802808160730001e080a4080560b006d7881024ad11c02c40294dc0214080055d0c11ac8006091c561000018802a6683ac00801f15cc000c09a01b300001480ae4eea50007608001d3080028700d80d0020080006b10000c5025515001006a3ec001204872000200801f4b130ba0801c08003fd41c1d8802a0800359006e64800e08007550558f8801e080052939ca3480060800371027fb0809408000ef43b37880060800fd9003bdc80fe080521900f040800a080010d1787f481320818d5b000dc881aa080254f03843c8260080753d00d7a4818a080074f1642e0804401bc3800306feea8015008010c9013988806a,
  0x81e5bd0000908008080005995f7e08028080013313c1d080ea0805c7d000444808ab818f8000c039c300006080089b17b254801e08010c10a6e78801808003cb0098e880120804c4b00117c804408005510270ec801c080acab00743480a2080003b8f2050808c080059500381880162017a4012c08013270b280c80302209d4007a23c6800046094f86700000c8012037410004e0800329047f94804a0232a0002e08002d707002c800c048e0400a40811ec90001fc80220800a2102862081b817e070027c0800305006b7882b80c52d800cc06ae700060080321702fcb0808a103cfc0004150d8c00140801ba7028214803a0800b99070ff8800cceb7a0006008002e715792080180821839000090804202115c0108080010d5c42c480120803bd7005988801e080039708004a90057e5003608a6913000090802c08220c30000988070080177b02a288803e0800b2300a7ec80c60229700054080015100f5388064,
  0x5f2a80004080055702c22080602000005b3a060801e0800985342c5480260f8078004c15be80001217411400060812ec90007b081800800aab002f10800609720db00002480241803fc001e08001390ce34080080800ed1005b708066080444b003874805e080cd630019988060457998001a12481400c615810803b8047ec8017a0a7574022224cf000072080025f0175bc800203f4580004080006b080037102199100140801ea10010888126177e3c00640800c9518609c801a081cc970001a080100800119080014b0313810012083532d000144801474191c0016080393d002f58800c544a10000c0806d3f01ac8880620800cf100197c802816ea4400080803925013c548270080046900484c806c0c229c00d8080049d0a1014805208093b5001d88800208312eb0008b48408523d9c01da4a37a0002a0cf2ec001e0230500004080bf39002f8880249d26000048,
  0x8009f54e71a4807008035c3002d0c806216c3300012397904001808004cd189bd480940801f010233ac803005f9dc000e519fb8006486919000060965a6100000c81b008064c701ca34803258b56000a8142d3000ca080033b0134ac800c0800853028224814c1cb5d400420800acf02f5a8800c01d71000108022f00068088af790000808622080398b00231c80de0800043dad780802c7d27a8005408009770ae580802e08016f712534c8036143448003804131800be0800a97002bbc800201a108000449f44000320650fc006a080074f0800e8805a0820a4d00021c80da1a46a0002809567001503ed390000e08085b700028c8004080014b02ab4c8032080049d0a5248803c95cd5000061ea6dc00700800d3f18e3f48224bc996c01b00800043055ab4819e08005f3002d2080b40297c80162080cb05000f448016171c180050,
  0x8224b9000624805c06be7c01ea0800239443040804408034370018e88036081093300069480840a844c002808000df19ebac81520808fe1000fd081b0091fd0001008003050f1770806c08ae88000c08005ab08008dd002ee100026bd614000c06c38c00c608aee21000088817208005cb04df64811408000350a863c80024e9ff8002808031d500106881b00813873000fa880020390f400040811e1500015c803604cf8000ec0800aab046f8880280801145001758801a0846f6100009480b2080007f080009d0615c100de1bb574000eb5ddc8000c089710000c39add800061a81740054a5fc34008a080014b021f708400046ef0001207767c029c0366dc00123ad71000700804be50004b080500805fc5009970801245b9540016080387d00a6e0802c03f14800180800f4d003da8800c080060d3ee4008048118e50001007a430002c080acaf0007788012,
  0x802b69019b108088048d80000c0800065038ec8807201a64c018e080430f0187788094080015b11544080360804e95005a848014026bb4003a080067939766880de080044f0fe10c80f05b5bdc012c080065500234c81440850fab0000fc82ae0805f63009220801ecea3bc0024080631700aab4801c84e0ac007811bc5c00320800239010f70802808000ad0dd1008014080f7730000f8800401f5f0006639c2dc003c1a48dc001a080025f928f888004c5277000260bbb3a3000004802a0806e15001bb0801c13162800e60eb8a4007ed72bd00042082e88f00040c805e01da9000fe13efec03960800b4710a8d880340800dd3032ca080c00e3fa001940829687000c388024397e50000a0800c4100621c8036080337f06d2308068080c311000220802a7347ec0054080069d002dc48040089501b00008481c80800a8b26beb4813808fb57b00003c80180838cad0000848054,
  0x8014d5164e2c81ce4c86f001e03df950026c2e268800340801ca517eb90800208018f5001fe480300ed3ac002a6ac9e8006437689000143b4ff800068211bc001208090230024f880060474bc00280800923730a1c805aced3d8004a09d2a400043c2f34005c840674000608009850cc03880360800bfb008f4480100800db700576c8032080312706f838804e0b96b4003c080208900427481c602f65801ac7590e005b80793f000288ad26000181c9b30004808000c7024ea0808a032a9c00ae01e270000c485ad80018080083f4e1848800208000bf08001f711e415002208035990008a080148f6b580064384750000e0863bb1000134802a08003fbcfad00801c020868000c080003b08003df04da314008020d2000420c2c1400280800859005cdc80140c9d340024082707f00071c80640800049054eac8002,
  0x1ffc0000a13983c0024080097112077480682b8a640024a0a464005408782dd000094801602a5e80096053c9400080f388c000a03b6e80060080161b03d368802a0800fd9003b4c8032080046300ce90807808174f70008c0801c08010a5073f38801a747934002e08002d7099c7880c82519f80076056b140182ad637804740801021001e10802208021dd00084c8084080560b02e6bc807808000bf01d22c80260800c0754afa882aa0800e1d0015cc802a08d421b00006080080d8ef000168ef5cc004401c28c001802d89c00241fd3e400180546c4006a080812f002b2080020951040012094c221000028803a02c0340006091ea800360802c1706546c800e04013000520818ead00024c803008012b300896480440834d1b00049c8184080052700900c8092080891b00f1a880280c4698004e14070c004e08454b70000f08102,
  0xddc1c004207f260001808005772253f0801e080079f07fbcc80604129a4003c20000076d84a48014cc3cec008408009f503967c802e04311000180c00c0001e080017b38ab64803e1036d8006a65331c00724c15b0001ac35f8c003a0806f11002ec8801a7f945c0012087a1002e0089d61500009083a801c440005408001a319d5c8800e3df21401025f90d800040800b11016f5080060804ed7000b04801235e5c000a225821c011a598c68009e848b04001608013bb0020a0802a3513840018080832d0063cc807e0823c05000420801408000a303b228803c04fcc0000a0a754af00000c802c0833b630004b4804808001cf2eba1c809602c49800120809f0500065c8024080028300c334800401f3bc0410081173700382483d02258c4001a080002f9a9570809a0819d0500051c804448d3b40006080007f01dcc88054,
  0x81c0010000b0800a08006d9122bbc803e11788000761805f40018027f84003008005274a0484801208005fb0149a08038604b70003a01f05c000608041590006f08018080240b002f4080120804505001194805a08076b50047b8803e08004cf123dac802808004550f46448030080189b01190481a413545c0008029b840004080166907f08c800808003fd297ebc8004080d04f007ac48012090a20003e06484400b85f862c002036df6c002208023c500cc90804e05633400140800f1702c99c8012080a80b00359881b00417b800ac08001af248eb0803816742005a0080035f1cba60800cb5c9b8008e0827dc0096080618b00f9008018080009709b310c00c08007b500c558808408a3d5300003080140806901005af8803c0800805002050804cd858c8001e09339c000e078260007e080dbc700040c802e034d8800360800eed00a13480380800fa71835b48064,
  0x557c28000e88109c003c0332b4002408005ab003fc480580800e8f376e8480260800cb374fae0801ed70dd4000c2a98cc00120296a800280eb1b8003c0820b1f0014a0800e01b9bc003c080c8290001c48006100004f4243c0807888f630004002019000082a4dc0001e01ef94004c03ae24042608000e5080010f02616101f4c622a8043674a114001898070c001e084f127000120800c080013d171c788018080062b255f48800c08050c90007808002675dc4001208006790024b8802201aa0c002c0802033006b2c801608000e3017250800c08001af096468801425d990000c087d7d1000038803cc79f40000a086dfe100005480260800f950501208030080019903e80080a80801a7d00ba5080ea080477100056c803008001cd2b8d9c80d208975bf0000288034080021d77fc70802a05e9a400261325b0010e08003d70044cc81e6be448804ec,
  0x802e03000d74803605a3000078074b500054080095f11ec08802a08004550d863c8006087a49100007880864c0c4c00be08002238f4480800603fc3c00960b191803720817a3500090c803c090864001205e5d800d4080068515e420804e01b814004608065a50076988012080056515a2b4808c080fc73005b34800a080020b08002cf0118f9005c8e3af0002208013370189548026a6e860000c08024d7002098807c49083000ecb36558001c3009c001f40800761033b68804614c25c011408000d30159548480dc1f04002608022b700f338805494c0d0005238e47c004ad5f0880070080187d006f18800808008f9001a98805a3e602c00c001ff5400a006e58c006e0800a39053c7880161dada400840807a150015e480ae080079f0096a8800208ee4dd0000648046080016722de68801408009d9005230800c10ff48004e08000650536748022,
  0xa6ac650000088054753da00028080c18d000c90811408059f500166886788a8fb800c0060948001a792a64001656911800500800313b3b208805815b3b8002c43a69000120b0f5400160806ddb00bbe0808008003df01d920801c080033b007128801a049294001c0834eb500009c80020b90180018818278002408026530018408054082eb410001d88034215bb000200800c0b18aa9080a0080020b13b810807408198eb0001e88034ab3420036808000e9030310831e0a9024023a0800b03063e208048a149d000240807151000448807008038a70059888030687fa80018081242d00130880480535c800240218400048085f64700003080780800d8b0d9d4080260804ccd000cbc800a0628e0002001daa0002408008e1055508803408002a56902d08018104f40002c09ec5dd000008821c6af93000041000b93002da880da0800fa10b6e7c8004,
  0x9f34c00120800b290b4d30805808001d30092408212331ef403ca080024100e0888014bebfe0004008002952515e0803208009850a85cc813e08000a304d9008064080ca07005fe880240800e9b00a290800c0823da1000078800e123ed400240807a2d00085c802a031660000c0a934af000008807e0805999008674811208000c108000e52e801900cc08001bb00a8308024084b37d0003188044080141b0dbc808084033e38002213ab5c007e080211300553880ba01df4c000c08004bd08009a90032c500b6080305900b6c08186080741b0022648078084e55d000044849c0c6e7c001e080002f08003ad0552910024080028700dea880200800a635ba678800a03a28400140d68ec001009687c002c080d35500055480120805c050046f080540861451000068805808048ef007428801a08007610123c4802808059e90011f4820a080006108000b50d548100020805c0901841c80101bd32c00142e6e3400721f6e70000c01fa780078,
  0xdca58003208009770020d4801008081b300063c80061b48a8001a080006119c684801c0c7b84005c080348100696480ee0809e33001cf883d40d213000160801229035fac80081552240006081855f000098804c0800ae73b3670803e846d3c00520802ddf0317d0801e08005272c8c14814a3786c00092080006b08000ad976ea500308e3dec009c2c30b40172a085a00006080fabd0007bc809608000b3045678803e080d39300025c800c2d8b64003a08002a53a992080bc0806d27000c5881ce147194032808028d90de9cc801e380f4000087b0fb0000a0de39c000c080970f000bf480e60800ec329ea7880900c5ca8007c11916000921272d4002405792c0070088beb300002480060b2518002a059c0400845ac084024608030ef0011a0800e150a3400060800233063e38801e026c24004005fc7c002012b68c0054,
  0x80002b08001fd7b5ed100c0080312d004690809409ae48003c080bd190004b0821c0800af1588d3882a8080042d009f3881d4080017508001e709670100340802eeb004b7880e60800709010bbc800a3d0ab8002a0800aab00374482040efb740002060478001208001c105bf4c80520805a4d009e7080141e4ee8003c037a500072082016d00025c8012080166d0014f8802e2e0434003808011f50936f4802e080075508b740802001e380004c45301800f6080428500069c80440219c4001095c634001801a454002608049ab01fe2880340801dc5015c30804208001b708008e100887500d20800335030f7881928a546c0318066b1c00500c4f549000004800c08003f10052248030080aea70052ac807e080051b0aeb208024925c28002e080244300524480320803853032fc8803c08001df012b6080fa08017e901674c8122080008908000d30c7b29007808038d702393880ae080107b0e456c80642057dc00aa08547510001c081fc,
  0x4ed3800030022e60002404399802d6199e24047c08a37f900002c80060815edb001e8880220380dc001a0801e4d0e57f0803408000e9925ab8802630746c0018080041b032264806602a10001b60808a6d0001b48006081acdd000ec8801808000e502cdc880580800c1100859880180800b65003a08801215416400c00f46a40006324b280018080454101f8a8802c5746c000040c07080026080127d294e9c801e0839ce50005f0806c0806c7700050880ac0ebc80005a080092b0a1a5480145b77dc01f6157d5801ec1d0b2003c6080045d00657c8044080e963005bc4801e0802dd301c5508024313118000478ef4000380800a8b07e070802e0800751002ae4802c0800f6b0d870480180802a650048748028080271700cdbc803e08b0ea30000a0800a080399b039c9c800208012294070788034020fa00018037fb000920ac0cc00401dd0fc003e,
  0x803bad0637cc8138080092b2215848132080001d08000e513a3c1015608b65c7000014808a080061f0158008046080386500050480180800ed501cbb4803015f8c4003c08009eb00eb8c801e08003a90200d0806608057e500ee2c80120800115080049300f3c1005a080013367d4b4804a393ae800580804bdf01f0388024084900004a0806f1101b31c80e803c57c01c247b938000602dc6c000c6d155c0026ae5678008e08009fd5666dc80f215d3d800280809e8f00580882b808089510016f8804a6066ec01320800d2d001450813e080326f00118c8036301418002a0342ac001202f390002e0803d7501c56c8018180dec00980805cf9017fe4803a215b20000c02bd28008008004a900734880520800dc90061d4801a8f04d0003a080051b03fcfc8006080483d019290804408008230081988154080c005001140811401c2a800f00801afb001ea8806808023350082e880240800301007de08010,
  0x8087cb00027c805a10360801c80800265346038803608000e90b637c809603234000060684e4005c1857a400de0800071050fc081fc08042970052f881d0556ac8000a080037301448480142bf09c00dc080a20700071480a405e82c00fc08004d501e104805a8ce4c001720972fc00120d0ba8002c066ca000285b60b0001a02c654002a08150730005c8805808002573186a8800c080044510194080200801db705720080065c1c4c019008303bf00066c842e0468c800d6080025f00e16c81b0be65e4001208001370870d8804408012bf00a640801c080006b02f0b88036080b7550002dc80020bd578001e2eb07c002e082e421000780800e08003b900a9e4805a0d44b001b61cdefc003a080011908001b108f9d1003008730db00003080680805f3300026080940801855012d688012098ed4003c080023b095ea480c2059d28024602a7cc009c,
  0x3e5a400018080023900e85080480801d39005a0080120b72c4008408123710005648020062324004e08360850004d8800a080003508000655803a5003c0804f07000474800808031670042ac802a08001379f0268800c0801997004b10808e0826ec001e3655f8002408011a5019050800e0658fc00babdb14000300809a5501012080ac4dfe6800206df778000a1042ec00440930f6d000014803a0804919002178803e08f41c000442f74400060968e800622278dc006a08039dd00e0d0802608040db00131c8106023a1801580845a6300029880be080024100bebc80d8080bafd00356482f60803001026990818c080c547000518811408f32450000108004080074b7c0fc8801a14f6b4004630ad88007e04950c003003750c009211e378004e0801183001a1480120629f8003c10b490002208002570079ec80380800be1002864805258baf8001e,
  0x800427004638803ca3f380000269538c00be0800a210111008006080609d012f0c819208006bb009f908044080871d00773881d433e2a00150080599f00d10083001aa700030c023c78000a0784a4001e08001b1080037102536900120800133012da480268e9a48001008001990634c8804208012c10010a4808402fb7400ba17c868000c0d0a7000320801b0500085c803608022db00b2a080180800e6b048890802e03da94000608000297f0788800c36351000060b7ce4000c140d0c00c22c70e8002815d008001259787c00e621b638003405baa000300803605001440804e11079c00300809d550005c480062bd9b8004e0af05c003008000890247d4803e587bc00042155d9400160801d631c7af080260808b5d000c7c801e080493700167880a208008f556539c80e40804f0900c8cc834237ee180282090aac02da,
  0xde18c0024080051b00cabc801e2d3390009e4db34c0066080008b5f8b88803c7e17b0007808006a107b7a081de01f1c403364975c8005c0808663000e808042080033503d79c8004080007f17214c80380801e4f00124c80840b910400548af62c000a08017b90051c08030080079f019920800808020b9002cb080ae9f1f040058351ef4000273e5c00046161724000e3fbae8005437297000960802b6f00354480ca8bee7000620783ec0028cd1cf401be096a5c3000020820e081a353001fec800809224c001604f248002407ad000032080227f000a64801e08047290019a0803c313f58034c084a16d0000308018083bb8b000060820c08004250060c8801e0597640012045218001806e3c8001008000e5080021d0145c900a20823f930002dc80420800af1011010805c081c393000e38802a08134470035ec802a0800bfb01c850801c,
  0x9a59b7000018804e080ff2b00335480a8065a3c016e080c37f00042080c2080132705bd8c82f4080dc400f60d13a802aca57970009a05870400780805fb3007bcc803c083b5d900044480840a341c0018042c3c005608028f70342b0800ac6233400143d410400a0021e94000208003135f7f10801cb618b800260811603000664804861669c0030072d0c009a10000117e307881523e5864005a080864d0007308052080002b08efd4802408051170027cc80a2080000d3057008020071e40001611fba4004a1378000028a3ce3000de080084107c59c81d0080df3d0036ac832e080025f008e6881b801c388000408034e1017b8080c00809b770009008030081140b0006608014080094f041f18802411dbb00010b7ce700068117940000a5cbcbc007408002ef1321ac80fa806e500194080157d008f08800c0831f45000230805e,
  0x49354011a08010c900d960804e05e574000a0593d0002a2c70e40042080011b025de880680464c800422f447c003c089d37500005c805e080032b0a83f0803c081645d00172880242abfd00024080881900040885541593a00036081b3ef0004cc84680800f6b1b20248046080a829000168806808083d700da68801c080014b089970800608003d704496480200f0154003408000e9011424801e080055702cee08014447e180030037c58001e0800cbb0662ec801e1b742000180808837011830802e52a01c003e02939800280800b23009a088024080015d52e00080060bfc0400241294a4001e08216af0000f0802a08018b300138c804208023ef068b988038086c569000158801c0802197000c908012080068343e234804a0a559800100435a800120371c4000c1e6f54001208070910042a88068656e78003c0db8b0004808032f90239e0801c,
  0x9a8a1c001858336c0064080235300b4248012399ba0002608002ef00bdc480180a907c000a08001150135f0806c648e8800420800511080091d003a7501800800fef001c4480c008000a336cda482d8078f2c02bc01fee40014207f340012080032902b480807208041150009948040080036d004824809815d7a4001808008f5004b5c80100b8efc0020090ae4002e08001cd04a4008002080071f458c7480d60806e77000f3080720801159001b5480560806a370029c080c40a9e4800840465300024047778001408082090005c0802a08007b500440c80b408024bb00076c8054087a04008808030a9023ba4800c08038b706d05c80300853c9f00003c8072088460b000030818c0812ca1000ac884bc08043bd00036080380802ac50046d080060f22cc003c1a63e400300800eef0067c48006080718300710080060802203004f64803a080bd0d001c80800257194c0060086968f00015480b4,
  0x86b6990001448024081aad3002034800e08018df0013a0801e167dd400a8084f72300008c806408016d90016bc80c2080007f080010798c229001e0802a8b0114bc814e08000d30800199224371015001fbf002340801aff0050e8815625edec006608000ef08005e701d49100020852c9f0003448040080028700af2c803c080071f00ae3c8068080abd70005a4800ca6076c0088080072700c9cc807a0564980042080f871005e34803c0800125080026b097a250066080ecc9006040801801bd70007e58820c00160800565492af880d80adb0800321c6edc00549cefa40076688bc001560654fc0350056cfc007204b070002e080038f2f84c4803c1b669c005c0d9bec005808011a100eb1480329f12d001020981a401da08000e506360880880555d8011a0335f400c2019f70001e0801835002cbc800608010872a3ed8803c1b28d000220800a1f00e63480240801c73006a2c8014,
  0x47f18006403e3a0006c1b62b800d80800089080009d0cc0790012087a23f00002480060bfe0800485a3e580026041584001e059f500132080485501cd3c82c20839a37000078801811d408036629ced400e00800bb91f040c80dc154b2400926405d0004e1ac51c00120820f69001090804e080a6d500084480160805e3100bfb8800824e878000c0f4060007c0808207000a988018086ce330000d8801808008ad004ff8800808000b31aa29880be162b6400260800371219550800a98b5e4009008007510092ac80e6080336b00f13080ee1b687c004a0800bf500260080400b2380001e2df3cc01e20800047050c80846caa5d2800080800281009088806c2864c000107fa2e000320e4acc004e0906ef500002080d804fe5000160807bef01460480801e9f1c00ca081daf70002d080ae080019108006f100c8950024080dda10006cc8084,
  0x8003770330888006cd2dc4000a0548e80006c8c25c005615e7d000040b725800069cf39c00360800305020e50800e30c4640034080325901ea1480300a4369d00000c8042175008006e080b885000314805408297b5000194803c080031300721480ac11880c002602a118002808000c5080033b02e8a9008c172de0008e02b5fc00b439a0440102020ce800ce82273c028005abc400aa0800d3f00869880ee2ae22c0074081e9910000ec80460827b830002b880420802441000d14801a098260001e0800f31005bf48054028c3c004c080001308000df17f3f500080801393007d8480a208004ffb74d5080580800a1f02e26080140376e8007e1eea34002437855c003408064f10025ec80de08007278213d080c608020c5000b9481b80801dc5106e34801e02ba0800468d0f24006c08013ed05a2948032211010002208000ad016fa48092,
  0x801efd00824480aa095528004624cb04004e0800b99002a30803c0800abd002aa8800208000c508001a3014a2d0010086a5400721737900060080004708000716754b1000c080007f02f50880e0080010d043708800abd53c400a82dffcc00565db8b80004081bd93000240800609370b900000c80206aeeec00701eb8d401d4052cec04da0801d5d00bad8803c0800be91a03408020033700000433d0c8002cc216a0003c2ccf38000601ea0c005a0801ff3003698800a085571d00005480660809e5100016880c608001670acdf4803804c78c00ba08002ef01ecf881ba08011c500bd6c80320ce8c0002433ecd80046345b4c00241498a4008c0800593015dac801004ade400180800e2700276c802c10003f1056c148004039bdc004208000bf321678c0a408006a1006a1081d408000ef01cb8881de6fa32c01f40491fc0264080044f4c8bb4802a,
  0x827adf000f54804408493730002bc803602bd2000300808b1300e980810c100004f080006106de49018e042eec0028d93b0c00380809cf10021c480825ce878006e08032350015ac804c6707dc005408005e7aae9ec82d0080416502dd14807408069e30013248004080eb6f000b4c80384386040034080055700786c8150100006d02f25c80748f6a2c006402d48c016208055f3000ab08126145a1c001208009eba165808014080e1350008988012a162ac000401ad84005a08033d3000fa880320800e35067844804804067c007c02316c004a08013450044a880600800827009f28800a08004d511c73c80aa0800f5920dcb082825628a403426be67800284871e8006e02c1c400040969c2d00000c80242bfd94000606c840006808005cb002a10805a03fcc4015008021c100a564817409979c002a98c02000100802e93004ec0801e08001af037cbc800c,
  0x34d98028c4c49d001e0080040fc593d083de080010f0557ac8012080512500ce1080020804ec10010e480360bec00000a253e3c0020080300d0379c4802209f7ccb00001880500802615025498802401c48000700bb6e000aa0693bc002e080049376107080202e2430000c0855df3000088800a080fd550021cc8014026d1c0024080003d08002692c70dd005e0807907004ab881c4080015d00d7b0816c0800335013908803808034e1086d88800483118000320602e4000c07925c00dc0b313c01e2094d480012080069d83d40c80161cb798017a0801537005eec807a174b50004608003e50e57ac806e758038004804c14800463882fc000e0ff3500024032f4800d66e34fc00f00adf4c01e2080035b09a1788246080023b0800443016f0500160503a0000e9cb90c0004346fa400260802291009fb0801e513f740070,
  0x800eb11539c0800e0804b0d02abec801e0bcfd8001c08017e9097a10806c0816ee3000168800208000df080013d12dccd00c4080003d1c57d481fe03add0000603a404007e080a9eb000258802c47dc70002e1125240032039df00016080683b002d5480300853c9900003c81080801229159aec804e068d480060a7bc9800380808a3500099880820fc45c006e11856800243e72e0001c1e49680444080c9170009608014021098003006804805560800b9b011fdc80140806f530184cc8012c45be000100651c000025d7e740036080d40f0004308004083447100013880060beaac001e080002b08001f70b2801012608002a50126fc800641b0380008080775f00042880340800f5b199d70801808000df080023b13d10100060872d9d00018c8014080050376d9fc810208175e50020d8802408002b39db28080ae560c6c00be0800a9700b778809c08005b30062d08032b8141c0072,
  0x8c3354002808008bf18dbfc8026082491f0004408048080060d003610800c0622a8002a080e1bb00287c80100800b8d1eda34803208e6c000043e3ec800920801a3f0100f4800411bd4c004e08001d3080051b01afd1000c01ea08006093c94800680b307af000008806c20a7900058080032b00c6c0800808054c50081708048022a600012080ffc7000164801e1afbc000240803a87011f18823e0800ae70b5524815694d6d0002a082bef100009c80b0268cdc008252114800c2080032b00b5ac80660fcde803822026a40062080059f02710080400806209001f8080964a70b40074d8764c002a0800d13019b08800c08002f9007a00804c0ed9180044023ba0005e0271a40012080001d08000490f7801003c5d4878004408013ff000d0080340800d21177e8880f23535b403c002932c001c0801d09003e1c8012039348000203a994000a,
  0x6867c003c01d9f4000c46710c0062020078003408000f11cae80803008006cd157e60804213d31c001a029608001c0c31b0006002bb30000e22b83c0034021ad4005008a58404c60800a7f044c4083984359d000103e8830000608009250179f4800e0e2c880046080041b0f249c80060803d97011730800808000b308001335cd92100347a54280078080062f46b94880620801b2500c844802a080058f0265d080a0080076d2b21508008080052901d960800c08011fb0458d880460800a6f16aa54801e08000431c230080560800713028ce480043e4c54000e080a8c70001d08004091037700001880240800199110160805408a2cf700001880061320e4000e342cb0001c8c692801b8027bc8007808007c300372880120803c35000de4802a0cda0000d6080431f00051c83322441f000061b373c041e08038d70010c8800602eecc0020,
  0x85d62b0002ac8038083dd5900005c801c097052b00000c803e0a116f70000088064080594b02a450802c0810601000c8882ca080b165000cf480e40802b2700599c806408000e508154c803608002ef01081884280a904801ba98628c003204ee80001c02c9880048080017f015888803008007eb114be8803227361c009a06b4c000020800e4b2f6f2c8024080738d0023b480160e1d68012c08050b70015f08134261628003c6246700028080003d080006113f741000209a114b00001c800a14d618001e08011d725b024803c0481bc00200800ae7046c6480360805fbd0045088046080033d03d014810aa73e58044208040870011c4804e2bb37800200800d850013e880581d584800080673b800540812fe500026081a40331d8018674447c0030080e9a100128c801e038e90006c90d738002a08124ab002c848010cc6e94004208080e70004e08062080006508000970355f50010,
  0x81690f0015cc804e01a370003c08030a900a728800e0822a5d00056c804c081424b0000cc800255168000b40392d80046080222b004a4c807208007c3002c28802c37f310011208938630000548020084dfdd000224804008231bf00006c800e0f335000be080358f0023f4802078c1e40010080099b06fd74803006c66c0002080c6550007d0801c080279501f9088050087e8c500008884428ed73c02ac081001b000324827c18e2a4003607f398003c080085f2fc28080620c4414003629797000423be91c000a081a5010008e880500801df50012e8807689a4bc002a1235b8000201e46c0012080055700edd0800c1618d8002a0800a9f001b7c803c03e4c400061866400028080fef30002d0800e07d114004208004a31d5790802a0804c2d000554802435869c003c4188bc001608171850000f0800808003fd01cb8080600800dfd0010c08022,
  0x3ecc6000f415c52800b402bf50002407f8a800920ea31c0046128838001408a0a35000050801c08e5a090000188006080268304faf480b4080107300a7ac8092080006b02512080be080035b0125ac803c0800dc90024cc821208004555e1ca880520830ed1000054801431ec2c008a0800f59002dc880760801bd900cb7c805c4cbb0c01560825949000128826201d07c0056139b580004080048b008820807e3fadac000e01bf280100100001308000a33c2599003c08a0cd90000308032080012500fa6c80f406de2400f8080d7fb000c948036080071f07611880be0ec5d4001a08004fd00485880b208004c71cf9ec801a19b3a0001e08120a9003c7c8088080057729fb44803c08001013556ec80900c0e64000e91dfe0000a08b05c000e08091c100491080e218df1402000801e4f04202c846008003e54a586c80020804a6b00f1a8802e080f8c90011ac804a0806f1f0002488076,
  0x804f810005748028099bbc900000c805a1155f0004408018e502bd1880361c513c000401dd540050080a0990019cc801e14bfe8002e0887d1900006c801885bedc00c21aa1880028080227300169880bc08039dd05b5e08124080005308001f7321e59023c0a3f6001f0a5bf40008408d94fb00001882d8080031d02ba9880a00bb4b8008a498ad4001e08012df00e4d880020801f4b00710c80a8ae78a4000608001339c3cc88010080009d4cadd8808640a4440058021c8400120800e7500c1988012080eef100336c807a0801069008c00800a0429b400f8201c4400ae453b600070049bc000140960e80210184a6802043cec50007e171a3401f2081ed13000890807e1a6bc4004608001fd06bf288042080025900dac48072080020901f9208018675d5000420850f1d000144805412405c0002049b400040080125f01044080b0,
  0x8042610007088036080003b114bdc800897788400060801bd1000e5080480541a000129a4074004008000fb4b165c812032058c00b608239ef0002b0805a01c3b4031207d1280222081196b000e1480641f362c0038080026908004b100ae75003a08049ab0217988024080315d06ffc0804e14e1c4000c082b03f0000cc800e0b533000720804f6300362c806a083cd63000108802008b3b0d000028812620247400900ad4340028080179b009174800c05fe7400723b454000360801d1b0009e4804208009a9024c90801e38055c0006080020b015978802abeae8c006c0800dc70016bc808c08231c50009ec80660800d030184d881483cdf9805ae1fb37c00120802b6d009aa88028080016f0175088006080003b080011906c39d003269864800280800b650033a8802a4a39f4003204f7e0003408023b1007d5880d40809319000790801c0800d010016c880ec82fd800036,
  0x800ceb1f440c808c33268c019808001cd055ba4843202744000760800241739bcc8012080044fd25af0801e080023305b98c804402104c003411d4ec003ca002e4003c08007cf044994800c08a1d40002843688004c4439a000840d9e48001a167c0c0022080107b02a060802008fc8f9000020807e0807b1d0001f48084081007300011c81c81dddc40016080263506d1a0806e0802b7b000884801e08001fd0163788012080045d06da2c8070468ad400300813451000f0c80660800083c5cf88802008006a3036d1882400805527006488801808029d7000788844201aed4000c0808365003e4c801214e2d80008080068500c2388058af23a800360803d6f009cfc800608007f70084f080680800b570bae208046af4e8c004e080010709fee88050080079d67d33881f608018d9000f5480de02e0b0003008131e70010508012098724003205f7f8001c080009508000a703d711000c,
  0x8024f50166c080040b8398004409a7f00012080039700e45c80e88a79a401143feacc0020080025700d91c801c081ac5d0000fc80023982a80090d5ee58014a093b63700001c81260882d030000388010084143500013880080a795c3000008804e0802e030008d48048080016711549c807008017230020dc800808046cf00047c803a711b28003c083c71b0001e080b60802c9300895c867002010c00a40802f4d001f6c801c08000a302c37c803c7bce64001e08393dd00012080a20800c91001adc804e08022f7003300819a1519940006051c400010084491b0000608014080e3fb0011188018083537b0006e88022080f7e7005544800208000950800133034f0100280393300032080a26b000194800608285e5000140803c08025ab020dc8807c46bf30004208004bd00cc9c8018ce17bc00961284900008080030500cfa080f60801c2b001ffc8042466a5001620803be3001024811e2c80500102,
  0x84dde50000d8802c6cffb000780b246000121b1444007c03f6e40126087ed610000a8800c0fee20000c09e82f7000018807817e4880006080007108000e31f4305005c0801a870027c4803a1ceba000141038c80004080bd610003908002086b86f00002c800a08008cb002d48802c6ff28000648504e80078038c5800202586b800e80800745010a2882b2080d49300024c83f2080003b3081708064045a68004435c6e0006c0b4e71f000008805a080010f01726c800a080004f033d80801401eba800180800d2b52da8880160800f295c390480622201d8006a232be400ce08009f70da4c8800a080bdeb0001bc803c080040902f4fc8018080065300d4648042080246b001c68800808378310003b88076c8efec00544c97dc010808083d50011f4815e08a60c1000088819c0800047600ea0815ea9c93c02080803835000d5c805408061e1002604801e01d9d00038,
  0xbf478001808006790f32e880ce08014e30111ac801e083aa830002808022080134901308c80260d8430003c251b58003a13c914000e080909b002368805a7d018c000608005b300c9b8803a08a08f500008480420800f6706add0808007e3d0004c0509b8020a08029d700120c80c208005d1020b00808a081f69700041c8012080bc41002f0880960806c9b00067c805a082348006c01e6b0004606bb440002054380001e080028d08002ab01d68d00340800be900177c808c08513df00010c800c01d644003c08002f501af0c8058109fec00a80800067035a84805a080baf100708080020ba25c900000480be132c00014608018130019e480d88233c400580804505015bf48012080062bc2b4108012085e17500005480180800287080042500de55003c7412040062023d200048440c3000963ffba405b20800065080006d1f8c410034027138005608060650020d48046a5e220003c,
  0x4621a4019839399c007a0804855000f08815009ad7800d608025010021b480123319680050662e48014a911504005412aedc000a080035b02fa4880d20803d3f00b0c4802408000b5080014b18b33500e0455dec000a080a0b700295880a408001d33b5000800a06243c006e1f3f3000a008001b100a890801804b06003b608007f700d454808eac1208015808070c7001e68803408009fd09ba0080aa0800fbb6028048052a581a80012081f64f0008348162080b33f000420803608003b340a73c80740808747009acc802201bf18005c0806fbb006ef080780800833086ce0813e0803d3300a124801ec0cd18000439c8a000381ef53000520800a6f026dcc802a080277f000dc8805611fb54004208006df00d4c880605e48b80094599760007a08003c7080085900517d0160080f2ff00036c826418a41c007812d4c4029a080008b08000fb04ec01002604eb840016,
  0x81631b001a2880420904440036080416503df98801e08ccd1b000084822a0278180010c1d1d8002a08007c92ae694802c080136700b3b4800618236000400e5320008a0814ecf0001bc812008005f301e6cc80fc0800f530042e48290d961b400105af96c00440820d4700007c803002f4f40096080625300050080b4080ecad00327881d80807ead0008888012039abc002a0800151034c50800208001bb080071f00cfd5008a7002b8001c080015b01b4e080320983b7700001480d60d6e90002652b6140048a9e9ac0222807050013e080276d05c6bc80060a8a18003603a70c008e6725a0000c085c08008a0768cc0090092ca3d00000c803c05d7d4007e08000e508005d502d5a1013a091814d00002c805a0819eb300171880b43d80d0006008005270050f080fc08012b3013898813608012472d89ac807e08404210000908018080004919bfc080320c6f19b0000048028,
  0x8007132646d8800eb06cb400180c6a4ef0000048066080014b042370801c0802969004488803c5f15a0017a363c9c01380801ff301167c8594087dec700003c80180801ac90d298480500805197000e4481020802bbd012e00803c08095cf0062d880760802597000c6c80660b0c10000c20e848001208037f703363c800803d8c400360b2e133000008803a080780700321c8014036ff4000c080d8d700221c8004ad913c005c3adaf400700801ce101380c801230000039859e0c0083c4370002acdc094005a5dfa480078091507f00002880ae6837dc013c1d667c00fe08176cb00042884aa0800bcf2da9dc8216081518000c01a110004c049548000e18827c001c0f32f4007e0817f8005408005cf020ca080300805c7702d3c08018080064d002af080140839b770006e8800613e4e4004625deb0001207eec4000208378670006688058,
  0x81b5bd0002e88026082ce8700019480c406f384001408000b501661c802208464690001c880322c58a400761e02580012acd4b4000c267294000201dae8000c0801981002b9080223df764000e1b54b00034080018d025c68805604103c000c08953fb00001c813e02631800160a4e93f00000c8060080b52d0026c48002080030107587885bc080017f0467a08072080e177000b34803e0802443000940801208028ed07ff9c80de080204713e820801008000970800125215341008c1390480028248da8006832310800b203282c006c08051b90007bc80261129000114409118006a072b6400180801bef000b94803208002f903cad08012081e91100038c8034090324d00005481220faee0003a180000d2ecb0cc020c25fe4002e08000a3080040f019231003e12df0c0160080055d0b823c801a035b60001e024554003419f89c00200800097080032906b5f5000a,
  0x443bac0012062d98000603ea4c0004070fd4008cd4e6ac004e11d320003a714f84007208025cd0112c8804456a7c0000a0fad3400320801ac91c1fd880667ed0e4004e085c8610000a080400319e0006008004b1088c20836808150430005b0802a0800dbd011f8c8010081c03700012c80020801a7d056908801608013f3024264819403c5d403cc08bfe6f000064813608048ef0061808080032a800022138024001e0800bfb00150080120802e0d00e5748002580ac8000c080611b006d408096cb476c001206b0f0000a02db64000c0800065080006706942d002409210c300003c800c0800949005c7c802413fc44000e0cdb80002a149324005a08003130085588024d741f000e8086e28100006087be8bb7b4001c08066c5013df4803e08028610066108028080035599df208072364f74000c082caa9000474802647b6280010,
  0xe8b4c001019800c001e080041905e4e880fc080018d00a3b0819817ebc000020805a1700a4e4805808098dd00099c801201a4a8019a080f74f00263c847808002a500eb4481e82c7824001c01dea400240a1709300000c80741324b4001805f704002408009230c8bcc801810000650f34cc8012037040006c205d7800941e7d40002c95da4800780f12f8000a0802e79000c9c804809627c001e08000f10800233020ef9001e0802635000c3c80260801bef09797080e808002090d2840803008001b10ae1e080e40801ae3021f48803c080f5290001e0806c739f6800024808b4002a0826c81000a70808418e2880006080bf4d000154806c08120df00401c800614fd6800600e1988000a080481d000d5c802c08005e70f0124802e15045005b2080015b06a88481f81c7b8c003c141d5c0008080074505f74480849e25740034085e1bf0001d4808c,
  0x802db500447c806e01e11000060808acb002c6c803c08031f703ddbc802208005b30107b882d80801c8d000cf8807608004a909990c800e080137b0cccb0800c0801723001e588004080002f08001b7348151001e027ffc0096080018d05aeb8800e088b8110000a4801c08055f301d844804e0800607022f688054083c1c9000450806c082d18700007880fe08024f50041cc80180a426c00363a77200010168480005096e5a0004002b86001140800c5b0484f88066139d0403560805b7900404080180800a97d8b6f0849c021498002a178464003e080008309c6e8800a7d02d4001208005fb008d9080200d1b30006c1cbad800040800239014c10801408006230371a880a69c0234003ecdbc400030673ea0003604ca6c0030223ce4002e090fa8002a08988bd00003c80181a270400246da57400f00804a410003fc801e08011473c69f080020801d991623048084,
  0x8002930430ac83ee1419a80050080a0b500d768804208001851d74b48070080023900da7c804e02f5f800500802485124648803c080001d088b80802a0849c57000284800a0801b4101831880a2080010f01155c801e728bc80078080002b13a2388030080ac9d0002e880062eb7bc00ae01a76000500801a7b07f34081aa080d8fb004634807e63a87000a8398860001c080066501c548802a0272c400140801a230f7a0c8048076bbc006c08007e100ccf4809408028bd04d5bc801e080010f30192080860ce70404f6080035908004e1004ba9004e15b9ac002a0801273036e2880080804ce70012b8801e0684bc004c0829ad30002ac8038080329f0285bc8006080357105804880402ea238003c08104bd0004e08074080d1170007a8805210f74c003cac122c03fe0642a00054083b6e7000388800c080c4c9000460801c116dd8001ec715bc003c08027c10015b4804a0818553000fe0800a,
  0x845ead0003d880181a8bd800500276b8002a080013908001f300f4c5001e0800ed10f94e8803c080062b0083e0808e0efd0c01e80800655a9081c80dead21d800960803c850026cc80a01770cc000607734000b60289c4011245d5f00030049d7000240800257056f288068080582d01a8b8804604b95400f208094a5000ff882f237059c005602907800040801ba70008d0800cbf54280008085b1d700008880660385cc000a08001017f5eb8808668d4fc003677633003880815ae1000f6080b00814b7b0004c08006041be4000408000ad087e7c8020080076108ea44800a075eb800bc09925c300002080280800377005df08024030498008c08002d70106708054052d4800ae03998c0094080069d7639148012036720006008087cb00222080680800125080015d04c87102fe3ea0cc00602e9c44000202e0d0003a4d8f140044,
  0x801945002a4c8022ccab18000202f6240042517ac000340810753004f98801e0804453000d74805a6e65c8001a08074fb00367c80246f7094002438d75400ca0814a6d00153080244c4c28004208000471e61d480ea0800101172950812ec4d27c005e0800d55007f6880c8029d680036081400b000b74816c09392400f6080e027001bd880d404d3f00070c0d4700282300dec00d808133bb0003fc8008080736100029c8006080009d019ac0801802075000484a8580000c0801a35004b0880120808f830005b4805a21773000d617c3c400a4bd394c016c036624009e0800425034fa880122aa31c000c0a12a3b0000148028080158f00da34801208027af004008802c0800ae701bb80805a13984c00820802831016cc880d20810e8f000b4c83547271f4032008ec6c003608008ef01b430800a07a5140006039870003c,
  0x8000b303c7b8804094876800080801f7b001388808a675fbc02220809743009b3082ec094c141000018807e02b7c4001a0ea608001e06c13c003608001df025f40808204458c0002082d5150000c8817204f4ac030e422c08006481fc30002408003a1006e58803c080a715003270800e080a0010008b48012080089f041c30800a051c84001208013430011b880507a21a800420826cdd0000bc802e080131909751880140c5210000ca359c8002e0d872c0072080e5a50002b884bc08000c509b3408018055bf000561cee4400721edf00003601bb740076080009708000a70250f9008008000670688e8800408000f108006d90166e10006bb2f6c002c08e5dbf00004c80520bd8e8007403e8f000180630800024080080f02924880541d14700018081c003001f608052b07f0c0590081d503001b7480a8080074b03791c803008012cd02e66c8030,
  0x8001a301480c807c756564008c8421940046063be800242f6160004a0760240072bd8ba8000a5936f4003870153c017818eebc001eb834b80020bffff80138655708000a0b9f7c0054aaf22c002c080121f00167c821a0800fa138dd80819a0943cc043608017e9003c60802008000b308004a901b3a1000c400af8003408012cd04d220800e0797a4000c080064d026da4801808247a90005d48018377354000471f1e4005a0695700110274f90004c03cd98001201dc1c0036d2808800200801d1b02b018802e08048e5000654803002ab6401380802395001e3c80da174db8006404a5e001b80800167587f9080160819ba30013ec8020080044f003a7c800a0c29d00008080017b08ff20804008008232ce6e08012d9cee4005043bb8c001008001cf00c39c801e8a03000014,
  0x80ba17006bf4801a08028ed028618800408038990243f0802c08012410027b8800c7ff1c000dc0f7a58000c05f4f00042080015104c61481b002f2ec019801b3fc04ce39e340002a02dbf4003006060c005447b014005c22f424000656a220000408009d9019f68809e0754b4001e0800eb761a660805a2f81fc00525549b8002601b76c000602d1d0005a0cfb2c002408081b3011ec480400804c9301da54807a0802cdb000a00800c0800da3020e8880600c54e8002808749ed00004880480800b11004218822818163800480800b931b64c880680856c630000b880240804bb300035080180800d4f0fc3e0815a0801bf709d0d480380805e8500116c81b008003d702044c83e408005f312c274807e0800cb5005ab8c010080032b03e8c8805408002cf7efff080300802b4b0054308008212320003a0295740054c4878c001e0824f530001088062,
  0x80098f0026b880120804b3101bbdc80020800c6d0101e08024080070904a948801e05bb9401a817bdac012c96adc40158059fe40280024cb401140800eef00144c804409e90c007e0800e87002638805a0800043075f4c801808009fd0438348030089985300010480e842a56c00020a4f0000d601cbcc001e081f11100028880183923b80002123f64005eb063e8003c4d4570009c24d1e8000e038df4003408a04e100003c804a0268a0000a080356f00180c80082c524c00240209e4017208003b903bdf0850c080022303d748807608036bb008bd4803608005c973ba20800c01fb18000801a87800e2702edc001a085c79b00008080f4080103900658880487dbe78005008000e5795bf88034080050b01ad008030cf4fe0000c01c57800b601a17c0030152a44002a5122e800120800b03019e7c80ac,
  0x8034af000cdc800c1df584001c0800593004ddc814a0a4ef800b0335a08007e0805cd700059c80783ea5a400360901f81000010800c0801feb004c188048114d5800a0083760700004880022bd8f40054c34774000c0802a730008fc8030083e8d30000ec801e05357800341467c000720800d03002b748170081e6a10001e48030181a8c002a08069df000f588084080004908000895c41c10010080336700b22080a206de6c00060b9970000e080708700048480e408016ed00a4ec800a08007c318eef8827e0800d79003c7c8316a444b0000c0800e1d0055c8802a080032b181b6c802608030a3039e68800a0801087012ad48072080fbb7001380807401ee3800b208001d308002f501676500020800b2d03c05080d65bb4d4002403a7640078080253100b25c813804da3c0002880ad800540826ee70000b080f412ead800080861565000028808203d1940008078854002e,
  0x1b2c400020801d9f02f360803a0802527003e94801e08603a90000f0800e08507c0042080059f0027b080121564240034080003b080024150f06500021cc880003409fd68001a0803805022754800408009ef018504801e0800757005ca0800608004432540048048080074b003294802a2f6c700180172a10030e022c5401e008007f70cec5c80043670bc004208006412c57b88086081a6810001dc809c08051490028dc801201cae0002858c4d000fc0801c730045d8815e1672cc001c57495c001a02665000821dcea400440823f830000d4800a0805d950124b0802003f190007e0c745c00182cea44001c080015db6d36c800208017e9004028805e0801ab100168c811a08028750037c8801e080035f0688bc80200800fbb2f1a4c805802d8ac01ce0802c9307db50839002dcf0000602e9140032625de000160401ac000808021b503cab4800c,
  0x800b8d035a0c85700800445a73a6c80ce0800049080006503a9c1000a1f2eac001a080e7470036b8802208009eb0f2334802a0818ebf0001e08080ab84e001060800b5d03710481340801b371b4f248004080049d00816c8032080071f3bab808010025e6000200ff6e0003646c2340036042d780028076cf80054080010d0143d0805c0823bab00104880d8080010f4fd5a880541210c00004021b5800cc0801709000ea08020080083f0079a08204080220f08a188815408003c700591081d008006df978f50804608004cd00afec801e4f1628000808000d30182f8803a0814a950006cc800c05574c0038055394010004163401fa08006fd00354881020800a7f0022dc813802254c000c0801b7312100c801c06af2c001e08002cf006978806c080005908c610809c0803091000498801808053230003a88024080358d0006c080440be678001047c20801f402a07002581ba280008e,
  0x36b93c00700800f67003054807e080083f0629588032080016127590c801208037ab004af0804c083998f00013880780e9da8005a08004813a6ecc80da07e1a0004e0800f4f13b10481b0078a3400160800a1f00ebf8801e1ba254001a8e5b9800042784c0003654077400242c0064004e055110009e63685c01c079f07401e6089c58001a080010709237480b408093b50073dc815431fe84003c0800047061b0c805a7e5658004830000036ece9880aabb67ec000a0b5b0000742e6a48005217bd1c002008bf0c003a01a04000a81fb6f000844cba08007a0b85d8100000480d80c62e29000004802a1ed1b0000c0829233000298803008021970090888028080094f1164a8802c105c1000420803a1f00076c800c080057700859c800a083810700006080385fd73000040834d6500004880e402346000d2,
  0x800355010e408034040998000208107a10028ac802803315c0042080112702be00807203486c008c05f41c003a080028d6ba3f0801808bafc100006080320772fc0010a17f84000c03425400080c9824000c029a94000a0803c710003d880140801e6d007de0808e343b6c0026080059f00ad18801c0873c0006608008e100303c8006080002f099f1880840f97e0008c07bfe80040234fa800140870e9d00002080d0103f8000c6081bb5d001af4850c07301c00340819d8f00009c81f2080958f003210800c0800565472f388092080014b123c5c80902fdd6400302465ec00164ad498000e08001a508002f901292d003408013eb00b3c48020cb812c006c08006a160ac84801c2d1c74004a08058a9009140801209d9cc001c4b62dc0056037508001c08001f7021f008006080028d2bd0ac80483ad004008008039bf02ce9c8018,
  0x8aac3403820b1408000609d6bc00020800bb90033b8803c031330001e080ad050004c4803a08011a102eec0803c0801085002e0881e2090e2a100001481ae080017b15c138803608ed1c000e08000e31b7de0801e080044f04c00c800609be4a30000088012080032b080059300964500160e35c80024083b5cd0003c08086d03e7c00463f78d8001a40aa4c001c0801a930017948042834c1803000800175010d2881ce0807aed005934800e029a800024080337f003d588012069e14003c769bbc0030080051b007c9c80844a843c00420800b7b2ba1d0803c080229f0008d880100c2988000808085a9004c58800a1b0aec007801cdc4006e080264b0435888016a74abc00180800241392bd4805498b9ec001a0800e3b0519d0801808002ab1873c0800aaee60400b615adc002b8080999500041085ee28c94c00100800611110bbc804428739c0006,
  0x80164f0ed81c803008100e10012cc801e08000c501abe080020413ec00280801a170cd58480263d9540001208000df08000e52b35a5003a08006f10909d880ea08078530004a4803e080f067003c88806462f31000b0330130008a17615c00be0800199786c6080ba07afdc01b2080ceb7001f78800691966c026a080385f072068801c080030100d110848c0812cf10001088012080019908001cd00cccd00da0802b3d0134c0802a01cd6c001608032ed0006c0802c080043f40dae88004083846b000060800808039bb00091080c60363ac00281fa91c000208009f5cc187080580bba4000ae0805b490023948012d0df400036080187d001344801a08003f5006220809a080313900e8748038592b94001c6acfec0018080051b807e04804208004451d13f080020802ec1002fe4800c0801c55012404808a16ada0007c08002090d453880120807dbf000fe480240467f40192080085f01051880bc08a87a90000208132,
  0x80a59700db30801e080229f00dd3480c60800a99008b388050080004308001a307884900c00801faf003c688154080195b088560806cd7be7800a4080032b2f91408078086596b0000708118180002b0d76a08018109110015e28f2ec001808002410a6624803c08003c700f304802415508c007c04ddfc008a085228f000348800211555c004256a9b000660809f8f000f648094080a32b00b3048050080160705a0a4804208de38000a0820b97000234803c05f9dc0012081d23f000288837227111c0582080141b0f990080180fcff0003e0810e170009c4800a080003b6741c0801e08478df00003c80081c4adc002a0b932000484226f0000c0800de70644c88012098b5d900001c80a80296440082080b0fb00078080260801f99038bb4809c087ce5500002c801808002ab12928c8004080026b018c3c80080800d7900ac6c813e8e5d8800be0800581012edc80fe080110b0029c0808808007d36f7cb0829a,
  0x8004630097f0804619c164004408001df04621c801e080007f268040801214179c0106118410003608006550039fc801e0800925009c7880060801ec505f58c802a08023d5004068803e0369f401d4269a8c058e056fa8003a0800419004ecc801a0812e470012a08046080d9730028a4803e0800dc70ccf88801c0837bcb000120806818ec30001601fe9c0012baf8400042030cfc021809098fd00001c8096086afe1000220801812f3b00004053118006c0800f170946b080189a18e000240809413000258800e01e9340046081641100027080ea080b3ed0023f48050d1800400cc0800ae70ae30482c2080be8b0026a0807e08445e500008480080800305080041b01e05d00640a0c8c00320801777226b2880160802a550b790c8056119bd0002a08005e700d54c801c08005cb0257c4815c0800b570367d480742831540262082d19700006080e00800e4b00572080a266e6440016,
  0x174cb000120805639003bd48010080018d04c9bc803c08001a3a313c48012082e3000060806901003c84805408047b1001d648048080103f03255c804e080199900123080388b9a600496080083f003ec4828a0801505110e608064080f17500238880060800b7b003054810a0811ed90001e8803c024dc000280a21b00056083b1c00040802d4d006294809c080348b000fb4802008047fb0348ac800610c7f80052080232f001be480141c9184000a8347f800b40800025074e50806804e9200078309310002e08005810246e48018081afe700098480562c73380052080170f026bd4809e4f54e8009408036d100c870810e08051f500090c842608017630a51688404080ca0900698080340801475003228800e3696d4004e053da0005aadca4c000cb13284001e080015d358da8801c0256e0002a080026508002c504f495002c08149db00068c80163e4018001e12870c003e,
  0xd56a0800200800dfd04da98801e39b56c005e08000e32ebf6080380ac130008808014bd15e820803edd1d5400580805e13014d8480180800095080015b1969a5002c08034e100f074802808105190010ec8036080007f116a90803c0801bc50398e880240874ab9000030802c08000c5080012531c589047a39859c01da17a1f0004c6b1e88003805bcb800287dd5580092080033b00b57c801608008db023508800631fe540006080aae90043b080900805c7d012690806608001850159b480d2080000b080001d3fdfe14096034bfc0020589144004c6fa95c001e08030370007e08038080062f0241f080060803c1100224c805408002e70a7a4c801808052970034f48016080007f357d208138080359b002b50823a0d7bbc02001bba14012c0800e5d00b1ac80dc0b83140176086cb4d00004080d207cc9c002a876b0800961a9f14003023fdf400700fb7fc00020800a6f25b66880e4,
  0x15182c0064192c3c003c08016d904e36c80860953e0001e08002c548ab1480280801d7d00f27c8096080024108004ff01ad4901c4080856d000620818c08006a100bc9880840eb240004e09ecc950000148022080028d044820804e080085d92c67c809c0803aa900051c80d221b2c8001a08025cd00160c804608797800300806ae100eec881140801597021c6080b6080b8270009c48028080427d000744800c02c8ec003c0803209007f14807a080214914be208028080016123ff108026168a9c011a080084108783080940831b950001088008228008006408020330172508002ae461c00100805381002f4c80c81baccc0034dd3e5c0078080011b016ddc80360311b80014080023b007b108010080a74d002670805008272fb000910801c082b97f000cd8800c05622003c20800a610a18ac84c646881000b42571a8000843f9a800122f191c003a8c43c0003808009353d8cd0801c,
  0x11a16c00300810cff001414804e08020ff00adf8800c0800463007c6080364b063400b203c450012c3381d80120080006b0263b8804e025d4c00b0243d84005e077a00005a0756cc01b00328d403680763ac0028085046d00006c806209c24800162730cc021008008f50a9efc800e0818761000ca08022154f5c000c10000590e2c5c8048338154000c128cc400260800de50631908042227884001808507b90003448030080307909dc9c813e01e4c000d8081845100011080060800a63407c0c80580813bd1002874802a08000f105fa00803c080025702d07880c202361400400800b89001704812e082cc8d00066882640a26a0003a080081516353c80620354880010054648000608003970106bc802c500f74005802b08c007e041778020c0802f8101a060801016a7c00072021e6400020801f1b00d1188036,
  0x7167400b475c13c050e028248012801ef2800be0806c050006cc82780ffd94010013e74400180cb604001a08026b3014fd88028025ab8004a080085900484c8006080ec4d0002188006080011b600a64803008003b3090b748006a94a1000186c47e0000c29b8f8008808000c7acb6d8804808217e7000588806633357c00141d465c001c08005514793f4800208002cf03c24880060800083172f64801608013870044408020038800001c08054e90003d880d84a2c680128044bb8051a48669c026c08000b31c9e2c8046080dde70002d0802005869000120804eb300b50480046092040006059f880018080003b16e288805a081460f001c2c80aa08001a3024f80801c08083650022c88044080c5d70001408036080227f05aaac803c04fb34001808000bf0a9924815408002ef019e6c802a080037304e570802a07f554000c08afa3b0000cc8008,
  0x8049e100607880140800b8d0021a0800c0801a211423788016080013d0712d4803cadfc3400124d3280000c08004430067388096080285d062e8c8026066a3001900800bb988b03080fe080dde900014c803c0b16a4006a080005320c718805a7efe6400120802195000bd0801edce534002489c3ac008608000ef87e3e0814e2ea79c056008b099900007c802208072d9000d80803205ea8c00160804e170003f080260f691c003a08002814524f080660807dcb00165c81be0fdb5800180369f800126c86e4003608024cd003b98800609115400540801b590068cc8042d63f30001c08006df5455f8802008003cb0246088028080337900430880c00805441002a78800c05c430001816d8e0000e022474000a07f230004808013f3000ba0801ea0dde4006e08052b1000718802208022750c267c803c0320f4008c260cd4000a59dea00002,
  0x80037703d88c803c08043cf0113d4804e0800f590820a0801c0801d1b00e47880b0080058f606a18805a080179f02186c83820800e712ab1f08048080010d00fc00801a07ccf4008213a71800320809c23000244806c08bf71900003480163de1e000542dadb8001408003d104efd0803c0813e310034e8804c40000035b5680800208033fd001d44804c0b46240014081208b00059c802e13b12000420c3d5c005c0801367000c8c80061bfbc800660803991001414800a08202070014288002080116f012a9480fc251d94001808010930087f4807c080032b2337cc80020801aff09599080d238680400540802c87000bb4803c0791ec00160834f8d0001e087fa0525740006042520000a0805fbd028704803c6a88dc001a080037768caa0800a15ddc40032080197906ca588030145768002e08019a9000c24803c0809fc1006bc48050a840dc00049d923c001e080033707a3d08024,
  0x45e120002e374fc40048082634700042c80d8080079f02daa4801812fc24003208003f10b47f0803c244d3800a208112210007b4814808002a500c9b4811608001f7305548806655420c002e0800eb10135f0804808000bf08000c1433141002029fd80008a10fc34001e2f34b000700d371000329c20e4003408006f700242480ea32fa90019a0803a150034cc83d815ed7c001c0869eb700021c8012069150002c512f080064900cf00006028a9400381a797c01ae0802027005868801a080134f389f14803a08003d7008670809603eeec00c208009eb0690e081480808d0d000c308012080010108002e3017c05001e4061d0000e081aa730011b4803a0800c8304c4a0802c085b1470000b88004080040f00d2c08006349c1400440800a933e27b48012180000b4cecf880520800b650060fc803c0802d710108e4810e095fd003300807a1100615080fc080de3d0001688002,
  0x2ebf1c0004080327703e94c8038143f84000a1293f0010e195d5c010208035330735308050080007f068210809a0800359bd3dec839e02e0c0001e0802b970252148010481a1c00241d9a84003c15b2ec002a08091bb000f30805008004d5003df0839a01c20c000e08021af0b0320801803aff0001203b54c009a02245800140846b350001d0802e01c41c000e17de98002801a988001e0802ea500051c803272f5f8014e08038cf0105b4800e0804513038330801008000c1080052f014431002a0800d2d456ce4800e08001cd010d8080dc0804c01000948805a02b17c01041114cc022c0ed1d40012081ae5100021080324874e4001004abbc006808001250c1e8c804824d27c00d608192b500030082d8117050002419226800280967959000018802408006830526b08038080748900500082380800493010e90800c9e1d08002c,
  0x819b7d001978802a99f40c006a08001390309908024024228002c080e453000610801008002c5006c90802408010fd43fa588014b3132003d2080160f04f924801ecb74000036a05ea400100809efb00060c80b6080151f000c588036085999f00019c80580885883000024810a08013d910fa788088088b180018080006b03a128802a06912c00120206a000320bcec4003408006ad00fec4804408708b5000034805408008dd01d02c83d208000e515158080700843009000060800c087f3b10000a8806c0800a6f001bf0801e0a868400020b5a5000360800185060de480520466e0001e62f55c00300800f9500423c800c2cf22c003c08000434df1fc806808395e30003dc83d20800f53004840811e08004d5042c54804208089ff00e400802c01e568002a2180a4002808008bd004c2c800c0801ecb00dd94803c080067901803c801a09cdc0004603174c002a080d217006ea08032,
  0x802327002214845c0812c1f000b7c837814097c0042b848c8006c25980000440800b573b30a8801208007730e5144800c1e3afc003003b3cc00421aec28003602e75400040b8d4c00200806fbf00050c802e08021850ff8e880020800fa300520c8006051f380040081f5790012a880bc0800151484cc0807c0801b4100e778801a080b629000a64805408002870800455009825002208011e7026dd8801a02d04c023808084f70004a481b803aa9c00304c8fec000a08176ad001fe0801808011153786f0807209d6def00000c803e35e850009408005571cf3c880a40805e730149e08282101054003a080032b00fa0880141c0d00015a4b207c019a089bad9000058802a08043690223e4802808072f500855c803608016330051a8807e08018770016bc8048081700b000bc48044080121d2ba3a4803a0805d7900198082a0080014b1f8240808c6a4bb80018080151700ba9880120859bc7000194804e,
  0x1fb4800c60800d2b01a4cc801a02efd8000608018b30014fc80a60ec22000180800065080006b3a083100060a6464001234a64000420801093005cf4803c2a9f9c000817b2bc003a08002f501e3c0800c08c1a80048080615b0021d8800608151bd0000b480b4802884004a08001190a36f0806408000c1080059501fc69006c03747001ec08000170e53c8802c5173c0011a080277f0063c4823e080020901af70801808573ad0002a081f80ca5f001d408324d1000078800c040950003206b074002e0811695000390800e08001af354464802a098e00004208003d70a26ac804e087f8ad00002080041d677800c8080980500ec088058658e48004408001c9028450800c0801367106918801e1f8e0c00520294d800260800df334489c802a182fd800300800db71762b8800c08003371a2400802e03a3d40032357d40004c0411a80026020e3400ac,
  0x800c411ae0b4803608001df008260800a08001e70f11ac801e026190000e0800abd14b58c8010b9fb44005a0803b5f000a20807408222c10003e8801e3f1e5c001e4800002b69d10c01208089390048648084080028d20191c809087f304001e1b38f80004080091d016d108020945a70000a844dc4006e0800119080019117a5c1038808c1f001ac33a3a80106cfd70401ca080021d007f2880240808f450001d080663bea0c0016a8d9f8007808019b5001e1880fc41caf0004e03f99c00060800935047328801408000ad08001254453c10006080014b00e4dc8006872dc8003a56cf7c005a082206900060080d20800233803394816208011a50015a8814c08038c5008300802408024af000b188198122108012c08027b3000a308010408b1000902a969000f00803d7b034c50807a0803d6f00413c81c20815a910003e880a2131ca4002a5800002cbb40ec028443790003c,
  0x1bbac0002080049da90ed0817808539c500012082a84a3f5000163a28ac001208342e90006c080240801f9701fd58802c06b3e00022080098501fadc80781000ffb00285c8038080136d000fa4805a038288000c356470003a0807591000534803c3bea4c002009833c000a0800c3103a110801e33255c003e0882bc10001488064080033d064890800c080133702e5a882ae08066c50114a4800c080091d002464813e085e89b00020880a20812b110005bc8024d3865c0022080065b044b98814c36f500007203ca3400220c748800501466d803ae061ebc00403c14ac00380ce429b000004800a080642b0105d8808a08000f1080035f01745500060803bad02ce0880024061a4000a01b4e0000e126bd400820815d45001980807e08009072c793c80300807dbd00050480240807d3f00042c803027cf84003005de1c030c0800337113eec815c01d79c0020,
  0x11941800028658bc001e08002872bf7c880040803f0d0072908038080004f062d408076080152b357aec80ae080017b199188804408029a101e3708186a8c9c4022808001150265cc80c0080715d000e8c80100802f4b001824800e0801915009368812a01e084000608008bf0092e880144cc2d0045008000fb481850806a08020ab000ef480ae080001f276c00803c0802bbd001548803008008f500d63880540808447000480801e08000fb15cfb4803c794afc0018080015b08001a305a36d001821185400120808ce3005f28803c08500930002d0800c08039ef0603a880200800b47011c0880049c68d00018080007108000f1033e41000c0804c330039788026080c635000d3c805a11b4c80028081012d000d38800610568400860804adb00044080c608016e111bfac80220801d09015f308038080398300938081600b1840015e080061700289480120889a000a20ce493d000004816e01c1c001aa080059502804c804008026690179ac800c,
  0x8001150b49d88014d9de10000a0808c89010b6c80ae08029e90444c0813a0802a6d004054802a01a7e800460806493000d5c804e080038f111ab081464e80fc011e16e01800483c3fa80008178ce8001208069c1006d3480660800419127208800a080490d02565c8032080018504d30080180825d3f00025080401f035000920cc6ec009617ec00003a2aa9d401140d7304003c0800c25360fe48072027438018608271e7000f9c827808003ad67c02480240231a40012146f200046052fa4003e08002bd0a7f088018080486d0027088024030f20003408c8fc9000018801408001bb00f79080c40c54a8002c0808477006bf0801608a36c3000084801408458a70000f480ee058c8000ced7011c001008f24ad000024815e024cf802081f9338004408007b50031308094085cc8005008005270043a88012069cf4000a08004d50fa2f0803c,
  0x8000b59c15dc800a080119b00105082d8080e545000d60804c332328011414a660002c080036d06410880d608001b1080025900a82500140819b6b00023c802e051168000c0810b7d001e00800e080453100043c807e0800b2900a6b8803c161a70001e0804bd900033480e80ddb2c02ee086a1050000488032081037f00254c802abecd90009c0804fa5016058803c080008b0272e0800419009801f882de68010e082a0b500078c80481cd70c002608ec449000010800c086daf5000028801208015291d8dcc807e0800853a82e28808a083e839000074801c09432c000e081ab9d000110806a0810a1100102c80320801d1b0e184880301569f800280b76a8000e8650b4006c08064f9001e14808a02cd2001600547e000fc154638015e4cffac0010d6614c041c080f48b00067c800a080e611004ec0800c0800047041928805a0a980c000202f050001212052c003a,
  0x455fb00198cb4fa0007c08001e708007ed00a63900301460b80224081b1b50013008112080062301914c80027a1d780064081d30b0001b0800684579c003c086def50001a4801e14a690000245c76c009c08000c70a02d480fc08064c7006d4c81e0081f4c041e08002f5008b2080140d056800040876501000030803802f380001e0af184005a9fe2d0000a08012b500a46480061684b000a4049e88001c8da23002305d71b000700800af1003c9080360825d65001014800c20574c009808072cd0004cc804208023b10008d8807808019db07d5b880060800fa700308c804ec77660006008014210270e0808e21447c001408004b10abcac8028854454002c0bd4f400280800b7b003bdc81800800e6b02391c83f6081ddd30010f8800c080001f0fc7e0806c08020e705bb48800208003476686b4801e36f1d8000a3e310c002c04c3fc009c,
  0x800409007d80804e08c77bf00001480b808008412d153c81b80801633005a9480e20801d7b022740841c080031d123308802a08006f705e8ac807c08005bf0064bc805a08008dd0af9988068038ca800100800a57002e9880960807e6700bd3c80020f0a2800460289ec0068b5030c0006084a707000280803a080ff65000804801a7f7318003a080094f0050ac80062724a8005a08062db00033c814408087bb0035dc805a080009d464598806208004a30bd7cc804e0808fb30008c8801608ac6db0000b480b60800757016510802a388454003c0a02dc001e0c0ef800be08000e51f9a4c800e0ada500190020bb000d8080207705bb0080bc020e48007e080254302479480e8121164006c13074c005c08036ad02bad4803c2ae91403600c9bb9300000480d20935e83000010805804806000960800655162e7c8026080163900ac588040080789500d938801e08016c31c84d4802c08064390002b480a2,
  0x80f40d0004d480240c1f140014952de4000a0274f800360801feb000984803e080710501054080048f9d48003808006bb015f68801e08318d7000794801c2595e4000208005570398f0801e0810b130019dc808204f650002003581000e20800293a08d5c80063cdf80001a16042c00640802719004e0c800c08421cf000084800820a65c0040080a6ab000c0c810a0892c770000288106080ce51000ccc838641eaf0007606d8cc001a042af0002a2593c400480fc89c017a3e37f8012439b1f000e6080107b2007ac80102560bc000208017270c2d80801c0f3d38007e1dcc7c004208012713729188008080c70d000998804202ac04001209143cb000010800a023d2400240800fef003d5c803607b288000608005291729d48006080017505199080680800d2b21ece0806408002c5895e4881aa3a5cfc003c02688c0026,
  0x800aa942df0c807e0805a4d000578801808003718752188054021a40001e0c1b7c001008008dd01aae480260274a80042028d54001608000c50165a8800c0801d9502c9d0805a0242f40080081eb2300033480160801a032349f080f80800b9300c58080901a40e004a40800655021fb881ce082fe3f00004c815c080666100088c80160807d7500298880380815c190000c880340800c5f05e2c080200812800040212100000205e81c002a080011b0800265016b59002e95637c005408060d90035f4802a0440d000ce080246700071c804608041ef00ceb880181476780030080385300cfd8801e0820e2b0005ac80060801bbf00add0802a080018d00b694804e0800611019920801808003010146d080bc081bc5500093880960515a40082080002b08000df77b669007a08017c900dbac80940ea5c40350088d2a50000ac81681d230c034e080007f0c23e080421a9ce4001e08003df015fe0801624d5cc0024,
  0x488bd400e0080a4ff002b4c8048038414008a080014b0800233022b110046b1390c002a0802e97005cd0802c0800425013928801e080546d00fd3c800a08021950097c880da087224005a08058d5000440804605613c00620844393000050801608173d7000bc4808c0813c4300037c83ea0af03dd000008829403d490002401a51800520819fc9000b1c802a2abc70001a0b377c002206b9e800cc08421ab000360801e0803be300627c808402441400444acc24001e080060d014128808808037df00607880120800dd3080ff4802609af8800642a20100018080003b434fa08072080003d08000d3043e6d00480802bfd08f55c8026080fe0002e082202700053483de34327800aa0811be700262c85440802881093a74800681de600018054d500074080013d0fc3e880040800e0903c6008014101c480006a420dc00280d4fdc00202687fc000a080009d0242e8804a,
  0x4cfe0006c08003710042a8808c795970000c03509800404ba4e8000608007eb0d8234801208046d3000f1881a680866c00c011653c0024030f640004083a2e30001bc800628608000240802665002dd880e0080097701d278805e046b3c06cc1142f400140f2e940064080011b08004e1030745002a09fde00008116030006a08054490186fc801a0874d7d000158809a108dd400060d49280074027a600048081e7af000170807008002570079b0801e08017a50a5f9c80360f1ea8000e08000e3080012519addd00347abd1c00380800233042e8c80de0e220800881275d8000c55bbd0002c3af11800585ca0780242d7e81c01f61acb68012c7c206001980800db703bb50803e5195d400c40802cff044d0c80b6056a4000221c1ea40026080b11d00317080063fe05c004208002390132a08046,
  0x806c6500d86c80ba080187106cde08014080146f00a0288084098c271000010804688eeac0008080335b0008d4800c08001fd080022d010215000609f07000240a569a9000008801289893c0028080e16d0055d484340801c990c09ac827a167958015c0801b41009ba0800e03499c001c080374500e1fc80060800017108000800e0800be9002ce4803a597270002a02d864006c080011b65d204800c081286b002afc801a08679800463c1ee40032082c61d000868802211efbc000854d97c006607928800300801733002af8803c3d5770003408028db000d08809e03c6a40082083a747000258809e0800a6f0078348144080401b00133c84360804c57017a488284080028d0502708010081a26f0000f08014cc52b8001c0800557012a50807a0803d0d01c9e4800a080082300d098800e138b8c0040438e3400200804ea1004114800a0db2b8008607dc0c009615ea800010,
  0x81c1ef000bb0806a0c347400140675d400a008008f5008dcc80840581340084b461d4044002684c01d42855b4003408010a500a3148014080085901148c8028081d401000144800202abd800040c2f7000140800527045c2880464f8ec4007408010c119eb8480ee031c380026252f4c00520801a11000b2880506c7c18003401b000001a080a2910049ac818039751c00b80802333009414801e06d6e0000e112da4002e05d88800320802a1300671c80100800d0100377480300a928400420801e9511b14080540800239760848807a08005e7073b4c80a60801343002f58867a1af9740040057bc400123503400020083b401000080800a0800257399654801a04bae8000c080c9d90013608034080005907b0a88006080058130e76c80365052c00006080030502ae4c80540a0b0c0042080020900b59880480802903003e588072,
  0x8000bf080022d0141790018081fb5f000198802002d428006c01b730000a2516ac000c029c040012080009d0586e080480800829015e10801a0803379013dbc805855e78c016a0825015000398801c0802dc7037fe0800233bc24004e162f40005a08007e11f0654804811d5140012080048b003808806608004cf1104f480960801b910069a082be11a5b402e0081b64f000114800e18e128001c1f6350005034931000340801933009fa8803c0801b3b00db9080120d26cc000803323c000408004cd03f5dc804e1c27f8002c0800a3d024ce0801e02ec64009c08000fb01d25481ae0801fb5110c10808a080063d08e7f480fe0818247000c4080122b91d4001e2b1f6000840809787005638801007e9d8000e08023f300127c810212752802382793d8000207b23c005436ef3c000a0800b2d5c07788006080b4c1001eb4804830705c003e,
  0x80010108002870a7879000aa17444000e0236c800100800083080015b29b6990054080229d02dbd08024816ca8001e080016f08002b3064bcd003002241c001e0939f0005a0203f400fc08003fb167de4813a0d59b0020e042b9400de08199cf0003a8842c080151f036f608050348dc00016100003b3065348008114fa400220800509025ec08026100016111daac801c080006b080017b2e6e55002008024b5008564800a080023300e508803801df48000c080003d049de0808408007d30035a880600805675014c18808e3de5dc001408165b300044c803cc2f45c00047a2f44001a0801675002120800c0800295a23b388010297378000c080c9050013b0800208005993127248012080038b004268802a0815cc017e0800e7502e0c880380806191000a78810c08000fb87fab0864e060da4000c0809d5b005b8c801a01c2c80090100006d22a1988054082395f0003a0802e083052d00009c81167aed480010,
  0x80353b007bdc802a0800d0300260080d07fc620002617587c001808613f30000ac807608075070002e88030080891b0006188140086ed130001b88450323438012a0800cc71ab1f48024080122b00600c805a08001fd0265f880240a602000fe08003d1003c7c807e0802e37076cb88102085a51b000034803c080193100cd348024082f1cb00007c8024084c82b0000a4801008003df00747c805099e06c00903e52a400100802d49007c74805c0800dcd02d814801e10c088003a0800be905184c801e0801da70b056880125c9d6c000c080015d02e20c805405709c004e0543d80020080c42d005768803608005292c34ec82be081a0f3000730842c01b3080054080010d050cb080f60800fd9003b2c80d60800a8100154880320800a130020fc8052a958700092173cd4005e08000b306639080440802e5701847880123c6284001c5ea1cc001a0818e71000518802e080014b08001a50c2de500800d385c002a,
  0x8007dbd3d2748006084216d000060808c0801c3d041288803c9235f0000a0809ea100149480aa0801ca30845d8800a0854f71000054809eca51180034053eb000143e84f8003615e4dc00ae08000ef026440803c08302b100026880ba536fe4011e034cf801040801d7d04c91082400801a11003d90829e07be1c00da08020c3001be080a0b3172000320808f5300c50c802a2dae88017e59886c00666013e000240800101080026b074479000c0825fe5000180809808008a509d0708010080014b024090801203fbf4004a12a14800880806949004a5880365545d4001a1b4af800ac087969d0000f0824208004d538b57c813808010af01264c803406fe4c007a834a60043e03b254008e0801d5302f56880140800cb94392e0808e0800cb306249c800e0800959002e4880163b3274002a619818001a0c3f34002804173c00240800955007e248044,
  0x803d8500976c800a0800c25001e48802c08037c901f0c0801c08e2f6f00007880fe01e9f40012080363b0046d8802e080146b0306b4801a145538007c12de60005639393400b4080175d017d14809c062c14003c08013270065a4803608069830005b0809682f094000608000f10183f8800c0800e710d7f608138045110001803f8c000100800013080017b14bce1001208017e1001adc802a1ba188003c080c385002550801e080dbad0003e4803008001d301dae48044080015d08003d703f8cd0016080410900522080060bf364002408005d502ffc480aa5550b80024b7d9f005860804a810023f4801808171400420801c4f106a108072062d3c000612f540004e051f8401aa08007ed0260108006c0225c0008d9f5d40030c1dfcc00160804847015948801408212650000808016ae186c0008080a2d70024dc8088080012508001f701cf15004a07b6e0011e086f60100006c803c,
  0x806bff00ead8812027f2880024080007f06930080261af9bc004e089c43d000028803c0800071021160806c81912800406f388800a20800017a9eb0480f008002b34fe11481a004b2440018b42e0c001c0bf28c002608132af001270800c1a33180084025b10000a08064a300159c800e0803afd004ca080100800c6d02b740808c081f11d000e988022af3ddc001403764c006a28a538002608001eb1fae2483e8097836900000c80782dd9d4003c0e2764000808f53ad000014801846315400102800003080009d515f7d40b6080c0d7005ea8801e0801d2100c794806c3b2784005a02f1700016080028708004a300e94d006008007bb003fe480784d2dac007a18088000641314d802bed74924006c0868bc001e08017950b1468801e09171f100003c800e087187b00011080ee59a53404bc3d4bec00260800bcb5b48d0801e04c40c0024,
  0xa0fd4001217d33000260da50c006c080f6df00244c8028080a987001ee48054086e83f00002480480804ce10004a4800e08046df0008a8802e081972f0003e481b80800da30022848294080010f01a74483600239140036a3ebd80010080065b052668803631c68c00120946380078080003bd920d88054226920001e2e5eac008a10683000480e5a40003806a270001c0800eed002f28801e0a6224001a118fe8002e0797ac000208010fd00f338812c784c30013801f4800058126cf000da10615c000c03ec140016080073701ca88802c081c73b000e80804c08010c1050fb880361471a400066c537001268d7d1c026c08009d90024bc807e08001cf0aea30801c03a2d8002408002a5018b10800616c044000608016af2c37d88062c56d8c00280850abf00006c837208000650972c0800e0802e0701c9ac820e,
  0x6345c0001e080173304a8bc802021efb4004602ed28007a08003294f913c802e01c9f8014408613b5000060805008000a708000c1438a41006c1b432800b4176c00004602f5d40062a078f00004080004308001cf0b068900140cd4800148080038b034a1081aa02d5ac000c4d4054000204ac80000635f29c00220818b59000450856609fa840006088b6e70000288018080ace70002d8800624679c0082ba20e8006c080353b0011408042082fde90000cc804e08000c1043320802609ebb25000014801208011150bd890801808023dd000680802e08002ef01e3b480020816bdf000fa0803c08009f7cff2d88016080007f3041dc8150d7f52c005caaae9c00723c8a40002828fe30001a52252400185172d40064080011b080044f0206c5001a0527b0001e08006f706ae148030082de0500034480420800151041030803c1d8b28004608474bb0001bc803c,
  0x80049d233b28805ace7c7c0022456450000e0a0eac0042d604900036080e3c900018480480804a030028cc80fa01c14000720800c6d320cf4802c0b0d14002811067c002001ddc4001008014a1095a24806e080009d08000fb02fdc903a22e1d8c02e2316bd00016100000d2bbd44c06850dc4400120803b5900f5b080248033a80018080089b001f4880700819085000498801808000fb0367f880b002d6c8009c96d6100046080029300e31c8026080253d0034d880040800e75004b30800c0801ff30750d880180dd868001a080300d003a04804608004b13c19088012080078b62ff1c802a064830004204923c000c0806811001f8c803c080758b00044480e60810cd5000fb081140800c91002a88805e0802e0300060c83260800f0d006140823e0805e2b00042c802a080010102e170801a1f6f6c001c08001915f8f44800608016bd003078801e0800d4f00192c801e08013672071808060,
  0x3a644000653764800e60801fe1035bfc806a0800071549318869e08681f700002c8028080386f0036fc809e02fa70005a080020bb518c4805801fb6c00120800e5d001038807a080005308001614543cd00040802a6b00062480540804e2b005f0480145458040022122478001e41b2540078081b77500024c80500806e930057748066080161502f860802e080510d01a16c805008001b700977c80040800167080026502e225004e08148c30000c080800800a13ac6fc08064080002f08001e72beaf9004404bfd0002e04008c009cc0bc64005a2131f8002aa3d7b40030080011908a354801402bd5400220a69f80044080006119f30080960800f674b640c803c08033c100158c805829f07c01d40800c3104a094819e4b4c3802d00802077001d58807808005bf3b8f688050060c8800a80f2be8000405ea40000e0cd97dd000004801e0290a8003408005d500e88080e0041a40003c,
  0x8001fd00c938804602421c0042032718030e1e3fd400cc18300404f62e9c98002c0802fdd004db080403bc25000420898d40006081719d000ea080300a134000260803d330048bc8018081bd9d0007b48064080efad000324804e2f80200014080995300c3b880c439bcd00002080187f02df8c8018080159b051d64803c080095f001bac80e208040910003c080f20772ac00be0800e4b5c1c6080620800293c506d4803a08005e7002838802a0800d03001a7c8054080032b01e8f48026080098f00c52080100802bbd008dc080367f46ac010408003053cb34483be080002b080061f0773d1002a08005a7058014820001b19c00461176900026081695b001c94806052130c000a079170003c1d67d8000240211c003a065760009cbe4d18004e3ad5ec00202807140046022140002613f30c002a24bf200036080c2930060448118,
  0x81f83b000194800c080002b080005305e2a5002a08010c10cacb8803c024c8000300ebbe0003a0d3fbc008407c9d4005a36a4700020082b925000070805290d8540014080011922d614809c16d4c400cc0846bfd0000c4803a080044301c9e0805001c10000600842c0004601eda4016e2af498001a122f3c002aacea300012080079d0078dc80720800ae5003cf88010080019908001b113111901580842a970001a881961e4fec00e00800f4d00154c842a080064d03658880200ab9223000008800a0801c4f024a5c80140802ce9019d74800608f41ad0000108022080035bad03ac80240989aa3000024802008722b100010480520c09c001322baf94000208006df03f18880340800d4f001fb08062081cbe300017c8016d69c8000260800287034abc810e0805cbf001e28801808018c1015968807c29a5d00048d000200030080103f06390080321885cc0046590f70002c,
  0x80013d0800529023a91001a0800a8b158fd48012c22778000a01cb0c009808cd17500002c8024b2690c002204321800360801e2f08ce14802c080457f00061c8010080a91300063c802a0804bb30220b081340858880018273338002e74675405f608028750365508022080050901fddc800e081196f0008f0801c2d91c8000e18cafc0040102f3c000e1c3480006413f1b80026dbb5b400460801393143520801262f4fc00c0a62ffc001e08016ed02df00801403b768000a080040704275c804e08005cf037ae8803c08004550ba4b08122526d6c008e080037300c7b082ac04db6800bc087a9f300008083ca080a5f700195c80b4080684b01d3ac800886171c007c08007cf00a3748042087ac8002a088260d0000cc802612aa4800340800337821730800808076df00442080a22f4f3400580803b89028bcc80025693a8000648b0cc003c,
  0xa6c32400ae08000e5080033d02bad900fca7b160017208025d9002db4804a0884a010000f8804e2b351c002e08000430800151044a910050081e7b5000fb0802eabdaac001a038a400028080098557747080020819e8b000c7c81a208029d5095538809e08028d90381dc80dc38f30400d48a2474001c04d84400ec080dd39002804803c02f37402986ba2dc000608000a708004bd039e29004e4907c400440c42d400be08007570d978881b00802d490017b8800801d85800761f9b0c002c0373e4005a074bc0004608003fb08e68c80ec08034bb005134811408007f7004c94800402cab4001e0804549020af0800c02d4380032084bdd50001f4804695edb8006608024cb0017f4808c2cd69400a0083525700014480f208055b700052080c427a8a801b2080dd6900142c80be080962f000b8881fadaf05c0154080327b01415480500875b40180bd5f8c00d6,
  0x805f4700786882e6086e8a50001ec811608001bb328d8080160801c73067bcc80ec04d1d4022008006df5262e4800e1954a00066080035b166e948036084709300008880a608002b30b8434806c0803c1100720c803808013f90aaedc809442e4fc002608002f90064a08030080944b003f808006047a64004008043390004a48036080bd190016c88008081082300219880ee0d296c005c1b100c01ce08a938026454c5800120080158f00f440801c07cb78010e08000ad08001392833a500962844c00012080062b015c2480ae9d0d4000062413a40056126ea800823cd82401c20800b89010b00806826c1d000d6036da40008059d4400302fe2bc002818dca400740985f400100801a890b3cf48174092e5c000c028f2c002c356a64001e0801bd10014f880180dd9f80172087929b00002482c4080029504059c800c08cbc5100006c8020,
  0x52d6a0004270f6d4001408001b100aab480400a2d78b00000c8056080092ba6e758807c080540d0033f081340759c8017e0800167080027707c4f50300080094f1488e4800608015cd004860801a08026cb008f6c80960801505070700800a8da5240038080170f000ba4803cccbbf4007209f9a002da45933c00360e3700004a5e79a400460800067064ce0807e08012fd182fc4800c5a864c002c01f394001217fbd00010080a65d00cc90803208ee7b1000034804008384401f408055c90114ac822644ce68006208069b3000a648022bea97001f27d96ac004408e6d71000014807203bd40005e634404007a080499700217080581cc0e000200806c29018e20800408004d5006a9880860d54f4000c080065b0d8c34803a08141f5001380800c082c495000168802c0800cb9010970801272fc14002406a304009a0803161002250813e080020928c83c803e,
  0x81f20500142080040802080072080028306bff480120800827003cf08026397c1c005e1b43f80098080164f0d9f8881184f0788016208bce910000848186054ac800f20802f4d09ed0480220803100014080055d071428802481bb40001c08238b50000d8807e0e9334001e080010d0131d080ba0354e4000e080d103000d4080b40801cb5001aa881962a966c01620800347080048b0078a90008080015d02a11880480802b3309ef088018083756d000068803c0800af1152120809008000251f0600800a0bbd3400120cae180008670288005e08189cb00027c808ca27b940042419b60001808001cf84239082920806bbd00030c826c022f24000412747c001e080002907ce9080680819c5b0004a081320f25b400580806857011d8481e0059814005004a41c000608011a71e29208010080003b080004f6e9e8100540800607017178803817dad8002808003f10800463008989003c,
  0x8003df0173d0801a0801f99004dd480420803b3900147880280812a01000618802a186ad4017a080457f023be0802610000351d9344802e0814afb000408809208008bf3ee8c4804808016d90035cc8262080008b03240080140926d8003a0800bcf34eaa4811c02a97400cc08a6c2700003484600840e8f00006c8020153fec001608000710ab5588008079fb8001604dd9c008a073848003e0bf68400100235a4000e098bcb9000020803a09ae0c004a08003a908005a7008ee9001c0e2260006c0800e1736e0e8803057f768002a081be1b001374804e0d8ac80042080029587a1c4800e0804043000958800c08003730c10c0808e01d28c020a01e03001e60806f8f00047485e4080a6f7006404800c0cb14c004804d8840012080047f012a70807cc77f58004a2da25c0006296428000a080017f00edcc800817611c00125539d0000a08003ad27513c800e,
  0x23abc4002608013eb027d8882e27d0adc000a62c0a0002a0802683003594800645654000541287d8001e080247f0908ac80060800a631b4e30804808000430b61c0801808009fd0490b0800608023030c579c803277b1e00004080159b0717d8805408003d74dc550816208043ed001b24814c01f88c02ce844d28009c08318f7000240803c08000bf11f568807408006f72e4a20800408047870027a880060ec01c000e0f53900054081ee530008c88048081da8f000548802e12fa5c000c964464001401e614005a08009ad04253880303c4a3800180800295018368803a0800a610027fc823cb1332c02860800611c11e20802a097288300000c803808001190ed124801010b384002402c22c00080800c619336ac80f40900e4020a08013690013988054205a40003610000475f2e3c801a6aa3e0007e080047f02306c80060801aa702e888807608085b700db6c801e,
  0x1b5e0000846318f801ea08067e5007824802c0818df7000c348018089047300001c805a0a9bd8d00000882c40800fb30087a0805208002b308002c5007bcd00d801c59c00a26783d8006e7ca27c00961f3c400046198f840066081a57f0012188030165cd8005008e311f0000288016080b61b0065c480060800b470037b0804a08007571b186480660800071871330811e0800151080015b03cbf5402c08030ef004964802e0800d3d18876080185f7ff00074080db5500066880643de000003609cc5400c6083c03d0000488110080078b352f5880a008121f70003a8806c080033d01dc7080d42de01801860a3c4c04386862b4005edc01d0004a7efe24001e0fde20004c08002f508008e1005a190002076a5c005a044a70002850f2800020252140003c0801cc901caa8801c08000712850f08018080201d0ca020806c080440b0189788044080010d073f0080520aca22100000c800c,
  0x8021e9000698800a01b624004408c0a0900002c80162203e0006808006a3004090805e03f324004208001c1cb7030801e3bef440050778e4c002e08008e904dd488030080048b03b4d880ba080109d00aaf4802c0b9519b000004802e08009a900279080600802beb0b9f1080246a62d8005a0a3b24006c0cb16c01da01e3d8022808003c700ce2884163152cc00465c490000120800c731bd98c809c3d221c003208008dd018d4080600800283010180801606ad9400381f400c007e08c7d93000058802e53f12400080ba3f4001008001b703eba4803221fe18006c7108a0001235a494000a020508009e08002f5354aac803608002f9103f4081366f6114004204edb0002c080c36500063880245d3670022c0801ef70010f880268a0f2c003c08008bd0827ec801c08055e70326f48066080025f07e99080a222cf8c0026,
  0x10446000020800fef098d44801e1ca4200042c8ca4c017ed2ea60003208000e3080040901b725001e0800c83047680801823083000280800373362d0080ceb93714034c0ba3cc006c08027b300081c80260802ce90592b88136080050b00bacc80c6080062b019290804205384400740800097023d34801208018d1019d60806a0810c330028d480cc033abc0002080002f0800059b4f051008a031a5c002831092c004a764db80034093c30000e0800dff00235c800415bcac0002080160f0da9c880180847c71000088802801d5c800a20810cd3000ce480840800bf5006abc80b0080eccf0002ec85749cb784006214bb50000c1f1078003c0542c000121984cc002e0800a491070408006080b56f00213c807e26b4e8002c080103f24986080f408404690001c88056021e5c0004521fc400c2080136d06f74081b008081c70009e080360b22c40006,
  0x352200068080232f0053f0828c05b2a8017608027950008e482b2080214f0031b881240a0e600030080f9a9000300801e082d4c7000534803e080065b04517880ee09be75f00000c80682bf3e4001ed41ee000760800bcb0918fc806c0812e9f00135c80180800dfd05e6bc803e1d59d0000a0800f6b00687c8030082f27b000a5c800601ef90005402b4e800480809efb004d888086125864003c080052f004b1c806608000fb0121d8800a082d4bd00030c803e2855d801780248b8016a080413f0036ec8022080044f0941d080e60803a310034ac80120802d4d01f1e0800a74d86400240805c4d0275f4800c206c64001e08000c701c2f080780800265a8d2c0824c08003d106b47883ce07ce44000c0800db7005cb480100806c5f01cd7c80125b0e30001808004d500360080120212dc0018030b640038083a4bd0002e48012080166f0020d8807008217ab00007880a20c1dac008a,
  0x5cd94001008085d500e94c800608000830800191055cf9002a0e68440024080035b0e556c80022653180004081399f000120805a08000bf0ab06c804a0802c0f0008d8807c080010d08002a10d3261001408003cb1b3d588006081c267000d9c80100986f4001a087668001c080007104bea08036080607900bcf480b602b79801302ac348002008010a3001388801208005cf0460fc8066081a98f00048880181ae6e8000a132d2c00501d503c004c08012bf0371f4801e080011b1cea80803608f400700002480860802abb00131885e6080011b6037ec806001edec010e0807bef002460804408078590029a8801c080001308004ff1e366100300267c000b60803ab706782c812c2f8514001c08064f90018e4802417327400b008002f500611c80180c941c003004e2d40028034d0400245aba0c001e080314300fb58801a43f8c400c4080184305aa8c8020080116f0981dc80160801237001a708018,
  0x13d5980090087a20d0000a8802035d638004e6b9a44001009030c000e08000e9298c10801e080999b001154803a080109d0032a0800201d05c002e08000130d680080020800b9b05f92480820800949004d58801808001cf01a958801e08016a90016a48060a31fc40020082965f0004dc80a60801df50564c08348080026502e050813a0814ad9000934803c0800fa141efac80ba0751d000b4b3a41802c8043ff800120807a4b00786c8072080720700063080120746940050080bd7100a1cc800a6e13d8005c1a3b400006080309500980c807c08044a502958c801222c608000e1d0e7c0004086ebff0001ec800208010690b3470801c0ccc4800840800095512bb0803c0854577000078800c080762d0002a0802008017e91cf3a08006d990f400040800dc9541c8c805a080010d023718806e08146c50000ec801e0800c0b1af480828808514bd0001f082b221b5cc0526080006b05eec08026,
  0x20b9080020059738002a0800b29002a34804208001b108005e7009921007c0801cb7008028826a0eb734006e392488002423e1b004601d0eb000180804d5902c580806c08018e5017688803e080bdef00596c804e989bd000f00802a8b01aef0801c5bd23800148e62d0017e24e424004a0801145001dc0803a0c878400240800481005ea4801808006b9003ec480620801b050209908034080155f0cce28808012a59802b602436c019808114dd00246c80500543f4001c025bfc001206e010006e04657400fcb8ca2c009001a1a4038402a22c006a080002b08000891ac34140622de83c001808015d701e8bc806434ad0c002a0809d270003308006080040936a344802a05cbb0001e02766c0012080152b0478b080140ae3080046088a0401f408016150144ec8258080402b00508c804820db14006408016690023c48042,
  0x8017630030588010081fae9000978806284983c02a004f3f406e457a04c003608337d5000380801c0e0f88001208024dd002dcc807208160c90006c0806608002abbd312c80246d77fc000804260400060802ba5004b10803610ed9c0024056fbc00120217b8001c08001d344e800808a080037101f41c801e49ab50004808088030001e0804e03009c007208003a1b770e0800c08dfaa1000018804e08103ed003edc827e0806ef9000410819c080066502b87881a40800059080006d062df1011a080822500fbc481fe8940c0018c05b338000221652c00420801ee30048a0801808016db014a70802a2b08740018078de400160801aab001a40802608033cb080a2c800a08002f50178208018084b3b50000308026080049300d354804e08026050c33b8802a08007453e07ec80460843cfd0000788020312148002a080109d028964800608026590010b88016080d5b50018e48008080035f0058ac800a,
  0x811d3b002358876a03f3c4010c6d52f4003c0801d690061bc803e0800fb3012c38802e1389e4000e0992cc5000010802808028bd01cc20801a08b350700004c80f05e7f0c0046080350904ddc080720839ac700045c801a41af68005a0800edb011084804608058150002e88002080009708001f71d9e1d001c08024fb012144800603de60001a30a2dc002808086870084e4800216e4a800245ff510002a0800fbb001ff48012,
]

theorem S0 : RSFrame.seg 52999751000000 52999751998600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004504100010454144455004055050014115504505514051141000514444001404005151414141505514115554114514515014554415555515515554545555515515544555545555555555515555555555555555555505555155155455555145554155555554155555555555545555555555515555555555555515155555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999750991808 0x0 D0 7570 = true := by decide +kernel

theorem F : RSFrame.finOK 52999751000000 52999752000000 52999751998600 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500010010500104000414000010504114004000010000110014114110000404400100510004014000104400100504000010410100404410004504100010454144455004055050014115504505514051141000514444001404005151414141505514115554114514515014554415555515515554545555515515544555545555555555515555555555555555555505555155155455555145554155555554155555555555545555555555515555555555555515155555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999751 * 1000000 ≤ n → n < 52999752 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999751000000 52999750991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999751 <= b) (hhi : b < 52999752) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999751 52999752 RSData.cov b hb hlo hhi
