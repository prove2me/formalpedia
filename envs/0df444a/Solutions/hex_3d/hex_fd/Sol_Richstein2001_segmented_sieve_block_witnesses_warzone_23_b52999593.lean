-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999593
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:06.563463+00:00
-- url     : https://prove2.me/submissions/19b6f8a1-4753-4a2f-b022-e02cb42b6b65

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999593. Every even n in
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
  0x5901fc00020801181001450800c0801e4d000b98800c0801c33005980807e08096650010048004087dec100002480cc0802f8301329c80321b66800010100001769ace080440b30a5b000008808808030e504fb18803c0800eb90abed0804208014a110c77c8044080326f000ddc8016032e9800e00801fa5004ce88066080283d090ca480180806b2d009c8c800a5f1fa801043ebb4000be094104069e079f58013008239d70000a8802a08012291af8bc8044080d5f5003224803a2070d8000c084b4000080bf630000a080006d8d8de4801e0d5660000c0800097080049d075e2900260805491000cbc803608021c700487080120806bff00086c801206dbc8001e08106bd000b548066080130d02f0c0804c1ba218003c080002526ba708020137270001e080092f0cc074801e06957800120803dab0004fc804608b5e6b000018803e080298300a0b4806c080b2f9000fd4802208258a300009080240840ca50002889638,
  0xeba20008e08002c5b6574c81580504d40198083ca1f00037480f604bc9800244ce8f0004008001c10107108098580fc001f20824b4700011c812c0d8d1c004c08005c90026c4801e0803f41005850801405d538001e2629cc009a1d4e88003e4a0524001810000252087b480760800035080003d0675010006097b0c000643e25800240803aa90100e080124d2e2400ea08030950010c8800c87f270001e127854009208000fb01dc9084f8083b0c5000440801008005813b9460804811c5b0002a13e9b4001a4640c80016080b345001644802a4ad4080006080141b01ce84803e30610000480820fa50003508082191d54005c17e024032829a30c0020405db4006409b3040030a67a6c00086bd9c4004e080052f022130804608005e759580c80d2080091d05aa20845c04573800120802eeb005afc81c8,
  0x802443000d7880580800bcb004038821e080009d1b0b9c80600800737016f04807807604c039c0683740282130450002205be6c000cb127cc001208005930271b080180800a3102a0008042904f8c001e0805aa10006c0801a08adf9b00007c801e080d0a30004308022080622102715c800c0812be300012c80c0080909d00267c8030080240b007f44808002f90c009a6355e0005a0802e25001a64800c09cd5c004208001f7707790800e021f1400dc08079b70009b48036044a900056080d1030001248028083acbd0000fc809eb87a3800240995a3f000010802209e2b8700000c800c080025150673c802490c144003001f35c009c0802069001b0c80609b3ebc003c01a43c0008195094007e084a6bf000070809c091b04b0000288046080808f00a2e4801e080106911427080a85a88800018092190000c6c65e8003c08419d70000c0802408003731bc58881ac,
  0x8002870498a8832010f50800d00808df5005f28800e101f0c00280809f89000c0c800808013570010dc800a08013870023e881200801c810064c880780800ed10134e88032080062b011134804e0801acf000958800402d840001e09fe04005cb06e94008a12cae8000603e1dc004608000e908d5a0803c08000fb02b5a880360803161014364804408006b90fb93c801c0800cbb0018e480387f927c0292080026901f78881821b115401ce15b64802be0802513002854800a080ec2900019880200801a170408888028080130d00643880720805d0b000e64807804fd64001a797060006a099ffc012e21b230002808256000848fb458002c0813e8f002fc08022083e1b50002dc804e0800481004560805a08055c001208245830012a8800214cfbc003a0800059080017f03d7d1005008040430060508048080df99000820810c0818d9d000a98805a75d14c00541e66540032,
  0x8020b10028c880541671c000600800c2f37e600803c080007f1a8b78805a0820fdb000dd4801208011270ead50801802ad80001424c128002e0809805010e9c80660800ab528b9f08036092c4c006e080abaf001da8801e0805ca70127fc80e2080022d0748388098296ba8023a0808ad100951480a608031b1099a38820a08000ad03438c80f20882f9f00010080423f697c00164c79d0002a0801b7f0018b48380080e70d000c14801e080033500d9c08004026b08002a45128400360817d970000a880360803d73007ca48014176f0c004e633d78002811bf98007a0d5e8c001608b69800303a4ef800060803f0d0005c48020024cd4009a0801b250da898801a0af834008a080020906263080ae878e7c00460800dc93319c8815208e261b00001481c6080287501b168801e0800a850029ac80360d76100002617dbc002808017cb002db4806808002f903985c80b2,
  0x7a4dcc00ca0801a2100ccd880b60800bcf154d4481a20800653116d1882660839d4004608001e701a19080cc08001bb08001c9018349002a0805c6f004fec805c4cb794005208006799a858880ba0801945000b04800e080018508001f30d97c9003c1454200006080118315c50c803c0800a6702e7fc80160800067080011b367411009e0805e0700049c80520ec730014a022914008c05261c00ca100001351de308050137b70002837dee000060828fc008a080018d019ec08020a01180000a080013700dd7c800e08007bb003790801c08000c507225880d44472f000960f43cc025e57cf8800a202b89400060800fe9011498801608006c50a0e9c80180816405001bb4801806b6c402120803a130119f8820408685750000808010a3656000aa080006d11ceac803a0dff68001e0800fb3005a5480a2080009d01add8808008082b5015e48813808082b100039880040800ce3002a608012cc8b2c008a,
  0x6c61000dc08004a30152e8801408001610c7e70801e081881b0000dc806c08023c501ebfc80104931ac00240807fc9001eb480020801e4f080c30805808000890a93808062080b1e50099dc80420808411000a4880a85686d800d8080095900627880240802531000cb08288080fdb7000c20815008017bf003a408028099bd0003c0bdbe8000c035ca000440802bfd047498800408008c300441080a20800c110045e4801202fb08000c0809e8f0007b080c8056ec0025201d2dc016e0800cf133c140804c08039cd0326b8816831f6c8000c0800053080089b03c0c10012080030528fe24803205e62800040803d4300d9b08074081244f002dc8802204a004008a914fd0006623c3040074940714001803bcb4000a080018d06ba188078080098f046698808a1ecf9c004809487a100000c802408001bb04b4ec8072080981500130880680800f0b0053a8800c081b7bb0009108166082581700018c817c,
  0x223b00002dce13c000c7a5934006ac41be000186fa1700020080138b002bd0804247002c007099e7b4023a0f4ab8001a023d8c002e080026b08c2688014080007f08001b716aea1002e0800bcf0070bc806886714c001802a334009c080085d0a0fe4803608001010108e0800c080cd090001b8806c864c70025008544370002d082f00800851517cd08024073fa8001e080383500945480100344c40026080002b2083008042080187727227c802a080045d004a3880b8273798005a080594b026964801a08001d30b3650803a0287f4003801a23c004c0803199000b04802c0803dc102189c807253db7800f40800185885d50802008056f3010f708040035a900002131ec400760dde8001500801ae3004e6082400bf22001d40802e7f00211880cc080009d08001eb1dee610014584fc8004606c21c033602b800000e0bbd083000004802a,
  0x23a8000121130d40016080112d1c08f080680e0da00064080008308000df11f56900203b1fc8001c0815a0026cb5b488005a0d199c0018080592101b82c801e0800abd001fd880340800fb3008dc0802c080a70f007ef8807c080183b002610827608004c7295a4c8074080bfdd003274800c0ab4dc001c0802a1301925480420801d230387d8802c08000c1013fd080065bdf14000a0800125af0170800808003c70356c0801606c83400622568d001ce080d1770006d4808a05b760001c0800295957c488026114424004c09d6440018080006106fd44800e08006b930ee488060080edd7000c3880a608001eb009c3c81b201d078002208a6d35000024809e76572800ea080486b00b4f4801033bf1c004e2eccf800240b181000320357a4015a0806ffd00c91884083d30f801ac081a957000af0802808155030001e080200403a0006a080254305e7dc801e,
  0x8018710040b880e20805dd3001e3c80b68403f800100803edb0003a880240801f51000bd080300a8e10006608173750003b482c6265fa802bc08017cb1d99a08018034b30001e43b9b40092080cf9d0001f08082080025902aa2c801807161c0056086669b0000b0803605388400220800035085080802a327aec00da088648003a0800623003e1c8014062cb4005a08079af00453880220801297141f9c800801e04c01140ccdfc0028080103f06f2dc8036080014b02d8d080c00802b4b05b3508036048ce4002008023f9024be4804819568c011805e2e400421e318000b60969c4010c08086c3000984802a707268003c08000d302b6b0825807f08003020c68a40028080092b03bc7c80801e397c00420801633001088803a080007107644c806e0252b800160835cef0007ec806008178250000b48002080529d00f1e880fc7c76900078,
  0x1de19000240805f77000658805404e5e0000a2c01fc0042080051108006d300436900d8080aa83000b58809c08003a1cbcbe0812211c254003c0800f4d3aa0fc8058036e1c0054080072700cd74805c0804025000c34801208068b1000df080480843def00022080ee067254005a386790002405041800180c6a380056080025700c13c81080e8d6c002808169a5002694803c08046cf0012cc801a08001077b2720802e080090502756480f0b63d9c00c855386400427e9cd0031e14464400e80800059080006702fae5004408088fd00237480820833f37000048801820a618001e08069c500a65c804823f574007e54600001401bf580003608057470014ec80060817d0b0001b880a2083409d00007c802a0800eb938c590806008010bb01897080ac043638013419631000307060f000062020940022460d40000c0803847000f78801e5a94d400c2,
  0x800047080012524d4a1003e129ecc00b8080095f1d99ac8032083bbf10001708024080009d08007eb024d89006607516c00240808293000b148090082554d00025c80600d4194000a08004d587828080840800a6304cf6880200b0bd8002a0800115047254801c47f604002408012712b062c803608023350008288008cbbdf8003008074e1000e0880102a796800540828885000540804a04c81c0106020a60008a080892700110482e44aa08c00ee080019902758882d0080094305bc98821c080811d001770805c09bcc7d000008800a08003730339e480265835b80004040e30001a093fe190000148004080035f07d2a4810408355f30004e4802403dc0c0018907f64003a08003ad010740801a062bb4000a080071f1e7098803c0814cc9000a80800208930e5000064804e35d9e0017e0803a4b0184d4826a077df001a008072c700c8308024080dd5f000398806c0804d51000e90806605f4ec002a,
  0x8542750000608008052730006a5374d4003804ac9c000608000830ccb008036080254b001934801211f5f0004607fd1c0012657840000e0c5c6c005405f6b4002208020e715dcf8803c04764000260806b89005744809471f8bc001408020690007b480ea082dc73000b5080840800aed139a0882b61cece40126283cb0025e0269c400ce66f51800400800209035fb8805c08001fd063880800a0800239007ecc80021e722800300801615016648805a08cc185000014800408003fb5b220480140accdc003623b6480006080d08500023c801857f44c000608002e7095ef0801c34ac28001e0800a6707bd8c80060490b0004a080023b0198dc803a051c4800140f3d4000dc0802f83001d8883aa080d9f7003a4c823e02d678003c047c400078080300101e9f08014082c851000058806c0800463040f10801811fa200040,
  0x142614002a080136706c0c0803c636618000e34105400040ecf1c0002080363b008a20804606345c005a6307e000aa0801885118c9480ca56b278053c0800685008f0080120a238c00e408017e100d48c8066165ff800a8082261b0008f8801e1c34e4004088b45c003818967c002e08046c700165080360802a2f00066c800c4664dc00800835cc9000644811a080a07900cc8880c608006a300a1bc801608000d3067200800e0838cad00005c801008002b301a7fc801e0801a7d1a3cb88072080121f277b2480320ef2c0000a09fc25900000c80301bf8c4002a08141b90001988044080037733f790802e080070930b46c801e08f808000c27114000300bc7600006095743b000024802408147b300021c80320805aef010e288054037580015408172e700040883380800dc900c298831c080017b00db3080ae08060110004a4805a080ee4f000120801a08066310079fc8046,
  0x3a9ac01ec0807e67002c54800a084159d000048805a0805a8501f23c800e20309800640801357003bd081b208007db3fe354858208014e70c59d8800a0808f8d0020048062080139d0057d08004080c1e10024d880603dd1780068080025f078608800a06d13400120805b67000300806008052ff0354c0803e080da7b0002e48016100005906bef8801e022a9400ba0805aa9009eb88018028188006c0800043451aa0805006d9c0004e0ea5fc0024dba8a40058321f6c0026070ee0002808013af001950804408016750f96688010080015d080083300a309007e08023950212648048080058f080078d003f5500060800a9f25cb90800e080c34f00039480963fc338029ab1be9c0016080003b0ba2e8804e08008a500761480560800abd0023e080102f094000fc115f980012083050300012c801408043a900035c801c080585500053481620801d4b032b808026cb1b1400123ffcd000b80800b9b0015608006,
  0x8004e1a985648032080475d0007e880423bd814000a080027700bb80802c08917f500006880600800493080087100381900121a2864000c0e441c004836b87c000c08003fb6b96cc8060027164006c0800653010634805450962400067103f8000608cc84001e183890004c0800fe9036948808c0206c00018080281f00f490803680c4ac004807e4b400841752f40042024598000408021fb08c88082b40800ce3003bc8806a08234b300012c810e0800a6f0164b8804808003fb0800455004bd901c43ae19003fa0afeb400620802159000b68802208005d113fe3c8072217e3000200801b9d05d890801e08210f10015a4800c0822a1b0002ec804208086ef0130e8803408003b305cdf0803c02f8c800980800f47008198803a0828c6d0006cc800c6d65fc012008000f107586480440800f6b0618d4801603c9d800260800139662464800628a09000180801e0b19c0008036,
  0x1b35b00088080036dbb8f00803624afec020c234d640078080016106095c820a080041b34799880a007942800301187b800a224faa4003e8366c800640f999000c002c8b00050080003d0483b081f2081e8b300018481f2c8b478001217978c0046ac9d58001a315f440010080a5c1000924802a11a510001ed6dba400300800eb701a4b480860809fc10001d8802216b1a400180800e210307bc803c03d04400420800557045ca8800c080017f020b20802c2b7458006a41f06400540c50f4006008001cd4d781c802c0802eeb083294807c08007bbb330f4801a08026b3002ea880540675a0002408217030008c88064080556f0085b0803608279ad00009c81e60831ced000738832a08000593b495481c2080006b287100803608457af0000e4805a0adee000debc1f9c001e01a298000c08021e500dbf0801a13e9a40010,
  0x28264000a0801231000fa880140c992000240976a31000028807c08038a7000660800608665e700003c800e0800d7900a0e880540a5d58100001080720801a03002144807674b80002487c2a70001c0818f05000948808c22b4a00094080025f1b0828800c6938a0016a0807381012d6c83b208023f3003318800808001c908008e100a6290054081a4c1000c5080523609b4002c0801b2304515480068c6848004cb49ab000840837957000228802ad9ccec005414ce140078080011b259494803e154960001e0832f5900017c806c08043f9027a0c80280b9bec001a0817761000478803a08000e502553c803208066d1000f10820e1d325c019229ed700104585db800180801a89166148803607db6c025e080fbc5001550804026c9700002a7ec8400ca081ec4f00022880060800dc7057c6c80420c43c8002408003f1005be0800c08007f7031d88803208154ed0005e4802a,
  0x80022d0339c0800c0c1098001e0814227001914802c092bc8700001c800608183a1000488800c08316a30001108016080b4b500651c80240838f230000b48018028b6c001208011ef148ed8802408007c30a48e080b60800805031754803c086ccc00286213e4004e080356f0006f08038093b9b90000208010080001d8cd48080120559a4007a0800d1321063880647cf1a0006808156bf000bf08088080009517f3408020080040916ee80807e11273c005e0802513000c18800c0801567003db0808c0802ba5016ca880f00800e09209a888150080c037000b1884361ba4dc001e443010005a0512f40066080023b1f3fb0801e082426f00030c802010d80400281207ec00ce0800115573418802808002a119fe18801408216170012b0800605a9ac006aa16df0003e080070905c30c82320800649056850800e4b1f6400be412758000c0b50e000a80c1fb00014082c9710000588006,
  0x80061700705080d408004a91e9f688054baff800052080818900639c8032759b08000c0720200010072fc0000e0e926c003c0800191015cdc801e0911f000240eead80006080191b00098c80364fd050006008002690130f080720801f01011c5480464a658000ea0674f4009e712a5000540800b8d0c9b18803601e904018008928a900003481840803eb901a43c815e08001750260488346158ebc00063800003b69000801a8918a4000a1543980018084528007e114504000208009ef15fb988024080332b0007c0802a06e03c00127fb538005a0805ddd000bd480721def100034080023300703880060819f6d00012c800c0808413001adc800c0800dff00402c8018084e91900006c802413307400120800175c41cd0815008001c100a2f080ce7c3a74005a037600019e9f20ec006a0802c57001b90862c080295d003aa8816c,
  0x2c6e802060800821008bc4803040ab34002803086400020814b4b0003988054061840000a080021d0071dc801e08007f70ea750801a080060703235c800a16816800c6080035b004af4811c0800af313940c80d06395ac006c08137fb00048c80a40806f79000c14801c0399cc003208224330001188058358f9802e408026f500289080de08012bf03a69c82be7a00c8002408016f90442708004070038001e861e940032310dd8001008000712b8228802cbbbaf0000c0800107027ea880220a5520500000c802a0800101112ec080aa0800e35090d94800408010250039fc80423625e0004e21210c000e08055b7001ca8800a0801e6d120d5c802648884800400849a8004a01c79c0088080156b035ab4801233378000420805d1902168484f208ec64b00001883c606be2c0014522c040022bf3ca0000eb361ac004cace78c004e,
  0x8001250139ec80020800cc7418070801c080227f0094688024080089fbacf90807e080004f0787bc802a080092f0c6300802a0d4cf4030608088210044a0806e0802be706f224808e08005930c6048801e08090170070bc8020080068500737c8012080b9990019288012084ebf500038c8036a524f8004e08001cf01a2fc801c0815dff002acc803e3ad24800280209b8000ea1e2f400460823c05000150800e0d13a401fe08023e3017788843e08003b9017974807c5b7e5c0078331c8c000608075d1003ac8801aae5f24003c56921c00587c1f1c001a0804285007d08802808003a90388f8805608006d9011d6480160800f07209070800808007733dfea0804608e0d2500003c806e08000a3058b8881ba024d8c0188081d4e900110c804603bd18000608cc19d00003c8008081302b0039ac8010354a140030080006b103224806e0835b750000b08210080817d0003708094081466500190880a40800cf701e02080dc,
  0x33a678004859cf18004608017090012fc80f8027364008808028210053c4802c624734025c0801ef7004b0c825808125d100039c803e0801df90071308028080009d07248080300800029080006515cae100560803d370005bc801629be1800ae0ed90c001e06b61000440800f5b1554b88010082a6530001f88072054da401d601f04800b2080139d0282e4806808001cf34f8048006080080f00570880360803701000904811408008ad0351c4803c235dfc007c03263400387012b4008e04e10801a0040ef8000418c4e0002a0be83c00080809f9100046c80480c63d400ba080010707cbc881da029d7c001c0802c9f008634800c08003fb9dab74802c5e33fc002e0eab40003211deb40064080787901a4fc800e08006d36da7f88070080035f06b418801202c4cc009245b11000a02e7fd00234a7d108015e08002ab0179ec81cc,
  0x80275f00ef7c8054080042700c414807808042dd010974800c03591c0014080cca3000ba4803408018d1084564801a0803e05000a60808408010a5006f68801602904c001e08000b308001190625b1007e08085eb00510c804a030fa000701e5700014a0801319011ed484141365cc0354080438d003f0c805a0801af30107e8802c08030d104fa30804e34fffc00280806d0f00042c800c080011508002f9033a5d002408001854a4084803e08031390164d8801e1096c4000c28ef140024080aa3b006ff4805a088ee23000028803c08006410ff5008030085e7bf00022080b80801517004d708062080531d015b44803008b7b8f000034802a2254e80016080946d0090b4809205e8880084761ce0002a0222ec002801f8b400320804115001898808e61f9d40186597210001410db18000605d7dc00180cfdac0022081a2a3001f3881820807e910001fc80062af328001e08016ed047af4808a,
  0x800805009dbc81401c0ad402f21858380470080074540c1f8807608514e50003b48032088cf33000038800c0816121001a90804e045e2c005e08040df015618806e1d3e64000a2a6288003c08006fb0084908014498028003408030e504c440802c115118004c080259702d390803c0803bb9000888801e0f28a400901c3ac4000c35c94c000e0800e5d0c08d88054372a6000ae03df8400a8112b6400220804031006990806e0d048c003a08010852413e085660800b3f002e1c836608004bd1040d880109a6758008c080a65d00db1080286ea3c0002a080762d0012b480200a6594002822d0f4001a08494f5000118801208032f90016c480a01cec6c000e2cabd8001002a9780072080288108f7e4800c08208790005c48038080341900463c80280af6a400f20802fd1018de8803a08004a30a968c80126763500036090bf40048,
  0x8016f900592c80c6080012503c7d081b00820cc3001610800a4c02cc00140823ecf000904802e088782d000048801e104544000c080598901e384801e3a73e8006604d8ec0048a2098400088b11c4005816ff440026080018521ac40800420d28800800816997000a78801c1cfc800006989bd400622ca9500058041a00006c0802d65019d88803208013bb003c948070ce6c4c006208100ab0005e0848a08011f500873c811619e760034c021348012206ef6c00460800dbd1e7d88800215524c004e0800e5700185880100800ffb2e2bb8800c262aa00030080008b71f1c08032080370700191c80366c803000340acde80014030be000280800293080079d007a71002c3851d8000408003df006210801a043f4c000c0ca2ec0022080094302eda08062b9ac7c002808039a103a554800c0666540018080254b06aac48084,
  0x4a81e000400801c9900a620803e08000e900f85c8036080011900d748804e08046a9001afc804208c1ba700005880b499bf30000c1fbb9800040803577003690808c0351e8000a0800b1b07e0e48114539544001e080006d037c8080200800821053cc08070080018576f86080141658d8006c06aa60002e0804723002b2c81dc07c0e400c6080050b01c3c082a0167480001075de60001e080489b01a34c805408002dd04ea74803602b8f0002c045728001c0800425425b80803c08002590c66d8813415c62000f4080329900f10880480800e2f034c98808090c328000a11102400a8625d0400020800f6b00134080100805197007ce0801e08016e505286c80c2d62320004e0801b470080d480ea01bf700012081b1490001fc801608000fb080011b312de10072080006102ab1c805a08f1007000018805c08016d30aae10808202b3a4035603326000f6080576d0171c480fc,
  0x8004bd009cf08042576ad4008a09d098001e0603b4000c7356cc004e08006dfb4c1c880181017480026c4546400580c6dd4005a0802cdb0a9de880980bfe78003008455d50002788040078888001e08004ff031df480424c61b800aa080037702ea248016128fb800360807edf00663c81460806fa3007ee08276084d74f0002bc82a6080860f007438806008007eb00626880a016a178002408079ab0005a0800e17930c003001deb400060801609001058803608003d70fe2e4804203fec80034305ac0000c9b9bf800423414b4006647d1c800a21d2b8400665edbf800540800397005ca080ba08001390c80c480080800295013304802802f1cc015e1556f001cc0800a852a466881e6474114023a080125f038598825e0800e753245dc801401bcf400100800083072204801e0800af3059268800e309514001e,
  0x80011900d5548068070c6c000a0e25300014040b0801064aea040194509714033a080107307f50080560804f4903947c80640802b3100ddf480de32b7100008637040001c0802b1304f7888020080260f0014c8801294561c002270f9200050080d577000340805808002dd04d2b0802ad5b784001e14fd00004808011a1002b508030a7db7000780800053047b20809208004e105ed8c800a0a56480066080059300a08c8032087b18003a080151700c204804a080069d0042d080c0091ce4f00001081e60801f91153fec804808032770076e480840800eb9001f3c80f6080002b53f66080221a6cac006e3a2d40001c080388f000c1880480809fc7001bd880124917b4004e0b0ce8001e080199905454c81ac02a7fc02d0072ff4006a080553d0018f0801eae59940032097730001e08274310004848076351198000608026830020648006,
  0x80061f27302880460805b2b003e4c80122ada2800360237fc002c023df40048080013303be34802a080161900a1b082821657dc008a24bc4800b208013d900cf6c806608009430059e880926d17ac0114198244000492f2440014027214002e080098f017a9080240800047575b98802c2a7730004008003b331863080500c115000181ad520002e98319c0060080007f080023b04e7bd000608000bf0f38b8810819ebe800a42ddbe0004c062c580014100004363e4208022029bd400320800e95019738859808001f3080025f00877900480804c5501c6f880060800ddb7c9f8c807a5437d800280803ebf003b88806c080020b352e908002bb0f94007c0801a9300839480063787c800500801915000cf88016352f5c007e022f80004a08251dd0001dc80a008947b100008480f20803f7d01c82880ea03b39c00540e5dcc0034cebfd40018,
  0xb7de800a608003d101dab4800222fad800221b5acc001a0802ce30010908016c2d4d40006080dac90080588054080052900ac5080080806689008a20801601ca04008c31f2d400162d09900030044e5001c86fb10002fc0637d802bc0824c830009308002494bc4002e080009d999f30808a02e79401e208070c30002f88030585718000c08008e1123c20801808036bb02b2b0807667d97c0012080169306522080080802c690008508018118760003a6f938400a80800097c418bc80320977a8000c0800c9d08dfe0801ed8facc000a03cc30002c080b1f100083880a0080006d02db8881620219cc002c2242f4001e02f3e001de0802ce90078b481e008688f10000b4833e6b4fb80028846048004803c5580044080085fbc8b8080b408001998ecf888012106cb4000a08010c12388608002080023b0082dc802a,
  0x40bb28004208acae3000084801e075438000e0800be1119e8480100202bc006001ac34015c0801a3f10bb6484d405efbc00f60800061359580801e0803ec3002d3c80480800a7b0015fc80140203bc005a7f84580070128ef8000e080028d032114803c76e5cc002a331490008e09a4f4004e1e877800200abbd80060085046d000038802e0800db70660cc802495b974004a08000b59d442080540ca6780052080370100155480020814021000830801601d1fc00e6083c3530000f88028019e18005609f40c00a25544280006080051b007ff480040800c6d009d14801a080017b409450804609bb0f900000c810a491e10028e07d80402b80802b4f000d6c809c080496d00efec81ce855290002408025ab004b3880ba046084005a8deea0001c080161b0046f880240800233342a2080481cfc50002a08546590000848032,
  0x161db4002008061090148f4807e08011f50014f080180813c99000d00804e08efcc005208000b302d6c0803c0818e83000378809c08065f30002d0802608001910499dc802e08006b9002ce880240801ebb02d96080300803e0901c740804808000951538d080180800a390cfc008024114e28007a090194008a090fb0005e368cac00c62d1ae800740800443253480800c18116800180803a270017688028037f380068af080800400456d8000810baa802ac080be210062b084925725e4001c21300c003008004432b9044801e08120d7001338804a8bba4c001c15a4040008080003d08000470b16ad0022469bd8004a033c4c008e04c9c8009608000610b546480440b8db4002a08001b101432080840801b0503cfe8806c080175d00ed8081080800281080033b030311004008015cd04ca70806004635000120800133010b9c8006080058f010b00801e081028f0006e4801e,
  0x800259012654801433ee0c0030036074004009870c001843b204003608000fb42a3e0803c08011c3019308806008012df000cd8800e08454a90000bc806a0bb818007a0d17040166c2a07801da080349d013b2480d80800233018dd4800608003057a6988800e08012d10bd184803408077ef007f44800e08004931432588054086191b000100810608002f900c42c80aa02bde000be0800ad900210c80fe0879f5d000038824408020c500462080e498b0f80050096278000608188c3001f24801e081413d001f10800c0800119080023906d499000c0808d5f007cc0805809b730005a0800611c2a2048030083c0d9000084801a06635800cc6ebff0003608002cf079bc4823a08023c50006b080600804f670004f08010080020b35ed708030a80870004842ee80027008007510118e08480080043f003a20800c0800463015378807408040670005e0801808002a5006250801608005d50042848008080033b0067548064,
  0x806f9d007540814202fe2c003e0806871004e4080c4080006702f8388582b673fc00a4089286900004c80240800f071b644c80a2080755f00046080220c864c0006a32ff0001e080015d02394c802a01e300002008090250004c0801e8d7f6c0054080382106767c8054080038f008834800608013190012388016080020b08003d100837d009e08001910154c08078108df000349fbe38004405486000ac080017f01ba0880d2dadb9401b008687fb0000548098084d94001209dcf00012080068501d024800429d7440042332e800008080f0bb0027d08036084220b0000f4802802cea4001401b06400580815161000a14807a080316d000908810e08010031816948246080040916ebc0800602c0740022be2810003c0800a7b338778811c08159c10003408070620520005008033f1080d40806402e7e801f408000ad080021d02927101ce08042610028cc80303a99f400e8,
  0x80fe690042cc804e04c350002a080006110e99c80026724e8002a0802807000a0c80422bf0c0001e08002a1007f6c80221553400018022770008c0800d870021b880180a14d2900000880660806d27007d848042081273f0003e88120080059900dc588040080793f000498800c080015b0e6520806e08196ed00138480062290e8000a22905c0012080011908001850a2f01005401efd800380801e250327e8802e1e55a4003c080274d04f5b4804202b4d000260900271000044800a0802b3d00e7f0805408003a900c1c880c64862dc01f8080009d0472ec835a5e7ef8009c08055e7027ea0805a080574d0037ec81b805ba6c002808014330881dc802c096e140006601ac800c40805d790054c080c80800ed1224c30803691be2400540803aa9003c5c806029f7bc0042080078b02709880120803661019f0c801e55580800640806e95004590800c08018b300a72880246aae500008,
  0x28dc64003c03bed4002a0229b00098287480000a02181c000e03a8d0003c0800bdd00ba9880426a505c0042080092501865080ca0235a4007e0800be100b94080060800071080007f0d257d0108083b98d000084804a5f9ad0000a08003731c233c8012080085f07b4f8800808022730dc0588034111660005a1b3f3c0012080283d01615880420e5e54002c08059170002a48052454ea8006208007d301e4b480e808002830553d482420800257080025f00793102a408024d909b448828e08006df824c3480182be324005c080080f00d184801e089b6c5000098804c280000535d750800e0817dc10000ec801e08011d7007e3880122c8d6c003a34aee000200800c310161e0803408000e50497e8806e042ab401720835d350001c8804e080110b00eafc80320a9af8002408005c90105b080220800bb735673c802a0802605000e588014039f500036080782b000a6c8096214ca806a6,
  0x9baf9400400802e0d000624804e08002592063b880e63b3a4401860800061223ee0800cbd1718000c080375d00d7b080300802d3b0118d0803c0a3c580010081dd6b00166880364d9a6c002408019ed000a74804808003fb1021ec80d2080002508003130824110008080f115000380804608013ed01043483de08058df00a0f8800e1f8c14000a0e5f680030080008302e338806608001910dd67c802a01ed3800620803599003c74804608003e5491958803c439440008a08003d70116ac80ea472a28002c34858000045593c8001463eff000280801e95021600801255a064004a080629b00bf78801c080142f1e1a108030695eb0004e087150300008480a2199290008412e8f8014006f2c8008e0813a57000684800e46fb50001817bea0003008020e30039808282216fa4049e365e40001c394a5800660801ddb0ef4e4803c082d7870005c48024,
  0x80174103bfd0800810ae60003008007f700c80080120868557000034801804db1c00125961b8007808009eb007738803408637af000030808007f7b0000408163070009188012080849100204c80746e923c001003248400541b1eb40204d33584012608004c100330080aa08007ed149fd4805437406c00120802051043120803c0805cdd0004d880dc1e1950006c08003b3139758824002c4180062080045d1e928c8052a1b4d00038057080009a080055794073480545100e401d60eccd8002a0803c6500116c8066112058001e08000ef04bc7480120802a550005c8803404b090001e080ddfb001a948038080122b00127c804c3eed7c00121f189803bcdd6bd0007c0802f450009a8803c0801b7f0027c0802634a7c4001608000490464b8804208016e103f3b4805008010fd002ec48036029f0800160df19401a0080003d08000c70f53d5015c,
  0x80152b23bb7880380800a7f3941c8800401b93000140819df9000748805a3b4b3c001602a19800aa1d5aec010c064a1c000608005d501d31080440859e730001e8800c08098b900c91080100808fc9010b30800c0f0fd8003c155820005005404003fa05da5c0140080399b00240480ae0934e1b0000108216038eac000c080149f13e82c80280800e1d00ac44802a0807b55015dc88044586600000c08aa789000088802408062530002e080280da01000b6020d14003408021970017c4801e080034708008290059410014077d2800760800bc37981148048765b6400ba01b4f800020819d8f000884801608004cd09502880120f882c00028e213000460801b370028a4808a08615f10000f082000801d21001610824a0a8b3401ec08027190a260c8386021ce800460297e40024082390f00057c803c0822091000ffc8032080ca9f001a38800408001f72307008048,
  0x70f73c003001bd2400300802aeb00ffdc80700935f2b00000c80020800089080010f11174100180800f29285110807c08000b508000fb370699004808fec805cc0ade10002a08317210003d481800876d1700004c8024080392501237c8004080132d033a7480420800053134a488002b0bf7c0016115ed800061ac214001e026d90005a104604001208574b70001f880660800c83001eb4806c080081500ad94808c0808413008bac805ea5b28000300d69200020081e521000260801c0800c9d006d388036080003b0800191064a7d001a0341980058080001f1015c8808601a92400c008086b700025c803aa39b18004e0804b6d000ce4802608003770cb8d080c40944665000018804a01f97c00ca081d9e9000b4080de0839a4b00042c8470345b14004c723a5c02ca033948001a0820f050001e480280802da9021e64800e08147b30031a88036242c4400480800c250020ec80120800e714167b88088,
  0x544a4009608002810712688024066d50001808018eb005ac0805408008ef20cdd880200467f80040110e98005402a270007ed59e1c00500800e5d6b500c803a080040f0098a0813401f0b80004097230001497e36800fa0ca6bc018c077a9c028404e8d400e2080049300339081ce0805db90004a480020821a8d00151080060442b400c03f3064002808064a301f34480560b291ef000008800c0837d090007d0801e08009c703424c803008082f10001c4801614fe38004e0652a40060400a34001405814400721fb5c00022993bf40060092c95f00000c802008093e500071c81c0087ac390000548398080078d00cf148264273a940172023820004e08001852d61a480660801f91007788803c0800029080009507e541000e08007b500461c8076086609b000108802a0800067832974801208006cd7974c08038080116f05b510805a3532cc009c,
  0x5bd37000241ef048006828dc08000403d7d000140803b530122f8800c080033d33067080a60800125080048b01f6bd00980615f4001e080110b11d508801605127c000e3cfbf000180ffec000460bec5c0182084ef000a2080069d031cf480de091cce7000010803a080178d00099c801e0801039012480803c69afc801c40801ea1005080800c0804dcf00170880d889c4e80040362da8001e0802d9d00078c806003c92400b401dfc4000233cc700006080003d08001990a60ad0040081cb9b0000e4801a08073e7001cd080e2d3ab5c01ac08102df00014c81aa1fb1a0004c02188800b40e2ce002a202c84c01b0099841b000014803a08000ef0800209098089001e08001af00dfec803c07c05c0084192e7c000e08079730002f0808a72443c009c08006fb0f17a4800c080010d03488c801292dab8006a08008ad001d64800628000059c39a88072,
  0x808981000dd480901527fc000608009250868f8800e03e62c00280801cf300bc04801e08675b300003080e4080048b012fa880080820b1f0001188052877d7c00480801ab10021248030246f8401400800dcd00a24c80ee08000e5096e88802c9ab650001c0781380032ab0fac001008036ad00183c80b0d002d40004080027708003fd00863500b601cfc00076d80474003808156c7000eb4809408b7a9100005481c4073aa4029808000a7b41404812c08011c5008004807a224638003c08008c3047cc0804e080041b09a78480901b8c2c003a081827100249080720800e2f00276c80180984fc004838d98401f40800e71002a9480360644a800180801c3d05f81880181283c800280800b570055f880380800335086b5880361c868c016608001f300744081b8086431300019082c8080076100b4c080145a4478001608003f502436c8026782f2000523fb7b40216,
  0x356ab000d688a4e400140bc1f4003c1122d4005e31f968000e080023b045bfc805802871c002c2d77e4001c46695c006c081a66b0001a480360801583001b7881206553c8012e0800313080055100484d00b8684f5400fe1f754001b0cce6e00004083e4cb00013880060802a5f0b20ec801a0800aed00a118831e081c14b0000a4806a085a71300013880600807af500043880020805ad30005a4817a05a91000640826d29000078800c02f8b00026afe40c024c08005d100716c803c0800757179ac48034080011900ea9c805a08006cd08b5d880a20800955504d5c80b409bbd4001e08102bf002b508066080083323b224800608008270090d880300800ae71a3b08800c080153d0290408012080040908004e100d4650024080035f0fe9dc801e0801b31020da880680480680004080005308000ad05c6410012058e6c003c0bb4f4002a9e3df0001a08011a1082f54803608010930019d08076,
  0x80085d00c72c802a069738005404bb70000c03d608004e08004eb002d54801a0801f75001258801e0803edb00c85c800641f500001c34a598005401b2a0002a8ad164002c0800d550580dc8060ca6c9400a0080151f001b9c800808008c303df34801608001151c2558802605b6fc003c080cf0b003a6c802a09d96000420805a2f018cf480ac080046902a9e480120686a0000e01b31c009002b8d4011a0800053057710832a0534bc001810990c002e1646d0002a0c620400f2080bedb0003688010080013713ec7880620a2a4c005e0801ec500c34880f238d14c001c082a3350000e48078080258d00b8bc809c0800b991594bc80f20853f6900005082202f8a10001e08008710184148030ddfc1c00b606bab800100a57f80050085b06700002880464e537c003c080000b6422c4804a21cd300040075e700020,
  0x806283008c10832a0804d0500323480360800277012e10800e08008330032bc805a0801fa5042bc0809608006173adb6480d208001df0b34b0806c0802173118528806c4741c0000a080144d0015b4805646e080003accd4dc0050081daeb0001ac801008013c33752ac8050b53b04004608083d70017a0800c081d4730018d8806808079070003088042096f8c005e2a13f8002c01b920007c0f13f8067a08003c7012c1480660e7cb80046032184000c01c194003208005110216e0800606c21400ea104c00003c02501800184b6db8003402d0f0001e080221b0330cc800801e9a400360eed08001e6a9414000c02081c00220566a0000608012730746f4800e1131580042458114006a0802f6f013ce080320801d21001acc80520812bbd001098813208001fddb5064807e7273c8015208009ad0019fc810ea7411805e6,
  0x8ef3cf000010800408a82800440a5a00001208001f30800277007c0d00100801ec70027e480320824319001118801e08d40400109d08b40012080040f031db8803835bbf800060800fe900afb48036061a9000100800b9b0c1890802c080022d010f7880960919f4002e03903000bc4b0f8800dc0800821028ec082e8cd79d0000202a20c001208003fb027f0880486d4cd8004c080029308005f30072610590679780005408005a70566488004303e7000380801b910011e08006080010f00d31c801e0456e800462979b4000e24d0900010c68fd000181264e0006608000ad1327d480020217900052499fd4002c058c0c000a0800eb1005340800e2d1c4c00122ef400003a08027b30009b480500950f8300001c80340800595683b5c80f0aebfdc002a0801cb7000cf080bc080015b06a018819c08003ad287d6081b60bf3c40072,
  0x80076d002bd8800613e95c00d80800de7001624800a029b6800120800b1515fbf4801408004cd002f8c804e042a90000a08000b501674c80aa0a08e8001821ce78009a23e464003c0801697003c24805c142d8c00660802db30010d884ea01c94401b8695384008a0819ba3000a908078854f20001e0800dff0018f48022085f761000060802408a0f25000018809008003c72f2f08801ad2fcc40178840054001e080122b0071888006104334002a0802077006918801a03a364001009b890500000c8030080e257000504803202aaa0005a080c9bf002a1480526a2eb8004208006f100218480c27a50400042080017f080077300a38500040800a930363cc81a401f494024c080128f00ff848060677ae4001a081f1110000e0801e024424005e210f78002a020904005a08000ad08003b908f161028e1168ec02c0066adc00460806703021fd88014,
  0x2838000140808df50070b8801eba9ea40016080028d00ba3080181938c0006008f100002602002400160800971008988801e080041900465c80062da8c000660806c6501f584804802ef44007811670c00067c7a18000208016d9028db48076080067f01957880360806037000354800e080227f00a2b0809c0800fd102d128823802aca8024666d9bc007e08000a308002b312f841008a0270b4002010949c003c03898c001c635634001a08006d90051f88018244c48000c0800aa900154080465e9494000c080051b005124816e302f400330080027700e0a0802634b1040012717af0001e080994100265c8018082b111000284821008021b30d508c801605c2c80038080033b025be88018684488003c0801bbf0ed5e0801e7e3e6c00a008072d700105c802c080074f00af1c802208001eb281a7881d4080033722dee0802c08dde3f0000388030,
  0x1d198000408032ed01a760800283bd9c00d008086a7001b24804e052620003c080170901e8e8801e08dad7d00003c800c04907400020801ae300905080780802f27027b6081a40803d1f0003c88004080011b09e1308018c4b720007808001330b0d3081be0752a4048a08002814718a08002080785300112480460806fd700db9080260801b3b0099ac803a08023e30b7c30804203510c001a1781a8003424e85000660801ad505a09c81d00323bc003c0800529cb155c800a0965b800f00c331800b608003370061e480180679c400300801229180eec80160827575000750801e11ddec0090080a7bf001674805479b48c00420fc43800740819ecb00110082580805f350005b0834808009771a41c0809a080015100ba0c800208009235ec3d8801869d34800540287500040084ba3300033080068a3ef4001e08008dd0094f88060080019108001af0a2ee9011c094646100001080b8,
  0x79161c013423da240214b9d99c0014200ee400067db3600016080490d00204c8020080c5fb0001dc80049101ac00320aba68f000008804808017a501e488803605f63c000408044ad004f8c8002080079f0530c0804e0a5b9c008205fd60002426ed880042081b1c9001eb48068a49b9400780822d090006dc80cc08081a7000b0c8322080187d0a6e78802a089d0390000cc80500cd07c000a141750000208053db00298c800411a36c000e0814fad000518800c08014b103ab508046180001d0999fc806c78d254001208068d101cea8802c1fdc30007e080f13700010480580800599002c34830208004a3010f6080660236cc00e40830aaf0000c48268080384b05d7ec80420818bef001ba880140800f3104aab0801e06bf44001e039008002a0800125017bac8094080061f419b14804404a33c00040830af900008480de02b65000f8359420009c,
  0x80217d0417b4800e08001b7054f50800c027fb80012165c34004e13c388005e080cc23007cd4801a0b08d80028a10dd8008603f74c003a07fe780002080187f010afc801c08019930405fc8026083868d00005081d4043d6803180802fdb070aa88084415010029408185e90000b883160804a0f007344800606ff30003c0804e19028968800c080035539c060802c080727700d0288012080062f0025fc800612d7f8000ad38e7c004808009ad010eb4800e080084102cdb8800a0b29d40030215e8c001e08018fd0139c88002083d27900012480220802da10028e08060080857b00036080320bef4c001e2f384000780800e8f0c1f30801e0802b6d000c4c8238d127dc00bc7931b4001c080a5cb000684801846ab74005c081cc4000a0801e95026f28806e0800a995d7574805e08b0e0004a02e6c4024a08002cf006f78803808006bb0034788172,
  0x80049316ef6c80127b5a1800a8080029332908881100abdb80066083c8050003a483663cdf9000c6083392900013480e4080247f00832c809472d104000c08005bf27971480780800c110013ec80080815e030001b4801e080a075000700808401bb9800040264900006080009d08000c1022b3d001e0800dfd001248803e959bac003c06e2cc00ca082f441000120805a08005ad00a2fc804e080036d02cfd0818c08001cf0d9c988014080ee0f0001308028c39fc0003c08107770035b8804208001a300e9f4808c088636900001c86720240080012409954001c08003d10dc71c803608001371f75808012080095f001fbc800c096dc1d00000c80260800d2b02c93880c6080132d007d3c80283486cc001208005650a54f8802a90afec003c080049d01bc24804a0801dc500969880120804997001e4c8006519248002a0802ccf06ffa4800c08007db0339c480160800bf53de510801a0802b130091b4802a11d838002e,
  0xace50001208001010274dc806408011d70308c4802a0802c81000570804415fdb8016e02615c00902f2ce4021a01f9c800020801b65002a7c802a0800269467d40810c08008db012828802409efa0000c087400500007880140800107a537a08028403cb0005c0800ac100554880100800cf107705880ec01c82000b2080224f000c84803e27af40002408127bd0032c88016080274d00acec805a08000f101888883180804897000c788126b430cc017c0800445046bac82aa036ab0000208002090db974803008013af002b0c806c3ed40c0004094680f000024801235fb38003e08001af00979c804e08002e3080052900b271001608077c50128dc803e06d888006c75563000d00801541002fd0804408061c90025b880400803e33003558814608005ab05ac6480360809fc7003970817a36fac400eea51f20002436cb88005a1f50240008080d925001a848006082c05700009880a6,
  0x12edac001e15785800180801feb0018b8816c08070ed014c10800208029d5000fd480823a8f48014a0801c5500e36480e65d2e280130065148004a08018d900550c80e4cd684c012c2c2c0c026208091f30040b08048080c941000240801a04279c002e0801091122250801a080016108003c702a18500a0080025706defc801e15e280012c080f65b00061880140800a310d6100801605e5540030080c5c30018248026080079f007658815a2534f400f620a378003e080044f080052f004ef5006c477764000c13c664001cbc07b4001e080dea7000f78805008006cd0787a88154080003507602080540991f800440541700024022648002208027ef003954834e28c9c801f40800359228be0800c080348b0034a8804e41b304003601b100000aa2cc9c0042195408002008010af069a7880280800b5101ab08805c080bfd5009be0802a080ca8d000874801e,
  0xaecd8000e080737f000614807e02ab30000441ad3801ee0ade04001c080010f08002a101ae8d003055160400240a7e5d300000c8008b315ec00240801c81130dd4800c03b27c00900800bdd0532c480300806a4b00b2e4802408020ab038e1c8064933e7c001e0802a89029b50805cc98c1802f8080119b03220880fe08384a10003ec804c08002d72e6a1c802a01c26000500811813000b80806a08012df02133c80de021930005408001750234a8803008006a1b11fc8808a08000b3080010d58a12500124dd8d000c260112c006c08ac96100008c814216a55000d8080052700552080920802e1f003e8c80363b0590003c03c1d8003413dfd0005c142568004208000c708001df02b04d021608e5380060100004f6cc0f8805210d04c03180803e0f0009e48230146e1c004e09cbf80028022e480012080120d01068c800c0e739c001e01b210000e,
  0x8a170000a08e5abd000024803e37c94000946c97f8000208010870b138c807204a3b0005863af8000bc0452180028050e380002080076d01897480ee0722b802780800347080035b006a8901920807e5500020c828e1b56a802dc080010100ded080040800fd300bda88026086df7f0000a4803a03dc98001e08037c902394c800203bd980034317580001e080010d0800425025cbd001e08067270003188012080319f00177c800c080854f000204801808013930045e4801a14b1380010149f880050328c78005e0800101176e148014080ce47001e1c8022080109d0be680807e43683c0038cc615400520341d00032080684501a38c81200801a2d00f88481c608399710000c0843e047d9c01b20f8ae00030518e000048080de29000e9080101000047176790802a0802d61020cac800c11214c00bc07db1c000a080006b08003f10227e9000691a7b40042,
  0x838f6b00011481384f01dc01040ad7dc010c080481d0018e48236032d38000a08385cf0000fc806008085510088a480025449f000520801aff001074802c9b91f4002a080545f001ea08004080080f07e3a8803812405800303a902800f60801525003ff482f40800269080051700b5cd00b20615f0001a080183500ea5c80d08d14c4003c0800c831ab3d480062f20c800180c54a8007e081435d00027c800c0804bbb025d64807a078c40006625b014003a13d28000260800a7b0260fc821608049ab03173881ea08170ab00174c80260800f310041188034d8bb80000808005c9473c5080121681cc000c080dcb5000e1480100c728401aa07d1c0042c0836c670000a880ba103764000ec9f7d8001c08001c100a6e08048a15a7000320834e9b0007c4800a38728800320803b2d0023d480840800209080033500a64d004e08002dd016790805a080085106910c8006,
  0x5ab858000653fb340022108078002008005db0042b8801208017b301783c80d808028d50cabec81900802ea5001e6c80360806719004ea8805408016bd0595e0800812d810003c895af8002201f17c001208247af00027080080810d1b004f6080a82ce3f0000a31ffd4006808000e509a82c806cc980ec00820800329109f50804a78a62400820800551ba7998813408001a30e6b308538080143322ba2080204141a0003c080011bb4f5c8800c6dbdf000160800af1003dec80502b2194003c0819ee900058480125e6e980024118ba0004c0805d6d0024a880080800e6b098e8880280816999001cc8804208005650134f4804808079570004ec816a080068300a0c08010031b60001817613000200876a69000070804c08038e3021408811c0801a3f01cba08148094a017000030801204f704005a0be398005c08636d1000040804e080055d00350c802a08273f500007080a6,
  0x2f0bc010608a720000625b054002a080061704290080b6080041901dbfc8156080003b080003d2315d904fe976e8c003a148f980108080006508003df033b89001821bd78004203909c000e0801cf90013188022044de400780a6a6400120800097080023301a04100080834fa9000170802814b7a00024080116f002f2880680f01a8000a080032b08006070091d500240460ec001408231470005d48046080015d981d088006022074000c3d7c940012ce8290000e1d3d5c009a08bfe1f0000608050080023b06ad80802accdd8c0016082c431000300804203a28400060a1730001e6d704c00720803b5902a0f080c80800aed00874080040800da3010758824c0212a00122192ddc060408007e1004b3c803e1eb078001005a9a800060803119000dbc800808014d50016dc801c08006fb029f0480c60929227000018802a0231cc000e0804c80018,
  0x8041e700563080dc0294480030093a0800c60cab24003e0b5450033c03012800608bb748001c08167ad0004208008081c6d5000730802213a184001e08035ef00d59080300800bb9002e508096087378300005480300800b9b003714807804985400540358bc007438ec6c005ac4a810001808009f701c6c0805e08002775eaa6c801e080723b0006488006c03264006c08089230008c4800608013570376c8803e046ce400ae107500010c08006551061288150084a9ad00013880a2080017f18dfbc846e2db08801f2080008908002e307e1a500200593d4001e0981c800060805b490046dc80160871861000030800c02278800085a1d68003a03f78c00120807db70012f08014163cb80054a26400007e08db14003c05d27400b8054fb4002a0801a93016c688038058c28004808027c10203a8813209a90400fc,
  0xa63a4000c086a7f90001a4801808016070d092c809c1afe14000208035c3001b208046080291100510c8218ca9cf400840801d2301acd48046085dcc10000f08012080184d11aa8c800e0843871000070803a08003a9031d948020080c50900235c805881f81c001e061e90003c0800dcd0dca28819432e0d003600808563006550821602707c00480803079006d7c800a0800acf0060c0801208009f700c5dc8020080aa95005ddc8010080f445002d3c80900801f990c2dfc806c1e0dec00062e4178000e01abf40016080042501155080f6080036dcbf19c800208002e3047000804e0841aef0000648160084119700017480800800a81001acc80b4028ec4030608013190be970801e5847dc000a6638a0003008013931bf1808050080a4930014608046089bbc0128068e1c001064cb5400068194f8001407f670007c3b21e800182bfcf8000605004c0026,
  0x80013306e20880020e98e4002a08ee100028080430f000540802ccbb198005409e6c000342d6dc8009c08005cbaf9920806631b93c00320259f00094080001784073880260800a6101564c806408003ad2a0aec82f0080c1400821b99f0000208065ad013dd480121c3978001208007f70bfa8c813036723c0174080230900ddac801e0f930000d808000710800139020df1006806218000c6082bff300010c80420800dd50aea908124080420500241880ea08014e703c41480320a4cf67000010806a08004631588bc80aa3eb2c8008e04edec00201c105c000a09c1c800c80806c770064a8804e0807e4300b264803a086c9a90000788054a4bef000ba080266900549c803eb95b2001321d824400d608041330003f080bc17ed78002a7fff3c00fc0800f470246c481a202f178001e08092570006fc804e0800cc74922d0806827fd60005e,
  0x43ce740058143a0c00028da430000c080b8f7002c7880401c51f80014362d5000a008001b7016ef0807a08001679375c48072d34698001222cdd4002408032ad0025ac804c0800133068634804e5f0718001a25e8e400167b9738008408004453bbfb080ba43f584003807b1f400b2a8754800b0848eb8008e0811f5900245481ca0814fef00063885504c6de80002d731ec002a147c40000a01c1f400083616040156080169f14b570802808009d9017220807a4db784001c08004cf014a84803c08006c500338480060374d0000608000a302d5ac80440800ae78250bc8066080b1bf0004d080100814f3b0000f080fc6ede88003c144480005a0868d9d00018c807e08038dd000ab08084081ede100007880360808ff9000b4c804208002ef086088821208007510f1aa481720801517022470801808000fb017820807403ad180028,
  0xb4cd24003c126c640004080259301f83c801a0800d8d0075a0801019fc8000140800133077948800cdbcdc0001008000c10344a0803ec7e7dc0124082415100014480980827feb000284804231ac68001c08009eb0097b0802c08380830000b8801008002dd0105d8802c0800e0900a220801008001f3207480801a0c2974002888d8ec003c3f828c007235c520005c0781b8007c08002390dcb30820616519c0372080001f08000b5b12c01004c08dd38006e021c14001e080038b05f87081800303b0000447e1e8000c0babd0002a9f8c1c0084080c18b0050c480603376ec0002045f70003a08054df0100a4806208011a1001a48800c08046430265c0802a08fd8fd000034803a81c5b80018150d080018b1d0f8001a234ddc008208001f708009050085e1009076bb4001e2080568d017714856e0800427078960800c0674280032,
  0x803d37015b30800a080026b0a20e48032026278006cdcc66000900864639000040801208000ef080044901f34d002a08003010057b880645d52800288576570030e08334d300011c824062185400ba08023511094e080066ff7ac000c01cd3c0012173f68000a0800557005064800c08004c75323bc802482266c003c028074010408620f3000034800a07af7000480f5280001208001bb105714800c08000e592043c806208000c708001751a8a8100160800af300abcc802c1e523c005808003135337248080045d94004e080363b006430802e08000f1034a34806c0812adf0000fc833c08000d3031434802608006f7200bd8803c54c8c00004030a080060080775d00190880f6080076d0045b484f208008e1001ab8802c0800bcf001b70801802d520001ecc8f9c009c18a64c0004080128f002574807267c2c000440800955001a18801203939400420804a7d000fd0801e,
  0x8008e100399c805608003b300c9f880c008006c51b591881065aef640006081773b00045083a40812deb0002f882aa080017b00dac4821e0802069000728804e109754001e09ea4000d8080195b001150800a6b2d7c000c4a3ae4001e0800acf7230a880aa0800b3f00265c800a080006531c2c0801e1fb42c000208005cb02138080420804adb008d94800c0803991035ee48034099174900000c801a0804c7f007e988010084490b000468801808001b10353e88060080017f982cf8805608018d90cdfb4803607cbe00010080006b08000ad2355010020058f4000a883c890008253b86c00900800095080011b047d6d00302159c4086c08004ff0b578c8018032594001603b3b800720801d5d0e0bbc803808027b90010dc803cae17d4007c080078b005b8c80540f6f9c00300ff7bc0008080025102e2648066884b9000340806d31004398801a080555101ed4c8010080b0410004448056026bd8003c,
  0x53f7400640800a3193026480a87e350404223630d001e40803c7100d0c881b27a7dfc0016196248000c08096fd00b100804e08001e7043e54800e15f0c80148080089b34ced8806c15342001081b267000266d417c001c089b5c00020802ec1000fb8801e0800d2b006764803a080c8e3001c988050027038006c4fcd20001e6d07840006080006b080022d0666290024131050005a0800dff065b1c80220ae82800620809e5100828480e80803f3d012c84810802dd8c05900800a5700923c81b41a6c3400020800d03005fc880344a130000065db25c0014035b3c000608196210014c0800608009851c65ec806608006d3017cd880a808010b107050880040800713035a30800662bac400aa3d0a9000780821a3100014080400800a81093540801210f49400020338f8000a080161b0037d480084f3a74009c080191b0009348004,
  0x817f9f0000a48064080103900d014803c080118d0577a4801208018070c5bc8806c08016331307408018086eb000120808c3900d92c8024115164000c0800017080028d10db150066080059503ef40804e08004e110a16c80b43b44bc016a08078bf000b4880340800359d968008032061e9400f008017bf012b8c801e08198000180800a99001ff0806408adf8003608024cd0121bc803e0b9420004008005ab02c22081100803c11000500808a082fde90003ec81ea080097700c1f88390080050b01eca880440801e71026a50801008000ad0311d0800e0840def000124806008005fb2f0d2c801008007c9041f64803208020ed00181080580800fe92c1e40802408058c10010f8802c08000a301cd208018045bb000700813ed300033081c20801a230069cc8056022ba000220801a690091a4804a02de4800180800d0f00140880ba0b95cc000ace2230003e0815edb00067c803c562034000c080903b00289480a808065b901421c8054,
  0x800d130030c0802c08185690026c8803604052c007e083cddf0000808114035228019e08008f5c19fc480fa05e48800a808a35b3000018800c05a9c0000808005d1004ed080300800af353fb108018027fe0004608009ad885954800e13ff28000a0800d2b2134ec80320805c4b000b0080ac06376800720810cd500438c80360801a7b000c78802a033fcc015208000c108000e51aa76100a21073a4001c324d8c01560802f57014988802c080f9250052608006031b1400400814dbf000f24807e080df2b005a7881b808010794cd128833c06ed50003c0f3f580024184ab0002e08023c503dd4c802008006df025304801008022db00678c800608008830062b8801401ae4000880800f5900555080300800eed3095108066024f54022408011a7001a0c8156080089b2201f081f20e615c004c08051a300b88c804e08004cf078c18800608010f1001bb4800208d9c030000288016a8ac440020,
  0x1d640002008586a3000200801c0e05f80014082e1770001a0801e346ff4004208004bd00436082160c2b2400160800f0753b3c881b608001fd950d54813808000c10f432c8032be461800300aa0380042080007f05c35c800a2342700056080585b0278d48004082dc7300033c821e0800043080014b07c2e1027a0806ff100d0bc809e0802b99000fd0802e07ad6c002a080004708001370e8081000808002bd029b70804c0801e6d052cc880184422d8005a9ceacc0054a1346c000621b040000c1b12780080080644f0163588276084f84100004480a0874b9c0020c8797c001808be0400040801537052fec800608001c9017cb880500826d110005d8802e080177b0857dc80300352ec005a0389e8000c1bcab000027ec01c002408012713948148052080109103822080cc08028210019388032080164f02471c8010080147509c5f481020dc740011008017cb1f86a08370,
  0x80010d0800137251bc100460800eb7001ecc805a08001b70d920080b608005a7092c8480be080028d005d4885d0253d28001e54167400066cddd0005440f968003c080de5900015080480801d75007f8080b4080014b08860880260d12ac006608003d71f090080120eb204002408d6c4b000044806408020c5025c148062080020b227eb88030080a5dd007828809a0826753000aa4803808062db0008fc801c374f1c003c0804f6d017424802008011e7005924804608010e70b1cd8806201e6640006493598000409bb5000200a1bd0005e5b6c5c002604b56800b452fa0000dc133158011008009051c9d0880f62741ec05149b328c0030054864004215ae90007e086a3130001a480980625c4002e08003d1113298808608015cd000ea4805808002b301188c80308cacfc0036080008908005db0443a100380801ea109adb08064089ebc3000018801410cdc00040,
  0x8787400046080be8d0024e4802a080001d080010d24b0a100ae25f8e400aa0800ec315b75080341e64c800124dea6400a40805fe7003c7480126b2ee8002a080001d08001e70f173d002a08000d34ff2b08004102108000201d54c002a43baf0002479d7c80048081d50d0001b880540803847024bf0802408001d308004a900ee4900040800337063960800e61b5bc000c373bc4003aab811803663b2b84000285725800a20ad7a4002a080016f040a50800603280c004e402b980006083ac0100007c80dc0e1bac006208012310cc5e08138092799900001080f0083728b0000b080ba08019b10a32dc802288af5800440800107026090801c40e4f8007a10279c002a080045545cad0806a48afbc0032049a98004ea691140028080162500366c8042080189d008148809c03dd10001e0809b9300210c8014022d6c005e0e28900068,
  0x20dad400203df0cc0064080074f009b648032080017b50ab188030080d68700366880824026b4005a0ac4a0002403163800500800ddb001d688024080065500325080040802e1f04c90880aa021eec00180da9740048038fcc011208010f30326d0855a09a3dc001808009c702d724800c082c43700062c8070080017f025e24808002dc1c00460800d3f001e7880680801021001318806415a410001e0800ac143c58480180800e8f04df7c803c080838f00066c800c08002f50053ac803e0800fbb0e32a88058080004f0513d8801e334c44002c08004cd00812c8046080021dd561988030080febd0003188102020f940066029ad8002041a928009008014b70019a880540801e4d0010d080100800223022f50800208001cd202b64805408002e30ad294802e02b18800a40800241039dc080100965a0017408001a32284c8803e0525ac04a20836337000078804a2e9ff40012,
  0x590dc000982b117000361e953c00100804bd903908480500801f9d06bccc806c93271c001c5a5d84000e080015b46ea28801803d118000c0823a4300023080340803e770548e880025100ec004e0a8bba5000008802ac43504010201ec100438082f3a10009a08336446ddc005e5611c800360803a5b023544800808030d70005b48012080074f0082d8802811af7800020802333000a3c80282e74e400ae117198004eb921640048080109100159c80369f1ec0007e02ba94003c062574001e0e69d0006c020f88001a01def4001086c5ec0008080526100095c8010086ccc100020480981327fc0016087e9bb00004880f808002950eb7f8805e08093b300060c80ea70c9f801b009df0803500801979035308804c1a154001202bd10000ec0a7741700000880220876af5000084805c085d85d0000448004,
  0xcf8bc00b84333bc00ec2b070c0276d200e00138205030001c0804bbb00037880180800cb903a338803c080011908001df035371001e116fdc0006080018d229ed8804808000fb01dbc8800251eb9c00460801c19000d08800208f94c700002c83a205c2a00010154500003208001a300cb5c804e08000590284008004080c61300118880440800cbb00451080581f7dc0001808011c338145080de031b0c00ba0800029080008b0848a1003008000c701c50080e008b04f7000040803c0808159006698805a07cbec0132080106901f21080400430b0018c04345800900800335120558801408012fd025870804ed5226c004016620c00066ec5f8001408000ad07cd80804e11d184002e0800409004368849808048010045d881fe081cd2d0000b480088ebff40066095d800022080159b0018e4804e3877e0007402a308003606d9dc002821225c001e,
  0x8027c5000ca0801c08017f302fc288024032220003208008597301ec80160eb050006c08075890043c882000800da3012ea8827407f41001b0141f90000c390408004e3d69a4005ab460180012451b24000208024d9102ca080184fb6500006324d940040080e417000a2c82f40800281005a3c8084084d12b00018c802410c4dc0002bccac8001e75f9f400300803fcd0009d4801e0879055000130803608876cb0000bc801e08008a511e258802a2a8e64001c0803cb5015d448060d63f8c003c0d7cdc007a2dca30003010819001741381480252113944006c2d06dc006a025c9800180805e2b01a4d8810ebf1ce400b40800b6500237c80b00c75640060060d1c009a1a87d0013a0801f1b01e56c8010080017b08001d301c11d002408022b700c69c809208000e308001510644b100d20802077000f64805e0800df300b670800e,
  0x80aee90083f480500808ab3001c34802208002d71093c880e4250d40032c10af48003a0cdc2c00080802db5024a54805404993c002448506c00220801433009e10801a080018d103e5c8030080080f1a0924801608007c9023730803e08020b9004bbc800a088ce57000060856a1b9f84007e08073ab002f70800e080a1c5002524801e7f8f38005408905b9000070800c0802615003f688012080a1ab0004f4804208002a500df10804626796c00364ab008003008000a30b4258803c2a28800062090a6c00240800107010274805e8bf2d80014080094f05ab50808215d85401a0cb33cc021c087cdc000a302400004a60353c0112030bb8008c08000df080019124d671024008495001f808050450007c08028080133700f8d080080b37e0001602e944002a080d3930006608024080247900d548808a09d25a300000c803cdcb45c001a08001c1033488803c,
  0x80d4dd0087c4824c0801093351d1c803408000df16110c8024104574002a0806113009150804a0cc9877000004801c08015c502526c806c08004271aac0c801240015800c017d10800120980fbb00000c80380800dd346849c82100802405001a6c800a080017f05aae080780800d0f003a50803004e390000e08d8107000044800a0368a0005a0804a4500188480d808005d115a89c81a6080201b007ab08046080010d169e9c801e023a4800061ca6340020082cc350006f4800a0800af3020f58803e08041ab0234f4802e022e900098080020b2d7e4080520adf6402dc47823c00320801843000f8081ae0806b930042fc806e0916580172080420500234c806867c90400d608123d300310880080800b0302d988806c080c181006100803c0a15780066c7b604000a08009f7295c9880500800df30b44d880b2080602f009bf480fc080487903b1b4812e082b17d000070805a08009ef0066348006080038b071dd08052,
  0xe241c00cc0809f8900bb14801e080240b002dd8800608184c001a0824641000908801c080040f00bc4080260807baf0057bc806c023c0c00040838dcb00011480b0080112704cb14811877ff6401d04757cc001e080362300a0d88024081ee1d000fe0804808001bb080070900fb9100b80a12e000500259c0004c18418800300800de54c06c8800e082134d0000d481ec08084050012bc806a0800959007080803657ce7c0024080004f080016729895d0008080edf50021748070086437900003c805a080049d0a6428824e0806f3d000a64802a080c86b000508800a080075114c30480a83bedf401760800581003ff881aa080277300e81c809a0800d810dede0809203387400fc080c8a100262480100814a97000cfc801a224dd0000a04d40c00420434b8002a08011ab00540c803004653c0012259380004a0802d1f037ff4803c22d7a40034026b14004e080c7000dacdb8240138,
  0x803533001b90801203294c000854b27c000c080481d003afc805808024fb000ccc80fc0802eb70004ec81160800a75001af08046cd40dc0068ad26b402ec04d72400e60800c5b00e6f08034956cb8000208032c9049d5c80300afc7c00a6081885f000d6880982ee118000a0818e5900012c80860c093800cc08001a30465b0804c08011f5000cd880549832b0001a080025907ea248010080033502b3a480cca7f5d4003806cdcc000a08010b13d89c0805008004eb19b9a080784b4150024c08013490227088046087d4d70000fc8014080043f0f339480d6023e980030031f3800de03f4ec003008022bd0017ac800c0807ef70027e4803eb47408002408001851e992080340349f800420d854c003c080512500e9f480660804787000a5080a42c4a78003c01c6f00028080004f1472a0804a080454900169c806a070d5803da36095c01fc,
  0x2178c00a808000b304dd6c801408006cd00417480160800305034d28805c5dcb80003c23252800c6080103f0700e480340516fc0042080615b00063082ea09954a900001c80300800683080c6c8076183d50000c0897f9100010880622e499c006c0800aa900166480241b1334007e1e82780046080d721005064801e085fe390000f0806c77c0580006080fb8f0001ec801a0265e8001808786a10000e88006983bcc004808003df013fe4801201b4180012080052f02f5dc803408000fb067c8c8002080a10f0042e880700806011000d3880e00800fa3005c38807008007372bbc18803c08298610005a0830e030a6c026416f27c02c40802aeb00643480280800049bb9e5480380804193001de480b80dad8400060820c7100118880202b4008003c6c19c0005e08001c9012e348036080092300325880060647dc00a8082a6770008f4803e0246400054085e1470000688004,
  0x809cbf00ee34804608000b30611e88026080e4710031fc80661226900036c03c64018c034c9c022ea4845000180806ae1022820801c08000df080040905b429002008004eb0c9218801c3be2f00044035b180036783d4c01d20810b9b002898813a33224c003a08000fb080018506f81140480800301008b20802a0810e4002c08004a9012ba480040a9fd7100000c81ac080e4e900166c805e061d8800c8080d591000818805e08185e900009c82220800ceb382c0881d00802b6d00873880820800685002a9c80020800cc7007b2080a209f404004c0227c4000208001190b51808022021fe4005408010210e8c2c80860800c110fcba8807e69908c018c083e8c700005c804e056638003a080062b042edc8018080827b002ebc800808001c900845c802e0800445231df88020d87b88005e1a829c004a080230906210880e8631668005c08019cf00b4d080b2101b5c0012082466b0005b88426,
  0x57468010e05d354006c0868dd100014480a2080015b6ac980830e08023530054dc8274082966f0001a480181071cc001e0800af3001fb080561792c400ae08004fd0800737004e69001804af7800360801fa50442948046080006108001071102e1003e179714004e091c8800c614b0f400ac082fe0f00008480620b55e00004081daeb0000d88032080008308000950d72050018080006508000e913607d0028065b14004a1c02200016080429100042c80780816a330013a480360800251b3e758800c0800c0b027600800e08007cf06c26c800a080c7fd000d5080260c62de500000480060da4b80132846cd4009604c5f801e408001f30fc7e084aa2c5bfc004e08870350000f0801256a03c00ea081ba4b0004f8800c080151700ab6080140800071025c78807c8c3100004208092cb00089480ce0c0260007003ae000026087cde10000dc801213eef000ac27a128002008019b5011de88012,
  0x800aab002204800a04b09000381bf5c00492291f2c02ee04a84000100802719000d20806e208d0c001e033338000a13293c0002329e10002e0805273039c6c8096080094f006768801e08093ef00039c800e080074f00adb0801240685c002a08027370899f8801608103c30014948092080160700d6d8805e08032e900ae3c801e08002d707c770803c08450350004c880920800f1717f714802808022390b474480180a7b82700000c80188657ac002a0800557ac66b08200080018508004bd00bb11014804812002d8080ab73009ad0824007c9f0009a08007570031a4817c0801073006184800621e2b80036081e239000824803401e6540014080051b02605c807c05259c003c080004f080015144f57500180800827004e9c80062029b0006c3cdba80008c59ab800043bc2e000140803c9700b5e88058315108018c5ce83000140917680036069e8c00b2,
  0x80006b08001910d841500020df1a8009c516d70000c0803be30486988012080100f001924804c02fe74002408000df60039c8032183df000527646f4000203b9f8000677c50401d8080007108000b3045145008a2270b8003c080003508000e3063ba1007808020a10179d08054a7b7e80036aa1ce40074027b2400060800115b11b88805e2ef704004a08035770017a8801608001991acebc805003ca640016d0b36007fe08161b3001aac800e05ed38001603d4c4006270f29800280651d8001a637024002e22bb88000626550c003e0b46d000460803cc7013ecc804e080045534807880de0a73ab500000c802a081dfcb0000d880180807033001458800e0804955002f24800c0356bc005808009f70050f4804408000df052ae480520817ba3000b888032547574000c06fed40060032f8c0066d6eef000dc080a76f005448801a,
  0x259998004224dc5c00561a67380070083c8270003a8800835a2780012084f36100023c802e59f3e80018029bc8009613bb940054a97094003e08175270003f880ea0806d2700bc3c825008060bf0003fc80020a7d80064808384c5000050803a2063c400061642500060080061f030b10801868f2800032082aa6f00086c8076080a309000450806608024f5008ab48026083d375000218800a02016c000204d60000180803eef001570807e08025bd02156c80187a55f4000608026ad0019588042080e84f000a3c8082124ad0000c05bd5800600801223004608803608000b51165bc80020805213000d7880040638400032b678740072080024b008008806008066cd001c58805e5509bc02dc03a0bc0062080020b104d80867c08a141d00001880423000003b9568c80140806e030028c48036081b37f00017080340802c87088b4880724241dc000c,
  0x808d9b00262480663c4588001e08000ef129bfc8066660220006c52f0a800640e0880000c93e9b8000c0800c73064290800e080038f04ab24804608000ad023b98803e08017ff03a82c808a08013810014d88022040b5400d41ac7a401b4080052906014483860803277009698815408051e300303080b008124bd000e30807e069be400c408004cd0040748212080010d02aaa8800408231bf000900802408000f104e2288020080094d006458800c0819e670002e0801262bb04004c080a2c50057fc801a0a9450001808000d301e4408022080016f7a316c8066a7a09000500803a6d0048108022080031d02910c8024998cf400ec084b52700033480640811e91000bf481c408743870001b480ee242700000e080074b10068482a4080013301f0a480985d5984034e18e3f00022817dac000c08001cd1d475c80600801a4d039594802a197d60000c03c7c8001408016930011608004,
  0x9511d802f28d08940066137b98001a08e69cf000014800414774400180800313017604801a080640100042880300803f7d0003f88016c111cc002c086adf900004c800c08044f9000604801826e474001c78c0cc0012080042d158f108026080055d080073700310d001e08228a900077880100803637017e98801a08c344900006480161136e80026bfe834008e028920004478bf1800d6712e0c014a01ee28001861e49800aa03bb1c002a1c52000048080051500697080520a5714029a05b06804b040a718004a0800f532c713c8004484a34000e08038b7001d8080460363fc00022a1370007c0803ebf0012a8802c4bc6a0000c08040f703b7f880120800a7560b78c800a0800c95656c708026093471f0000148034078bc4003808079f700025480540801ddb05e924804e31215800849f84a00078063950007e,
  0x4e97bc0074090865b000014800c0800f25000f34801c08000a708000df02bfd5004408002cf097214801e128300005208010910034bc80d40800185011cb48058109f1400620804831000740800a3f135c004a08000fbb40328824008000e39ab958821c08003df0072a080220242dc050c2922d4002e080183b0444a88002025da400460800907008d78800808025cf0024b8801605f9ac000208026290a6be88004080152b00453080b6081090d00062c8040080024b31a55c8060080019900fc6c800c08000c108001a5114b6500260800ac10952408078499df0004008004c7b67d50803026cd9000320800e8f1f61a480060805d0501d90080101377600014c7e57800a803f418005808000677badb880542140b000429d4acc00de080729b00027085c4097908000e0ee09c00c435fa6c000208004bd0f56e080180800175b1c7d080060801183002b0c800a08000ad08003fb01fef10044089fac700003880f0,
  0xc854800120802cef0025f480a00800ae501aa0c80b406b43c003e038f20015a197724014a0800823008688800e080017b0244e4805e04ae80004208029a1004104800608001cd1e9ab080120e135403740802d3b003ae48132092380014e04c83c006c08af56b00003c800e08002cf00a030804008053470033f08032370d740046080007f0a068080200806c5b001040800a168474006e080038f007c10803c1e381800302dc17800880558a800ba0800745024b94806c07910400320819c5b001c88801809e297b00000880120800b7b00409c805831b264003601b258000808f18800402972e802160802e2500432c813208015b50445f880c8080a0b50026688148080299b03aab883aa08002330196cc803a08000c70b154080b6080003508000d30baf0500160800dbd0037988026b742ec006c080010701384c80540802add00d40c804c0a8ab6900000c801e0802e790019088006,
  0x15cbc400b60800ffd01779882fa0814c8d0003f4834ed63eb800541e7460003a08012530524c4800c8b911c007201f170001e083a3870000848066037758000c0b9d3000060334d400246c5f7c00301baa7c002608001370176b08034080060d00a308803c02a81000080804c3301d42080ca0801079117d8c80b008075bb003544802e047d300042484be40020028cac00241b56b4000c089caa500006480640829c9f0005dc80e076e5b400760814f805ac144ae0002c0801475009ab8818c0800e9500fe50804e08044d7000fa4801c267f3c003c0801df907b444805c1cd70400165577c0005408008dd7d36588054056910003008001fd0071708008a81f000024080c1450028e880280b4288001e080244d02799c8068080f8ef001bec8016772d100014089d50100002880041f530000263ceffc0066,
  0x6071cc0052080004708002f90e5471006c04fe18004208005ad00a4f481a0080137b00ef7480126a1bd0006a08001b7653f94800608000c1070e908014080015d059b288004081a3090000c0802408001d3080059500b0b9001208013690095f4801a08001330dd420813c08004bd0035e880e00425f8011208001b1080029503d0d5008c09066c300001c81ce0800cf105da7080c6083e93300040480b402737c01300805aef00e19c8042940c9800140801d1b00af90802208002692a50dc808008c115f00001480160745200006080283106e07c802a08019ed0012c0807808002cf00b130819a07c394010c080d7cb00011480b014a19c000a08003b30350d080680801619271e408090038c60001c059f88009008003cb2731c88042081be5300021c8036080013901bca8801a1ca5fc0004080687100399c804e08000490e0700802a08105f5000444804a080025901ed28806a0801d87009054809e10000c50878f880f60cd84400040873c1f0000fc80a8,
  0x9be08003208d065d00007c802a08bffc30000808028684f900072029ba4003e080594d0084d082bc0801dd700a6688050acbe08000c0535a000ca0800241010c74801e04869000080893307000040800c730718000a08022090069fc8006080ea11000618806c080002f04bed08048254220000e02182400401506fc003e0b2d6800300c2de800f62e3e94008a0e3ea8006408000a3922ce08042080892d00174c80420212880008030d48024c0531100246050a9400ba083750001e0800b1b042244805e0800e4b2d2a7880c6080078d022ac4802668afa0003c08004fd006a4880520c17dc009e080266f001b98803408009eb005be080269ff244006408018c700204c800608001af08001fd012a8100c605bcbc000c08a0a890000e48024030cb4004ea634b800c00d09f8004820683800080800313037a788012,
  0x811b8100017480623851e0000a080388f00147c81400f985405e20d4578000a03450c000c08000d301604480088ac55c000408004b105d21c8150080378d012b0480961efcd8000c08000b308000bf23dde100481db4d0003008014750078f080020800f6700274480105f952c002c944a6400105c2a1c000ea28818002a11626c0042891520001e01f70c0034092b14007e081863d000a80816a082e37b00015481fe36ee3003280800f6b16db20804298d53400120562c8009801b9c800104f3ff80030080035501c668801408140e9000560807c0804bf1001b7880240800727016f20822837c5300068080690d014980801e5835dc00240533540076091c04b0000308056a6f15c001204594000069c865c000c3f67cc007008070e5005ae480300cf60c00a2080431f042d08803859c7680478,
  0x4d7f18006c080016f2aeeb0809e1e0bcc00ca482f40002414c1a800200345f8003a0819f43000144801a0804369000790813e0803e0901508c822c0801b41022be4825a081dd25000848805e0802fc3016e6c80242a5e2c00d40bee2c013c0809f730004a480028ad5e0007609c041d00000c81640800761009dc4800608000830af5a0804608003df0083048066038b3800320801c7300086c803a8a1dd0011608139310001dc800a0802ff500057080180800ed124a80080300800de703c960800809419000c40aa9280038080118d06e6188370080049304f3f881d074c2e800c4080067f004470802008204290002908010080024100f15080c8081a0b9000ce080042105580030023f2800324588b400361c4228003a67b66c018e0804dd7000fc880300b1d37b00000880880803481002bf8801408806590000408082d2e82c008c0dc95400220a5c60007e,
  0x19fb38005e08001c908002090365f5004a8a4ef8000a08233fb000414804465c5fc001808007730941d4800408082d500363c801e0800599139428806e03a4cc0046080008b1986008326080184900f274818c145424022e08047bf0388c0803694147c00d805ece400d20829ebb000080806443fed800060800f29051f248024080280d00cef48008080009d14c18c810015387c00546bd84c00b60800283167ec0800a0822e73000834801e08016e50095108020080061101787080582ac6000048084d7a90002708008317c200012080038f058e7c801008001df00f1bc804e0800f4f25ba808042dd651400fc080f4df001cd4815c3ba7ec03ae39fd5000b608005810243dc8046091be91000018804e080175d16a97c815239c18800542128d000ac08008f9d36428802c08153a7000c208028082931b000b10801404bd78002a080079f0eea84802a08144ad0002c08096080b4bf00064c8016,
  0x801f01126d44805a054fd800e008f2ecf00006880100812f8f0002588048133b7801b008044c9052308813a0598cc011e04bfa80018080612d003e288014080062301bb00800c0800e4b35261880b408154ed001180801e081c5790017fc80360800de700f068802211d77400060807a4b0014e8801e080010f0517a4800608000b5061440806828eb30002e080071f52bda4809808001eb06469c801e08009e3009908801e08099cb0002d4809c0f5b24006a0800305007b60804a080391d00138480480808b9100062c817e150e400528080048b1bab90809808011ab0299c0801008002810b6ee080140802f4504f088803c063b0000660801e9501196c808a080a9bb000aa0803608174550016fc800601baa800180238d8004c0801c270a42e0800e17fa4c000a0800841012c90806e081d51b00025c8004080141b026b5c807a0ec6f8001e08014bd00143c8054080029317180c808807a01c0008080632f0040f48006,
  0x801723000f3c804a0801c9902a6e081f80a03f001e00b73d00006023f5c006c1214ec006a080015b08001b10266b9001a15250400100800e350029f4803c06b4540176080083314650080302a3920032a5bec7401ec0827b7b00014c80284f62fc001208001677b8a00800205ec2400462b7a30004e081b30d00066c803c09a08c000c028c7400061f38a800320b31dc001c08001bb3da6c480245c13fc0018b903f4004808005991953fc8054087132f00006c804e0801df90055b0800804a240005849b450007208a7191000024806008001df010bcc80540802975006d8c8038da485c0118acb6cc0038036d640006183d7800d09a8768004a08001d3030f948052080061f0d96508056060a7c0046080004f031218804e1ebcdc041c08009590533a480700386ac004408023e300625c80127ef9880016,
  0x80007108003f10520750044080016f9266e480c056447c002208008db1bcc008054881e080014080015d27fef0800a08002939425ac801e080263f000720805608002dd0800371021c2d018a08000b3080028d067fe1015c1141f802fa04f6bc038a068220003c32fe9800200800e6b0012988022080001f195f548018080169300a9d48002080392f01699080481ff660003c01c9b800460801bc500c69c8024098244005c08016450017d4800c09935c002e0800f070401b88038080430703e7e8801e80eeec0024094c3e9000014809418f9cc0038080edd900018481da8745c801440800d0f00c920801c08000df181938806808496c70000b88166086da1b00009c806c02a59401a6045ce802fe1042d40162187638001a080038b00c02c800a0301e00002080085f0097cc80220819f390010388006a05744002604534000160807b4f0004ec801e3e97480012d20f5400c0,
  0x5c6c5000b808005ab004f8080bc0badb8007606921c00fe08001bb008c20812a0b1e4c03a4082ba050008e4801c08a2ee1000084801a0800abd254d5880780801051006308801e0865ee500002c80040805a850084fc800c033894002c0807c930018dc804212da5000b808000c103bb80800c085368000e080006d0322f480940800481a0e39c806005a1ec0338080575f018a3c8042080c00500139080241328a8000a0800a3d01cddc80260eeec8007008018eb00efe88036080048b01e39c80540803cf70005ac80aacf778000100803f8b0007e08060080020b7739a08014027fc8013603ff2401dc1eb374000c262b4400526e3298000e1561dc01780803bff031e54801a2cb9880036080649f008d94811417582c02ce3158b800020802a9d001d9c804e082009f0008a8800a080044f21a02c802c08029470785cc8048024f5c003608012d1004660806a,
  0x8003e5028a18807608005950033b480740821a91001474815004fe440060080c6b9001f5480fa08084a90014a0836e0876a9b00004c800444b0a4000208006fd0038c88004081851b000510802a08000b5d8c87c806c0800e873ef754812e0857c8000a080008b01c3a4800208003a111453080640800167bfeff8800602280c003e0efec0002808009f700537080b40817e450016f880c6080042d04f7dc81740bd02400264dbeb8002410b500003a0834a810005ac803208694a30002388012032e4c00185d8da400ae08008e13efa288318144e48032e080727100027c801203136800209498e80036080079d0fe2fc806039de940028080029508de4c800e139e10003c3f61a80016cd99d4000e0801337049f3080120311ec002e0804be5042cf08038082940007601b9240006202338001ea8489c0146081dc4b00008081960800d8b09a68c8032,
  0x80883d014c00838e0d7214001e0808d01004ed8804e0e8f44003008122c900042c802a65821800182d58680038080055d0bb828800c08f0e00016048834001208006a1017010801e0804f2d00813c803216b13000a2080018d08002ab0123ed002e1dca900002080827b005e3c801c08503b900021c80900800283aa9274804a08277cd0000e0809c08cd38001e9831bc008808000ad09bf64804a041dc80210080018501ae4883b804e4c8004201d664002a665fa000ce08581400220dbb4001380800133080045d0196b10042081770d00012c800808010c116f70c801610bd5000200815f9b000110802a080010d00eabc801e23b24000420816c7b00044c800a084f51d00007880323ba164002a080c9af000470800a0826fd500006c809c3db7bc000689cfb8003865c9f80096185d4400343ee8fc0080152f84012408002f9015f9c8002,
  0x80018d029a3c802c08001eb0b93bc801e82b8e00034081439f002d78803003e658003854b3a800240806bbf000e608054080c7a5001718833a056b44012c0800c891dd7ec806208122e7000338802a019fb4003a02fca0001408021d7008398802807888800740b9800001c0ed9a8000208030fd0038ec80400b486400ae22b31800c08cbbd803809b7d28001208072170002fc801e142fb800100800c2f0414a8808610a524000401ebc4004e100000d08000df4403b9004e0800313016d04807404c9940018168b14008408030c7052ef480409d538400ba04c51801380bd5e8005001d6480006a1bcfc002e89e2f0001a080ffc01f2023f98002e08008ad002154801a2ace48001808023d500cc58803c23e540000a08196d30000cc8006080228702652080487b7d1000500803daf0057108438,
  0x26d0000060800ad900714c803008669f500006c80c021f3b4001208da11d000030817c08001b7038a58801c080914f00a140800e0800b650056b48036080ed5b00141882280805a4d0022d881ba0ac86c03c208e610001208009a3002b7c8016596160007808318dd0005d0803c372b88006830d3a8000a08a08f50000e4803e08050b7032938805e06438c001a03c6680094080063d0048c080420800871023004803c0823f830010ec80180800443062a3c80360801a510e47f8805017bd480012080011b374bdc8030079c6c004c080f21b0018b4816208000e5037638807a181924008e0800cfb04b1988002084f21100007c80829f8a900018080079d00c360800c082fb8d0009d88036080238f007d9480320800acf002e78804621309c007827326400920828205000a28816c126f00002406fc480044a724b0017808080770036c08306b6e86c000208000ad08a890805e,
  0x10de8400481505440034083ab7700015c804204cef0008c460f78009a01ca7c0074080015b054c7c80460804b1f000e108032b3fc2c01a8080040f00564c81be3415c0008a02621c00f6a433c00112082f1b50001ec80205635c4001202cdc8007c05c7c0001a42d57c00166486600020080102533d720803a0803f6500e04c80020322b8002a346f9c001009cf54014cdb42d400580801c8105355c803e081b0e30000d0805808000df0297c08048a644f00006080abfb00051c800e0a14b010000088024080518f003040800c0801cb70ab8d88192162d64022e08076b7004cb882f817ee1801a6049cfc00ee080148d0f0ff080260be6297000004801e0805f3b001d188028080035f04b76880240816f9f000ab080904088100050095cf0002a81e96c00122f6d880078084408f0001d88028503358003c,
  0x30ef40006310950001e484b0c0014089f5c0004080036d14099480840805a0d0005648036080027708003d7006ab102240ac17802e208008e94f4e9482ac08309890002848022080042d005b08800c772ef0001e080124702646c803608063c100d0f880080816baf0000b8802e08001a51c97648002af5de8000a080089b09f72c800e0800335108ba8802e081980b0000b4809822e68c0034080391d0018cc802c02026402340280540016187998008a08871250000248012080000d08005ab1f2571004806c900000c0800c0704dce8802c0800833001df0803c5a194801184e4f380360046f680012080c829000a8c825808002810233ac80084fe3dc000c080021d00e204801823d434002408002ef00f014806408003019db3cc807a29a62800ca087979900008480d80816df30003fc800e083112f000788801202be4c001e0b521dd000008804808035b7011d6880760803b110280bc8008,
  0x8009f7bb15f0800a3165e4005002e0ac004608000bf080019902f971008a3d398c0002bf1b78003c887d80005a054bcc01360503a006a41f7a28001c048a20004e080135d07a544800e08025f70041d8803613c03c00400805491000354803e0808821000d40803c01cc880018329048000c080139d00be008004080286700f0d88062080259f0308e48124080103900420c803c0823371000504809c080309106ec1c805c03b14c00121ce9e000040476e800061216140080080291107a18c80462264400018080329f005c1080080801c2d1b3c8080184558700010080f1b7001950802608573e3000044822802506c0414201be4005a302a88009a0801003185e2c80f0917de4000e07a1f8002804e1c801400803bb700059880f6080e2c10062148034425d9c00080800c5b103d3c803410e12c003c0802653004d1c806c,
  0x801181189538803002a2a8004206a55c0016080010d1f27c8804814ccb8004e08007ebc1587c810e080004f080028103fcf10030086ac2700003081d008c9f0040e18d2c4020a080015b0607a08010031a4000480d9cb000180800bf5005b80802c1a76c800700800a6700b298800c109a1001280766a000c405d0a8004a080406700c21480240eb2140004080c88d00024c800c0215ac00540800641b9acb48030080075700417c802608020b100b2488036081758d0028f481da02ea08005e08000670aa724820008042f1010664809aa2f3d8009656dfe400140817e330001e4808e08025e1002508806e56773c01e00801bc51f91a482a60515600004311838006c16e540002a0800a7f1d59a4800c08010b111400c803c0801d63095f94806e080033b02a100804e03dba40028080503503b79c800c82263c017608001010800611020dd1000c137f180054,
  0x80269f004ee4801a08017c9000fa0802ab30624001c198b4c0026026258002e080929900398480328530a8000605cc9c003408001a30233c480980813589000344800a0a42500096080a3010001bc801873a5d4000c080e585002ea4803020ca54005c08001b100a21c801e0861b73000028800a08176b30003fc802a0802683004e60801ab2e644002807c2b4008c48a09c0010080016102bbe48114080006d08001a5045aed00fe0800f171f114081808d49c0005e0200dc00ce08001370a503881a436eea00372401e9c000404a814003608c2a17000048802c1f91f00060030230000410f2d80096080015b0276e480a2080c6eb00046880740803c650039d0801e08ec501000014803a0800abd73cc2080140c11f800160800905003624804808000bf08003130d4485002408008bf25f5548078080093532e14c802a08002a5ada390807209cadb500000c80060834b310003c0802c,
  0x3410a400162b84b000380809f95003520805a080046306d31c8036080357705e34080240800d8500863881205c5e5801f01c5e280018111f180014a57780000c3190e80036045bd40178080006704536c80f2199cd801ce0c245a300000480360814603000da080160801a5102d74480960803f7900b748802a0800f4300b4fc8060084dbd300011480380626b402bcc07eb400ec0801d090098e48004080009d141f0c8032080024105f8d880f408000df08001c1090a21004a06ff640006214a00001008002f5027ea0804e080066504005c80020800097033bc0800a01c5b400540ce9f40002032780001e0643fc005219dbe0001205f2bc0026515650006011dc10002e09ed5400d402133401a20623b80518739838028e2038e400100802531002a5480300800b5702a92480420815263002628801a03656c0028,
  0x8078e500239c801e086519b000160800623a274003c03248c001803f93400120ac918001c080b705008310807e482b2c004a080031319d500802808083dd0005d080021e66440016218280006206acfc00280800755002a6c80d2080001f3aea08801e0eed04002a08095b70001f88140195478002a01f364001c5d558c006e03f1f0001ebdd754001c080088304509c8072272d7803920806fd701b5248228080013d08001cf03c3d50262020940000c080038f013338800208044db0008bc801874bbc4002808d1c8300002480325789c000883d98f00038080031d012ac080b841c25000425a0c6c00f20809d3d001088808808367210000a8800e158c8c00104b011400480223bc00260800f9502fcc0800a080d289000dbc8084467db40018080457d0003b480c60acf6801327b4d7c021c2ddf140068,
  0x8002d708b2d0804c18c64800386abba8073e081bcef0000ac8106022740000e080454100ce9c80040401940006be6470002c0b1fc80028081294700109880240892d0d00012080ce083036700008c810c080f65b003a8c806008a893b0000548006029220004a0801aab001de4802e08007b50020d080360800fd3005bbc801e0816b0d0000a880141929a00006027d6c000c080ffa900020c80100814f1500081c80021b9ab800f4378db0007810000110800035683dc102d6080095904b03c84c40c0f1c001c0aac4c0014080061726077480280802ecd00150c80a2b276b8000e08015cd076eac80648b4eec004a61cde000100800bfb020100807808685fd0001508060089a30003c08000a702aaf8804a0801fe10063d48018a69b74000c0800b4748e1bc80300802849005da480d8080074501289c804c202ca401580ad21c004c080024b02234482e8080b30900057c8530,
  0xa2ccb803f4080119b009b40800c0845f0d0000a8800e0800647064fcc801816d42c00100c10bc00026b1f98001c080003d044400806e13b46400160226c800b4081d7f7000c30810205becc0042080082300832880540811081001da080c208000e50304c48052080c2770002e882061eee1c001203351800220801915062c04802c08013df013924807c080694f0005ac80020800425003bf08018458d40004607ac6400060b6e08004208003df02a954811a080028109ee50816a13a35405260546900038020c20000c080023300bab8800c0a2fd4d0000108006253b6400402462f4004208080cb0034e08024192bb80060080769f00061880d408001eb28859080764d619c000c12b2d4006e4bed50000c26d9e8007e047324000c08019b500091c804608009490939488066080094f043d048056084aba30000a0801e081e9f50001cc802a,
  0x8000c1bd6460825208002bd008abc8064080b0bf00bdb4804e080018d0aac28802a08033b90009e4800808150b50012ec801c7a7024003e08017cb04054080523b811c0032085aa990000e8809ad74b04005c1d176c02820640b8003a82cfbc020a080003d080007f0428410110051ca00090080110b002c8080ae080074ba96f4c80160815aab001098801208009250101c48084080014b08004cd00dc45006047214c008a08006170cde1880ec0cc460019e08055970067f481740800119026ad48070080188500630c8084b1d3ec003808032b300510480180809b8d001d6c80a608003350bbe18801208076b700093c804a02831000880a1ca0010436e978027c08005170052a0819805b970001ca33d88001e10d664001208e79b300001880180b9c8800440330e0001e08002a502f7c4800a08000c70310b0800c07d8c8006027c58800cc080a37900a4a0800c080007f080016f021b2900b0,
  0x306b8001e08eafc003c0800a7f05c93c803a057030001404bb68002208054e90008048042080004f4592a0802a080e363001a94815008006d390e8d480480800d85018e348062080070900cef880420802875001454803a080063d025e60822e095a240242171d40000c080013398a008800432fb20000e1251f4002a080002909425081a404c97800cc01cc9000360caa251000004801e05e6a8017208005f39a4ae48056080a793003358802808001cf1c186880080805cc9028538801c0808dad00ca80803676fa1c000e03b968004008088a5003a0880f00b98c8001a96127c002a44d3b000f4a10328013e03fc9c0318ad0d240036080ec29000450803602976c02180800683b9450c802a080d463003020801e08f36070000648066b558780012026f84003a08407b100018080060e9db4000808047ed00bb0c809c0803a630009148066,
  0x236cc004e2887400004081091b0031c88020080003d784af8805a0db00401a4086930d000044804008006410f690c801a55bf280022d16db4000228f78000dc08000fb08001910313090054078060019a1515dc02f80261e4026a091913700001880060801087002ebc80fe01a66000240802f27033fe8801808020110076b8800a0810b7900042c80da0800053098da0804608001fd029bbc8036080b7cb0001988024080245f0b3e2081d6080389904720c80280887abb0000b4803603e358000e080443f000694809604a9b00090076150003c080109d1e120880820800f0d014fc48080081d64d0012ac81d80800e2f01a9ac80f808004490042f48144080259d005bc4812c0806a75010d3c80d6105198001e1c0eb400202af8b4000c03664c003c0802629041fa4801c08017f3001914803e59ebf800100896cdd000018802a4e3dec0036081b2ed000b8881c80707880200,
  0x819e8900019880920802ae300c5d4807eacbed80004081023d004140801a080025f04231480120807207000838800c08002ab05bcd080400801733002a90800e4888dc003a1db140000233a364005a168e6800120801a2d23335480642e730404b20800a1f004c78804e0801b2500341c81ae0801a4d0155408324084950d00004880063f52140020174d24000a08015970010c8804e080039717c2bc800e08011831dd320800a0800251052be480c2490d98003c080015d01c7908006082eda700029c8006030ea8001608001fd01a93480020800223080055d009899001c08009770074708008081a25b000140801c86e03800ae9e6bbc0080080061f017f5c816c084c1ff0002f48026bbcce8001010aad8003e30fd0400dc0ce34c03545fa024008a080038b934ab8801e080049d0110948098080222100c8cc809c19f624000c0809d310002e480cc027d0400060efee8001e,
  0x8098410004c0802208004eb08006070038ad00784fec9c0006b0808000aad683c400dc081a23d00051c80b008176d5000ae4836c0805b7900d37c8004324ad4007e3b530800f2080bc990020a48042dada10037208dc77500001480961c4e400052841bb4000601d85000023a915c009645a42000520801d210233f4800c09c1c9900000c807809bae400320b89100004080036d080041b009e59000e17daac00580a8534005a4b09d8002a94e87c00320556100016077c9400440c965f500000480167095f0005a08001c9026e8c809008008cb003744810865919c07680800f7f001584803e0c2d800022ae38f4006801b30400540832e030001b4801c080035549041c801e024090000e08007510110d48006080340f005488800c421eb0001c083358d000078808a080444b0014ac802c5d41cc004808002f502ec64803a,
  0x80b58700b2a48194033e44004808003f5003cac802e082588f000bb88174080004908000a3329671017c08013ed004f488034412d70001a137cfc005a080b5d50010188004080018d0172e080b433be38002608064a3003af480ac080085d0b84f482e808043b5000eac806603cac8004a080107900151c8042080017f3503e0801e0800e7500bfa480660804e0b001bb8801c0803217011ee0802c08011d70037a8800608024d9000794809008008519584fc801804688c002e025fb0007408f468100002880221339bc00bcae334400340620dc025419828c01fcc23a840042080139d003d20801a0800281d803ec80de1477d000460800a990c0e4c800808000a30d28d4803408000e9080012504bd45001433fa24005a081f6ff000bb0826a04991c0016199410003808003290093e0807003e5800102034a64006e08a498d00002080600807183000e20801c068f28006c0800c5b0260708008,
  0x2fa780038d35ba800180544a800180800c5b0189b8800408002f502b86081020800e8f00eb14808499417c052e036ac8000e43e5fc00340800dab16500c801e82f60800080800dd3024ea880840800869005620804e080035f00662c802e2d5e98001e0e403c000c0800f670d3734801403e9a4009608007370062c080040f3738002c2a08e0000c080011908002cf0ac64940342d98a0003e19b38c007269e78000222a3dec00b008019a900575c80700800455d051ec80140d703c00a808008832032dc80360801fa5000db8802a0800a810024ec80c4156ef4015206eb5802e808005fb0025d882b208064f100ded480f604da3800100be6f80030080f5950024a8804250f64c003c0800d8100162c805c08524c900008c801c01aa3c000608005a70a4700803808003590052d080460fba540012080e37d006de08042080004f1b41ac8018,
  0x1fcb0002401d538002c0803067000d1080580b3700002a04e33c003c0265a4000808096cb00a2c480c408002a5045294802a0f8ef8005a0c58140002080b2010008f0814a08111710053b480461583100042386064005008042190005e480047033ec001e0593b800245046c0000e0802051000d4c80d2080014b08630080280815265002310802410f4e8001808090b9000498806003e088009c1e9e4002300813c970010a0828608047e1021ad480180804bbf000fe4803008014e7000e048026080e1f700543880dc0800e5d0459c0801208029c30016a4804a082050f00119880c408007090be200806e0ca834000408037750004d4805ab533980044031f60001e1af46400120807d45003380804801c1b001060800a6f01a4fc801a1c3210002e092e40700000c8086a37a380130082a8a1000108805001d93800dc0800209129150800c,
  0x20f1c006212d430003408005a70138a8802c0801085036eb080880800f5301be4080720802b27000e7c809c04a6dc018e18a4d800ae08ab6a100009485fa05cb88027c054ac000284abfb000180800f0b060b40804e02f454000c027b1c001e01bcf000064963d4001a01f2d0002403996800360877db90001b4802e0800b2d0069008012620f4c0024081c1b700009c8014923a44001e04bf700018bca400005e26ae34002a0d62300006bb9a7c00180c78fc001e080009d08005fb030a690050080a39f001c1880040468f000420808119007554806005a924003c080003508000ef11457d006e0819c810001b88058132fd8003608017b30222fc802608001e706d8d0808408a758020a093e240348271de4004e08018d7002c68804c0810a410001b08042082ef790001ec801e0a4670009208000b301e884805e,
  0x89ba4f000078800813190800160ec70c001e08006a308f43080868647cc0010080006508001331f7afd00120814e130000c080384cfb50002e08a8e4b0000b4800e19d8d800a008120d30013c8801807dce8003e0804339012cdc80160800b9b002dc0802a7485cc00240f5f64000e083b11300006880600d3018000c4cb19000de080586d0013cc803c20803400d8244a3c000a080068509823880360bf58c00249d092c004e0800b47011da880ce0816e830007ac81120da448005c0807c73001130853a085011f000094823408000a708002230248a5001c08031450008ac803607fe30005408010a53c2598801801dfe800020811a91000df48028bb8534006208000b52d3880800a080070900a82480b4080120d00b64c803e2845b8001802e8e800040ad73000260328fc0034080109d0068dc805c0b7154000447f0ac007e08004930def608006,
  0x3f626c01420e625001c208022250007a4806c080105100282c80b4080011b0783cc800201dac8002408000bf249c808030080ca37001e2080282423d000200800061080037702981100ae9fae14003a0800a9f028d4080085d7af000a80800b0302596080180821535000170803a080401b0017ac802c2229c400a608021d7014f28840a080011508005cf01b35d022e08096a7004be880fc130db0000408000710b65688054324300003019b36000fc02a31800500812c8f0012f880240800e1d0ced40802e5d5cac004202ec2000120805afb02685c803e3ea440000a6a5c84001408faa1100001480b43d3f4c00340e5f2c005010000435e3f4c802e06f138000e37a7340076087bbf90000f08012080b4bf0001ec8018081456f002acc8008080e7fb00382c80280d302c000c087915100002480a20800119080016f0afda1027008376610000c08110936b6004b07d974000dc,
  0x806d31000dac800a08004bd2d6f90800ecd430c0018089e36900004c805a08043a9004f708028084bffb00012080e6080acbd000c1482aa0809733000780820608542ad0000ac8016083188900007880140808215005aa0802802c790000808008dd00584080225d971400960800199009db0807a111334019657927000c80b0fe000120e948c0004080006d0800373023755003e04d168022c0800265080067f00ea6100080457f000046014e800060803f0b000aec801a1a13380022080008b09fdd4836c0803afd032c048180080892300c54c80b0080c81d0024c4803a08e8c810000488012080074f003d2c80140d9864006c080023b1d9e9c807292b3700058082bec50001e080fe080acf700088c80be086bbc10001f88054026b80000208004cd4a8684800c080075100522480303837f4000a105270000c292428004408002a1011ad0810e0d34b40082161070012047a39001ee,
  0x17713800d2080067f6b5ca4802a09aa40004e080cc2b003234801e1734a8004208008051ac6ac805a0804a030007b083ea0893dc0480241fa4005609a4241000010801808001af049b80803c25bbf8000608002810562dc80460800e7d001bf0802c08000fb080017b016ee900700800b5d662688802c0864cdb0000e0801e08046a900101c80340805a1f0035ac808a08ca1ad00004880200800a31001fb8805e0800859013dac806808b26a500004c80100f8db400180801c7301b02480020800a63001dd880400297a8000e080b7a900415c8024104614004c080016f04a754800801fcc4006a080023b00730882fc1bf4d00100080b56900b79084ca08006850cdd0c80360800f29054ef08028c54660000e08099950011d48034080037700792c8066080170904d5b080380806467000b60801010968000420800b1b01d4fc80aa080d68500359880120800b650291dc80060c30f800220802f7d03e22c808c3abb2c000c,
  0x804e05000fa0804e08003a101ce64841e080004f080005915e929010e080b17900129c801408058df002da4802466a304002808001070b811c801801a304006e0cf9a0001601a8bc001a08000d3016580801e1405b40076080385f042ca880020229fc00040800551023ff480060801cb7000b4080f218584c003c27f9f4004c0884bdb000024805008163d900028c802a080187d07bdb880120800557025e6480a00800b8d04faf4804a09b3d0f00002080d27dfd8c05469d7ed0024608023bf0556b48004080147122f7c4805c0800df30128cc802208001f30073e080a80803277000d5080080c1340003043fde001060f65040050085bae70002e48004093cec100000c800802c974000a2d3bb80056024a34001008000df011dcc801208001b1013cc8800c08000a7020a00801208006c5333fe48026081795900037080160800ec3031eb4800607ddd8000c0506400018024a50006c,
  0x80094308f8e4802e083bfdb0003d8807804f1e800d8246cd800780800185019a2886080b61c8001808013f9015a48800a0832b670007148072453f90001e102c9c0042080ebd50001b08054306618001403752000ba01f9040028082a5e7000504801a927988002e0800ed502c8bc804ecf9330000c08013492fc7188002080028d03babc806c07d4740018080dfc7005f74838808006a34ea17c80068b3290004e067224001a080605300176080b4081188100044880160804bf700030c8018085c43700024c80381c1c5400c6080020b018320828285d2fc012601eb5001a4d35f88001002c358002a39192c002a0801b9d0e5f8080320800b7b003334803a0800af1162a0880140cef8000160800db70048fc8024080357d00972c800e076c90002e0806ca1006504821608009050023b8803c082bd93000270803c080823f0001c880ce28706c001e,
  0x80425505196880600abf55f000008809c0f40c0009008009ad41cde0801e08036e9004b7c80540802f510013e4807e027f40000c9ffad8006c2623f0014e235a4c01d4075b34000207ad9800462a7a340044b65d3c006608009f50091e8803a08000c503519c8018027954000808068990004dc80120809d5b00bd10801220528c005408011c50045ac8048080c2bd001064805e0807759014958805a080672700a5cc812802f1c4000606d768001e0671ec002a35f79803ae44a4c400940802fed0246b480562b8f38003405fa00003e107ddc02460805ae5001168802408000ad03e170802802706000120801ca30cdfd480203459a40016080010d080013302caf100300800c9d3e33708054080031d022338803208551dd00004c800a120d500038080033702a620801203913c00700801981003a5c800c038cc4001e08078d3001698801a,
  0x8025970318c08020082376b000a00804808008ad45cd3080281d2020012c02b39800e408054b302df0080a8080091d11ac30803c0451680024080f319000450800804dea0010e1610a4002407c51c0060312d3c001e0801169004e80804008113dd000300813a0802975000694833a082a191000768800c08000351da600802c17ded800102eb648004408000a708000bf05890100be01c6a4003808046330212ec80be08098fb000a38800e0800e8f03b684802a08001cf0e3968801820cbb80028080334100280880140800f4d354280802e0800cbb21c384800e0275180018b8ed780018bcb978002a08007f700fbb4809608047bf009a28801c0800097020550803e19dbf401140802add00652c825c02fa5400ba08375670001e0813e080358f019d9480ea6a38f00012034ddc0044094e1a700001c805201c98000300800fbb0331e082f41835e8001a07f10c0066,
  0x177918003c080c9b5008dc080183b5cb000e408020630009d8800c082100d00033080620640dc003c2ed6140018025e34004c080197915633c803202cb2800940800577007aa082c65c992404022544d0001208023e303744480100801cc90028448006125dc000240800a810ba2e8800c0220e0007e088a1c0090080018d02dabc804229ea40003c42c0180066080012508001b701d7cd000808020b10007f480061570600060080326b00d52080160800b519bd24c805602642800480801297007dc8811808009ad0103388188227128000c08c20ff0000208010080003b0800071dbf24100b408098bf000ca8803c080371b0088e0801206f4d40074090ce9b00002c802e36ffd800ae0cd40400a8098d81100000c8236080092302a6a080ba21f4f4005e11ebf000d80800ae702cd008140083e78f00008080a608020ff03503480268bb6380144080274d01a3e08010,
  0x37426801e00f6d38003e06f844001225dd98005408015252c89a0800a080004708001fd09138d00120800d0306ecb8806608005e700294c8068446314002452c01c0046083097d0002288026166a2c0030081a73700010480720800cfb02f2e8812608003d14d08348004c465cc006c080083315bea4802c06a294009008011d70338fc80160d9ff800500800fbb029108804009b2921000018807208020330ac2fc804a181d0002e208002870800529005f3d003408007db00d74c800c08020e315303c80180f894c0110081dd5b0009c4805885ef0c00a40809d9f000274848039388c0094083b1e30000548006080029500a5c080840836eb7000168803c06f540000806ffd0004808003350272e08004311c28002c08021b500094080223940bc00120f5e3800300804445001008801a0815eb300016480105492dc00301a0b7400ae5ce668009808113590002388040,
  0x9fa4040038080c98f0005ec80b8028bfc065401c4dc00261c2668000c0803347013cf0801c0851887000258801471bc90014a0d447c000a26bf38001e03ff84006e5d8630004608098c90001a48012ac96e0002a080078b0120848054022f1400261151d8008e01f10400420804c4b000438802c08027af0c002080300e944000760803b11007bfc806208003730267d0802a09165bd000014800408105730006b4802ca5002c0060d4c314020e08006fd47400084be0800bb7034894812a59007000120801aad0060cc801234051800b00827d970007d8807c080010d8848b0802c210428003008af559000028800a080003d03fad4807208007eb0496e080380801fbb01ccf08064080150b011238806208000df08002950140ed003602e8280028080024b17bc38809621b334009e08022e1002bc0801e063934010c2dd074012e08000c18952b08334,
  0x8010a300b62c80160b9cd0005a080076197098c809e0800d03015f8080180803d330058f0813e081a56100222482580800647005924826452feac00246b9a5c0016029478001205a7ec004808000fb02cfc4800c0800905b9f3f4806006a35c000c08008e9035ebc800e0831a590000f8800408015cd00a0e0801e09a62c012608000ad0ed01880060800469005c4c8048b70c3c008008037ab0023fc8064080152504ba5c8024023f4c00241fabbc0030080032b0800359005bed009c080071fc7830c8006080161500ff00808c03ba88001601ba74001208001c92cdeb8800c0800757142380804208000bf080052f046f45002a08002411cc938802a084db3f00008480301d18ac005c0806c65001c248024081227b001d0c815a08042dd000540801a0a364c00a008003011a5d4cc0140800d8700530c8034080062f5051c48092080250100fba8805203215400180a5dbc00420800b5125b0c0802c30ebb80166,
  0x80576d00147c800e08004a3006e188034080227f00075080080800c2f015b6081960874a40038448ab4003a080800b002bb0800c080382100de78801a080a1b7004cf4801201cc60006008000a30405e0805e01b924024608cf545000078801e91b41400080800fa1007ad4805e084da47000030802a080db310002ac82060804357007db080c6080024b050e9c80120805c0b0202408046028e84001a0248800006080002508008a506683d00300819bfb000574823208000c10d1970800c31e46800140804d6b0155f0800608534c700025c800630071800dc1a2260035c080cb53005f18806008669a7000028800a0803c6b00990c802008004690252f4810c08015651c50fc802a080091d008b688048080050b002fb8800e0815d5700014c800a080031d008aa8802c02b330001c080132d093378800c0969000048080035f2716b0801a080010f02b80480fc65d9dc00a60800239080036d006af901e2080296500de1c822e356c98001e,
  0x80009708002ab0be3d5000809dd44006406c57c037215612000ea080026b6edf9c80180800d210030248086630610006608019cf005a348030080020b0119b4804c1fc1340020081e15d00017c801217886800840872c970000a0810c081e1bb0001c8838a080199300843c8006080189b07d3e880127d8074006808000c508002f501ec35006008db74003c086361300002c80062a1550007e0eb4ec002a0800059039b60805802ffd00048080d7db00012080500f2e000120080122b0152c08004080683f01ca588008ca95c800e817cb9801b2080552700920c80160800a85006b58804a08c554004228c5d0001631fa94006008055e70010ec802408ef1400a8080010103ceac80b60811cc50002c085a0080040f03c200803a14b224003e373c90001003f930005408012af046ab880380801d3f000c08802808001c1069ca8804e0803b890003cc80140813483002e648028,
  0x802ecd0047988118494118002c080f911000440803c01c028004c08368ed000330800e03c40c03c003f51401ae01ada800740800b51002bd0819e0e321c0024081a5010016fc801289b238001c080f265000a508018066cc000900800a7b1d7de0800c0800a210016f88084081bbf9000480807e080028d01389c81a008dacc9000034801c080d7b3001cbc80c804259c00280826bc00020d1578002408001850245e0800c07ac78007610001510129e4c0020802c0f0034e880662777e4007e08010932044f083ac08070cf00a8488090080735b004c9880240808fb9000a50805a89f1fc002a379e780020191738027a0804ded00117c81ec87bd2400c822d42c000c080001f0cba64800a08006d3004080800208018d100dc7c8028080065b055b9c802601bfe000060555ec001008001d322c9a48068393e6c00b405c79400609340940010,
  0x80042500459880a20800be935758c802a0800bcb00d7b0838a02708c028e08012af015ec0802a08029470948ac801835f27c00282c2adc000c0814b7b0000b4807802ae7c003c0800595081dbc8012080f8b30001f8806e080058f00725c80409d0944005a07ea38003c08005b30411c0809808003b30054708082044154001a166d68000a0800aab016b0c80aea64058007e08032cf06f05480fc3c636c001a080f607001b408072081458b0031b480a0a8cc3c03e6080048115793081d817ca6000aa08002a15601d48030080085f66f3dc8054864d34006408024cd00060c8024d58b44010e080160900124880021501c4001c9be86c002608033250060d0808806ab00003c08037df0022f8801e096f5b500000c8036029160010a161524006c080d9570007f4801e01eaa8003a5ad0d4004a02e0f00018080669500d280804008003e506b700805c,
  0x80d53500024880ae08313270001ac81360e35e00078080201d0039f080660e199c004a03071000e4081b4a3000088809c044d70011a0800907016ef483900e371400582bcf14001208002338f6f58811a0801b7300102c80c887170c004004e2c4001808029110daf1c8006115758001e080011b0102e4809c089ba9d00003c80260509a80010080249b00145880ea080067f3b034c801808016bd11aaec8066080658f000378801808001f7d4ef988024026640006e083dc0900010c8076080254b0014e8804e0801a2f07263c80020801517005d6880c070637800040800ce301d490800208006650042a4803402ea9400141ef89c001c0655a4002c0800419400e14808a0800fa1003088800a080078d01c9148006080152b00517880660804cfd002cc480a408002f50060ac80d60f6fa802cc080010708006470200210076081117900015c801449db240016120c60001a0809e5f0007e48012,
  0xca858c03ea048b78000a04854c001208000b308001670258010048080013308002090105f1002a080739f00234c801208009ad019ff88042080a2b300471c800608051d3000318809208008dd0025e4800c069fbc000a080051100595880240802b3100813081e6080abc1002dcc802c08019db074d14802208244f10002288008080034708003b3015f69002a10666c009650a80800300807e730002a8801c08032d10033c0800e08003ad01803480c4026e5c00ce46ed00001c0ba0d8000c0800455008c70800e03403c0028150534000605590800147a20d0008808000531a6d00819e080110b03b15481bc0d2dbc01bc0801c731af97c80142b7d7c001608057d3018780802408000590e08f8800e0806409026f5480180545840054080052f24120480242fcc14001e083cffd00004080181ff9d0007008040a9001830800e08020e7002d5c80549a8464004808026f50059bc800a0801607012d388050,
  0x30a08400c60d5df000160801b370010a480120800bc3002ca080a40801ec500dad8802e2311d4000e1e4ea0001c0237a8001803550800a83d13e8002008001cd0134a8804608019310ca7948014040d9c00249dff6c00d008011ef34bf6c801a0801e2b003418802e024324004494db54005402968c0012b14f18000c0801ee309cfb080480801da7001280809a0800137021f5480c863d234046608012cd04f5908038060b800048d0e95001d408003a9080060d0051b9015c07cd900018080429104d7e080525048ac00382676f4004002828400540800185186ccc803e080262700354880120800b3f89422c8028080667d0034d4800c080009d08003350601bd018e026e00000a2adb840042080038b004d2880180805ed90009a8801808008e90251b88012080131900f29480140808d0d007ea480a0038a5400260800503053350805e0ac0b9d00000c8134,
  0x8183b300009c807e081692b0007f880980a80ed9000008806ada84f40038080b99300a43c806a080bb4f000c308014080b8550003e8803a02229c002408002c505fcac800e083c1bb00007080ea0801da502db4482462437300136080db9100048c809e08197b1000da880120801b5919a1f48064080010d06ac5c80540802755009aa4843e080335b007698806644ef8c0026488aa0000a08109db0031ec803e034a900010080e0d5000150801427f988009a0dcca40012080009508001af094891005003c2300018281920001c2d640800c0080041b0043388014080240b04610080100800871019aa080bc0802ba5054328803c04ba30009008146a10002b080660643dc015430a9ec00bc08004070090dc825608060650028c8814a04fbb400aa080375d021f7083ca08001f3007fbc802a083c0b5000048809cb3a2d000180801ec702b5008002081fda5000ebc80040570fc001a12f7400042,
  0x3bc77800b601d47c003609bbd0005e3c365400a8244e24002608ad8fd000088807e12022c00dc08034130172ec8090035c94011008003fb094cdc806456778c00fcdca45400080c128c0124242d2400020802f8107db78833ac9228c024e080075500b0188072080cbd5000224801008000b502835c8002080043f01eb3080be153234001e62df480032033d3c001003501c0006080015d08449880181b3a08001a080040900766c8040021bac006e8d3ae80036b8b91c022c03647400320800277037c40800a17303401c8102a44017c08028d900fe5c836a080085f065490817607aaf4001c08001b14b24548014080419300222480045ec56c001208032cb09127880500808ce300ce7880060800f7f001124816ebcb210003a080061f0806ac80201e0b8c004c080246b00378c801208005950164a08006,
  0x80121f00e1ac805a084c505000080803c080205100a1f8801e03a0dc005a080047f1c6fa88072b6e5dc00100800fd9022cd4802005aab40064021804001819155c00560892d8f000050803a08012df045c6c805c1d356c00a00800dff02754c8138080031d00a13484080801105001d94804a0806dcd0054d080041000137061548801e08054df0084b4804208005a7002d1880020802fed006f048054028a74001c02913c001a6a38100048083cc0007092be6000d80b6610023a080a4c5002ed480ec080089b0b8c4c8036080114740a488800cbc0f20004008000c710c9e08008027730004c080103f1009f88002080326f00ddcc803c080ef1b003ebc80ae08003350102e080460801af3001224802603951800ee1a4e4c013a0800d3f0049188238080fccd001b18801a01e304013608002cf86b608800618690c00303e316c003050cdb4000e08009d9002b4081fc,
  0x4b48c0042080098901a2c8806c24f150002005cfb000100801273083e50804a0808fad00505480540800c7300c04c80484683f400346a5e1c001402bc84017808017330049748038080c06d00061c80f008012370363dc830c9caf3c00040806ef300020480660325c80012080564d02ef1480920806745005fc0803008061570005e0800c7fce88000a08000f1023b5c804e06cd080062080032b0a553c80480be19e5000004800a08b01e3000030804408000d37aae68810c08004a30d0dd080a208000650800097043b85003607092000083d5550001e08001bb00997480340cb514029408001a31adad48006085db8005c0802a25012a4081de10000830528b480fc02fb8c001a08000a3019778c0360811be700016480240800a1302d87480e239372001500806557026340806e080062f0229ac808403bd6400060800ce5002930800c08001e763e4f8806c080083300a7e0805408000df0800329033d790042,
  0x4c878001a1b74fc001e04eb3800160d58dc007e03c33000060810f19000414802c51c574002a08006650658888030080dc93000308804208a57400d81de534027408000f108008e10129b502b266f108015e08000b3082c3c80101b270c001a080244100d9a8801c0813685000930800e9a08a4000c0859fc300004c8022080ff5b004f9880d8088c4a7000048805a08003df6da214801e6003a80014080007f01d930800608003f531ad4480a80bdf440096775ef800ca3a668c0194081097f00077c826808007eb2a734480a8c8a0e400180802a890265a4803c0800557a72404802a0800a5712ce70801a08013af09ffec80b8080eec1000a5c8248b65c3c00a00800c778f394c802c037f24002431b34400a0089e1b90000848086080045d0fd73080580801025018ba080480800aa917cbb0809820abe000f01d7800007e0803347009d9483c408039eb01ba8c8018,
  0x80296500429c8072618ea00024080298f09013880322cf1d40030080063d003194802e080562f00bc58809008127250001c88024080184d03d0b0803e0a2e2c0036082daa3000098864e132e84005e0800071045ed0805008018551403f08016080031d08003290216b500240803979002f948084087b9b300006c809e0800b9b0a9a3881920801df501b8d480281c49dc000836b30c0076080139d013c088002075ddc00340801d3508b4648012080039730757880309a6608000e08008f9013f94802450042c00360800fbb1980b8800c080074b008e70802808128cb0002a0801a0800acf01519480160b514000844b1c68002485b33002ca081096300036c80600800fe923cc4c80fc082c1890000cc864208304ff00006080080800b2301a75080240838bab000298802a08002a1007ae4800408002ef0056ac803608000a7063c00800e25037c0012080009d08004cf04d4410030282ce000040834b770000a8803e03407c000a,
  0xc03ee80008080010f00dd6880ca0802b7b02e77c80020804be50013908006080009508003f106f8ed00ea1f8770000a082de7d00006c801e0800e5d001020800e080091d0026ec80b8d0c9440020163e44001e2898c8000410b690002a0800821001eb4803e31ae40002a05904400720800f0b042e08801e1078b40306c4114001fc023e380002102884003408046d3025c2c8012086ed67000138802401e750005601c34c009401eb1c002003332c000608000c70c75b080368e30c4012aaa9af001b8080161501d620820a080768b00499c801c085152f000054801a0800617218aa0802e0802a1300068480420800371b10e4080681833d0003a0801cb70234e4804eb09fa00002072404006a08036af003c48806808005ab04c4a8806abff274007408a899d00001c81fc080010108001bb06657d001408004e1216bd48066080648500b2f0803a0801529016cbc800c,
  0x80131920c8d481160805f3b008ed0801ed5d39c0004080029503a98c8024127b5400201066cc002a0828ad5000070802e360c54005a086e2000200eaaa004d40a30b802682b0cf800241000053a0eba080080256d000400802be705a270801208003471fa52c80300800ab5005d3c802a05abb80020023d5800300a26980028080035911d078806e0806a870058fc80288862240002234b380016391404005608000b3080011542fb81000c03eb58004608101ed00219c8024598b6c00d8080097100e514800808003fd03a054804e0330b80082080bb9100021c808a0214e00018081b99b0001b0802ac894e4002408096d1006edc80c008000170800061486ead009e20da7802aa080077960818480020653c0004208016e1000e9c804615ecd0002c0802141047998821a02694c004e147eb8015c0536700228080008908001eb021c010084,
  0x8013430f63248030166d4c007a081bb090003e88168080074b037898856408015bb00e330801c08002f527eaa8800e497864002e521880000e04f994002e0262f800a409224000c01ff0c0002e088c4b30000b48072174900002c01dae8005a03e82400240800223013c34801c08006a309edfc801209e25000ae73c5fc00782b2f540042523c800026080c5d70033c480b808015370128c4827c04ac4c0092441f98000a66558c00240804043004344803e3cfc1000a6080319f0068f482be08002931e2328808a5d9c5400ae0800fb30934f8815201f61c0090d87564007c080013d0800649016fd5003e08700cf0000a0800a13ab8c003208006a37c11b8800a08000b51b4464804408000e90afdbc805421ea64002408e5517000044801e0800acf002e60807208014990ff70c8060080262701e23c8088080051b17db7c8146080011b08004550380e10052,
  0x8356f9000194803608b38c700002080280a797000200800b6f38bd50802a0802afb00056c80a60383d0000e080132d0260cc802a081c7b700008080400b1c0000aa01a59c001e45d75000c0080016700b3b080ae0826c390007648012112db000427195c40034080045502e19480d408021e9000bec800a080c6a1000198806208000fb080014b186d3500182696440012628df000480802f57000d60803008004bd67fc4081cec2d93400600ec8c40318046db4004e239a88007c4bdce0012063012000ce052984002208010af563e80801e0800dc912fdd48026080526d001a18810e303e1400360b5730000408229f30006d88042080260f019efc800604d8c8006c239a00002a0800265d308248002081f7cb0000e8803408006d90c4140802c04944800f406990000d80717900014080100300b5288046082a52f000864807e08003f193eb208042,
  0x80916100076880e408000ad0cb0708012080e2cd00045c800e08028d9003b308010917d90000608008511d727c801e275388006c0b1e70005008032e9008330803c0a9e38006a0800f590a11fc81d61ac10802ac3ea160000a2308ec007808028db00270c80960809e47003d5080840800a3100bf28800e02a64c00421b462800220804c93000a74803e096b62300002880180d416801d20800761d0e33c80020b1af0008e08003370bdc2480120800e8f000f9080f808000430800281392601001e0800a97a5678480b808010c10013d4804208055a900069080a4021d5800040801727001f80807e08021fb003c0c80680800a390764a4800608001332097f880e2028b5400ea0801087002f70856a08034550170ac80180800f25007884801408036f70248e480720d7b000028023b50001a08013c303caac8010316cbc002a08130910001c880020804c79028c3480041617fc00240800bb78cb44c8014,
  0x550e000420800607078e4c8002083690500015880640829011000d5080b0090a5a300001080280804229056160807e08016d30030b4803002834400081a903c0082080189d0089d0803c0800c955389c8800c0800191010aa0801a0802c2301937c80101474ec0018af1fc4004801bc9c0062729fc801440800551016b80819008001af0f3ae0806c0814ced000258804a08000bf02914c806a8eb2a00140082662300032085d002590000068f587400640ef97c001e080023b2821b08018138cc0000608000c5140cac800608003057004b8802a0801b550043748020a55b840012cca690003a0895c4700003c806c032e44007801b834008405c79c0002035cd80078080076108bfe880060d05c4004c087badf000144801208084110003f081b807d48000160899ef9000054800e67b658000a08043a9008d0c80180819ec5000c0c80ba0822dc50001808054,
  0x3652a803485425e80004036900006008005cf022d40806c0506e8003005b248002008000431eb218803408033250004e082600806ef30004a0805808000b5080015b022831001e08031a900a104803213e7f0005a0983b400fc08005e70089848094080008b0223bc800e091db99000020801e36d46c008a04d2f0001e080220f136e4480280800be9563dfc800206008000a008005150dbcc080080800c41018950801c08014bd007ff880d2080137b0025bc801208003ad036ed08024269358002c0806e7500077080043b68c8000808174e50016a8805203bbbc004850297400cc01d874009808001f3012afc819008003cb018024808608001af00a150812c080130d01f4188576cd7fd40016,
]

theorem S0 : RSFrame.seg 52999593000000 52999593997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004455440100111554115414115551440455451155451514515410155551445415455555510555454415555551555451555555511455511455511555555515455515514510455555555555555551455554551515455455514555545555455455551555551455555551455455550551555555415555515551551555455551551555555555555555555455455555555555415555555555555555555455515455555555555555555555555555554555555555555555515555555555555555555555555555555555555515555555555555555515555555555555555555555555555554555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999592991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52999593000000 52999594000000 52999593997520 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004455440100111554115414115551440455451155451514515410155551445415455555510555454415555551555451555555511455511455511555555515455515514510455555555555555551455554551515455455514555545555455455551555551455555551455455550551555555415555515551551555455551551555555555555555555455455555555555415555555555555555555455515455555555555555555555555555554555555555555555515555555555555555555555555555555555555515555555555555555515555555555555555555555555555554555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999593 * 1000000 ≤ n → n < 52999594 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999593000000 52999592991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999593 <= b) (hhi : b < 52999594) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999593 52999594 RSData.cov b hb hlo hhi
