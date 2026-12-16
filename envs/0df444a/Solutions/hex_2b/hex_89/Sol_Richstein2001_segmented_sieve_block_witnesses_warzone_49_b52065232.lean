-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_49_b52065232
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:42:16.070511+00:00
-- url     : https://prove2.me/submissions/02415483-c2a8-4082-91f4-81db3d56bf3e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065232. Every even n in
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
  0x808c7b000c48802008018fd0028788030100006d64c7a8806a6c8fdc003c01a6c40014093e6c000408001af014874808c080188f0214c4800c08012fd00a2bc80164794c00020080a29b00128080122aa7e4000ab64d9800200800329012a28802e23d00c00188d43a40036080012508001b1013591003c080411503fd08800c080063d024180801808002330b6610806808018d90bae808078045a30021c08535802bc0801b3b000ea080e00892b7f0000208246234fac004080f04c007808001cd9c92c480c0024d74002a390570000208f48c003a0802ab903c018801a02f7a4001613e9a8000cadf6a0001a080015d01bc14802a08035710004d8802a0803a67005b3c800a0800a574077f0801208008f900a794804a119138001c694f8000060a806c000c0a4c0400500800c1100d3548012081b9f7000178802216145400fc080c80300066c93b2,
  0x800397080071f004849001a0cd51400a871185400b80800ab50f129c80500808785006c4c8006021c3800061b716c002480d1e4003a08060730033f0800c08001cd185448802608063c500297480a60deea0004a01bc040010ae3ce40198080a4f3001f5c80327aa33802fa08064f100046c8004080fa25004a048042080121f00ff1880680800fe9012d28806a082efc00600805a7f001194805a080127105028080bc080747b0005d8806a08001e700ae6c8056080c3950002f8801c0800329080049d0137710092080062f5768fc80760805d79000840800808068990089308034080bd41004e188050082b5410000b8801e0807bfd00e5fc80a2046f48006a08019c7034cec805a080385f03c960856606e6d4000c039164002208008295e0d8880600ab22800081aea98002808002b33df368807a0800ce500674c8040080134f2483f4801e0800a7b0ab9d88024029fa00018083ed1f00021080364f1c7c0006,
  0x8184f3000b94800c0804423035dcc801e085c5000aa0803daf00049c800c19faa4009c2c35c4010e0800f4300895080ba082cb1b000214808a8427580010080109303e77880c008003f50064c8802a080095f001e0c801208023c9000690803e080286102d46c80ee080055d00895880c20490c400f0080141b002a7482e00c4284001e042888000c0f6c00000c4967880012080401b000624801e083264b0000d880440801b4f05f500818a080413f0171e48018036144000c080124700111c804e0802897001e18802408016cf000fc0806008021e502b20080140801d21042ce880180f4b68006c08048010074f0801292efb400120814b0f000808806a073c8c0024056e8c01da08004eb0067c88140089b67d0000f8803c080059f002a40808a2cc50c002a0801e4f001d98801e030b2c002e6a28400008080103d10501080487e0c2000280803bb7002a3082944311d80018,
  0x800dd30134fc8018080095900f01c80100800971085df480ae0803c010070c880c62879ac00920802335002ac880360800529019fcc804e08084f7001040801e04e3040054056e84000608bc90003c433b68019802af280048c3e3a8017a080fccd003014816c0802f110009cc80320e04280066080158f08291c806a08015c1032d48801ed607f400123b97a800187714c8008a03c0b4000c827c7c0008436cdc007261e2c800420800755128644805208002c5013ef0819809984000200800713002c8080b4058af800160803e2903bd9c80240819f7b00201c803008018f515f3b481880806e3b00184c827a0dd9400032749e8400040aebf4000c080028d0a8cb4808c08012973fdff48064080044f0256d4800211dec800a621dac402041d30dc0006080003b083298805c08002f5071240801c08001f71787e880d408001fd0f3860802e,
  0x679f80014080015b08002a105b40100400825b31000180802408069c501b918802c0368e0004e080443f01464482229c76000018080162513ba70801010a7300020080019908002ef0165d1005e054ce40006080006107f4b880140800dc71cef80801e08001a300da5c8036023408003a20e71c0024080164f00c8948020ad555c00a0080047f5cda8c808c080308501561c808208000294e4f80808c0590380054079b40002e1078a404fe0d4bf8010e0801ebb014e44800608012bf001740801e080086900bed4805a0803a31000f30806c16add80014441b9000160800f7f0a47e48062086a81d0000e0801e08406310003f4801603067800780800277080051b006499000e0800e8700ac54805a35ae98002e28899c001e092160001a02662400220806209000d08803608008211abf14800608001f7009f3080180800cf7053b8080200801ec5007e40801e13793c005410afd4009c,
  0x1991400500bf38c000602e0100028b939a0001e08022e1003c6c801a08010790ccc1080762cd024007e0800f5300562880140256a0000a349f440038080115f0019948036080080500487080420804e1900e864804e066d700046038214004205a48000560a348400a608001eb080035b008599002c08026b3000a90820e57a74c015e0804b4900c698827a02571c00e6d89218007c080003d08002233dec61006008002bd08002e30067e1000608008bf009aec804e0837ce50000488014d4485000181cf960001208f23c001c08b5af300006c804227360000a408848cb0000f880341810500014020fa8007008000df01fc38801a080228500cdc48172d20210014608003290135d4805e1cea6800320801e2b0119248004080159701a10c8012080031d010ab880260809ca300cfec802a091ac800c6036854014e58401002fa080247d00b28c80ba,
  0x8001cf080056500a395005e081a3090008a0808c080f9a30002188040d9c488018e0e61a400160805c7d003780802008727f70001c0801829dc100010080448f02f8b0800804a120008408801310000688058031848007a03be9c001c2b70ac000c0802b3306ea9c801e0803f5f000a3880920b17c4020203fa800108082650001e0813e8b00078c802047192c00180586fc00060802fcf0012e8802a0802a9d00a7b48166080d94f00034880d20304bc008a081077d000420802c312b18001e4e56fc005208002590398b880120a602c900000c805603645800ae2b105c003c2f485c001608df78002608030a90011fc800608228c500098080489c35b002b007ce90019e031af4005c087db7b00002c8006080085d287d5080460801a2f0051cc803cca43c4002a08024fb06de188038080015180ec5880040800059066fc080080801391189a7080ca,
  0x2affc00321073a8008a6138ec0016080015108001990b4a69007808167350002e880386f59c8001c2265300060090d54300003080500cd15000240321680058082c5210000d8800645f7740008befa5c0058439af40044080c49d0044748016100001308000e9202e490044080059503397082200801efd0029d080aa06481c02867f8b7001460800971016c6c802418c52c0096081495f000230800a030ffc001408015c500391c803a08141290017408084080575f003228811a0808a4f00402c80240800c5b1014e4800e1c95e00042084b59f0001b4805208014b100ade88044026a50002a0802f2900a21c80400800c910977f4801a1480480036080235300358c807c15b57400386b531c004c080008b08000a3054bdd007a1559d8006cc30eb0001e081085f00071c802208038c9003c3080c20800c0b00184480fc080061700562c82d401b21c00c614490000f2,
  0x8ba04c0018064e3c002c0808fc900118c804012edcc04f80572f4002c82450c002263bfd0009e0800bb90eee44800c04b8b4005237d568003264b8bc00180801d3f00539c8028089b567000054800608a25110000188044c60580007e3a0ef40042080033d033a008010080006b116ca080089795b0001e08004fd2b595c80100c765c006803db7c0006a39e380136b3949c007403aa84001808333df00032c8022024f30000c097068005401f23000141795d8004041ad680110bfcc7800722886ac00360aa76b700000880240809355000df0801818000076abe8080c40801087005748804a080059307157c81180800e3b06c86483b608e088006a080012502d1d4801403cddc00720ad168000a080035f031e54805a3b6220003808000652575f0801207c354002e021e100042,
  0x2af9c00ae08096e500033080c608003ad00a17c81560801b47168c78833c080002b3b8260800c077e68000609870c006608053810089d080206970f00006080224f0b443c802e081fb7f0000a880ea080a3a90001748014a4663c0036019a60005801e2d0006e048bd4001e83d8f8000a57f594000c080ce0b0001ec807499b84c00f008000fb027d9c800613f4c8000610a57c00d60370e000682867b000780808f4500476082fe0accd4014618f53800160781d4007a081395d000128806408c27a70000308032080428903e77c80061a1580005a080152b00af64801c0801c0912eba48042029190004235622c002008031d503fc5c804c08003a1008bd480200800fad0576d4805808045c700564c80929f43a000909f4180003c080013700c7b8800a7b444c00540e1264004e299730007a0c44ec001c,
  0x80164f00afb0800c08043cf022188809c0800c5b06978080140818fc1001658800a08006cd01881c80260803e770014388016705ef4002a0802cb302c3b8801a0803be100671c801ec781b80064b673c00066080a1ed0059c4804a080af2b0010a081841430b80006a235f40086066a40002e1fd10c00600802aeb0053f4804a03f350007c080010f504bb88012051144000e080d5c100111880420802b9900931c804808006111129cc80700803c43011424827208058d502440082880806697011c308048069320000a0800cb94827cc81080a1ca4900000c8044080283101caa480307a1ee4003605c7680028643f68001e08008ef4335e4803c080279b00132c81160803497038408800a038a6c0024089c7c00360254700026080028701142c801c61fadc00480802da900891c802a01cc38006c0be230002c183db8006c08001990800265033081001232e2040058,
  0x82f4dd0001548018081192f002c6c80dc0817437000b4c809208041e700113084500802173000a30828808013f30958c08028087510002a080065b1495d48006080150502157080320800c310243ec800a0c1cc8000e0800b9b04a5e4801c027b94005a2770b00012080fd6f00012c801808011050127ec804e0800577061f208030080003d175d408012080244001e08006f70043e0802a3bfed40002080062b021c888006080984100973480400802e5b014094800c080007108ea6480140800c2f21eeb4801cd392fc000c0800cb3039eac804e058230004e080d6610075e480481d760c00080800029080004308f855000a08007eb07f0808066080029501968c80380667dc01620800137070280c2a015c2c00022bb572c001843df94006c15d614000c024f9c001e0805e2d025aa0800c09691800120929f4007e080015108001a50a8e29001a075e44009a080007123c700800c0800abd06f5b8800c,
  0x8b387f000058800403ad100102080029525be1c806e080444b003bb0804008011c50133b080120800b1590033c803c5ddb84015003b28c0032234bb000a60ec0c400560800d2b048878800a0ad82c0048080109d0088bc8024083fce300009c802a08006650958f880361de40400380801f3900323c80d0452cdc005c08307c10002e4806406f7d400208ab104009c6d546c001008258f1001044804a0802681003770800408007bb0192488066765e64001804686c000202e978009a04935c00aa09f04001360800fef52d394845c08000c7080041b013d1d001e9421e000987e2ab0007e6f4a2c001608000253070c8804a08003c701682c809608014b70295e880063ef51c003a0939a6500001880601ccdb8000e309e0c00161e6cc000148c8a980012395e3c002256b9b0004e05a92400368a02580056,
  0x803d9d00063c8026080052911a6708016081ca5100026482400d9a040326080094900d5b881aa2ba674000a080098902d2d08026080048b08005a700a28d00220782a000780675f0003e964dd400965fb4a8004601d8d40012080013906c8e8802408005810062d0801e080004f04281c8066073848000c0861f1b000210805608000e901fc04805ac22f10002a08013490044fc80901c9a54003c080016f03fc7c80a009f551500000c830608018eb00367881bc08005d100ab6080a225311c004ed8dbc00008080010f191270800c047a38004e080177b009e8480ca08005cf003438806e428e6c006c3517cc00e44a9dc400a2120db80004080023300e9a080060800dbd00f744808a080050900c900800e03ef0c00960663980264126b90004003ff30001802eec00026082077d000244802214bdd0005008015670689b082160800bcf0017148096,
  0x9d63bf00000c80e608026dd01e0e08060059320005e22d844005c04cef4005a0800c3102a9888004080010f2e9950801822d640000208128e30000ec80225ced280036073d7c00120c0558005a7536cc002c2ec6b40012210118006408f67310000308006080082739bbd480a2a2a9e000120802a2500f4d4800e0800a9f00b3e080161c8bdc003009357c000606a1e8004808016a901ace88048080123100e2f881560800c7700141c86480666e400063b2b60002c080606b0004e8804e046ba400284049940014081946900042480660802e1f0037a880660802a73006ea4800403f984002a080004f120c00800e7b1124001835c69c001008058c100c4ec8006080010f0f11588050080555b01c5e8810e0802ff50160e4800a080007102a73880260805c050018f4801e092396500001080ae080f5d1000724800664e278008208014cb001a948054,
  0x803707033c0c80c20550480042080406100178480d60816403001368805408027b90084f0804208044a1001164802c286bc4000c045e5c000c0807bc70036bc804c14fe14001e0805747004530803c1424580054071a90006273c88c0004080044914208c8092080439300974080540809b95000328803035e1a801cc952020047608bd54000a0803b3901faa0804401d918000c04138000540ca7c8005a0800d03001984802e080006b04f608805a0800c5f002acc8032bb5d900040080019108ea70800c5c64a800660800c8301a49c800204628800300824c4f00095880ca08002e7008d9c8012080023b01a430806008009a300273080182412c00038045b30008e3cbd24007a036ac00028080016f2a4bf0801408015970e9068806c08001752ba89080820cdf8c0356080031d004fc0828e08459290004048004073be4000808016d300814c8070,
  0x48e7c014039880c008205f0280048b5cd88015608001eb363d2c802608015cd091ab0801208002d763626c803a0b8f680006025a640018080009704613480020800c113135588004042a50002608519fd00007480e4080d1c30006a480040800295a6923c8008034edc00c02cb82c00101d7414015202aa40000a080156b044c3480564ce8800088080016715dfb083b6080654d002ef4805e0808c8007408007730073a08048034610003c142318000c0800293470bc080280804d6500141080902f0d9001680807295016b0080d408000c10f3b388004080011b01041080ae0808a490073ec80e003967c0006080022d0143d880700806467019cf8802008960d10000b8800a08002930800757007165001a455d40005e0863697000174805008111e5002be48094080120d00362480260cb59002020e7c5401040803c1100502c81aa08009ad0031f08106083cef900003c803c,
  0xcddd840024624e94013a08587a70000b883000908f8001608016ed1f7bd48024080576100087c80f608e6f15000018818212893c0018197e1c0088081282d0012848032080051700fdc080b203f6fc0014020b6400180bad2eb00000480160802a6b0032e880780804a3900049880720838c0900006c8038100fc40042039cb0000414b278004e750c6c00082f489c00180800fad038bb4805407d0cc0034084f42100003c802001cf6c00e220bd88000c08007f701068083d8d0bc3002a80810bbf000e808004b2b5e80020168e38009a080153d000e6480440804ce101ad2c801e3f62c000242247980004b522100038080690b003880802209de240062080229f1140b8803c0802f4501180080dc035fe80026083057d00004c80460800223063b70803e0800cf74d407c800c080382100097c802e025680001e3b7f9c0354,
  0x5251c003608013ff0e4b98804c081617100195080863e878c00721b2ea000060edc940022089d187000090802a0801f8512779480de08005fb1a1c0080420800dd5041e5c808c77d3ec006a081bf730001b081400800853001d9080060800c4100b98c80760801273004ab8802008022730eb4d8800c08006172bfb4080c008362750001c080101b3d20006c08009890026288054080026508002c5008be1002a05556c00060807ea7007bc0802a080028305d90c844c08003b9003cf4800c08006fb079f3480e4080075148ec74803a17bb00005408001b1011298805608c8e690000148096446d8000e4080178d251a68819208001f7171fec8072081a579001c10803a0803d75000bc4802a0393d80014080011b275440800a16a67c0024080061701ea8c801e0800c611ecfa8803c08002cf117e70803029cb500002815aec000a08003fb28f1b880ae20b5540024080b9ad003f0c8002080346d001ed0802e0948240018,
  0x800a5703b82c8024080133700ca5c804208017f3133ad08108080048100a020803c08035dd01fe488042080597b0160bc80300803ec500624c803603e2c8005c6d0460003a09ae54002608341e90000a08040139ce000720801ead08c964802a2d91c80026084cf3f000044801067f194008001a44c036407317c02c623e17800120b74cc000408096cb001d04804810bd2c006208006ad028a6880ca021ec400080829f5d0001948028080147100b7cc80060b6c58000e13f784001c0904d4001208d35f7000030804aa2454c001c08ab78100003c8014330acc00a8081407500268c803411a77400720802c690191a0817a08010f1007efc813e07cbf0001408041ab000ed88036080034700e134805a5a5278003627ee64001e08001cd0dfd808066094354000408006fd00ad9480f01cc044033808001d3019814801008000430683048074,
  0x803aa9001a048078080010d06c084804a5d5fc8000a0bd9cc003203faa0005e080623b00384c804808002c5009984804e08028f701627880980807e010002f8800a0800493012444804a083e5ed000160800606f784003408005cf423324825a080ec4d001b28811e080b10700029480680ffbec00040b08d4001820e7c4018e1d297801e401dc10013aafc324002a3fc988000c0801a93004130808e2a3c840024cac86c00202061a4004c02cebc009608005990c7cc88018080569b0006d8800208008210045ac80600800f670077248012312cd0002e01d37c00440801bf71861ac82ee484d30004e209c8400282e70ac000c1d8b6c006216311800641b6a20002608050930216148034296544003c0800a9700ea9c8012cbf3700042c68ae4003008017e9000dec80140800cc705e864802e0803d2d00c0d88096,
  0x8014d50041a0806809c057d000010804c080258d00e178801208038b7002244811478008405fa080080f126078807e080034700648c801e08099c7000780805a081074700012c80120800407006708800208208cf000d0c801c483a74000c0800bfb4e44f48002080043f008950806619fcfc003c08234b30000948018080159102c5b48114080064d034124803a110640001a1b8494002a08000975d1678804803fcb800300806f4d0002a8801e083c31d00006480221b2d48000eda34ec00180cce14001c362f7c0002434d40007e0c467a1000004804818121c001e08000a301c228804e0801723005fec800608003a9019850804e08a6d7100001c800c0823c5100037c805a08041bf000da88030080098500eac880482a32780090798148000c4f664001b04085e00100080093538ffa080ec080b657003ec88180080037107f9a8809a525ad401400800ceb44a0dc800608021b300cfe88016,
  0x8001b1485e04801c080440900582c806e082feb700005880b408baca300007080540800713031c78808a8db7c4001216c4b000240800ac10028d8802e08000431279ec802c08002f900cf5c80be05e18800420d2b04002634928800460800371027da4800c01cd04003620f628009c080010f69aaa0802a75ae240048113d2400120800fd300c858800c080152b0bcb80806008003d10ec04080500804dd70006e080f0080060d01324085700d766000060813369000e8480060806421000788804614db1c00180800b51002eec80545b63a4004808001e705559c80da0800419008ae0801c0801a2d0af0c880a2c79314005a08004c7312e10803c08012410fbe088006077d54001a059888000602ee64000408056f3013aac803604a77800fc0808ab30099c08036d0f9ec000e078cc800060c55b400040804e37020784802a0800097035430800e08009351a87e4806a,
  0x8004c708c560801e080025115fd34800c080157d00e81c8012623d5800160802abb000f3c80144cf9b40046040b7800860576f400a0072714005678faf0007c0801607005a18801808001c901b0d880a2080007f080008309f63d007a2c7c50020a2270bc000a0805d0500f2e880b056e898001c2dd3b00018080020b01adc0805a6e70cc00620800679019d4880ee080e22b000504801e2ab1300056409fe400280b3424006c026c34010e0800139019ec081be03d13c00a68463a800721a7dd4003e08003e502dc5880a26d9e14000c02ecf400900800e9b003c7c80066416b0002205c22c005608006ad013a208046080008308002dd134365001820a534001408008f90136e48040085fa3b000084803008623a700003c8210bb9cbc015e080267b00158081503b46e0004017166000b44a128800ae08cf67d0000248008,
  0x3594400dc08024d7001dc481680578dc000e0800b990095c080720214fc00f408001b70fec64807e0800ae5bfc148800e1077c4000c080565d000344804c08000293e0c4c80e00ee9ac02bc0a2e9400500802c35005e34807c0800c0700cccc800e08002590f68c080f0080121f035ba0803008000bf0b8600803a918a4400681bca54001c081972f0000b48018094fd2b00000c80da081a681000260806c08000650800067062139028c20d3f000020806b9300fa7c80820800eef0176e88092080698300341c80220431400042080855100a8fc80122a0d980060080010f030888801250a78c00300801885008dcc800808007b502544480820800a6f7fbcc0811c08bd39100003880843ad0000082080022d01aa0c81b20802c81000e6883f6080260f01c694802e10000131e38708066080c8b700369c80720828b0b00006080142859b8000aafe0fc001a10667000160802c930014f480060808945012fa8808c,
  0x8000592c2890807e08004cf6f4cbc802008012c102ad4c800a20ade0003c0802dd30083288024080013908002b3038fa100360815dd900054c801207deb0001808011e701d9a0803c356b98007208055a9011784800e0812e470004b8802e0800281016e9c805a0ea438001e0801b590010148014084089d000454802405d77c00ae01fcf00108027d4000fc0800c6d003878811e092d24025a0801159016f2882c2079b9c00184d7714001e08029ed000f1880140802a730022c080660808f710007248058095d9c003815572c00526380d000088d8360006008014e3000b2080220bba4c0018035d0c0024080448f00c7d480c20803191002360801611807400e0080722500cf348226080071f05ef9880721c73c40092019720004005eb60006e0801b2503c4fc802e080157f01eb888090131448002608d010f00008c800c0800af3119e7c80be08257bd0007988062,
  0xca68e100000480060956757000010804008008590095d0800203299c00401d405400860806c8f00062080100805cc3000e4080ba08002bd08002d70080ad000808ab6b900001c825e080016f23680084c808015970045d0804c080fccd004818801229745c009608092f3002268800c0800107043050803808000d3080055703d4010004080193306c588803008006a12a04c8802a080843b00036c8092080007f1e1ea080780800713384f50804857ec6000100800241080049d008881000209439d100001480040a14cbd00000c804e062ce8003030bf88006c658c200038080485b00709080101bf2100068084b80b0003408012453244005808000490337d4801ec2f970001208007d335718c801e077430002a0817e4300021c801e080004708b74080300801ec502ffa080601f7e2000180e0310000e0800449a9dc8c8010080685d007e3c809002757c00240815203000a2c80981db6cc06185614cc005a0801459003e088004,
  0x80015d23f53880140800223080035901e5910004080680300a2d880140800d854020a0801e2257c4001e69d058000c0802c930055f0800a0858d6f0001a4806269b558008e08febc00084b263c014a1c16a800160ac4f400f201fca8001c0800ed11e17708012081d4ef0017c480320adcf8003c3576d001ce18f13c012660ec68016e080004f080d0480f408000650800199040ecd003c0455040122562c58004c15bc10007a08026f5005df4807008001e7007674801808000e908003050158f5002404ccec0054598aac003e3e260000540801df5001c5880120800107080016f0153d50034080008307b5c48072080134f00514880060837243000354801e03756000120fcb64002a181f9800c808010210116088064080da7700051080080803afd009ac0808808000f1080031d0399f101100800e3526cb9080282351400012065bd400140808cf3000f7c8036ad51980006,
  0x87a08030e08033fd0004c4804008017ff001aac80080801885014734802e266ee000060800c95070d1c804409280400b20802c35018fd8802c02e7f0006a080029304d27480504cbf1c005e0235200044080004904bfe8c03c08007cd6827e0804c08000e9080038b01c5d90024080009d034d40803c181c98000e053294000a08002dd1baae8800c08064db00e100802c0803a0301ebf8807c080103902c6d0809c5a6e8800602ccfb8011c086bdc5000080813008000bf10122080b00801319031340804008005ad044940802c08002f90299d8808e0800fd90036e4802408024dd04f61480c6082c6dd000498802a05b5cc006e1d0d08008a081bce3000a04802a0f06e00004080016f7a9688831203c3fc000c7a0484001a0808837013028805408007ed02fb408030708be0004e0800971001b14800c30f14c00b20776e8005a08081bb000b34807e6803b8008c0800bdd0017008064,
  0x791b80003c08007cd006ac8806008002950c00a881e27e046c00fc0820ed9000ac4813007f62c006006743400240800b5700d9448036080269f01b5e8803c08001eb07dac0812c080169f001fc880ec2005d00016080289f0a44e4800808083dd004a9c81020814d31001c10800c0b8c1800160863e9500006c801a29364800100802467005fb8802617068c0114081196b0014d480180809a7f00380c8076085c0ef000078801e080074f3649bc806e691e50017a0f8ec401ea080116f0475c8800608000892044bc803008000c1287a54804e0806bdb00bf40806e08012b31518dc813e4addb8000c08016d9009830801c0801b8300c9a88084080050900e1f080720612b400240800a75265c14818e019828007268a25c00340803dcf012d5c8036080abdd00b91080ce1bc23c003a0c5a00005c08001f300d258801208bfcc003a0800241221730802a65964c00ec08048070012a481ae,
  0x8a78c018e0802fc3032e7082a408031c300cca880240800f530668a080840800c5b08d19880240807bef00f81081460b0d0400c608005d502eb88804e26c1f400360558b0005a0800f5b002504800a0800d13006468804a06fbb40034080000d080006b516c25001852673400240805789008124802a08433c100006080960810c03004fbc806c0c73440026080159b0024108040080010f0800517014c11003e72868c0040080cd4900270c801e03c5e80054028ad00026080079f001f54803a236970008408018c1000d98812e92991400a8080062302df8c80ac1a5a1c0294081034f0020c4836e030ca0001c080025f03aab8802ca41f10006a9a31f4004a080a7e3000418801290022c001809b6ec004e023bd80046034cd40024084883b00009c802a0800119673ef0802c0802b4f015c3880040802cad045570801408495800280eb8d800200c6ef8007c,
  0x4a56000780806a3700c71080126b27fc000c0803623057fbc8036080143b099008802e080005919dcdc8002083fb0f0002388012072efc007213e5e00060084c23d0000a0801e1448e4008e02a888001e080033d02e704801a0800a9f0bd65880420800d1f00121c8030c34dcc005808006b912771c8014080024bb78cfc802a0fd508002401c7c000545e4fc80030080006b1091688016080050302ec44831408f15e90000148168971b0c01d81ca9f4005008500bf000044801e04fd48000c42c550001c14c958000c0d7a600056092b6c009a08004550a83c080780800397012870803808019490df2a0808a085385b00002c800a05f8680048305d1800440802a65000620801808091610023b0804e08030e5009de48084080017503196c8010080575f000bac801a08018eb0023d8804c08012291daba0808c085aca10000c88028061008002a2f0004006c,
  0xe1e6000cc0803d7b001a388028072228002408001fd1f9050802c080014b0eb868800608033c100b20c801643c4a000060802e0d0098f48014078e3c000c0806d390015f4805a982060001203dfc4000a08115d9000228801a0816ab100021480580802a4f03501c806c0826ddf0004ec8012038e68000c0800115080044f03efd1005c036aa8000a11445c0042080102b0022e0800201c1ec004802311c007804bae40048d365dc00820dca880030180000b373d28802008005bf05df28806a080023908004cd00d8cd000208257f50009d080100788100038080002f081800801205dbbc0052080013708001df0162a9001202b68c00602ad32c01400803f0d05320c80400801f4b00437483ae2c5db802d61952940008045cac003604d2d000605c1310008e08043390099fc8068170dac000608137d50003e88016080c911002dcc801208000d3028cf88014,
  0x5cc34007a078b9800280e9028003c085a1ed0001b08036041a0c002a232e9000b403fc78006c8fb23002b8289440002408035a1003138805008007550607e88004723930001a0800bf50b0284805a082f10d0003e8808a238e3400240391240012150508002a12ae3400302200f4000a4f09e000f808001d310c7f0809008000b31e1910834c08ed775000048801a08001a3015fec802414f6a4002208e608002c0813fdb000160802897b2700014068f18000608009710041d4800a08077810003a880145b0de0005a31c204004c080867d00b69480120823da90005d0806e04062400f00be24d5000004800c080073769067c800a08000490800119085819003c71a5700014080084101187880466cfe9400080c284c005404349c00520800eb918e64080243fa098030226968404f00800da30010bc801a,
  0x828ae300014080040a0128000e5d59b4001015294c006e0800dc7027620801e08060230002ec801e01e388004c1cda90004408005110b8f48804607a85c00ae0804a0f000c60809e08079f300c36482386c6fb40020081000300017c8034080a1b700c7d4806217e558000a081626b000924802c20834c001e08876070000e0801008013d91a7fc081741fe76801021838dc0368082c58700045480160bf0280014080037100a45080180812619003f808028191370000208000b50183948036080315d017bc08064080753d003ac8802408000d301707080080c7fa000400800e2f6ac1a0800608080470126cc801a080015d02d220803a08002b304173c80060800a5721876080aa4fab3400520804c0d002c8880da72d5c4005418f22400b40a7bdc00669354880022464c4c000208000e50273d0801c08004ff27e538805625f93400d285ef6802ce,
  0x80067f0027788044b8d300003407c24800660805da300033c801e10c9500060080004f9ed45080320800b1b3b833c803a260ec800ec5b01e000a0080aa5d0034e0810408158b100015880c637cc1c026a080016f81f268800a67f9bc008452758c001a0810e65003f3883482d24c8002e0800c114ec87c801e08000ad784e00801a060914003008040310030f48016080048b00b040801e051b1c00660e57e80024bd081000180800209006e408014081de550006e8802e0800dbd02b62c800208000a308001a502870900ac54d6e00026080064d03f1c4803a08004cf096c60802001b760002208075d100066c801e0ac7a00054d2bd7800240806aa3001a1080423fafd4013404c7740202080090701128080440800b8d1da718800a02e6bc006c100001d60f12c803c08002330095048006080010d014b9883d24d7aa400f808666e50000dc803c3be534001e,
  0x8000fb02cec08004d666380030783558000208092e7000c6480a81d1b5c002a5ba0b00072392fcc00401e662400740807af900022481060804633009a38838408060e9000a50800e04c87c000657da7800960910c7500001480160d7d300020056cb0001c08facbd0000188024080813b002f10806808d137500004080c40801d5d005a4880ea13623c00aa080efc3001190807e08013570382c480c406f12c0086078100005a3d81540016b578e0006824043000180804be90086e0802401f6d8006a2002ec001408006bb006c5c805a0800dff0022d88070080009d040d2882d2dabfdc0046080f5d10046688018080a56d0012188078080038f27b32880e6080abc50005a4820a0800a5704d3c8801202ca34000a026b20003c08006d316cde88164080016100a420801891dd50008e03537c000e08001cd0b490880060222f40052,
  0x80029300b7d48018741614004008072e30029ac8048083efc5000294801e033ea000c0080077304d460805a0803605000894800c06e0ac00065488c8002acfb6940048022aac00a804ff2c03d4080025101995480700800aed002d84808a081ebbf0003a8802408016bd000ab08056090e3c021c08001b1011d948012082cf11000a88804e8d1d3c004608004b147d9c08008054a90005215714c008a0806571002388802c51d120008e0b163c0024938f64001871ed1c0012152568000208006fb00b5b480545b491400160819c2d0004b0805c0800b03c33bf880160800a970202bc80f6331440039c08030a9002c58817a0800f29052554803208001073ae130801e12c43c008a0800fb346f0a080720800e09004444816c080080f005a9c801a083a8d70004d08004183ee8000c08027a705b1d0801e080179b002724801408002bd946d448078024d9c001e,
  0x80087105f220801401a09800de080006b04bc94804009d9d4006c0876e400e402475c005408000fb08002c501b6cd0150497eec03cc08000c5077304c0fc08002dd08003fb00e70d000888d5040016080001d08005270dad79001a081b1c3000104800c0810321002c8480600315ac007e08000e30800125376d81001008030bf00762080205d8d200024294a180048080005308000f1076319001c080cec900015080660800cc700f6cc802c539734005a08005150102b88028386898009e3ba6d4000601d5a00024080017b183c688042080002b41bf548040081509b00018c801ac1c5a0000a0f120c0158d94b3404e60801ad701cbd0818603dfe4007205e3a0001266a36400281345d4004420b0640004080052f02898c808a08038c900dea8803c1c0c5000661480140014086eebb000044800ad12cf8003e72a1ec004c0800b6f014f648078081e99100012c8014,
  0x8006fd009ba082ee0800773c778ec81e2080051704dc80801e55e3d40052057ea0001a0c67b4004601cb60000e08001d300a73c8004080170900257480b60800779031b508052ab993c009809be84006c034ed40024080fd0d00020c807c086feed00015c800c08059b100078c804a031048000a0ab96c000c08009c732cbd48012080061724b5c8805064b818012c081610500011080220801d710d602c8014080ed650001c4808a1e8c500034081005d000138819a0800dfd00f43c8486080365900b3d88004080428901d3408014081451b0016d880049fdb9000060802327009bc4806c6a5ce40012a1560800180802dc500ac388024338790003208cb7c0096403300013608001d302d7bc8014080a8b5002b8480184e64e400361c06f0002e08296b9000264802c0800b6506cf148028847b6c000c080020910424480361266d8003208010912993cc8022,
  0x80067f21e13c80ec08016a91510848012082ccd7000ba880c04224c8007e081e5b100071c805a080014b00ae38801608401f90000548048168d44001a08062d5011fa880300800a7f0a27a880c0080079f06b698800a0800095080010d0ca3150032080141b15be90801644cd6c00140804c0d00103480dc08001b1026484812008f724100003c80800846f210004948070772c5c03d20412e000d20a5cb400d8180c84002c0801867005c7480a61636380096039c8400083df42c004e08001af024c70801808001bb0111a08046767cc40026080108505fe58806c080032912e710801801c9c0001005b0e0003c0802f090043f880b67bbd2c0024361e1400720dc0900030b2df9000cc182458000a63c7bc003c2ab2d400442c17dc00c654d2380012d947bc00840801d870013c4808204ce780012099b1c025424a894002e,
  0x7f51140008081c7c90000c48042080019108009ad00a0a9000408019b5001ce0801e055d7c00b0080064d011e9c80700800b1103564c80146c2a64000a0805c0b0070f880080800841023d6880228dab9c007885eb4c005c0800fbb005d14800a080017f020dd88030080006b1749a88026080443f03229482262f77e0009e0800281104dbc807e0794a804140802b4b00188080ca0807033017034801208256b5000eb88006653064002408091c10007bc80120800bb91ec6f080020800493039314802a322798002416e970000408021f1028e48800c0817851000b10805608043eb00166c80300800511006e54802801ffbc0092477cb0000459ede8004802b9f8010eac50e4000ebe8c4000060800acf509254809a08020fb0048008180c2f700000e08002a103610480b408134b700252480100815aeb000f5481a4080fe4b00090c817408004490e2a04804a0335480018080026969a8888082,
  0xabfe3c00120805563006fc88132080299b001fb480a80801ff310b8fc805a08002ab049a0080300f2c6000160802c1704b60c8026080069d002cd8801e08026690193fc801c2a39b4006e026d080106137c34000846642c00f6998c500294080107b00ec78815008020e301c3b880180a3372900000880640801867021270801a0802a650653748004082197d00059480300800259080043f00a83d001208002f50098d0801e08019490f75e480d20800059036c90802a0ced0c0048069e1c00420a8b8800780825da7000258800c080029528020080aa04ced40006080055d0044e08022261fb40032249a48003c0800e35020980802e080013700ea3c80a4080187d000bec806c08efe3100006480160800e4b35ec68808a802e9c00120280e000180a8630008a08002d7013ca4834a58f948023804d7d801e202e77400160b8158002608039a70705ac806a0800347018a688006,
  0x229c000782a05300054c63728000a4fe56400b00807087003cdc81e48bb1140038080055d111e6c80a80800b11003454801e08035c30102d0800c08005e711ae6880c001a04800d85f0288015002535800040819c5b000180804208a73a100006c80ce08012474863e08036080044500c9948064962a3c007e2730300008c6e9200006082a335000d9480280db15c0092080064d026a20802208000c512e51480862c7cb00004080be07000408807e0883791000084802c109cb4001c1c0d7c00660860b09000030807e056fdc00fc066d1402a00801a2d0b57f48288100194009e08025e1003fd08004037d28000c08074ab000210801e1a7d5c002c08041650032cc800c0801271011e048048080563f012acc806a08005814e99c08002091a487000014803a080db85000f188002265ffc00120800e6b0093a0815008035a1000800805808cdab10000908062,
  0x80e2fd001734803c1aef14004808015c1095a0c8074080056508005cf00574d000a08039dd011d60805608042b500874c8004080545f00269480b00800da3527044807608000c70509a0804e080072702b32c80980c9a0c002478151c014e08002a5258db0800c080241700073880260808edb0001b4803c07039c01240800581002ab4816408251ff00085c83cc080352d0416b4803a0804b3101d268800e080a49b0007ac801c083776900027c8008080a18700044c80a008000c10800233179f9500900801c4b000c8480442ad36c000614b4e0001808117f70015d08016197afc0018080880300096c80780814e9d0004448060b60eec0062080ce990003e0806408019ed1bd8d88096080b41300152480242d6c3c001a2eddb0007209f8840016080018d0187e0803c0800c5b006798802c080155f028250800a08006ad06423c80123174a8007e6b6ea400240800c070018fc80063666180030c0f138007804a028005c,
  0x801763131558802261dc7c002a08000bf0800551044701000e0800c1103031c807c080028700a5cc807e20d330005a080ddcf00072c80d2176b08001e0246cc0008a4229400580802fd1002b5c803e034a60000a3b99c4011008000a70207d4806c0816f9d000134801c0800a31001be480c214f2b8002408002ab08004b10057d10250080195b00171080e408008dd8ed2f881f860c61800ba08004935a23dc80cc0800cb5003dd480320801a8700117880300b8ec8005a08001a3008cec800c3287bc0024082619b000d84808e7c162800381fc0d800160800ae5002ea4806c3307740090082650f0000cc802a1e3270000e080020b255e748018301cfc0066080275f00ba388126a3e7fc005e9dc3b000380800755614fc081da09038af00001c8132080128f020ab881cc3e32500086902ec4017a0905a4300005080227c63140032034208008869a0c8005a,
  0x800c9103ec08802e0b421c00123cd2d800060bf3f40050033fac000408015370132fc800c0854f7f00003c801822d964000e01c310007e02b8d400060834cc30004d88052080009d5fbee480024410a00028080118d023f7080242d0f7800d241409c024e08006b934f738805201ab5c004e02e42800860868f710000c480d6080099b00b0708018026e20001219f3d400720ad11800260f3a6c001e2adfd00016700f2c0024086850f00003c80960815d130000f0802601afd400220f31e0003e08149f300077c801ec5c4080198092fa45000038801c080001108000c783f7c101f8358a700006083cc3d0003fc80620c5b00003c089c6800480800eb7002e1883cc0808759001a60804e1581dc003c1c109c00ac0945c6300000c8012080017b1a7570804a172bbc001c0800419013df4807e080016708002390168490038,
  0x80155f00430881f408001b108002f5017021001c1b1d58002c080289f01b5f080120808ca7003674801c080c0bb00723c808408048010012fc82520812c47003d9880240801ad701680080180d041000240800dd323845880200800d2d09a2f8802a025834002408049b5028e74800427c03c02e8c2852400d869f234002c08018b30228dc80780c54c400fc08021c7003a0c80040812275004464805402f61c00140800301008c84802a08017b30012e8806608072110055ac804201c9280024100003d83066080180e5f3000241f7a88000a080028701119c8006080068318625880da080098f27aec4803c04db7c0018080329901b7548048030e2c0006080010f0176b0801c080013301df28803874a628003a07dbec028a7b1160002a0bf3aa300000480365d9be000100820af500018080560808eab000604800405183400964fbea00176084447f0001e4812c21fb4400ba,
  0x2b5fc00680832ec10001848006080634101d9c0801c0ee7880090080003b765dc88020032eb800b2100003d374a6c80080802af1025fe4800a08547210001e080120743f4004a08001910149a880b4080207d00590080280848551000210802695b834002adab0f0001c107a48003208099f100215c80360800623004508801c08000c1052b90804e0800d0f007cec803c23aa8c005ca4e9ac015608012973dbf98801808069bb001868801803866800820af5840026080006d0544e880580a80d800600813685000558800e08023ad000a048064080051700a134802008016db19d4bc80160d1fb800c004b6d80170034d1800c4080025900600080d4032bb8006c0802b550288808042032dc4003a080006105b2d8814c0805f0901271080b210f8fc004e08030590048308072120f54001a604118001c02dc60004a3d8f6400c008017f30ad80c80e2,
  0x987bdc005c16ff5400661746280022080266900333c80024e9df000a80800c250027e0804c0210780068080aa3b002618805a6b2c34007c15969c001e0800af30104d080120802851003f84802a08065a5022de8809e9223f4026202e33800482a6618014c02917001900800b8d020070818c08071c9007ff880204216280078402958001e06454c000a02b0f8002a026bbc002403b1b4004412e914006608092030058e8804604e35400680a9994007608033b90246008008150590000c1152e800120a1d74000a0800ddb1be5e0806203948400240800cb900401c815a0800049786ea0807a080f599001d5c801002ea1c006020a384002644e0400006045e2c0048080030101999c80220a0da0007808055a9004ad0847c0800d21048b18800658426c00040805f3b00ffe480e4,
  0x1100e800301f44d8000c38a3f0008c36ee48007008002870110e880d808008bd0061f882b20e912401b6c7f0f800a2118104000208000590290b0800608128d70039ec8042aee3600010080220f06054080500d3ea0003c274d1800180804b59001ca8807c66d980005613dfcc0076254508000801a2e8002a02d73c003c9f3dc40030610594005808001f7029e5c802a06db7800bcc12fb000a229c6240028d93104003e088196d000020802a26509c00721a2ad80082080c8ed00309c829a0805c29017550813e0803f0b0016a4801a21d000001e1c55a400c0064b2c0030080017f00b8ac800c02a6ac000c06f9f401ba080143b001bc0804e057f5400261728e8005a047c84000a081cec70004b08002080ee67000134804210fb68003c0802501002d1080ca,
  0x46ab40040046944005408087dd003954807808001513e4204800c080125f002ea4804836d19400aa08165f7000df0801608003470081fc802c19242400700821ab700021c8020081a11f000df4804e08012bf00203080220801ba700498c803608001cd29be60800239f97c000a08c376d000078804408003b96aad8080700800c617bd4a080200804b430025a0807616b78c014c080137b001a0c8034a02edc001e0800c11007818822e080251911058c80800800e87008944801c41022c001e08038a700d758814008078070010d882d6080038b012f04801c0800a3d0b522480a208016a9007740800e08747cb00011c803408006c50e85e4803c10000ef209c34803208003df20cba0801e0833ba50000dc80040801e49006e4c80928a2f780004080293f0037b080ba09d4f40030084688b0002ac803e0805b79000aa0802a085b613000164800608001d3167540803421c70800862bbb8401180802d1f03d764817668ec100004,
  0x5fced800246999a00070026340001408001a500cf0880820803139070b0c8012080041b7aae70802c0e804800820807ea700035480c808034e1000d04802a751f300036723b9c0090080048b01ddf480d20800edb376f008196080bd4100077482c61014880084083e1470001408202080009701ee7c800e179f20002e098c74b00000c800805e274002408003d700650c801608004a3064140801e3c03fc005c0a9004004c132c9c000e0438080010080048b3c6ac8806e29143c005208001250165a8800c08ba8b9000060802a02103c007e01a6d0006e0800233080035902932500940800d87002d6c809c0800e6b279d148032080157f0019d080288c4ae000088498900052022d6401520f97a80192106de40396080224b001b6881020efbb4001c325d9400a4179e340070080035f434a6c800608523f7000078800e0bc06c0024,
  0x25b3b0005e08031d5018684801e01a808007873ff68007a081aa5500031c829233de3002c406d99800080802e7f0023f88034240450004ab6ed840006149510002a5a25c4003008074ab014a64802804bfb400120b9778001a082f35700056c801025bb4c001e12fa980014454250019e058c4c00a0084bb5f0002ac81329f06f00090364770006e3d19b4003001d42c0078c9fb7400127ccb80008a08002951993f481a4080f8ff00013480ae41e5f80016082dbe1000444801a080024b043aa880040858d71000120801e0809127000c9c8060080001d080002f11ac9d000808013f9015074802e08004cf0773b880060ad6c4012008000b301f85481a00800175009f7c81bc0202b4016c955b9c001a08009890082b880a6080028d08002f502beb5003c296b74002608156bf000158800a04b864001e0b41980050,
  0x3aff4019803fb240102080080f019b80807208004ff05cce480de08011a100cf20804c08005cb0354a8801e040f740084c9347400300ec70c00d211670000c0080048b0a0f80827c17f9b800020329ec000c21a9dc001e080150b34f69080100887a9d000030806008125f50018f0803808018d9093ee0801e080b2b700256c800408001f703e51480120803d7b0052c8801e105f84001a2f628800f40856e0006c080abbb00061880c2086e73100002c8012080236b0f1c60801206dc7c0018080296f00104c80c60c6a4001e60f7aa40358080080f04a61c806001b42c0002080bd4f00038080700801df50374a08012165bc4002608018b30036b08036080109d17147c802e0801115039468800e08f56ed00002c807c6f588c010a080003508000e50ae041002e082be0700012c800e0b092d7000008802402fa800066767f74006c0336940090081a1e30001248036,
  0x9329e900000c801804eef40036147c78000208002650dae4c805a080980b000b308004083e36b000198802008034910128688018081330f002ea8800a0d9e3c006c081da0d000da4800c05d8940006080000b337f98c0300586c8009c07f6500038083f2e3000460806c167b5801961421c400240806053001b6c80620803a4b0004308024080032b4de418801e08172b70004b480120800fad001cd88046b4e364004e080044f029b8081080801a2f028d1082f6483be400ee0b1af801380801dd70016688002019f94005e958668004a67e2bc000a0801091007f50808c8a132801246ffc90001208003b90a1f64800208000251000053104699000608040db017b4c80040505ec001e08001d3028e7881080875f950000a8805408006b90ff9c0801208005a70610bc802c0425d4003c0800445006f4c8024026bc4006c0800db76aa87c8072030b98007e080944b000a1c80cc,
  0x3129c004e025878002a24d20c000c6edd5c00064fffb000aa08473f500015480040800f95002bbc801e239778002c08008dd047c00805e254a840012913f2000540800061249558801202e6ec00260800c8302ed3880362ad6940022081b395001cf8800e3f24d4003a0800eb9001248802a081018100132c800604a65800540800dcd0068408182516154034001a694001e080013708001bb0df201000e1ddfd4007e08014b70718b8800401a2e0004208001cf04430480368c41b00032c5dcec009403acbc001e05d0180008080023b120fe880c089124800c408050930006308024080229d012558801e50a51c015203b668000cd3d75000c606118c00480800abd24dd3c800488c35c009c0bde7c00240803b21016044800c092923500000c801e08095210049388578028568000602b114004c,
  0x26570006408032b7004b7882760bc28c00120841f570004f88006080046300caec80a4099a9400360803aa900086880060800be14d0d7c801e08034a50007908028028680006608009a91e51cc800e08052ab02c25882d408025930012908014730948002a08053f500e074803a149400005c4e14980112020e14015e02475800fa0800125080025706d285002405067c000ec1b5f0004608171610001d4803011381400080c27a400ae080decd0002488024039350016623bb5400860918e73000038804608002e72fc8d480ba1c6368003203dc04000c02ecfc000a080153d0064c8800c063bd000924644a4008e188df0009e0800269b2732c813808006c5002e0484860801163002078802e080a06100165c8008080c5a100016c80660800fa10272c0800a049704003828000058b91a4803408021a100159c814c0802ce900188c8012a4e5c8000a,
  0x840ba9000488801c449f700050091c78900001080640806a7500028880140805b2b006e60817408002d70534f88036055ccc00dc18ac7400120f405000da02e70c00905fa4940186080cd97000290803a08009e30ca3a48006277230008c0801393025298807c080005908000b3539a010008125390004e08c5f1100002c80360aaae67000008801008018b301ad188090080061f04cb488032a31654003a08297670000f0800e08000ad0800115060705021a080467f015d808008080031d0086b0802a0d0424000a01bd68006e08003133b010480ba052e58003483bcb00030080305b00a110802408001cd0800815009cd90018080006506e448807a03e47c0022080bde3007a408078080872f0008d0818008000e508003b903f9f1036c0803f8b002628801a02e0cc0040080689f00093c802c08019b500c6bc8006c654e000240800043080004906402900185c67880024080009d0f38e0803a024c9c000608007bb0039608038,
  0x367f0002a0802b550634ac8004044a540026024848008a08006fb06c7dc800c01bdac00125a6f6800c602ca6402f2084c480048080008308001675924e9006e081b57d00016c809a08008517918988222080d73f00381c800e1faf08000c04f1f0000cce4ea8000646892c0024163b5c005e17c388003e4998dc00b46aeadc004008005811d889c800814df4400761a3f88000c080025701353080080801f9d0b64e0801208024d900bc3c804c68fdcc0036c07758005608514bd000034800a03e1d8001a0819fc1001acc809a121530001e08004191bcbc4831a0822b970001a08048065950001c0802e19086148800602421c0068080828100025c8046137550000e02019400be080028d14eab88044035b1001ae080035f0277a480540800d3f003774801a080903b001658802ab8e34c001e080035b063a788030,
  0x8002cf01c384807e08000a7080035b03fd11002401ac480070080025f0ae828800c02a270003208010250da1dc804201b96800180800fb5067088801c081aa290000c0806e1aec7c00283ab84c00080805a950297348016199758000216066c004636019800900800c25001578807e059ff4007436004c008e08414e5000468800208237730009f482f208007e11b00c080840801169052e18830008006cd00a0388048089afb70000788002081534300230c8082ab17a0002006caa00102052fc400060804bb300fdf0801e08808a300016c802a08fd40000a08001eb0c0864808408036cd0055d48038080033d15526c802408009ad0054bc8004081767d000c248002085660003c0800d5503072880180e0408007e08099ad000ba4817e53f7c001d4087286b0000788068084f28001c080346901d130804208008e9082c74802008021350c7984805e0800ffb55fbf080443aba58009c,
  0x1fd9c000c612ca9c000408058c10003e4802a0355680012080035900900c803c0800125a9f58480780813fdb000684805a080085d03e658805c23caa000ae02f49401f60800eed0f28c880080d71080042084521b00004c81d208006d30a24e080e05ca92002da0800b99001f74802408006f108e314800ca14954005608007450090a0802a08024dd01778c80ea4219e800280801db70ccca88012816a2c004e6c7b18000208017bf0072f480463bae28003e080024b00e8fc80120800d8b0040a880100800329006348801a14bab4000408006234cd61c8006080015113d5b0801a08052b101be54800c18e9cc00788dfb5c00e82e3fd40152777aa0026408009f70035f883ac080172300e6408006080043f00efc480026c6ad00028025f20002604ebec005e08023c9000918801208089450023f4801408275d1000eb4801013b4440006ae77a0004a,
  0xe07d80050080066506b258800c0413c0006408000d31a77c8800c080013907626081100800f293142c081c00835cbf000840823c08008c300236880040800c2f092dc0802a0f549c00c0089f21b00009c806c08016250ab50480320e6f5000041539d8001202ce4400300fb7fc006e4811d800ae718d1400109e8f2c0014573d84000a22bc30001408003fd10a3d8802a5b06fc005208027730eb110803008003ad005970805a080201b0067a48060080136d00fbac80022274c8005208006790112a48092024a300040080a1c300eaf0807a0803d7503464c804c0800c8300873c80fe03a7a8016e03f50c023e08044fb00063080080497200268031cb0005011b4b00054080440b0005688012da61640028380004003001aa9c005c08007c9005d5c8040029f4c00600805e2b0236f480981bc17c003459ff940092,
  0x5c99400025f07b8007c5e6a700312083339b00006c808a080a18d003078800808021fb00557880760223d4003608018d900f75080440800a930070a8807253f014003a08004d504e6f0800c080e045000f488038082116d0000c8802808000892ab8688018682ae80026080321d0010c4800c0fbee40024a2a06c001e421ee000660807f150035cc805a08037490124608006019d9c009008001cd01f85c814a08000f103da20837c807318001e0988cd100000c80140cbddc005a0809e6f005dd0800608010a324d13c803c080349d02899c8012080045507cf7880340800059af7940802a08017e1006fb4800c02b95c00560800283027bc88040402fd8005408000e500fc00801404fe6800601d672800405024e8003c08002870a5420800e073454000c0748f40006082c69f0000a080221a6964006e0800fbb1757c080723dba3400ba6f8a0800b8,
  0x801fe7164480801c0491e8003005ee4800088f7bc800468014bc005c70501c019208083b900077081ae0800dc9188c64800805a17c00220aa34000ae0274bc001e1b5b38013a2e3ebc020808005290038ac80740808617007edc80dc08030c700bdcc801a080f9370013d0801e131e54001e1ba8b8002e2fe194005a0806b57002b98805a080c7310003848062097ee2500001080240841f35000418801204376c0010080233300561c8056a30508001c080009d08005cb030ae100060800ffb09dca4807e9ad68800261af09c00e808079cf00c5dc816e0800851019320814a08007270039e4823a01e9d801bc08006c5042ba0806208004eb05bfb4801e08000ad23cf208028378bd0001a06db5c003c3aa15c002208089b3008a6080084cb2b000180800779033760801808002950ce0f0805a083225700010c80180800905d9255c807e0370900022,
  0x37f08000c080002b1b1200809801da500082081b97f00090c81141c152c003c0432fc02e80806db700237c801ec33ba00098080081533d7f0809c083d8801540800acf066b7080263bdcbc005e5b3158006e47cec4002a8a2128005e15779400aa2f5348011a080023b0090ec801c0805029036f0c80022e934800340807b010038d080de08014bd01c7f480140bc6c91000004808222024800240810363001a40802c080139d08d0c880180bc49800060666bc007c01a55c00c008074a700aa64802008048e501028c81a208009f50bd1508284022b680004025aa0034a08007570fc274800a082e7a10000788008080b2490023d8800408066cd0002a080f8084f74700005080161818e400480819de10005f4801a08006b909628080480801381001e10803408001511ed848806c08008330032d080080254e0001608002a1052d4c80140800cfb0023bc8066,
  0x8000df08001c10499dd00e435ac64009404677c00020831d000d693e3dc00180fce1c00ce08104bf00077880e40800e1d6a8f70803a080312700756c80020800bcf3a368880d81c2e1800040803bb704bf60802009cb20000a080028d00621c80600804165000384800e7ca2d000400810ec10008d0802404fb18001286ce2c001e0803e110013f883aa08000e30d3b1c81800802bbd0063d480a620000054fd268c01e05489400b6080041928378080480800cb900a5d080724a6b340202a5d698009c0801e2f011790800c061f08000e08011e70df24c8006625570004608010e7105cfc8002081981f000b008016080afa300207c801808250d900009c8066041d48001497333000120800c2514402c81d2099af80062080a1e3001cc4803a0802737062610802c080023b127d3880306e37f80042082b8530008b480ac0800419089ae4803c080068501c6748026080014b068ba880a0,
  0x1bc82800d408007b505591080dc2f6d18000c07c8600056081fa3300110c8088080635f0129cc808a0800097080022313b09100b626403400062bca78000408031210085b08006080015b03e2ec80bc51bd5c003417a78c00440811e870006dc8024249704005e08019fd1cde3882707ac0580020080026b00884881f80800101c75a28804208062d50064e4805a08036310479308004a9b4c8002a080003d08000a315228d009e8f7338002a11c0240318080198100196c801608013bb0010f8805408008290044a0800c020508001808007c32fe2d88038088427d00002883542d3c400010a17ba0002a0800c6d19af64803c081f2b500021c806c08001df08002e300c6b5000c080552b00bf7c804815bbec001a080022308002410070a1002a080319f0012ac80180800d1f0014e4808808025e10041dc804a03f8f800dc08000e50633c0800618306c000e894a88000408001af08001b7008671001808001eb038fa0806e,
  0x801c73000f9083442843a800ac08023a700981080240802f81037158806e08008dd0541248010b6fc1c0006779160003e08079cd00a48c8048165524004608011470111a880c231b9dc000608043c7004348801e0874b5700004c800a03bf280024940b60000209fc4c00520f7188002ccde5e0008e080059576668c802608059210017a880182c45c800a0080422304c278801208002ab04a754809808000350563fc81ce0ce7c801541290f0000e202acc008808059f30016a4806e08036bb004918801e08004cf80371c803a431058007e0800133080062b01bf0d00500800cc721db8c83248c5cf400d808b69c900002c8004551a840048080e0f3003cfc80540809b5100114c800c2c2cd400148f76a400043e4954006c064224004e0801d5d0072d8803e080246b00327480300807a65000f1480b8138ce400360802d1d0848d0809802a9400094,
  0x8099cb00104c8006080092f0ff328806a0801a7b02a39c80aa0804c010004f0801c7964e800c00800f0b1b1248802cd66a80011e03df5c001a0b437001ec3af0880046336984004208001f300e2c88038bbbb78004e0802fc30004fc80340b2524006201a210029a05b24c01da0800481030038802e08038710076a4800c08006c59f7af48080082542f00007c80160800067080022d05980900080806b05006538802208255e300008480300800d4f23c5bc804e08007b50d1508802a0546b4004e080006d080007f0b3a49000204d314004008387950000fc8042064aa0003c0800c2f0eba28803c08001918d063080c06c6b7000020ad71c002408564a300017c80220800c9d2233e0802692e93c007608002090d888880360f27e4004ebcb26000080d7870001608001cf080024b01cb3d00d2080122b0033008024082d5e70004f8804208c0040104080a8370008ec809a0800a990089888114,
  0x3005c00660800dbd11522080f00851e93000100804c082f35d0007c880020e3e04000ad04c10009e0a8524000c0807271002a9480160835113000510805a168e7c002a08077b300ca98815208003ad1acf2c81d809cd5e100000c80c8045a6c001208004c1003ec0804680cfac00c615ed4800dad385b4008204a430000c0aca58029615c67c007e0802479002470800a0800d8504c5b4802008009ef38a98c800a0800107070f08808008112ed0009e8805a1374740010080574d00582c8080080175d000d0480460377e80042051a14003e08023f30011a8808e09114c023605842000041d6fb800060803835000894807e136770001408003770118b880040801b5505d1e0803c85198800a2080006b02a8dc836e0212d800d80a2754b000008803a046e0c00080b4604001608175db000d08802a591ccc000608000490800065085ae90002,
  0x318f58002a08001c9080042700b3cd001c11cb8c00a808059170017dc80780c13ec000c080080f003ad4806e080119b161728800408000c520fa008006080221b008304800c054a5c000c5fb71c00182f5dac0068122ddc0118081520b0000cc80020789700018080007f08003e5029d21001e04d41c00100824ec900008480624c6240001c0802203021b888036080353b062a6c802493c54c001e0e1ca8000209f1ac001215b8f0001c083bdb300064880ae0273cc016e080037301308080ba0802acd008604802cdb53d40070080813b000dd4800c08aed6900008480140800eb900111481c00800b8d005b2c82e812cd8c0008081259f001624804e080001f07f148807c1064a00024065928000e080654d0016fc800409ece8900000c800e145f180006080010703400c8004140f0400de08763bb000048800e0b7af8900000480480806ae100355c806c080d655005404800c,
  0xbba973000004801e05a1d000300801a3f0048d08012507b14023a080245f0008d88016080260505409c804e080ee63000450809008040a9037e308024081d75f00013880540402c00102080043f08004c700a35d00260203b0005405f5e800585bd3580108d0b1f8005408000d301db20801e09cf8400180865f050000cc804406188c005e1361700042080a9eb00990c801e0802a9708d27080a2080252700327c80081312e40034092d4b300000c806e08008c3006cb8800c275540002211e3bc003623a8d0004408000b308001af0300e900360804a0300295c802e062ac0000e8d517c001c1d80a4001208000110e66b8803cb4843000480800257196d40800808001bb04ce508094086f9f10000a880720a2ccc00660808d910020b8803c08516dd000120824808015bb07d6f0822808006230352008138429290000a0801a8712057c801e030e4000120297fc00aa,
  0x80002b148a1880460800bdd008acc809608004197fa37080080382c0001e0803aa9009de4817208086410005a083a2080c145001914800c03dd640008081f9210001548022080cb090029708008023a200010080024b13dac08020080020b049700807008042e302f2e0801a08008ad00c0d480de04df3000300808ce900083080a0080ae490068d0811c080793f004408802e08000a3016ac4805613ff9000cc4e1288004c8437e00068158d1000ae959edc019209553001c00809ded00165080480845caf0000c081a40816f69001bd88012080136d0589a4800c3b073c0026082641f0008508082080aea700018c808a03f9a80008080c07d002548804c0806e3300a110804235127c004a080703901985880540802b330197f0806437b1c800140800e27031e80801ec64a8c004808001e73d15e4802808000c101c76480b41a0b44003230a4a800fc060760031e2cd904000c,
  0x83981500022c802e055b1800440800e2f0237e0801e080035f0122ec806008059f50007fc805e0689b80018080664d007638812e0804283011ee4807203e4880190080364f019bd882360801183002464804e080224f043790801c080009702014880320af5dc00b2080a321001110801a17971c004c080ae4f0035ac806c08000492c148c806008036d103b96481b608046d501cf8080267afe7c0028080052f0358a4809e080046904c62880040800ab5003420803008000470b1e408014bfb5f800120801ad70a5e548070069a8c00080825e850000c4805e080480701b04880504a26b801861a7a5404080b9314007c038a8400660800269132798804a0a6b64009608020ed0b7508804608017770031448042080001d25d20880200bcb580136080092b1a81948008080008307aecc804009241b7000024803802ea54003008096cb002a648028057204002a0800fd314eb78800e2869fc0012,
  0x80058101abf880b40804297003a2080ea08370e50000cc804402393c000605312800540f2e70003408004630dfe48811620b7a40016080032b043ef081f208005930d51448008080890b000604802a0f3e48001c278df0002003fad0003004e4d0009608001a351ba94819c08008cb0031d4801e3d0bf00038067f60005404b5f80006080015121e0ec8006080018d080076100eea1001008000610f9600800c80bd28007408004c700ef00800a08b0d4003808fb3400be12e700009208009fd01b6ac819c08020ef001c148222080833f000c608104080e9170015f880a0063cd8000e08003130ddcbc801c080003b88caac80620a360000541cec68008407c87000040825f750000a8800e2bba3400460804c0d023ee080f2b5973c004c0b0d2400c00802d4d0095ac8078080e54b00285c80601b4e84000e080bc33000e78801008013af048f78801a,
  0x80006d088d04801a08003cb078c5080243dfce8005a0800ceb00eb3c80540817b9900130c817a0cc20800e8039948002c31b710000a080029501dd84800ca9149c002a0812d0d000150806c08dfc6700007880c801f838001e029c0c00541557dc003a08002ab0581d080de2025fc001203baf000f6400c14005008016af0136fc802208069470112e0804e38fe8c00860440a8009603bf8c00280801bd70197f48126080139326d330804a0833d0f0008ec841808029ab09603c82f60ca9c00024080068502c578803a9b0a6c0032080139d0fb8a0800608e10430000448010080251309daf4801a08024410017c08046080056501494c80a204a9d0001408011ef05c278802e1fb8f40002080803f002558800a080003504464c803c080007f08003d701f6bd00020845ea10002c8802808008152dd2d8800c29a990001a9e1434006408003b300bbbc800c08a1623000054808a,
  0x8c57e000880800e750499b0801e0807ba1003f24802a08061930003c0807808006fd002fd0804401d738000a08002237de7c480c2081c92d000110802a080013705a5fc801c09fd8c0038080f08f001ae4802208007db0139508012080047f0db54c800e1916f000040800dd303a968801e08001a3034fa4800608018fd023ca0801e083dabf00039c808c086014003c0874f690000a4806a080ca750003c0801e08011ef3eb5848156a54608008c69b8400154080032b017da883b41572f00050080009706f3b0808a6bf61400188d91fc00660805579000700802e031d94002c18cddc0006091640000404cea8003852d398003408000c1076ce0801e080071f0d061480de22cc3800600801a7b004f388008080321d01857880240394d000360800a310255ec801608003050089588008071cf8000408001f3022aa0808c99b4b8024c3f3ef0006c0801dd70087b881ea,
  0x80d73f00638080040800503002c5880140802a25007a90806a0801ddb00a67481103ddc2c007208aa89f0000388028322e78001408005bf11f600819e35f644019008003970050f480ae0801a2d007e78800c01b2d0000e5881b4003c09f8ec000c143ffc003a080044550b4108092080027702465c806ad5adb80012080006108000c739aee5008c3719bc00880801d2100525c804a08066b9000358809a080730300192c801a08005571bb3f0802a0809df10058ac801e05744003fa076adc0054080026ba3b714809e08984530000288076080510d005124804a087e55d0000388070081e9770000a8804a11c17c00400802b13002ff4802a08001c17bfd2080680817d2f0000d0809c0800eb73219b88024080b983000230800a08000b308001fd0506f5007a39e588000a082706d00015c801a080215b004d00800a1d322c006808004cd00ff44801c6ac49403140802e5b002b4c83ea08002e308003ad009179001208007cf004dd48072,
  0x37d9d8003c2321f0004e0807a570036d480d008003a12dec7c80120b3a9000365aaaf4000603025800240802cff0150f0801a843ab40046080078d3c3930806c08011c50b0118809cd4d7200044080018508002e702a449002a1ecab400580804b77000dec80243def9c007408006170255148054080585d017434800aa2d3f8013a01ffe4001c08071150005dc802c32bd84000608a098000a1cd8ec000e1ad8d8006a082142d0001a4802c08006d3004064802e08002abd1b6e080360f663c00147592e4001c0814b4900048c80120804f2d019050808401b138015c08008690eee30835c08000610e3468801c1a6e80009c01f4e8003c0aa97001be2bc4ec0034a57bb4008c088a5990000ac8006080028708007db0074c9001608088eb002ea4806808064c10019ac801252f768003c3e7d70003a02fb5c00120801931057c78808c,
  0x8005811f3b50803c3729b80040080048127f6a88030080fee90004088014b298b0000a080f265000f0c802408013ed00d98c807a7509e0003c080025101470880300805abb0004b8802a0806ac1003e6c80280439a400d401d32c007e08006fb03fc8080ba0853b310000bc809408005d500912c835463768c000860362c008e5440b0028827c60000800800c2f1ba300805e08001df09213c80140800f0d0056e480042ad584005a08003d100fae080480bdab0003203e314003c0823be700058c8028020b5c006c08021af0a4e14802c026644001e8f55c80012080022d0191cc80280802405032154800208000950d54c0800630b284001e01b838000c080152908fde0804e0806443005ccc801608012290f0e88800e19a48c004c11b23c003e028fa800840ec5a003e4080312d00aca8829401c570001c08010af018ca8800c0800c73001c20802c,
  0x4a5a80018080013300be88814208030a3017afc80f808012b5002014815a0d389000f80816baf0025c080d00801fe100df20800c08009fd02f688802401bb4000a2080015102673c80262ba5f0000a065d0c003c084ba330001d4802a3381f00138080e0d5003c60822808006530049508026080ded1001d84801e3a5c58000c08235c70007908040081fccd0017d08020080011904f6f08052098fed100000c80060800125080095f00ea010002080acab0063c4800a080052f014e38806e0800d4f069c9480040e20740056160738002a53f404006a0800209117cf0808c028198016206ee940030020fe40066080103d463918803a0800529156e7c8050038234003c080211301f87483ba08057d10243588208083aea10001088006475d4c003c29142c002085792c0046081c03700028880620542cc002808044fb015f54802a080dde7000120801a080075700653c806a0e61a80074,
  0x80914f005c50800a01cecc0084080184d008fac80020806fbb006710806a0fdb5400cc08016cf000bdc806e02d868000a166164008a0801f3902b3e0818e0801b5503fd84801e0b919800280229c8003e0810b5f00062c80160f88b00008029180009a0800853002ebc807e031830031e08001df06530480f608009430023e8802608074b1002aac801608007ed003450802c07f8f800cc051dc0004e542c8400121c9f00000c08029bf01c228803a18708c006e879908001001b0d8000e07c234001e08010fd006760800c0801c8d045ad880180806c7d002f78801e08003290b9f448054034afc003408006a140ead480201d7dcc006c069e74008a080afa30002e080060285c40036086989f000038800408026d50065a080920818ebf000814809c088484700013c8006080079f16ef6881242f8bf000020882cdb0000348006080002564bc2080cc,
  0x40bac02681f044c000608001eb02bf2083360802fb308e50c81e004cd04005c080f4c300200c8004369054003204007000660805c0b001edc802a0807faf00d63080109f8370000208050ed02fa94801608000c503b3a08012b5fe3c0044074e84004808139eb000104803a3339f0008c0800eed02f7c8807e04bea4002e08098f9002d008014080021d00f5c88066080017f0321c4800c0404240022080157f0490b080200841fbf000230800c08052eb001e08800612238c008e080016f0386d08032081f8a900071c801c17148c002c0e3b94006001d55401600802b97024c0c8002137a9800060823e090000d480180263d4002a080024b08004a900ee59007e0803cc701d344809a0807e67002fb880e608023c50eb9e4814a6aec3802620800089125334802c16ed0c0046116a300096083e5c000286c540003c986c78001c0800e95026fd08050,
  0x80025f0376ec8014080360702de84820a080002f13c9f0805e6789cc0042082e2730002d08012b5f1f400240800b9b0a083c80063fc07800180804165000b588060080050302e248808a01cbcc001a0802c3502d44080220800683636bdc802a0801b3700e718800e080da5d00039480d608002b3007aa0802008005570416e0804808001eb0104308010c253b0008c330e18004c0363c003420801223002a548056d40770004208050d50008d4804608019a300ac808090087da5b000060807404521800c002351800c64f1bcc021601e1c00006080022344de14802806d704001e0b88a800720800e2f01c08c80420800065102fc0803e01f1cc004808016b500a09c801c08005d101c3ec8026080637d0036b080040c08b80006080026908004ff0168b5004a05b738001808051170308f88040048ee80042080042d02a78c801e0800ed100f018800c080033501d880805408001a50127f8800e,
  0x7fe0c005a0805b4900e23880c20834f40012030f200012080064100a72c802408030fd01606481a2080059f003c9081a00800167405c708024183b180010080046375d668802614eec4001e08074ab00380080d8080089b07cf3080224aa24c003808001cf08003fb009a35004c377c4c0008215044006019b5bc001e050e2800c40cf5d000aa075bfc02029c4e18015008002511bb1d8801e08000e322ae5c800e08000710736a080464e8db400620800bcb1e44308070080042d039090807853490000a40800b8d0014a8810801a12800340801433009cc080aa08036110101d480048715fc003608000c7125cb8800201c3ac006408001a30b0d3c800e0c65b00024021a880004080022d0906c0803c0805b87001668800e47e094006a16e8e8014408001a50a6bf0800c08029a10dbcd8803c0806785000240804e4651740014080155f047e6c8088,
  0x1f57c001208032cf014a4080786beed0000602f26c000609ada8001ebf1ecc003013516c00420803c4f0462688018080be25001e3880041810e0001e0802903002a9c800204ce20006c0800a1304d88880ac0392700008086aa0001238c6ec005468474c007e0892e93000028804809c17ad000008804e08005db002ef4800c14fa74002e080047f00bc5880b60826b1900008c80041fec54020608072cb000808801e08038ff007f3c80ba0804eaf0176a8806463288000020806947009434801e08707b1000140801e02123c0112080684b00b460815e08016eb001bdc804c0800371006c84808a1c3fc80032081df8100010c807006fedc01ac01a0e400f4080028700ccb4805a08009899132c0822208026ad0181a48020260f0c00820803899001428809606e58c000e080503f0071f08030080022d01b7d0801208002ab0366dc80040807aa50006fc8054,
  0x800f0b4758a481423b30d0007203b91c000869626c0030022fc4004802edcc000608000c71336a080700cbac00002142b8c012a0406c8038c020830000408050290004088030036a38002a0802c5900a6bc801405912c006408033a300890480020803571004220802204b00c00200dfbc4004808006a30de9c4801e080926b0008b0808a4a824c02c408025ab03c7fc81320a74d00010080420700c9908036025af4004e080732b0086b8800c01cbf00050142f100054582f6800640804c7f01ce00838008003d70ecb0080760825cf70000e4802a086940001208000df022f4480300804561024e64802a08003a1022a5880200805c2f008fa8802408000b5080023b093621003a3d062c00863d222000240815197001958808e032424038408ac10300003c808402a144000804937c003008001b7014044800410afc40008,
  0xbe20c002a1fa76000bc06dd48003c08f674b00001080ee08000430800067345d1500a4080017b3b4a54821a08039230016c88012237a440044055cc40072086db8b0001488010215b980002080621d000e9c800a348ff000e41bd5a8001a08c77e300002c806a0800b930030c080300a2ae0005008010210021408036080079f004064811e08023a7009ac882be055e24002019244c001c080009506a0a480020873bcb000020802eb3a3fc000c037794000e0807d3b006430802e092493d00003c8026080008b080010f053159000c08007ed00311080a808017b904400080ae08076690083d48336054a48009c08003ad02e900805201de14010a0740f80022300f6c000c0853ba50001bc80320812ec5000bf8803a080056500decc800c08066c50012548030080015b0354548258064494001a080094f0698f880ac080bb270023a0800831b310001008002c508004a3011cd1000695ec140008,
  0x804b0703e7f0806c02d408001204cfa40048081e229000b3480060806f1100031880720802f7500168c803e0d32b8000a082e5fd000054808a0501f0008a021ad401583317e40054075fdc0024081681d000b6c804e1600c000123873f4004610a8b000a80813931002ac08072080170f004f448038d11944005a0842c8002a08009710018ec80701f331400146c79ac001e0800ddb0021a08016bf5dac00600529a4012c031b3c01980800805020c34813a0802527003c0881840805ca700069080183f630000c8080030140dff08010080079f0e3490803208006534b7cc480040a58f40026112508007e080335b00097c801e080031d60c82080400f0c6000b6174c1400460852f310002b880440806faf01ec2080640800119080013d014d19006203396400cc027f140060299e4c003a4af56801c408074e70020808106,
  0x576fa8037208000c708001df0380ad0024080050905d87c801e0800017080002911c3d10050084b515000050803c080010108003c7026369003c080f82d0058c0801e080475d00427c8090080116903075480100800b1500201c800e0f26f8003c31af30001e1b992c000a080033d96c3608080021b20010c080f1d500016880541a9b20001a04a984001209e9337000008805e8dc54c002608008db18b8c0814e02bd4c009c080026b01d2a4808008032b7013d14800408017b90152c480420224a00054022e7800420ea5340014082608700007c8034080008308001e70928ed00c2065e60010e080622700032c82ce08030fd03d0f880060801f7b0b38d4803e08000fb0800167066ee1000a080434f00fdd4802c080363b0159f48018081f325000274809608013ed0031e8802808009c701edc880d808008232067d880860800151019ebc80060800d8100e200800a080fdb70002c4806e080addb0001f080180810be5003560811a0259f402100800fd3009bcc802e,
  0x8253b500029c807801c154000a08023ef018a50801a081cc510005cc801e049ba00004080004304ca288086080067f013b1c80704eab54001465726c004eb9c7f8000a0800d79003b34800802f60c002a0800eb9007ab08006080078d02acd48066080a5e30007a8816c0381c0005002fc2000240a94480030080f2770046188066070594002808034a5001194801e08012411681e0804414b768003c08065b9006ce0809c44d448006a3080f400540804ac30009b480120395b80098028d680006045344003408019a308d1ec8012080003bc738008212040c7c004e0918a9900004081600804f09009d80808a083c4c300009c816201a9b801f2081a5df0003848032227c20004808014cb014530804c8d2e98002cada82000481ef1700024113ed8000a087065b0000b480440809589003814804c0800617032dcc80325ccb70001c,
  0x81c88300011880360800b2d0090948010080013d09cc8480440806a6701ec2c806008093b5001abc8010d823f400663cfeb8000c0c48c0003c08335410003a8800608001150f5d0c804808002b3b5a4cc8062080f91d001c48801e18f86c001c08000a3100bcc800204d5d0001e0e5f4c00280a2e7c001e08079af0083b880501562380052932a3c001e0a2b580026080abfd000c1c807615a530007e0340ec03606eea9402cc0800a9fb06324801c0800acf29f91c8014052c3c000ab8e738004408000f10deda080220800a1f31c38c8014080139d06e314806a08024f5006360808601f154003006a87c001213d8f0003008004eb01fc1080240801273144c988064080156b005d60808a02a024002608150fd000500806c125fa800400aced801200800653132b5881ec08027af0019b0813ebfcdcc0426d48518000234ff9c0018,
  0x140f94007808005db002cac806008017ff08e53c80d201da9000d808028bb0344408044081d5eb0002d880180b8598002e3adfc400746170b40078081067300208c8028080177b1501d480426ccf00007806e5500134080048bd3319884120f981c000c03480c00a208063ef000e28807208001a502cc4c80d421230c0028053c6400660a0680002a0800137011514801e0800481005250804e0816d390015fc8020041da40006080101f001a188004080044f003f00806e08064a30031dc804e846a88003c08016cf000a90801e11bd9c002e7ad648007a08097eb000244801604ef1800202a3dd8001008023350a7aa88068c75d48007208029110076c4802408002ef0b639c80649fa92c05ae091b4ed00003880ba0801f6713f66c80640805b970283a48036020a9000020801387041924809a08009fd02c0e8803808000fb055d988016080260f00a8548062,
  0x5f1000084082f677000078811c0aa6c00046051fe4005424ffb4007a08034d30025a880a808001c903c058802801fde8002c08002832cebe0801008421c70001808344658e38001c31134000202a3380001c0801387003c188048594d38006255dd9400060805747004598800c23e7900034080155f0042a88146081131d0007ac822808590cf00006480160461a0003008002cf04a100801e080136d05841c80140811fff000424801c083fa4500006c80861b6a5804180807af50081d880aa05a1cc00a8292ea400060531e8001e080068300592c801003fe1c000e08002392bea00802808027770601b080140802f75007a188060093ea9f00002880e801ada80008080b7350001b8801608003d16bd2f4811608007c90c2830800a080bcb9001284801208044530014b8800601c044001a0800d850d5598805408024b5000d90802808000170bf0a0809c08d4c80012,
  0x80080502ffa0801a0800bcf003c8c808a02373800669be6b400700800233339504800c14c3ac013e080021d0199c881f20814cc9000294802a087248d00012080440810f73001658801801c26800280802a97008388802c08000890800095d0ae41000c086cb4d000028803a1ef48c00920c5c50004208068b1000d34801c28e3b40002080944b000b9080b20801ecb00599480960801d7100084080f2080002f08001a50712b500ae0807c67000200808a02ac7c002411ac1c0016080d46900025880329b666c001c08006c51bda7c8014493184002a0803f6500136080841258e8031202abec005444cbe400a8025e7c003a08010f30319088036019dc4003c080cb630004bc802a08005d106a350801a080a673004394804e472c4000040f7b180030080635f00e718804e70b504004a0801d4b011d588238479f28008a53d36c009608005cf00ec288032090603100001c800a,
  0x6d08c004e08006fd03220880663e48940026080ffa7000370806608002f9031364806608013810061d8807c080043f0be5c080cc0801af303ee98802408025b104ed20800c0800d8d00598880f00805cf90007088030080479901b8e8807a01fd9c00a052f7c4007812b0c400da080d2350027d0804808013430b3920814a0803fdd00f6f4819c080cbff0006fc800c0808edb00d1ac80060800b47003cf0803004767000740e62d80042080155f010d748064081c9ab001be480b61852f0004808001b700ede0804005892000200800ad9abc520809a086340300024c8050453bec00b82c871c01d00805d3d001b7482d00800fd100353c80166942f000260803c1f0009ac8010080111501671c800c0b589c009e08004cf064b50802e1010ac002c20896c00363b9b30006408014330096a881c4080044508198080e20801945000a8c801408ebd65000014805e080189d1f405880060801357003ad48036,
  0x81251d0000d88014055850002e186e64000e0800a7f007e38800c0808d910017208036080568f00079c801c287e14008c08000c501819c8010083fef900009c8098080143310acd4801608324a900004880241472a000200339a0001c08094010001c88002080082902f954801e0801ad501cb38802808008c30a88b880084498480232c70c2c026ccdef740052080014b2b1d18805c083bb9f0000b0801e0d1ee4008a1025e000160808e7f00458480a4080238f000bec802e081ea390002708006136104007a0bf570004c08010f10012188014080e95f0001708142080001d08000b3211f7500e608014d50935808126080483100122c8004080009d11625c803608000a34aa540800c080acab002c58806c082a307000270806210066c0126033d40041a38be9400400800fad2f328c800208005cb11f4b8800406840000508f08600004080e81b0048788042aac9dc00801d884c0028,
  0x8019150df860813e08351af0001a4800e106a6800540800d2101546080060e5bbc002e08003fd4f021880201c4a98000604945c000a09ae859000018800ecb20840012060a18006c020fc000a20806c35001234800477c10c0056096fef1000028814410e040003a08039a100794480501769e40010080c5fb00018c80a44427d400060814ced0000b88204080676f000530800a08000710a32e480061d30d0000808001a518b480804608002650f33e4807a01b80001601014c0036c080b5af00046880060362dc0056080027747b7b0803a080ec6f00050480200800a490451dc8004080281b0027fc80304cb32400b6043208000a19545c00121415d0001a14053400540800335011f8c80ca080015d409680820c114a780084054a6000fc2c4c080030095142d000028801e080032b016814803c080bbed000334806c18db7c0172,
  0x80775900035c8004080114500b67c80266112d8003c080b215001a60804213f01c000408002b3008b148092029ff0003c086a3a3000088802a081a9c006415cffc0002080015d04e39885ca08356d7000404806c0470140106085658d0000608078c9e8b000062a25ec003e01ea48006408da04b00006080080800407005f50805a080096b0256ac800a696c480050080042d07cf888012080364f016ebc8052076b6000022d1f6c00580803e330232448050095e0c0004084d3cb0001448042069000001208009ef003924809608000b508001c10c2a9100ce0860daf00004c80960803e65001d7880d69f7c74018008006fbd8eafc84ce1c9e6000260800427010054802a080006b080058103b501001c085338d000078801208047bf00a3bc803c08012b5011cdc806008058a30004a4800e030fd0000c0800b9317b53880120809f910004fc804026502c00020800067889c70803c080357d003a58801c,
  0x954f2800460800cc70013d4800c080084120922c809c0800a9900f654801e6697200230080006b557bc0804604b5dc0266090bd800a807ba880060080275300a978802e080091d12885c800e0800ffb0054e0804608008830ccb04803c08022e100e424801808dcc6f000054800c5a58ec000e0803eef03b578802a080010f022a2480720800ffd0086c08004022c08007808150df00040880a231b834005c08001c1080022d01624500100801997025e24800288f8380016029dcc00120252d8004e0530f4002a0800e5d006798801e080045d0058d4803c2c8cec003c09cc0c00a8070fec0302053b4801c608023ad001f448014029a9401ae1393c80048080122901aad880240800a75673e0080a44d95a8004e0827265000674803a033c4800360821cd10000fc8018080a1c50077948032142cb800160800d850209f4803e5b2e0000160808fb30029c48074,
  0x12f984008004ebbc000c01ef3400408306040036080151f1254188074098b000072d13d7c063c080010102ab7480f608a5a070000b880408cc868001e06abb4005c0acd8c000a1817d000900800ae50107d0801280349c001e080214f130d108030080075710ea508068019880000669b19400040c615c009c08012470102fc800c03927c0012036948005008000e3090b7880723b8e64004017ea04002c194e7c00b40cd0e7900000480ee0800493327468819201a4cc004e08c11800300800065059658800e30911c000a1fffc80122cd6b1400ca08093dd005f1080e008e8a9500001080a603d6ec0234379e240074868d44004008006d94c053c80140805d3100941c805a71a3e80004080020bcfc990807806468000200873d45000040801e08011d700988c8210080254f01001c8096,
  0x80353300837c80620245b0016808ada001b0261b000078080007108a610800a080006707ac4c80480800af14da204801e080023910929080420278ac001e080074f066870803ec1bb3c000a08004a3202ce0800e08018c7033c04807c1ab464002a0800bfb0319988048600438008a0801163004a4c80180ed41400060800fef003f48809e08035dd0069d48006526a900024100003d203ac8801208f584500001c801808007db572414800a0b35e0003c024738003c0f1bf0005a0800dfd00243c802a080252704d4a88008080958f00026880f0d7172802260801fe703498c851208013450105b88118096e88001808c1a8004a080276d0046f48028080006708000bf194f7d000208123470037008004100015b1d63b88036080019125c6a4800c0f0474005c0814e730020a480100806ee9002c64800208003732960f8803613591c002477932c000a11ffd0004408018a70897f8802e,
  0x8023dd0beb7c801205365000040800abd0b81b8800c184290005a0801cb5000bac800806e77c004627a500001a0804813003bfc803408036b9020ae4800c08033fd0098c4808cc36a64003a08064030030c0800806307000ba080041b018764838e033ba000b002c740007203bb84001202d968002a9ef33c00040807703007fa4813a08025b10cc11881b00387c8007e0b237c004608000830294008030080ee0009609c12c00320801253001490800c05e80800220f1d0400420806a9301df1080480d1220007a973904003c080042500737c800a0800059033c60802c0801d751473588070080010111a648804a52e5240432329050000a08014e70744fc80420549180006085578900003c8014d44eb40028132aa4001808010e71d7a5c80240800727054c548012033738008644d8fc000a08004d50e24888012,
  0x37be140078080042d01b3dc80960af168001c224d30008408001510c532880e00800d2d0017788144080041b004b8080221082640024163494001e504e28002008002772fce48809a01c164008008003a101b07c83760800e3b00847880ec08078d9013e8080a6166674008408018ad001bcc8080080b6b3000a3c80663a1de00012080862100238c803c092a5310000148034080019923b494802a08000250a8738805ad684bc00140bba52f000004805a3b5fe8007824ee5800b80800e4b3c11e8803619998c00120de468002c0800ddb001690804c082cf8004e0812f3100126c836002148c00200c688ad0000048030365f8c00060d4750009608000e36097048006080a3210001a88088033108007a1c21fc004808001a303bd7c804e892b38017822eaf8009c100002b2e8f0081ca0800065059e54803408000ad1ee9f48024080023b00729c8014,
  0x81b5930000c8808208035a1000b04802a0800d553182a080f208000a7019aec830687b290006404d598002408017770177608006283aac000e0810d270004a8803c08ead91000040801e0cbfbc0010080011908001bb154f150044d4264c00283fa134002401d67c00ae05ed2800560803161001024805a0807321000a18815c0802e010020508106081088b00041480b055ca4400760806d4f0038588072080637100044480261b23a80090085099b0002d880dc215eb00170080370303a6f080760800d010123cc801208004fd7b3480800e080018d46b724804e0448b800283b977800d208003556cf00c8032190a500022080006d7eed24805408002f900f81c804808002930c61ec8080249e8c0172076cb00002080031302308c825c57656400801feb44003a0803347030de080680983d57000010803a0800d13044b8c80028b7858001202a8cc00822ca5d00026,
  0x100e0c002c5e0a5c0016031a10003605c004000e08002836d26c880c408000a3080056501a8e100600484e000265b10a40022080119b004b3080c6080015118e91c803cc4fe3c000208009f506ae9880a608017ff000ef4801884f174003e033e30004c11f8c8001e0800f0b05a21c803c0623f400620802c77000ac0811e3dca1c01760690f800c009323802801c82e800ae080e5250024e4801a080236312dfb880900802add00b708800609d1e8f0000148036477730001e0803277008b3480c601fe5800482dc6880010080045d080064d003a99008c080189b004060800a0801aad07c95c802a0803f0d000498802a0801ab9036c6c8014094572300002c8076088aef500003080129fe28c004e0800e59005b50805a0805f65015924800c0801bf7002f94805a0b08b0000c03c85800060931c3b00000c800e48bad00048080030500d6008004a16ec80020,
  0x36204013a080094f0fb8e8800a53b79400180802485000a44800c0824f9b0001a480029c2a28009cb9e0c0000c344108009620f0bc02a608007d3417d10828608e37400f80962140016088af95000048808c08ee70002e0c91440090080041b04dbbc801892e0d4004a080134f02f5f0800608000a3080011910c43d00ac0804577000b7c801408050930010048034cc1a1c009808008dd7a7d0c800a080116300ee68804e080013d08005e70171b5000208006d3124768817808015cd003408804808009850935b8805008002f5005c38800c0206e0003a0833ff50001bc802a080014b015ee88012080004908edc480f6080100f018e5880141159600006084d840058081c24f0001ec8002081363300026084b00801807002680803c081fcd50014988060090672f000028802a08006b916fe8c8028084e9bf000054803e01aa0800766684cc000608003e50080d0802c080016f0307b8804675b964000c,
  0x82e8070003c0800e080e789001fdc80780821c8500009480100802bf900b43c80a408033ad000eb4802e081ad05000ff0802008315000160802e2d006e0483c00807e61000aa4806008002b33f528c802015238c001e06728800120801ac9048cc4800a08006f102fa308002124444003a0c83e8008c08000470eba008018092bf00012067114000a7c5af800380801387003bc880a2080033500682480c6c9c7e800482eba5802be6a51640046025d400012080007f24b10c800cc7a79c001408024430009a480240802cff00427480dc080056500342c802a080089f0116e8803c2ad230005c08137b9002458803a11d29400bc07d1c400400800bb9004dc481e6aacd6002480807f3300ad90802a0782240018113cd400160800ed10050a080180800fe9028170800808000ad0e6f20802e4f32b40006080017bbdfbb880aa08037f700099480120800bf5001ac0803a,
  0x801087001d68805208005270a01f4802c081234d0000f4802808001e73d26e4809208097510024688004080e6bd005790802408000c508001eb0323e9006608008230042b4808008057890002e4808a0800af1001cb8807207d51c0028099320d00000c800c0800a5700276c804a0238780028080bcd1000198803e0801997000d84800a01f158003e0801c550011b480100d860c00181e3c84008008021e500100480040855def0000cc809603b89800b00831435000208801c080756b001f5080600804d2f00057080360681cc0048b40e4c00d40801fd30478e48396a28aa0008a0bbaf530000048022023b38008462dd800006080068300585c806601e0d8002604ab3c010e084838b00014080c0455840020e0e340c004808000fb08004a301be05003c03573c000e1000071330f80801e10191400420800aa92527408058085950016e09679cb00002480500833cc001c080094db12694804e,
  0x8a6951000048806c0800b0318f8d0804a090c60f00002c80720801ad7003ab8803c03086000c00370a00012034b440024080507701de7c80580801a0502e49480020ae5c0022c0802b6d024108800e033cc4001208004eb0b92b8803c080074b0474708024033db8002e6ee1040018080da7100063c802c0802c5708e0c480120425e0000452a118003c0800df346e2a08042080a23100021c8020bfabb402a43a2e3402540800d4f1bb56c803c321a9c003a07e6c0000c0901dd900001880362a04ec00180801b9d02a00c807408012b3001f9c802a0800599050870806406f4c800441ba180003c029278002a4d5abc0040094cb1500000c806e0877bb100006880dc87996000240799c8001e080061100d854800208040f9039ec8801614640c00e606e0e000600802479000aa0808a04f514063c080013d0be7848018080ba6100146c801e,
  0x803e0901025c802a01e23800120800233870dac801e080664d0016a880641eb0400032097edc016008224810000cc80602b0434018c080155f00806480860801733001c588016182a54000808006ad0d7d14800c08006f10028648028afff8c0002082237f00017080481fd780002808001c900e0d080ec080052906bd2880a23ca12403ea8aa1c0003c08206830000e8801c03af500008080037308ea80805808002ab0b3910800611efbc00b00cc164000a08001012acab0801e08007c9011ea48048024864001e1e8028005608001fd01266480ca061c380050080453100183880a8080016108002dd02220900f4080010700eeb08012080aced000294806c1740fc00020199100030080b6470002b080360b27bc000608028bd001d78807802e6480064080007f503d60835408023ef00aed881860292d400080803b5f016114804608001b114c970803e33976c0016,
  0x800b1102ae00801841d3d000040806a69000738805a08000d308001e701c1ad00240804d510019ec8084080059900477c802aab0ab0003e080051101bd6c800489fdcc000c057e0400020800a850aea9080c40800f1709e35880ea090624003e4abcb8004208000610800089055245013e77bf880048032ac801a80c5e38001e02906400180c582c00020282f800168255f4002601cf700202081286b000cfc824e08005ad0233b08006d1d2ec00660a8e38001008006fb0b46a880020802a8b009754800a08001076baa80803008003a1040f208050082d78700008080460802d8900057c800c08002931bd53c805408014331b31d48018d5e94c008c632ac4002e2f14b000500803eff0003b080041c39f80050039c280004029ac000422249f400660804e79007cb080aa080990d00042482f2080003b08000bf0b24b900e6080013904eae480a608032c90005a08032,
  0x82156300053481ce080098f00bd60801e0800013080014b5d9bad000208007ed379d20801ea84eec0024051a84001e882d60002a09ed7d500001480225552b8001a05152c00044920e40062080e351000bd88030037e8800c6183d9c000609062cd0000108022031af4008c18678400040290dc0044994e7c003c0818d3d000794810208e962f000068811a3febac00e8093e251000024804e8a919800260b47b4001e087499900004080902dc020001cb48d180258080010d0f3048815208004e100536c809a5c56e00020432ca00046046644006828b63400de0800cb50a8638801607134c0024249b34003e08004ffcc062880ea2bb09400d20800773024ce0802805c1900006178a7c004e08002c510cd588006080010d080015101580500863eadd00144090404d000038819208007c306071c809a098e500218,
  0x801591000b24804209fd0c300000880900800455859d08803c08858000660816a1b000554808808038c90767dc83500ec68400220802975004bc080300800f250010e0803207d7bc002ad6e7580024080047f076120803c0801529001868802a08000e301381c802808027b30c5e2c819a08012b90b239081c6080de3b0004a480300800aed0432fc80060aa628003c0cc96000680d4090000c080f5b10000e8807223c2f4005201a4f0000c08043e702608880b40801c450018f0800205a364000a080422f04dda8803c01e1200032080026516f144801e984280005808001fd4d7b108024c795180054082b36f000060803203127400a607275000aa0db374001808abb0b00001c8012080232900a258800a080033515cbc4800ea71cb800420a63c40018ca2fd400600800419030d0481300803419034074824c08000f1080038f0348fd017a2a4f6800306e2938010e,
  0x81f477000134801e082e7b30007d8800a4cd9f4002a0805fd5000480803c080017b021648803608016090015fc810e01b180005a0803a790466ec800e088fd0005a080060d00842c805808037df0007bc803c0800edb002cc48332090e67100001081d23c56dc000e4f4350005a0800ddb002b9c800408001cd30504c809808000613fd36c8004080a2f700887480140802e85019204804c08009a9001a34801a0800509326068803c0800a6301a09080280f000000320808f83000c448016d36bf0005c05292800107e4a2800f83ae838001608037f306921c8284047a4c004201b3500034080015b024dc8801e08003f1040794809e127190007008023f9114cf0807808005512211c083a208000df36977480426d58e800020800565005c6c80720800bb7001df08040080095500657080662640e4001e08018d71cc1b8802c08000ef012f50803a0801faf0013a4803e08010030375408010080153d2025608002,
  0x240540062036418001e0801b41025ab4804008061c9017784802409951c003e080002f08000490593f9004008092cb00ac38802408001330406508054075438000e080316701555c80a00822fe50001748060080040f5b191c80140beac6d00000480a8080a7c900074c81fc0803341000b7c80681734c4005ada625803c60801df5000eec80d6080051503960080540e3f28002c5ce100000c080170f003d48802849ae98001208f0a67000024801a633f40001e0801b73000a548054080571300577480487ca0e40100080017b08003e501be7d002602cc80002e080276d099474802614cb78001c0e51a0006c08029ed00c3488048080036d0d39c880bc080022d0c82c080c00e8940001c080049308fce8803c080092b02e9b0801801dee0003808022e1002890822c08394670005b8806e08051c1039fd481b608006b9002a1080240853d730001a8804608001510401948020091c47900001480040802b3d07d4e48008,
  0x228a0c017208033fd008aa883ea09a68c002035179400063e83d8001e06b264003408016d32023bc806e0802cef001478807c664cb000d201b45c00268b0960002a1afb7c00248287b4006408004fd003354807a0801db3019aa8802408007e1114d0080240fb9a8003608c5fed00007480220800d3d009bb88044796580001e08852c004e080004308002d70d7f09002a080440b041884805808002bd007af4801a08023ef029510801c02c56800500808a8002a08003b3121d2480060385b800287529e8024e365d44037007e39c0080151b1c0036121300000c097058002408000e901586080160822b2b000444802a08009ad1045e0801a0802e2d01b40480c601a320000a080010168184c807202c688009808016eb0039b88022790f74004208005b3002a9080540802e97007db88038c3860800280800d790c58088006,
  0x3a61800d208002ab12fb5c80060800b11079a4880d20c0f6400780803e1d001b3480d21fe8e0036c112208008a39629c001c3a21a4002a08008a50063788012ba066c0054080041b003a1480420802ed306a608803c033ae000800b43e00150573b80000a835df400122afa680078080014b454fc880120800047038e8c8050080103f085bc4801c0875c4007808022f7002fc4801a4cc08800400829ca1000978803c0801327012b408048538d10003c0800b8d032118806208025730072ac806a08074b700e9a0805008008ad01460080f050626001020804ac300cc04818402fe2c00180840e4f000354801e08086a7001b7880120800d2b093dec80380d205c001619129800664c5d5c009208006f7002458800a0b42f4000218556000780801fd30632908052092a840026080009d08001511b3a01000a744564012608007793b47e0804a,
  0x8002690744f0807ac935a4002439e7dc00a61228680026080096b011c0c8096080a97f0001f0803c435a180006221b240016080007f080026b10a9a100180c7050007e080007108000f10bef1501a6cf0628027c0800277008d108040080ada10002108002080055d003d24800478f36c001a0806d2700053080460800a1f008ba48036080121f0029588018080029566ea48803008014b100afc8807a0834fc90000448016080b50f0067c880440835e0f0002c084380802185011230805822fce00008080024b0a50d080103a6d700042080074b4e6a74802a027c78002a33ee5c002c08003e51fe124815a035088006c0800c07006d2080300815c19002580802a0bfed40020022ea4003603c5800034aabd8800fc0800c5f01092080b40816ef1000138800808e8c8006603f16400120bb5f80072085e471000074800a0402c00060032a000050282ee0000c,
  0x815f6b00054080140800c610030b8806009f628014e08005fb035d6c81e80802665001c5480120800b032491b880700800dc901ccf880069b08a400720800ed50a57c8801226dc0c000805f5fc009a19ef900236204afc01920ff280001e0801565013ed48046428f8800de080185509bb8c801e08000bf080017f0a65c1000c0378d8001202a924003c08105190040d4802025bc2c002e0800a9713191080200863e21000170802a08105f500253c8046080006b08000e505049100a440493800b822c72800661d3a0c001a080071f08e46881b007e328001e13f9b400460809bcb0017d08038080e1bb000100804608010f100375c806011f87400080804ccd01b394807027393c003021a40403c022686c00c608014e70b94d8801e258294003ec44660002a081c8d900059c801808200e10000bc828008016cf02ac54804a0bb0e80016080080f0024fc8006,
  0x801b55146c4c802654708800a608003b309bf048158239a2c0346080135715e550809001fad000060801e1306633c80140800a13003d7c807c0807d4d00a23c804a08396310001f0801808006f77674a080580514500020272350000a047d0c007ace1bc8014a080093515b5cc801c0806aa301c0ec80020801511005f38814a47a49c00760813e31002748812c08000170800119134581008c08bfe8004e0803445002d1480720809257004558805e0863bb100014483ea574f6800180800283d366f880540805705000a808050086a2000480801a17038950807008194db001e9080060bf6dc00540818c2300027c800206e5d8010e082e4b100005c80420802fdd03dbf881300e4eb800f62b20b4005a08050450094988002211e7400460d12c80008097928002a0800bfb12da0c80480800e951870248042080017b030110809a39072c000e0809bb7001840804c081832f001a5880b4,
  0x5302fc000a31b03000741ad598003c0802029000d90800c0802861002828801e080002f0a7ecc803a045528002c08003d16a14708006290a64001008003a112a40480360df488030207f61c0232080433901509080800806737002ed08282435d6400cc02785c000a080011508ef20803603d56c001a01c100003a572b74001208965bd000078800c0802527003ab080020800ed10015ec801c081790f000a4480382fdd3c000c080ee8100017c80160a2360001e080a2d7004e3c804e100001108000976e0029000c142050003808006d901ba00816c080009d08008dd01c1b90150080637f004ff882d2080050900556480120800925480f40807e1993fc00960676a8001008001c9021d68803e080092f002f548060a353ec006a0804c67021948800608f64c000cab12e4006208001d3044980803a081399700200481560a46a000200811d3500206080101d9a00007e,
  0x8000b5080017f08beb100420a94fc001e055c30001602364c0012023dc000324b71d40016056070001a081f58900039480ac08007c3018eac8012080024131800080fc0d900801801040e802f45236e00138131bb0026408006a31b1ba8804a080b3cb008ddc8028d32a14000e086c4270001e8801002c418002c08004cd0525708042052c64002407c55c006c14fbac003c05ae8400060dd758000c466a90002a08010fd0035bc807608004cf023550802c0813d1d0008788010080034700e448801208023e3000eac803c3f920400aa0bd5f8000a081d20f00195c802c04bc3400304a432c0036033470000a0801e2f012d8c81b622707003d408016e50b0fa882929854f40050080108700b50480221d3820000e0875e7d00005c8004080017508001cf01c77d004808054eb0072548032069b08000408005b3261300800e,
  0x8001c1024564845208000a308001df01a8a1002205142c000c0802429000dd48026080d2c70023688024080303b02f63080101fe690000e08008f948d634803608009a90056d88004080011b08001fd049e010026087c62500008c80180a1584004c0c36cc016a080043f1f38e880b2080013311010c811c047164005a08008f510d798800a085be8f00027c80b408e6077000054803001f434008ca93e8c002e0801381235cc88002081b8c000c0296d4001604f1d000240804e85000528806e083acfd0000dc803c08004a90085fc800c0eb78c016e08007550eeee0805a087ad2500002c80462b54e000360e678400b4080040903038481380807a9f00428483980800f4f3c6e8480c60320e001140808f230002d8800a5dfb64005c08009ef0056cc8016081843f00084080244a8e4800d8729258001a080398b02617480960800bfb00bc98800a08a661900003c804824798c003208003b908005f30067610048,
  0x8184dc004020f85c001808761e3000144803e0811bc90000d0801e1bcb6c003a0832e00014089850900005880100327d800660c9c0c026a583c38038a109b0c001a08001916d9b10800c3ecea800120804ec100cdb480640802777000c6c807208013df00193880900b0238001407d54000e80393f001700817acd0024508036019d2c002a081452b0000b08024588518001c0277b0007a72363400a20800aab033cf8804801f8080012082d79f00056c8010083f365000174800c0849c1f00003c803208463d50004d8803408000df01182080140802063002ac8802a08004250544f480b808023f306ab3c8020080099b00baf4800a080a56d00c4e08036082b14b0009fc8206080b413007618801e09c2c6b00001c8070080008b08001bb021b1d005a64315800920802c0f0006a480b4027e0c0096041960003ca776280054083e6dd000100804608003ad0079ec8018,
  0x1bdd340048080028304b39c805a01f698006208006072e9c1c800a080009701ffe0802c080096b1794c880c4195f00002c0805d6d0057e88006666df40022218d180078069ee8004a071ef400ba08005b3006e2082ee08006650040b4803a0801b7f1eb730800c0668b8003c080031315ac808090042960003c080658d00b26880060800251037f2c8140080009709718480ba0827a80220080089f0c2b6880420a0a6400020800e7d307a20801e083428500005c808808009f72664b480241e588c003008001eb042ec48098701dbc004012ee44003e184c0000ac080146b047688818c085e4bd000030813a0255a4004e1713800036138e9c01de08054f700a12880b0080d3430002c88028080199913aaa8807e0800d0f184734800e0296b00016020d3c000e0804cf100216880640800c9108b98081b217174c00b40843b73000094807e0802b6d071d58801e,
  0x252cc0068be790c00060a5d60007008022090ba18080c60ff45c0050082b71d000c14800c26503400300280e400360871d430001108042080c6a100112c8010080004308007d3050ebd004a0818b4d0017c8802a08007db09e9e4802a308f30002408004810136d8800a0800ddb00df8c802c080047f0202e480121d2108001e01ce440040080199711dd44800612255000bc080771d00024881e008481450002688084181a5002ca5abd7c0012080092b132b4880ac1006e00074085eead00002880d219427c00b4790e6400160820800066080e1cb0002f480b408bc6b3000024801210fc68002a08004b101116c800808002950a4d1480a80803ae106a07c800408026ad00e2bc80360800265053a00805609c5e2700001c802e08009490f66a8802a0800161012ccc801a147b500034056fb8001e0a530c00669eb500000c08000a708000c1034d59006008020770010688096,
  0x35308003a08153d1000c54800899389c00041506b40056081fe8b000140800a08007cd020724804a337828025608020510c9bac807453bacc00160803d3301a0b88018080016f08001990b2d89000608000ad0281f480081ce8d400060800685075e0080600800ae501e14080341484e8002408000179e943081ce08098fb00a7948068080a2290021ec805a0801d890174b0824008000b502003080fc08002391691c88046080085f0207cc800c087384f00006c8062097444b000010800a02391c0012081c613000168802a0803d1b00054c802008018d900163c802e08001cd14b7e880140e7040002a1a4e44004e03967000ae08000e909d00c80467312f801d60800a1f00eda4805a081725b0000e880240803607006f40801c209a48002408005f3004d40801808004ff003330805608020ff08d25481ae08036f70299e88312080108523ad5c803e1896c80070080d51f00031880300199f80056032bac00a0,
  0xaca1f0004208000e5080015b037a65005ca8c1b40052080002b053f10803008044db032df08002311434003c04a9e4001002eeb4006e044b8801060919bc012008037d503a23c80b60800a7500f880804208005811cd7dc80243326d4003008004630efa6484740356a4000c080280300b45c8028208d7c004a080fb4700161080042a331800260a04cbf000014801e082850d0000a0805e06cf54007e080095980da68803002f478003c0df4700024080a585000b8880180800d1300f378803c0683a0000236bd5c000abf47f8008601a5b4007e0817627000140806408005ad004308806808004b12e87a880640800ef902406080540802d3b0021a8807a080305505dfac81a208000e918f000857808022310012d0800c0800709006b08800c080118d00626080060850c47000044802e08c2f95000018802657829c00be0800aed03e550802408029e90048488006080052746b9248032,
  0x36b0740064162c3c001808001af080024b0155dd007e089a7800064eabcc009608040eb04f200806208078590002d4801008003ad0b60c4804808011690be3d480200870de700004c80160802185062ee080ec086678005408097c30002608054067fb80048022cb8002235462401260800065080009d5c2ea9007e72fc840290081b60b00015483e20836f25000108808a080031d4dddbc800201c820001008000ef04b3c0800e04542400423fec6000161b036c004e08002d77f88e8805aae9624004e080041b00b2f880380b6bd670000088006080077900616c8018080586f0003dc8004045d5c00200801edd0b1904802a08003f50d3dc0802e080b82d00114c80500800ffd00b92c800c093d9e7000014804e08033830025f080cc080642100b7f8818608435cd00022c82ec0bfd24007208277e1000db080ce080427d02b2dc809408003f504e5f4804a080074b81e938801c99dc2000144601680004,
  0x63eac002603cbf801243ead50006205654c021408016cf002c4c80020e7880001c08068630026e8802a06117c002408002ef0cea3c802cd19ddc0024080083fb1e56c805208004550979c8803267dd74001c06c66c000e0802921060f10803a0800251012f84801223f8c800d40b2ed0001c080010f08003d10485b90006461b8c00ae11d750001e0357cc0098080f937002a448016083ef650000488080080044910691881381c0ac802b80810073000ce882fa0816c4300033480e407ef5c006a0800cb5005538801808006bb003fa8802a080280701433480120800593011fa080180800dcd0aa8b0802608000f1080015b105645002a0801c130d7770801c03c618001e08001f304518c804eb51dc00014250e5800ca0805bc90047f48030080160f014cdc800e5f87480070080011508001750c7e19006c080283d03aad0800c080127102ec38806c03c3600012080012501a43c8008,
  0x81fd6900092c804e8317100040086c46d0000308024080486b009df88098072008003c0240a0019c08827801b801b39800120852dbd0002d4801c3242f4001e0818143001c2080620b95e3d000004800a08163c70001f8807a4c949c00405698bc0044022c2400349256ec00ec080095f005b0481060802e03005880830e137b040036081c175001808800a02b11c002c0800bcb037fac80100802db500222c801805865c001a0800cf7006868801809bd8cb00000880a80800e95001bf8800c0958c57000010804c0244f80074080189b005c5080e2080013d019e9c80f008009f537e90c81ec0f2de4002407e2f4000e08015050e6b3080060efaa4005414a374006614c570005e57381c004a080c4cf0005c08394080032b00ac3880183c0738001a045c94005a832300001008028750028e080440814add00023880c41177500066,
  0x7ffa4004808010a509a4ac801239700800e6082f69b00004c81780b88cc003608096fb0025e08036b539a4006c4859f40018080230900f684815e0fe7b001c0160650000808000ef01a3608012080041900bbcc80280803f3b024c3c801a043ad8001c02424000c801a47000420800cf1001dd480400804a5d002964816e0801d3503d6508038080014b0151a0804c08001a300bdd8804a12286c009408901270000e4802008007c352a254802e68d3f0003e080fed7000ed481020875e6500005082da1c62cc001e08000970c120080540768d8002610000651a0adc8010080b5690071648006080dda1000420800e08030fb022a2c8046585b280050085872900006880840800d81051770808a08009ad00214c8048080067f003d04826e5384d00084afdaa80026099cbc003c08f984001c080011501b3b480960800665037320800c08038530028f880380802a9d0017788036,
  0x8015b50028ac802e71e4400008049a30000a080210d09e10c800e152f80006608021c1036df4803aafecc0008008001a332d5c0805a08001bb080029304ef35001208017770018b8804808003472c24c880a208062fb0006c482620800aab0072f0815e669394026a081186100014080c00832191000340800a0e8a64001206cc78008008019a3005d0880cc01c4f00070080037374f9d08054080377f005448802a080264b0388ec80120801ad704c9b080025880a4000a082e285000348804808000e904b288801a080e257000914800c08532790001cc804ea260e000ac6648d8019214900400a8080155f004d94804a08000e905e30080ee0378b4010a080298f0033b08192080028315287c81380803f0d002efc8192580bb8006008008333833a88018080150b006d28801004201800120802ce1007e24802407c764003008016c30019a48014080ff0d00037480164fa92800320807a650025f48004,
  0x800c1107edb0801e080a60d001824805a08005db04ce008098a45d90003a3d21740014080a6f10017d480042a621c006e091892b0000108064b3809800140e4aa0001c08000b30ed9788012080050b31c2fc8096083225700016880120800bc300138c805402b9d4018c0804fa900270c801808000df014034801ead0298004e080017f14ac6c808c0805cc90006a48022dbd9b0009e9e49c4001c19376401223b3738008408022e5000970806a32d294003c084c139000084804a080cbc3007c3080280800fa10cdf2080142bcdd800244a7fd000a0195ab000aa568bbc01800825e7300007c8070080075101137c80380804a87011ef480280806475003264800e08001b1089d2080400847c0500006080322552140034021bc4005408033790110ac8474080bd5f000174810e08d0a6500001880380a9fd80016080011b00fc0c803008009855db0c48066080003d3100e08002,
  0x8174d1000c28804c05b8f000020ba0f400a2025f780066076ef40040080572300359480b46fbe5c004807506c022e0802ccb00b208800e249b8c002e081cf15000150806038bdd0000806d0a0004684aefc00260800cbb15a38880120800a490026cc8036c9926800640800d1f024c30800c08a5a4f0000188036200a9c00321a09380318caae180156080023b04087c82b85f21e40022023ec800200804c6100b12880188fb5c800280800bb9008a1880660da82c000e0800295008ff08046080077382dc94800608000e308004cf0187690032080002b08000f13d41a50018043b44003abe2bd0005a08003f102dbac8032081280b000128805203114c003c080715f00429c8006080018d78ba9080140d590800280800eb90014288002566eb40028391a0400060808f6900229880380b6248000a06656400d80854c2500003c805a,
  0x57d14001e080058f02587880120806fcd00a7c4802408078a100f7ec8024040bb4000e08013d9003a58807609012c00f0407c4c0006080ef45000510801a08001b10356cc825c0800fe90091d48014067cc4006a080061111a7f8805a10758c002c080185526ed0c80100d626c00363c4c5000e008010c90639d0801c022a88001802bab8007413d300001c31f5a8005608078dd009fbc80906e0aec0046080021d190830805420b0080032023d7402100d145c012c080061fb7758c80361c0a8000ee0445a40012080143b02328080180800c9d0287108030020610003c0802b7b0247c880060225e4001e3d6b300006cc1fa4000807148c00be5ce4e800aa080a5d3004dfc80c60438c8035a0800e71038e94804009030c002a0800449023070801ed2bfdc000e0af902900000880105041980008,
  0x80d43b003828803808062ad01d5e880f00b4f58013e100006d7f3ed48100088c26d000084801801f31400380800ab511f284804c080827b0032f4801204aca0001202edc400140829983000064809029e89402a4080094d0784748162112a2801bc0948f000140459b8000cce63f000225d69b4002c0804253001174800c0780dc001e178040001604733400b0080021d04da6480523f2730017a43b8dc008609b9ed100001080be0817e5700078c800202a2f0000401fc68001408f1a8300002080040801f4906f378809e052b34003c0802eb703cf64801c0828459000114802a08078790039a880020c2b4a1000004802a080065304cfc0809c8893e8006c66d630008202ba94001a01aa3800780803143000c68806096c8c80046031fec005c0a57fc03fc08028d500070480a8080013711137c801208007eb00ccf88052,
  0x8724c00080805f110027f480340811cf500135c80bc01fe7c034601dd30005c089c0af00008880160800ec300db3c803801adc4006c084c661000164809a080085f003c9080b008000a726fc90804c0800b99022338802c08000b30800509025161003608066890035e48012080493d00163080580801dc5001560805a0800529023ebc805c080554f0067ac80660838d8f0002688088080095940a56880180802c2f015bb881e608013ff0031bc80ba08011810143b8801a0800241016d3c80180823e270007fc80060802cb3007558800a0800eb1006c8480480f1bfc0032087e71f0000d0801e080055d00b7dc80060800c2f062d98806009cec53000008812c092a700054475618004c0819d29000db080243a4058000257355c00060801bc5029d0880b408009050069d08090080006508000a3026b71003008003d14bb59083e20800059701e2c80801207f4000a4553e8004e080da510043bc805c73c75c0024074ccc0006080215f000e308004,
  0x6b8d40078081116d00054c82220823f590007088080024578002e1c7b5c0080061e8c003a8674c80068a08f3800040b2590000279cb74006c350c5400669a1fc80016090eaed000024812c0800083089eec80a874c82c01e2080072700be70800a0802fe709c5ac803e090654f000040802208005a700633c80020a2b98005a0800f290dea1c808208002090a6a40806e0802275076fac801215fac000400808fb7003240824e08004450056bc804808119a500298c829a0800af3002260804694f7dc001208001df06b610802c3b4628004208008db002a748024084648f0001b480181f6cfc0016080025700bc70800826ed200028080010f013590807e10000256c2d5480180800d1f17a06c807ed594f800c6080605f00969c81e8d95b0c001208002b303a2988010080006d0655f88062085f6990000ec80240800d3f0015ec80be08013452eb00080b60802033037ba48004,
  0x26900400060800239013458802a08020ed045aec805c0808d0d00253480840807f33011a2c801046808400b6085dd2b000038801e08005951510c4804e08000b308000df067571003408001013b6da880bc01ef5000a00802d490112b08102c7cd040414080064d00518480de2bdc58003608029f30151a4801a0800e272d080880220a80d9f00000c8002080085d05b360800c32f098000a076794001a4cce40005a01cb14007008106310013ec812e0815c7d000350800c09be78003c080004fd2b0c080100800751019aa0806e08002e705d7b480184d27e400c6081c7b10001e8807e086785300013c80220800a81014088812208a21b700001c80100ae324000c0670d4007a08000711cce2880660800515003e74812c08001f700f7648184060f9c007a082dc55000068808a08005ad477a3c8042080025709242080160f2b5c003608006cd0027a8805a033abc001e080105120eff8804e0835ebd0000fc8048,
  0x803ae1027700804e089ecc00363853b800301b6218003a080cd5b000384827e0394e800782148f800226f4644008a081fba10001e0801408023450b9fc8806c0802b3d001be080360c71d4008808000c504c4f482de32f0180150080051500e078800674080400301a26dc00106b31840090080f0cb0004bc80140830bc0016136218001e080137b01d9dc80360cb0a000200805347016b20803008007db00cc408022080ed11000414809c080e90f00063c800e9ddf980012080051b06f89c8064a129440066080033509f090803c08118bb0005e880f208005ab3e8184803a01d4600098026cb0000a080b0cb0062c485f6080493700929081080805d13024aa0801c077d78000208005c900628c80060800e3501d7b8802a09a084002e080011b080024100c7f9000608004c1004134801809d43eb00000c803c080a22f00555c803808001f31a83c4801818500c0040,
  0x8016cf17d8dc801e081edbd0001b0804208006b981816c800c153e340012d0659000c24be7ac00a0080570b0002ac80626e83b802882a4b880004080175d004d7080120802195149ed4807825cd94008c08001a5080056500ee0d00be364638012206cf5c02e8080e1310002cc801858234c0006191228000601dca400820803f5f04a628808a08302890000fc8036028e78000c08001eb080051500a77100240801bf71ea488800e0b75a4004c080a0610052bc800208001d300cd108016064bb400540af2b4001404ec04002e087a93f000138803c394560008c192e48002e08005ab03ee2c801805f934004a08006a1002ca8804c097bf0016e080013703aaac802a08001a3bd1fe0808a136d34018602f9400266624a64000401d9c4001803e78400200800abd006fc4808a0800581262fb8800a0a6b1c900000c800608210a100013880a4,
  0x1e44c006408002bd4eaee4800808025d9002714800c0803761006b44802a1268b0004e080078b07b6ec80c6080046301be788052090042700003c804a0816ed70000d0819e03df6400d6080215f020ef880b62c3284004c0801393283944809e0a33d8006a0802afb0ab29481147fe93c0390080f74f002fdc801a28f948001e08b39a1000074801608005ad003570800e39016c000a083ffa1000060806201e6ac007810673c002e080006508000c7098311005008003a109b810811e0804577005d548062508b5000300819acf000550808a55564c0082343878001a0801471001894804c080038f1a37548122080027701f3d8833c08110c300089080de080008308d89c8034060bac00b008033c1001364807e0806c8f002ef0800a080050b04f23c80304271340050080606b000c2c8010135e7c00484e54e400660800e2775eca08020179660000a1477140026080022da38a00800a,
  0x80062301444c840e388f18000a11280c00722e884000300800dcd79a5e08014093ef790000288004037470004a08020b1004fdc8052736e780086082c63500013c805a025df800100800e2101a5688030080042767e1688006159cfc00266d13e000660808a2300ebcc801c0800115018d8c80300fbd24004e0800335679c208122412f3c0126080086919e110803478c4c801ca032354004608006230ee3088006dbcc24004808000c50b3f4c800c0811fff0001ec802001f9e400184bde14001e01fd78005e080628300144c80b00427b402d60507a00094029148003208041bf00338c8070080224f056b8c8006022128005c023b10000a0800985009c848030080033719b23483e008018b9015f74806422a304005a48c6c000b4080be9f0017b880060801a4d016e2480020800239340be8800a08017ff23724c802c04fa840024,
  0x140a9c003208001250b3000805a053b3c000c0800233100b94802208002c59d58108026081125500070c801e081e8650005a88024080159b081820800603a594008808008bf0025bc801220316000380834b7100053080cc019cb800400490680084021a50032a9f9b040086207d70003408000470edaf883540800af17cb360806608011e700225c802c5cae6c00545991dc000c16caa4001e0801aad003c4080102e0fe0004e081624008c08008050a426c802a080041b018218803c02b8e0003057a3c00006080115f0011248010087466f00003c801830bf94001a081213f000b90801c08acae3000018806e08024cd052c0c80220e7a380048cb63b8000e0805213002f0c802404fdcc002408000a7080026b01cafd0058080844002c0802cad003e54802a1e8a4000600800de702be808048073a90013c01b438021eb6374400b4,
  0x8004d5003abc80c608000e3080010f09f601008c03365800340804bcb000480809c05e368001408000650ea160805208526c900012c801808010c924a4c480060800cbb673a40801408e0a8012a08043f900b82c801a080136d041fb0801208b4f6b00005c807606b58000140811b310027888040bc9598013a070354020a080118d0c8ff0800c0803857007778801c0802c350681008044020578039a8fcab40140080038f03832480365bb1180030080e9a1000a188010ac9cc8000c080006d4833c08002080527300220c80940801357003b4c8030080015100e5148002081efe50005f08076081bd0100027c80060801a51000b888008298838000c08048cd028130800aa7bb3c001808006f156e74c801e430b30005605eea4004c0800dfd10a0f48084069b9400bc95b30c020206142800d808008695fce688282abc3fc005c0bdadc004c7ae82400260803275001898800a,
  0xd5fb78001210de6c001e0512a8006a40287c004a0800fa360d5e0800a01d8a4001a08000e50173d8800408013af0129f08020080010d035b30802408000a72ebe18812408016db0015c08146080002908002771e730d013808003b302146c80645015f4003008017cb002fdc8032d1cfd800d208086c500f8a4804c1ee0f400140f82f40114071944003a090cd8002c306f2000a608000efb1258c81ee84dce800580801f0d001ba880260a636c0042118648000a082d3d700006c803008137990004d480480802e850094748038186604004608005cb0800859002f5900de0800665272afc8078683fc4028208053630002e881d613855c000608000c18b0b508058080239503456080020af30c00a20801d9502d308803c23bfa0004208016971ac2cc80700d36bc000815c0c4000c08087850073b4801208011e703721080ac08051a10056b8802c0804531004000803a,
  0x8003b90069988046080018d00dd348096028f2000420eeaac00180800595089c64801e08040bd004ad080120881b3f000024801a20bb58000412657000060932e5100002480240328bc000e0bb420002a387d7c00460800029651300c0900800c41015ba080420802e7f002e2c803608001c903fff080062a30b4000808019c700089c80e28337f00030080337300045080b4082387b0004688066080132d0219cc80540802b31000ccc80183307bc00122dbb80008c0803ed704b898804608000bf08002570e5ca5002608005cb13e1908016055e2400080804483000fc48016080474d009ee880440537e0002a080384b042914800a080001d080006727355900301c58e8007e0800a49003a74810e01e6c002ae0807d1b001cac816c0a44cc012c08004276c527481140808735001af4801408031ed001c348036170df8001e55bb9c007801d8ac00100800455b4837c804808001cd049cd4807a,
  0x53f120002e08012371df8bc806822e26c013e0802605075458817877e1280098080d6c30002f8802a0842a070001ac813e09e098012a0f3384006008004076687b4808a080cfb5000120801208032e900065481e808005a733554c801e55e770000c0e7ce8000a080075701bd1480543a9524004a273c58001008039790320588056040a9c009608086a5001c708034322ed80030226de80080098618028209ecb400be157cc8000e08600910000448004053e5c0018080023b00f5f480200801f91050b9c802208087cb00021080ae0800295138f9c8002093af0000a276b1c0006381f30004e10d634009230fa9001b40800e4b03d6f88014c01de000180823ec300029080220800fa7526344801a041278016c08016cf1538a080060804eb300519c8038080434f00c9a4804e08006491337f8802a0802543016bd4828e083558d00005881e0,
  0x800ab500434480aa0285a000540a3288001c080001718348080480800f59004e308014042e3800400822c61000108828e080037770293c81980811cff00030c8336284130008408010f1004428801a080d2e3000e7480900804db301af24800608196ab0000c880300801afb000bd8802a0800257012c14800a080001d0d12e0807a0801d9908df8c801c0802417008dcc800e02bfd800780a10e2f000008801806db080028088728003202b924002a030a70007808003a90d430080480a23d000d0080c5fb00069081b69d080c0092080275f026b4080760804e1701146c8026080076d02aa58835e081e2c9000c0c800cb3b32c0014080094900901c805a2a6208008208000e302a57c803c08006b902402480e6080f551003ef0802e3a4ae4006e366fc800480801e130060c8801c0e9430000c0801079003ee88044080028308002a502ae910018080042756fd40806408025ab005358804429c6900048,
  0x32a10c004c0801b65005244c0540500c400600db27c016a062d8000520801ab10ad064809208005cf0422988016126e1c003e205ff000540f91480018080016f06df7880340800a9300ca508072124b54001813e5dc002408ed52700006c80381176c4003687d8c8001e0802d89007354802a0bf428004e08001f7080024b072a65000603362000b8883950001a080014b4e8714801e86828000541681580016627ec400140800095021f5c808a0c1cd0013038b83001aab29854023004489c00360612500006086047f00002c804c09daac00122869380122080038b009bcc811408006fd0b097480400c08ac00080490ac00c60a3d20006008001bb0a7f20805855af7000322013bc001003f834003c1ef78c003e316348000409d9500068bc0ce00016,
  0x5fdedc00360880399000090802c0801de100b678802a1fd804004e0800b1100582881cc0ca23000d408058d50008f88144b9ada000e2081d87300057c814435745c0038ba3d3400305e0cfc002e763c08008c27a49000a661caf4004a188ef0004c2baaa800ba080227f007134800e080292100161880180529d80090080094900c128812a0385a4000c080010700f2f482e20d12680084178ec0003208435a90000bc800c1be05c004251fa4000d008058df002fa0802a080029300873c803e08015410029f0802403dfd801a40e5dc000600800cf7042980804e0829e130009a48016873588003208045ef010d5c80b8080c3cb00270c800e08009fd00d8c8802e0802669000ef4805a093588001808956800620800dd302b69c8022080011b031680802c0804a810006588028080055d00cf48809c089a6001aa080dca900344482fc,
  0x801efd01031c808208008230053108026080056500e32c80100669fc00d412b3440036084e2ef00011080d61a9db40362042ee0016807a870000a035a6c0012077118001401abf0004c1000011d1a10880140a8f100088685aa000440321f8004808000250800071b18049022e020e0c005a08007eb00ddd88030080080f0a9a38801c080e03500066080147b2ae80010076578001e450a440030085890700014480ba58861800b40800925001ce0802a0800223080062b00f7bd0014031cf400ee219a98006e3fd96c004608001fd080098f007861002a080028d01136480d2364f9800da0891bc50000ec83940807d45012f9c80181bc6cc001ab33e58005805d3d800600801e2b021588802c12346000be08a66c01b60801b6b03865880020809fdf009004801208015c501667080180715a000040804a0f01267880388958f80046,
  0x800371012a608280089fd9300006080aa0806d2b00ea7c803a1b6a98002c1c394000a81f2830012a59ed7c0194328aec0010080350901811480180800db70021548060080002f08000fb2812d500500801c4b00169480f40802f11084dbc80421febb800140800611496e708022d920fc00ae0880455000030800236220c00280801f91053b748044080033b1dbb4c8138b0bd1401ea0784b000e6080110b018e0c801208000ef0800119284e01002e15cb64001408021950c8864804608077d50012308038203780001c080015b0ff2b8806613f9d4003e0ad500007807325001d8160aa0002c080975d0001e880061b098c0028c4fd7c00608a3aa400b4a129bc0020083659500019480ac080036d4eac2c806820ec9400540cfd0400285d5d6c009c46fee400020b6dc8024412f2a0006208020c50051c48022053a780002,
  0x6eb39c006647b02803484c1b58003008f318000464d790000604509c003614b308006817ead8006408001a5041c40802a08004818b7004800c138b640030b6a95400080403b400540801db30012bc801e0800be102bd00804e0c8f3c002808007f700aa6480260d12a8006408004274cf500802481f43800180801b2f003a0880ba8729dc00380804e8b02326c8486195bf8004c080044505d9008086125dd4016208069e5000790803a080197903bde480840533940030066abc004a0802ba500e540803a074de40012084711f0004388030090738000c0800f430017708014081d857000848807c08030230161108060080224b09b190805a2d0fb400962773b0000c04d748000208203770000c4800a8d6240000808332290006d080280802c87015960806e0296b40048080223100103c801c180000d13f65c806e,
  0x13dfc4026c0be9dc00400cf1bc009288caf0000402e7b8007a08942c007008145b70000cc80080cf92c000cc2b34c000c05de54002217fc700032029e7c0006080038f17af808024080613900269880160801159009bc4801a08b7d800520415140044ca886c00220806073017298801e03621c008408010910af7f48348085b5402ac4dd39c002a080c3170019c8800275433400101333a4001408005bf1c2ebc802a0493b8000c08017f300143080240802dd30729888004d36c20001e01b03c000639f40800320be03c50000048036081dd5b0003688010080325902680880b0640bf801d20800107080023b0bedad0020081cabd000404807e26f2a80006a43e840010757d94006c08067bd00a194802c077aa400580800da30013ec804a380a5800180fd8e8024a08023d50bb4c48038,
  0x513f10031e038e84001e45bdf800221a772c0110081c805000124808809621c0018080df55001a4c801e08022db00346880240800e270690f0802a0800107ad38d4807409427400ba080080f0059c0807808001150358308004036cd8007219e6e400120802fed000b40800808001d3175af0800c0319e8000a08078dd001d4c800c0801df50012cc80120800649002418801e08a0c730000b4803610656000b4148848002c0800e1700436082980800f0b0012f081160802527002bfc82380801c13090e4c8048080061102f79c81800800e8f40146c800e04b008002850e728003208024d90f82fc816c0804bf10056dc800208023e303ee78803c08111710002e080280800923003c90801808017a50074a08002258064003408a3b400660801505001848803808002bd8d9a28801c754380002c0831a9900054880240212e0000a2ec89c00ce0801a2d02ad1080d06e1c900462,
  0x1bf51c001201a98800a2085a3830000b480020df220005a10f22c0016080153d00c48080800512800034024528001254e16c001208007cdbad0b08050080004912abb0805a08011470f4de4805408079930005848030406354002ec875e800b60a18c4005e08003590a4d90801a1d171c05265fdff0003274cf540024600fc400420802d070067c0812026060000100300600014080683f008e8880120ab94c00240b1fdc0006af484000a8080632f0032b08034080098f2546e88120729018001230b13c00140965541000014803c06647c0066398378001608063c10022bc802402376c00120804b430044a0801a0808105001ef4804608001b1077ee080060801d090fa08c802006a3fc009c0ca142b000004805245e2c800080804cf30007e88070080005909e0e880480800a8506397880421ff7f402d2,
  0x54a50005a08011d100a74c80560801051017030812c4d25f803060817b850008e48174080052700d7e480228e2cc0005426ce98002608003f500431c803a0800c2f0055f880560319e40082162b8800300bebd8006e3dd654007e2257d0004013b5d0001409138800341010a0005409c73800900f0be8002a1295dc0068080166f0b51a480ac0803df3046cbc803040eb1c001a08008f9001c58800a053754010885d4cc015008001df07d1848026020d3800340809103000630800608004550d6164808020960c00700800c0701764c83180218ac008008003df004e3480180802fdb0010c4803008011a711b40c807e08002831050e880240e2960004e08000a302ae5c800c368a2c01c001d5140002078f58004c860010000e080404500808c805a928a80001e081133900155c806c080003b0453a480d0,
  0xf47f4000808036e900112c80d6462b28000252b5a4000a01bd2000180800b5d03a1d080ae080a0d9003fe48048082089700008480240800d8b0025bc805a1b9c480032a0e4fc00280800e9b6f372c805c087c3c300002c8246080033b08006d3009a71047802dde0001e0e2764001a080092b16d8908010080009708000b3021b110002080063d1c49d4801c0803bb90015548012084a3d100003080187cf98000200800b03787640802408092990057f88030080023904994880240553f0009a11301c00680808b93003874801c23c4cc007202ebf0006c08000490316f88026080279d02de9c801e08002dd1409b0800408053db002748812240074400120800f7f00b6208024080050313efb88070040218001e0232bc002c15420400d609f1a1300001880b6120e6c00fa08000890e053880180820d710001f880d20a03a4003602c6e800020aee5c002a0800be93242008028,
  0x81b2710003cc801e0801e17142140809c080181300ecb88020641e88001e0883065000164803a029388003c0e98e0007a05a4f401720807b170006d882ee2f093400260800617b275a0803c08108a7000118800c1895b001d412d3880280a94e08003c08003f51322708008083efe3000220801608013df0012fc804a080067f002320800a01d004003c08010510036b48006d741c8000c08000b5075630803008028db0258f08036080118100cbdc800e08000890822c8806004ec68006008001c10088b8807c0800b650902d0806208005a711c33c801608003c719aee08014021f3800061810dc0018087e90b00001c802e0c1020038c1c87b801c808002590087f8816e0808f2300c38c804608045110154508036080903700705c802408369d100021c800e072c800108342890009a040854001e08007e11a46008008201c50003039ee90007c06d9f80012,
  0x8020c502f368801019dc28002c099bd57000020806a08005b3142134805a080016f00d9f88026130e14000c08011a1004f4c803c42755c0034081f2dd0000fc80d20e7690007a0be51ab0000048046080009d4048b081d008004ff004a30846208005c90103c480c611168000042e9c6800140ec230002e080312d05ba34805c8273140016084b283000030801a08111e50026a480360800ddb0076908010988cb0000208012cd00715c800a080176300ade8800c084672700006080143e29b8004208002f90056bc8036183268003cb4e810000a2fb0ec012c08268ed000174801a15fa1000b80800061080008908dd81000c08036cd072a08802608070390039ac801e1c77e0004c08012d1139b788036278d6c00300800c8300d584801e0811e730003c0802a1c8d2c0002080009d08000c50ca9a9007e6c8054000a08028d50046c8805c08048e5000fe0803a0823d95000a14800808118c7004d548010,
  0xd7ed8005e0800c896e33dc80120808ebd0014e880780800935003888803e957f94004c10188c009008028df0c8184803c08625c00420bc0e804dc081059d0006d08024080130d016c888058a53528002c0801c45000d408138080384b00fe9080400800dbd007590800e0a3ff40012069f50002801b6c0006607e5dc000208004cd181fd0809a080597b0005ac80020815b47000a28801c03eb800042084fba30001bc80080785ec00580834b310004ec800c08140d1000e64803008034c901494c800c27b48400c6041be000140803995001c48805a080102b011c74801808004a902897c802881c72c00184c4c64005a0905a000560801ec702f4c480180801639030d6c8066080024b2595b883a008004551e4008800c08000590794a0802c08015b50116a880600805a13000cf88058090118f0000188020080010f01515880941cf290001a080103d08ee5c80b4087e85900001c801e,
  0x8449bf00027480400ed834000c08721c00902385cc000608000ad077ad880680809ac3000cc8801008000354b3228801404e2f000520800b651e6ce480300fb34c004a0800f59017998800683e3ac001e2000007100000b3862110046080009702259c802c08002ab0596a481982651fc01ba080099b002c28801e080113900e8a4809c08179f5000dd4802a3f8ac003f20805d47004e2c800c080189b001e5c804208006fd0c2740807007a2e0001ec67c740026080375d0010188048080c4bb0064a8801608131a10002dc801408001a3080028700a31d005a05c5c000b40ce34800460801bbf15d6bc800e0829f990008b0807029adb0000eaa38b4000a04c3e000fe080ffa70004b480063b64980042d0125400a808006ad03058c80c0146aa4003a0803f670042f0809208007370102bc802e02f6700008081bec3001ac0804c04d0e8000808002a102b6b880949ba4b00014,
  0x82b50100005480180800137040a04802a07e18000142d4e98004026f058002604d35c00060842977000080804604fdc400140800ae50026bc8042080a3e50016888010080588d015b588012986e740068081071500091c8010158acc00aa080118d000ec08078073cf0003c0857793000038805a08404e900019480dc08010bb00410481a60801ca300406082980804b6d002190804210000297d68ec803c0854b3f00012c805a08001df080059501914100980866e050000708006b1087400660800029508228803c0821f0d0008c0803c0800d8501826880ca062d9c00020800463033890800611ddfc002202cb200026118e0400160801e01003288810a0801eef09c70c80520405f000489206a0001a0229ac001292f048003408001eb01c3e0802c0808f4b00aa6880720802c77053b34811a082665900073081260ab9ec003a0818c49000d50800c1000013bbf518806e08000ad5ebb0c8078,
  0x81f2130006a4801c0802afb0014c4801e03aec0007808012730dadf080060197f4007210b7e0003208054c0006770c500012080016708aaf4803a1baa580162080035b3e3e8c80803835ac006c08065ff00094c80f4080394100668480c84002ec0438134bfc001c080010108001a304e18d004e08010fd007080803e08bd0e9000094801027dc5c000c08024af006a2c804a0310e80024080005910ecd0801202b864003608006a30bb1e080d202f52400460805e270081308006080044301152c802c080baa1007e44803408000b3048bc4806208e02f7000020806008001150be4208018247e10001002577000b40220f8002a0809247000fb4800eac5c08005e023a6c0110080125f2958ec82da08001cd00a0c8807a0804de10003ec80ca080040757b2e080780800233063090801e05c25c00060801795004d58808c0804e6700041080e8080033d00a98082a80f44b00016,
  0x4c1dc000c10fcd4012208014cb13fe9880cc0800259021ef0810231160c01fe02def003460800dc93dd22c801e7974a8002a25b204002a38e200003088e36000500800059027d00802a16e6d40010819b4c0036080046900d9e0801a08a12400400588fc002408009ef67a28c800c0822573000f0c801a0801f6711289880d831fd68004008004ff3d67e8803c596df000380809c9d0001c0805e0803a67005b5c80b60fb8d8002a0800233080033d007c7d00583c6d74000e08010a500c9e8806c0800577b339608010508c80001e01f074007a02125000a2084945700005c808a0801ad7095d0884080801433000dd8808406f560003073bc80000a239acc002077cd640022060e58005608019450105d481200811ccb00043c80100800dd513e81c801808221b7000114805ad0f8a80050a313680010080006d0c03d88002,
  0xbfaf840044a5bf14003c01b4840058020a6c006e08000df4415b08016b2a0f400085413fc00de03fdd800120804325052f6c803016d6b4053e08006c5011f588008b2389800100254e8002613f9e40088084144001e080011958c35080026ec2c4004045d25400080800c8911ffcc801c08016e100df5c80980e362c000a02cfa00062080010721785c80a808e4bcf00004c81a808001c90174cc80980811fe30000c480221f9d5800240800dff00c78080060bac84003208000471144f0800a0c9aa400c00801529008514804e0802db500c4e083e6083018100011c80c4257d9c00380859c4700006480d00808acb00096c81403be5640006080e8510022f080123a144400820808d9b012fd8800606d8cc0006080276d000ab080080800bfb7ea2a0802a6346fc004208001672bd24880400802e0d0016c88018080a86d000d68805a,
  0x81e5bf001998802008052450011f88096080002f080074b07a315000a080244d021f488068085568019e494b6c01b40802e19040fbc801208055c9002b8080d20801ea1008cac808ac9d5d800e003dc1802ac04a3f000600805315025d30801008001c100dc50805c080040f24c388806a080d12f007bb4800cc077f400660800d031916a0802a080210d004fd4801a08042b500b8d880040800bcf0cc39080142de60800060809275001ff4809a08010c9000d38801a528ab4001e08017f3014bb8803440e9f0023601b964007008062fb00cabc81ca080003d080007f07c3910004080179b053d788044080005308000e30353e1006c01dcf802205d3d08010408002390088008024220cd800220b181c002603f3b8000408000f107c3e0805008001f700ab808042080167502641c801e080028700d840807c0857ee70002288012080d6c300453c80420911a0005a06945c00d2066888007408972c70000208172,
  0x1439f400b40c2eec005a036fc000140806b5f000a58802e4915ec000e08001b151ea20804c080052705fa78801e08001b7009f24803608007c301a460804a02999c000c50772400128dabb00042080e7f10001348004311c0400381329ec00100a55dc003c08001a523bd4c801812d9a4004a0808bff005b48805e06ddac001208036ad000708811c64f6a0025e21ed14026407b184001c080003d2f3d0c804407fb940052082e5e9000078806608009ad1af37c8038080f94f00032c808407295c000a0d99e00086080f52100022c800a03744001462f5c9c0034080033d087f9c80060903c0001404f22800160804c4b016ecc80440809a8b00092c801e08001f704c808801607821c004e6fdc2000060803259000534804208046cf00e1f080621470c4004816ce34001607b8d0000c0202680090,
  0x2c2c8001a028f6400120804bb5000350802e101afc003008030b900ea54801aa3e100011a08003b902d44c81da0800c5b0696f8812602d61c013808005770066448234080e521000494804e0800c07002c08804c080307d079d40804202895c005a1dee7800421030ec008a080050b3f5550801820000039138c08012020ea4009e09a9a61000020805e0788640060080424300299480600802d1f00309c80720825c2b0002408054080156b0173288030080467f01aec88002030664002408004d50087f480041d0694006c01ea8c00ae0b83500062509e540016d0fec0001a42db64001c0803f9105e554800c080108500201c80540805d95009b7c804a080158f1caf00802ed88964001e316368001408000e3024440806a08010f300137480ea02aa6800620830b4100014c8016115ab804aa95061c024e205ec80018081e4d90000988016,
  0x8004090070d080b4727f1800d65528f4000e08008337f75a0800c08003b302e3d880160bd30c003c0800a85018b0480741ffad4001e215ec0003c082809900014880c4082ca8f0000c0800832afd0001030b49000545478a8002a4b072c0038b0f4dc0082080028300a3208066159dec001208003e52f661080900800c7300fb108036050e140038080dd1700028c802404432c003c2dfc94001e604ca800d602214c0182084863700011883f46be560008a0809e2700021c802c088d85900004c804c08000e5490aac8080851af40084407cfc000c080371b006a84805293f768004a0827fc003429304c002a080206502a5e88080053a98000c08008ef6552108060080a4ef0074b0806008005ad00397080b208037ab00045c801a08099f1000358803403b790000208727a30000f48042080044900431880045b12e0000c,
  0x8071c3018c7c80d008038b702f0c480480802681000ec4803c0802fd102cb8c804417f0e40078085365d00004c801608002410800287007e9100300878d000720802419019ddc80087b280c0052087bf13000048808a1cde1400fc08004070bca9c80600da97c008408001390b304c800e08000bf02dcc88006080025935b5c4802a0806d9300024884060812b6b00026480b4080075700b54480320915307000010801c0808b930008e880782c8e18003208000d308000e9033d9d000c019d74004c0806ac900c84c805c5191cc00462acc9000085a02c00004142758007408006ad00245080180a2220004e0801aa701e17c804e2026a8002808029a1000828810a0801bd1036e6c8024080041bcee5dc80300802fcf029f6c800a0800d3d00a2d8806e019b740042037468007e0800b654e0124803a08020b9041298801e09ce8f300000c805a08a0259000018801e080d4dd00015c810a01c05802f208741cd0000248002,
  0x832599000394800415567c008c0800e710014bc802ab9c288003c1a153000b27160dc01f4b4e0bc000c0801cb50ad4948022068868001e080477100701480260ce80000580802f4102a030814c099e78003c6e1c400094dc0758016a0803c8902a7cc801eb2d9a8004c0800871c290d08006093ee1500000c80127ec24000c08c48400150080083fa073a08012d8b124000c31842c000e081355300164880220247740096080357d011ec8804238b01400080f6fec00240972dc00720800985008b58806c03d7c0002a319bd400060815893001ee0807026fe80002a080089f2ccab48032028508022ca8c27002de080719501df6c800635807800060800ce5002674801c080b663008dfc80022749a0001e080120d00683c80064f73d8004008100c300184880ae358c8c014679a71000ba,
  0x237ea801d208024b5023c7c80780801f9d010944801237e090001e0800727001f7480309756e4002c,
]

theorem S0 : RSFrame.seg 52065232000000 52065232997096 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010411541104400451500550014454510411055541451545551550411455455551451451451455455555555551455555455455551551551554554555555555555555554555515555550555555555555555555515555555155555555555555555555455555555555555555555555555515455555555555555515555555551515555551555555555455555555555555455555555551455555555551555555555555555555555555551555555555555555555554555555555555555555555554555555555555555555555555555555555555455455555555555455555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065231991808 0x0 D0 8631 = true := by decide +kernel

theorem F : RSFrame.finOK 52065232000000 52065233000000 52065232997096 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010411541104400451500550014454510411055541451545551550411455455551451451451455455555555551455555455455551551551554554555555555555555554555515555550555555555555555555515555555155555555555555555555455555555555555555555555555515455555555555555515555555551515555551555555555455555555555555455555555551455555555551555555555555555555555555551555555555555555555554555555555555555555555554555555555555555555555555555555555555455455555555555455555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065232 * 1000000 ≤ n → n < 52065233 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065232000000 52065231991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065232 <= b) (hhi : b < 52065233) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065232 52065233 RSData.cov b hb hlo hhi
