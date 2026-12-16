-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_42_b52065055
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:18:18.529737+00:00
-- url     : https://prove2.me/submissions/475e6fa0-6da1-4947-a11e-7cf2c350da6e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065055. Every even n in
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
  0x11de7c000c08033830036b4801e080d29d001470801a0800dc70025e480960800107079c70800408009e300643882c60836f6d00009480ea0808b070068f881c208174d300020c811a057850007830000054ab780803a046194002a08056d50174a8801205c5d4003608000250800115218c89003023de58000eba58cc005a066bd8002e289a4c0012082eead0000d8807e01f47c000e0804efb0017e0836608128110005a4802e080065528dfb8804e0800f2944736c80d4081e6370004dc8006060ab8004608069e50076d4803603ff3000320801f490055848004023bec00ea0f255000060859c470000e4806e14399800040800925543840801e08087c70005f4801a080be9f0002b0804209c006d00001c8004a0c9bc000c06ec1c00120800da3006f488006862074001402beac00181f021c00220800095058aa0800cd5d0f800546e11200084082773f0000789550,
  0x80001708004c11a0d010030100000b0800061d331a14084080051508917880240800853039e70801eb95854012e08009f5077498809a08000e3015984809c0800c07084bac80080fd3e4003c0e1554000c7fd3fc0094b32494000e0800f4f02c968805808012d114e998803208016cf00600481f2031d50000408023dd001d2880081956b8006c19748000220800e3500e6c482a85f197c0156080006702254080580800ed1056430817c0880c5700006880dc0ba8a00042086336d00009c804808ecabb00003c801e080014b08002ab0982b1000c0801d0900e1488006024b7c002a080298f0075a8804e08040b700abfc804808005db003ffc8036083995f000480801a02b00c001e080009702b7f08048080011908001fd013e8100068638c400660864f8b000028808e1fbfb40008080f07100305c80a84bf95c002e0805d3d000330800661a724003c080238f000a8c801802ba1c004e02628000063129cc0018,
  0x800649069bec8082086c76f00010880060806fb500b04c806644787000ae34b51c000808000830a6924801c07c95c004808001cf00a734810e0800517088200807418ec68004c0809017001980802602da54008a9c6620005a028b2c0384080285d0009c480a008001990a19dc809898fb3c021008007c92a6c148172080035f029310800c080009d08000ef0172990080081345d000d48807c5eab20003010ff80002a0a1484000e7355b00010081fea90015f0803008099f100cab080020cfacc003a08000a308003ad017419000c01f200004a080092f024bfc8018080491900383c801607d7f000b00800175028e10803008151e5000c5083a6080642b02103c8224080841100067c8084080151125fb448034080371b0005ac80ba080008b126a38800e0800cbb05ec8480120818941000508802e03324c002a080155f001338808c080022d0306b080280ebc80001e0800fb30023dc802615d318007c,
  0x80038b04495c80341d48c40012ba86b8008c08000f112eea08010080031300558080900801d1b000a20802a081fe4002409c2ac000c080011b9dd904801e0800c2f0235b080a801b120002a087deff000054809605e0e000065eadfc0002175cf0001c1ca7180042081e50b000444800601ba08007a0800a991ab0ac80fc0803e090008e480460802e1f012db080120804ecd000a5c80960cfc00001e02eac4006c0800fe900da348072080f96d0001c8804443868000e20e62d404700d8df4016c5ebe34001e059d78003e0801993149614803c0ae31c005203c210003c0bf778005a95592c00020802ec1000b00804c0800e3b0d0ea880140c814000160810ca3000c5480380b1b8c0022080254f001b6080c60800551007bfc8036342288003808008f9072038801c08035bf0033c08006031b9c002c0802b4b044c848018,
  0x80058f0110e0809cd7f5d800e20800dab01e03c8044080975d008d8c80160800053080035505d57140de0802ba30055d480480807b35000684809e02f85804980a6d1cf0000088004083f18500021080240426780038c676a8000a2817b40050087f8830000ac80180804b77014a7c800c08003052491f480460802f05000690803c080097120d25880783ece98000e06e11c004e04fa30006a2ea4cc0018083188900006c801e0801aab002a90803003d950005a0800dff00d5fc8020080015d04f1cc80640304ec001e080062b0a2588800c08002e316c6e0801805a5d000ae080082391c41c81e2080082701b5b0818c0800f7f3c9f3883780800685017bb880046d08c00006af6f1400240a1be1300000c8030183ffc004e0801de1044f70811008042e30017b0802a08033cb03020c801008000a3154cbc802c0800c070038e480422b660000480823153000530803497b5880042080815900ae9c8020,
  0x100c1c0046073e30000e037e7c0028081a11f00024c803c080675b0027fc800608009ad0044a0802a1cd5a4005a080067f0688f8800c08003b30207c0800613d6c40018080195100333c800c0800c89003b64801a080c7800a8104558002e9bbe9c002408000a3080048102f725004a0a14d0012a07b4a40006080545500ec708048080018501a7c081d61b196c00660753880030080682d0005c8801c4338f0001e0801237005a0c802403a9a4002c080178d05f9d48082087011700009080380805b97000520835822cd10003002c7f0012808023f9012d00802e0efc0400bc2691040088080059f03e34c806c0e54f400260b8588003a080033701f074803e0811d4f0000c880840800043080008304a501001273e9d40052390e2800147952300118080038f2c7660803807f510004008000258464b08098080100f0095c08054080c1c3002078803c,
  0x8001f7db8830803a08006f10021fc8044b926c4038a08001cf093280804c019ed8000c23301000020826e37000a548060033f7c0004080082900405c80306589440048080042d0b082c819a080266f00a2e08144080010f08002ab00f749023e692f64000c0800f43008364807808001b10c5a3c801227db30000270549c0030465f2c001008e89c000e08173b1000a90811e0802849075f3c801848e4240006082d485000948803c66252000200806971000460805408109f7000268802e0800d5502556c801808001a508002ab06d4950108084147d00017480d408008056f36dc80fc080796700a54480580ed15c001808032630073d48018041bd40066076f20002c0857511000238804e0806a67014af482280c55b7b000004821c080ef7100617c80e406856400886b0154005a08032b7000a688060846168003c77dde0005ac3bea400060802a1d0010e080500803c0d0089808012,
  0x8046d5004e94807e08003a1009518800a0801ea119bd14804408013d500211c800c1bc19c0004080b6a5007284804808018d70129e480cc0b0ed40018029994000c08ff74f00003c800c03531c0050080560f02cf5480a20800b29671f80801c08010fd00c22880da028fb4001c6e352c06ea080336b063198800604ba2c00060800293051630801e0801e9500846c802006164c002e12ae18000e24a06400c408003d10066b4801a086e41900004080282c19300018080718700aa40807a080020b00c2ec806c089beeb00003480241dd80c000608005650d76e080222c9eec001807008c0006081188d001da0800647b22400440318d4003408004251f7124806e02447800760801e2f003f2480ae08010bb060d80805c084038004c08015430019508050ccb0f001ec156a8800760418d401b65449e00018084db73000090801413c2f8003c,
  0x80512500d8e4802c0803413001564803608027e3037430802e08030850032f4802c0fe14c004e92b3000004042438001e08002cf02de348012855678002634afe4000a080263b00bce8804e08002413a350c803e1941a00096041e4c002808069b3002f1c843a0828af300007082820802ccf0b053480060c4220002a0b2184008e0800a7599a59081ee31f8a4000a0420c0000e08077e900136c801603b1a800060802d07002454800c080539f021b7c81160ecf1800120212e4000c08022390006f48034067a04002a083f283000150805002ecd000040198d8007e26f01c00c21e162800040cea000008828110003a0815b15001344804811b50c00260800293025520823e0bf10c02540800d2d00c0f481d808379870001a480989211cc00c60800d1f00c2b0805808009071d8c20809203a84c006a2d78780062,
  0x80159b0143fc81ec58ec7c00280805f95000d8c8156cf4c6800f808000e54bef68813602022c007a0805fbd000fb88030486938036408001330817e0801e0800c77006fcc800e080b07b001fa88010080016f016e1880080800ddb0c72f8800a0de6240024096b3cd00000c807e080049d167100804e08005ab00cc0c80aa080ece7000cb0818a0804613000d4480f81d200400487fd20c00841d5ff40082a8a830000e19c2d4002239885000481a7a80003845a010006c1da3c8008e4598f4000c0800607002e448044080266502966c80280802fc3001e3c80620820b9100090880463ac92c00200800e210078dc800a0a10b800680b4ad800dc8fc7000068080af5700065080b80561c0001a0855d1d00014c823e08004fd050e50814008004a9666d30839011159000b808000951dbb008068072550004e081b7d900058c802808001f30109148018,
  0x19e0c00200800577238a24803c080061f0b902480640817fad00222c80a801bbdc004264c3680020080006b080017b274c790076153da4000e085232b00029080060806647003f64804201d18000180806227003730800603913c001e023308007c021f9000a255602c000e1403b0003c1b9268014e01effc00f208002d70dfa9880fca1b54000c40209e803ea080076d02e46480660f0e280098025c78001c2d4230001aa2ca0c003c0810123000134803c08022e10520b4805e01dc70004408014210cac888082080138700837c8158081b0e30002fc802e08000e508003730223f9008c030f20003a0ac2e40018080f0a9000264801e08001f700c240802a0372fc0014137b4c00300883737000074800608024a1000c68800c0801a7d02f4408048050ef0006a0b961c001408016db00199c80160801237046938802a080090701440c8044,
  0x8000e305bfc0806c0800cf10b8df88058080049d004f68802a080069d809db4806e08000b322bed8808415b48001c2bf3cec02443e39f4003c096534000c0800251058344801e09bdd8004a01c72c004619cb78001408005cb146320805a096c8c000a08034ff001848802a0802af10098948012797820007ad16f14005e0845c0d000090804a2d091c009a082aedd0000a882a00818343001998813a08734270001c480420803a510178d0801e0667e400100801d9f001644803208001bb0a0a50802a23de2400420802fdd06b0d8815641788c00b804011c028e100003bd83960801a0bcca75000004800408036b900c4d4806e0809ea10006c8802a4b88f4000a0801813082e6080180720300090080223900d770801437ef580042c538f4006aad241003000800d2b002f70812615b8a4003e156c98001808003c70b5a9880ac0801fd3040b00802a,
  0x6c91cc00060adfe0006a2162f4004a08083ff003b48801e08ab4ab000094800ab775180068438ef800a0097bc0f00001880329cd08400340802011121ac4803c08000ef080034703f4bd001425b674009a21e38800060803b4500d854801e08048b9000a5080260916f7b00001c800a05e9b00038270ca000d208084cd00128c816c0800b150951fc80c80b9234011e100003d0da058820c0801ec50010c083ca0800869023b5c801808001b103732c805c2761e4000608a93910000c8807c08002ef172bc0807408059db02feb8803c080ae59002260802a17a10c002808002d7083514800ca971cc001e04dfb800440493a00006080b3f9000a248034a87f8c0032082090f0000c880340801bf7000c608032036a0400826bb4e80078080444b005aa8800c08004a903ef108062081e94d000584801c0800c6d46c7c480780800815350a0c806e081d5e5000a78828c08c1f000c8,
  0x1154d00026035dec00243b8b1c005a0801d4b025c5880520810975000384801408125ad00107c8016080079d007050802a0766bc0008080539501399c800c7b00ec00602ea50400705f4f0c0014085a8e700002c803c08130e1000254804268f11000460800e8f00395480360800283575388800662dad4000e08086b7004ff0803caed1d8003a08002f511df3c806208000ad6e8d8080d2080074f07163c801e2c77a000600cb6e0004e2f10c4010c08154ed0013ec826a01d14801401a657800220800f0d0fd914800808333bb000104803c027254000c080028d49a6d4801e0800ce504502880160801d53000aa4808608004b1015580800c0800125080035b03b8590090080111506d238816c080011b00cc3082f401d7a8006008000670254b8802603a514003608019b50030508028080006d09b7c08026020b3400160836b0b0001f8800609e3c400b607e8b00012,
  0x3458a002b20807d450014648008079c3c0082104f58003c0804997001830806005d870002c26b77800dc08000c101f6e0800e08058d50002b4800c3cb17c0006083ab350000a0807808003f101cd9080b8841ec0002c08015cd0640a8800660d16c001c080003508000a3396bf50096019bd8003e0f109401e0082f8570003bc841e080654b002880803208005ab34ac84801e7533e000420800d69011174809c09bb04006c08e298d00002c8016080010108001bb0dc6e10044241408006608007eb017da4801c081002d00018c8096231a9800200800c41006dd8802208012b30071c4801208003cb0933c0806042c600001ebe473c000c0800dd5009bdc806e0f5c30009a0800c07094a4c801e039960003c080a1410051788032084536100011c8046080082117dfd880a8409d58006e06bc0c00100ae3b401aa0f31f8033c0801cb71443608024081b2db0001f883e4,
  0x80091d2b4b34805a08000bf4a20b8802a0800c9117a2a4804608062e90003a8812e1cc1fc0042080023901b1488064080006103db30800cc07428000836d55800040801241001500801408001b71cac48804e71af7c001c080025f35361c808a09f4b0003831438000400800209080051b00ae0100361f830c006008054df022494801808000f1249204801a08031c7002890808808013bb033de0805a35847c004a080ffc7001dc8807002f14800201792280016082a499000054801808001fd02237480540a3d61900000c80c008005ab014994802408065f3000b7c821e543590003a1732d4017c6776cc003a08002cf005bb0803c089e1a9000018800ea87a2401d20800883011e9880480802047003c78802ac5805c0048042774001827585c00061a61a800aa0801517001bc48024337afc002a436d7800240800e7517f410801642bbd4002c1497ac00a6,
  0x872cd3000068801057a7280050089a2eb00009880f40ba7b0002003b470004e0812dcf0017bc802803fb9400660832a6d00007880c00800065488bc880480804ac300256880120806cc7000bac8050081a85d0006ac81d408003d73fc3d480fa0289380036081321f0001bc802c256a9c0046197268003608000e504dd6c80481f1d9c000601d0100008081320b0002e08036057a24001c080006b0506048002b31e480024bd3eb000285709600048550f5000146124e8010c034b9000543173e8001a756064016e08004ff6ffd48807608005e700572480660223e0001808001bb00def080240816d27000c48804a0b2d74007207ebb000ba08012af12e03c839008069bb002e0481fe080013908007510127a100b8080be8b0036f080540836217000798804806a6f8000c080bb2d00042080060806e7b00045c802a08004d5003fc0805408026b30009488056,
  0xb3b699000008804e0801f91001a2c801c0277bc00140801391002854808e336c60006c1343e800a224d0ec00860801ba70020d884420eb644042208003b91db85080b4bf8b980010055ba800247499a000560f9f4c000a08eda0001e0800e0904374c803e08b50750000b8803408004c789ab40801a572bdc000c08002a524de2c8006a15988007c304290001e4b47dc007e080dfc30001088066080391d007f44814a06727800180211680026080606b000b6c80420801c4b000b38801eabd3dc003608ff19900001080160804ad5003e7c800e8a54b80018034b38007008b433b00001880300802a830236e8818608003c787d43480500826e81000ac48328080246b00201c8036084f90000e29b0b4000607fef800240800223a40ba0800ab74404008c08028d9028b7c8138080016700ee1c82ce08006d315b14880020966440006,
  0x41ba001bc01aca8022e2ba7dc005a0803bb900296880340810ab900099080840800aab068ce880120804681010074803c080258d0029948012022d58000e151114002208077e9019458801e08008db0f2334802a08024bb01b1988096080006b08001670256d5000c291f84000240681000220801c8b013d34801808685c10001bc802002039c007c08007f7005e8c8018ab77940062080002b0800665077a110048ce0140002e080112d09a1c4803c09292ed000024803e080004f1c68d081ba08005ab04ca6487220baaa8000a0ed1ec002c0802351004034803008001514318548004080f463000234806c0800dfd0870548014d0922c001c08001d3080064100864d001e08007130020d0803c0800137110b98805008011c30446d88018080023900a9a88088081551b000258802aa39974002408069c5000f6c800c08016db008a0c8012773340000c081857b001d888026042d6c00340802f5103fda48012b7d6b0002c,
  0x89345100002c807e080051b00ec98814e080087100852c800c0801feb012504804a632e30002a0df8f40070019fec008a080715900070882840801a51000e20827a02622c00740c8dd0300000480420fab40000a080024b00722480180822b9700018c80563a4d50000408002cf2244788014067ba00006a1bbac004002b0a40024080030108c7e480cc080238f044db480080590fc0042080f3c10011608028080003b193ad080201324f000c00800eb12adc10804c08014b7012ac883a277c7240354080082900e9ac80180512dc0032b5c83800d835ed78001608003d700c144803c08070750005c4803001d2a400080801349007d0c800c08009a908a8cc804806716c00060e15800022138f3c001e080008301bc00807a090954700001c803c05598400f60807027008e58800c09429cd000010800a59f124001208017b3037ed880f202e574038a,
  0x801795002548800a0802aeb0b7f9c80020800f6b00b5f0805808080ab006600810a38862400e808003d10128f48090080121f1203b482ae21502000400d7ca00086251b340006080033d00bb48801c080319f00eeb0803c080098900d24880260800727065b1c801c7e108c00380bc08a1000004806a08336650000f08014097298001601b324000c080027700f15c802608004550819f8820a080016f08007cf009fd50190041cc4003808024dd00224c80ac07d3f4003c104cdc00120800287080029300fb41000e080463300247480124d1500007eb4295c00220ae0c0006608150a70009fc813a1da58003180800dd50046f08058081bbf90002a0803810a150000a0391140006cfd7d000d4080015d024e08800a8592e4002a080045d003f00801a0802d430632cc804808006d900af1c80ee080000da34b2080c008046c902856081460eede400280801039003d14803808032c9001dcc8030,
  0x828ba0001208008e100dfd48020442454006003fa1c000c0800f53008494801ec664e8004008e4a970000188068080166d00e97880540800257074ff0803c08203cf0002788052080f86f001c8c80d8080003b05feec806e024e7800300800a4900faa8801e0801ac900bcec80062b9d20003a08002dd0bd4148012b36f280012080023b04f2e48066089c28f000078818808009a9020048800c0800905001d90807808007550c1000804e080037700401c801c08100c300012c80140915237000014804019c85400080800ceb009e14800c0466fc00060803533003bb0807808011a7092c20800a08003970d857c81e2032558002e0574bc00320d0238012c15139000180800fe900e0c080e808000c708003fb077491011c0dde58019e0800283012bd480160837b23000090835008212150000b08012083794f0001048022082a6ad00079880260806d3f0071148030081036d00123480161df9100012080044500cb348002,
  0xbc1cc004408004d50d8d54805804dc4c00bc033bec05ca081449d0022d8802201bb04001a0438a0000c0ae7a8002808010930014b88030025c38003608012af011154800e2d2810005270998c000c241ca4003c08def19000054803c0802197014d24800c10cbcc00ec40f81c000408001af3e78dc802676bca000580800175010b3080300801f9d0051308006020afc000e0bd92800dc724dd0000c083acf10002588068080aa5d0007e880124cf37c0046085575100010880300802b4f05ed58801219db14006e08002d70b61f8800a08003a1021474801e080368f023da882b208010870699cc802c082db6500022c853208006471239a880440802bfd000a008094080245f0013f8804a08003f100a0ac801e080215f0007d8803a0831133000384802c080388f0080ec80040805b1900228c8006080127d004188802404a2e0005a0955ec00504be9d40016,
  0x80125f02735480fe7253c000a2080386f004114800c1ea87c00460dcf68000608024d70293f4800c02f4cc000c080052f00dcd48012070878003eb83dd40034080918500d3748012054ff00042245f1c0042080103d3e04d8804e0a6b9c0008098b34007c0800e7d006f248036a39a88000e08000ad0394e4804c0815a690000cc803601fed80044080028117f4d080c008073bd000830808e08080db0002f4839c48714c0068082457b0000ac802462326c000408005fbd19e2c802a53a9d800a803e74802d00806c5900028880081b30c8001808095b7008b588004a8d170007e08000491ea8248050080b57300326c80180833911000374801e087a99b00017880060c3e1bb00000480284262ac001e08054530010b0803202a70c00e213b9d800c20912a5d00002c814e17a7f8002408434dd0001808056071c3c004e044eb8002e,
  0x322ac4005403d494001e03858000ba08002e706faec8044088d7030000c4800a328290003e6f2d1400280800755a98a14802c080402100253480040811d830007ec800617ce68000e0871b750001ac806004b584000608006ad33c4f0801e06337c000601baa80058080189b00478880549106b0006e699d5401500ccbec000c06c9440094080002508000610dcc8d00240813ecb000204804a0fa0e802d60800ad937d65483600800419af2b14816202fcf8001c08010390b40f08072080227300ae0c80080689ec006c08002098f893c801c08005cb007464800608015170e6b20801e08004254cf794804208004eb0ee7a080121bc774005a0800119013d28800608013ff0013a4803608066610167d080420d9e9c008c08009a9005e0480ae08038e30007b8818c080417b000b808492031c9c00060b53100016786f8400420804bf703f360802a0805ebb0013ec8108,
  0x802405000914801008001f36db63c806005b5cc001808005d116b51c800608001cf073b9080080cc680002e2e59fc005406312c007a0792980030080040f075ec882e6080033b00891c808a0802063005358803e1bb3cc0108080096b003a7c80640484bc017003b33c00160861f150000488114080010d0120c0802c08079b7003128809a3a5f540104528d24012c20a694004008008510028ec80501c6d5c0016030468001a0805a1300053c8016080329f0422288012080e681002bd4803c0232bc002a0a96f8001e04320c004808006f7853974806e32cef0003c08008dd2fa3e880287530480018c93d9800b468c0d001b00f1d10041a0860fb500021c801408000f10638bc805425e6a400420677c800540bfba000760939fc01c803e7fc0014059fcc001e9805c0000614bed40028,
  0x805cd1000c84806e08008292a494880880800e2f00adb8803208005d11c1e1c80100805dd70008f480120256e00008061fd0002803c7800026c55eec0054087171700007c807e08515990000d0811a0834da10002bc83ac0800259d59a4480c60c21a800560802b270b6744802e0a2f3000144a2018006408006cd4b618080de08001e70d3674804808001d30091d4802c0802531004784800c0ee1ec002208008710067808050401b6000300800b1b03c880810c080095f0ace18800e08000df0800101031055001e0807e2f001790800410c0f8004a918d0c00be32b458003206611c0684080019907ced480724609b800041d322000200801997231860801c02f2c800180800305460a888044080032901b170805a019d84014411b2ac001008205ed0008348018080e0b7002ff480420800be1044520801878d47000a8cee560000202855c000a0801df501bee8800e,
  0x8049e10027f480280892d8f0000cc807a0827c250000a080d008008f5013a4081628be72c02f0022f1c004203b30800660858175000094801e0800a8b86ee10805808002d719dca080c2083247d000524800403198c00720506100074020cf8001e14296c002835d54c005a080137b0144a8804a080316d0059b480600800185080031d01004d00c06f7bc4003010d20c00ac080002b1bcf24804e080116f031e6080140ac83a900000880100809ac7008268800608013af152cdc802c3305140130336edc007408015650054948046462de0010a02ec840078023ec4008e04ab80001a0883a5300001c802e0805507003150806e0297040010024aa405e43743fc005e8fd3300024d7b4880068601dd8001c0b18a0004a03dd140036081259f0007a080041ef46800440d8b300004720e580044080010d6637008046,
  0x310dc0004026e14001741f18c8008a08006530368c480660b58d800cc8f0820024808008cb6b8d5080f4087e52300010880babed154001408002e700bb5480222a41b8006208362d5000064802a080020b024070801008000ad08000df114c31002414a768002c080010708003df02d8f100280229e0003e2568a40046080629b0040388032082993b00008c8004080079f006894804e08004490034508038080003b0d0ea0816e0e68e40180257054019e081c11700018884260cd2f4000608005c901a9508028327c600044151298000a0329ac0066048cd800ae0809e27002a0c802408000f108001cf02538d003008013df03246c805a02af00001e08511ff00024c80061c3398004a831ee400b808000c51dfc4c8030cdbedc008008936c00be080273702e0f880684040c800280800527062b688006080360701254c80380219ac00c62452d00006,
  0x80020b020094800e035ee80042c3d6c40022081c46f0000c08024080f87b000348802a08003050409ec80060808fab000828806608011690075e480bc0803d6f00a2ac8078cbe3cc01ce0800e35001a68801e0a11b5b00001480220dd028000608006fb01011c806260da78004c08045bb007aa080440807d4d0002d880521a4f9c003003312c00c00849dfb0000548036d01d4800d4180000bafc94082be08033730007f48028080201d00efdc817c0803acd00674c80106b0e14000c1a5194002a0813b8f001d70800c0800d2d00a8a8800608057d1008dcc8020080f67f003b548030a5eaec000a8c13d801341e29b000900800ec3005bd0804e0811ed9001144808208006adb59f50809802444000300800acf02d820815608363b900022c80ca08196970011a080441407b800307cdd28000404a070000e0802dd30005548138731914001c0241d40020082474b000c1c8036,
  0x8007d30458b880200d5bd800160803a7900a824803208001a33a1a08802e08008e103270c80362000003828300800c0e77f80008080421903abc8804695cd6c00440a337c00225ad080002c32465800aec97324001008004fd26a6e480b608003fb31f24082bc0800bcf0170e8813a08029030248e4803a08003f5003c60810e08015bb003b94803851d2dc003608000e9080017b1b4da9000a07337400800800259118c94804608097b70058988048080d38700082882540940d00090dc043000a83228a000280816ac30000f0801e0805a95001be4801e0804751001518803608019c7022e248014b66374002408001c9007f6c8004080184901d49c822e022de8036802b71800e4080022308002e300bb0100242dd4c8001e8a9b14002e08040670024608012762444000c08184f30004bc803801eab4019e08003f51da818816c4c60e0002a080770500be8c8020039df40094,
  0x82f53700009c807e030a98003008b761300001883ae0805d4f00120c800e08005096be910801e63a42400d009034b9000054801a0802f6f04cd2080368cd61c00a00804465000b1c8246080033d015ee880ae9c399c000e0800a3d049a50801081357000381645a0014e0804429000c54800e084b57500009880589808c8003208087dd005b5480a008013ed2ed1b4804a0800e4b050980801e8727d40036082838000608019451bb80c806008003df00445c80180800821004a8c80042b563c001a9e53a0001e0814cff0015c481b40839e0b0000b480900813aed00018c80ba01c458007808002b300f8e8802601b5d4005a0803b1b00078880fc080002b08006fd08408100700829ec7000060800808006410025308028080032900654080680800493083c30836c0802a73001d388120511b5800063b1f2c00d20b4f52300000882860800d8709e37c801e5c3820006e0815e51001acc80280801aad005e74804e,
  0x4750c001008180a90009248050080040f5552e48016089c50b0000188012080006d08002a10e9afd00020335c0003c08001670159b8804c36db30003618eb8c010a08004c1010d90808e065e8c006808b285300007c8036845f980004080298302211080260800f1704a7f4807008005ab04728c80380801e2f0038bc81600803be3001a04804e080c881000eb8833e290944002e08000e31bd8008012175af40024c56064005c080175d00aeec80ac08001bb5ec0bc810ebe44a800504810d800660801a7b04475c8028080035b022b9c80500800a1f00370480120f7d6800ca02db3401340eac4c002a0801d21009dd880180ec00800dc0bc4f000780c84c0003201b1640112081ba7f00076880aa08bea2900001c802a08003c700ef50800a08001c1080033b01911d0026065ed000ca0804165015ffc80686979fc00060801a3f068b40800417dbb8005a037be40060,
  0x80075502667080140a48d80018080042d004b0880640800427035a30801a08013d9001714801e062f0000603549400028080434f00339080b60811fe300039480288bce84014c02429c021c71395c007208c72d700008080400800829003600800605b164000c0801bf701b60c8054020964001a080052f136f00808a0ef60c01e40a3d32f00000c80e606f32800c007bb6800180204980004080018508001c10fc421005a081ff1b00090c80789a0314000c08440ad00026480142b6b4400060df07000280ff1e0007208ba821000024808c088210f00002c818a08003971191908006080319f000da4805408000f11a51ac801401af5c002e0801b91018af880120206dc00bc0263a4005802532c01080800a672e2f3c80480251f401aa080002b08000ef86530900b608006650110cc833c418534001e08018eb043aa88012080060d0678ac80340add54002c,
  0x80aee500031c80fa06238800f2083655900055c826808001a310f3748126080006708002ef062b99002608422d10000bc80482d4d2c00f608de50004601a7840054019eb400180334740002080148d00ffc8800c08003777286f080100800a8b0113108092aa7334002e047c70001e1404240050379f9c001e080b1b9004da88064080011902bc508002495d2400960808621002ae080a80800049080036d074591019c0ef0e8014695ab54002e0800329008490803c354b5800180c10f8002c08055b102239082920420cc00200d00dc002a080b5010026d8803004f9d8002801d958001e04b5f4003c48500401163c98a8002a3f94dc002e50551800c0074478000e0801843000e54806008015bb0592f4817204b9d8019808026cb001d28821e02155c000a080433700c0a8802a01fc74002447f6ac0006,
  0x93b2e7000020801e08120170002a48006083440f00005880240803a7900065080040800185080023b04c5a900a247fe8c00020589c000be5de28c003c1923e4001e04893001e008000df0b54d08008080144d006a4080465860ec000ec2a398001e0801169065fb48078072dfc008808011450bdf9c802008004cf010924802401cf6c00480820c1b000154801c080df55002334802404e5040062080033d019480802451a6e80028080010d080049d0149e901f821d128042608000ef080022d01770d002608008f9005ae08042084e8cf0001248016117510002609ebe400066a84d800180847cb30004488022043fd4006e08006f70060288058180000d94c7588044080a6c1000250805a0844ba5000074803c0800185039c1c804208d5767000020807e173cd4001808080ad00808c80465556780008080008308000e9026f39001c0802ec1000d208018029cd0000801b86001201090a0002a,
  0x83f45b0000ac8052080094f590e6881c80801ecb08ee188054082307b000750804e080006708000df02df85000208079cd0003d08024084456900011880720800241080028d020b4d006a020490001201c284004216d748002603ac54006010f384005a080a53b0048e880340800305018240803e0ffe140006991ca8002ac3669400ca081ad17000630803c0802c4100b08881020801f01004c2c81e095400c028a0806dc3000280802a0828e1900082c801e082752f000ad080300800071035390801208003290220cc801808589af0000a480468389b000208567b0003a0807633002d548074076c54002a024040007c080004f08004e1049a2900260fb60c004c0c83f4000608001fd098cb8804a0807a0f015f5c80de08004bd20eb5881620808a0b005b94800a080187d0028b0807230a65c005402814c013815528c01820800035071e3082ce080142f08400c80e00ab44c00340804bd900dadc8026,
  0x7ff8c00540801f4904e60c801407e4f4004e7c22c000220802e7900252c801e080028100b4c0807e08005770233ac804440e7ac001601bb7000121308fc0020d907ec002208026350226f8801401ad4000b2080008b01a40c80306feab4002a0805f5d001fc880a254e2ec005a0216f00488080469d00eda08018054250000601c2940010025bfc00980276bc0006081490f000d1880b847917800324030cc01840800649013b3c806e080249b016d50807694e174007409f6d400900800053080019909443d0088090ec40018099afc500000c80660800445351e7080209f4150004894bb800042081205b00024480300800371712a5c80a20803ae500ad9880ac0a8f00064808024790013b080200800199273b50801c08032ed0008e880180800eb13a9e78801413726000360254e4001e14b528000a48207c002c,
  0x800f4d03aaac8020078044001e080f3d70053b0803a080079d0663b480ae0800097021120812640262400b60800bf500b1f8801808017c90021388012030a7c002ea31b68002a080050303dbe4800e8cc79800a008003970c340880f8b2a46804744322b00042080214f00289481380ed634008a08047870240f8801608107a5000f3c8012080cf07002028801a01ff0c00769afb48001a571a2400288322cc001a080a65d002d40809408001cd0103088030080003d08000431af6590012083b83900009c801808003fd080046900e67d002008001a501ec3480281693440018080013908001c100b55d007e080dcd50079f880d815d4e800fc24d0800128212770037283fa2c008401d6bc006408043e1014e148066b980500024444af8000801deb800223746340006080058f003d988042220c8c0006080eea30007088036b2bef401be08006cd004c9080b2,
  0x806cfd000600800c080187f00c798801208002bd08002ef0058ed0030080012501fdc4800c0823a31000114802a0800907006a98801804b048003603a53c04260c489000bc2e7348003caf7320000c08002ef00e6a880100801b37002d78807808004930251e8800e0828ae300016c8072080326b00186880160800dab2f9acc80303e7fcc002008023290ea68c80840801d210068a481ce029b18025c08011ef05c9d0802a083f7c001408002e32ae554802214f130001a08000e9015734800a892308008608004eb691bac802208000a708000fb01ca8900de0801231014d8480c608005170049508020080018d0b38d080702de0d00074057598003408015412dec4082d807d2f0020a08024c50872e480341fe06c002608a822700002880ac0631b0003201ebbc00160800d8100a0e08014242708001008001af09fb28804e0c62040188080856f00724c80040800883058a4c806c02b0bc0030,
  0x8038d5012cd0801008000df10aa90809802fd80001c73f1b80036461d3c00fe033160000c0399b8000c08592af000070801e07f75c0042a6295000360801085001eec80ee0805e9f00b56880f201e12404d40aeb0c01ec080366d00100480220801597012f00803008011fb04dd60800c03f3d8006008000714cf1588030d7ff58004a066b9c000a08006f104d64080204a3480001c132fd8009225ddf400160801ab9036ee880300803b590038e8804a159df4001208051490074e08016080015d08001af02472d001a0801843010a80800ac0468c01403ca8440088080ef930058a4802408000971a2764803c01abbc005a08009ad3c56b8807246cfd40024080092581d9a480200801d5d001094826a4d2948001c24b8b0007208648590000fc800c30f0540030080404300485480380807a0500025c804087fd8c002a080660701623080a8,
  0xa34ac0012d82b980012080181303ecc4802c15fd54005808333950001148008ca32bc01662c4510012c08020650254e881d0aced28002e082d19d0001ec8084a8e97c01ec079a4c00500800fe909f17c803008016c3021b748058083785b0000cc80d40801efd001c84801e0803659000e3880540369400028a35ff00068086f0eb000020802408021f5014f08804c0829a290003c080620847b5b000044805e0800293011640800c080214f013248801e1bf4bc0042b8c158003c08001e701df10803c244de8001e9b4c5400120866095000108803206db34001608001df0126d880628adc9c014201b6c0020c0809b950034188036457dcc023e1b96c00060022200002a08000e90591b480a808002236ea954800208003a13eb048804e3f743c00700804a890035ac801227928800060800209007fd4800608630b90001e0800c0806f9b00f6a8805c,
  0x80028300d35480120d3760000c23bb0800842bb280028808009491b5f30807608009ad1b8e2c801a0800abd085bd080962d650c0010080018d03555c80140804ea100ca6c800a08002a50e29c8801e083b2550000b4801e080443f005af0800e04db04004c0801a03097af480120800593010b1880600b55a80032682c9c004233f4f000ea0800df33f643c80a840044400f003add40028080143b10eeac805a08a89f1000018808c43baf001600803275000b70806008313c90002d0813a3087bc033a0803653006d38801e0ea45c000208007c300a7c8800a03720c002a08003710083a0801e080a021000cb480140e46ac00421d2d38002808004fdb65c38809e08d3440028082c7c100024c803807cc340064061c1400560802d3b0020f880ca2e6e3c00260804d0500138880cc08000a7102c80808a0800dbd00bccc82a6082afa90000a0801c0c03180006,
  0x8003fb0f0c8c804808001c9077a74800a1a95500030080096ba7fd308204080629500055880da080128f00631480060b4cc8000a37932c003c0204e400480803c65007044807a080159100af48813e26eef4003a193b78000e26b3f4007e0801349000d9083e41afde8001e0803e0f005194801c08002e300afd480241143540020085f1970001f480dc086c34300003c805c08561c004e0800d21039f80800a1000025b1fbac801204b8280042080429d0291fc809608004c1025068801201c9d400061b29b8013288d3ac001e0555480044080b91b0001c0801c325c0800180801b590086b8801e173f9400300795b4006c09324c003e08006471bac588016080073700771c8036090870001e080f96100078c807aacc060009a358e840068080e3c50004648054225fbc01a208002c503f930809008011690ee7d083240800f4d011da88002,
  0x80bce1000234804426db44003a0aed38003e08003b90104b4800c115e9400100800925009a1480240802ce9054f3c8024180000b21582c8494116fe400ee052620019a3699940082080045d0164b88050bd972800040755400026080aba7000b0c800a08007e102b1a08006049554000c0800e870a358480980800b4700e6a4804c08005fb24b3ac81580303ec0006035108000c29a0e0007008028030006c08032400bec002e114480002c080a699002ab88042947a5c000c1c816c006408003b300549c80300800d85167dfc82ae1692080010080003b363fa884087fb97800480800dd308bb48803008044c902689880800810bb3000b68801618c7ec01320800b5179b10880020804db10371a480400800a93025ac4800615bd780008082385d000658802e08010f1005f048050038a6400d80804cf30211c4803c0802f6f0011bc802a0810f790003408006,
  0x8026f5058f0c80a808000bf0534ac800c08f0e9b000014803a023d30002c08002f9047e1880844389d0002e080101f016134802a080004f08000f1066541000808000c7026390802226bf44004e0800883007830801408004250158a88052080002908001b7145855005413749c0006080016fbe143080324ce7640010baa824002a1529280020218fa8001c1fa100000842f770000411a018001a0388c4000c080199705d77c803c080667d000fac8042085fd130000e0808208f9c4000607a5b0002cc70528000c08010f107562080960804fa901381c814e080e54b004fc882a2136bac005a0291a000040802a55001d28806e01ad14006c20b91c00c6027d1800040801a2103a95080780800083027ea0806c08002b311c9e880c808003ad024dd881440800f252d547080ba0801949014cbc803433210c001a0800bf5181ea08010080009757270080140264c8003a,
  0x24f8540028b0b6bc001208017090249f0801208000e9499614806e08004cf004810809c0800923002d088030237d480246700c040178086e53900003c808c080109300193c80a8081d701001844801601d808002c08bf70100007080100b8bf0002a08112b7000234809608436cd0003308020080017b0168d0808a080003d08000495d61fd010244a1880238080040908005950083e900e01eff98001002bf3800180805a0102fa48803c080139100cf0080380800e4b124ed08016045aec007808002a500cc9c800c080023900f4a480240807ced009c24801408037d5000c04800c03bd94005808001b10320ac8050095d4c900001c802a08155f5001c70803a081c27f000084801a08027c50053c881da0805d41010bd484964920a8000208018f5103f3c809005c914000c43ce5c000a08096fd001c9880849537f0003808001af023660802401ac68004c569a00005024c3e0001c080045537f248803e,
  0x62eb740004205614001e082309f0009a88078228888000268dab400044179b400020800a6f3f70788034089e945000060818c08003053718088078080a8c700199880380802b13006698c03c04f21000b20803daf0217d4800246bc28006a0f99fc004807389c00840806db1004974803852538c00400800dff478f44803207b1a8002803ac9800567400cc002803519c004e0e14e0010a13990c01da86d17805c8080800b0143b8803808431a500032880287d31a800380800137080025f05453900162f841c008a024888001401d8d00028080051b009060808a0e7474002a0862389000258800e1cbb44000608007bb017750801608db46300002480f624d278000e5984ec0042082df59000068805e56793c009c038a9c002003596c00400c345c001208008e100a5c0804e027ccc0020,
  0x8016cf01da1c800c080028d0188bc803c080055139b4bc80044145040008b3260c007824fd3c004e075940001eaceb6c00340800ffb032a0c80120ff9d800200804e79002ac8800a078204002608070ff00048880045c6130002608002e301076c804808e4f7100001c84d4c950a4011a1c35f800a20800e7d08c63c809c08008ad198d7c80461d0f10003c5e3e18006c080032b08874080382dc37000ba094dc7100001480280f9d44000c15a05c0012034cb0004e080049300a8548020080eb8100024480220d3a10000608005a7007ddc80085660140016057af800c60803c850222b4802a0800335a999f8801244748c00182a2874006c047b440036080018d1fb87080680800a49002f6085d6488f54006008002d7a6cc548004113e2c0006047ca0002a04581c003008001df10d0f4804807be1c0008,
  0x80501d03484880200803707045f3880c6080cdc1003a1c802a0dbe480028119658002ac86fac005601f11800a0080abdd000588801a080576101a3d480580802acd002dfc8336086c085000198801e29dd1400620813951002888804234baf400180812d9d0000d4803453c46c00180800b6f04512c8066068a60000805a350002208035410797dc830c0481ec004e03a90801ee08c338500001c80180268ac00040cb4b4001208000670800089055aa10008150a70006a084364900045c8014080326304ac6c80120ff1d000660a601c00060330b8000c081353700088080300800c25013a6080940800745007ba8838a08b31470000248018ba7134004a05f6600058086bf690000f080a49cb9f8004e08100010001dc83164a78a0002a08025cf0024b48060080425b001c5c80967261e0000c670a880044705580001e080a60300a47480a8,
  0x8003a1031510805e022a1c0012080d51f000ed0801404e418001206bef4000a03ea30003c08001250d9f0880260bf188900000480041a097c007e34a1d8003243f66400820843c87000120800c0281b8002a02352c002a02d420005410b588003c0800f250097808018343950000c08697270000a880ea0801387000b4c807208013f9002e808092447f440016080007f08002dd053d91003e9266cc0016081841300046880380800329035f4880ac08e8c00060070e00003636ffb400605e1274001e124368000608056ff001c4480420800a6310d448803c080975b0002d08018080fe750002a08036a3022401f80805cd7000e9481043a40a400d00bc19c04464c7c900012082245d0001948048206ef40006080022333cbb080300800c5f002f508016371cac001e0800b2d027a38800808027a70038a8800a080116f063bf48096,
  0x333894000e08001f30f0a10803c0800a811c84e880101f3218008c08002ab01fd6080ae35dba40100080399503ea6c8242081e2e300008081802a5380033608002ef6dcf64813e08044170007288024080440b0005308004080031d050c2880120868d3700003c8050c66fc4008a08001f708b370800408006df0fa428800c428af0001e53badc001e030fd80036080019900e00480420bb4e80012070fec0012081962b0001e0804a67da5c00040805f6501341c802a0800427ad9fd080302521b000b0083907f0003108012080078b00d4d4804608037d503b1c0806008007d30b4d80802c028138004e08078dd003c648612941f08003008007791f53c882b81739680046072c84000608001914f200080069d9e3c003206a09000043a24980006027b6400f02b0a34005405ed04000e0e7db80052080206300dfd48018032fc4001a,
  0x80025f01f73c80305d5714000408002e308004ff010bcd00240ca92c00500801f67012d54805a0f24b800760e268c0086080205f00461080940730c80050080007f0a5b1880e41a6e600072a836040012080570b00165880120a414c008208011ab1ab230812c0800f0b00d5d880600921be50000188120080060d0114a88032715c1c000c08052eb0182d48036bbced0036c080013704af78816c082532b000d80805c022088004607f7c4001808003f502856c803608011a5001020803e08001392dedbc800a080008908000c512471100360800a39035904801e08032ad07d62881e0089944b000018800e3943cc01062ce98000c67d9784003635eae800300800be95e4958806e02b9e400480800a7b534de4801659af90001a080535d01f70c801c08c1577000024802cadb8dc00120806863008ea8807c080ab0b0007b080080800fb55685e08012131ce4000408002d70146648024,
  0x118df4003c155b74003608003d7017d48800c0800107013d40800e62a844000608111fb0000f88078080044f003c88808a080395b00b6d48012080001d08003470de2b10030061e5000c44580280024080003508000f1584941003008502970000608090020040007408076f10031a8806408004b10165f080f208071ef0035fc806c080079f0128b481a808059b300032480660253080270080480b019278814c8fee40008208001194cd13c80a81d49b4002a080092376f27880c008000bf02548880200800281005f6880540245f000060b5a5c004208101f5000be0815402b638002c08030bf007ae0803a08015d7006b4c801e023010000808031d50006e0804608015bb003354802c080e98300713c80300424f4000c17109400361d852800c40800d790a575084f2080309100605480ea2da008002c08000e50800269012401000a0804d410002f48002305f98008e073a34003e3bf3900012,
  0x8111970008e8800c082e8490000c0802a08003d70144e48018082d62500006c8020024e3c001e0803d9d001cc0801e38cf0c007072030c00d20800ec31bee80808aaa823c003c05b89c0050231374001608965bd000018806008015110a60f88158080221b056998821c9f8c8000840f2098009c01e140000a0805ca7005dfc806c70710c001808000f10397d4800c08132af00039c805a08045af04a2c880180800b23004de8800e0805dc100074c80c4047ab4005c46cea4013e08081530033b08006080015d0b2f4c801c05028c00060a4a00009c5900b8003c06ebb000304a325000020803ca70095e4800a0801bd10011b880600800035061b48802c9665c0001038eaa000de080026501e15c803c081cce700032484a64b0b20015a08016af05034c80a4080187702aab4806a9486f000860801931022624800c093e24002e9d5210008a,
  0xd9942800025de75c0034040854004a1130680018080101f1c7858800a08000e504902c807e0800bf5031de8801e080157f0137648066080007108001b10c44a14084080bf5f00013880a20800b6f006114807e08017c90594488096b16624025a6c1e38000c080013702eb20803a08103bb002afc801e08037f7009870802008009a3405c708082084f4c90002ac8068080363500115480240a94a4002208000c513f8f0806604b654016a321fb00222038fec00460800223007920802c08005c9530b78800c18697000420800c2f00a38480300800bfb01e10c80962c7aa000100804efb02bec080440802231001058802808015c1000f18809eb78144003003829400160fc120009608003df00641480128188b0000c14d5e8008a08002091cb6fc8212080017f06a48080160883b6f00003c80200c6f04003a0802029001fe0806eda488c00fc148ec40024d37e4c0016,
  0x6a854001a080a793000590805e080651100621c80660800cf10052f880260751b40048045c04008e217530006201bea400300804bf700304480187467f4000c0256cc000a08012970543f080124bdadc001a0800a9f06f038801e03b4dc0028080189b00624c800204724801021f193c002e08007ed95d138804208022ed0326f4801e080094f1c55e880444e1900008208000e35dadac814001a78c02520815a1f001b88808a08259d30001f48276043148004608014cb025ddc8018080ec6f001d1c80060808ed3000c308048080030102fb80803008038d7001c2080780849ded0000f0801408004c76551088016080060700536480ec0805e450007ac803604217800123018940052641190001e0801f910011ac80605d033c0084080111501020c80a40800265032fbc837e0a055800180a09a8002e2df9b4000c080bafd003264800c0801723000ad48012,
  0x80292300758c809a08002832ca4c8819a080dc9f000464816c13602c00f008001d3009bac8110080028300e86480220800f4315a2a880aa08021950551fc8196080107900268880120ba3fc006008002a500858c801408033cb00109c80189cfebc0010080acaf000174800e08000c1030da0804e2b1ac40048cbe2f4003a0249000008d41eb0000a08021730585b480420980caf0000188036063324003c081f4770005c48038080203309ad54843243eb2000060c4094500000480cc0800a9306061480700820a550001a480122b2138001e0d4a9c00420626b8013208000d3c58c44800c0a14bfb00000c8030080008301d9ac800802819c002e080033db3ae108074080074f00462880ae381eb40022080125f00faf8801808364ab0000a88026080017500a604812a513a980074080011506adf0800611923404600801df9000c6c819a24b350003002cff00022cc6b4c0024,
  0x800df3151ed8802c072d000048082e12f0009708010080ee0f003390803c080004f03c8e880fc081548d0001208014204268000c080fbc3005860801e3c2cfc000411eca40018cd6f5c004e0805fc50011d0801ea8654c00020800c89027bb0804c08165b9000e2880c80809d27000548802e083c7010002f480062b3a40003c08018d9003a98806c08079ab000ed080de26f46c002c0de85c02b6080035fb2869082d6080b26d0003e4810208002bd1a3f40801a01f514004206a6780036032b1c00067cca50003a080c3e900054c809208007d30667e880cc0327e0004c081179100229880020805219004fc4805a2b48f0000a89c484000ca8074400022601200006143df4007c080057782b5c4801a080326f0023c880540800679084b8080540808e51002948807c0802635009ae080e6043bec000a080c401000c008020080bcb7002cc0805e08006830974ac8074,
  0x6dcb000380802fcf00ce008024080038b133e68802808006d9938c58801e0800eef033cfc804a1ac2180040080049d5fdf78804808000350febc8800e04be5400b40cc70fb0000048010d5b31c00260806781003748801810776800be0abfc3100000c823668378001aa080283f00113c81981aac74008815365400b6080002b06ce8080580545d0009020a6f000020803feb002a7c80640801697005ae480140804fb7000e84804c080dff3000a1480de4fc0c800740848b1d000380801816ecd000be08005f301f44c8026080008b8f72a88004080c80300018080c20456040034085aac00480800c9101bb4c8042080dd69005580802a03582c00020256d8003a08017e118c1bc801e08000a31a2548804408013871cadb0830603689c027c0801db3000b9c81ae084ca7d000030800e080115942448c8006080048100d508811a48236c004697b19800800806a4b004fb88028,
  0x547ecc006e04f000003a0837f450003fc80026f0da8002808097510001c880440818c8900091080040872de5000138801207aba40014a76dbc011a112ec8000a6df62c001808000976dbedc805a080538300e7f08182051224021608011f500a40083a2080885100216480e80858cc001480c3d400540d8f1400220238380006037bfc00260800ffd005d80803a081bfb90001a4804808000fba732a4800c08032170106d4806c08000711805ac802408000f1080011b2401d500840806c400660803c430242d0800c081ecc70004f8804e090af21000024802008030ef000f04807e08000f1080011540da810054080041b017c48801ca546200134080039701b2d8803cd98dc0023a080c8cf00017c82dc0800209020e34826e0211f8004e05ab4c0030050eec000808d0b4100001c802e5e50f0008a0802e010a3d1c80a208019a3156d3880cc080022d0275a0801a080e2c90001ac805e,
  0x8d99b4001e79f398000c15bca00018080064100333080061db77c0078080003508001af5c9ea500541eafa40018570b040006080017508005cb00a2f10032085bf0d00028c8096080136d01f70080180809acf009fd0804e080148d001004801e0832c51000208801211689c000c1a1184001e08001c1009380802aa57874006408001c900b85c80e608044650014d8809c081cc030007a08064080df1f0005e8809208004ff08005fb003bfd014a059a200450080169702d940801015e9a0005a1f8b3400240ee32c000205cb60001c08004cf00bec880540802d6100b64080b408001cd01198880920801c81000eec800a08000433a2d208072037854006e095dd6f000020800a0802eb70466bc8006080001d08002330b1e41408608147bf00124c80400acf5c004232dc9000626e7f2c0052a460b8003808134b7004088802240d64c003671e998005c050b900046083f9d90004748084,
  0xbd05e80014085d25d00008080181e5e90003410639800240808baf0001e0800c080d9a9000d388002b4028c007e08071210002f8802832d4f800365a483c00900805273000e64807acb7758001c0800e6b002e80808c4ba74800400800e8f00d578807e0e616c01760858d870001008118324ed0045c080142f10cd88800c080005913b000801408313550000c8804e080a1a5000524806630115000b808005c900b100806c0a0068001a21d3fc00360800b2301e268802a0292e4003008003d70bb9648034080d5910034d48026460520007603f5ac011c0808e730001fc80420d680800780803aa9000cf880040800239cf6a80801a08001d33c01548048081d27b0013948012080281b000fc880180809da9007348801815dd680018080470f002ca880120800dcd00116c800a080022d01ac7080181f8a2000601667a00582080125f00d9bc81620800425644fb88012,
  0x6103800422e57140030703a9400a203a44000ce0800035131e9c828008002930c8ba480200804e91002df4801c450ccc002a08176d7000ee88042871ac4000e0803be1016498803a080034700641480200800e1d001a3c8088080038b01245c804a02c2a0003408066730083e8800e064274001010ab14003803b0ec004e0808981003b9080180808af1006280804208048cd007ebc818a080026500c5b886200800755229408800c636a90002e35e8e4008c12c0ec00e807d334001e026430000c0804a1d004a28804208010bb00462c800208018ad17c0f080541da878001c36c4b0005a08002ef00ba84800c0910de9000024801a08003fd020ad0800c01cd08001c0452400020344300002a01f44400100803d21000a14806207274800ae0804be30113ec850a08047ed013ef882be0801e07001c1c80360806521001e70803c0559b80028,
  0x2aca4001e02f2e8005244cb2c005a080d8f5000e1080180808ddf0024c08062080049d00b6fc80ac2cd72c0024080022d0b1a448014080005908000617263350018094e98700001c80a84b87a4003a2000005d15bc0803c04b8e8003018b388000c08000c7093210806c0811f050000d8805008036e9000d88802a080026901d77c806cd6594c0016160f800116080029308006a30065bd00fc080ac4f004a7481f6080187700d950830ea40a340036086ab8001e888c5c00222c10d8003008014450460c880482ffef80006caa6040024080085302d0e480360801e4900adb8803231cffc00a2aad250009616e734004e02865800400801af3000858801a080251900482c807008002f90199ec803e081559300023880120807b190046b480cc0fbecc001c153ffc0006080007f4b71888096083882500006c80d412523c032804484400180800c4112126c807e,
  0x8002ef7a585080820801cb700495c806e01b2b0003a082738900096c802424926400440853ac00280800be10038648012025878002a4b876c002a0800dff074910809c080009706bf5880a2081799f001b0c819208024cb02f9d0800e0801549004874806608ba6e30000288030033358002808007cf5f91a88014112e100036081b7bb00046c80e803471c00c20821b390003b08118037b60012e4b878c0370080109100605480440808c1700e39c800408002cf02d1d480320800abd001510800c4a3a38003a0391440030085d04900029480142223ec001e08001993fc6e0803a08010c10054fc8060c22d7c002c1c95f4005208000bf25431080120859c750000cc8038080094f01ab3c800a08022f70006a88080080139f33d918801e15565c008e081064300171080323e834c00220803bf500178884ca082490b000554802803da3401800633fc0024080149f001aac802c,
  0x3079c0036b99bc0003409526ef00001880242f96d00054035bf800541e50400192081f1270002948158080078b07622c8120080065b00aaa48006026120004820927000b408111df001798814424782000041909680018095b6e1000018804e0fc7ec0030b2d904000608004c70052e0814a080228500096c80f0080215b06bafc819a062608004220f7ec002a499ea000280803eb90012f0800208003c702f14480040726fc000208078ad002800805283de1c00da314048001c027d50003c4d6478000c0a4e2000140812f5b0037788058080085315b4a8830608000df10a55c80b608003130049f0815c0340b800ac0800049080011529d181004e053e74008c0da95c0024080051b19a00c817408df0400cc0808be10004fc804c5c2e84003c080009d0205bc8066080067f08008c30023e9004e08024bb0025bc80629292d801ec,
  0x800745007f50800c07609800085a8a6800d25de72c002827ac44002408064db00149483f0020664001408032ed000464800c0a9e94001e080013d010d90801e39584c0018351c5c002e099cd8008601a9cc00361809b0006a0801ac90522848054089a3c00120a0f50001808001df01a58080320801aa704c3dc80581235340050080069d02be14817819e23400de0800a8b0ebe608264088e60100004880ba080346d00ba3c805c080062b0026fc808a082ad9f0008a8802a774214001e236018005a6dcc84031858850c001608102df003348801e080595700f51c80aa0802ce3000e7880283518e8000601c14c000e08017270020f0804c08023bf077448804808013490011b88038049ad800180801147043768805a0802f81000d7c807e080260b004e58801e5f03bc01da084b64100005880ee0801d3900b16c804e0800053d861508032,
  0x8007091bf81c8078043ac4004808003350a07948068080440b001b4c80184ef0a400160815c31000bb8801405fb900054174c680010080177b002238801e0976440008a6b71c003cd70d4400240b0e24003008032170212ec801e08177110001a08034059598008c03b6e00018080815f0103908010080080500e070801a0804255029e6480820c77b804e2074fcc00046205ec004a10000430f73a8802a080118109c3c4800408e7137000024800e63cd000070080002f0f50a080020c88e7500000480a8bad5c400aecd1f5001fe98dfc40046080f5b7000228804e13ea44005ca5f8a4000486ea7c000603b280002c5ed3d8007e08c66c0040080217d0157ec811a02bae800fc080c0f1001f80845e1541a4001624a2180008080728f001fb8800408001af067380800612d6440002d4eb100010,
  0x1103ec013c08017a5074ab481e8b43e14001e08aef0001e0809a8b004234803cbfef0c0028082ce3f0001bc80022dac8800187da65800042134b000ec08003fb23768880280800a97019728803c08033c105457082ee0800c2f048dd481fe08014e30fa1e880380813ad7000158806c082b64b0000d080340800aed8561b8801e0815605000f6c80d208055fd01b07880b40dddc0001461b5a8002408028d902c470801e080e045002a1c803c08000ad08000b5b34d5500180621dc002e0811a230000f0800c4e046800bad7121c014c73445c006c08001a308002dd022d2d00100800f7f019fbc803c080220f04eeac810a0800f07001888800c0810453002050802a0db61c00104090d400300b0e740032080205f00468880060329e40024081567f0000dc806c080a9df0097b4802a08004cf9f044880ca179ba40318c2049c0216098c2800862e68d4007603b1f000c6,
  0x80b1a9009174800804165c00067a3b30001608189b300030c804e0801a110031f8802c3c4b700034080e4cd0002888080080103f2ee4a881786a9a8802341138b0009c14d4380162afded401e21a81b000a60802f830006cc80322042c000400acd40000e021f140078129a640004035f7c009e0800151086ab0806c0842781000058804008001bb8c6da8803808030a9004b3880720800dab028b748034080005308000c502ef45001e0800a3d07266080800803aa501ef20808a04aeac004624ae00000803d67000f00d3030018c06944800f40800851029610801e0e370c0024069fe40006034080005a02d924004e0800985029d3080020c4a2c00460828363000d20802a019b24000606c6c0000e18a97c00e408005f300a3ac8262ae3af80018080005308001c9399e89002c614c9000c408009c701c5a8804a,
  0x8a8a08002205c934000c4c73f400120806811003af8804a08007d3001ea4801008003f101aa9c805421e67c0014084a97d000074800606f0c8004608003cb01f32c807e0906471000030805405f448003208002cf00d58c805208000c56e1180802a08005cb6272ac804208097c3005ce88032565eac007e0800bb902fd38801c760e90007461f3d802aa0df0d40300123c9c001a08011e7004ea0800a08008bd1f470c80560802d9d056ae0800428000037e38d88060115c3800320b0d74003406f47403620c986800a04ef1c8000e02233c003408005150070d480120a4b20005008006a137250080240338080010029028003208002d709ccc480300801a4d000f2c8028560a0c001a090638d00001080601e5b10004e0806caf013e0481928f83f0015031ca9001800b9e70004008016b51cfb90801808031ed003a80802a,
  0x83416f000098800a05af5400060800607067ab8801408008ad003970801c9402d800740805b4b0026f0800c08005c9006c98800491c770001e08009ad00386480bc0adb94002e080136901f80083c2b7a08400180e9efc002408059bd00b0a4806608188ef002068800c081a7e5001a2080ba08009a30c31f480ae7ec3b00268080028700d980800808000d30191f080223306b40002080033b028b38800a08002590ab86480420618f0000e080d6ed00543480420abe50004608012c11249a480a201a0a0003008053db0297c080180734d0008c0b2118003a7720440042080013d01a28080425ae334000e0806f3d002860800a053c94000c261984006e056b5800120804eaf0008248018087dd350000bc802e080485501a268803222821400240800239109d74865a0caaa8005a0804fbb00413c807003d5b40002080007108000c152b231000a4e303c00aa,
  0x8030d1001258801c0c8af0002a1c46f40062330ce800040800017145bf08026032f84000a456090000615240c002c08526e700016c8118080576d0017f4805a07c7e800e408008bf00c30080200801d89025f40816e08c2c4700009481ea0801223023b50815e02d45401cc080109101baa48018086a1e3000024809608000490800137112861001a5728ac004c01cd6400620800d1300265080480800eef48b2c0811e01b42c0044080052713005480240806e95001fc480220800e21007d708032080153d021db480220984480012082a8e7000294806e08024290238e8800a4a694c00c6080572300a3088020073d98004008005812704c880bcbbc63000e405034802162d014c02525d713800be080a18d002304800c08000a7080017f01926d003c7ec1ec000203cbc800461988ac004818024c00ea17adc801f808001250800493011989006c080037709051080bc,
  0x800829002e0480280828571000294808c08010850bc1c480360803cf70029f8808abd4e34003408041f9000c3c8024080156500297c800e076a0800a60801b370276b4802622c88000a22da29402aa0817acd00109882060839f0100042482e608005bf14d8708096081937b0001bc8030080116912636c8018080022d03bb2c804a21b6c000240801bf700dad8801008000bf08000e5086539000e03ac4c002e0d16a0001808023630033308036152d3c0006080c8ed0070688044080183500e7508070089f70002c08000b301bec8802208170d50000cc802a01aa60000808466010000b08016203b8c001e0804705000b28802608014b716db34802a15a438000a02c5d4004a0801df908dda082e00801f4b002fa08086a30db4008e1085880062081a02f0007fc80668964080022080376100095481523a18c001d408005db00ad48814a080187101ea3c80b80c6c8400147687e40012,
  0xaaded0002a081b9dd0015e480380800071024ac4800a08f0e7100004880d819f248000e9e37ec0022080d43b003a0880060804859006bdc8020094354002a273bc8026408117ad00056083f008001c900df408066080599900c1f480040e5bcc00142f0dec008208004fd007ec0805a772074004822374c000e46bfa000040df998000c080092500384080480adc7000560801bbf0011b4802808000971b459c8048080028703da7c80685afac400d0578e44001e2c2f0800667729bc003602ba40000604d3f40068bac1cc00f62056d8004e08ba18d00001c801c317e8c01ec022df4048873943c002e080018d1a11e0805a080089f222354802008097b100a15480220225a80074080062b0251c080ca08017d5006c24801e080040f0068708056198bfc000c0804f7b00062c802208057c5001128800613c91400c8,
  0x4c0d54025c0801d7d02217c80180802da900357c80600f7efc003608fff4700001880aa080028100a33c80480821905000214805e37bf480020081adc700011880300844ccb000058800a11b68c005c0800f0b0039bc80ac080058f05a9fc803e082c780078080046908005a7006d2900040800427009b708048100e000078080563302ffd0801812fea00042080116f3027e480b40800293022efc801808019330ad79c808a5c5b90001208016db27ccfc800808029ed00059c801e1eb3c00016269184001401fb1c004e070270002e0809d61000abc804a83366000f0080d8bf004180828e7ea45c006004f19c04bc0804e190023b4803459607c000215ee40002408000d33835d8802208000ef170e14801288be70004408f54eb000028800a10979400360804a6b001c6880360af554002a0817789001338803e080636d0061f4802a06cdd800a691512c001e,
  0x808e01000d9c803a08001610f3a20805096d480005a08017a50017fc80180806a2b000bd480ae3407c000360807f630063ac801008e28400143769f40018080585d00106c80425b9058000a29037c00601dbdf4004e08093970088c880964fb51c008406644401b80801e71003f74800604a7b8002a08b65d900003480fc080b165007d4483a21435180252080030500e93c80042f157c00240267e40020080312701b8b48018080074f0120a4806c0802f4d0050ec8010ce310c002409ee2c00060800ffb08cf28803077c1d8002c2fa64000280800d8b024cf0807e08006c500c4bc8024080048100bd6c804408096650002b4802408024dd05c804801e08018e50b1b6080400801feb0007e08012057684000c08019b100b754801e08001c908003a100ec29001e1ccf5c007e080062b0061508060539910001a35258c003c0803a2b000c1c81f208002e708003470069e10312,
  0xa34e640082080c311000738811640766c001c08000df71f10c802aa2df500032082de0300006481f20e91e8000652b1ac0042080082380b2b8807c0801529006ba080120a193400600aa709f00000c804a72690802260800493063564809c0f4df40036079c3800200800277150d5880bacdff64009606353801f608008832ff9dc8024252a14000c084a26f00021c80542441dc00180275040092a3a210001808024d9002f6080b415c0b800dc08000e908001a5070d410090083a5310002a0800c0d5d3800aa0802c23001f6481a2088e51900009082dc080058f00a0f88032124b740006080028d08004430160a9005402482000180807d530002b08016449f94003e0801d5d0f34188244080b633000840806e08002dd021b84807e080cac90010a8803c0b9b30001608026050c597c801406b22400220802669000d08802c0815af3000700800c08083d50051b8802a,
  0x80022308002c500805d003c1915f4000a0729c00008ca7f9000b413cc1800be7cad3c016e0ff6f000080800d690030e0805a080539f007dd4802a08002bd0104088006022ed40028088508100003c802608027c10bd7d08172080c6cb0033b482be0626100026080071f16d8cc80160802e9701a568804e0801445003d74800c019d3400aa02e810005e080089f6a73c481be102188008e01a8440020080762d0002d4803a080019989da6880083136e8001e08013431cbca4800c0a4d5c001e596888006008031ed00677880520d7ab40014080058108a944804e360c80000c080204d0c5788801e0a26b2f000014804008325db000084802408007cf009f24805008001eb00d084801e0805c51000a7881448554000162080207d0019e48072086e8802d008009eb008698805204efb4001e080143b0080888024060270000c08012df000d08809c0800f6b01b840804a,
  0x80cdbb00411c801a080031d0164c8842c080003b091e50822e080235900ee0c800a0804a030003c0802a080b0e100513c801208aa32700007880320800d3d05ff3c802a0800e350015b080660f14d40004080ab4d0002c4801a082d12100078880c6080201b00c14c8120080a111006e8c80ae5860a0004cdbcf18001e080048b036d4480540800b8d6cb4cc804408f68c002a0b7748005808003fb21871880200a79480028080077300b418804414cd40008e02421c0018761c1c00361a7c4800662045dc000e080035b017920809a11d9cc03d4107d8c0010080066514499c802c135f7c00420e2b8800040800a310350408050557ae0005208428b700053481ac4415cc026e266478006e1e7d24001008000d308003a1044a85000c08001150603fc8024544ddc00500895cc90000c4802a85b088000a05afb40026d18d08002a08153350001f4803c,
  0xd5408000e080872f004b1c800a0946813000018801a08015c501131480520754500002047e4c006c4562ec0078080017b0236fc80a80816e8300088480365a02d800280305b8001408006f700d4b08012059044004608001c974b6e0802006dfa000a0548fa000325c9d1c014e080047f005d6082de0846f630000bc842008040eb000d9c80460fa9980002095dbc005408def9d000034801021a05c003014052c000c9b58fc001808012cd0064bc8042080039701ad60805408035770008b880121c4a0c003c0cd5540026080144503877080540805c33024ae8807e05ae24000c080240500070c80240800b3f042ddc80341f8d44003c080106903dbe4800e07a63000a60800139078b7c80b6080163d001c58807e08022310007cc813c08001150800167037af50024080062f012ffc803608dd3690000308060145050002a07f524007815ca2c00d8,
  0x802fed002aa880680805bf3000bc880040800bcb3c2b5080020809a0f000334803608008238739208012080254f0042d48142082e2590000a8802c062060000401b348000c0e67c0000609674400020800e950297d0804c08001010da50880984e5bd8003c08000df08000e50bb5d1002a0801b73000bbc8060080bb6d00030481f002ba4c01260801915028bf08470080b89300a39081d20800c4101b06c80120e4528005c147fd0000408098c30009a8802c08075f500277080341e796800260354a400040802c9301bc84807a03194000100196e0002604ca14001e046688000408005d53f6570805c2cf52800040809037001b90804a0812e0500268c80060674b0004808264a10000a0807808086b30005f080280800be90014a0805a080d811000e4c80840f33b403540800371377f7c82f408008e91103dc807a71222000be0800d2b105cb4804208019490017a08038080014b045430804c,
  0x809133006f0c802c0800af13fc99480c60800419013ad88064080c5750004b0804401cb580010049c3800060b99c40032080055d2a05a8803471e29000800800665004b5080280800265214620802a0800653d8fb4c807e0801c7304d07080680800a7f0185c080de190ae401da085d5f90000b082e00916500030099090003c0802653035058810408002410925f08172082be6d0005ac803c080dde90010ec80020800509004030803602431400241865fc00a04a073c010e0800e3b0621c0803009d3200030150180000e08003050c71a4806417148c006008001d362cb2c806e08007cd2b2a00808207bf84001408184130001f4803608006cd08021880360f73ac009c49f474007c0643ec00861f754000ba080058f46f19c80fa091f6800a20800dd300198c83c20800209017dd080166d9eb400787201d40126071658009c0813e7d0003908024,
  0x803611000f28802206690c00a808005030b457c808c02017c0172127bd8012e01e68c008a5c17e802442000003ac3540801a080bcab007a9c802a08008a55cc03880040204f000180800053080014b2a1f81003c03fbb8001a0f6ba400460970c8027002cb6800327b2324011e0a7958003808115e700188880a20800eed00296c8084292244000a08014453a78388060b20ea8001e4b0f3c004e082c20004a08010f100808c800cd9409c00dc081ea01000f848006080050b00e97080020bf17c0058925194000e0a1f200030304040002403d7a8004002eb48008c3694a001fec6ca04007e73470801c808000c701b9e8846e147c6400182d1ccc001008054fd00a8b4800208580bd0000c88022080c88100291c80060aac58008a561294002c061f0c00461d53200042,
  0x802e9301e5b8801e09878400021d3a58000408012b300b1c0805a0801ea100d434807408169fd0006048048080009d036fbc80fa080022d5e04a084d40801aff0024488042080050bc503c4800646e3a8000807f22800ba05be94002208007510289e08110298d80000c7c70c8000a134274006c080059f0038f48032245428002a0fdb04000c0803e8700d50480780f70dc01d23d74a8000e0800de5041f548018d4573c001608001b700aaa080300800449025a408018080c2770005d08008403300011acf2b7c001e080744101a8d08088a27080009608178ed00050480cc08000f10315cc801a577108001694947c008628bd9000a008ffb2d000030801a0242d400480234ac0006080605f0005c08052080b3810028148206220930010008007b5bd5a9080bc027c38000602a25c000c1b763c000ab6d5a0008c,
  0x8015f702355c8006080002b08001c907ce9100060800101025a64803c0802bf90006b480122a84780044682f40000a08002230670d4800c0467dc007e02d2b8000c080032b004b00806608046790006e4802a028860009c080005308000a75b0c9943500a17a9500000880960cc3e01000004802a0adcc8003008000e50995d880a608042cb04e984801208030a901d9288050080013703fa7880dc0801f0d001da0812e0800943a77e2c807c08003c7006684801e08002811e0f30800617535c008602d608000a0800c5f015bc4801e0b503800740807f6d002980801074d420007a1183640052adea8801be76ceec004e0883f00036174e740088080002b08002d71e059500ec04b9dc02e887b7ec00b8080427d00140480301828ec001208010a3004158805408000ef7565d080e605a734006613e578006c55af80003c019928006608003470559ac808208000df118ff88018,
  0x853797000350803c01ba78001606cffc0012097fdeb0000188024253a40005a04a094003603c4e00038301490004008015c1002430800e0800139080035502adf50030085a1b70001cc8028080000b080017f74cc65009608001194ce9d8804a4bafe4009a095df0035cb477f800e827841800500800fd90509d88022080032b9e1d1480e00800fb308db2c800a2f0070007e08002bd0fea0c80a808b4e89000084806208652090000a08142a0284c015035a24c00209d849c0018116f9c002e0802921005cd08020081bbd70001f08058164f400012080142f05f9648072080055d120558802608293bd0005b48084241bbc03de080074b0186e8805201b534003205fc60009603b49400b8080738100020480560848023000158803c1123a000ba0805cc30003d481560803ab70126408028080083f0633f080381d9a80005e0c8cac015008028db0925d48054,
  0x801327008780807e407984001e08a8a6300005880c40711c0001a081a8d90007e480640803b2300111c8032a83d600046ad4d1400320834ed700023080d220000079270d4806c43198c00460800db72dd8a8803c080269b0a7eb08090775530000801cac0001c08015cd3068e881460f6994025607203003c8333c4000640342d80012080975b0003248092080115f002570801c4712e8005a019ddc0014074f74002406ff5c00240fb344003c4bd5c4001008001af022b3c8030080049d146304800e09a4a80076030ad400720497b8004e080008901e08480480800061080007f04926d001a4292f80030743ea80054080587300a0c0803a080154300f564802a080017b0663a88188080138700852884680805f3b001bc883005903f8007079b4f8001e39666c001208011a1033a68800c08410ab000240800c25e948002c,
  0x300234005404b9fc009e08007e10066d080b201a124008c95ce34000a08018d7002fa0864e080034700c714803c08004e11a6e44808408003ad00c08480309b2a04005608045f7001f48802e95307c001e1cdb20002408056ad00034880c209ebfc00060de4b800361ed06c007e0c062000125fcb240022400518000807c6280040080b281004f68802cb065100034080037107c30880020800119010d2c8160a86b1c0026962528000c08001c108003b901be810006116d04001c0807b2b000f848060100025701d634801a08192290005c88004080128f090e40809616761c004440f24c002a67317800d20813f27000b1480100808867000474813a28c100017208163990000e4813e08001510800329012c610008100003d25b110801e81b1a40066080be5b001448822c2e29f0001a0f4aa40022d2f79800b44316d00068,
  0x800c5b0f1bfc8018080159b0361bc80600800f95044514807a0844ab9000118801c092430000c08001f3017778800c08026c3000ba080300804b3100474080120f104400200632a4000408001f702841c80ce08060d90006b880304c161800283a0788000cb3a6f0000e0803f3b00c754808a08004cf0fa540802a40a05c001c10b384003c080834d0002f48042080042d00da5880542dda1000088a520000180800f430256108036490ccc0118082761700062480de99e41801b608009599582cc81920802ccb001f68833e083940300008c801e04f010001c080041b0100388018b88d9800200809995001718802408002330544c0801208002f9011c0c8066080035b345c10808a1cd95c002e139aa00026073d7400100240b400780800097080026901c6bd007e3112c8004a805954009c080026b029a1c80ae15d9a000160981fc000e08900c50000888022,
  0x8031b100093882f80800943001d88800c08152a100114080200c7900001c2da9980048177df80018cab8e800ea08011690084fc817a7d58c00090080050910e8a0800630a05c0008081b9c001e03e348004608339290002048050080009507e14c8006082ec6f0002b0802208389b3000714809009489c002006c90400d80807b3b004a2480a2085a2650000588166100000db41b6c80d4093de4031c02433c00924086f800248eefe000120803e5705de8c802a083cc3d0003e880640800b3f958620806e02b1ec003c031204002a080016101c5588016a958dc0030086445d00017480420800aed0617b880782721d800540800f3101899080b0096d65d0000108022080038f0989dc80e6080013d00fe20855206481400040800377012e7c80840a7b5c000c080062b056cf4804801d3dc001a080028317cc30801c0fe5680054080bf8d0009308042,
  0x80013d2d11f8812c088146d0000508228080067f015a608282a488ec011408009050a4c5480460283980030080068500b44880360a1d5400022bdb18004c021fc000140b02e800223c9654003c01c95c00367f2f9000140802abb00c0c88130088ff8000608000c10b4a448024406dc400b40800d85001d1c802408006f711e4dc808a08005a7013f5080060875331000024808c14119c002e080d45f0022b08032081fb3100008c80220245e8003802f648001208064f7000824817e9a7ce801bc08000d30211e080500804409003f8080362a45d4007e03c998000a080023301c3d4801a08de6f1000050812602a7e40102048c80008e08004e100921c80860800ce5001538818c080112700bbc081c8080012501f130801c08105cd000198800c0265200008021b50001005007000140f2848002207f98c002a08000b501e2d08014,
  0x8002a5007cc8803c01b7e00042080058105271c801810d06400060800f0d0322e08096c3ee2c0014194624001c66dbfc00080817aeb0002bc810239dac0005e06a974000c0801bd900771c804a0805f9901bba8801e080340f001bdc8034089be1900003c80483559740006080105110e5e8807811e2d801b093433800c00800161425c28800c080017501aaf08486080135d02499c806e08a633700008880423bd5a40060080004708004a90c6a2500100802d7100083480022e7120000c020398000a07d6ac000608030e5018b288048080036d00f4f8803e23ddac00305b7af400525aa45800742820d000dca6a38800262e925c00843161cc002a08000530800257039b51004622881c009e080b52d003ea8824c0802831006d7080220f37ec00020802a6d001618802e08087c5001b6c802c08093b5003b0c80246f304c001c08111bf0008dc80b6,
  0x7a57880014081424b001270802a460664017208013872e7628810a0577f402a008d11c007c0800a9fc5e3d4804202acd8002a08016f90c9204801a0800883016f00800a08007375f77bc805a08026b3013b188036d774bc005c0804bf700c2e480a6a19b680084209dc0000208004630213448036157490000a0d23cc00900580bc00242961e40086080085f05a18881360800c41131a9c80440805f5d0102d480b20805da9017df0804a514ccc0034080025101731c81d0082a289000074813208085a90063508114080246b002ff8838408011ab3c1f40800c0820a25000088805206a5e400180e0b740006081395d000288801a8492d4008e0e95f800847d6010000613824c002c0800dfd001a74802209a3f6b000018809c0800be90838508008029200002808002ab9d0c508012cb7384009e0256d00016080037108004a3007e55000e080d70b0056d880b8,
  0x834fc90006a484507c7da4022c8958b401100801ce100115c80420800301d9b3288004b9a15000786f5700001e08001cd0093fc80300806863001d4c804e0803941000b28800e6824ec00100803ee700ef64802a110508004805afd8008c08003d700e410804c02581800a20815dbd00012c80802c01440042025d9000d00801f910307b0804408000f1062db8801c0809c970003308014080668b01458880162b938c00484507d4011408043f10271ec80cc091824036c08013ff027a5c8144080197902a83480380807663001cc48072034888009c080103f003dc08048bf63f000308b81100010080bbf70001508072091ce51000024805c029d74001c08090730016d4809c031cd4004a0bf2f0001601b59400a413682c001208088370005d880660800a390035ec802e1c0110022420be880060080009d08001a50203f900540456e00034,
  0xb56cc00662aab400004176dd80032080282108cc24801e080365900a018804630b9dc001e08016cf0a62908014c1b5c800040800283006660803e0801df900220c803608030fb000ba880ae0802fdd00918480460800f07322dd080140800b6f1751a880b20800043080067f079f2d001e0805d19015f18803e3837340034080139d00141c80b00800869003ebc803401fd1c01dc23e07c00c4090d1a900002483b4145c74005003caac0048080831b016714801c08004070a36d480060805d3d004140803e0903117000014804eabce38007c08057d100d710802a1000d400ea080007f0c18d8802a461acc00620802d070591d0806008140fb000fb080045ccec80032080913d0004648048033284000c67147c0082080001d150c7880200800b7b0057c88040080493d0005b8807855d898001a08001fd012dac805406be840046153300001a0800b03002764803cbd24d40060,
  0x804219015e38802808001670539e8801e3421d4008c08029050006ac80480800a75c5c7a4804e0801565001198803c17894002228c23c401260800851002fb0801003b490001808000c5080031302772100480800c1100fff080ae0a64ed500000c80500beafc02763a69a8006c08114350006108010080008308000b505acf1000c084224b000078800c081567f0000c0805c6175e800061ed8040070080213503f4a4805ab95d58024209d27400a0c694a4004408032c9012be4801629cd90002a0c737401e24dc408003a19f25401401894f4004e080002905a578807023a1f8001e094524003008009fd007c74801e0802047070cb0804a0803ebd00041c8006032a50002208000c5080010d01c6a50050799f0c006a080017f017e08810e080153700191480a20800329013ed88044655310010e0802e0707a06c803010e004053e0838233000078806c0801343031f80813a,
  0x874f7402ee080002bba358880300805461006378803e08029a101a7ac80480f676400120813f8006c03e38000840802b8d0495e8802a0801b470014ec802a0a94b0005eca13dc00480800095031b3c80f27a8ba00060080035508f4e0801003c240001a080085d007684801e08002a506ea508070080461301f9b080383d0600002e77ab1c003802f0e40078067ebc005208058bd0013208050080cf19000d00803a6b49b400aebe6dd0051e08002b304e43c80048360f400960801093034d40801408001b1a599688034475d10003c080015b00f348808a4712ac0192080064dc6b880806c0800c89465798803e080230b0088cc801c0800295005afc8060211b2400501abd6c00180804f8500b3a4807808002ab005f44800c6e4614000ccf11d4008e01db9800a808042910007688014080e657000c50800608020510007f4803c08007090724dc80d2,
  0x951b230000108652080239500099c80fc080528102361c8002051410002e0804d81009dbc803c080191b004a4c8014a7ce8400040803f67008b5c802c082ef3d00004c806402befc00f20800185080061f009d59001e08000e9033a0480460f780000200f184000100802b6d001b60800208ddf7500001480580800ed50015e48002605c98001e46094c001808002092c5f7c800408005a701fcec807e080006b080030502da69003808020b9001fb8803c083dbe30003708040081d98d00051080140827c05000148813c5264d001880800c9d0040a0817208020650711b4804408000b51e0334803c019dd4008a02fc9800f00b5408013808000c50800443066969000a1dd33c000e0800e9b00759880dc18e91000e40800b230082688008401de800c6080050300f6c480660801763243100800a0852a6300003c805430ee7400605468ac001e08008a5003f48800c0804577000e70801e082aaed0005f4804816f14c0150,
  0x801cc90d63d8802e0800293027654803808173b10007548058080013321a1dc8038032f44013c02a66c001a0808be1003e30801c080033d009918809008013f9000b28808c314360008208014213906e4805c08ead1500005c802434d474005809b8cb900000c80f2826ce803be080116907dbec800c230a3c000208001cf0bbbb0808447f7f8001c09ad7000149faa98000c425fb0001c0800161163338802a0800cf700306c8032082770700008081d208001b75d4ddc830004458c0020029734004e08001b714c50080340804723000618806608024a1006114803e081b300018026ae000060bb1ceb0000048006080c0f1002a588058086a9430000a8802c08014b707d600808209f268b00000c801a095cc8001e5fe8ac000a0200b80066019dac001408019a90a61e4800c14f78c004e0805ffb00d9d0803a04b3540090090ecfb00002480d2048c480014,
  0x80599f00773c80060226000012088cce700007480040df6d4002a080118118ca808018080020b01d4308020087a7710000508034080e22d0003d880420b81ac00fc080030500783c817a46f518010e12303c019a0bacb8009a85022401d6043298004e0843c2b00006480301687340016080156506996080e60ef3bc0036029c78003c080079d00481080460809e2d007d7c803c081432300018c80240801f49000bf4801e743cb8002608027af0009d480040800b6f00db3c808c78f5e4004c08070e50063b4803208002dd0091c08016321f540014060a54004e0802f090011f081180542a00108081aed30004508368080727701664080400802f4102244080a405d938002808003cb1cf7b8806c4dc01002580801f0f01c3e0803205f10400a22a67e8001c2745c00098c321100030228e90003603cf5c003a0800abd009f308014,
  0x1a5bc00620803b5f002e58801208001990111ac826e080041910a9b8800c38fdc0005a062ed40008670eac004c0831c5d0003e480200800af3010cac800a0a9dd00026080259f002174801e08025cf008588800c26a2f0009a08008f50054b4813e0ee2c002b4080049d0144c8824a080250700201c805c0800d0f0065bc80060804ea103998080180800d4f1ae0d0802e0805c3900086480740258440046080016100af80803c08d971d000018804e0bad5c00380805dfd00649c804208026350413a88022080062f01ecb4800c026b7400bc16bdc400a0081d2790012cc803208006f7008e0080100800fd30020a0800e023c7400460802923013e788032080cb5900506c805408004a34f3394849208037f703deb882503ba04800725de3ac00380802f0b00d51c802811823c001a05d250002808000672466c080bc12b10800787a4d7800526d4a0c0020021be40174,
  0x80748d000ea0801e44de7c0012086d6430000c08008085ebf10000508016080016f00c12c800c086be9700018c80085d338c001608038cf04599080a8080003b08000b51e4f21003010fe0000680323f0000a080010f0800355014db50060080025913fbb4805a0828459000258818e5990bc00840805ebb01340c84b4082f8cf0009e48080b4988c00880877c8300005480683dd954006a080036d0a9ae880060620dc0026080ecf30001d0802e37cd1c0024080044901790480142f90bc0046081306d0003188054080d16b00141080980c72e0000a05742c002ca90d74006a08022670a64a0806c088294300004880e605165c00d6080007f08002f901d3110098080004f3b24208102080079f01456c80583483fc00aec9945000600800b8908bdd0806c08017c9017f2882ca08045ad01b7bc802621b67800300804db103ff08803c1972c000360800b9b3ce4048184040f74000e08e999f000010800a,
  0x8000ad08000df18b4d900c808002f5163ac882a608011c5001ed4823e1017c0001402aae8001c0801d09008520800208b334002804f9140080080c6b900373c80040800c730028bc80363915a8000c0800025080006d658381002a0bd24c003e3ec3f000400805b7900945080600e5d70000613743c0014095de1f000014800a08238c3000258803c1f527000489fd32000120800c7701fdc480986046ac005880bf74001e0800cfb004920809809c43000b20802c09008b748036045ea00080080250100436080c6082737d0000dc801c0807ded00072c8098080015b02e96480900d33e4060c08006a300734c8016091002f0000188032080072700ab64807e0801a3502cc68802808004ff005988800c08004436eacc0800608003e5123a8c800c1227e4000c1457c4001201de2000542bd0280062376334014a080415901d86081020815c7d001dec800c080028d04ab948052,
  0x1b246c0092973e80002e02db040018068ab400380806157001aa4804008007ed00faec811c0802f510029748046080191b148740816a0805bfd0191cc802208fcb8004408bc4d90000208034041cb80072080341900767480381c3624001208d1c0002a0a856c000a082c7f50000a881146252f0001e05175c0008080991f0034cc819c080141b008f3481160800a6f70d080828c6257280068198968007609c2d6700000c803809187403101df2440020080bd6b000a8480421d6078000c080f5210001c0801c08002930aba68809008059ff01e498805a08006550242f480500800607c22e94800a080014b090480803c297798001a086f1ff000154801e08acc8001818528800042a06600074424f58000a01eaa4015c0208440042019b7801fa01c7a401c80808c8900042480040800c61473ae480380800e7114b07c800a,
  0x5e3ce8005a080e869004bbc81ea080ff8b0008d082cc08002231e077880e8172a28036002be480008080eac5005dc8802485df300018080006d1182a0808407245800069f0b14001e080006108000670cedb1001c03dcf8000202a904002a08019a30a9d00806aa437fc005c08002510086ec801c0800683109a048002023708002a02db5c000a080029310a910800c1c24f8004208169a500021c8002080a97f001f70803a0800017080002fa76d55026a08d579300001882760a2564007288dc2800380804549000f5880cc08034e10698f0804804a980000608450490000648054067a9c00062713c0004001aac000ce082f2a5000154801e080187f256048802a08050770005fc80b2378cf0001208005930800599002c650006082644d000480803808008a5019a508070083deef000330801413583800160802141024ffc8008080080f1eff4c816e082b96900029081a80304e0007e,
  0x114a3800503faa38041408a47002e202047c00582fb2840060080115902e97480241653b40008075a0400900800257700f84801008196f700036c803201e4c0000c26f40800040810e8900036080249b02f8000e1ac3fc00185761040006080004905c0008040080079f0514808036080804700347480240840651000414802a080071315ed48804e08011ef00af4480320fdb58008e2c16cc02f68777f002c808111b30005a0802a081d41f000e048098080018d015d3c802e08007610f6900800c08006530051d8803c1c7250000cc23dd8027e08b19c0010080a4d5000444801a058ca80010080003d0902b880849451e000061cfefc001e2b4628001403f590000c086951100002880165ec62c00981fd594005a0800683010828802e081a8cf0000b480a8080006b08000952fc0dd00360b7b70000207dddc008a,
  0x45a3b000740809271009d7880360800305008aec80287268c400e41eeb1400081b2b240006080296500290880240d9b2000400800251036660806e57922c00942d42e40030350214003e08061ff0006808016876564003208108cd001c30801c080184d05eed8800208001751522ac8018373d44001e0803fcd000958802408006d9009700800a08022f700a4f480424004e80002080163d027a0c802808006ad009fe48014daa464008e080090704a250824830164001ba080766f00c86480fe08002b3067a3080c60800a750020b480a82290fc004886c8fc001e3f4ad8001c08007cf00ad70802a0802e6f0628d480d4080fb3f000b24804e080bd41001a78803a08000e303e10c80c2024260000a08069e500032480320adfcd10000088072080399100339480281b6bdc00cc17fde4000629cd30001e08052c003c080124702a144800e080044903524080c4,
  0x84036f00055080ca0800c833ec904844008056e701d90c801eb75de0000a5ac3b4004e0802af100c450802a6b277c00142ffa1c000c2631c4001c08003f5045dbc80080a27cc000a1800007080006b32c101002008044d703304080400800823002ac080082a217000a20800e210272d480043a55940084311dfc003202db18003008021e5118d38802e080238f0010bc81fa086004700002881846fd14001dc0800e5d00144880a0080021d00f3d8802432898000080804c93002f5080bea6065c0180095a3c006678f55800c80801253001768801e0801bf706b16480280821e450000fc802c08006b9004dcc800c0800d1302b08480340c68dc003867ed4c0006516e080018a5f038001e0806e7b00032c800c0275ec003a0811b310005408002327fbc00700a2aa40048080051504abd4806e0800853003b5081a8cc3d200086080050b64ca548532,
  0x800d5528632082cc8506a80070d0eaf800140800a750015408072080df5500043c80c4083c1b1000384811c080247d001f6c816c0819a0b001974802c080c27b001844800c1236dc008208024790283b0801204d73c001e08029470a5450805608004fd007ccc8022080037700be8080320802225025eec8028081bc77000084801ab97ba8004827fbc800d610ab8c024008002690087b481446cd3a4023409003c00a4aab3dc004e080218514e588803c08006833c857080ea0804645006f748090080062b02db24800608009ef72eb30807613f74c000c0d263c003008ae769000084803e295070002e0800065080007102790d00de3d8e88008a97dcf40002041d80000c080083f1539b880120af304003c0597ec00a60801ddb001080802a13679400bc080033d2647b48072083358f000250801608011ab001584830208009e30363e080461117ec0024087dd4006e,
  0x802eeb0006cc8012034f3800600800a49012f78802c080279d081f70806601cd2c000a1653f000207c7c30003a0290f4000808059890005cc844420353c002aa28b1000340adb0800063359dc00480803067006b7c80244d5a4c00060801e8f0014b88018105b8800420f294c004a06613000ac04a2680030270eb8015608004fd6444fc800e0802d1f027850802403eb48003c0800265231c70805a08007cf0064dc800c8bb56c001e4fc378001244e18400dc0800067072e348096080033b223bc0839c0800ad90073f880f6081a97b0007bc801e0803ee7006ea08044129ae800dc15c120005c0395a8003608005b3c8858c80240839c410001548022080017b014850804e08005d105ac3c805c43fd9c001caa4474002608167ad0001b880166be9a4008c0809463001eac805a0802c23021620801e0825d810010248082,
  0x80016700be708174080283105f708801c148050005008005f30209f0800c083b6e900039880220ec184005608043a9000a788034104c400002019714003a0800aed00490880c00803991030fa8804e08004c702baf480140e984c00be08aa819000018826c0803c3502c1b082d008007eb00bbf0824a0800ae506afec800cc47b74000e08032630011388042080060d0030348072080065b080074b0025a1000a04f35c001e12fff000bc0adc98000a08004d50bc334802a080782b00165080380802f4d031c40802265b28400322e63b8001e6ffb0c00102b311c006cc6e61c00200800b0310c4bc805408287400884fb7bc015640dc40032c08004cf17e8888018080332f0007d8809c0806d7f00298080f009386001bc080019903a50881c8080047f016d388004237690002c080040f0218c880820958e19000024808c08090af0007cc80340808fad00d5b4801e037ba80006,
  0x2abbc008a128f00003408003df083e38802408012bf0089d0802c0352e800fa01d244001a88f9f000540802b3f000ae8851a034f44011c0800821018a04800608289ff000410801c080549d01381880b60802c57017ffc8016080ecc90003608062390cc4004e0809b2700b98080068540240018084b3a10001ac80de08000672c53a88022080bb6d000e94803c0f341400120305b800120830cc10000b4803e0b7f58003001c048005277f0f400c00996840056a37ac8005808002090f9198800e01f00c004e08007130027b0802207c1c400560803b2300a280809a2a15cc0026293500060408009557cf248805a0800a7b0027cc804e0801d7b0116e8806e9045ac006402a24c00120434a0001a083425500034c80581b19a4002a080733d0069d8805a0801f4b008004802c156c2c00660805803021a708016025a4c001a,
  0x800101d508f48002080738d00e620800a020ebc000608002cf18828080020800d0148d5dc8096080061f04ee30800c08001c10c3998803a080006b89ad8c806608b564f000018805a03afa4000841422c00703d185c0014080580d0005ec805a0808ee70091b8801008041930003d8809c080722f014e20800e081589300038c80520800751a37be08036083470300017480440801f970061ac80ba111d78020408014e3006af082740800dff002568800c08077b90009f0801e0831ec1000054801e0801039036e58801e080010f080013d0745ed001e620100006008048a101644080d41939d8010202aa1c01983365b4005404c094001008009eb038664800e080047f003380801c0801885001338804e249aa4000608772430001208018080e749001ad0803629bbcc001208001a5014820808c0800655010798805e08035ef0017dc814408000ef012dbc80060801b2f0010f8801808000610cf16880021b1304000432ea040014,
  0x8011d700558c801408c6b09000014800435e9ec006e080cbd5001408803001e0f80006022154003c097b27f00001c801002312400741b4f7c006608000470659b08006507ba4001e080789700e79880640809cd700024080a42c7ad8012a04356c007a082d17500053080460800dab014d9c8578080238f00188c803a024cc0002601be5c00ca1c4b2000440809469001cd88078080f8630001e881741bf080004e08012b30c10dc8004080031305eeb4800206a3b8002208002a100edb48024080300100ac5c802416cbb4000206010000701ca0a000120bd0840042080917b0002e880660886e2b0000b48032080035b4a3788808408004bd00584080466e09040042082ed9b000270800c1c225800300801021004ba8807406c310001c070b18009c08042530043e080b00801cc90458008456080043f007d84826a4b65800094080049d01b648805a,
  0x80002b1f0698800208775c100002c800a080df5b000120801a082ba0500076c807608005ad169f8080ba080df1f0029dc804202a198009e080127d002f8481140820651000644806a03813000e4080033d01cff880f00800b57002dd8800e2fb88c004e0804d2700041081a808009eb019c2084280802c87093a1080f0bbcc30001608002651f20fc8002458d40002a08017630714148012044c6800281200d8005a0801c9900258c8026085448d0000c880400829b150005b880260800ef90018ac806008006c5003ea4804206d9b8001008023e3001ba880020b48a4004e080312d02fdc8800c2c8f1000100832567000390802c0320d800289ac4e8005a080115900cec4846208001eb00c81083da045f4c000c7828c4001e3df768003a0222540080029614000a080328d0009c0801a082a2ad0003dc801e1ea6100028063000002402c0880018080013d075d6880ba,
  0x80023b037290801ebe3d4c0014081e4250000a4800608024f5006020802a08091ed00107c8046080035b06d3808012022f2c00b60e8f300048082918b0004a080d80800eef0062b08004209ad8014002669805329af734000c01c8e4000e130e500016080201b05c3dc80140b665c000408045bb0254dc805401cbb4008409098401b2234f20001c08019cf0008b8800c08006f1002af08086094c9c00400950fdf00000c801a0807db7006b90801e0c53fc00426cae1000402ffeb001280d3e8000300aac60001604f284005401ca0400060812227000cc085900800d03408560800c0ca288000408003d73f9c008036aadc0c004808012473217d480260801025004b38806408013ed000bd081b8080099b1ce98080de03d7fc005208001c900ebe0801e05b07400023bd520001c4740d8006e08003a900617c800a,
  0x19fce00024080041902f7488002080013d00b9148012054fd0000c1a6dc8006c080006508000c1558801000c08043b501457880ee0b3ba4005415f42c001a2c81f00048080064d00fbe080ae0800281abe92c80c6080002f279dd880be061cd400840a3198900000c806208001b70093b0847208006470030fc8176080067f034ae080769ab5f4001e01c578005a080377f0058a4804406055400300848e7d00009480540c340c00160a63f800383657b80022080020b42c89480120800fbb00fab0801208080ab00ae248026080098f1671408048080157d0626b080480545200016080289f01fa64801a08002cf5602c080640802849000708821c080033d01e3c08104080010708002810476f9006c0423e0006488513801280800ac100cf9881eaa35e7c001a023b40007c08000bf014b08802c04e970002e11c3ac003208142630021508022082599100105c807a4bb0180214,
  0x801543000e7c801208000170b9a00800e1a3d4c004208000c7117ce0805e08016f711b0ec80060833bb1000168802a0607bc0008968d2c002808000e50a7d3c806805962c002808009350180e4801e61ddd8006e08000892009ec8046053d6002e40800bcb001868814a026cfc000409ff78f00000c80380802a4f069ecc80b8080435700036c800608001991197f0801e08083a7004adc80da0822a75000620803a08004d521924c801e0800469003ed0801e0b9c94001808089230007d4802c174854002408000c116f2048006080007f08001eb1349f9003a1ab73400324f85c0004608040db000e1c80140800509b02b7c802e08000a305cd9080180800259006f0080ae0801ce1005d3c803089907c0036080016101f2d884500828d803f669f05401026c8dd800442695c000061e2aac006a08120f5002b20801e0801877025314800807076c006008280c70001e48036080675b0013488004,
  0x804ccd00091480060800bdd04d2e88042080149901882c801c0801357003e64801a080049d0fb69880dc12e5200024081680d000198802408002bd02fc10802c0804efb0119f880c4080366b04f290806e06a2d4001c1059cc001e08000950b2aa0822808155930000f0803c2fe24800120801343070a64800e038038000c0800161070600807253ec34000a0800035072408801e1257e4002c080e90f00349c8066080179f007168806a0802b3d01091480fe043c58006c0800115071000833001e3e00258082399f000890800c080013703ae58801e0805e39000b2c80700801e2b0ff09c8038171e8c0022080017508001b7015ee900066b430c002a0803605000438801208006b9931554803612e2f8009e03c26c024608009c709f85080c60678a40064080019937986c800e080401b0072a0808205cf4c00060800acf0c3ff0800e04091c005808074b7001ddc80440800971004b148022080b7050004f8808a,
  0xe4168008c2a79a0003c4c39d8002ad2122c001e0803dcf006ed8801c0804d2f000c6080200800af355cbe0804c2ebaf8004408009051fa8408004061b78000c0817153002460801a04720c0018080e135001dbc80122330c8003008001b10f27388076131c4c0066100000b080007177ad8100800802c1700088084c00803b9f00120081260801bbf00e52c8020080028100e894805a080011900e9c0803a15207c000e0801b91002fb0800a09c36c001413e44c0042080c96b0006b080486202a0001e1bde4c0054080010f4d35c480d608065c501a37080380800f25002020802e0809743008cdc800e08024a10502488006235e4c0016080181d041670804808002e3007320804a08d55c002a019ca8001c080019902538080787bf63001ec080023324c228824206137c032e08c3ee30000488042045fe4001a08055b101286080300800e3b03224080420804a4503ed7c8054,
  0x2cff9c00f00800bcb0027ec801808007bb27e60c80040800683007524803e0d9558000c07a930002408019ab007cb8800608003c7008eac800a335178001e080357b000ef48008786d0400123f28e8003c1156c0004608005d100d41c801e080d4e700016880202be7a8008e0810d23000e94803c08008cbc047f4807282ddc000680800065033170803008001c1026390837208000ad080014b061985016001b66c000801d7ec00640801a2d006804802a9f144000445cf5b8002e08002ab12ecf480aa5db288008e0800c8302718c807a107fa8008808af92d000018805c085f095000050803604634c006a0800241054ab0804e3f2b74000e02ff78000c3654e0001808005d133ec90800a0248f40038278e3c014801ad6c002a0794e800560803f3b00526c80dc3eed4c0072730d4001320800257a96014832a08645ef0002588048,
  0xcbe3000780800277172dc084140804d41000628807e0802ec3005dd4801c270dd40006080010f08002dd0ac3f900241e4470009e9f0ba4006041c0b4001c8d8b2c003c080017f3abaa480420800b1b43d9a080960ba24c002a5ee2a00012053094001813599c002a080004908000b303b1d9001208010c110de74802608040a30029188016078bdc000c081cc2500018c800e2d16280004c2b56000a2080260f07a5ec806808016d900b0ec807008cab4002a080122b0015488012438e4c006c08019fd004a9480b6080133702f21080a2080002b0800071d6b56d01a20800407008a48801408000e308002e303bb01000c0801c2d1ac338802e080018d0bde7c808c08012470703cc804c0832aa30002ac80a8080233500093c812c080c70700126c8002059810000a080430f00036c806202157800a2080f0710005d482fe0801093006018830608709730000e480ce05591000220510b40012080003b2d67388026,
  0x1bbfa8034633492c000c08047390444fc807e08069830116e880180770580024080023b035700806208845f5000034800c08001250140148046022038005c0802e33001d2080c026aaa000e40800407004798800a2fd8dc003008072cb004ac4804a1f5f7001540801d530014b880240800805084120807209989401ac08000a706eaec8048080027710693c801008023450077c4804408c9a4007c4024d400ba080052f021cc080020800b8d00161c80820c712800143241f0004008025430073b0818c03e6e8032c080121d01cf60801208008cb2caa9c80227b4d5800269b453c0064b85d1400c608024170245b8805c680a200006080017f08003290211fd003c1d62ac008e031ec0002c08a867d000038806408002f9005d60803608000610872acc01a0806b95000680801208032ad00073483126184280040c2f59800060451bc001a8af4180024,
  0x5bc0800062029d4008408030910661ec80127c227000cc0e54280012084bf400200c4326f0000048088041ba40030080534501bd2c803e0476a80072140224007c0803b2100165c8090080703300060c801a0916d8003604dbc4001e93cef0004c041508008656db9c0280be274401040e462c01480cdf8c005a08000c501e9608018ba4770000e080f6670002ec8016080e58b0038b88032080013dc7255480180840ba900041c806401cf14006e0bec90001c080187701d98880661602e400060800713001fe0805c080346300cb388028081df99001488800208306a90002848006022f88005425b3a0004e71c52400a62bd4a8009009d15800f20929d4024405301c002c0806e9f001f6480720823f83000490802a03f26c004219241800760253a40032085569900005880d8,
  0x800fad20dc54810a08012c10127f0801808050290110c0803a080033b0069fc803c08381d90001ec80300800b5100a8848012a32270006626fb74000e080045d012d288010080011b05bc98807a030394002a18e500007c05005800e615130c007008045a300558c81160807f610021d0807c358ea802646e0610008008003f104765080840a5596b000008800a080058f002ed4806e08002693a7fd880281121e8001a082f6650005b480825ad2f00176aeb42c000401e54c00fe080bbc9000200800a27e10c006e0e45f000302c1b90008a080269f00763c8022052fc80078080121f1a1a9880060800c31023184803e02b2a0002208298e50000cc80240805b87000294802ac0ab00016408000670800481038a59011e0801073066dec810a08000c5238ef881fe081b5e100193c823e087ad53000030801a086ca5b00008c8034084992500008480327b7010002a3c6c4c000a,
  0x80674500073c80dc080051b05fc04804208003fb006b588066080d033000ad480140bc0f2b00000480060800cbb002f98805467b11000de4d9b4c001c08094690013d4801e0801a170d9a4083ea43bec40018176fac004a4984b80060600bd8004803d798000a61dc1c004435d7c4009a0d831802a01af7180006041d0c000847e7ec0010080181d08baf4800e0806779003eb080480807393003ca08034080036d011ec8802a08001a30212948080080025101286c80600d7374000c0801f4900100481440806d0f00104c81ae06c798001808007b500cca8803812b25800420800527216d6c804e126298001802ed6800fa1b318c01b8204ebc025e08016f9009bf8805a0d4dc4004608010a50f9b5880d8080d957000408803c04aa30004208006110c6ffc8036024f00001e053cf40060080e9e7000744803e2c3f980142,
  0x8009f70599c4801e02a228005c08004cf0067c0817e022bfc03722678a0002c080279b0067a88070731bf802600800b23002038809a0a70f400600801d350046a4801a05a740000a1a586c0006261f60002010000e300fca080120b0a2c005a08aa503000028800a080064103d98c8066080062f0e08688020081c80b00177880284168c800620a9004002a08000df024700805a029674005e08017412a2c10800e09984401020bd97000580800c6d12bac08060478800003c08022870199f880a408025b10febc08054044e480006727dd401c80a5964004608008e906a8f0801e01e3b402ca0815a9100066081d60800a7fdbe80c802206ebb0003c0297d80038080149f022cd880c4ce3dc0004e0800dc900381c800608022210d6b1881467284ec0040333f5400b62f58a000780aef1000400f9570006e,
  0x451f5800d20494d40010088c7d10000b480328421a0003a82d8bc006608000ef01c02080c0244620001248ec3400260ebfd0001630000056772bc800c0fae54001a0860080016079c5c002c0800f5900bec4801c01bda40048080002b080015badb71d00120438480042072a8c000c45bb2c000c0f74c400841bc95400120800d0f040c08802008b1c17000098804009e32ab000018802c3b95f0006c2f87080028080d8a100520880b408030a300294080c60809f3700194482660229880060572398014a10003010093f483244fcfb400e43a339c000a081741d0002d0801201ed2c009008174400080a6d740070080063d0e1d74807e08001c100e94080240d52e8003008011270e1c78805a081a981000a7480320814917000100803c080157f020d68800c40e8b0000a43b3240014080003d080023b1905f50040,
  0x81d03b00042c802402403c00561dc33800520801c55001884801e0803bc3003b288030080618701d718800801d09800040829a53000600801208028bb0b4c6c800c0fe76c000c08bef31000024801e08098fb008970807e080671f000474806601d6b8017a43793401d6022b2803600804de102f8e880880800283b49ee8800c0802527001ce0802608000e5080012501a825000412e43c0036089288b000120806e0b6e940082080fe05000a8080fe01dfbc0016080095f0ae7c8802ca93c0000040857b800562345a4002208005db0032e88024080c2530006c0802c0807a9b000ae880c40744600068089bd00048028e80004608002579b9ab4801a080006b1048c08036104314010002d03c001203f210002a0800119080032b011b5d007808016a90014dc808c080151101ca0c801c1584b4011a0499f8006e6aed0c0186a80e80035a080219700223c8222,
  0x25ddc047c1b59e400a608009350413d080380834eb9000140802209f8b9500000c801208002870a6908800c0846cb50000c0803c0804bd90004f88008616078001008002e3013248801a09de8c000664c738001e01c7b4004e083f271000080800c39b098000408003771001a0804a08029d70863d4800a08005ab6f28f8801a0658f400120804fbb01c22080703d4b8000080802f05071a108034237078001408085b7001160805a79cc24003a0f18780096080227f00219c82780bebcd900000484321ee398004c083e45f000120801a69a4ec005a020828001c0801fe10754808002080010d03604c800caff6ac0012090ec0000408d291d0000488092053854004608012fd0779e8807208006650223d4800608012af0281b8803e704564003008007ed02146c808a080754d00383880ae0802cb70976648030082d30b0000dc80480b2b2c00700801183385fec8018,
  0x80017f071740803a080391d000b9480ec08384f70002ec80420800581223090800409f5659000018800e080092f00608c80e4081467b00062c803601e3880028b484180012022554000808297b90002bc80ca1efd8000120e5704000208008dd31e6b880305aec680028080045d0052f8802014c1c8005a0b67bc005a08026150116008114081f72d00018880a604e9cc000e0802fdd0011b080820e2d7c004808210b5001374833c5712cc040808000c5031c2c800c4f125c00507e8134001204a2b8003608012530068a4804e099c9d300001080300802acd0025d0800409e6e80074503020001608001e7080023b008395002003b69c0088080006103a23c80020809da5000560803c08001cf080031300d529000a02453400da0807e29000be080180802f2900cd10800a373cd4001a080033d051f68803023e0e8001608005fb00920480480801d5300a7f48276081fef7000ba081b6,
  0x34f068003608000a702fc348026080268f001f90800a32832c00140802a5f00e074801e51df8800640805ed9000c308020081cf9f000590814203f384009608149a7000180800e06597400fc08000df05a76c804e0271700004085cc1b0000a8801e14aaec00600b77bc000e200b90005a022e0402260836ab100009081340805dd3000488800a08016db197b5c8030080120d000ef480020398f00052a06adc005625b880007e0801b55006e5c80a8080067f015364820a2484e0006caaaf8800300808ba3000398801c08021e90c1710806e0248b4002aceb58000220800e21002b44807408023b10010f4801e080815f00197880ac08007450036c0801490f00801240806f4d00a8f0805a080602f00d5cc808c01b7540046080170f08d708806c081bd01000660808008021950064a080640800751004a88800c080009708000ad35dfc1008a444a44048c080136700a85480aa,
  0x80002b08000c592a73100060800c111a6074809608002a100cab8803a02de94008c01d74400a60337e0003c0800e350a117883f6080ce7b009144815c08002397acb1483e6b75348000608067bd00025c8018080078b06a0dc802403ccf4001e0804f7b027d88801e081a25b0001dc801c08017d50c1d1c802ab12eb0000e8686cc003408019c7076494800e0800107017510802e0803b8900120c802a080052948b0a0801e100c8c001a080707900c7f0802a08d554003c34414400280801ad50131dc80a409090df000034803608074e7001f60800608006d905434c80dc16ce3c01da0800cf1584e98807408000a7189a40c0120210a4006c01cbec00b208032b7008220802a2bd61c005c2af2fc01cc08c098500009c80a20c27d8017c0801229004c008100080015134da0080080ebc7000d6082a0110000fc8014c7762c0006080939500fe9080d208018f50043cc802a0801a230958588058,
  0x94db2f00001c8054514d1400fa01b33000b49ae3d802e20800c774e609c82528acc600170107cc00060d877800022036a8c00502d2984000a999708005c2694b000300397f0004608001370800293069edd0008068a740022080035908006b90080d10060081897d0000f08008019e40005a42c87400220819df30010c880442b4e40000c0800815003748804c0800095027cf080b00a44b0003c080197911d008801e08023bf003e2c811e89274000ae1ab4640162270360003e08042050038a480b808001df08002f9045f3d045c07bb4c00c6d28a300006c72bdc000e091c4800520698ac00480801fff001c14803e080d9a9000338807648c8c4002408014a10b7e64801e2c70a8008c080a2c5004450801e08003ad08005d500755d00420803509034d308024042ab8000c0800a570071b0803c0e2f5800120803599001b1c8012,
  0x680b0000c0936b800ac080010f04b900801e080276d00242482ba68521000600a52f000180800c6d018be080761ac55c005409efbff00000c80081b2f14014208022e1000ee880da0438c4011a0800f070012108036080440b0047248022086454900006080122aa65c0036157d10002c08004bd01d84880960802d4900a43c80dc080398300062480ae0ea2e8012094f908008622294c001c080030500878480e45e3b84005c08325c900004c804e55a57800220801bd702bd64804a0816cdf00010080faa381ec008c075fec0100090cb402361aeac80066cabc4c00e42236ac003602fa380078cd2178002408001510f3110807608119ad00011480aabf6a5000400aeb70003e29bacc00060fad9800640800cf70ef4c0802a0800b6500386480240801a230776ac80060803c1f01624880780800a2100d698800e,
  0x8066b9000780800cb3eff80038080f281001358802a15f5cc001e02a058007203d304000608000f101efc8802a08003550053ec80125fff0000481106b0005a0f9e54001c08041cb013efc800c0800bc3114da4804e0800ef9078e10806608006fd40881c80028ba0000012080c28f000a4c80120800071080010d233f4900d60801b91001404802c03b80c03fc7a5edc000495ca8400488d1f2c00120800295009f00805a0805471002244806226720800d20804a4100404c819e0c4bb800e408006a1adcea08084064f1800280d510800c602c184006e01d6e0001c5c9568000c080031dd120508048157bc000500800ce50409608028080019100d1d0806002d0f0001227a494000c1bb19c004a0803a15000bc0801c087a980012075f6c00180250740132080001f080002f0a3a7100fc080a943003528807e07adcc00b6,
  0x80a6f1002b0c80ee0818883000180802008002ef1688c0808a08328670000ac8060080748900023c802421311c001c080496900129c80ce072d70002e08005d5018aec804801bfcc00240800f7f005b148108080067f018744804e081d06b0004b08032080f1930008fc800c01f5ac00167768f800d208695ed00002480b4082391100006c808614a1d001eab4875400a20899a7b000078808408001b102a810801408591801b60e791401801b9e24020e5a492000260817dfd00091c801e01ab180036027dcc002a08024d702f6f8801c49f1a0006632bb84008a05658000780802e5b00def080440800c4100b978802808009c709bc58806c0202e000200804b77000aa0801c08016e5011868809c0809787000210801a08077b3009c7c80281c68e4001e0ba810023402f3e8001a08051f5002e0481720801763003390835a08000f1109f7480b608002e30443908028,
  0x80134300213c81280806f8f0003d480280823c6f00102c8008080aa57002024804c080293f00522c80380800b0309e804807008000c10d0dac80564ba580004205abd4001002b23c000208003a906f8c8801c124da000b60802d1d015d04803a03b4c0006e08003477bac3c805e080d56500013880da06014c02041d49dc053e49719000660a9d29900000c801e081a497000198800c15ee50001a080ce4700053c80180ccccb7000004801e7d3d5000460a6b5400c808750c001c032ea4003e08012b928ebe080f4501258000c080092b036f60800224ac1c0010080029302c55c800c029784007a0800577004030802408064a30005a880660821e290000dc805e080091d60c12080e6135464047e080000d346ba8804a08103490008cc804808148fd0006a480160801df9000dc8803e085dec00220526f8001e0804f6d0008dc823608000350c1820801c591c780026,
  0x803d850196e8801208006fb1d423c8070080020b4bf8dc805cced224008a080396b02a8088028130a58007a08074dd007f54804208000c1034c10815408001b71404d8803e081390d001ad4801c0804e19011364803c1092e4008001df8c004623ead0031a08058f1002744828808003b301294481121d965800080801565001fe880be08057c501731c80560255700018276a400046743c1c00b402e0740006080006708004bd029dc1002a080015b025b0c8008080027708002d70095b50016081181b000a5080080198e0005a4016b4007e08011d1003710805408018c10b0c08805208002656fdac4802a0800727020f70804e080014b04059c8068021ba4008204ec6000180c447000180f888000840f1a2800ec99d720037e02ffec018a0802e010304b081040372c80040027c48001e080028d01c89c800808000b37ed0248052082b2710005588012224bec0018,
  0x9a0fa400266529a800c00801997001ad8828208007d30038448420080138701057c8096080a6910038188034080009708001b7017af1001208ae0d100003c80320800bb96cb2188046096d5c006c08352610000848086080069d002c4880160803979044a6c800642b9400002053d9400a21e6988003acab4d4002a0800827018810800e0801aff02016480360432b8003a080b82b00021c80cc080ada1001cbc801208972f50000a88002080319900128c800a08000d319e36080300803a6303af8082d8080003d10fc70843c4ceee8000e0800371006044801808004090e2f34809608005bf495d60801c2000005a0ee8880320800251176aec808e0be908004e080ab9d00099c80660800071089ac0803008001f7039c6080180803fad0015f0805a42657c00240802c0f0092f4800208011d700173080d8505a8000360241fc004e0803871009f38804e0800d2d002c5c8004080096b00e1248066053a18001808005990144488068,
  0x21ea8010c3c0e70028e0800dc74cc8e4804e08088ed0052f8800e080819d00065c801203f7a8004c08005c929136080b408001bb9a9e4880ea0801c4f06d734800208018850170e080240866f010000c88064080032900c99081a4048dc80090080d88f000948807408026dd013100803c08000a3037898800a29a93c000838bf8400840800c0b003034800a080663b00ab18806e156ecc00900805381000434801e078bf00094085578003008a76d50000788098084aeb70000588030080e78900020880180652280030029488004e0801afb1e1324814a113f78013073f7e800e40817c6b00093080f008005cf003e70807e08003350546fc80382f5dd4009001db340172080016f080017b06a141000608005f305466c801408057d3007f4c8012066b08006c99fe30003a035f7c001e04f3e0001a0835e4b00009480760800101080026b0114c100841e13f8000e08001bb0113d48004,
  0xc7524001ed30c2000187a9fd00036080116903ddf4803660199800060800647070be48042080035902a888804a08023dd002d3481301223f4005008034010006d4801ec560f8003008473f90001b88016080048b00a164800282b3580010581cb80018897078007202ae1c003c080263506e55c8254080321702ce24860a022380002c027818002419096000460800529020b5c8002064c10001608c08ef00002480120372000030080f8ef0023a0802602e2ec01260380f8001008000ef08001f305f4a9001e0801e71001fbc802a0800233008e0880540663900044080392f0089c880300866d3d000028800a080035f0286a4802645b6d8006459eda000b608013af01cda48028080188f08d6e4803c8a12cc007a0212d8004240195400166608280066080358f0006b48008096984f00001480340802033013aac803cd592940062,
  0x8005e7059f0080121dfdc40024052834001807573c002a08004eb0033b080fa08127130000cc83560800e711037b080220809b8d001104809e0828a1d00023080220a409400361320c00104080038b006f08803c02f0c000600802593000e00801252753c000a0804a0f0076c880140800779002420803c0a8d8800060a37740024080e58b0012dc800a0275400018080051b0319b08048080079d23280080d4089428002408054710021b0807e05114c02b807e73400546e888c00120800049080006b08acf9003c080064d080094d0027210070085a1df00018080060573b4008c01cb7402b20800f0704ed1882e808518f50002488010080024b08002e700bce9002a14b854000c075ce4008a4250880006080044f78d1ac8042126bb80032a32b8c001e080017f69d5588010044b38002a433e6c00060804031042ac880a206abe400181572cc0024,
  0x3c935000ba0711a400045521ec00320a097000760801efd04ae5c803c08132410031748054080033500789c800e080050b0038d8802e0800d2d0019ec804201bcd8005401ea800014080210d003398801e08010a30101a480285efb9c000808017ff039cd48016175470001408113510016b8801e08061f100ca348022024498001e191d3c001801aa0c001208000ad02c718806c0800ffd07b18081b00bf220012c080064d084198806c142d7000026c66dc002a082b7b7000068800a0337ec007a0805fb30002b083283bd9c0005a01aab40084057444021633d1e8005408002d708005db004e910020080f99d0008b0805e08002b3009714806806cd1c0082c889e0000808016f7004150800408010fd008fb8802646289c001e080575f001b40802e080abfd001c74800e082dc8002abc1b9c001e080629f007d0880960800a75006a348186,
  0x2e58a0003808fb413000010802a9a476400700800a6303f5dc843a18c878001e0ee54400100801b7309612c8012022db800720803659001e9c803208002e30eaf80800a0cda04001a41f908007e0805077009b6c805e2662800006755d5400080807d09002a7480300800be900319c80540808131013bbc80c603fb90009c0d98680334025fb000660383c4001440ec640004a475640006080019908001f7009949000ec36eec0028686094001a0800511019078800a080091d04fefc803e0f3248000cd5c2e000123a1fcc00660802b4f000890806c0726380028117ca8005c0810cd5002770801295bed4007e12d49000181fbdc00024080052f00989880845c82d0000c1b5ea8000a0802f8100423c805c085e4470001dc80c60809589001f0081ba4723d4009205c0a802800800779464f88832c,
  0x80e2bb00034480100b30f40024080458f0004ec800c0800f5900b994803275047800125d21a4003c0d8644007c08015c10037ec80900801e070288e4802c048604000c06154c003a0807cd5009e1080320800b51001ab4803a080d40f006c4880aa092c84014e0800527012948820454b0a0001e08008ef014d0c81b2080ab0500214083fa081511900069c800608004cd00ffc08036080704f00078c8014062d4c004c080b5ff005214800208209a5000230800c08096fd00023880462e9c5c001208038b7006798806e0800443d3f57c8004381dec004408114bb00064c807e32026000ac01f338004e0800e8702799c807a13deb8005a6c387400120765a000220c198c0006d161f0003e03c06400b801ccd40062abb360001654f5f400620809e9500ad30802e0462fc02ea0810c9f00070080820a2204001808016ed002d9c8036,
  0x8002c500d174803a38fc280042048b4c001a080130d064cd083a60800a3110e2ac80060543a8002040dc48008a0801a89009cf4800c0801da7031d84801002a78c0020080003b08002e324c5d5003406f2c4009e0836f802320800089a5356480b00213ac001808013ff00169c803a080021d080025701c0210198082a7df0003f080560bfe6c0024047eb4004805188c002808001eb080051b00dfbd001406d3cc00240800b890026b480463db660002a080405d005ba4807a080c317000598803c6162200276080344500098c81d25aff90000601bce400182ac41400365bfc3800aa080024100abbc801208556d3000050802203642c00386bdd34004008023ad10a244825e0e1f00001e76b09c00082afa4c0024080833f00021480900800f0706794c803404950c013403cd54002a08006b960aa1881de0844c5300048c82c062aab40060,
  0x83faf900027080260800c0701157c80480880dc005e093494b000018804808186a3000348803c0800529004bf082e208203d10000fc8366080285b02766080020802467005b04807008079ab0100bc80325c4e18003c08001bb0133a0801008011a1025c8080180802197087990802608003052140e480120800e3b08a6a0803406c048006804c0480054c575000070080049d004560800204f684001e095787d0000208034097908007e08005db002724813e080044f118200802008008a50026c0814a0809215008804804e0801afb0182f083480800d210158008312088051f00004c800602a0d00028524b8000c808001190aa7d0801879abc00058080064100d5f08048081b3d900018080b408003d117bed8804226b2cc00261a889800221c416c001208039fb072ba08072080006728319480ec01f93c000401a2ec004216bb88004463b7b00010080696500a650801808025f7008c408002,
  0x8033a3001c1080880800d3f0f3c00802008030bf025cc08076080031395e50c805cb180cc00302c0ca40012040d3800160800065028e9c809002b3bc000e091e2290000108088080006b08002650c216100360754bc00480801f910463d480261a8c7800347062f000320800167089d8c800c032204003c01edcc002e03936000a201ea8c001e08000ad0a9560826a080214f000a7483b605666002020800f4f001bb481820621e8003608035ef00eef48016bd3fc0002408056890075a88008c080a8000608003fb01bc1c800a0c06d8002c04b830002a7ec674003a0655f800141bb500007e08025ab003c74801e2217e8001c0800b03006510803e0800985002d7c800a0802b3f00810080380800ce5001270803609f764003c05f614000a081fc630000a8801402fa5000600801ac9022b50803a7037dc000e0b7a6002c8,
  0x802dc70004f0800a0800821064a7c803e080161513036080063d3bdc003a0802d6100cea0804a080c0b50003f480061d8000006a193e84003008131570012cc8012080029522f7b8804e1db59c00e6091da1300004080ac080061702acd8823002dd4800be0800907b7e1fc81ec080017503c87c800608069c5002118802c3811f00118080763f0002a080de0b721c01d40804be5005cc48006080790700063080240802033000e58801e05a444008644e1e0005a01c9c40018080086900b614804e08003fb00dca0801802c9500006080a9430002448072a12300008a08005b3020dd4809c080235907f47480723b2eb0002a052484001c080050b133b3c809e01bd780016080b107004f1480140297c4000c02eccc006c11bc0c008a0805deb004e7080840f57c801067d2bb4001a080064900354880040482a000a803c51001e8180000708000954822410018,
  0x25bc54002a0c0f0000060800a13009eac80120804fcf0085b0805c0c5e1800780800a6f010748800c21cb50002e080007f023754804a0822d1100022080700930c0003852bbb0001c090d7e900001880421f2864009e1e0f98001601abec001a08008e1002008801c080018d0d31408066080268309cc84802a0800bc3068d608140a36120008245318c00200800185444b2c8004080158307d01c802a080009d07530080ae080010d08002950a307502c689297801720800dfd014394813408043e100c5b48136080136d14c520807408023f310f028812c1c4d20001008009430bf700801807a790004a2eef04004e52a4e00012080030114a5cc80160801f1b0771f0801294cd04002008bad1b00001480220b3e080068080025f006358802808005bf287988806e080045d00be1c80820807f6300d5a8800c01ec300012081a569000414801a08007d305fd58826217d24c0062,
  0x80023b088b1c806c7e01b40018080047f00a3cc80100809c23000dbc80321706f8002401acb0002803cfc0006e935c8c02560800ffd002da88312080305b00584482d033612c003e084bb1b0003e880280800f170f8d188002a05b3c001608016690025388006084a50900003c803208013eb001bf880540801871001160803c0801949037328802e0803df302538c805408388ed000054801a2e2d9000461211dc000e080b1e5000fe8807293caac007008000ad04e3cc801248e0a0000c080026b024a6880c209361dd00001c80180806c730174048034080694900021c80200c66dc0048462ca4004e0803929000580806a08074410006e4808c08002e700a88c80960800259183158801812d76800240802735002290808e080055d065b448002080826f000fb080a80800ad9010180808a01cf64002e08744070001b085f00803299013e10802e080c9370012fc800c08045bb0405b480a8c35c94000c,
  0x80b3870031c8808c0807aed017f50802e13c3ec02340d8d44009008002f95e18bc83da0800d85001078802e08012af14ab048276abba3000360706bc00080b38cc002a02fba0003c09cb53900000880ba08016250203b480482b0bac000a081768900171080120817b5d0000b4805c02dc6400664f87b80028080249b000e58801a0f878c00160a1898006c08001bb052da080146d9d68008a080028145a27480160800d0300b9288054080094f3ae570801276d244006001bf3c000c05fe740062931bd000f003dd3006e408000f1080032b012da90030403aa80004080016f08001b1033e410024080021d080025904f8a9002a08141290002c4800608000df11752880480801f0100f708800c0808d7900f090801e08005290032c4809c0352d4001a3178e800100800eb9007ff8806c08092410014d08018082655b000ba080440c1e0800460ab144000c080085f005e8c8008,
  0xff2b0000a16287c000c080741b005c1c801e09346800080803fd301cce8800c08000650295408082086b4df0000b48008993c4c0022026268011672ceb4009009e254000a08001e700f4c8802601bbb4002e125d600006080149900b994800802a5240084080027700c1cc804e0831e170000e0801287251c0108040d2c017a080269f01fc78804e08000d30173a484b00a2db4022e0801f670af36080067fec44001e08081bb006e68800408006230070b080360802149074034806c0345e4001808fff4002408002cf043c74801e0910c8001281b13c005a0802c77001080801e08002652be2ac80360802d9d001cf880060f8f04000e3f8e100060190090002808001610402608072080208900d1648060080119b02cafc803c080044f5767bc80cc08038c900624c806025230c00020808f23006298802a01caa400061097680010,
  0x8015c12dabf880a803a178009c43c540002a3f6bb400b805d6cc00623fb4b8002a1d34dc007857ea740030080621700091c806a488340003e0800bb90d915c800a0806b5700069080e0080060d8dbcf0800ad6d34c001e04ed20008c0800f0d00dca8807c0819229000270801e080618b002574812c093a53700002480ec08015f700130c820408001c9080045d00e2f50354092a440084114524000aae90a8003607710c003e080022d48ebd080701baf5000f034821000080802d3b082fa0801803aaf00042080416b0007e4800c0828040064b46e94004e08003fd006270802c2db5e8002e080030140554c802a0824a33000138800603bbbc002a164bf800309f952800380803ae5001e3880be08003a12c295c8162080139321367880fc08002694ca4008672199d940002080009d08000c70feff900160d8da4000802a1540006,
  0x80240b005fbc802e0803259005028800c08037df003150806e08007bb13075c80640800c890018fc8014080696500562480120809b8d0004608022cd119c00ba0800c73004c68808c084ee4d000190821a030dd4017407a09402e208021b3004890800c08120790008e88068080013d080016701f8e900060800fc003c0800a6703cc94805404ad5c0012026128006a10304400720800dcd03f240801408000ad0b97988016086af2100008480502db084001266d9a8008a2d698c006c08001f77cc08480060b807000ae08004cd00590c802e080078d0023b8816208000712381f480981b13cc003008003f1b875848064080b44900042c8072080071f03bc2882886199c80324080501b018120802c080161900251880066ea3c40018745b14009a081b2f30005e8802608299cf0008fc805a0804d830133a880040800833014670806e080ca9f003f74803608001c90114988016080274d0bddbc802c08f97d300004c801e,
  0x800449013d1480640339fc00a208022b705cf58808cb4faf0004e0801b311ad9c48016080011512c528802c0800859110a50803a01d55c00246c0054002a21f84000140801693005f78800418ca5000062534c4002c056a1c00100800ce3035a84801e2755b00048080102b37944080c009c9c0005677d47c00b20802b9901179080740880eff0000b8804208003cb008da482343cd03c003608079af000ef080dc5c1a380024089d8d1000030802408154ab00241880360801a2f00b094807e0800c11178a40811c08037ab01311883c01f9a98001c0801ec7001ad0801e0891d9f00006c8002da7df0001c0802443007d5880b60abf8c0010083d9c00180805b3d003114804408b92550000a4801e080a0b7000218803a080098900747c805a2e5db00012080302300ff548038ad9d0400120801039013dd8801c08008dd06dec08030083b7f70001208042080cf7d00159c808c,
  0x8010874882f8824e36c4b4004807ae3c02f80de4ec0006080909b0001b080b008009c700ba10801008070910069f0800c080b28b0041e880023e69ec000678cf5800940800209008ee0800649bb4c000803d6b400160800293027018806c08003f1399f00809e080032b007594801ca87b0c008c0800bc327ecfc80ae221c38002a08010f306da2c80761013b8047c3c56e0017a08255050002cc801e15f11000226a1b44002a0807eeb013f08801233621c001e0454f8001408027c1030050804c0f5088003c01ed80000e08010a548ee34804848997c002e2df618003208007e15f035c80ae0d8f380202577a1c001e194ec80006080071f00720c8012920898003801d0680004048db000260800649004c0480b2080013d4823a081440803f910004f88470477aa800420802441000c7c800608f3b11000028808a,
  0x3cea7c0036086c5650000e0808e4a595c008a06dad0004807e7200002082ef870001b48024106c8400400800bb900a2fc8026080015d0184e880580871acb0000d8800c0805a110003c080020807c1b00d1bc80160807b350003f08006080267b0c9414809e22b088000408001eb029ac08140048dc000300800dfd001360808a0ee7bc00420d96d8010808736803600802777028f4880d84e6f58002a34a7c40040080137b007104804229c9d0004e4a2344013a080962f0001a0808a08001a30641cc8052259ea800e4080050b035ca0802ac4ce54006c045e340068083a27f00023c804c0429b4000e0802f4d0074508010062f700012067a64001e080368f002310801808002cf005e80808a573a14004801ce54002608052db000550803c08007f70b1aa8808408005d503b690800c080016f08002d702e0d9006a0331bc00aa19b1d000dc,
  0x28d96c00160e1840007e08004a92c535c8042db6e40001a0800c9102420c802a0801069001688802e0a665c002a08003e50baf18806c080130d0081f0802a08002230208148098661eac014208028bb0023e8803c08001fd0800481008d31004208095b70016bc80682a29a400460800053080020904395100060810c0300012c8054089c7c004e080176319c38080de080f26500045c810a1c3a900190823e30011c459578010c01ca4000380801c2b000970816e0809b590004348010073e24009801fea4003a080079f814a708030094ef00038080033b025160804e0cf3d4008408000972fe60c80829bbcf8002410b2100020081b9c500031080ba1017a400241b2eb401360808c1d001ed88096031cec03f8aac684000c081de810000d48042080043fbf59d080280800d030b2e0080320809c970042348016b1b430005c01a4f801a20804f490004748194,
  0x80147102743480720800e21001660802e08020a100524480444ab3e4002e023220004e08022e5022734807433aa0c0142063c1802a808142750020f880e8a23108001416dc90006a0af494005c9457b4038808026b30758048086080017500b6388004451fe00024080a04f0002b880140aae9000280803413000c60807e0e5944001a081d77100023080221f01c40078082d6730000fc80260996001000010800608054b300dec480161bf0a800020807901006f34802e065868002c6a5f80001e4beb6c00a27046000060080281b00244082c485a3780408afa398000c080315d028a9080460828d17000ad4803e04aeb8001c08001c9080035b011311001a184f04000a080f8b70001f8802c0856fe70000d081180801df501488080200800c6d14f5c0803008040f904bfe080520800fd30deb0480724ab69800060800125059d2480aa080044fc69c688006,
  0xf8bf400460800be101f2a8801a04ca2c001c46545c00200800dd306089c804008002412fd7ec80a866a494010a0a302800060812fa3001544802808070cf002d6c80f001c314000608002ef0087f080320800a5778b46481cc080008b09c0cc80260c3f58046c0820c110002d0802a0317640014021dac003a0800869314160803208002e300b734801208044f90029988006c26b3c00220773e800180802069001a28805a080073701623c800808000a74ed8748040bf894400d20801fe1068fd08008080014b1e9d6080460802a73011694806208000e598431080ac6490c80084026670009c0290b801201f1568003e080019900b89c828c116c4c0012189fc0001408012fd00b7e8801808001b7080041b01190900300528e800300355e8000a20e11c003608000a308003010199c900060dabec000e080017f00d000800a0837ca9000504802406af2c0050,
  0x20a58000469b8e0001a0800137b8801c80c60857ff700016080281804b0002a02475c0008089ec3300005c80160800bb700a8c0802608021d7007f648034083aa2d0000b48012080100f1774f880020994940034080001f07b1bc804805dfb4006c0bc18400e40800fe9012354812019cfec008415eba400d408086c300031c804208087710002d8802e080074b02b0a480420801085005f288302080103f000dac8070088c83f00005481460806d7b000238800ccb219000960c7a240004dbee2c002601f3d000d803c340002880c3d0000e08001df0922948034080020900ef7c800807b1dc005a956248002808015c101f1b8801e18af2c005c1e82c4000a081c2a1000090802680b76c00a00800b030081cc80600931bc035408001eb0156e483ec0239fc00060806803003ea880340800397006e10801409d7fbf000008801c028d70000e,
  0x809469002fe881e00800af100bbc8807208040b700156c80742aa72c050808123d300027c801423ccbc003a080002f19041080081118200016080024101737c807808043c7030174800e08008210702688060080077335c75880660899d0d000044800c080017f207d348036d5c6f800d2080101f02cce48066,
]

theorem S0 : RSFrame.seg 52065055000000 52065055997560 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500514400010110500114014114510014514410114514104514004504110514510414554544545514045054510105514505114155145110414154411514115551514551505514015554414104515414544515540514504514540555110414154454515515544114511544514455154154514411415554500514514415114555544510514554411505514444144551414115055514510104514444114510144514545104501505514155554510505415515054515104511515514510104115454554155515515455554555504555555515555554515555145555554515554515555555555515155555555555555555555555555555555555515554555154555555555555555555555555555555555555155555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065054991808 0x0 D0 8102 = true := by decide +kernel

theorem F : RSFrame.finOK 52065055000000 52065056000000 52065055997560 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500514400010110500114014114510014514410114514104514004504110514510414554544545514045054510105514505114155145110414154411514115551514551505514015554414104515414544515540514504514540555110414154454515515544114511544514455154154514411415554500514514415114555544510514554411505514444144551414115055514510104514444114510144514545104501505514155554510505415515054515104511515514510104115454554155515515455554555504555555515555554515555145555554515554515555555555515155555555555555555555555555555555555515554555154555555555555555555555555555555555555155555545555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065055 * 1000000 ≤ n → n < 52065056 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065055000000 52065054991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065055 <= b) (hhi : b < 52065056) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065055 52065056 RSData.cov b hb hlo hhi
