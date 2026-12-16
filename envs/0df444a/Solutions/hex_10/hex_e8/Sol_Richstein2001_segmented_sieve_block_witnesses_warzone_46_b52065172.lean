-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065172
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:34:51.372582+00:00
-- url     : https://prove2.me/submissions/e2b513e8-ab70-4270-bbe7-8bed8a8abf79

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065172. Every even n in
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
  0x802c0f002600819c080129700499881200801369008ad880ae05c3c4000c08007271ef534802c080076100802c8048080ca390004c4808a136dd80046032d3c000c11b8540014cda8fc001c0883a40068080c3130013ac8012229ca00004081be35000648809e08773a1000034802e080222b000a80801e08003470b550c800eae88a80042080475d0058c4807c0802f7504848c80420800ec300139880c2080138b002a0481f208008ef007e4082f208011ef0ab744806201cbc8016602cde400e60808e910002808252bb364c004e12134000060655640036021208000a6ff0fc00260547b8004e045fac00185525b40010080041917e20c800c08d1db900003c804a03479000040800de704c998800c2d3390008a08142e10002f4801ed652a0001808047fb0056108084093f429000018801a0800af100231480960806b27003ef880640800029619e009604,
  0x5a214001802a7dc000c033f34003a080355100c168803e04b7040094949a4c00200807151016dd4813007671c003e022768022008002e7006c7883de2c9eec015008000650d085480d4080330701253c802a1745000010080030100e6a0800c081bc370000a8800208003715903b4804031029c001808044c900183c80080803ebf0024a48012080f6790006a080a60ec2ec000802959400b2c50ee000780828d2d000690802607f13c00d801e3f400ba082cc2100014081fc080007108000a3917899011c375e900066080694700029c800a0804b1f0003f0804a17513c01b008030ef094354818a0803cc703751880240813091001c20800208006f1007b44803a03f7c8001250345400540806295025104801a082a6d7000098800a0804f2d0006e4802008100c1002fbc804608006fd013308800cadaab000324da96401c019c9a400840284ac0182,
  0x80bbf7001e5880460800e4b0027e4801a080050906704880040f0e4000421490c4001808e7647000024807e0800511005cd08050087550005e097bf6900000c803608007b5023f88812c0801247015870823c01e2f801bc080004f07888080c60827d39000824800a7138e0001a08181db0015ec8022a51f3800a2094d4c003848a51c00b8086a63900006c80600801d1b0447b4801808007f70072cc800608dc48001408005fb00d160800a0803be300b9648018080038f05c6f480800e7e240160081db7f00063c803010751400620de238000a0801a2d000fb480084d5964002a0800ceb0b7e80807004992001b8082ccd50001d081ba4684d4010a0800d7901bff880765c6874006602a7b0015e0a981c004e098128000a0882e400060595080024080031d0dfc5080120815ae10000fc801a080025101a9f8803a0809a910029ac810e08095e30017b8801a,
  0x702338001c080013700f420806c0809ebd00016880260c7453500000480e80f3f0c001e08000ef2661f0816208002b30052148008080314300c994802a082715d00018880a6080138b049494805c080c9bf0003c4800c2b1c2400180800fbb02fe6480041f7c9400060805cc300eb688068a7fba8004208f80b700005c803608001330edd58801c0801877000e108032035a3402e208043330003b88070059358015202593404620800d3f070580807808000a3015e5080640800abd4895b8800208005290084c4800c01f4d4002e081b433001b30802697cfe40004080052f0046bc8084080136d003a74800808038350155b4806c1e8aac002235cb9800b40800241080028d015a21001808001250ccff0804808000250f726080180895b4f0000308008070360002808037450005108042080a3b700e2148060080015106f9cc80249da10c000e08348170001e8806a0800293028b54803c0276b401d0080064d00c11c823a,
  0x8014e301a814804207f7a000440809af70008c8805808017bf0183a880180800089080017b18dbd900240b973000260800989ae5eb480360800a9700cb3880605099c8005a431c9c0052096d20000208034630037fc8016080e66f00243080cc0830b1d000918802a92502c01b00610140548841c1c00a0080042d0d3e9c80440804b1300542c803a08000e344e968803208023b1007274800c0861f870000bc8042082075500080880223e82b4000c080feb3000e64802c084ee4002e0801525009198814a094dc13000024800e40178800343dd010001208287fb00086480020863a91000028801e08012470a832c800c14fb1c003a2aa800006205dd9c00180d9084003a080427300052880cc0815a57000300801a08024a102989c809a0801b5500745880800d3f5803940802d650005d080143b5e68029408001b708002f50108e10004363168001211385c00029c31d0000c,
  0x2ffe6000580800709041eb0804a076a44004e0800713074440802e0800067080007f0625bd002a0b3b50000e08001c901ae6c80b2080013d08a0f083680800371027a4082d008086090009e0800a08f3799000024801408174230000a4801084105c00205d0974001608eae800380803ea1001e2880660457b4003a0800dbd2f4d3880367f2534008ac7261800aa0800dd525069c811a0800fa70636e0803608001df00ad9c816026bd1c001e1bf198000808005fb00f538802202b53c004208124910044a08020080014b05c4e08022084c8df0000cc8008080013d080070901657d4030080d4ab0017d4800c06d8dc003a0277e000360803e050054e4815008009f5002d3c8012080033700bbb0801808016cf00450080420a8d30500000c83ce3b35a0019801c39003b43e95d80072080be25003e74800608023830d56b88028043c08007e9b18ac0006983a00001e9127ec0030,
  0x800c31001630800408054eb0083e8808a3e4264005c0800d810023bc821a08dec0d000018800c68e050006c080008902863880de06a62c000808006072b43d4801e0202f0004808036cd01da2080945ae41800300801b731b6e588020080d0e7003b6881e616168c005208086b3001d8881860801763001eb480c6083235300015081ee150df4001c194a9c00320d6b280022083876700015c800e0bef18005408024df03b77080a00801d9f004a7080060804e8500c0cc80320381e0009a08049e700183c80b02e8bec0088080478300078c803808031d5006bbc82a0074c3c01980802051008e948046080034707c6508050080002f07003080282a5b20007208011f50011f4809e08000fb050a80803a100003d169824806c0800a7b00b6c480180804d29019404802009e1f400300802da1000cc4801cb44e0c00360db3c000147871f8016e028b2c0070055df4015e,
  0x80081500445c80220429a800060800b51012a5c8012b24808004a08113b700013c804e080cac3000118805a379b8c005a08b633f000050807c080189d04270880e408000c7011cd081980802e1f001c2081940800f43082b08803602728400fc0801f01009c7c825c08055070008dc8014028bbc00a8080202700230c801c08011c51a81dc80540800b150effdc800601bdc8005408027b906d230801a049534004608000bf0e5650803008003f509e370808608006df08008690024ed003046634c009a080078d00351081520800e4b137e34812c080110b01033c81480802303000a8c800c08005290030e4804203a1580002080085f01b47c80220c19e00092997f3c00dc03ef1c008608028f7002e288330088768f000028803008009710ba8c880420a069c00040800a8b00720c803c080227f000984805a080015d010800805034e1a001ec080963500354880460857bb90000b48054080005308001cd1feb1d0060084d3630000b48032,
  0x70b33c00d2063468001e080102b414c3c80060800b2d056ac0800606069c00540299ac0162080307d004c3883781b0be801e00800a1302398881c23de4ec013e7d8d280014080022308004bd01f2d1004008007550353d0802a0dbc840044089c8ed00002c8012081aa71000410804008885e300009080380801945000c80801210000950dae848042081774f000368801e01a6b4007c870684007e08227e3000378803808009fd18cc98803408001fd063b708008080013d080023b048bc1006c24492800422f83c4004208001df01f5e0801c080652f0003d8800e082d17500007c80a2080e507002888801801e3680066080003b14baa483723870c800960800d8d0d24ac81e0080cb9900074c81ec0801ac900097c801c3d19c4006608000e30c3ae08060023460001801e27000060802acd0187a4800c100002f458b14803c0803833037fa480260800a810200f880b2080009708000c7017a6d019a080061f014dd0802a,
  0x80033501ae4480ea080098f2694488524081eac900088081387ea31000de080156b0a93cc80700800923019734803002d9fc00120809c5f00087080482c4ae0002a0f49ec00620801e4d0b00a880de0805bfd00f9a480940801eef01970480429e7420000e080ea71002894800c140dec003008003550562f480700815b23001f8c805608006b97222c0800a086edfd00003c8012081cabd000a98803e0800137013b148016083520003008000c1080024b0b568100fe24d3cc009076b52c009a0de51000c008005cf0800827003091003c080059f002da880e008007610850d88160080359b01abf88476912aac01d41d44940108080385f051844802203a1700056080983b0013848022059520003e09f93400e40819f150020ec801808198cb0013b480060806b75004ca0800a0f16ec000c0834ca90003fc800e08037f1008a38800a0806e890011ac801208002a10069608008080009d0244f08030024d900022,
  0x163f480036021b3c0010c5a3840036084002b0005d0800208000b5020b0c8036490b40002408003e5115418801227d37c0040082988b0000e4800226635000240800065081538801c0800359006ff0802a08fed0b00003c80260800e4b0010d0803602137400121089200078599ed0002a08091330023ec80840801073080d4c83e819bfe4046e0801a2f01be88801410ba00001e01c514002801f56c000e020a88004808874cd0000588042080003d0a44d4801e08004a304f7688018081cd9900017880122866fc000c092c6b900001c805408087350077fc801e33482800040800cbb013050803868c44000a2084638d00008c8018080e98f000944801204b0b8003c094934b0000108006086538f00023c80102b47fc0024080042d01890c804e08001510421e0801e075024006e08024cd001d1880185cdce80064080050b104e5080980801aab0219e08022,
  0x803611000d4480920314f000102b557000780810777002ee080300afa40002c49c948000a080006b0800223039a150026065ba8003c080122b0030708066080049300bb24800a08000e9080012503cbd100784f14c0075e0800949c432dc8072080002f1d2b2080640848e8000208018d7019e5c8006080036d0043a8800408075b9002c408038081d43d000190801608005fb0205ec8066363858003c1dda2000140f5a380006208c1c003c0868d7700017c8004daf1e4000e081b4150009d0801e8de0840078080025104565c8070081d8eb00012c800e0802ec100182880ba08dd2b500006480a0090d440020080d9910003948094082386d0001a48192b9e9c8025e0800d8100357c800c080030500b78480320803bd1042d108190288750028e0808dad00522c81622305b0003e3a8acc006608027c50025e8801208002a552fb5c802a0800b990058d08010065d30002a080016705715c804a,
  0x86638b000148802e080023b422fac8014080013d02c5c4806c08072d700043c807e3f5cb0004e080124700928c80340221c4002c286d54005a080364f06bcc08172057b94016a0810d2d002f0880b4080095f25bca08102080059f0052fc83c00800ffd05985480220814ec7000378801a14d254001001a21400aa0800f7f00985080040252a80018184248002637945c002a0816e430015988066080473900badc800a169f08004e0800c0b074e74808c81a6cc00160220c800d2acc35c0008081c6a30000ac802e0801afb16411881dc01fd90016608005cb011a3c81500aa61c005c8e7b3c00220800b7b01b7f880260801a1100a8ec812c0dfbac00e408d240f00001480940d0a7c01d0080878f0006d480240801c8d002bf4800608160b1000b2080040807af90002288002036574002a029f800016080260f005394807e08025810de91880fe088d6a700001c8004,
  0x80b5af0008508046277e8400a4bad42400c0108dcc011e08004a90061808116047f6c018c3ac5bc00d208002333c92f881080803173000728804cc039f000087a6260003a11cc04005009fefc003a800148002c08001b700c400802ac538b4001008003379570cc80360808baf0002a080140851e7100027881d4351af000581138200018080010f080047f045031001a0888475000104804061e024004212d4280084abfff000080800397005320810e031e34028c0800577005ebc809e01e410045a109494002c08006cd041c5c801e0854485000038801008007db00517880240b5e00000e022d74004c080032b37d82c80180816c2d00009c8024080006708000df113425000803052c00187f1fcc000a02f880002023c54000c40412f800188675e800aea7d48c004803744c0012025c980128,
  0x99c07c002e080175d01b5408054080605300040881740812ea70013b08030084a3a100003080420804fbb0084cc80448a391c014208052e5002f40810e08002871c9c2c803208028db000a4080060261ec005e08070c3009108806808000950270688196080084103e1b480ba941718002c080074500f1d080d80ad20001f608001a508817c809859615c005802e86c007e0807b9b00022880060802f4d00c084803c19a22c00440983bc004e08032f30005f080300801a170138b08046080580d000b1c800eb6fa280016080020904d43c807808334b500005481941550fc00ae0801ec70f25d8834008002ef005658804ead0ff400380802eb10024bc80168985f0020008013ed00f4d0806a04b1ec000e0ec5c0011e0801297004d4c8162080094f018fc0803c069dc8003808170ff001a78801e082b69f00041c80700526d4000c01e00c00201041c4006408010e71b789c8086,
  0x126e00018009890001c849eb300030091f90004e08002bd0113148064080ed7900182481e808027730007fc82220820c95000658818603337c00040809f910009b480240805035009384802c08328b500022480040800e6b3f63cc801e080085db635208006044f4c00542ce794009608000b307a040800c0802f6f0011e88030349578000608055e7009b0480c001c2b4000808024dd03dc4c80061740e0000408b7fb3000048804a080099b5cfc5c803418a29c00c2716ca80064353b5000ea08013ff0028bc80da01c4f801ba08001d31571dc8012156f30003e080092b4dc0b480a01b0eac0380080085f01a03c835224d17000020802e370085fc802a0849801000038806608003b92b1d3480100801b4706165c80080800a211fb7e480042131d400240801a9303ede480322039f800220c12e400020800aa90a3d80800a081bfb50000cc801812d8e40050,
  0x1217b800b408092e7000a508032080038f00481c8030040a440016a53480067a080672700039480f408003717819448002132b60004204f54c00a00806ddb00047480840249fc002a505680000e8b429c002a0325f00072081188d00032c8010080d46300012c80125c998800781e65280002080120d00cd64805e082d2a70009788008080300d001628800c1f32700030080201b00c790801c040f3800aa0800a6337ba0480540f487c017a6bef8801ba0808bf700051c81da080004969b820849820a270002406a608005c3da5d0002808016090013e0808024aea0007090a200003c04b468000208000e36204a4800408b0f8f0000848002081131d0002a88018125468001202a9d4001e02754800345dc480002c08006d3002818800a0802c1700078c801427df0400222a7d8800ba0800fbb022b0c801a,
  0x80aa4d007550806a0800b6f446db4800801ea04003c0893d3f0000448058995afc0030081f0c000201e14000580813ed3000210805c3add3801baadd30c010450d8b4001e0f886000460805e690003b4801208065ff00dc50800843fca000900801421001240802a1f4914001e0800e8f146930801208004fd0050e483cc08321070000748010080e61d0017ac80542f0acc00380800a670021d480cc08b24c002e0802a73018a388080081af1700051880a0080bb610004088018206bc8009ecc6b2c000a080017b4dc17880080238880042080063d00245c804e080058144b70880a60e340c00020801a21003188805401ed60004c0810f33004e4880c00800d1f0014b88038080dd69000cb8803c024da0007801cd30000a039a5c0048040344000c08001b1080028303acbd00ce0a3748002a080017f080021d0098bd00660801a930177988082080083f0094bc804e,
  0x5f2734010e080042d0035b881760811f2d003ea480660800409be0f0081cc08016b50a9308803c080028722155080621d2f6c014e0813409002190821c080016f08001cf05ec0900560800883015514805a08019a300e55880362bb584002e035df0003e985ae400640800e8f0025bc80722d4848001a08005d19dc8bc80220800107013f5080325e78040018080244100be4c8066024c70008a080fadf004f948024083e0d10001c480281b78cc029a0800bdd00ef1080e022e170009a08004c73275ac803601cdd002ee0392dc0096080076d0977888002080048b014e34805408013370026b4800c08ca05100008c80725156c0006c041198009c08040f7010ed080c40801169069c7881e622868400200802beb009f5c80060800e9b08b5508004080013700c6a88006080621d000534805c019fdc000423efa4001a089c023000028802808003290c0eb8857235e8a4014e4e1ae80104,
  0x1e938002a0b88615000004800c070dd4006a07e9780014081d9230005f08012081264900282480884dbbe40056080065319cb70805886940000f005c220002a0353f400443e1ea4011208fdec7000060806c1272a8004e0800959002664802a084a4dd00034881380339d80062098994f000014803608015910083488072020cbc00240828df50000d4807608003a904faa080560653b4000a389a60009015bf4000d826f790005a42941400b608394a300005081200a2673300001080ac080085d178158805c080826f001ee08066080ebed003e74830001ce64002e01b948007808007f71006c880ea200c64026c6e68fc002e080007f0800593026b810020080c461000640802808008c3001b30800e8014cc003a08001750435608014082655b0001a880b298252400da03b020001025aa00001e03addc00503800fc0028,
  0x8000c5774750802a0801069001404801e0810675000120802a0806d3f0109d480b4080159715b61c801e639ca80060661db8000211f8840066617ff8001c080080f021ea080064b216c002009a15830000148036080033b10595880a656f87400d491b134005808085eb0005dc805008004bd20a4cc80ca08183bb00045081aa09aecc01560d04d001981157a002846fb6f8001208007cf003c64800a046aa000140802be7002008801208074b70003f4802a03b240001805611000247c6bb800660c41647000004805a0803b230018f88246050e7c009ac008e800020800a8102af1c80d024c8640014081cb3b001174800c30113c00340d90ec0014080b84003409a2ccf00000c801a07334800e819cae80026a3802c001c07bce400ea2031f0001208000ef2df1a4809039884400780626640452,
  0x8004e101b89481d40821b75000924808608018670626688486081223900119c83d0080085f002784802408000bf08002410bb645001a080032b282df0806c2c5a0800ac0800aa9003de080180849eaf00003080120801e4d0065c4800840b244000404d16c0042080078d4ce2d0801e03384c000208000710800295047031008808060370068a08024045a0800244e9030002008001b70d07308046080f4db0009cc802008fa03d000044805e01fea80038780c880010080002908001370e5c6900086a283800284731a8003c0801e4900afe0802008000d308000df072e210076080f5b10002ac800e080f4a300012881660813ae300030c81b2a5bca8063c0809463002710803428576800146ab8600028080015d18fff08002036b2c0028051ec4001a0800907b127b8802a080aa1500136c80340803463001c7480080808923000b3c801c4435a4006e04f62800780800905011c38800c0b6f6000120804a5700071c8046,
  0x80061f0f59048012019dd0007a01a5240030080306700cf34805802bee4004808020c3149274800c08008f5149fac803608000c108004c1015dc90036080750700081c8048080051b005c34806e08364c30002e0800407c45800020802dc700240480280801345115f44803c080092349ab74802a0803b03000a388020065ca80004080006508000e509c991005608003f5275f0c80282ab4cc000606d9980026093cbf500002c802e080c51d00060080068b46c4006609fc7800020811b670002b483280800d1308196c833c080043f003e1c831e080010d02baa0801a0803a2b0011d4800a083182f0000488024080020b0800313020df1013408c472d000058802408041110018e0805855f590001294a5d4001208006d9019e48803e0801ef70b6404801208501ad0000e88036aca03c000608000c108001f30418d10034080036d08004090061f9002a229b3c00080800a9730b0ec800a696450002c316bc8004c08002b319b90080180807d750003f08012,
  0x80132703879c80e4a2b72401b808603c003414169c002c080727f00286c80460801b7f007db880141b64a0004c860d7800a803cc18003c080165511964080b00800445014f208028479b50006008003734aead0802c081bb3b0001d8807c0801e71000c00815609c0f6d00000c83620800e870e2450802804e0c0000e07a16400121d020001742a51f801d20800d0317109c80e62ff4b8003c7c3670001201b1e4000a65e2d8003e106954013e080047f8bae00807208002590b425c807608009f707fcb0802a384bc4001208056390035e8804808000f10146588038080160f000aa880100800151080020b00f379018008a4f11000018803c0e66a0003c080222101852880060a941c001a080051b004f88803408023a70a5600802602fcec0012523510005e080040902060481460800af300153885ca99799c001eb269e8001e1248140004,
  0x8005b3065274803208574af0000708052092084d00003c802a1247e8003c8a1800011a03b27406660801e2502bb008014083a280010025548000e080122b2daa7480160802c9f009d50804408c08dd000098804e0642bc00300804159026ecc800a049f3800500801db7085838800408001190170d0806e0df11400100801c4501563c801a08019fd16690080220fcb1c0002080109d421c8880704d2de80026080425b039ea4801808004a304f304813c083799f00030c8170080232f03a36480460e27b800844000003635fb0800e0800f53347194801e52ea8800220a208ef00000c8002080065b00451080f019b1d001082a7b2004680800ce300c6b08028080016100cfc08048026af0001808004c7bfa600806ed2d13c0064211554000208059d10034588022653d840032082edff0002508054023278005e080224b0239f4804823e5fc0012085fe690000488066,
  0x800abd006a8c80307cd40c005c8262a4013008010a30014f483b612dba0009a080071f009e4c800208002cf01c1c88012a1825c001c08026ef000654809e0827b8f000070800c080022307587880520274bc00e612bea8004e23125c006608003470f386080d008002651a00408044040aa801d2080008902eb2480ba08000b50952e080e00801d3f00f560803098a68000240802753067348801e0865dc00221b4f980002080d6c7000674801c515334002a08021e902f208806e080909d0014248004081e20f0003548024622ecc00320c444805f408006070483b0800467fff8008a05f1540014081348300051480340800821016e3c801a5fa170006408006bb0041e8803e03c67c00e40805e2700d09c800401b6e4004e30f660002c0800e2f10d4c8801c0823efd0006f0801a0801dd7001e4c80661b17f00172080045500ce04803e0801b3b000e50802e,
  0x8008a501222880320804c6700a1a480702fcf34001a9182600018080079d0869f08012080ea89000154802205e87800320802a5f0262f4801c01ff44016408000bf049064814408002f5043ffc838e08000c105d60080d410a84800780800d0f0bd818820404312000a0080006d5aa320803039bf400006180000d7b44acc02619fc88002e080715f00480c807a080016102c5888004081b82f000210801a080047f005924805e0800e950c6d20803c0390d8008a3af434009e104ac8033c03aa60021c1af1b8006408002cf00516080060810a6f000144800808442b5000134801c25f8b4006c08086e90093cc802a0800c5f010fe080662ed4b40132080babf0026d0800c0800f31001338805408002e3d07b5080ae08007c90224dc800203a390007008004b1002f10801e080888500033c80e4080254b01bc24802008db74000a08055fd000d38801408012bf11dbf0800c078bc8000a,
  0x800119076bb48006025260002008007d30add20815c08057050007a884181b63a800320b7f14009661c1f8001e08018a7002af4806401d61c0060080007102ef7480060227b8001e080006508005b3031c2d006804c594003a080305502ad3881be080e97b0003f48006080047f14bc90803a044dfc000c085354b000324801e0800257080026900a6c900744213a000043c9648005a0a2d0c300000c8012153b400032a36f7c00c641fd70000420b788001a080004308000613e626500460800011080002b0df54900e00802aeb0064d88004080107b0441c08038080023b007750807208027ef04cdd481780348840576080474d002e508008080031301ec80805a1d2a5400161777e00014084483f00008880480809c2f000868804208017c90529cc801e023398000408006070de1e08018061950004208006d90130bc8062070298011e08054a9001d7c800c08000a30f7fbc800e0cb1580010,
  0x800827576108801208146a50004448006083846500004880981cbe48000a08000e91b51fc8014cb5c3c005e080032b567ea082fc0805c0f008918802401a2a00046081ab4f0002348050c1dccc00220859c69000090801abfea2c00060800d03369890803a080445300ad1c80060807ea7000210800e0802c5900191c804226f690006008010e72b7e1080ac080397d001218801a0802969016a248010080815f0002ac827e0803cf10008a883341a01c0001ad3294c002a080118d0229488004080134f02a4b0803686e134001ec0c43800060800a3d002934802408001f7016b848008080013308001c101666d007c08435c7000084801e0801b9d021b70802a06f9fc005414ce74005601b6f800b209633c300000c801a082674f0003d0804641592c015803d21c0178b5883400500cde8c000c086800500017c805a5869e8002808000ef073de880303ab9a8006e08008ad0442ac8010,
  0x3ae804010a061fb80022080193313e66c8014080030100c4dc8072142a6802766199fc044a022a380012080035b0109ac80060800eef35db7880040805b49000ea0804801e0f0000c134478001e08175490026dc8008080410900337c80043a41b400720800d3d057fc080a2080069d1a82cc80c017f43c006e080215b023620815603fdb4000408065c500ad04805608003730050c0804c06b6e80054080019911700080066c564c00140d663c003c082978300044c804008043570167f480120803d1b0006f080560256540028081f2bf000684800c080044f223b0c8012080a0db000d3880380801a2d0b6c18800a51971400080802ccf00059c8094053bec000c080004708006fd04235500080556f4003a080022d06b46080720800ae700342c800c08294d9000bc4801208000c508001010a920100c827089000ee080028d06a644852a084ce250002c0803a0800d2164853480aa08013f30019788040,
  0x1ba340001008002e70a8c60800c13cd8800305af82800061560b4009c03465c00020498a0006640efc400460800565012fa8801a080359b041bcc803a05472002d008000d30c66c0807e0b2be4001e3428b80018058a580014a52ab0001e54ed5c00600a02f4000a08000e50350a086a219b36c0038563fb4001005e044003208562550001e880103e2038000e9268f4001e1dc2d0004e1e11d4001e080107b172be880d008002d727058880780803acd0007f8800e081757300025480240802f450018748048bd871400603e5664002a080002508002090abe01001c08007e1118458805c080c365005690804e07e40c0072080009d08005a7023db10114080fd19001bb880220804f8500360c800c0ff2c400320b673490000088006163f3c000a08279d10002588116c26a9400820800257033648808408004cd4d4810808a,
  0x802dc5056974801008018a701473c80120271800032201514008802d00c0096080094f0d13a08006119e440044263d1c004e22ee3001b0a341d00240032c900040c04710003c080030100f4f8801a080019900cb5482f41561e402f425c894005a08013f900a960800a0bacfc001803120c00120800c5b0029288012080064101fbe4802a5f4e40008c6cfc680016085294b0000548012081087d002478804208063ef005ae4800208007cd017c50810e08007c9006c5c80a89cf7cc0016023118002a080add500039c802ad8cdb000723ca6d40024080161508f3c48026023f080052614cdc0042080531d0020d0801808000df22b6c0808652c0e400707526dc00b60b06d8031c0517b0014c08000b34325388004035b5000c6019c1400020800d8d02438081000331800002044864001e,
  0x8524e10001c082c8141f3002180818251000280815c025bf800281650480056080121f0020ec803601f4200084080556f0085e8802816c7b8000208084f1002b64803a165990002a47c9340030080652f003ad4803007d964001e0800115066540806608001b704572c8084080016100f3e4809e081f7c90007d0801c08020a100d6088042789cfc004208003e50379b0801e03d37400c2021f10006008000c10800151015b31003419aec800380aaa08009a083114d0000e480960802abb00c888804e080b9ad004bb480662ecdd0003008006a3488910804e08015c508fc7c811a514e60025a440f2c00160804549003540802417527800bc02050000960810f61004ebc80228eabb0002a0803c6b00e73c80b00802da902d80c812c0676c4010208002f504b680821c0804cf1022dd88108080028d08004810082e9000a080014b016074800c080a3550013d4806c0805e730008dc8038,
  0x1b684004a082bb610000688012336064001212f3e00028359c10003e0846345000164802a27a1c0006008062db00aa00805808317b7000270801a0e939c005a019ee800420800269a500dc8052170c40003208010910500fc802e1aa480001e08028810007ec80a4b67d3c03cc080015b00bcec806a08004450134708012b72ebc005a080032b00be98800208004eb1728348016080033d019a8880380800f59054ba88084080102b0084d0803a0252e4006608002091a71b0800e0833d4900012480060800fad0077d881ba0800a3d42987c802408067850003e4809245aac801a40806b8900088081840800da301cd58800603a1ac0060100003b080006b07446d004e08005d105c790808007d5f0003a10986c0002080028732a7a880a22d688c00d008010930196a48026047648004616ee04001444d8e4006008023290018dc800605d9f801360800511005ba4821e,
  0x14be3c005408037a9002154800e067078000c082077d0002808078092090001802d2e0001808003b3019850803601c6ac0006080049d32472880420bac8c003a070a40027645642c000205d4900018082ed75000220806468df48000e3bdfd400300593440012126658004201b3ec00820828c3d000150805609ebd9100001481a208004cf00a2c082900800e57001ee080a608001cd0800481017f350072046ad0000808388ed000160806024c6e0000c8ce9e8006c080b821001870802e37a544002c080228700377c8064080b8af00117c80060ff94800861c9414005e01e42000080803d7502ae90803a02a1bc000c0800c25003f0c800e159ef800100801a69087078804403ee0000e80801115009510850a08000f1080022d117bdd000c88eb94009219652000640801bd1009dc881ce51dd9401d608195e90023f0800a,
  0x802329001a28800c0b8f8000e0b152c00004080023b08002cf026ad900020807051011614801203d9300012084227d00006480161a82c0008c0806ff700036881140800233012d00800a080da71000234800e0719f0007008005570043b080a4080026b020ca8807e088e0e70000a4801c080083300ad1c87a00355c4000608002654dcc688040080017508002f90118990008ba68d8000a08349a300020480020803ea1035c8080401deb0000541d97a8003008021c1000d98800c0823e8b0001208032080047f00f7b4801608000df080026b031d11006808016130d6180801e8bc574000408006a1003a2c801a0c71a8002808c079100001880020800943010d9c802808f12400120801f7513cbc08122080085f01901c800c03929c00160e2c0800841ae3500012080163305cf6480f008013d900a914809c0842e7100041480482822c406e408627ef00002480262ace5000280800329013080800c3580080006,
  0x7688c002e08054910130f8808a01d19c0012080a553005a0080026bfcb4002e10000a701f32080502cad0000521aef1400480800d8106fb04812c081725b002a24803e08870dd0000f880dc8bd7c0021808013d9009970800c7bc47800341c5ab0003611a024000e080210d001bb88016080ac570006fc81f80806f7900027c84940801ec50871cc80901bb63c002443f01c00480bcecc004208005154b3e988010080107931426880080b38e450000088058223968003c08003ad15a950800c08ed0f70000188030080e08f006f18800c028ce0003235973400a0019f74005088d7dc005801d13c001208628970001388066080963d0047f4813a03d8580060078ed8004608001a301712480f886dab401b40800595031314824008001854e1d94833208004491b9c80801613d5bc006c0808ac10047ac802c045af400120803c430109008034,
  0x8000c503185c80c4116bbc0006080a88f0002408006082a3ad0006cc806208008f9002db0815a02b01401520e35d8008e08060530074c486d21aede80020080016701a138800603c95c000a0800b9b54bdd880b60800f17618974802a0b3578001208da7c005abd66e0000a080025901719c80085fa4dc00180c0cdc000a2a5e3800600802ba5023628805c0271000030038f20001e07181c00408406cc0024abcce4003e08095b900442080ac0800a13ca105880f00c6c48008a080b14d00092481260853549000378803045ee6800441207a000d008081df00ae0082400478800152080146b0024ac80c40801b4100084c81260b4a9800440803c1f06a18080180800a9f007eb0807e0df0ac00160839a61000138801a0802e3700064c800c080273705245480122fea7800520800e950623f480fe0301b8021c0801567003be08126,
  0x80fbb1000660801e73b7a4003e094c155000028801e08000a70688e4800cc59fd4007632e998002c05a4f0000602eb44004003a65c0008080042d004ff4801e082c587000568801c080156b169a4080027387cc000a0802149002d48802004bef801980742d8001c080005908000e9297c01003208137a10027ec802208000f101c2a8801a01bbfc002a0a268f5000010806c0800191d9145880a804650801568c41b4078c08023b10012bc8012049fc0001e080539902c27c800416d55c001e0489c00006080055d06cc3c804a080023b0160a080640819867000198801808001c9101bf8801a080f72d00263c804024c9cc002c080c49d007ed4804603cb1000120800a3d1caa0c800208509090000b88048080045d08008a5003d79002259117400240800f950569ac80180809f77000354804a11ca98001c08315eb000690801e0874c8f0000b4800c08001070800517019b25001208002f9231c488002,
  0x8050d50013608106087cecb00015c818c080ee490006fc81220802d6500cbc88070080007f08001c90e91d9012c01e0000054158958002c0800029080003b8879010048080021d08003fd00a2d1004e0b38dc00220936f0002a45654c00440235cc000c08839810000ac80760254d001be080d489000a1c80b80800dc748b22c80320823cb90002e080060ac66400160235c80002080a6f10042d480067ca558000c0800985012200814811cc7000f208012bf00166c814221178804c20809e2700747c80260de2f800104a5f98001e0800125028d4c800608020b1008d908050084042900005080180804e9b034400801008007092e1760806208017e107facc8004083d4db00060c80560807d59006218801807c0e8002e6d7b2c001a080383300053880360801f51009184801e7b550000c416d238012816b3680138080148d026d2881660802dc509a59c84080802e5b002d9c813208003d11b1068812c,
  0x1b768c038608107fb001a2080526a2e7c00424d3898002c080204d0db760803a0800869003aec816e080a37300021080540361f80014062b4000483b851000360801669002adc8022080132d01bd80804264df0401581c13ec001c0f468c000c0800c4100c30c808a082f857000258807231080c001421dffc0078681b440010180000bd6d274803215e348005407214000b208024f700a14c805c0307c400183aed1c00ba08000495e0000806003b740003c03b308003c08007c911d730806c06f988004c080f6eb000120803008001cf612480800c080a76f001e48847a08000490800095d7c6350018ce541c00742a7984002832795400020801e17065fa8804c01dbb0001a7b81ec000622cc70005a02411c000a131a7800441e2a20014201a2d400a408003ad0077a480360804a5d0003288084,
  0xa4de800064480c400d0086d9c00144cc054001c22644c002c1dcb4c003a08005f3889260802008035e705fb6080280800f6b135870802c08092c5000278800a080023314883c807e080238f10a8f880302e2af80044b7a70000a008002418ab4c080f2080206300f89c800604b85000547fd01803b82b46b802c61b5974003a0806c05015078801e08011a7018084800c0801271008d9c80060801a4d000ac880140806a75001130802ab3fe6c0012061558000c08000970178a0803a031074029c01ad44006a215fa0005a0ac0d4002601e2e000700801d2101a4c08044084d98f000088801608097d9009bac8024081bfb90000b48062153280002208023c900093c805c033574009a0801bd702feb0800208006071c14ac801e080501b00235080be0829fe1000294802c08a11c007e06ff40001c0815163000d68809808000f1080012504eef94136,
  0x81e751000664805e0803b7b0210908038266f20000c08001374eb858800a0e327400480824a7300033c80021593e0001c0308580048082a9850001c88050080010f405fb8811261b84c00660802e3f01c638803008430eb0002e88078900d9801149331b00254493e2804360802abb07a73c806808016b5001994800ca601b4000a05940000960800c73058ac48032080043f0036d0803016f270003c08e34730000388042080177b0bf6ec80101ac604001a051a400082a5fa8c001e08099490007808020080050302254080b202612400361e0750005008018c10800508018cb086000460b42ac003c080201d0007d480320e2bb800420800ceb90969482340801d41005fa4804c080119b03b60482ea080146b1a78e0811808000350a05f080483d64a0000208093e500af84800a0807bb30001f8800e0213ac002e0f03f000ae0800503033b4c833e,
  0x1d3c60002a0337cc00dc073464005008015b50cf99482a6045d5801b6551444023e081a1c50000c081d65d114400760801b37041e38800c08021af051e10807e32c9c4007e239208000e0801115001a8480880197dc001a059d580028080044511d348801e029e8c002ad35bb800a8080154305be7880080801dc5024488802a1b4504003c080158f033964808208000970599e880f0080b393004218804804ad4800020f4c0c004008002dd43d4b4801e0bf62800025a4ed4000c0804c3300178c8012027c68001c158280000c08080ad00877880680817b5d000388801c0982200192b33eec02700805e390033848002080383501ac98801e0ac3dc002a08ffc8000608014750057f481740844acb00017c84c232a97001080f0c40003c080128f004ac8802a080062308c56c802823ceec001808000a3080024b0293350014,
  0x8011e7040618805a0803ffd01979c804c08176cb0004748224024244004c08001fd00bfac806c07179c00200801d6900241c81da2011d002ac080d4f5005338801e08025cf0312348016080143300df50801e08034c9000e1c8012290730001e1bb2440006080387d001f98800c05f550002008004bd150d90800a08000f1080010d17199d003c08104b30002f4800c03a44c02600800c31006fd48052080071f005388803253051c004e080026908002ab01f359001c081cc81000ff080aa6a4e9c00280e999400686f4ef400423051880034080013307f0b0826c0806b23000808835e08d12c00064f911000628d9ebc0016053ac000e6104ec400360be6d800760800f0d02b0748012080094d093dc8803c080107937ed80800c08000ef0263e880120801da7002bd480441d4614004205a77800d608000b3080011506942d0002080095508009eb00197900182e50f8003a0974d1500000c8062,
  0x86d68000603ea1c00ca1b7b48009209e48c000a0800f472d7fe08098b9e8d000ae0809e5f005b9c801203d9d000880198600024080dd9b0017588012080005909729c802a05b62000360802ff904eedc80a2080013d080035b012ed1000e743d64005e06bdd800f008008150524e8805c0807669000c80824608026290032ec80460801471002298809e08070630100f4802a081be53000a18808201aae4006c080fe630003fc803c08027c500083480141b349c013ebf1d6004140802add006758807608017d500f294800e02fab0002808000470800151484261003c080394d0009a8801e0eaf0c002408005cb15212480020800b150084e080580807b1900087080840804307009018800c08007790129908068080564b0137c0819001ce600092326d5c001801dcd4010801cf4c0016085c519000030805a08003a98e88dc8024ab6fe4004e080296900274880aa0800407064274807e,
  0x24a2a8000cb4ad70000eb1793c003a080c15b007a40805c32b2b80030080163d004ec8806611099c00780800ae5278b24800608001c908001fd014961004042db6001220d6b2c00ba2d9178015408000c505f28083de0a31c401f208001b10ed1e08050080c25d001dc0803608027ef0013e48030096fdc000cab373c00100814e73000804802a080004f0373988062273704004c0800e8f1cb8dc809ccbf304005408903dd0000e4804a45f06800460f3bdc0020025d8c007660c0600014080002b08000adbf37e9002a05896c0096080e39f000118800c08000e564f4208052046e0c0026134db0003c0805cd100125880249296b000d20802669028b9480ae0808a5f0067f084e40253680018080218500172880026196e400289665f40044c8f41c000a0b8188000608008cb3ec85c808c0800137c3b1f481480800fbb0025ec812e,
  0x812b69001be48014094a5db0000148022398e50006e01f5740040085568d0002dc800ea19e58004804dc9800363e5bc400f659c8900580080247f000ab0821e0832039000074803c080026b00725c800a02575800440801511000b6080600802987000d608054251ee800300805e270011f8802213713c0006080010701a56880260803b7b01943c80040801a4d000f0c804e033a6800480c2ef80008080051b0526488052083797b00011480484a30040062040940002401c0a8002a080074500f6a4804608000b5080063d01f609003e080dac900443c8124716e8c009605fda800bc03f6d004207c6a3001f601f28400c00800101090abc81be037b98004008079cf00190880320a010c000a0802ccf010410802603055c004608000710800241135b290008080c3130015c880060c100e90000048022029fe8000e0da2e4000c081c1710018f4805e,
  0x2cec2c007e080834d000e10802cc34e3800061638ac00041a77740018417e6400480803b1101a70c804802e88400503add1400160801cb7034398801e4460ac00120be818001208001bb009f24801e08cc113000078803c0800565022bf080180d75e0001834bd5000066c4fec000e0808077000358808e03d3ec00141cadf4000464a394003808021c10fe164801804f3ac00040bcbd4003608043ed0098e8800c08094b5001710800e0803b21004c0c807c08001a301c3ec823a080a6e70002b8847a08000ad080033507835502fc0bfd7c00060813c5d00029080064a5abc0010080123100f56480aa0811ca7000230805a0704cc0004230dcc001e0800b030114a8801e0290940036dbbbb00024083d7f90000488014088605d000040803a0801d21132c6c801a2a4708000c08000e5080044f03548100541b39f8001c4b37e00012,
  0x800eb1002db88034260ca000860800a9f009bcc81860800923619da8801064e858001e15fdec003e080153d00227081d4024ab8003a080033d01455c80061f5fa8007209d074001e7f76e8004a08015cd18ec5c8006080481d0073e88216080429100200c80340900b4004a790fa0003408001f7080038b00778900848482500012233bec00a81646ac003c0303e4004208000bf954e408092080354102128c817e174060002a0811339000234801a08000e3018ad8801c01b660000c080c5a1000168800842c2d80028034a2800861e14ec0010033204003ccd5bc40072084720007a080163300682c81b608001f708003d100bc81000a0a6f13700000c809808016e5000a9c8046080007f0287108060080017b72c630803e08000e31220cc806c08030790179e483b4338794025208009eb067f1080a83a1740001c080035f0062b880181e43c80066,
  0x80a4c5003438809c08002e3210480804a0ac91c0022089d180072081016b0004d481b80805a7f0021448256080049d05c14880c20802159006ac4801208002a1057b00802e084a62f0001148020081654100058c80e81661dc001e08c80801380801aad0039d88018080e683000108803208001af0547fc800c0804e17000c44807803802c000c0801dc5005f84804809a79c002e0800137080033500d1890090769038006e084ec1d00005c81202fbe7c01ba080006508004cf065ad9007202028c0002255fd003d608008cb003bf4814ab6dcf000568f5d74000c02308c0034040e540066098b38001414ea5000040f913800140803a6300326080600f1e20003a03ff540050080609d004a8c8016784e6000bc0800f291b67b88208046038006c16b84001808445c000a40e3f18002e19bf3c001807002c013a08001cd080023b01be3902b8,
  0x8000650268e0802a0802ba907d0948002560f98001e32fddc000608002a500adc0803008b8e47000020800408003d7505338802405511000960804f25000e7c80740800cbb0ae3a4800608007db34067080c0d06d90003a22743c0086489730001c57d45800601272780020080c9bf004948803a2a7044000e080016102cca88028081dd250001f8802a081ac330004448072c13f200020080013708003cb017021008408007c931eb08803a0800083080008b0a97f5002c0b9e7c001ed8877000780bdca00060080006708d9a084cc13b5b8000e01a51c001c0800107978e3480da08012d1025d80800a066444005608009050397c0801e080051b004424807c08041ef01974c800c0374c4002c0800c07529b5c806012abc4009a0c6b2800b0107d68017a1089bc011408914d700001c804602d720001808007cf4962f0805a08003f107f074800c02c6640036,
  0x378ec005e08000490756308282081002d00012c800e0487700258029960004c0803ab70511f880028d3e240106080254b001ae880800822f8700120881660800a99639e94800e4c5070000ada50bc00b4080002b0845ac804405d87400d21889a8012a084c24003e7b480800060801d3902bc7c801e0430100004537c480006080d70900057c80242bb51c003c634644003c2d3bf40044080e31100019c844e08007370f2d60827008008f90302408068080004708004ff04585100067db2a4000c080a86d00170c803a026aa80006083da2f0002dc8056080011900d16080480800517006350802e04053c000c08002a101ae8c8026063190003c08756130000f880c463c0f0006e08000e501abfc800a080247d06d02080127f23b4001a3bf1e800040800397016b00801e03ae54004210d640023c175c28049608050fb0004bc825e,
  0x1ef300042084ac5300030c8002080009708001eb0341a900280803aeb0046f8800608000fbc0fda4800e0ab650008e0227dc00300a395c000c02b0a400380800377013e5c8142080033b0059b880aa080033700524c81cc0800d133896c484b049127401a41238ac007a93572000460838993000084801a218360001c080030500ac98800c08001371f7610800266c1ac00660800c0b09b5c0805e0236ac0020086a7b7000104800a080097105b77080260800b294655ec8072080010f2d160080d0080025f009ba080140f6ec8002a0bc873b000004808a0800b65071110808401b65800b220e11c019215264001fa08049e7001da480220790c800200802a0100dc8880723695cc005a08042190067d0800607b25c007805cd74001e08109b7000368804e0800e3b73c84c80060800665005cb0805e08000b50ce76c80020801835002750806a02aabc001e0800043037c80804a,
  0x801069219634801e08000d308001cd011c39007008068ef0076f88024080059f003720802a031bb40018080020b3dbc3c801e0846151000060801e080006d080013905d93d00720306c0014c9614c802b00800649009f78841c1fd510001208001e708004070095d5003601a600000a96c84c00120f499800020800cfb028e4480820800313006b40802001bc80000608035e700463c801608004c1006af88030183a08007a080024b0157dc803402fe8c001408001a304702480c6080b791000148810008000950266b88018081fc1f0001388014037b80004e03dacc002284c120000808006b93d2350802409493dd00003880220802a6b0866ac801a080013d0b0c90805251839400f80a9f0c029492d4cc02820800f95068c90829408018c104f80880900800e1704bd58801001cbd800440801c19003c208016080021d080060d006e650008080a91b00506c802e09082e300004880bc080103d0d1ef080640c77e8000c,
  0x420ac00420864c9f000190801c0801327017cb8800e08020650ae16c835203208801640801aa7000c5080280802e39046ec0803cc6b3e80054924ae0008a080004704d79c80200fd67c01c0a6b684004a080092f003538806008017770358b88028080051b02aaf880620cdc0c0040080008b13e0b480e40801f67007b0c809608002e709c270801808000c5051840803808971000b203db3c002008180d7000154800c080474d00ed8c808a08012fd35ae808054080050900c188805e0801cb7000e9483620a9e8803243e9c3000040800c2f0d16b880069570e40020208604002808008bd18798c80128589a8004203522c001a1e055000c6080263b02cb3480d8091b34004c11f63400620af5f8008e9d1214002c023f2c001c080007f0782dc800c0805e27001d34809cd09ddc0054347964009e08079c9000478806c67afc0001e,
  0x36230c000a0802f75002e08807a0802c2f001a8c80be080035b040968804208005fb3f19d4801e081005d000708802616f3f4002a080affd0039f8804808002e300fea880780b1f6d3000008802a080b7950035cc801008002390067d4801408047ed001a2c800c384d3c00d058d4b401e0080623b0005dc81221f85b00390a6cb50004e08002ab0992b4800a0800bcb0243608012211cbc002a02929800120422dc00720801763001b6080d4127418013c0800053080028d043801020c08016ed22f928801c0800db70044d0802a080248501920c80a40800a613fc614804608000df0105d88038080002b080017b0bf259000a1c185c00240f49d400481d5794002008016a90022cc80220801069001b18802c08008f501717080fa508be4007e03e6a0008c0810f190000f880a202586400c0080a3ff00403c80fa40a670000c0974880096080362301b0b48044b4863c002408046250004548114,
  0x7bda8017e5b80cc020c049b4400700800c410554c482d8082a5e700009480ac0803b210004ec80669db63000381276000018080b9930011f0803c0832e19000068803008081df000848803c0e4980005447de680012087bba70000ac8028110b44002a7b795000360800fb50167f4806002ebb4001201a4c0005004bee000640801e4d12d968805a0417cc00e4595e0c01b80800f0b0021d481f2195518008e080b01b001eb480203c8884012008003b903352c8066080011b0676a081c2080015d0b3c14803431884c00080806265007fcc80060800ef9003388807c08070ed0004208030080100f13c2c080120800071080023308accd007803d7640006037ce0003022c740005c0800295437d688190062f88024c080009713cb908080326b300106656e1401f208159b30001e08008022430003c4ebb88020808062dd002ef8800e,
  0x80096b0252ec80541938ec0030080c173003e5c80840a771c001e080a58b000fb08090080f7910002f080720261d403f00781f402da01bcd8013ab2004c001008005290550148026061178000401d49000380fd960000c0c06980004080010f0800329076b01001e0800f31006d2c801e03166800bc08012b54235f0802e186e7c005408030710124ec80500800de500320c80061c1e60006a08006530bc1b480120801bbf01a0e8800c084007f000150802c126c88002e021fe4007e0800301186d208314201328029a05ae8400181ef95c002e0802b690091f8801e01e44400360809e5f0029d0802a08000a7ccd38c801824000c001aa6880800ac427800002a230a84002c08906f10000d4800c080c5db000f148052080e1590004988084b297d000080816dbd0003808012c4d7f4000c27c18401240802605006f3c8062,
  0x8043f900a2c080021ed334006c080a943000af480288389a4000208017ff1774d08006080017b08003b302a97d003642720801086b9468005e080094300f4a4803008000c7080016f35316d008601e56000f00806e75003e0080940804c4b026e68837a06343c002a0800095080015101ac5100300800907005b3081d4080a41d00048880a00801c3d036d0880024ac0ec0006dc100800402adf98001a080e287000494802208029e3002340802028d300002808001bb889170803c080031d007f6880aa82df74004e0800259006cf88048b0423800100800b9b6c04f8812602229c0032395ac8004e086527b0000a4817a0807fc300039882bc082571b0010e080ae2fe9d4024c0801ce10014c4823a0a67280014060830001c606a08000c08005cf00db008014533eb80052081c19b0000fc80140a6d0c000a2bfc080050896cf80054091449d00001080160808b07001cd48014,
  0x2271000083168200022080093542f33c80e6080309502ad1080460826c290007ec803637fea800680800355007c58801c08000e30186f080182b4be000060803cd100693c807a0800043080007f155f61008a0871b4b0000648186080c2cf00014082dc0e5d6800a608008e9002574801e080026905dd80802a080069d09d9a480e001a87c01ae07b150022a082244b0002fc8060043234000a080011958a1188038055d98004e08010510012a4800408074e1015b64805a0805227005ee080120801ec7014ab480080af754002e08009e3007650807209948c000e0803d3f0035b080304e53900052028f5c0008080300103410c808e0800c5b00cba084d0080919d0004c080a66a3e8401a40800ae701b06c80b60803847003040806c66c3f800700455b8002a61ff740012080011501a250803805dc20000a6bf5a4007208471b9000138803c640b30006c540768000c,
  0xc49e7c002a080013301a86080d0091e00000e02c884004c08030550085ec807a0800985463c288070099d980030055b1800540800b47028590800e0217f400fc04f45c00760800b2d0c7b9082ea08052a5012f8c804e542b00001205bd74005e100000d08000531b1e61004a08195a3000de4801008114dd0002ac80fe0a7db00064080170f0031988174080001d08002950c33c1004a19207c000a06d2480060080008308000b3117a3900441f0f10006a019efc003608034af000990801e081540100228c805c080f02b0001f4803c08086c50023b480340aed74047a080281f018828805008000f1080020b064b290078518e28004c3994e000269b669c0016668a48000802588800780869c65000068820a77cc7401a2080fe9b000150807a63736400b801c6d400720800a750283c8801a0801d5302fedc807e486358001266253c00340cf204004e,
  0x22d64c00d40326a4005227b868003e12de74001e124eb0006003b290002a08006bb02aa7c803a170958002a02085c0014024d940076152160001808015170514b08006080011500e1b4800808ad3ab00001c81ce0bf108007c08051a10006c0803c08007790264788056080f425000cbc805a080b5bb0023c8810608026ef0080c480300804fa500fec4805c0801849145e8c836c08003ad020f848220080282101c95c814a0800737004b4880920801b4702300c801008dbac00180804bf7000774802a080166d00645080120868fed000054800ebaf290002e1d1da4009808108c100017c800c0804fb700036480100803a310013a4800230ec38009408005db08d1e0803e08043930250e4802ab6d470001008000c7027cf08018022e00002408032150095e880320d4d4403b2080526d00ac50804e0801145049ca4800c08018eb0029dc803808072cd001aa4801e0801feb0052d0804e,
  0x1acf7000620800b11001984802e0804e3701e75080300800a21034110801e08005ad51399c80120802285080f7080360d80e4003c08002e37729ec8012080006b08000c50c454900201797e802d0444128015c041dd0003007517000040800281024ca880061b82bc0062080065b1b039880040805b010018308030080a5f7000c3080965010cc007208002cf8196c0803c03a128001a080009d080013309865d0070024cb400087270cc00a0080055d0823d480320803d2d000500803ac2ed64002a0804b59001248801408058c100f9b0800c199168005208007450f9a448042080085f0fb8b080142812e8006c040870004004cfb0000808003d1006040803a0800119026eec821e087516900005083f4080be9300019881286d4e1800a008001af195798809635d18c008608007730023e0801008404ff0000c0800c0886080018105c780012080771d000a2c802a08000ad08000f1056a010036,
  0x8bbb130000248524102f2c02dc0801dc5005294803608006bbb7a9c0802228c64400385942d4002441fe240004080293f001074801a080357d040df88004047d00003206c554005408082d5002264802e02deb8006002bae8000c0802b3d0036c080060801981000dec802a08012b50cd6e0802c0809bdd008578800a0f1fbc001292ff10007e0aaebc300000c801831e06c0012080003d080007f23b681000e08033790056d480420800a130802a0807c04156800427618bc0014080ac1500157c80b401c0fc0028a802dc002008001d300825480e802937c0018406b84002ac5fdf0003027327000f202051c01da08006f726e9a880b8cb54e8061a0806c5f0006f480300884d07000034801008005bf01b9e4801e64966800240800b6f0e61908020849170001642078c00060bc3b800080858280006080078b00273480a6,
  0x80f01f0000f4802208e2ecb000018801e67208400600807243001b9c801e2224b00078080217d000cc081b0080016701a22082a60800209a13ff4806008017e127851480c808002b301636c804261c9c000120828793000664805e0800dd50cee2080140800e2f001f88806a8890bc004a04bbb0001e081381f002edc802408d685900001c80180a483c00120800a21c9c458802808002650469388044c6d0a00016085b10b00021c80140e1dac001208037c9002b88807c0804b310063908236082445d0000a482e80d522c017ecad928009044bab8001a12efec00fa24a4100068025d2000241230580054080671f011690803403e328000808000fb23b5c88054082528b0000708028080139f050700800826ce100022c00ec40078080096b125bd48090031d340020080142f00f8d480660813d3300323080280e5d400042921ad400842b014c0084,
  0x8004d5a9ed688264540ed001680a176004620803ab7001e9c80440829eed0001648012d78f70000c29fb7800c4b25e10007e080eec1005dcc80080804b1f002f3c800608002c50b4b4880543a819000060808819001364804608001b108002690269290014080055d080076d004191002e0801039541ac48014080134f003fbc80040802e7f008d2480540802b2708295c803208ebb800580800959019398802601ccfc003c080346d006e5c8070020b5c01ce080004708001672b9f6904100826c47000068804c0859500038090394b000020800408000b50207188074037b7000060832ca50000dc801e0930519000028814a080747b00265c821008021d700d24c80600845fd1000214801809865400060800593018ab8804e08364fd000094803a080033b017688800c0803ebf00d770801e080a7e30030b4803008074890008ac800c18750c004401ff5400462d83b803240804e2b0032408032080038b0143a48006a091f00012,
  0x80103d000fcc80d47e967c0160566fc400a84a838c008a080285b00f54083fe0809aff0008d480480719ec001e0afff9b000008800a02816400122c6dc000481e53100006ab6474002a080051b0863d080320800c4100175c800c08aa8670000d48132251b7000fa080169f0062dc81280800af133ddcc803613ba400010081693f0002a08060080e8010001e08030534c00000e08000b522b61c804611581801dc08002e70197e084d2097c8e7000024804e6590a0003e0806a6900034c8042080166901606080100800425006b408006470b44007203a9b000ec039b98003c08000352c6f00800c7606a800c608012292d4934800a2949d8002603fac400180834e7f0006648058080134900567c803208005d100543880a00800ce500cfa8808c08011ef02c7e08036029eac00220e6f700048080094f29eaa0803042fb400048b1b430003c,
  0x9f5157000010808a3728a4003a314d180296208984011e08036f70042c0812808004090800647005631010008036230017708026a308bc00100d5edc0054080094300f954805015c0f400041a14d400080854c7300017c801819bc9401801d3cd4019008016451eec34803e0801e170039088004032fd0008a0803745001404808c0808eb1003cec80b2080142100d5c080120db93c007e08003b310b4208054d1dfd8000e4c30f40082044178002a031dc4010208002dd018a80825e0808a35009c8480028d6bc00012069274004202ff78011225410c014485224c011001ab0400a6d98000006e0800827d8d7a48030080184300327480663a4008000a124404006208014710aeb208090080058f031400802401dbe800de08005cb0141a480b20805507000318802008112b7000b1880a208403c70003bc808804fb24003c,
  0x29f08000a080146f01da84817c42b3a40294081f2cb00009483c026e8040160080564d01f6a4801a084233b000230803a0803b1b039bc4800c3098dc003c1ac99400480805b1f00084c807a63d0e8000a0801327003ec4801a08000c702b2a08084029e480048084273f000088805e1da9240018080cef50061d4800808004690dec4c800a0800199080024b01867900304f1328004235c31c0042080035f0c855080120469440020097684300001480521850e80024030180000c080006b08000bf4cbfa9005a080061f0026348048034d1c0008d09cc4008208232bd0004b0800e04c01c006003767c003a0805f3b0054c080a202b0d40012080017b0bafd8804208c46c00740303a400f4085149300015c82b808010251bf51c803c0801ad5035dcc800c08003cb24abb48026d24da80082080058101ae8c802a08027530008a080020808c3b0002ec805a114508003c,
  0x8020a10008c480ba0802b6d02c7c0800808006070f69d080840b528801b6035f3c024019842404204ee4ec006a0802dd3000ac88032080387101e0648016080799100073880061d133c009008003010076ec80060800b3f0b286080424700dc004a084f00f0000b880ea080e09500052c80165e5468001a08000e964085c800a080001108000613138010020072d400088080005908001b103a7d1003c0d9308000c0800e57036060801e08000e301c85480020cb560013c5bb7f800a408004e10fefe081980651d00406377cc401860800a610038b881b015c49800020369c4005a080035b038140806426fd480054080f80b000c9080325f91a4002a074158000c080143b29d6808034086196f0000a8802c0804fdb006ec080041380780030acf008003e08d393f0000348024080010708003df00ef5500400800623808fd4801a0c4c60000c080023300c1e8801e119a7c011a,
  0x801543013324806008023b10d0c6c808a080188523cf0080060320cc00280f818400380800cb5305d8c807e0803b11011f088012d3b96401624cf7f004661145ac00180a6e03100000c807ecc24d80020080169304ff8880c608030b900284c8022080024b08d078802a0dcac40054080d27f002b748114387324001243ef00003e0801f9d1201cc8036080112d0017d8802ad662bc005808002b30383dc803e080003b08002e70d2a79003404ce9000da08000d3042d24800a081af65001248806808003b300bc18801c0fdaa0027210c63c009a0680580066080064700252c82ee0e83e000c619e53400440a544c001808023a70073948012080625f001678800608002e30053cc800a501eb800781041d800240b15a00038687ef0007208013eb01708c804e08001cd3062b0809c0acdd1b000008806608000f105bc0c800403adc40006080298f000e888012,
  0x59ce4402065a40a805dc02b190002a081cf850000a4801c080094d004b0c804e080d0e70009d880261723f4008e0808ab30010e08090569940002408002ef03d15880261cdbcc000a0806809002ce8802a080a3fd00c42c808a08001fd1787108048126ba00002a4658400160804633025b908008084b83f0001a0800a03a1f4007e23319000500800853004af0801e093397b00001c802e08ac9ab0000188042080b8d50001a480d2080000b33e9108138080081503780080020872b2900013c80121f5508004e080da23000244809401c26c02e80810ab70017f4817a050cd0009012c93000f608002bd2f3e74802c0810ba90002148088040d1c013e488d60000e375afc009606b90800661a8afc0006080063d0049c080040b4948002c0802ea50005e080165c277c0002054af000e40809deb0002f8801e0bc69c005e4bf930000e,
  0x25dce4000a08004fd02e33884920801fe102b2b482f608041650128c88016080217d008d54805052fc24003008173ff001ffc8004080051128109480087fa38c0022080016700bdc0805036e4e000040805c05000d08803808178c90001488010108678002624196c000446b924002a0b33a0004e099f7f500000c801a08083b900049080040801a05163ba880420b531400560fa9180094ad7c900098080076d095000808a4c1474040e325ff001720800b9b398c9481581ab66c004c1ae6a4001e0e62f8003009765df00001880363256d4002021694400be0800b15596ca0800608054130007448012080091d016dd0801e080074b018dd4800e4569c800ac08006df050400800e60d5d4003c0bd384f00000480244f570c00d608004cd0b9748810447c5f0003605885c004c08003df004e5480420a73e80038080335b0014788022,
  0x95368019e080615b0015ac8490080004f0800061049c8d02ba0800083027f088004023ca0005c0bc3f800a602475c0002b83ce800962823bc0012030778001e0803127041b0480040803d1900048c801808a1a4003c080006d024f6c800602ff700054080314500064880560d98a40004616e9c00020801d7d06e8708034037f9800800ad9f8002216b18c00180803ee70006fc809837648c00a206d0a0003a08002095878d4806208002e700aa68800c08000590c4270807608013eb05bc448024080023b024d5c80360800d0f003e708090401f70004208010390238bc803c08000490dec6c800208003a914f87080b20802ec10546248002080028307a9188036080138102569480301163ec00e22803080014116cb000160800be9010734808a0800083080013702b831005a62045400b043834c00540803c3500178c80160b2db8006801b6b80006,
  0x80006b080026b0563c500f00801b370029f4812e08000fb015790814211bbfc00e008051970381648010802fec001492c62c005e08011c30605888138041c5800180805cd1000f18806008001f374e39883c00f589800143cda20004e07c714004c08000df2d5a6c80560800f0b002300808201c14c002c0804fa5000854804e08043f1051ef8800a040a7c0452080227f00115080409397500002a3142c002408028f70b926c80b4308f5400160800c9d001350806208001670265fc800c0670b4000a0db300002a1c7bec00fe033d70005e18492c004e0800061080011b23c059005c0841cc90000e08148080bdbb00933081da08001c9acb9fc801a0302780012509a64004601a958000c080024b0800511006ae10026100002f21781c802208013910430b0805008003f1005dd08012083902500010480040800dc90c83c480120800a4907c320802608000831658b4800a58f9800044,
  0x8001190800281026df100c02e18b000420800d4f005334802008005d108a454800c32fbb40046080dc3f0071588072a8ba0c000c11af6c0062a98d180024a49d20002e0800049080006d31c285007201d4600366b402dc011409b85c003e0809d2d00551080a601fb9c000210b3a00048c099700010080153d007e30801a234d2400180801357003fc48006080060d0104808004080d8230052688006080668b0054b48050030d9400120839f8025e31454c00ae9d0e700394080011b0353e880a424f0200010026d00003208019511c2ed4800a7d7fd8002a08012790014dc8068081ef29000074810c04e474006c0800f4f5baa54800808000ef044bf4808e0545880008081c3cf0018b8800c594f200090080009720680080a83e4f10002801a6a00044a8ff98007808b619100002880820ecff400140801741013b648028,
  0x8023950038a08072bd2a9c004ab50fe80046080f8dd001b248024080268f03c2dc80503a3e1c00dc197c640042169c3800500813153002e58803608b954900001c80040808bdb000b1c80480800bc36af92c801a080283d014e60801ea05604001203910001740800d3d006d88823e0765e4007208565970000d880b477bc5000380273e0000a08008ef00584480680931cc000c061f6c0016104ef803140800e950351b080640800089080082101cae9015c08000971c641080382b29a000780803dab0004f08012080016f00bf84804823244400400801a2100356480840806a070024cc800c08000650800089034c4500560802849004a90802e080a6cf00c5f480320894691000070801081baf0004a0645a40078080004308000e30cea4d024c095748900001c80c60800755d773c8813e0b7bbc00be08047bf0037b08042054774004a08005ad02bee88024080004908008db04279101e608006f101a64481ba,
  0x54c50800700801d7b01114880549724b0000e084f03f000124801e025c78002208040910243e480020803dcf002c3080120804cf3002fec806a04fe1800c808019930008c880280801db304420880a4acc610006c4be85800120801b8300455c806a08004c70351c08008ad1cd000160813523002f348032040b2000d008155e30013808098080163d024d30802412eeb8005408b8a000dc050d780248080049d10f53881f80a060450000088016080e63f0001ec808c27f184024c0800dcd0022348076080052f019320801e0a6b6c002c036d4c000408005cb013584807a0c01700004080013708001a50495a9001808133bb002bf88048081c9010019c880440800133080051100b981000408001d301ed6880243dd6d00006080d5df0014c480180b58e4006e0773c80028026fb800d40809ea10073a082ec0800355012648810a4ec9dc010c08017a50009cc809634f7d00048,
  0x31bbc002804eb34002408006cd82b1bc801450259400300c4bac00a60800d3d022200804a08007ed003424800c05308400161138f8000608cbd4003608000bf21f9f0807a285dc4001c09beaa100000c80140800427008c5c808804fb54006801fe4c00962047f001d8040f20012608003d1016ac4818c084692700024c805401b36c00140800a990045948042d8a0e8019608119e9001eb480080cd155d000004802a4be5880018513fe80006080082908f3548084d320ec00524568d000860801a230133b480be082013500163880020800a6f1d52a480705f268c0014087262f00002c801e05f360001241e98400be0800d2d066300815c080246b00ac6880e007df98012a5f88cc0140080d34b00017c826214a870027004ae50000601bc2400bc08001cf08f0cc801e082c5d5000310801001aa30002c,
  0x6e96300064080276d0068b8803608074a700525c801a0407480052080092503c4ec80320a352000a008027190079e0806608009f53530dc8056070108001008000ad08001af0bc44900060800137d47eac8090080732b0092ac800608001d30800313009c91006608bdefb00002480bc08054a900196481da01a198030c080008b08006a3032841036c080009d01d6c8800c0806e7700199080100811a4d002e50808408002f9355f98803e080015b0ae7b48012092d8800a80bd4b80046081267f0002c4800e19bcd0001caf1ce8004e01ae2c00360800a990f9ff0800c586d280018033738001408019490079608022081b8ed000f0c8032080a1fb00b21880580801f39008fe8804e16644c0018080059f0074348006265770004a67bf14005208001bb080064d008a7900800800419015ae8805808069df0135d8836e080075100718c83d62001c00158081aef10000d0802435cc080040080f4db0026b880541d4120001a,
  0x80df55000ef48080080062f01fd24808408001cd19946c81ea0802479005a4884b0090f1f5000018820608d9bf5000014802a127c48002a08004b113a53c807c02e14c001e083e71700021080360800b574fc044804208005adc13ce0800e09797c0012384fa000125771d4000605669000ba02ad3c001e0804fb7000500803a05769c00483064d40036cee3b00018080004919dee0801401dcf80040b29ed8000201c9dc00100800f430293c4803e08011c30018e8804c080afbb000180800c54c978002a0800841021d148026cf1e5800122c1614008e080608500700880320903199000014819c27834c004e0e36700500080187705cb70801c529548004208002e7080044500866500320c1c10005e082cd3b000204800e4384b80016073bfc00501af8cc006a1e7e180054080c12b000150800e15be3400b40800d55002984801e,
  0x8664e700013c8088080018502ec5c83143833a4002a08028610019a08004074148000e0800e0905c7a4806408005cf0242648002080023b080026b017a71005a67dcfc00160837ee5000150802a0800eed3f48848144080018d008ed480988088ec00b20800335014e2081e20876bc500010480c015bf24004e0812c1f000640807c080156502b008801a080013916934c8048080051700358c806408068bd00066c80b45542ec001e0a969800660801ad702ad44800866ad24000a0804eb300b71880800800cfb4e8068833c18000112c4290c018cd450001a25f2c740062481b98002e361d9400122c1e58002602321c001c08008e901758c803c68cf4c000e08b82a1000020802a08027c100126480240805a67000c94803a84def00060080007f0a4cd0801e080502903324c801a08001b775efe0809017ec0000760801ad500b8a4807e0800d210013688024080990d0018308038080003d1d07e08016,
  0x8029e904bc24802a65cca0000e08001bb016754802e08004e12dd098801e080028d101bd4807a08023f30006c8800c0801bef01832080b80821cfd000150800c080908b000d98803604881c00180747e4001427f32c002267c4d000500ad9b0006606313400880801733001f2c8080080399b035a2c84e60800397097b38815008543b3000068814a21e08c000a08d6c0001808004c70a8a5080120af08c00660800c89014ca0801e0a4d84000608005c908006230051a9001e0a974c0036080052f43ff5081b81ba640005a0d0e7c001630ea6000304fba8000320802285003334802a53e1680024080085905de8080460698ac001295b2f0000c080008b08000c121abd900a4329390003a08090170035c48012080136701a928806c08000fb080042502280100b001ef20023a03275c0054080005908000710a277d006a0805aa30009f08024466068007802a6480086,
  0x81e5b10000dc8012080022303447880340800cb30018608044019f88002a080c81d0001f48090089487300001c801c23b68c00b40624fc0102080275f000f008096080040913176c800c080607900042c803c08005c9006dd4816a5bfab0016c0ba558002a0800313008b74802c5caba4001e08004e1111190805a06b02c002233f7c800ec0800851005f60802808030d7000750800807ac8000600a24c0001606e85c002a1bb940001a0800ed5001ea480fc080ccd100035c82100fc6f401b01f07fc00fc0800e9b0702dc801ea813600058082874b0004b0802a0806fe90003cc800203c26800060801a3f003fac803a0809c5f000d0880180801d4b000c188012080021d0b5464803c4ba6a4004802262c001424fc4c0064128e2c004209c6261000018802a026fac02e20800eef10fb9085540317080006710f1400542cbf4c0010,
  0x90aa2c0012080006b044de0800408001c105f71880740e96b00072080203300fd3c800408007f7062fc4801e0822d6b000a68801a08004931c7b84800683e118003c0800d692b38108052214b9c005a2982d8001208010214890cc802c21961c00961820f0032ac312ec014a02bda8004608003a108005cf00537d00ae080008b0420008006232d1c008008006fb185174810c47690402c40806ac100a074800c0679bc00720800043193f68801808001bb0800313008cb9002a08008e101f374801201a2b0009808006f100cf8080480826659001030801208009c77c022c805209ecb800080f9178001208039a7008ef4804808054b300035c805e081a25b00022882060801feb0182e4802e080003b166ec0818c2a8478000635c244004408064a30005d4801e019958001608126710043bc80200809b9300de14804c0d650c00aa587b000124071e0801c408049630028108102,
  0x8000b316f660819e22c93400ac0806f85000eac80440800e3b0ce4c4801208016072b282080760e178c0090080017508001e70ac915000c080071f0e61e48038080079d14d7dc801e15293000160ff7a40008093feaf000014801c08003a904e57c80a20b3f880012081177d00042c80320808ad10004308016082b0af00047480b66de7480210080ad3f000e3882ac0307c0007c034d5804c408014bd1f37c0801002c22000540804291045c48800e61ce740046224370003c080e027000318801a03fcbc003c030d24004c1d357400123c0ed0006c08021a100f8e8801401adb0000a083a2b50001a4803608011a100b190800622a484007a08003010f3710800608001e71144cc805e119628005c01a750003008046450156b0800a08503ab00011481340228bc00ac02af9c01c808003ad03983481ec080017bc837b4c13ad833a001c0080058f00f120824e,
  0x800bcf707a188044036be0002a1d34c40456080d96f004ee08112083938f0001448006080028d2e1c70801a080006108001a3046565001624b250000801e8c000a8076310001e0807415000734805e0b2a8800600a8f18003c0ba240001808041b7000930801a0862e5100007480f4080163300a76480260c67280030046d7800c0080007f108cb880d6080046901152c85300b4f4c00241513fc00b41d8fcc009a0800287011bf8806c0cdc80008a08055fd006684801e0365700020088bde7000050801808000ef0800283020241000a038844001e08059b3009090801a7871840012719218019012ebc800fcb7c000006e023e4c00120815677000d00800a0a65be500000c800208001991196f88082c17dfc00e00861ac0006082957f000488801c0800443217260808c49632800886f98b8008c0800cb5001ca082f80e22300248,
  0x6f0a6804c40c9d60009a1db944010e0803b710186308032085202d00002c800a0857c8b00004880600800e950029b8806e610ea400361fb9500028089b5ab0000c0801a08021af0006a480640800c31003e1c8032080002f06d2e080660fb53c002e0802c0901f368802c08314450003a0802a0828e3b0002a4803608009252c30e08052080d83700021c8246080cb9900141082a6b4f29400120800287006300847011d7a0000608b404700001480160827af90004f88008080b53f0007588012080063d0306ac806008013d90514cc80040d85dc003e08003b96c2c3080120800ffd003b2c804208015830083c880120800101d41224801c0260ac014017168c00460800be90259e0800c1c5288000208041350024bc80582e80fc0024036a2c0020238a5c000410005e7023cdcc446080247f1152c8801839b788002808004a316add8801e08002773bf49c802008004c703a21c80040800cb5001e0c8006,
  0x801fe7167530800a0ed3cc00266230f0002e21bcc400064005a801f8789078045c08071cb00abc080080800d1f02d13080661109b400040804e5f0019ec801e08001e702fa60801a08007bb001e4c807624198000b046e0e00006086bccb00002c801c0de1bc005a080011901ff08802a09aaac0008080332f005c54808a1f3330003008662270001d08004080061700ece8808c080018d00e93080b408011270d0b08833a080019902a00c8212080310900137080900b42b001fe5381840166080283f02d528806c0823b1b000450802008002dd0bc89080640803ee70206e8801810b7f800740421d00016bb7c4c002667ab88000a0800a97041c1c8062af4800002a3819a4002a463978006c1583800028200000594ad90800210726c00301ee1dc00162ffe20000c029328001e08010a311cbec804e080634f00081080e4,
  0x80357700c5a080060800745002a0c80980812b6b0001f480723a3d0000249947d8000a08027d107a724802003f194002e08009ad002d188330080014b12dd5882ea085cdad00006480e8080181d02ac548098080684003a369360000808163f100271080126dcf9c001608002d703fc00802c083948006c0447b0000c0800e5d0077a880103c18d800263abf5c00827e469800180813265001938804e063eac000c5c11d4003208011d700100080240823a8005454dcd0006a08043cf021144825a08006c501b698839c21bf50002208006231db19480920213e8004c0802db5005af080864465fc006a01b3f00012879ad400724880e802c4080010d28bae0802a08001c9b2b12c80060800dbd373c80803e08004552b4bfc8064081930900012c800c0b634c00020a6760000605a17c0030080083f0a7924802aae91600018,
  0x8a4a24001e0817dfd001a0880708134f8000641cdb4000808116b30001348006046f900030115af000821b7f8c001eaf0d10004401c0e8002a02913400820815b23000ab0800c0830a2b000a088132c623ac069cc734dc015c0818ed50012fc800e02b0b8001008007cf1c63f8801408001af1e1f40804e23cdf4005e260c5800a208046450052a4806c03ebbc003e0ef0900004080082900484880020809a5700231480040800af326907c80320800f59002408801e0838c9500004c8030653674001e021100000608003d1017fa480221b6510000835e3a002a6080075730625c84f601da7800026e75e400120359c000ca0800115209a5480200b7a245000004800c02a754007c08059ed004914803e71caa000946971580038080032901b9e8803a08003ad06b85c8030022a4c0018080dcbd0002dc8012,
  0x24540002a080102100c27c80080800fbb0adb4c8028083efc900003c8062080a22f005308809c08012c10aecd0823a01fe4406de08c09c50000208010080014b00f9c0800e08018c70021dc802e064d58000e0b8acc00460801db30034e0800c08186e50000a880120800f4d07a304806c5d85a4003c08001c90ca31480140803055001964804608000b51dbaa080080815eef0000d08064080012532d52880380800107080043f00d889005801b3a800062b8bac002a082161d000d98807204d1b40086080193101bdb8800618512c00220804043011688802a08014450042cc803ca37dfc0054080aced0006e481320804f63007e9081520304f405c808057b500053481b8021cac001e4e7c700042091e2c000408784c00602b72a4000808b326f00002c80160ec1780006080037708003d10182f500120805855004398800c044340004808034a5002370800c0811e6f001698801a080010100fdac8048,
  0x655f4005e4a5cf8007403ea80027057a5a005fa0806ca10022dc806004d68400040805a95002f4c806e08002d7080038f00c779001e0800bf50e84bc80400bcb14000608002a10b2a408006046f1400080858cf700007c804640a11800681a1298001e081947d0009bc807608001070302a0806e0859ea5000104805e080008b080036d01e3a9001e58b954004208005d5105018800808182150000e880040802e5b019770803c045708003042c3180008080154107eff880880801a23002658807e2b659c0084080011b080051501c7f500a2100a1004c80f2e2004460800af302cbcc806c03cbcc001c0800a9f145854806605da98002608008cb0379fc801873b0dc0024080d6850001c4800c08026c907f60c80128c628800040809ac700d410803cb01138002603b2f400640b016c005a125bb000080503e0002211559c001a0223280034,
  0x5f768006612e284006c081171300245c804e080051103b8a8800c09e7af5000010800c385fa8001204d1a4000608006f1004f48802808002ef0103c8808c080327b01a1e0803408000b3080023b01588900020b855c00240811ea300255480242121dc00308f1304003008001f3034d8c809408002ab0277ec834808033b904454482be1cef3003d808001cd027840802604600c0024067f640016080038f016f808014b5d498000a0df5fc0008d8af1c00344fca04004a085d08001008041650164b88020082a683000bc8800c08000c508001f312dc41002208000650ac824800e0802f75003460804e16a8b4002a08000fb01a9b0800c08007c3186098803c051e2000a8081bec90000b0803405be48006808090170057c880100800e6b01ad78800e08022b700271c8022080037114bde88012082e1a1000a14800808011a7001e7c802a082eebb00005080480c05c0001e081a77d0008a48030,
  0x805f6500064c8022080092500ea1880500801d530ae5f88070c17c58000ec2df8c00400811e2b00024c803810dabc002e080004904a8808048081895f000090806e01e3bc004291c81000700800373012750807246d4b400620800481003d2880280c832800200a6f53f0000088030082379b0004b88006316bc4005e08000e50123f08012080122900119481a608009eb001ba084060800e9b09e7cc81640805d5b00110c814e080101f34acd0806608038dd00456c80320806ee300fa4080063ef4040052080041b00d050800808027b9004880801c094c4f1000018811a0800dff01a25c802008644b10002248030080580300035c8034c7a67c00062f8e000002080002508000490c22cd000c080055102855c803c080276b002bf4801298c678005486caa001180804531046350813e085d2590002c480f07f101c01745b5bac03781e42e4003e066dc000220800fb500c3fc80429388c80008,
  0x800ac1002d5080340800de5001f98803008001b122df58800265ee8c001cb25f0c00363163e00006080045546d19c8078080091d0b8f7480a4080332b00b88481983b11b402f8094ba2100002480f2063ef8007e22c43c0004080136721e3f4803c080016f03846c802608021f102e3d0802e081e22f0001bc80cc08016c3035d0c800c080b04b0017dc8024080c6a9001a7c801841b40400f80c3b24022c03cf0c00060800f47016cc8801e0a5a44001818804c0024080162500fd8c806804c6f4002e0800b5104a8688068081234700306880180f58b80012141f7c0108142eec0036af9f480040080166f056b98803e0800a67ca0d4480cc07996c00708e740c031e080151f002c28805a080027798c94c80d43dda4c0040080059f0e0db48038080179b000d84800406738c000824c5e400c0286eac002208016ed0ab2a083d445f7480006,
  0x801ce10b34708022040764000e0802f7d05b6f08090080052700ebd08012080727100b7d4807c080580d001a64839808185b700133c850e6f83e800029383fc002208001a584c180804a8aa25c000ca292d40070058fbc000218dab000040a783800de0806ff7006324801e03b5b000320809caf00698c801e080003508000e910f45100701edcb0001a02dcec002a045a88000c08068d100e7d08028080080f189780802401c87800240800713111330803008062530050d08044080148d001798801c08964c7000090800e03c824002408005fb003fdc802a0800d3f002558809ace89440272019f00017e060ffc0092903320007e33a76c019e0801e170007888054080f859001a00800a08010a5025344803c08018d90009e4800608005ab016428804808e22950000788002609cf4000a08003d7066540806204adbc010837e3740132080048b05a898803c,
  0x80040901e7f8801e30ab9c010e08007f7008bb08012086aba700005480140f5144005242f720003202b03400b408090310060f480400800287093bdc80260802b3d01c1f8804232c81c0018080364d00079c80160820c09000dc8803c0804273000ed0803095ed1000c60800097080018d1d183500e0433f94001008058c101b2c48012080011900c9008002185254001c0801a0300afa480380804ed10070b480462243e8006008436b7000078801408017bf006c2082320804a8100384c833013289402be0801d690d566080de09728ef00000c806c080197905d17480024368f8004c6ed4b000381b83000024093b98001808028d50005a88004036780001a0800b8d00d51c807802576c00241e125c00f408060230177e480180813b0b00015c802a080124705a8e8806208009eb076f24800a08000e30800175076a110068080065305ed00803008007c306f220800a06cd2c00440800cb90540dc802a,
  0x807cdb007c18802408001070a1a1080420800cf10af8d4801e4d1d90007c0213a8022a0e8d8400160801db700cfa8804a0781fc000a43bd5000300804db10007b0808a080014b010fa48032022df800181488e800d008264970004c8806e43b4cc006a08014750492d88050080214f0035d88016080132d004344800217c1880058695e38017608049df005fe481b436a3bc013e209448014008231350008c8802a15b2c40090843434002e0d5d6801d4080064901d250801a08021e50026ec804e805f6000be0800d6900150c80f0b59fa400f808074a700bf5480543c286c00061203e0007208096e5000464804008139f1000fcc800618369000500800283080048b00635100180808e1f0086e0800a08affed000024800e080161900121080520802cef01b54c851208001b78c718882d005c338004c061050003840b2c0003a08003970b8c148012,
  0x80151129f9a0801805bcb0000608013ff0021fc803ca068240030025b3c000c88a3c4002a080a7ed0031e08002080badd00039480420ca37802980823f5d0003188008080027700e3d880240a63f0000608001eb40213c80408d56c400360e91480006084077b00051c803c080238f0010bc8096080dd1700037880423e28fc00380323840004151e2400500806b930034fc80ee080006d08000fb03d231005c0de90800180811365002ab880420d48ac00420800cf701dec0823e08057130025a480f603c2580012084ed6700039c801a070d8000ae0b72b23000004804208007ed00b1a0814808000832d621082b20801a510016d481aa08c1123000018808c103ac0001e0245b40016081032b000438800e0ba10c300000480060800185080074f00bef10018080a64900b9808096037ae400584ea80c00300899d9700003c805c2a6334009604ee6000240c809800f0,
  0x80071fd86f90801208c76c000e0809c670001f0804e05ce1c00340334a400183c0bc4003c08003c71505948054049f8c00120869f6d00007880025af214002a37f240003001e86000c608085b70003d480d20866ac7000230807c2c4eb8008a08003d70ceb5c8030074e1400d2080026b0187e08098070bd00378054b0002f808025cf00663080085d1700000a4e6cfc005a4fe078005a09a0e3d00000c805690d1f8003097757800b40838afb000710807e08185e900179c811e0807039006648808c08006ad008bc080403ed9c0001eacb324000e05ad180012080008b2f00bc80220803191012180801e0800a3d01cd1c803004eaa400202844ec001c080046301bdec80060801d09067620804217481c0026080205f00ad508094080068303b8f8803e0806ef9005734801e4cf7b0067808001330523c080361b851c003a,
  0x8d150300006c813e072af8001a08168bb00077c8024979c840046086269900009082240514e80046053334001216915800020267ec002e08000b3057108801847b09800203a90b8006a04b47400a2035af000560bfac4072c02318c001cc984540026083ab25000398801e0800419004c04807608000a3016e0080065b01c400780807b9b0002c480180800fe9012a8c8018080ede3006ce4803208014a101cdc08012080048b0760ac80185a3964003c389414009c081b76100017c80300800bb95de464801001a01c0078464ab40060080ab71007ddc8002abf8180010080042d00553880200a11080022292e9c00440804b6d0023cc800a1dd1f800200800aed4a53788088ae3288003e0279f405b2135bc803f6080c551001ec4803c078994000a08025270b8fe080183e4690007a08243130000648016,
  0x91b500010e0800bc3018634802279f260000c08006f10a1598802c08007090080b0801602790c000e1daa78005e08005c900c0fc809c0804df9007344802401be040002077188003408003b3080063d0048c100420800779ac920c80903eeb9c003c0806e7500525c806801f67c0078081132700032c80de0805b250049e8801208034bb001e34804008033410048cc80062c56f8003c08006d900eb80802008006d30067c0800a04653c016208039bb01f3f88008a171a80028080195b0079c880600d1e08006009df61700001880060800761006b948026080016f1654d080040802ba90360a8803001c098005a0800a7f4ca07c80800802fd1000874800a01e30005ae0800359c98bfc80be110dd8000c084027f000450805a626f34001e080004f080007f06f7e1000e08003fd004dd480a01700f4001abcbf70002808018ad0039c0801a09a2e37000014801208000df080027707e9b900520ae36c0018,
  0x80076d016c8c803e18adf80016333ad400c62d5cd0001234170c0096080035f0264c080480808207000c308014080f7cf0014788012911c3c0022080dbaf000420803c080326f000df88020024ae8008a0c0c64003a08000252ba160804a0802a5502812480066bef40003c06fe780030593f98006008075b90094d8809c08000970183d0839a080016108002e7033ead00480800f17027e04808c07b7c4002e59b9380020067588003c080acf1000200840806ca30003694880c0040b3d894000c080003d055aac80ea08005db0048d8801808011a7091068803c080380b01afd0804208089ef0019a480140474d400160801181019de88054080b89300027080068932bc00320804aef004880801201fbd40070080a0750001a4800e08000e50f8720800a08bc88500002480420800d810264a8804a08002d70498dc8042080028301699084800822a5d001010809c08149e90000f8803c,
  0x136bbc00120c2470001c428b98000c080016708002e300b041002c084868f00003880100800de724c4088012080061791f3a4800c080148d13ffec802a08f78770000488098083cef900014880100803cf1001158808a080064d00d5e48002080184d01dc9080160888cc000c08004e13a5b9480bc56f45c0034080cac90019d480720800a1f4137a8809815123800c60801e490035ec80640809631001c2c803210aa2000ac246a080014537820002208009a30ef0048060a5f03c015e080078d003ca082526ff92c033402a144002608054b3000328800c080060d0054d0802806972000600800c83036f60800c4821d8002a080022d0a1db4804e08005c9002cb8805a080018502c6948008080d0c100193c806606e888000a3ecdfc001a08114350011c08016081539100012c801e152fe80080910858007c080007f0afb6080140801337001ee8840674e9440272104dc80082,
  0x41ff400060854e6f000210800e0a357c0010a7e62c001e0841f890000a8808c08001cf01c1c08054080044388fe3880d002ec98007806a248024808197270001a8802e0805f990006cc8020332ccc000608001a500b410800c437308003a06825c00240260f4001e0810b5b004140803c080038b03a7888018543f4800e69621bc0282207e98018a0803f3702156480782b656c00c8361804002e76c578001408015c50048d080940802a0100b898804a080280d0007ac802408065a100703c8028501e4c0050237b3c00240352ac0030bfa1f400280a553400120800c250947a0814c022a78009c0f3a10025202d6ec001c1a3754001469788c00120800d8b002258802a08001e767168c800a080070901a040801208009eb005994800c0800fb30097a4800c080072700fe7c804e67ef30020622feec04c8,
  0x4d9c88022225bcb40014083f16d00026c800412c6240050137ec400120802bf305de90807e080cce50002cc80ba080591700f580806a0b38bc003008002ab03330c806e1d9bf0000a08004250182dc801e01a760002c0804f2d008d28807801c89800586ca818055e080f0710001d4803608238c3001200801a080263503c14c80060454c000122fa43c003c73d33c000a080015b00cab080d8080017f0368a0806008068ed0113a0802c07c468003608432d70000c4801e0923aeb00002080360800b99ae7dbc806605f0d8006c08021dd00f1f08042db4bdc00400800e71034efc808008030cb006d24804608000df04bf008066080588d001c1480920803821024fb0800a080121f29b9448002080008b01a51880764e2694003e1c9c10001608007b50c6cfc8134080006b0237bc85941de2d4002808141a300345c8006033af8001208001a303f63c801a236aa00022,
  0x8006470a73108036104a0c001a0808951003a3080180e49a00018020d10004c08a7aa90000d8800e0ecc7400280800a81001584802401fb3c00383b6234005e800b0800061255740030080123114091c807e0327f00066981e94009e080045d01f258849808006cdd8ba28811408017631cee908018080094f0093408040080059f0ca8c0800605f88c0012022950002408020e300f138803c0ae7b000c20800b510231d48064080010f0c47c4802608001d308004cf014c09000404f53000540800e3b00d93880380b960800040802a6506cff0801e08007dbaba6748042080013303a1d080ce08036310475cc803c080025901acfc80160806ae1011af08002080030502c8c4810c080120d0016a4802a08000ad01c6208038080009d02dcd080c62934f400340a053c03e60800335030490816c08478730000d8801e0536dc0026080b81900181080464d835c006808495af0000448046,
  0x147734003408018d7273504805001b1540006bbca60001208025bd0052ac80540ba1dc005a7eb1e0009408004cd0633a880300800a610204d8818c08034f1002280833c08011c30248588104080bbf9006d0080120800d81005a64805202a9d800300797e800f208017d518404c806c026764022e1ebe400088204390001456c94800240801c8b1db3c08084915728002a01f85c003608007c30185a8802a01aa7c00520800a13085080802a13ca34001a0804c6100b6a8800c09ae7fb00002080168f3f4c0036787848005a058fec00b6080068500b888803c0800d3d0aedd0801c08005572ae1188072138204007e0800b5d0052688050080042d1f16d8807c08038dd056d0082cc0809e87001718804007d1d8055808014cb0035e88066098c64000c07680c00320802e850007f080062b5764001e080a7fb0003e880160d50e40066,
  0x823a830006d48498d71a54005202c610000c08089b30004c880740802c69002030803608010c102853480ae0bb258006008003970eef288064080d6c7000240800612e9f400900804f6d000ffc8054c843cc001e8439f00002037dfc004e08053b9000770800408013270140b8801e08007e117ea648008080020b08003b90085fd008a0637e8002e7bf654001a08001b700c3c88076433be40036087e4000a202e3bc006e65fc6000640800985017238810e5725a403120800049059e9880d4084a10009408270230009d880ea0801357006abc830808003cb0d1114800a080039707797080620800cfb02668480100800fb502d18c800608001f700c12080124c3adc003e3230c0001c2273e8004abe8dfc0024080829300a93480180855fd9000074805a08017bf02565880428fe90c00be08000b508000e50678d9023c08007d301063081240805f8006c0804609011c10803e,
  0x805ced00047080040805c4b01d6e88062476774006606f23800760272f4000cd94d6c002a08005571bafe0802c108e7800541b87e000e408005db686bb8830608c1b9100001c806408001a300cda4801e08004e1024348804208049df000ec4803e02a448002e080028301cb6c80504df87c00843e90cc001e080013d0efdf880a808001cd0193288036080580f000484803a96769800143764f001720819c13000f3c80080ba341700000480fc080062f00481c8058080127900126c813808040a9004d1c81920818643000600815618e43c001e06b9e8000808019fd07dd5880160811a130004a48030080112d005bbc800237f2380018040348001e0475940022728ef8003808000b5021848800c08012c10328c080d2080281b00085c80365290f0001c19b6d80044811ff000040808bdb0001988038136b68007206eaec0060bbf01c01f8,
  0x9ccfbd000008802408001070ca700802e0800b150334d4804a0800ceb8452d0802e080068500f2f4805a080db73000300803804e6b0000a084403f00003c802c080020902fc6c8198080006714ad3c82920800b290078f0804a080826f00442c80820819b23000648802c9b9da000a0a78560007208018c711e0ec800c080424300441c80560806e75001888803c080055d38018080820800f4f0371048018095184009208005950032c8810e18b99c02820801b250026f880780800329235e98801072a96800380800ed1001bc8808a0dbd3c00520809409004f50803c0897cc90000a88302080079d01aa74801008001e70a32b480080cc9dc00040800c075c4c9c8006080096b0092d0805408002ab00724880240800337025920800c1cad18005a22833c000e75c65800600ef3a800b40802263000af08064603678003c0800c9100cf3080c008021c7012e1084bc0802419039348804e080300d000e0480323f3a880024,
  0x14ba7c007801eb04002c0b864c0022080152906204080480802cff0a7df080846819180314048580016c756b5800080fcde80058080217d00c198805422ecc000120ad5bc005c01a92c005808648230000cc804eb1ded8003c024ea00050080006b08004cd05d701000a0802a8b04b1a4800c13efe400380bbacc00b808000b5080022d01de8d00208e388c00820800e27077d9080680dafe002a4080027766b508804208000492475fc800e08148e7000358803001e328001e3701b400666d8070000a02de04005a02035800920801b7f000e248076080201b015648804201a304007e080119b0fb388802a0800373080049300a465045c5bbf5400020845b4d0002f8802208100ab0033e4801a0804801009f10801e08001250f05b4801c31c9a400020803edb039a58800a08010a30bf2d48044080091d0307cc80d201c9d8013008daf0f00001882a8,
  0x8001330a558080100801343010920800208938c006c5b6da40064084e33d0002f4801a081e6110006288024080c773003340801208045bb00217c803408025b10be5b480781a65bc0014083dfb700049c801205a1e80048118898003a27a494003e326018000c220fa0005a0801e01001e04803a0800eed1869d880080a0b3801cc08124cf0014708048019c8000140804c07021e0880160801475049f14802018616c002e15ddd0001e08007b57318748098080438d000bb480c6a3b17800dc0807d3b0001e080c614c15404d00800a390f4e5c80040801ac9000b948018509acc00420802cb3006828809c0802f57050dc080084e4d90000608512bd0000348030080061f5f0eb480c60ce2e8002a0c5234002808c8945000024801e0800f43080d78801aa3863400240802267000d6c80b40805107013ab4829a0801609046dc0806c01ee980064080745d0037e0802a,
  0x8bcd4009e0800d4f01a67880a810000296debd880340800b7b089280816e80ee9c00320800095022640800a0800119101c6480680ca1bc003a18436800720801f01126e94826c03e924020e08001d31d9bb08044083aea9000148801608001370a62848044080033b009914800612e278004201aaa4002818d4f40018168c0c00120800b154f90e080240808bd50004f8802a08022bd01200c805c0800161017edc817a0fe67802ee08051e3000a64805208002a10a0ff88020080125307cb98803c19a660001c03efe80092038e6c00480837a2100008c804608000fb01795880484f0b480002a23a9400a006dd04000608064f700043880260809b2f000eb480d8080130d00a91c80060800161080065b0125c100c608045c700034c81180d701c0036080452b025a288002090dac00220800e6b531ed080a2080116f00297c804e024150003651b2a4049e0802011010e488224,
  0x80199901bcfc803e084a6cf00005080183230600076081189d00167480440bf7d4009a0882ac5000048814a66c6fc001808008690696e4802008028df05f834804e0ab90a5000008800608fc54001c0800b89010a94801e7845a8000808002cf080063d00b249003408261110000608038084616f000290803c08019450c9a58804808047510124a880360802cdb004034802e080089b041820800c05b2a8004e07379401380fee44019a0803c850040e882c205598c00240f41940254080035f00c634817e080220f00973880260800f6b00346c805208001e708002dd00874900c808022f70071f8803a1f3efc010e0a9c68000e15005c001853e4d4001e28ea000054080141b0011388030506ab802560800c2f0578f4802a15b418003c0803263002580803e0e88c40042035a8000ac073938001e0c1d04003e0803fbf0297d0801208099290083cc80a8080b80f00311c80c4,
  0x1e2174000c0800dff002ddc808e0802777041e98800c0efeb0003875e4a00048081643f000770801c08021410144d8802a414a5c004409c914003a177be8002008000d304350880646522000030086b38f000060807205ae9401a60971f3100001083d81277c0004c0800371080048b00ba7900245740e000200801c4f0041e080300801871001f40801203ae34000c08039ef02614c8016080037300f888801206b634001e01e528000c2960a0003c08004c73b8c98804208012310bc10c801eb69c58000c080017f7077908036080050901284c809008026d502217c800c08000a732d87c802a087702f0000d88020833888006008031c3007378811a0606a400460599280060080007f08002f908d58900060805e2b00692480148af33400460804625012bb880080805cf9006b788148082c3fb000168803c233ac0026004db00042a080427d0034d4801282b348007e,
  0x4eb2bc00180809a7500c81c81c40805aa3000274804e080010f270c508096094c040012023780003c08031f70346e8800404c5000006080234500765c80260ec64800040800e1701506080f211d1b4000a080f21d00028880c6080743f005a6c80e60809d15000e5080deb983e4006a080000b244140810478b518004608001bb02d99c80f004d97c03ae0803481002d908038089480002a080015d019a1480721470c80058080def10009a880960804e85002034801208000c7061a5880860800eef0511348046081f13b0010b08092080419300a334802a080010700ef488012080ce0b001d24802207fd100038080003d0800761042d6100040803a6701375880ec08f480002244643c008608059ff0086508072084bcc01980814f570000dc80b28bbcd80066080110b427df480da080089b04547880cc081732d0009208118084d4a1000090815601b0fc00900806b930009fc804a06fcb0029a,
  0x80025112fa8c8020c25de4003a089663d000018805c080004f08000d32819f1001e04496c0016059a78002a08019c71d40b48012080181d03b4f080260800199008ee48012080095f549920801e081d0c000a08008bd05b8f0801a85a48c00220801af3007f38805c0802965009e208054080037302e4d88096080033701ed4c800a048f48002c08001bb025d60801608041bf000384801e080ca01000348800e0834c4007c0800223013c5c83f80803d9100185c83760800fd10325c880301c8528001e0800101026f948078081a2310001d480140fc5740018080051b3f31fc80481704ec004201d330003c08020ff024ce880e810a9580084219600006003ffc000020803d9d0004e4803a7c32d800180800de709b1488026080707900babc8066080a3f1003b80801e0803b2300149c80580b3cc4001a080609d008ba0800c080044304517880480800d2d0065988094645a50000e082fac01a8,
  0x815eef00012c800c0801885007efc8002917390001c080179b006678804e0801c8b006b948008080057700b4a4801e026e100006615cd4003c0dd5dc001212cff80006080188f0787ac801e0801f911326a0802e062904001a08000830800265020b71002a46f54c0042081fb650014f8803c647b0001440fc0e80312088cf750000bc831821b63c000c50029c002a080153d0cb2588060aff348003a08070cf00032480060e6838006c0658e000ba44f70c00560805b1f005a80802802a270005a9833f40006080157d042810808a0800167085b0c806ea0bf80007008079a3002b208062081db21000164801008001070dd5748012080c42d002388800295e2c4002e0801ca50007f8801e080052901cb2480540b67e4006e0809161001048801c20c94000c00801b3b0161408104050608003608039fb00734c874801a84400f279e058005e,
  0x72bc80001c0800ab50086e8800e0c03f37000004800a08000fb25c87880a80802e3900106880020445940024738cc4005e080009708001af0bf9410042080065b047f34807437d2c400060800fd3027bc88048064b8800420377ec002a3bae200156080c0190006dc829a080166f0f1c0081145ddf5800940800cfb01eed08050085e9af0001f08276080bb61002edc801c068c7c0050080004928362480220800b7b0075d8802c0801069002fb0802808040f70004e0803208006c5025b1c81781681bc00302f71ec001e08087cb001350803c08026290024d88002083e58100004c800698190800220801e8f0015e4805608225e500066880b20800b6f0188c480f00a8f29700000c80b4303da400540800b93002e4480421c5c60061a08017d5000bcc800c1757a4000a0805a850195c0803c08001eb07c9c8801a057b2c00421dd9b00090072a70005202d8ac01b008001f30ce58c8030,
  0x2562400040804337005c4c8002080f2810003b0804e0800fe906d3ac806008000bf08003e50844fd002842774c00500e0a04011a080cbd5000230800c10877800242d8330000682e67400600e423c01c603bce802b8080006708000c1039be900d4048ca000a008002cf0aa2e081d608006410189dc81b4082b24900045c80420314b80078080002b08006df0b3a49004e08035dd00e4b4804201f488000e83e0cc002a0800a4900df188024080696b001040803608004c708008f500337500181ec5cc00100800cbb0015fc802c04b77c006a02e5a8002c585b80004808000b343c510801e08069df00995c800a01d6a000e601f144007804a27c004808023a7001bac817a080183500532082aa08045ef0091d4804804d28c000608003df098850800e0605fc020e0804c33023d4882520801f9d01ab2c80144af0d400040405fc000e1b3ae800760d7604006e,
  0x2a3e400180a25c4025a08004250a4bf08480426a1000de0805b4900098c80360800101028d6880880614e800120801a030461dc800607036800601ce2e8015208145cf001e7c80ba307210000608353330004548010057a44003614d19800b01860280018141b38000a080118329b14c801808001331011e4800c07b9e40048220a64000c9ac68c00240e1f3c00180800029080014b088c45005608021b3098c60800425741800140800a1f097190802e080006d08001b102a15d004808043270136d4801e0804f3f01d2f8809e11f9cc02260800511077c4081ec023e9802120800eb103f604810008123fb0003b480c0080277f04bc6c81b008673c00080800463020c9c8004080010f080020b0630b50024082668f00065480260252c8003408002390ac170800202ad1c00066c5a40001e2a50cc002208010c90d86c080bc5ab3d8008408004b1003a408042,
  0x501300086081e1f3000ddc800c080364d05846c800c27c57400a60494b801145fa8400008625c3000480801979001a20805451350800e808387bf00034880a80801837009798802c08044db00058080e40800101056ba881200800649008ca88096060944057a08010f12fa288802a83004c001420c74c000670efd0003408125d10047b8800e08031400127088c8004608001cf080075100b4e5004213c698000c20000054b3c00805c08022850e9738802808000bf080024108e4e9004222aafc001a19ae40004e02da54006408009e30a0f74801a0800b2d0067a88024080296f063d60804c0800623033978821208000a76737fc809a0800af1038a30801408107a5000bc8801008093e50063d8800201d50c0012056e000072052d5400280804ac3000e648018033f3c00140803325006764805408063e90018ac80ca01d7a8009c0800161717f00803002dde00006,
  0x922f1000f408057af00793880e605ebec01960802239000b10841610990c000a6378f0001a08005a7008a5c8052026cb8001a0800edb00ac8480160825add000078800208012b5027904801205d2f0000a07380c0090082092900054c8096080535d002790804e081d3870002f480ba08000c708000ef176941016e0807b4f00753c801a080018d0800745009471000a0802dd305af3c8026c75a3000060240ac00542e13d4000c08016e500f35c800a0809cbb0002d08020028b70003c0ab08801480801e710032288086080266f034bdc824431cc1402b8021da400120543000086092984000a15a560009c02f628018c08b7713000030801805aae0003808025810008f0807202d404007ec9b0b0005a087af4005a02f188003c51ff10000606494c000401db2c00080c83f47000004804cbf7684000e22e4e80034,
  0x9550800246a3650002cb08168001c3a3f80003ea8ae6400064d8ac8002a08002a5080041b0059fd00820976e00026080472900139c80160804d9b000e58800208086b7008254804e7271d800f008028df0006f8803ca05dd000300211100012037a0c00be29097000683feae0000c0803c5306234880188903480082039f9c00d408002ab01906488e8080085104b17c8034081604b00252c80123f309000540800751706008801eb180040008312304001c080015d03170480120801d4b0fef40800ca4b848003e429cf400100819c1f000804805c08019db007594801808008414e247c80300c92a4001c03276c0008cd6bc40010d1357400240805639000bf48062067a300028736800001e0805da900573c80680f13cc001e023498003a080247f00e04c80a241c70000aa944dd4007e,
  0xb2ff802a2080142107172c8046080079f51b5c8821e08e1d400fa90427800f05d1b7800480820af500022880bc080351d00a730803c0800b6fb73518802808018eb008ef880480800cb9010f08806608196b100027c805006d1bc0012080199303de88805a080bd95003394801c08059e90141cc802c0801f97059234803ac61710017a5e88dc00aa0801c8d045bc8801818d7c800a80811d5300029880b409bae001f07bb58001d0064e20014a39d8c4007603822000bc0a9bf3300000880540800fbb47b9c080100804a890076e080ae6f344400b64296c800180800a85131248800608014cb02c4ec804608002332abdf080300800d8515bc70800c438948003c081490f0002a0805608004eb13e8a4806608001eb01be9880be0806fd700e2bc8138026c1c03c00802653001974818631b930002408030cb020508801433e8c000c608001f31a62cc802a08003a945fce08004,
  0x8011e70012fc801408040df002c24811a3bd2c0002803a770008c08045e300bed8801c0800e3b24ebe08014088f351000028800a0c4d4c005a0807991009510808a0803143000c9c803c3a3a64000c080019108001eb02897500321ead980034080035900f24082f405ce38000e081e5570012c4802850982c001a08000c7018c08802409f91210000108006059f74003007e164007c0808f650004d48320080a4590003a48316080094d0022e080080804429016df080760802359000c8480780813f07000abc8002080003b08000431eeab1000c08087c50028a8803408001991027b0805608090c10008848052083e8930002a080020808225000f4c800a0800be901b888801e7bbe2c006c0801537005c648062113050005a0288ac007c084480d000054801a9f87b000cc08006a31c83c8810215370c00300371cc01300812497003a14800e0800cf107c0b88064c63e10005c23b0b8001208000e901e7b4802e,
  0x84eac900012080540801a03000a3880a447575000c408011fb057d988048077268007a0281d40070080127d0011c4803008118c70020dc800808026d50127b4803c0efb3c0054080006770564c80060800dab00552880340800493013d40800c0810df5000f18806c08008e100795080307ed470000277524c0010167304007a0843e670004d8814a12dd9c00d6080018d00ff48824c4e0300024006a980005008137c5000220809c08020e304cd9880d00800af10014e880240801b310597c081940800fa10077988006025acc00b8142c4400d2ba5418001a1ca33c000608005d5018a78807c0802d89032340810806c4b0000c0803b5f0006a880140a49b000420802afb00085c8036080056500da00809c0800edb0782f880300800c41003008802809bdef5000018802a080008b01c14c802c666d94007c0350c400660801b83006108824c21ab9001460273a401b4,
  0x4df44400307c865c00040801dc500cdbc802c09118cb00002c802a0804969005b9080123dc3e400820368b800242589c000143da0a8006c080c4eb008240803008007ed00bfe08078030d9000840802e5b00405880703c61c8001408010c10030a081020bfabc01de08025f9037320808613904c0028acbc9c016e08067310023288168027d08002a080009d05b3bc80020800b7b003740804e93a414003c5fea44033a08018c700ff18803c56394001040885505000038802808006550032e88002034e040022610b600042088d4c004808030bf0016748014bc38e4007e080e453004418804008009a90e68f880b6080207d008d1c803a080fca70002288020081397b0028d880300802e33004d98802e0800b573eeb3c80200800c830b1cc4801e089fd4f000050801608022f7003b1c82f01a2904010808010fd04d08c82d624168801020801c9918e45c8052,
  0x804e35000b7081520802b1302326c808a085cb330000b881143a1f9002443f343804280810f790001488078104ff80006084a0a70001b4801e0803f37001880802214be9c002408013d5033a8c80180811bd5002a3c801e08021c1008328800c0801b2f005cd080320800c2f0063c4803a08003cb606018803e769b34003a08001cd011448802a080092312dc5c801e080856d002f58816208678b9000174801a1e64a000720817df1000164803008027b300345480582974bc002a08011d111e4b8801a0dd92c00820800e717102e0805c0804c7900075880a0ba6a08000c0806f7d0029d080240801e010087a880182115a80020080a0db0014088024080178d0195508142081a8c024c0bdb6402520803899002d90812c080085d04cff8818c080d98b0001e0806808009ef52a2f0802457870800a80800d2b81623880ac0398a0001e145104000c080065300fc9c80142eaef4007e08000c50177888072,
  0x83b9990000e880343dc11000204f5a30004c04c21800f611d62400260800a636c3bc080b20809dc30062ac80203bf8dc000a191d18009608010fd04f1ac8188080aba700ac24819e080001f09b570801008117710006308024080050b035b38804a08002578429148072083e8130002f083ea08015c5031c04802a08007bb00e3c880120802ed306d22c805269f840005a0800bcb86b50c80c0080045525110c80060800119035700800c4dda98003203969400e2080033b0285c080180800dff020550801ea7b10400120483f000180804459000600803c082f4cd0002288042086cf4004a040610004208206710004c4801e02b570021a08035d5000624805cc0cc04008208003b300a8c0800e0327ac0094a2ed840002080036d008b58802e08002f5004efc806808045a30004fc800415f51c0018222b4c0020062c24005e08002e301ccf8802c080007f0895408028,
  0x5f2ac001e081925f0001d88048037bc801142811d001440818f550004b881680d8b680234080006d097fd08010080058f00c75080240800089092a1880b4195f00003008012710147608038027b90004c080016f00f708804e084047d0001148002a56fb80124080010d039c30806c33f2e8003c1b102000840bc1480084080de59001a70803608029a70080f480ce080021d08006df00bee9001c0201900014027928004806674800061581140082bebc48002a0800071080009502c5bd000c7dfc4c00c2366788000409d6b0000c0801741001b78803608009890172ec8002196b080054031220000603918401060810c690001f88150bd925804a604492400285689a40032080441700eba8806a08173ff00024c801a1b2f60003689248c00e2080f6890000f0804a6978c400420801ef7040268800c080122b2a7f008024,
  0x25b0c008c049f84001608034e1000858804413c310001e08001850259f480700801fe1082824808c080134305e99c8330080373f0010dc8010080015100bb2c803008006f7003654809c16f2b4002009beb27000014803a08438c1000330803e1bcd1c00ae080089b015c28804e1bbb0400108ca444000c0801591002724806c1791e4003e08001bb49223081ce0803c5b005c7480167217b80050125c98004c029c70006e19981c00d60902d8d00001880a8080240500466880f8080003b051478855008006fd835338801809e4abd0000188014080af2b00233080180c3040000443b5b80006080046900363c806608024790aeba0800e100004321f22c803c0818659002144801c242b1401e20267d0000612d57c005eba27d800060440ac007a069268002a08027c5002b6c805aa9c6000040080006b09f780800e080008908001eb108d8500b40813405000a7c803c,
  0x803ebf004bf880a00803c850005588078080142100127880020800dc7009d1c801e2d60b8001c0ddbb0007a0801bd900097480580800a13015e1c818c080040f0507848006319638009e09d49c000c08006f700490c8028b97f6c012208000716712408036080076d3cbf5c8424048d2c020c080101f00a91c8004080007f04fa348002080141b00b13880a687d41c003008000a3064a04801a080283d00eea8806008000c5b8c5b8803c278710005808001675293e0807a0802a730538f4804608001fd027420809008012cd008400801209d27a500000c80241a2524002a08005fb15aa408032080113900148c8028055a6401102bcaec02ee0285d0014a12861403362b62d0004ca737a800b408448790002d0800c449958000c08012d1001ce080126e0db4005a0b46480026023d5c002808a474900003c801e080e9630059108018950580003221dbc40010,
  0x80013911ed68801802292800161860b4000801add40016080016f019aa080aa3219dc007206b998000a080072724030c8072080763f000e7081469cddd40252083e3cf00034082f40e8b680288080025172b7688034080055d0c5be080b08d4280001c2249880024080010d23b80080301dc0a0003032a3c0003c0819e77002418800e08004c145ed148036028f4000040d3128000c080044900fea0800e08001b700b494807c368a3c000256a3b800060800577bc21548094080037301b8ac8002a898f000160800f5300423c8026080f4750012e8801c0fa0e000e00ba620019cd63e4801f2d1c7cc064a0808e910013f0800a21d59c00200802983001e2c800a080a7930002888018026478003e05c7ec0064080033d0048e48008ca3cfc000a0800301080051b0055b1002c0816c430002c8801c025da0003008001cd0273c08014,
  0x81c8710019f48034080147101979480d2080281f000bb8805c0802a2500af10802418b678001e08032ed0012dc800c08115e7001cfc803013147c00461ff908000608009072e128c804a0807c81000f5880e8080059f0027d880fc456fc004f20ac2b402f019a35c001e124940000c086ae6b00008880461f5b4c00560824e51000850802e080155f018c3c806e089278001c0800427013200800808012411c3bd0801808537c1000040802e08000fb0864848030498f3c007a080009dcb18308028038f400020d76d80005a2277bc00160800e210532e08114080385300a398806201c95401ec08000c108003cb0328fd00400800dab00a8b484560806f2f0005d0823a05ed7c0092063e980036080f3d1003184802e0802221062070802a022a34001a08003f100a2b88004087b3550000c0801e08058f1009bc4805602e828002a079cac00540827b290000a4804608002d7088dd0808c,
  0x89f18100004880920804d81002d5c8540080be930015dc80de0804a89003088801e026d640046048f6000420800133109104806c135dd4002a08160870004b080083b7a6000ae0b8510b000004820a095d1000067db23400120804681005ec080160811905001644800c08168df001224800c248f1c001e081eeff00013880180802fcf008e38800c100860000204650400060800a6718e410800a0800b8d00bd548006083f9410003908194082904d00090880100800125080015d19daa902488ad9e800360801afb033a1c818c080f359000fec805e0801f8500853880060dda24001404dc0c002257fde0002a097913d00000c810203f1c80150081e9110002b8802c0368900012080f635002bac800a08003550084a88068343358010c08016f90a1d3081040800a8b001df8830008000591d13e8820805f5c8004a35b47400b205d060000610107c004a080009d01cd808006,
  0x8018c7000cac80240800373383f8c823e08007eb054a80801e1349dc00021732c00076080374f0007d4808c08006bb12fd3c803c08002090c788c80ae08114f5001e5881060a3d7c700000c803608001d301e990805026f3b0000a36b43c006808052b101748c80ac08063e9017364800e080079f019fb88018080055100963880ba6a01d40024080348b018bcc80640800b0301fbcc804a08001a3080028d0651b100400805e31000450808c08063430012b8802a04f504003c0800bcf00c25c807601f3e000387ec3d0016c0ab16801dc08006ad2991208174080010f2a375882f80802263067ea8804e0800301050364806608030710401a081ce08000fb033c2480801cb5ec00ae08018a700fa18800a086255100009c8008080348100047c801c080384b02504480300800ffd012fe4802408011ab003e0480380896f8900008c80040806f53000ffc80080502cc001c08000a308000e50927fd000c080158f03a164807408017090009bc805e143d4800f0,
  0x8000a705c4608008027a3000280243c0001a0c40c4002a0820095000578808a08039e50015d480041cad0c00560801ff30a44b080280f1620003208032a7007f6480700803db5000d5c8030080a7ed000354802c081412f0013ac80485b7c0c0132080007f2c5ab0800c0f3e680094080004908007bb040dd1001205e8fc0114019fa4001e069d68003c070c5000c808001b752cd608036061a9c01f608016a90098588224080003b08000c10fca41008808200dd00015082ea0800097213ff4801c0802bf9011f34800e01da2800240801da700c640802435ead8004c19a0a0001e01d3940030080179f024744807a8de2d0000c080035502a428800a15ee5c0024466404001ec4b72000140800737003ff8816208089d10001ac8058080060d065e8c81588f728c0082080a3e10060f08132080287501b51c82700802e6f0801e4801e0830a5d0006f080306e26500056,
  0x1cff9c00dc08006ad0040d48114069e9400140817b670001648108062ef4001005e1f4000e023368004c7c53f0007204a43c0126aadd80012e036764000a080037100d53080da0826e010001c4808a038068000c55c9300012062354010605a90002ae0805567028a74802810c08c008608004070277e8812c083937900029080160a947a500000c808a0802f5100afb08038080cc61004dc08052080151f00b8ec804e01bf00003e3d426c008e051138006c0801f4b0020d0801808000bf020460806808008ad01c8708024b0117800120805f650144f480700802a4f00207c80060307c800e004073800469088ec011408008e9191cac803608024c500391880ec03728000700d0aa0009e25f8dc014208001df0262e081980801c2d004dd083980d0e8000340817ff9001398807448cd10003c0824d0d000478804c,
  0x3b3d000014035ea8005a07ee140004080164500171c804a080269f000688804c080006b08000df036ff10024080fe950018d88008080689f00aa48802230777c002a08000834e360080a40804eb5000e48800c080735b00032080220433a400140c58e690000048090087cd40004460d1c0080080a47500b144805208167f900163880060800a6703b5d48020080075100d35480120738f8000608442a30000ac80360800463040180800408178e7000e28800c0842a000380405b000a8b3656000240b0238f000008801e0816a5900025c806407943403660801ef7003d38801e080ef4d000b1c801a08114a7000848800c08007c3009a0080060ad9ec002a080187d0051e086ee08018d10cc57c801808000e90182c4802c08013ff00bfbc80100a0e6c001808021a10040bc805cb402b4001808052c30011b4802a19127000342f0e3800240810dff0009008014088484d00014880040800a57001ad0801a,
  0x800df30044e881e2080a6cd000374821a08002f95a1fe0823c0b5ca25000008804c3b7e10001a080af0900406c802e0800c5f057a80806808032e90100f0802e0806b890004ec803008000c501c11c803e2633d80016096bca900000c808c081509b00115480a6080023b00d2d8801808001b1080047f0222a9008008000df08001cf08a18900707f9c080056793924000c0248ec007006ec7c03000559ec02421d45b0024404780800b008151330003388018701df8007008001cd0144d880960804f8500a4c4800e138a70003cafe18800040800e8701e3f0800e08009050b6b6c80240770b4001e080cec90004d0804c0d1fb8009633576c001e080014b014df080080831d6f0002c0802a1f937c0046080075150c8e0802c08002b3042f38800408004a3130200808030e3000040080035f0d15808042081c5ad0007bc803c2f7eac012c10e21c0648080044301f88481c8080429d000d2c8006,
  0xebfc8002c13d510000603bca4001608011a1001128801208451c0026084cdb700005880160802359099e1c8030084b69700026480367aa8700038026b4000480801afb001f908004080adff0003d8801e08006c547f8d48036634800003208021c100194c81ec0d235c0090080044902750c84f024de6c000602be78001eaf8b040074080121f06575c8016080083f011fb88012326874005c0800871004a6c8016240ba0001e027d74007808002ab012edc80540801d75092334800e0806ac10065f0800c09f67ad000008807802fa28004208017e919515480ac744624000639d9800038175c7000360c19b1300000480100809f9500d08c80720800d0101f560800e08043bd0045ac800cc3bad40022029718007208085b700c9848084080017500fb648074081963700058c80940800f0d15387c8032118108003408008c371dea0803008008f57d8e008174,
  0x9e14c000a22dfd0003e080041b00ceec8016078888002c023c900022080015d3541a480020800dc9055a18802e08002f53bd15c80e652d000012a05961c0074085862b00019481c6082748b0000d881d029d1e802aa0424d4017008081b300028c802a0804c61009cd0803a080202901f14c803e080de410006a0803c0c61b8001e0e36a4005e08002090664b080607d5a70002c08004070092c880520800e3b057f6c800cc2fc940014080073708b0ac80640800fd3008ba4802435f84400f20a58c0006c01b5180060082c1a70005a8803006c3f800c6080297501690480b2081e71b0000a8800c01fa400048080576d0107d080aa0bdb84006a1357c80050195368069c17a25000cc0418880022080013708003cb01afdd003e191d38000a08003df0ea894808473b74400120801525001158803cb4c8a0003608003d1006ec48006,
  0x5fe8800220989bd700000c800601a1a8004a02fc44000a06f1b0009e0803a4b05185c801608001995b49288006083ef4100021c80020aeaa5b000008800c0b64a0005e0802dd300caec808613c1d8006a01aae4001e080b9dd0067c8802c080218512f55080d008013df049a7080da08005a7004154819608004c702577080f00800ce50fc0908374081bfd9000188816c0800923004d708002080486b00401c806a08003d7187f68800e8d8fbc00242bd054003008004930119448034441a74006e6de430001607b294005c0803e1d0032bc8076080fe27000ba0807e08003370766bc804aa5ae7000420800d2b002cfc806408004fd08cf3480660ffca800540801a6b02ee308302089cbc000a0269880042765c3c00680804ec028823829401c00857d6700021c805cc85f0400280826a2300062481aa02daf800320543a40046080657d0050588002,
  0x3de3800ee01f5e4001e631980000809a5b00018026140004c080468b0215e8806e0800e6b001cfc8046060cc000360804a230098648090065ea404980309cc00e43e84dc003e0801ad5003440801e08015490040dc807e091ac8002a1c6b4c000a080074b385b608048080166d0f6930807e0237e4003c039b34000208016a903f1e880242472d000de06c3a401425713b00198080005908003cb02b3e1000208032f30004b4800c019c34000408006f7010254806008e5985000054804a080ac61000248807804f9a8004601ad0c0086083d2000060802d4d00718c801e080db730001888018362008004609389c500000c804e08001010eb8c08120080959b006300804a09ccc4010e080bea9000b3080c0080473502d83085a408010930028388048080153d180df8800c0804fff0047a082540800eb90a371880060d5364000a0b80980038,
  0x1d9fd8002a0863f9b00008c808208000f135700081560800d3f1d66ac8026080026500a34880dc08009495412308020032bd00016080472900059480960a5fa803d408ddd0002e080085d10f374804402ab8c007808010f3001e7c805e08490810001808008080006d08000b3024ef100540847af1000098804c0800095c4905080260817b990005a483ae0802cdb0286b8800c080ed59000770804612e7840006080276b02b4288098080037705ad488034080321d03abc08066133d1c002408013ff001b6c801208016b524f8e8807816a11800a40c0890006c39f1e8004e9cb87c002201d568002a289cbc006c0fde9c005a080020900907880261728ac0004080514700249c801e08008c3003348804a06a4cc000a13d400009808009e30019f0812c080006b021fe8800a09108c003c08007c90042cc80120800599bf77f88020080274d05903880400800925bce728810a080013d01bbd480ae,
  0x8073ab0025848028230e14000c080044500594c8048080041902a294816a074d2000901da400001e08000c507b7fc801008f8ec00a802f93400920a3f54900001083580800c317c3380804a04960c00280800c0b0014ac80480800b2d00486c800e080321500b9b08028080048b023ee0800608008dd00300c80187a8cd4009608fe1130000488024c58b9000440811093000d88801608000a303564c80120c574800a408012b33adc9080f0080159b093af0824c08023c503f81881680707d8009a6d9164009008000fb00e4b4801a43d30002a61425d4013606a1e80020320918002e34dd840012080214100b8f880ae080041b16aa548012374178000c025bf000060972c73000024802c337934006a0803ee70014588060025158000e08016e1010fdc8010088c7c7000054802c02b48400640a9997700000c80ea08005930ccf48801e1d742c001a,
  0x80134906d858809405f9d0003e0800745009f748388081eeb10005f48176080024b00f53880e20802c2305da2c804e08003558d4128809c03f9600068080049dd52e70801c08037f1037758805c081cf5d000260800c044d08002403cc8000940b9c88001401f510002408007d300f5488036080565d006a9c808e0802ed30005a080360800a490bbfd48054080280d0065c4803e08001bb0183d08064026b38004e080031d9d7c348048080023b023fdc811c2031c400ea129cd000f4080477100166882040800647200a60803808026f500871081aa6c1b8c02be7eece00058080010f0555f0803c0811fe30001688012491d9c0020080062b135394800a0800503111c0080260803cdd02a5148006056828004e08061b500027480280801cb505c64c808a5bace8001808002a14919b880120199bc00c6460938000c12f1500056080f2b300575c81da55cb5000f00614b00042,
  0x80029511aa8c80360804513002118803e08005db00679c8036086e7f5000020800c0800dc700ca588066066a24004831bb6c009408004cd1ffa648038080fb750032a4802a08005b31309c08048080184d00c4d08012568e5c003c384e24006c97eae40016080438d00e5b0804a2e47ac01da0800aa90060988066080011b01a3ec80220802b6f01219880900803b2300bf5880240800fe90299d08024080099b724db8800208c4ba7000074801608001eb4f4538803c6d49a00240080013900b9a080de0506c401160e49f800340800107012a508386510cbc0094125cac0120080007108000a703aaad001808009a302052c802c080246b00065c800608004a30d8788805adacb9c00422c173000400822b4d000570803c0c2328000e08002f94d7884801e080032b005d80801e5e7104005e83d138004804b76800080801b55055e58806608003050d558c805a080029308334881c008007cf293dd88008,
  0x20000058c4ee8c03008002cf05a8b8802a080079d00792c806608001676ab3d8800c08000ad0800427019ec1004408687c10001a880240801591000b50815a5ebe3400ba0dd928003c0800aab026610801e2a2844012c0810a6f0006cc806c08005db01e4a4800e080345703cb78812408007730030008554a2fe080024080bd4f0001f080122d0a1c008208002a50398e88032045cd4000c081052300193480040800e5915e66480329e5d0000700800c0b0023a080120802113008244800c080006702ecd4805a1e4fb000300815c8b00021080421ffa940026c2e00000880ec910001a26d1cc006c080028701af3c802a01cb50005a0802f2701dc4480540808c53002e6c8064080017f01284c80360b5b00001e08002cfa09d048056080cd5b000b0880280802d3b0166f88132080021d063e6482040802bcd000a1480c0057e1c018608000c10387908048071f40006853425004420806e3b000e7c803c,
  0x80b52d0004308046085d30b0002ac802c1ac4f4001203f1d80034114fc00024553518002a0800053140a3c802a080137b017df0807e0800089041e4480b621108801bc0826e9d0000d08010080015b2607f0803c057468002608002870494ec804608037a900a20080240a32480018059028009c0801c3d1bcc30806008001df012ed081760800edb021fbc83fc7c561c004e3105d0003a080006b0b787c805413188c000608029e900d09880e4082d11f000360800e0802dc700218c801243d1e0001680dd5c0060247f2c005c791c24007c0803c5b001f44802403f174002a0800653006fd8800208021f1001d6c802e087248b00007880cc7d74b000065ed4cc00480830ae70002ac81700800dd3001b1c80481e9dc4003a16f1700018080060d015f00804a1848c400220a135800200491080040034578000e9f85b4003a,
  0x80545300823884160adaac002208010e7263f2880122b248c001208000290eff1080620802c8700a774800a08010af0cd308800240cbbc001c6d00d4001e0801223055f80801aa139ec0046d00440000808156f10001708030026e30002a08015c105a994802e0800d2d01a8e080f00806fbf01df4081da05a15c00569f4060002401c148007e5cec0c004e0800283229d80802e05accc0012080003b08000bf052b010020081023b0012408036024e24001813307c020a0809ce3000f10851001d290000a02385c002a08001853cd248806c05e0b0003c141798003e081d0f90006d48006,
]

theorem S0 : RSFrame.seg 52065172000000 52065172997320 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114510004454550555510545554114515114505514555555514554554555555555555554555555555555555545555515555555555155555545555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555515555555554555555555155555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555554555555515555555555555555555555545555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065171991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52065172000000 52065173000000 52065172997320 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114510004454550555510545554114515114505514555555514554554555555555555554555555555555555545555515555555555155555545555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555515555555554555555555155555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555554555555515555555555555555555555545555555554555555555555555555555555555555555555555515555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065172 * 1000000 ≤ n → n < 52065173 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065172000000 52065171991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065172 <= b) (hhi : b < 52065173) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065172 52065173 RSData.cov b hb hlo hhi
