-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_53_b52065332
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:57:49.426731+00:00
-- url     : https://prove2.me/submissions/da5d4396-053f-4e85-b66a-20ab523205a0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065332. Every even n in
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
  0x800a81001a80804e08031030026b480660801f7b0068c8804c08000fb15d3808026082dcf5000b8480660840459000398802834b6d800260afbec0036080088320a2e0800602dcc4000a08001f30c14408018064cb0010e080029500b034804208015b5006870828e03a55404260803cf7006fa88126026acc001803a0ec0026080006d09ed40801801f69000045f503800680a116800420809043004acc801604558800200800727395228802405a100005a0bfa44001eb4dab0001696a794005008006f10050b480720660a0001003b4c00068289c10001c20f088003e184ed4009c080085f02770480362241580024080005303f610807c080137b01a4d8808608021d701de6c800608006830023c0801e083a7a70000f4804c08c4dad00003c800851e4f4003c877d840018080089b0b28bc801606c588005408005814b91209534,
  0x2bf30004827f340004c024d38003e08016af000a84838a080055100cf98820a080375d006b44800a08000350800043124711004ad0b014006a0802ba900bfb880120800a57007e9c80360801f9d000b28800c08740f5000120803c176b38009c08050d50002d080d4080438d0005a8804203d4cc004007d64c000208007c30099808010080003d12eb20805403c408005a08001a31215b480140848e3f000044801c01bd2c002a0800101075c9080c884034000420407a400ca0802cb70005b882a80801de10021588544080032b004a10801231d85c0014089ecd100002c8054194654000601b5b000340802f4d0a9998808a080269f03707480200802c810a8cdc80367ae628002201cf2c003c0801ca5011214802a031308002c1ab240004607f32c00120802cef001350800c052668000e08003fd335f5c80460800c410d8cf08096082baf3000084802007de240072,
  0x80adf900ad3c800608009ef01f93080160800b3f3f933c801226f1c0003608cbd2b00006c8012080ab4d0078f0803c019fc8003c080015b00fb408080080010d2abe408060080319900560081aa17cc6c052c080079f00534c802c087e18d0001648048080116305b7fc805e0800161023c10804e0801f750091ec801a1e00e0006408040a3024be88036080341300d974803c17aedc002008a484010e082d9f7000968801c08952000302583c0005007882000780802bf90009b0803a6c9c3c001a01a308003a0808c470001ec810a0801c2b01bb80821c08051f70006988126325ffc0214080010708003a90289150054709dac0038080644f0012dc803088f4d4008e9b82c0005008064f1003e60813005364000140a83280052080671900560480328df3b00040cd119000062ebc24000c080124700840c800c080067902ebcc806c0800a138247b4803808003f5004724819e,
  0x100000db269b0806808021b5005fe0804c5ec878014a08007c9007eb480c8234fa401667058e8003e0800b1b001654820e148d4000de5e757401160872287000118802207980c00062a8c5800081dca28009a75a2840042080008305bbc0832a03a2e4002c0903dc001e0800dcd27bd5880340801c7300261080060800199b8ca7c8008080160708949480060802849094348807808aa4af000038801208270bb00065c80de0772a8001c03b7c000f808ba20b00005080cca2ed58008a08007c33a207c806a082012b000210805c853ce800400dabc8004402ac5000522ca99c004201e168008601b254005a0802b3f071f7884d4080cff100028080ac080010d0548888006081cb3b00009c8036080006d075570804208025f7003a1480200816997000e74804008646c00440801349001544802e0809c3500049880fe0a342c005808015bb000e4c8020,
  0x805afb0092d88024d635d00034036a68000c04ae5001021b8454006009bd9c0084080ffa90005648048069aa40038080629f000acc804c4f09440006080ed550001e080301b45c0003289a35c00be080004908001910aa52100064ac79c0030051bc4009808030cb02d854807e080187d0440488084080095f0103c0806a08026dd06eae48006080429d00fc60806008002ef08003b9004ce100500494800012561dcc00480800419004754801c0801231002b14806808003711c3e4485880807ed3006db482f43bb96c004c085281d00003c801203f8d0004208004270174cc8012798a6800c608052c9003e9480121631880042269664000821ae74000a0503d00024be7c28000e08aadc0064080387d052d1c8002080636d025ca0803a62eadc001e080025f0133b08008352d20003608d1fa7000034800608011830096c88040080024b03dc38803c,
  0x827eef00027c81d601cd3804020801b37012cdc8018033fec00040800ffd0022bc80201026ec005a0802429003b38803402b0b0003c08000a77ab2d8801a827c84007c080059552fbe48002a2cc58001c121b9000060a32cc00922bd240006008000250dac008034b8c0c800ba080b7910002f480381a72a401da0800089090a0081b0028d20001e0815091001c0c803c0801543062e94802808004eb702bdc802c5bea4c00040800e7501374c805a08002e304cf3880540800257c2dba0802a4ecf84013a0e8bb803122caa04000a080368b002e2080080810b130001d0804607ca94004202a0c00068b106d0009404b258003c9de9f0004802fdc0003c080016f2d50e8802a6647f400081494dc001c0800679008d54806608009fd0e87a080121250340032081c64500147882fa36fc6400a8472ffc019e,
  0x80014b080031d01f6bd006e0800aab02675081b652c82c0156097fb801800806629000548801e47c71c004634a37000c201cba4002e0834300024088f680018080d9510005588006080006b08001850600cd000208010c9005e488010183978003c0311700036080152b15d08c8062081d64700014080e81360b000f2029c24005e0802fb300b850802c01ad6800d00801f9101bcd880660808357000b34801e0841f3300009080384da7a0012408a7b1f000078821608037f700057c815009962400cc080012502fb2c80080a9fdc0024030e5c0042090c0800581047d8001408008e1002980800c965368007c0800ac10284d0807a080a0fd0033a480160805d470095708008080032b048bc080c00518c000820801d3501c7c4804808007cda128fc821601f50000020813b1f000b2c80120abb70d00000880063e233c00240800e7d0081ec80220500400096,
  0x216ac009c3f71a40004080813b006dd480ae0800d3f3656d080fe0862e090000d480a208000e905c450800a08013ed0010ec802c02110400d2081c3c900008080e20807e010014f4807e080019108001fd0210c101620475ec006c33413402d80802b4b00409c80160801993041e98800c7a3fd00072080152502523c804a01c358004808031c30468b8801808ec480034080001f191e50806e45e67400300819579000224807838bdbc00900372c40012088adaf0000a0804e067394007012f8f4011682bde802020257dc0026085ad99000028801c0800e3b1081b0802418b4a800240803ea1057120806809bdc45000010813eb332e40154c206c4000208007c9153d28801c0803e2f01fcb0800208a781300001c82020800595019d2880b0083c371000088807e03532c00a07884e4000815d8c400165460f0008a08009ef105264802408000ef00f87c8024,
  0x610b8002401e5e000cc055c7800580824ddf0007f883f60800a21047304801e04e8d00014051bc800c608061b501d59481605dc20401641bbc3c004608045490215e8805c080015b71c1508006be8c340046084ea0300004880784bc76800200825d3f000208801802001800424714cc004e448c8800540a50d0001009610f3000030803e080025f05e6dc80220804633005a3080240800b5101e438804a693724002e080048b4301e880147151b0002208062e90003b480368a3f0000ce02a0ac0072080028d02c68080f032ba2001f608000432592fc8018081dfd10005f480260c57c8002e18e0dc00a2300228046a080022328df5c80b403b27c002a0805147006178804c121d700036025a340012195d2000661c09d4004e05f98800260663ec002e024b10000e0f85e40024,
  0x8447a70000f080780800595002ee0800808046b10110f08040080109108d2d0800225dad40072219db80010081ec3d0013c880323a7e3400540805bb1007bec806608001610f4c90805e01f314004a2d0760017205abc40018080050b00b8a4801a02c5b8005a07ddbc001e048868004008d2d210000188014225680001e0800be13f7a9c804c05f4e4009835113c0022b574180162080cb7100039c802008004a90b6e7c8048080064105488c81d80a69ec03c608020c501b0a880b40800329020d00809e11a13c004001f52400200a2664001e08008dd04d048804e7dd6bc001e0800305012d70800c030508002e873cb40032080998500c5a880040801f970909f08044080d2fd000b4880a6081545d001e2480500801f91000a9480365e15d0000601f15c00460807e2f0029e880a208009490a995c802a7fb600006e08617c001e,
  0x84ff8700004c8306a5ec980012080392500553c80220800ce3013f2080123c25d40044080003b080008919dad5000c21197c003a04030800d40804b0d003f4080be05007c000609d848002a0816c2d00030c800813ee84007808030fb001d2c80a6080366b002e0880740f0af001900847b0000c166038001a08003cb41028480422a4c4002bc08011ab3fdc388006082240900012c801e1a7480005a08003c707c524805a080042d6de9a8805c08a640b00002081b60801c8100508c81f86a637c00400802db301662c8068084bda50000748048033b9c004008019a3216834800e080c1450017c88034080062b019ce0805008564a30000808240080022d01ea00803a3ad8a4001e057e700024cc145800300809a5500079880600511c800900f406800080800b150039f880180a22c1f0000088012082947700040c80100197ac000c3f4c74000c08008e100f81c8102,
  0x44a82c012c6875cc018a89af78002408031c7009060802a09e18400440805a85010b448028a18c2c00020802b6f0008b0802a08023dd00c61c80780480a4007655464001020803be301e6cc8018afe24c003c13acac001a01dba000540800aa9017b488010071e08006808000f105a9e8806408006ad01278081dc170548001604005c00120800059080006111500900860801a110a618c801e0800529182e7080880800e875b13a080a803537000c266f2e4041808001cd430134806e080741b015040802204d3340012022068000c58eb40003808004490590b0800a18f63c0018436d4c0008080568900428c804e080236300d2a080541b6068009c41488000489bd91000240880e6d0000b880e20802a13000b9480360800827a3f99880545715300002124a8400a60caf8000c60811087002004800c0a0c440224,
  0x828b8f00012c80085c0f7400280803f410006fc8024a4b98c001a0801d950836f8811a080c491000374801008001df00b574803e100000db8814880a80a191a3000008802403d55000040800115170bf8801a080963d0003dc8078080067919424c8030042524000a294150008a0f23dc000e081e8000223559ec008601cb50001201a48c00180800df3001274800408000ef08001510300cd00663350b800bc08034630009508066055c1c007226eca0009a0800eef016d94815e0800ffd004c708106031d94001e08002692c27e88084aeb2e0021231572403720cd378006017eb980016a66704000208029d7066ce8802e0821adb0008ac800c01b9fc004808000a703054c80600819d170001a4803c0ac56c006220af28000c2835700034022cc80002080071f025eec8046080079f015dc88068080010f080035f00d6e90220026e9800da,
  0x800035080033d1026cd004808002c5868a94802008002f901a63c800a045630002a01b1bc000801d89c002a07c048000a0835a5300006c801408098f500057480b23b14c80038080058f0a1ac880e20c5c1c01b8084df6f000034833040e32c00e81ced44001a080285d0016708042a09ffc001e6243d0003a081040b000cfc8026080c76300073080047a79d8003c1f78b000963a21bc006008000df066d8c823417e434002608059750090d0801e085fe6700002c800a269280003008000f11be22080680800295009130805e1e4e2400325c2670000607b20c00d8080142f08ad7c804608006b9017778810805701800922b8644001e08005cf00b3d88018080236b00519880360800fe90139c480be04e7e00018020c70059408006cda89a08808a6d76dc004a08006476db9e080880806ebf001e308068080f2ff000880805a0800f1700401c801c,
  0x80003d08001c1057581013e196ccc00600804be3000b9c8004129c6c00960806971000330801e34aba4007208033410009f080780800223568800802415dab8000c09f42000081c53d0001808c38cb000020801605a414007e01cea8001286ee24007e080a06100244880ce0cf29c008408008331ea69c8396080f1e700011881620802443011534805a090d8f700001080040800a570069a8800c2d4fb0003c146a18002603c2b4000408027b9010b54806207d6e000040807957001cc88018050a180018349038009c080011b6b2c808006030c6c00120803991005b50801e0804c79000414800608002ab09f55880720b2dac022e04cab8008a08043c70004d4802008eaa31000014809008000830fc23c801c01f29c00120800683002aa880021c14f40016080006102a22880a4080062f015e80834008079cf012c00826027b440003608027770081948010,
  0x800097080025f06864100f20800c5f0555a480060556900034085bf6f00004880240800167959ee08024081f6970001f8803c9ead20005a08023c502eb9c802c080064108007bb002b55004808004b100bdc4805208013672911e0801a16ff9c0078379d8c001608050e30287d0811c05af68025e0800be100295485320804a7d0007088030a7a888003ea65644005e0800425034560800e081c06f00016c803c08016130084ec802834ed2c002412510c00061c4b98004408010a300fce080102e2180001a32e20400040802e250233f4801e080098501456880260800c070b0e04802408052a501988c800a08022630028e081ee0c9253500000480460838447000048803008057470035e880020811d3b0018f4803a2765a0004425f988007008000250c361880bc080a91b001240801e0b5a5c0064a8660c00c80208e4013c0c3da4003294939000aea0ecac018001f19c017a,
  0xa8b340072033af80008080019100c238803008f588000c08a9c5d0000a080300843b5300008080ac05458800cc08002230081f080684261400088080181309e550807e0ef2a4005c08096e500074c8012080089fbd4ef8800c0a3e4000480800b6541b2d082f8b9d9c00008baeb30002e080028130a68c800e080043f05d98880420801d71000ac4807227a130015c026ae8019e153a94003c3f6374000a01f71000600800a211346108050080010d01aef08022082dae70002ac8012080077306b8f8800685c2b400203ac58c000c080529300eef480462d757800260800ffd09275c80d2080d141000118800c08324c50002b080160569f400060801d690019c8804a0895aeb0000bc810e0800c831e51f88150080371b0101f882020998dc033e060878004056ac7800024e747400960801145001a688138080003508000898c5d3940fa0e2cbc005a,
  0x1c64c001e050758007c0801f0f006870804e45c4740024300294003e02e45000220806fbf0094ec801a021c2800ee08005ad8e977c8072080074f772818844c08002d703a240807e0800b2901e8e482aa081e38b000e10803c086e461000078800c134e2000261384cc00041356cc004408065390004648024089f91900002c8006080035502317080549da188000c08136270002308028080085f0032a0813a0820167000124801008bfec002608000970177408046096d2c007a08001c91b184080520e54f4018c08074fb000c248180023a8404ec08007bb14b29c802408005510999fc80680208fc000c025bf4007c0800529040dc4801a2ce670000604b9c4005e15aa28001a080370700143c806c080b76d0003dc802e08031ed011e20801a0801aab00157c800403399c00381dec64004833fa640030d66f6400180800d3d82da1c8004,
  0x3e106800640804d330015f0810208018fd00bc34805c0a7f2c04860848743000208805408012af0022c081bc8d617800820811339001494800c080072712f00c802c0c6af4001209470eb000010802a080012500c2bc807e080009708000a702cce100ccb5b808000a43b56400140800e8f0aa1bc801c0363b40024092d8400386b2e44002e23fdc00018170cd00012088b49f00005480c608317e90001e0801209dbe4003c0fd29c007a0362900040080006b0b16f080a408007cd005698828e080020b0a2ed48336070d80002808012b90cdd10801ac0a3b4001e08000c708000d30178410004024a98002c8394a0007834e430001e148ae400524ed3b0000c12c2880074092d799000010801e08018e51b9cf480100803e3301085480ae0803a5b000a9880d808019990013c8807208033a302f91c800c132b94008ab8e078003c08001bb0082e0803e,
  0x8ed551000014802208005fb0059a0806c02d018005c0802905001570800a081caa50002ac80180280ec001a08055850004e88010ab7188004a52834c0058080687100510c800c065cc4000e0801f9705ea808016080ae130003fc803c07cd1c00f2081c289000188800a2f2f1400624b0be0002a081804900199c800a057618000c08005bf0fc66080c608020ab0450fc809608004c100c8888008080008b03a3b8803c08000f108002bd03782100520316a402b208001750398e8859408002ef00ab9080fe0806a8d005ecc804005c28c0002080018d080052f021c51001c08037df000498804210f53c0006080011501597880020356e4000c04309c00281b8e5c00568ce1f00016080568300cccc800818a45c003a3ca3e0003ec98ccc000429ff1c000e0805f090005808060080a4590001c080540884d0d000038802a6a3a74002a08c770003408000e5086a188008,
  0xeb334000a0802011000bb8804a04ed94003a080d65d0008d080a808000c72af4e0800c81ae180012bb899c00360800761019f088006080050385c88480140801e17002ecc810e0595880144080159100f1608088b28db0002098c9b001680801979001a8082d60871df700009480ea01cf00003408048f700316880420800f07001a7c8012082a0bb0006f080360804fa900a50c800c0692dc00300800ce3332ab4800608000e3174f008066080002505fdfc808408000bf0a4a5480a20800329025c68801802545800382ab5a8001017df18003008004fd22a2f88006080051b4d3d9c801208000971b6fd8806c08040a903ad4080082150b00052080045507a9f48086882a00009a0800481008664804807ec0c0032080257309918880183cc6f800d67fa2d4000608001a5010710808ad6122c003c050004001a0602f000ae03f70c03a8021ab40390,
  0x8008ad039260803c092672500002880220803ee100054c8012080031d0d7e808066025c8c0032088a6cb0000b080600abe5000b208009ad012ccc810808005b3009c9c809882dd440042080038b080055d007aa9003a081384300207c803e0e9f98000c1f21a0004c08004258b0938803203c8e40072656180004e01d90c00580809b5900ca2c81741d5254017a09ecc85000018818cb08a4000600800493151f8080140803235042bf880040827e9b000090802c03f1480054082bec50003d0818c08118db0000e880040803b2100afb0803c08043f9037cc880080800167075d288036281b0c0036174f100006215774003608002f5011db88010080205f001278806e0818fdf001bd48036081ad0006653698400341792a401040800fe90019cc804e0801a7d0b2e08818404a670000208807c017e08094130009f081e80878c0000c088418001e29c3ec0030,
  0xfe7040076080040905e9b083a8cb35200014080cbd70009c88042080d727005384801c0824d550002c480320800a85004108802a1a56940090080b8f700b014804208080e1000820800a0872940012576bb8003e08d16c0030053404000c0552bc008a08015670033a080040870a800420bcf0401f8080b37d00381c81e2179c2000040800e210022988014080930b0004908048323b60005e0800c410fc78c80269fd138004e06d63c0046515310001808099f1001f80803c08052a5006d0880bc18e9b0000a080a52b000b948032169ef80064281730000806f2c0001808058730043708006080baa1002cec80780802659001ff4801c08002bd08568c80f208052db00ac5880161c96a400800c9eb4012408000ad5e92248062080004903bec0809a5d8f64000659da80014a060dec026612f0a0001e47bebc0042,
  0x5c9ec000a0ca608000e01c48c000499110400060b82d8000e080061704b5fc802e0759f000ba51da64003608009a30e57708006082850d0000cc800608071fb006a688012a1b53c00680c787c004202df8001c8a36c30003c32ebf800760802b3d000ffc801a02eb98002a08006c5117344803a0800c0b00567080900922b000da1df2f40184080e00500303c816e1a8818025e080170912474c800e08037ab061100807608007eb00d91480e40800dcd0d67f480025ed4c8001e0805e130187948012039e1800700841c150000d880e437e24000180800745295e30c09c1d46d8002008f3480048080446f000cb8805404e920005e080050901428c8080062624004857c6f4001673d53800aa080032b08004690089ed001e03ed0800a808037f3007a688138085510f000218805808024670384a880120800b5175c5c48014,
  0x868ad70000e88054081056b000170801202c43400dc024144007a09b360000c080a3c7006a588030039158000a0801cb5000d44800c0801625014d9c806e08000a308c560802408003d1007238810c080003507ec00801e08000fb6f2754825808000f108007cf018a5d015650584800c608005cf02118c81fe0403e0000e08028810013fc8084080b3c500290c80f60800e7d02a53080729b7cf400103a410c00320329d800160800c5f215454805a08014d50d14a88050086eeeb0000688006080bb2d00022c800c0801e4f05227480220800089128280802c8b809800520fec04003c084a03500003c802008000e302af6480841dc764003c021adc00543136040006835318002e08000fb0657fc8008760f1c001668c400019408039910071d880ea08000833da59480f008f37bd00001c84c608005cb0245b8808a02f82c000e02fa2800ba0801c4b00cfa48004074b2c0020,
  0x7eb9cc01060800d79217cc88060080a5c5002a1880022cb3ac0012080013d02d88080160800ae500e934801e886d28001e0800277a30e6c8020042f34008a0fa618004060b598009c08000b301725080cc0ec17800ec0801ddb0334a084e4081fab70015788102850ee4000208021c10008308064080c9df000d6880140252e000300800125080021d041b41000c04b2380024149020003c08070510010d880ae080293f006e74807808012cd04c9c4802e41874000060815073002f0480060800013080016f1eff7900980eb9b8007608005a70034bc80180800295016584805002079400120804fdb00bd98800c08011ab030c80803672f31400c406d9440030080055128bd2c80aa08105bb00014880a208003ad025d2c807c08006b90e0c64832617fb3001c8080008901e14081fc01b5280018080005904d658801a085a440028080163d009954807e080064109b8f8809c08017bf0014a08044,
  0x1395ac000a080058f0660a8800e08006c5038bc4806a3c4d58000e0800d3f0013ac802490c52c005808000ad08000bf12ffb5000208049e1008cf080340800d210014e880080804d8302dcf8803c41bea0007c15c8e800a808065ad0004f8801408867000a008005950b23b081c870572001a608001af56e12c8058307d64014616787800a80800e9b2c0a98840208012df1645c4800a86dff00038080201112130080100802b6f0691e0801e08019310030fc80020888f97000020801c032c5800081b2968001009df38100001880361833fc0002080007f08000b306f6590040b8a928000808013ed00224880280803b7b0272e8805608668e900023c80ca161688000e41fc2c002490e5840022080050b035a00801408000ad049ce880c647d12401f67e5760037a080457d000fbc81bc2856ac0006032368005408016a902f7408004080008b03bb68801e08007730301d48044,
  0x2b794027208003fb0a83a08268080072703093080120807f150049148002083e5b5000398805a08028ed031a74800a080077311616080a40801dd700353880541d4530019208103ed0002e4804009363c00120802653000a088048080075120d228808a109d940008081246d000a3c80040844bc300006c80086c12dc003c081a45900016c8012065cc00078080007f3a1fb0806419921800260804c7f000c2c80460c9690004808003e5037e6080ae02b1ac001a08003056ada10816c0815ee900010880420803aa501d7cc8068080e77f000494800a0287100096086a7d50000848332090cc57000040830408016eb0049688042080146b00882c800c59e2fc001a01c82800105178d80032a75f3c00401a463c0002354ee0003c0850ba50002088034080004908000a7046b01006008003b900f6c08278080465d011030800a087c38b00012c805c0f1a44001c080582b011b5c800812043c0048,
  0x502308009617778c0020c4695400640215ac002a08005ab3126c080020800e17030074801c2b874400444eab4c003c038d4c00ac084e4ff00009c803208a90c7000098804e0800bb700790480580805ed90020ac801838f9c4001a01a9380048100005352a3788012050e6c000407a7b4001ad98b78000abbf3ec007abdbe6000be08002dd17fc6482be080040fb02998808408003299bdd20812c293058026a080042d007d1c8042080ad65000cf080480804f2d022ce080ea0862a350000fc800e029510000a097375900000c800e08df0a30000408012080a06100c79c80120658e800240585b0001e084105d00013480420c8e10005408259ab000238807861be680018080089b1e9008803c08004bd017ab0809c0248f80012080205100275c802a2c0a80000608006bb114ff48040080755f009a5c806c0b535c0078a4bd940114,
  0x4a10d400240800923007b34801e446d08000c080055d003350801608002ab15da7c801e08052090007388030c0a12800c80800dd303ff0880168fdb640080080099b0e8f3480340800fad151fec841060a0ac034208001398c62008018097b70003a080123700e2a4805a02050800482979180042080153d09165c802a0800d810f7440802610b49c000c2247640012082d79f0008f8801808028610011d8808818aa58000611a75c00241d7324004e080008911173880482352a800483c1d58000863b43800280800c250fe088802a0800b65001bcc8030144984008c080011907fea4804836763c001e7ca1d000c4080e58b0001c8802403cde0008c35c0080096c575fc00be0800bf5048ba08050080078d069c4080dc08425990000d8824c0aeed000780800eb70705008188085aa1b0000d0828e0cf034001064b63c0036,
  0x7e43000240ee7c800480a78221000008800c08012c12d47c08012080026b047e84803c037004010c080102b2c29148212090177700002880fa1d0a9c004807a96401fa04165000ae0806a370093dc81ec19aa4400120805e5702a5d880160802063014cdc801e08000bf039ab08036080015b080026b08925d005a177ab0002401ced80014c96160007815cad000ba01d6b400160800955063cf080140fbcc8006602930c003c2cc6cc0010080f8b700021c800e0d9bc800820264b4001a05cd50001c085038003c0ada00001a080f6eb00028c81de080017f0b99d086020847c40004080139f000da4803208001011d91a0808a080221b00868c801c0b3de4000c03c33c005a06f048001e08005bf167814802a02ffb8001a08001a308002e3025fe5000c4aa034001c080007f676434803008000a716431c805c0804d8100de948018,
  0x80023b01dd98800ca610800048024fb0002e080856f00036c800208ba7d3000050801c02adf8008408000670f465080e608015b5020fe480160803259001e4880240801a8712801080020bde840022080161900253880080bc0c800520267240006058ea8004a7c46e40046080065501b0788038080c5a1001b58801e08ad54000a080048b13b43880302e438800065ff5a4002608005d1015a30804e02371c001e08000490800503067b89003c08013eb00226080280848cad0000f080020817d110000d4807e0fc910000c0817e5b0004888216080025f5941cc811e0805827002a30802a4295ac00c83f5d34014208033a30129188108a40b68025e01c98c003622f41000600800943cb0310800e0800a2100476c801e1221f800c43ecc100008228e00004e08008050464748084126014003c080050b222bec800a096f9000d40803c53001168803c,
  0x800a5722e294802635dbc80138080ec7b00042880a808002b32051c8801e0804a8f0153048192b19c68004c01ac700018056ca00042080387d003174801e080006b080021d07b661001243d5ec00361be2b0006008123470007b080720822b6d00059480660819f27000660801808002950235b0802a08007b5009894808c0708dc000a08005a7004290802a080b25b00372c80f0038d6c024218ff380208035e0800020814c750004848030187c0c00540802185086804804c0802383002cc48068080ac7f0039d480421467700022ca7964009007c7ac00367aa5a001d408008cb012e5880200800851069f68804c0802a4f0073e0803622a24400420802ac50701108056080a18d00019c80280804cfd02ffc4804a080009d0bf920800633d7b4007c080020900dbcc8092080151f070b3882c20819ab1000294828e0800b6f010e18801e0800a310097ec8068080064100721c800c019c6c004e,
  0xd99e2800301de2e8000444e68000560804efb02f1f48048084573300008c803001f8dc010ea4dd88000601da6400040800a8b27daf4801813ece4002630a13800403fee0800503bc308001c03f720001e733dac003008001010e1384808408001250673d4801e0800653280b00803008009a30023a080181ae8f0003c08168130004088050080f241002218802806919800a88efb1801020804e5f0005648020168a4c0034095c03d00000c80080801337404e9c806a0803ed702c1488032031f0400fc080042d08cadc8106080a22f003cc0810a0801391000db48154083589d00036c809006204c003e080568900068883d008023dd001428801e615774002a0800dc900c438801a08ad2150000348006086573700008880100855b470001688020036728001039475800a208021130158c4808c02281c004e0800f5b173a80815608002570a23648040,
  0x7bca4001e080012508006cd01bac1001c08062ff00088880445c080000a80800cb30057508124080758900b568817008000df080017f25e399013208006a30a880c84f03c4d7c002a0ccc90002009209bf00001080520800cf70579b4802608055270040c0801c08001d3056bf8800c0811a25000210807805718000200800a7b0179c0801208324fd000284800c06e9a40022080013d0552c080cc080008b024558803802171800160a5dd4000c0807f6d004c14800c08008db02274c8008079ab4002a0800511003d888088024798002a01fc8c005a0801d3f00c5a0805c171298004c0801d71007530803008009f52bfb3080ae0801517015b348008a32014001e08000a308000c5016419000408006d9006d80804208039e50265d4802a0804c6700ad2880500818ccd000c98802a270d4c00c40800c11001e3c8288027e9405661ef730001205ad24004c08047fb000c3c800e5271b8000608096650060348042,
  0x8020ff0009208004080fd970055f88048080abf50005b8808006e0f800300804f490383d88004080c6a90002a0800604db5c00180801a6b01218c802c285c5c00721a23e80042b0597c003c080bd0d0012dc8028080141b2fb884807a0800a9f01d998802801a47800120800cf100a5cc801808003a9012c248030124e54006e08004271a64b8815c0a75f0004c08161e70001388036080d43b002b8c80720800cbb0013f8801434ff00001647af840036236ef8001e0800b6510364480b608169f1000140829e0822e650003fc80da8bf210028608053ff0019448014019b7400760801c1315e430803ccf7878002430a710003c080260500c5888002081136b00017c8004088546b0001448008080092b00254c803065bdb4001c0e777400360691c800785eaf2800320914bc000a091ad00032087a357000034800a080125f00136880320800c5f001a5c800c,
  0x8039ef00784c800c080374f00292c801808064c700287c802803a884000854799400346cd4c401e00d0c5c02520801d53012030809c080cd3f0005888162080069d005b448078485c94000e19cd3800061f1c8c00240808d710017e4805e1313580014080017508004b1009b31006a08017c90136ec8096084ba13000030800e081397b001984802a0640a0000c169c58000c24e570004601a4840008080d99f00199c804c0805aa301c68c80680804b3b0005a480060802fdb02c1208024d51ca80054080f2930008b08078091040005a081b45100145480543ed7b4001e081db070002188084092391d000020806a0803ebd000564801208d258002c0803be100083080de1195640006359788000c080d7bd000310800c142fd80024066170009a0800f3147112c806208138cd001ad880c40800305019710800c08000d3080011502c719004e1c671c065008022bd01e5fc80ae,
  0x80008301b27c832c0ae4dc005404f78400780825885000184800a08008bd001d708018303b400030027420000e080088309440c804008011c300b79c805402eefc001a080f0790024e8807008001c902b81880260438c4002e080119b1a11e08152270e6c0012080120d112ad88108080141b0092c88030080006d08001a308f93900280804ad5003498801e0805563001c74802a08031c70453d8802408029210313808012080b4e3002154801423f50c00700802f750005dc820691dc38007008183cd001c9880a4063fa00360087da0005437bc28001008024cd093b58800608002ab3295d4801e12ab90001408069a30002388042080655f003a84801208004c70c658080340e4a9800ae02034c0026149b30005208057610043ec812809bc51b00001480f0080074b17096c803408013910565bc81980800bcb0137f4800208001a5017b00804e08069d300035c80040823ced001074801202cd78001a,
  0x9fc18001808165c7000f48804204086c002ad7a6c00020057200001e08514bd00016480120802f7d055ae0802808005fb04f530808c04b908002a4e5dac00c40800acf066a44802a08b7cb50000a8803c080017501b87080480804339000900803608004cd00600c80606729e40038107d2c001e45afd800180805ebb00b2b88004102e1000680e14a0004c0bee480054080022d606a20804e08f0340032529360008e0800d4f08165482040d0e3c01d00312dc00be080033d08b9e0800c72f018000608152470005dc8188095e1a300002c806c09e14c00ca34b000011408006d9c6ba18800241b5a40022087b0cb000030800e08037c900095c80420805fb300265080060807159005d5c8028080332f00acbc801259acf0004201ac040038080134f00e6b480700849cdb0001ec80200815e3b000f3480421434f800900848d6700003881a2,
  0x412e80036b60af4000a21d12800b0078538005a080181308ab2c8022085bf070000308012128874002a08007c300ad8880027d1454005a0801b2f00e4808012ad31ac00520800871001d58802cc6c220010808000ef08001014cc2b10148c47ac0002c24f698010815683800280800295507bb8801e080035f1b0d5c8054080044902ed0480ce476ca80100080690b00154881d009fc6c7000008802810ed6800a212bcf4006608de880008080142f002d288022080020b0e922c81c8080121d2b85f4804a10e830011408000ef659fc880b20820f7500006c80960824b9f0003d8804808010b1078bb88008020c68007c01f440008414d1f8009eba3f2c0042080f40300303880a208000bf02501c80180803b11004594800615d53800660805db900485c8052080040707bbe88030080536300229881700800fd300c00881f20800f31001fc4843e08037df0628588010,
  0x435d04001c0c92ac00180800f4f0188f480260814c590001f0800a05610c00d20dbbe80002132b8c00540805c8700bfbc801e0801ab9009d90800c2c8eb80072080050300aa44800a3a8480000ea59df400060817cb70012f8807e0b622400721c878801140800b1b015c7080900805dc1001e10825e4adf9401f20822ffd0003b0826808001fd080049300f841001a01e79400d20805e750003e8800a0834cfd0000b48002ca70f0004608005cb0182dc801208007ed407d6080b608001df08001eb02f8e500421482700034080016f01ee888026458554001608023ad003b10800c0800b150234a8805a0b49e400420d7400010e080040f2de8a4800e703b08008e174dbc0026087a6f500002080960219ac003c196da402b80f919c01120590e802c408003f502ec208258080017f13119080023517b400480256dc0010400f7400da,
  0x807dcb00de00805a0802263035c948024aa18c4000204750000300800de502d460800c0807225000e688024526e400004393a3800a808019cf0701e8801e0df0d400a408000f109037c84542850e4003c08000a308004b102424d000c51222c002601f8e001020812ed70001cc801c080049331323c803e0801d5306b7888040080013d08001a507084900380647f8028e08057e50051bc801c13277400420800b471292a0800e08153e30002ec8028082a2b1000114801e2841a8001a0845b770000bc80d2080222b0c31a0801008002dd014940802c080125f018c98806042a138002e080010d0f119480180bdb1c0006080011928d250801e08011830107ac804403bbe400c441ae34001e07657800620800e8f5ae19480b25d0660003c08068ed00c37883780201a802402f5848006c080161b084a2080420304740032038c7800ca08008bf1df4fc801408fc001000014800c,
  0x8079b1002df0801e080074b0f495c8062938cf0002e08052bb0022a48032d7c3b0005406aa78007e08006ad00235480640802aeb001cbc80b41572840036080015b0100b0800e08007c3005fbc80780820a250000d48042080095f00a900838a080489b000a6c80b8146dfc00ea7d875800080801ec7156c888048080002908b6b880160813b1d0029ac8018388c5c00840498cc003c1a21c4009896ea94011a6e2d1801200805a770078f880dc0801529001dd080b608010730e3b4c800a032c10001a050ec4000a94f368002c31d1b0000a080017f00dcbc806008012c10223bc805a68fad80026087a6ab000184827c080a09900cd9c8148081574f000354809e019c580046265e6c002c25712c005e0d61e80048061d28008a09bd67500000c803c04e954006e02e280003c08e658023a0800347049f1c818ca30c3400be,
  0x39a08001808010f1003eb880780d13e80008080010d0970e8801ed44b3c00060d7e90000408014cb00d518800603e2d40042081136500040880380adb88022801aaf80336088f0b70000c4803a12ead800381920280034076d4000080851f110000b0804c0800959003a08800608008f51415f4800cd34d6c000c08013c313325480423ce4480050081dfd700020880a004a3580134069ad001aa35144c005e08007c3008880803e01c534000a08002b32602508008080015129cda0800a082affb0000cc809008003b995391c80a20801c2d001e488026080021d174a24803402cc940092080022d010e50849208142b500017c800408185b700135c800e08000a70c354880d634193400380429ac002a0800b8d00840880160ef3f4000c0210cc00901e3ec40132080116f0050d0805a0809f9500522c818e025cc000100959a00048,
  0x801d4b011520808a080009d16443c805401eccc00f641f6b80014296d500012561b6c004608000290928e0800c46e678004e82d25c00cc5a4df4001a0800f252a1060807c04597800b40804ce1026640836e080416b008674811208000598e1c4081bc080021d2b5888800e08020a1001b74800c080008902790480b414636c0022080004978ac38804202e9ec001a080377f001270805e0828045000204804e6a5498006c0800a9f1849808026080e2d3005f7480d831d2cc00060805df1019bb8800c3cb02000580803079023730804a080204d0077e4805e08005fb015960803e1f52fc02be0818253000188833008010e700290880c008005090983c8805a0a2047b00001480b21672b0001e7f686c001e0801b2f13138880600834493000048805008525d7000038811419a2d000ca087ffc7000024800c08008693adb2c801e067f3800080a3ad9f000008803a059574001e,
  0x8008dd105084804406b3b4000a0819dc9001c2080080801d7d000d30808808001910b1540809c08000e95cf418808c082fd8300005080180801159095840807208051cb00052c8096081a1c500227080ca08008591fc05c8032096ad6d00002883e802df7800f808001671d36d880700816e83001d8880b40800b3f07ca1081c2080008308003730b52fd0066080909b00a9208062153e0c001608066890073b0804e080092303b22c8050196cfc001608168fd0007c8800608e9bc00600e2d640012514728005604c2140006033560003c08018430224f8801c080015b5628308020053530006c06a6e800fa08ba34003e080489700038880e4087308b000020805aa7a71c00100801349000ffc8036080214901b1e08008073a5003480800239012e8082020800f4d000f84805490ca5c005c2d7db4004808056150222ec800c080095f8ed57c80720c30700024035008001e2354e40076,
  0x808041002508802a0800a9301554c80060800a8b001668800c5e407000780800b9b021fc080080976100048080021d2571a080040800f0d0795a8801a19fa3c00701a9fac007a080e2c9000130807608001cd02c15481b802d4e4003a082b89d000b40812e0be36400600315ac000c0f060400480802a0100656c80700800b7b195c84806808021b509926c81c28e4ea80324080023b019180800a49f08c0020080a6490001b4804c2ad974000e080952d0005d880040800d7903bcd08006080040900e37c80380a468c00462b4c88000c080c70d000cf0804808005b308006f1004a4100360723240050080663b002824804608002f507b948803e08192010003ac80700800ddb071904818c0c84b401fe09754d100001880741b76d00238110d60002008017e10031a080400219600194a125380030023ed8003408000e50bd0f080300a7fd0001e0804b1f01647c800c,
  0x80101f0499b4800c19f084007e080fe05000a2880f40800c0b02eb9080260aed3400c41efb6400140df6dc0016080013900f9d8801e080019911664c80500800e1d003304804e5b46f001300800b1b0035d08116bc0c1400640807ea7000b7c803c0801a7b0026ac812250410001f80800f0b00103080a60802e3700c8dc810e3fcf78008608026270036d4801c2b71fc003808001df03a564800a3adb200042692ed4003c0800829009c3c803c0800c8988e48c802c0804fa900c514802e04e28800441a66f000649b22a800080804369011be880ca47099400560800e9523c24880360800dd351599c806a3d720801220229e404b40806631006c2481880803841004a8c805e080adf5009a20802008015110037a080a008000b501cf20802cab8ea8002e4bb3c4003e080112d0d07b080e87a5fe000320806a690167a4801208044f9022ef88016193eb40042,
  0x8018b3245c64834a08032b7007a808072a3e1b4000409d41c007e06e1a8005a080010700d92c804e081d38000c21a710000e0886e8500007c803408005fb36c66c80500803dab0047cc80dc0890a6900003c806808021c70063f4803a08002b30d97708020479570004601d49c00780b4024001a08085630056e0807608050fb0005c4831a571100000604f184004c0800a85001fbc8042ac9338000c08002e7117fc08056293f3c004008029a7000a2c8030968c6400140399040028135e34004e080017504ad608018080122b46ebd080120246e400a8c8fea40006080103f4fc65081203ab7500038027a40007eb54524006a081952b0000f08062080094db30d64801005eee4005605faa0001e08a77d9000064804e3c07780004080251900288080b408039b300256881e60d428c00240e535c01800807bd3000e04802c,
  0x834ed30000588012080ab0b00239c80840800dfd000fd4804c44988c00d20800ddb0276f08018080dc930007e080121369d400060802267002730802c0800623003d8880100800f17006af8800608000e52b739480a40886a4f0000ec800a3c4e30002a081089500021c809e180001113694080180800ab5002e3080d207cd54003a0ae1c800021781cc00282ad59c003c0565d4009c0804eb500627c80ce081eb510006f88684035330003a08000e90348b4804a0801e2f0008d8802402120000460816f37000294805011132c0046374178000e08001fd0f865c801c01f1c4001e080017f037908808a0802335005064801804713c009208a9d0f00005080b423e26800180801ead006758801208004b100b264805265d090003c1bed48001808157d30002b8800c0a0f50001808009053c4e0080420602340020080994900a78480587d9664027e082cf000be,
  0x802c5701e258800ed9acb40010080150500bc34801e01ce30000c088f9c500004880ba11acb400660800761002e688110080e1e500116880c00802e030394288076346cbc0006082513f000060805c04eef8000a01fe3c002a10c680000c084c66d0002b88014029bc0005a08167ef0001b4804602310000b023cc60052618e69400ba0843ced0000608014083969700008880a80802027017768801c080006538d8d08072082adf10002ac808a0810651000e288012293f4c002608012df002b288040086388001401e560001e02021c009c01f78c00be600330000256ec6c005e0e93d0002c08004c100933880340f20d000140cb7c8002a0800e17001564806a0d9fe0002cba16d8002a0800fa300183480280809dc3000b9480240800dbd003264806e08002c57c2a408438a8773001260802033000df4817a080015b06f910800c,
  0xef61000140802b690211e880180800ed52975f880282b4da80006080510b03399c8006bc4750004a0807af9001d6c800a77efc80050080521f000328805e08001cf08003ad00a8cd015218cba801840801b83003720831208f4b402400800b51004074802a04bd0800624f2ff4007894ea6c0012081ccdb001790801008003f516b8d0802408017b900c91880200805639005b58802405c6e00004080011906f1c880d4097562d00001080363d8ea4000602df980018080122b1d8108804608000a7071454801e02f88000360806c7701017c801e208cc800140492d000705fc370001218a4dc008a080139105872881c408411000be080020b01a3dc80d404f234036c0800e9540801c82e2082c5ff000290800a1d8974002cb660cc001c0ded14000ea17cb0001808060110053608016aeee44000e0800955004148803a713f34004e,
  0xaeb968001e3ade4c00b807557c0026080c3a700028080780802bcd03f43080340ec9b8003c0805b1902b4708014253978001e080325907a944806c05e2a4007601a6e8027201ccac03a008003b9080051100867d0008080201d001784800a0801237003fc0802008006d9014200806c121ad8003a99e934006ecb2dc8001608144730000b480180802e3900078c8036080452b000330800e080ae0500043c80120800d4f032410803c08061cd000668800c082fd590002c0804c0204480050d63cb800040800095677700802670e07c0004037ee4005a02692800720803995013c5c801e080109319ebb880c8081b875000178833008001a5518098808a086396d00005c82a0080a0f1002cfc81fe04eff80010022e48000c08028ed001920801a08012af001aec80340800b6f567b4c802a080025f1bf8d080300802a89000870806204693c001608086630088e080141c74880094,
  0x8e0a8005275c5ac00300800cf70fa104805007b7b4017201fe0000860801a05081c4c8790080bf7b00371480180801b9100417c800808002231cf784801e0800acf001948801e2785540006085cb330000d0800a080451104eedc800e08005990035e0800c0c9e38003008c8bb500009880304c2c28003a5e65cc0002080071f30fd9080580fa9e0000603498c003c0800c73071ab4801a10d6c80046074bbc000cd20aec00080740cc0040080028d090b1c8014afed7c000615ff40001c08002bd139398801e0514740006080194900804080d8080004908001c132217100180800251008e20809e05e294018608018070124e882ec08071150012c080188983b00024100007f1c90088294080160f007da081b80212f0001c0a0ab800482546580036080016100f6b480080806a3d00c58c8010080088302dcb4805a080016f06afc8801a7217fc0036,
  0x80112700fd5c80c20800925003bc8843c665d9002ea081e8bd000284801225b358000a08001671165a4801e081f5d900031880120800e210012fc8014367874003c556c340028080064d06741c802c616f7c00040812e8700360c800e080115910bb688088d0a53800368f124c0006a61eb000060800ec3161d3c801a080d2170007d08082080042700675c800208000e3080059301a8a9004e0d451c003008005b308006fb003efd002e3e95500012080094d01ac94800205162800f43731a00068062450004c1fbb8800d2030a1400180800139019ee480ec08178cd00031c810629cac001b2083d37f0003dc81080a024c0028042f6c00ea080092b034e4880c80808dd9003968811a0a9ffc003a0802605002d90802608322af0001548040034e9c00060263b8003c988aa00008080010727527080720fa3f4000a08004a90051a88002080668900040c8006,
  0x80011b0154b0801e08000e310d78480f63e4978000e0fd88c00782ca7c40004080082900689480c059e854000c080092501eaa480060801b9d00c930810a080189b08396c805e080002b0586e0803c5cd0a8000e08068bd00061c802a080b3f90001d88024440390003004b350017208001cf13b9b482a8274fc402641712cc00040944c40006091c8000180800b650ea030801a0800a750081ec8052080144d17b3c880500806b050017c8800c0804723001940802e3f97ec00121884c0007208d2c4003245464800c6320f14004808263ad0000ec8042084e49100003881180400680036080127300f02480140e7d94005208011ab44a03080320b6b6c001c1b4d040012080026900f2d08068062c2000229ea24c003e44296000280de5d0005c029488002a0e07bc003a0878eef000030818e1524440064,
  0x804177035144802e0227b8019e080120d009c0c81cac6357803d60b03dc00541b70bc00426752700074355138001c364ad000020804ac300268480300801b23000cc4803c8e5cf400d66ad6b801406ce368003c080047f00b5f0802e080051701b3e480480800aaba44e1c8062080076d3ee30080064a52ec003a02388000149546b8001e0847d610000c4804c1587240006080096b02b9c880ae067404002c1ce884005808001df08003b9018d450014080063d01dd448082192af800da08001b108001fd00a4d5048c25c21c002e1e63c00042084068b000084810808000ad15f3cc801a08005170beda8800408012bf0024f0804a0ee8bc00700805585000804802408002c500f12c80e626be98019e0a744c000608016330618a080160d0374002a04e96000bc080049d028268804e0800a3108b7cc803c0dbe5c001c080392f0005ac8006,
  0x528b401100a6714002e08430550002e88014081007900035080180800cb93deac0809c0805d800f0c5fa880070080763f0047b880b43823e0004837e690003804c7e000040810007002da8805c08089db007460803008008592a874080601a1100002a08019fd0184fc807c05ff940018080589700960c8084dade64006c08009770121bc804a5d8ed002da080065300840c80b60684d0027c0811d5300066883a20803d0d002774807608023d50009188056082ea3f0001b480040814c810008f4803c565cec000e0801f39008380800a08022f700f4bc804e080c88f0011d0800208167f90006c4802e3f33f00002080025108005bf00f17d0028db3bac0002b04fe8001608226b70002ac808a1dc4d8009c1fbea00020049ca0005e0800c2500162c804a0800fa7001690800c0800935014938819c035040000c08005d501bd08801408001af66d480804008024bb07fe008056,
  0x8007c30a5f608032470dd4007608002cf0078f081800801855008eb08242080024b0f4b3480c601b94000340804d1b000c78804408039410086b080581996e00002080016f6406cc800a0801169159f788026988ebc00820800869236238800c0801a5109d6208054033678006e09f6c4005410e3bc00240583dc026882b6e40110080346d001064803a1511e80012080085902e3bc800e03d538002418eec0000401b5b800260803b1b00152c8016d46c4000b00801727006520802808004fd00a83080060800b5700561c80180802af1008b2c802a180000559b800c0c208064490004e4806a0800ec30d108880d2087a0d700003c81020801885151e0080320b01ec0010120a1400a426f2ac0018080018d08001b704508d00160850c8004a08023c5005eac815024c274019830766c0204088af47000074802e5ed7f00012080043f0595d480060802f810873608066,
  0x589d48000c080217d01fb8080a808017f52372308150582e9000540895c0500003880a005c4d800f2177eec005a0800d1f009dd080360800d8d008b3c80100805c6f006d74801e6e0e38001e01caac00180bdbf4002c080230b0008548016b2c2a80030080642701aa488038082c039000058800a080c8d50008dc806002df3c00140c5a1c03880491ac00d80800d87020454805acd8318000e5ea3cc001e08017e92917c0801cd1a1380062b47ef401d42d7bc401c6080025902a870800208062d700025c8022080664d0099a8801e0804a5d02d60c80062a5a00003008001d308004c7012c610006072bc4000201bfd0005a0b818c001608023830208b0801a080017f016654801e346f40002864ad30007a14038400780802e7f0061e480460800071072d808066082d1ff00041480500807187000bec80de02a17801120801de1000fe482ca,
  0x80095f5fc0ac804204b5a0006e6048d4000a3fc0f0001e0802f4d00056480020800b3f3a06f0802a083b3150000d48010080341b06fd74804e08000590800377074fa1016a08011d7003b7480f0080156700d91c80463593a000960395940030172e54003618c408002a04aff400260800d1303161880060800493028e348060045794004c0800257006054803e15c118005833f1f8000e0800443014ef4804e080728f01214081380d15f0028008002230800373021c3100cc0832ea90006d880240800dd30236d080240cb598002a08012711b9804801a082068d000560807003ad4000bc7496a804007dda08004e080298f071e44802008001af0288948012080153d010bf8801e0800a97003124800401c38c002608015292f2658805208000a31421dc8038080120d0099ac8028081832500038480368bc57800120801a1102b0148006080175d009bb8801406b0b0002e08001a5080021d06d89d000e,
  0x548400020080927d0005008018080efc3000c108004080014b00b7788038b22448000a0800af100258c807801c08c001201f05000140378f8003c0802ba50161f08048080531d00400080120800c6108ac9481c809bc54001019a7240032080086901a6388144080478300124080de0800083239d1c814a08017b30969b080ae32632c000a0800295080049d00af8100600b6940004e033f9c00606404dc035007ca14000a08066d100fd508006080006708001e705da1500ae3fb4a8000271a2cc000a08003c72cceb0800e02c9cc0004075a74005650cf2000280fe0d0007e5bab2c00b41c046401aa45eef801746d0ef000026f4204002808008510f4e3c806201dff8004e08014bd012bec80120804a4501314880240aba70001e02cf5400060801d7d02e74880b84aaa98006803596800780805399000a48815a,
  0x8011a51cabb8803c08000952fbdc08036c8e154003462e2cc0036080565d000c0080420801d750f42b4801a3d9078001e16385c00540800565154d24803008aca570000ac801e0806c5f00026880584f378800680805a95007318832e0801f9106c654801e0800f07004050803e0800773011d1483a063bb8c01f81512fc005c0802ed3000544801c0946bff00000c80482641ec0030080085f00b3948032082751d000a408024081a43d000ff8803603a4ec0012080207d000a2880040807be900132080089a6f90004c0809ef9001d28800c080017f0122a080aa0a2a78300001480fa0802ce3000618800204c7440006116b58007e080319f01d6fc807c08000e508001b103b16d02dc081a23d0001a480980c52bb5000004811e080006b0f123081500803c290074108144c0cf48001a90c3d40024204784001e0801c33000af0803004ead0002a7c2964003022396c00660809829003e308058,
  0x8046b100729482a008002c50ba82c8198141104001e0b6c67900000880120804c57005dd4800a08004bd0bb35080180809d310040e080680800649003ad0800a08004d52e112480c869d18c000a01f36800480800c77024f18800c080043f01b510800c88e58800120800ceb036ef4801a08007e14f90408064094615900001880420800151cf3ccc8012cb6af00024080204d06e0888014067c600040af2720007e081e30d000d14807a080c49900055080400800455011cd0807e080933b00120c83d2082dcb50006f0818c0800e87082c98802c3a172000067bd00c0042084f73f00005080903e9c3000887c9f2001bc035ad8004ad3d78c00040800d2b0018b4800202a3f800b408a6fe7000020801208003e50056bc803ca6d2fc007808026c9058724801e0807dcb00a918801e51b384001208004cd019078803c08587bd000280801c080bef3000318802a08ad1b300003c8062080406d03a670803c,
  0x2cb07800c00b64e8020e0800071175194804a080154300135880060809b8d0056d4809a131808002029663800280b5e48002c5f0ab000ca08003f5d974fc80f8080fe5f00471481cc08377a100039c80b44efbf400d80807dad0157ec801a080d50b0076e8802a0c216d300000480420803dab000530802a08009ad0115948052080163d000af880202f8da80054d7ddf0002808000a3077220805416fbd800a808002330307c8806847a4180072080858700d054848a538c20002a04773c003c080011901511480420802897021870803e0800329017aac80520800137037bf08020080076d0d0a90802208003c7004a94804208aafe3000048804408003b3022120802e39480c008408000fb05f2bc801eb6f5800098581b3000580803235000d2080de081ad31000144801e0815ae10000a8803c0ad5b00014090dd80102080f56b002b0c8072021fe000b40a9a9c700000882e2,
  0x8001f700bfa080a4080642100060880ea081e20900007c8192080004f05c92081120b5a64004208002232c3538807408001334567308034bf5c08002a0801bd1000abc80061bc498000808032590168e8802208006df01ed1480e4080036d3f4e5482d80886aad00003481da080008b01cce8800c2dd310001e0622f400100800e5d2a91bc80c606a278001a080d2790006d4802e080062f00a1b8800e04ec4c0046464a90003003b9d000140818c97002458808830bbf8007e0803f3d00cbc4805021bdf4032e0213c000987e5db00096080d42f0001cc80121306c000041616e80012080042737b48c804e052ea80072080296f039f9c80c0080058f01f67481a4031df400504d0b6c009408000350800199ae1b85006c080149900d50c814a080390102f148800c0800a6f022e0080440a04d8001806fa58009008c5da9000038803606749c004603b2b00044,
  0x800e870e4ffc801808005e71a0e74801808039a10053dc805605300000820802a6d00d61480560807a5f000550816008083290001b080324ecb44001c08001c9080024101e0b5001208008ef07b87080242dfaf80014707720000a070c5c00a8072a8c001408001670401ec80a0170874016402c684041216b6d800cc080c2e30094b080260d5004000a073b300078c11dc0004e080092f03a3a4801e1d7108003c01d5b0002c323e780076054a140002090e01700003880187ecc6800780802063001528802408005db6856c081c822795000900805fa10009708018097160002208008bd03749480060425700002080468d0091b4805aa31a880016081dc3500051c8012080096b0083b8802a080a11100027c808c080d27f00043c80a008000fb011874801a0803e8701271880220fdaf40006225708000c1449c0003e05db840052,
  0x8488890000cc803c0801003001e24800808002c5078f14801e026a20005808e3b0007a08062db00d5ac8508081074700057c80980814cff00256c801602631000600810efb003450800e08007ed06ec5c806a02e0200002080015b08001fd0a7f45002809e55c0030080008b080009525d91d00c8663eb4002808005d500398480ce2acc5000300b3630001208001a300d304801608000e3012e4080242674f80048080daf5005f2880b60800d3f0307cc810c01acac002608045d900a2c8802235f75400140800a1f081dc48058080148d000b7c81523f92a8008814c3b800cc5a42f0000c080b7ef001c98800e0800ec33338148006055a5000040800f290187c88054da6340002a98e7ac00f8080f0a300027480543a12dc03b208231bf00009080fe41d43c00a86d70a400e473b82c00222d808800420815d9300011480380800f0b00ab1c803a080026b007a108012,
  0x5a7b08005a0a9e8c000a080364d0265b080240773b8005a080130d0a72d48024080004753bac4808cda67f406fc01d05c003c080059f04e2448006082a5ed000638804c0802c41001680800208021fb102254801c0810f5b000834800c080061f32b8cc80329a4288001c080051b18411080a2859cbc0026080021d080029500aa01002208003a1080065b00606d0062080016702b3d881380866f1d000068801c0800853012990803c08018f5005a1880ce01fe4c005a081c2770000988016080016708eb0c800c07ebdc004408bb5ef000014801c080268f00e994804205ee000060080092b408e4080860800125169d2c81ea03ace0007808000df0b2b9080124ebb44006008000b5080026902c85d00680abfbc029208001014b5988803e08010930018448024c9ebb4003405f6040050c405f400160800ab502e9e0802406d6380050080332f000b48808e080377f00369c805a01b918006208056ad0003ec8040,
  0x85f588002e1281cc002609b480004e0701d40054080f0cb0001948072081f9790009c880340800a490022b0802a080794b00062480c608000df018e70808a523d040428081aebd00095c8034080155f00294c802c02910401c205f9f80258080021d16f598800a0814d4100015c804208017b3000de0805ad29534000608010870088e080146a8358001e080977f006b44801e033f40001e08017cb004f9c803c08010c100512c80180801393130b9480100818445002634804e080658f001020802449ab68004408023a7007b1080c40a9e78003e0800b3f002b0c8066050480003a0800059080023b0a57bd00b60bb2e002ee0bac6d900000482ce0819c3d00241880304d2e18005c066ad00028024cc00252080ac150020f48080080026900cf74801c63d044000c095645d00000c8002559e28007808ac84700003880100805921000618804408027a7016ff0802a7aba840012,
  0x433aac001e080ed95003120802409b0b80024080236301aa908066080040901c014801a080024122caf08052080017500b964803c0ef5740120030ef40284c2cb4c05626376f800ea0800161080022d0bd4ed001e080017f023cb8801a02d8fc00120804021000740801808000fb026bf0803008009052972508016080a44d00dcd480382a79f400040800a214ba41c80020fd3a8006c3b11d00024082c68f000a1880040800b9b0b69a0801e080099b59e824800808007450c40048016271c98001a0809bf9000ca4804808006f1019e748054070474003a30e4d8001208013df00a17c803c08007511ca0ac815208008ad2dbd28819047b9f801bc08011a1041f10848e0801697080a64802e080010d43e618800e080614b000284807208006d905ce48800c08003597c8a60805826b770007a08082fd006ecc801c06cb64006608001bb092118801e080160f01bb04801a08008f5026b888018080122b0a5da88018,
  0x803335003cc0802a0800d3f065e2c8032080c3490008d880544ca9e00048292d9000ae062dd40078085458f00016c8046080349701ee2880380806e7b0007a88036088870f00013c805a0a9653d00000880401a2d88006e0803f6700135480c0026f0c003c0877e40022033cf00012039144002a0805c4d0003188008080386f03bfa8800c08016250956b08046080136926ab948032515ec001680800ab5124ed0814401b188038a01e8cc007e080944f0033688034080356501ff50808408071510182e8807217f2a4007802ae9400320801271000c7080340a1748006693b40c000c02997c004e08000a308000df0278e9000c0d2750001204b48c001402de6c006a08012370e4f30802c18ab58005805818800140801faf000820803a0802e370043ec80027c77980040badba800180810a0f00163880200870889000028809a08006a1ac15448054,
  0x8046c90049f084320803145036afc800a080280300fc78800c3045600030341a0001020dcf14000c080009508003a901a0650002032f20000a09bddbf00000c8006047040006c08005270140e8800c0800c0b0528f080c208a60400461bedc00026824cec0028143eec001a08286490004f0807c080be8d0015a8803e35d1c4009a080008308006d9026d490024080003d0800269042f01000e0801e2f0051ec80280800cb31dbddc801415470c005a0805ea501ad28806a0d8ad4001a08005ad0178908052080066500db848044080063d1f6db48040047ab400961e6408007232a4140114080139d00915c813e080429d026fd0803e0804fcf0004f480942f5434033c0800fd35ec374800e8ffa380040080f4bd001cf8800e08030df00065c8006081aaf7000a308036591704003c080207700182c802a080028d006cb880c4030cf0004a022e64001e99f920000425eee800cc,
  0xcaa0bc002801aa540032080125340ba00801608101ab00525c80148c402c001617e980005a08002770190d480240801a4d0d4f948018080496d0009fc80123d0bf000501f5f1000460e733c00420800655097080802aaa526c00780800779172104808a180888000c0d2870001e9baf3c002a08040b1002280801201980c001e04f1a0008c18c068034802618801da020204001208067df0171e0800a0800ad900726c80240801387012474802408112c00560801a89006d108046082ef57000924800c080378d003564802408008e100561c802a080689f000e10801e01cd040012036c30002a0800047035a848086dbef5000120800e2f01caa4804208009e300ddc8802e08008dd00816c804236f76800480906a8005a0801091009594806208005d1620d40801220378c000408256190000fc808a2956800110401b6002b8,
  0x30b56c00fa08009e304104080a40801e1300612880180f6f58003414ec20005a0644f40056029680000c0805da90080188006080122b1c73cc804801ce94001c0800f4700249c804a01b50000660800e0900bbdc809a080002b181b00801803c6f0006c23b60802d20801c3d03082481cc1acd2402a8c9c4840052029d18001202205c000c09cd9ef00000c80060800287560b80804808039a7003450801a080010108001c10e17fd000c0815a5b0000dc808a090d70000a3ae9fc007e08000c508000e91129810012084d335000054810a08001fd2287e88036209f4400a23b99c800b4080015101b0108078027140000608002e300e54c8028087ba5100003c804467fff4003c08e3d2500005c803408081b300f7bc8002116c6800703761b8026602ffec0348080cc9b00499c8084080007f080029303910d01620814ffb00011081f2080071f4ea45c80640944dab00000c8008,
  0x803e23001f1880120f31640034085f3e700003c801e03f66000440805a0d00cfc880180a4dc250000088010cae6d800180d1928001285baec002a0802ac50007e0805a0800abd749a0c8008082644d0002bc805e087f72100006080180800509008af080a409db46300000880420801efd001d5c80060822829000088800a06c2340054025c14002a08001b10651a8802c08010b102c3b0809a08002cf19abec802012f6ec0076080002b2e73d0800e249fec001c2ccc3402e8080716900024c85420823a65000b18800a08022f7001cd4804a0800871011200801c0800be1001728801ebab9dc00bc76a76400662992d800281946e8000608027b900455480b00c71c2b000004800408000d30129fc802002e7fc002a080041b060a70803410a41800083bbfe8001208002510076ac80840f6c14005a1168d800be993e1c004e08000170a0c8081d43185b80092,
  0x7f5cc000e08082b5005e1880720800c833332fc807e08001af08002bd014639002e03252c008a55b468008c08073bd00b4b080460edaa4004408176b30000dc80120801d0915e2e88088023418005a56c79c004408019b5003b4480ac08005517c06a480b4721e54001403fddc008208003f10056a081680801615039330804a08000b50800223189395003c52bf44002408023c500159480060800083067bb08018391b80005808017f308e2308318080007108001b11ee5e101520fad14008a17441800580801d69012cd8800e08003f1046864812008053fb0021d4816008003e501c0a480025db8480022022aac000c080018547e53c8036ae9a50001a01e1cc008e7ffb0000a284f18c00bc058a24001008031910009fc8002080010f0399e0803008013d500e4408006c1dc74001e0802e570004e8802e155ff402a20800d217f75b8851418ff9001020800e4b001e9c8062,
  0x259e04004c0daa540032a9f2100132080157d00e45c82923799f800e08b59b8005808001cd08002b3014b69008ab944440054081e31d00018c801a11eeb8004008002ef958818801a0806bbf001f3c80040803fdd004a048030080015108001f701557d000e5930500010080003d4998f08026080102b002414808402150c000c080136d007b44804c02db4c008c43a2ac028202bd90003006d6100078087bda500004080520800cbb048954801e080033dc26820801e080022d0ec1e4803c119004001e080006d05e0b08012197dfc003608014d5039960803008003ad069f0080780933f0000e0800c771fd4c480305d157c006a0800c9101944082840800551003218801e0c3919f0000048010080118d026274803e08018a7011260806408399dd0004388036080518f000f9c807e2e59f000c008024d700729080601000419004410805416bc18012c0800db7001f5081985c54400036,
  0x80169f008c04807e05a6d8011c0801aff06a7e0802821ef70003c086d78d0000d880aa3efb7c00d0080204706d07481940665cc0060082e59b00008c812408028310009fc80060a42c8002c080118d0022d0802e0800d4f00228c80488f0214005a080065300267080a408001af0389d880040807b4f0124e080140803373071f688018080003b3969b88316080107301e3e4822408007b5036ed4800c3aa21c001c08020c30033cc8020ac5e14001614bf98004e08003fb00ec6483d4080044f0321948016080020904a778803c0800ddb014c70802c102718003651f244002408009d9568a2c806a0800b115881508008027d40001608001cd256e0c80420816d17000ff0800c0b2b48001e080e8eb0018e4801a06d018000a1168d40048080098907290c80621ee9e001cc0800e8764fa8880a40ca0c000b40804031001c888010080015104b768807e09223f300002480500437540018,
  0x308780003c0800b1b24c56880480cde38001c0806ef90006c0802c081ad4f0003f880820800d69073d64810a631d50016006c750024c21b41800780811435002868800c080078b0c07b080300273f0001808044a5004fe080200803229001160809640321400940b06dc02e2080187701402880182bfa8800e6084bb990000348012080038b00513880340800b1504230080082bda50004c080061f0180788024106a70004417ce58003406a260002612b8cc003005ac1c0012028d90000c08079c900be28817a084608b00028c82ca08002e300a430805a0804c79007a24802a0800191080028302a02900420800e87019f648018080083f0735f48040150f9c0024080e0e300702c804208010390dc758800c080c42d000990802a08b19400c2d05a1800f02920d8011a08381b500008c8072080040900a54080be067cec003cb9255400ae2eb51000ae,
  0x80d01300030881f842176800b20800ed50ca74c80fe13623802d462e0e0006e08027b3002df4804010a63401640ac334000c0801d89006ff48078ccf1dc003421948c00060805723000840805445eb98000c36d500004e0896bed00002480022a9920002e9840cc0018100090700303c806222f7b0004830898000e432f97802380800f59519528842e08044290046dc800c337ae4001003114c000e0800cf10095188084096f12100001080120840f990000ac800aa5c4c80020081bda90002488024080063d0f4b50801c0a4e08001e08061f101c4c4811a04936800900803b23003ac880309c7d5800140805eb70054808094080338302dca881f846ced8012c08dcf00038045560000c08003d70056d8801e19286c002e01aeb0001a23a28400060804d000eab408cc0012974c68009c,
  0xb7bdc008a0800cb39180c0818801c5b000a6936bac00aa08863f50000708162428dd400784d3e1c001e08041cb0009a0800a8319fc007e080003d039e70803808019970050208024080097100cd7880c665a6ac01003f5c04001e085bc73000090807e19b75c001e0804a2300c828803cd30c20006c08340330001f8806e310dfc03b82eff2c0054080021d009c9c802c0813a170031fc8010080038b00825c803613fad000200808aa30007d0802211b4f400180575640122080006b02c2788286388a1c01a00806fd301007c80040a73c400260801ab900dcb8801e0803e0904d00c8042025b280010080011b32b6988012080298f000c5480062c56f80024080386f0045c0801a0802f830014b4804e03c3b000540800557092f48802ebcfd0c003608023c9001b00801e09bebc003808001f700783480540c4ad400c4023f3400e6,
  0x9f0d2300000c805406585c008c049d6c02c208021d711971880260f0ebc004e080078d010450806408000e9010158803c02fdf00032081eafd00008c8030080093501bf7c8004080e455002304801408d341500002c802e103a4000183d00b0002692c9440372203060008a080694f00de1c801625aca0001408003fd13ea88800a080116f0020ac80fc101ba40030080364d002d0c800808010e70012ac803608001f7080025f0220710028183240006e06abac020408005570054ec806408001e70563c480c00233c40030024d74000e27f7d800a8080380b01e6c8809408006fb00d020804e231b4c005002e654005abe11b0008208011c304b81c804208004090288a8808c464d1000760802a0100c62480a20c43e000440805053000358800c080e6e90005c081182a9b7000247ee89801e20803d7904b7c4800a08000bf4f3a708020028f7000ee,
  0x802479004bf48022080020bb08f50801408000fb03ec98800c01d650001c08004eb1269d880060802afb0a05fc800808030d700e08c8046080006b05e170804815f8a00096080085908bf14805a080265900108080540811c3f0007c880020a2a6c03460800089080012504b9a9004205ae94006808000b308001e71d722d0016080071f5ae9e8803603d8e400120880c3300010880440800949140e10807c0fcd080032083ab5f0003f4824a020940005c114fc800840713000064094cfe100001882420801079018cc48012080029300e150800a0801ab900a44c80120802bf3004e18802c03a1000010028620000c0bdd08001201b99c001444d3d4009008855310000ec802a08007f706afe8805e064ecc001e084a261000150801e90b16c007808043a90477b480b055b47c01660805c6f013f08803e0805fd5008dd48358080028308008530059c5002006e2040058080036d066d8c801408018370051a4807c,
  0x1c307400180829b090000e4806261a08000180c7af000221e9084000208008e901e6b8801c0819481000150801a0808e910006448006080253d02b070804025263002a80802f570407c0831e0d775c001203ade00016089660d00008480420800101080064902331100140808c27003ab880460a218c00c8080c7310052dc81540807e7100303c810a0802fdb00c7f080105f4ab000481b9c00001a21cc340072080d34b004ac8801c080009d9d50308036087396300006c800e020f7800160808df7000384804a080004908000a314a45900a8080246706de88802a216824001c080019128287c800c04784400123fe19000aa0468140076080179f002490816806fcc002b4645548003008086210011a8806c0df2e001fe060c64000402a624003e080073700b3e080ba0cd8ac01561b5b00003a080222100083480a8d3baa40038080a8a900388c803c,
  0x4c3f6000a012e3a000de06510c01c4080007f076fdc802809b710900000c8044a756dc002a08103cd004bd0803603358400c0080005308002870a3fad005e08033d30115388086025204023201d9e8005414be30003608842a50000548038195bbc001e1b9f38001208a16d10000ac803c080474b000fac807001e9cc004e0801021077e80809c08018d10073088084185c40037867d430000e03629c0048085419f00034c800a080002f054450801a100002b749d5c8018080972b000314805a0f6a48013c0c990000081418f0002a0800d85031c7c803023465c0096334ed0002410166800720800f6707d9148070080a387004ac480c20b3980013296d444016c0800c7329097c801e01f4b8003808019cf020e18805208a510f00006c8056024688002208059ff00ef6480f21137a000220c027c0036080011b01d490807e,
  0x81d633001b5880120803307019b74800a075cc0003e082129500123480340311ac007e0257a0023c0800107026368808a0bf8ac000c02fcec001808024f700409480b4087a06b00004c806a0ddc7001740800ad9189bb88120080143b001d888138080491901c8488014080fe4d002950801e194b04000609f2be100000880164964ac00b6c46130006601cc7c001007623c0002080076d004dc0801c0317b8005008000a7028e38801c083861d00009080180800f67578b808038081e8d50008f080703a84500170081605b0004308204d9ec0801aa4a45d4012a021ae00228080021d30f93080720801ad50015848008060adc00240236bc001608003710272b88050080018d01029880760303b4000e080294700074080de0becc400464c2348001401a1b00004d374780096080595d00e61c800c08197b100021c800cac89cc0026,
  0x13359400d6081a5af00049880d802d078000e31a6fc004208024fb00674880580800ac115b838800e0817a1f000e84809603a3d00052080d9f100135c802c080b79500031c81260805dc100a2c881ba9fbb74039e01c7780016233de40008b79184000a080009508d2e88012080d2c7008634801a03d490005a0801e9506dcdc80180801475339b84812608014990158c0802e08002870b7dbc80b6086f9e500002880dc08004bd025bc080ea6fc4ec00240a295400026daa20003005a8c00022037df400380800281a1cfd4801e25f670007008019b5000cf080780803aeb01650082b41c6b9801000820e85000078805008004930219f8800440f9b000a406518800340d0d40000e023194000a08000c108000d3025f51405408004a90aa7d8814408030ef045660804221d59c0002094b88001e08089f5000fdc80480801583022d14803a080051500bec88050,
  0x1b4860003c0832f59000168800e08004cf080085f0034dd0114080109d00170c83d20800dfd0293c0820408653e3000248802237bb6400960800517040ae880060d3ac40006080004708001a329d331002a080df3d0011ac801a08000e303f808801e1d113c00040a49940050080065b002be480a6240a980024080042d006f30801e080011501214480260b6cc8001004f6f800720800f5b0222b480b608018b3219728807e9e17f40016080a75900261080200811f05000430805e083664900078c800e07527800840428f0001c1932d8000808005d500980880840800265024b608034080b4c1000948807e080173300756c80c00800fe90d763480600800ddb005484803e0800233522880804e0800edb0076f480be1113a804500800f25006828811a2ed0dc002c0800b110015bc80cc08010bb002204801c0816e5b000834800e0804c2d0004d080600802203002e90801608002510a4dfc8092080227305464080ca804b340014,
  0x1a12d000720464940024d26fe4000e0800be9049528800c08045c702aad080040800fb53111a8801e0800cbb00132c8140334184000a0809d9f0003d88006b24f9400080800cf1003db4806608013810077b0810e7eb83c003610095800fa01d424003c56607c0062644018002801d7a800260800b510076ac80820803f0d0334c8800c06a74000a208018e52453f481fa080006d04193880760854d610003248092726158001008000df08003f502c2690084c94fb000140800443019f18804e3a76a400280264e4012e08004cd075220814807c290040824ccc00056087101700016c80060c9758003668bfac00160609f00008520a600024080089b647e88801cbee5a000b618ad9c000a1411e000ce8d43ac001c08250d9000804804a08016bd0059f880ba04db7c0222125e40000408005293fc768800c,
  0x80ddab0001c081060801475029acc806c0ca89c00cc0806d25004494817a0804a8700069081d4080b2bd0058c881e0043ed8007a0801ec118577c801c0801b9d005784803c0808d23000f9c8020a2c1dc002a080099b73c75080120806475017264801e08008ef03845080340800c0b0a033880620800821080094d001c0d002808007db05256c802620b11800180800d2b002df8805a080263b00124c804ea38838002a01cc0c004e086f7af000118800442bf10001e040b54001a3f9260001e080008b01ee248052080060d00d440802a08005ab017a9c807e080327b001770802608099fb00047c80720800685043dc0809c08006b9084ce8800602f2ac0018035ef401741d73c400a00e013c00260c0098004819656800180463b8003619691c00900835f2d00023c82e00800bcb063e0480660800259044e8080f8080c7ff000130816808045a30061c080c408fb680036093899100000c807e,
  0x8001b1190d4c80740800a310415f480120805e1b0014b08006081c6db00028c800a0800e1d099090802a0801a5102763c80b4084bf85000294832c05acec004e614cc0004e0800107080029307e1fd001608000b508005c9026599002a1565640012080026948be80802a04f0a4001a08011f50d6d7880040b76f00020c5741000460692c4002408003e500b0f4818e204bc0007e07ddf400301559ec0078080037101c66c811e08128e3000eb883fe080263500607c82e203d228002288c56c000c07f02c00800801693028d6c800a0800a6f01eb88801e0c0a8c000c08000710294848060080f863003ad480020801d0900d7b080308ad270001c14959800c82421f80006081eb0b00173c8024080029567429c80901c3544000a0806139018fc080180800653742f508132b482ec002608030cb0006208070080024b0d3f80802c273358001003e928007e84d8fc0026,
  0x8006f7469e8082621798740144080064d1d6124818608060df001458800c58a610004e0800b57001e0c801a8183c0003a075ec4003e2a6d300040080034719599080605333d0038a0800fa10fb1e4803c03d7ac003253d220000c0802dd30097d8802a08053b900037c801208003fd004f308012082027b0001cc80640800f530030fc80329e8f4000721e69ac00a603aa70003e0816b830000bc800c04636c005a21c598006c08037490006508114088d51b0000f8803c080cfcd00011081269ffae4002e081c883000198808c073cf000c43e03b800060801c4500300c804e20aba0003e502abc001656b9c8002405a210000e088662700005c80b408088190071cc800a080a291000378804e5edbd4005408406c90003e480423d4730049a02475400280cf384000e080043f9d90d0801608039b3004c14804a086eae3000070800a,
  0x80af9f00357c80720800f47037248800e46d044001e215060008e08062ad0021b4806201c4000024d907a8000a08042dd0451a480a2052260001808039010018f08062080a82b0004b4800c366994001e08009a34c6478801e2f5a2c005408096fd008144802804fcbc0002080015d080017500cb210046080472f000654802683c79800062b08ec000a08005cf0334f8804a050d7c0084080083300466480580845a6300005484c4bff77400d2043d3000460814cf50002c4800208009ef016c60802aa37c24007e0806c2900025082460812c2f000ba4800c024314001612b3400006080004345dddc804e0823101000678800c0672000050080001d103a60800407da48008a0433ec000217a640006a080061f013d1c80180804531009e6480186a3b24000cc9f1bc00187fd1fc000803900400489fd55c0060080043f06034c8072,
  0xef45400060800fd10016e0807827fb10000208002ef094084803a08000df00fd3880420811f8d000234802408eecc0032d02f280054080116309d720801208002a1080035f008c4500d0080047f00909c84a08b8d340012a22168002a03cff4001e06dc7800540335800040080052f008400801208008510025bc807208019a30e7f788018080006508000ad039019002c08018c103e0b0802e080775f00045c807a11242002d03bb280008a0209e40034150054000c906e640024080c8e7003c9c801808028c1043d0481200887c9500003c80ae0218e8000e0806dcd00f38c809a080e933000b58805c70c9f000582c39a000300801ba70021c0802692843c0048080004707966c808a080080f00719081ae080123701641c81560805453002d78802c0801ef70a8fb0800668941c009a0801565004410801208003a101d07c801a04386800dc08068ed0004208054080088302bc6883ae,
  0x8022910484148042080047f0167d0801a07079c01360801aab0098d0812e08009ef056f9c808a049700000a86f5ec000208079a300e55880a6b797a4002c128e04001e080037300b66880100959f610000188084080074f091e60801e482e5c004a0f013000dc080076100607880380800e5d3bc6a88264080019103ed208136080a5cb000c0c80b408007bb0039b481560958200038080001f0b50908058082b30300018080320800463c3581c8042072868000a69dd4c004a6d945000784bf2000070d6b5a0001e5da3a400620815af3002de080dc2c77c8000c3916b0000e0c77e40030080348100eabc815c031e5c00340801a690045e4857e03f3e80018282de80016080135d005c7c8042080044f1972388044bcd61000100800611059c1080240804445019398804a4bb96c000a611040006e1e7334001008027b90938dc800c,
  0x800233080042d0067850040082223700126c800808003b365c45c803a378e5800080df108002e023d3c00560779c00058080e3c90017d080242c8e4800a407fa00002479586800960800fb5009eec80420800c7300c508800a0803463004f74808c0803d7300116c801202cf6801ae313e240126080066506cf30801a08016750f895c8024615754000608008f9001ec880466679d4008a04f968006e0806dc1018004800c08b13fd00006480304eb3ec002a080010d080013725c24100160805e0d00162c8030079dc400c218f910006043e3b000126634ac011a08017f501fb08847808010030087188062082d917000574803a080026b014370800c09e4c8d0000188008080c8ef0001b8805816ecd8000e019c3c004c08263a100006c8006b7ead8001e0801639003a14806825d594003c080cbb900250c805408020650052ac8016080457700c6008018019830001e,
  0x805dc70035a08006080474b00b85c80240800b23001adc807201e3d8003e08007b580762c805a0800481034508801801b4a8007e695e2401720b5c9800cc08000350800089066331018c080082322e8b880260800a570d1fd4800cd1e78c000a080058f387fc0800c0806b95000a6880320801609003adc80840808d850002b48054080608501c15480d208003d700403080480800043080010f19f5a10046257c04006c39fb7c003c279f540006080183700163880140368b000544d3908002e0cafec00964c1460006e080e94b0018bc82860232f801d008127fd00018882b8093d095000028807608005d5016f14800c3f21cc001421aa0c00160806809014430804862634000360801ab901491c800e080b27b0011488006080161508afa480240417ec007c42f954003c080020b1bb8ec8036080015b416c28802a08000ad0517a4801865712c00183ccec4001208003a100cd5080aa,
  0x2a8e800200800269263e18800a2581d400b008021a10009ec8058080305900e55c802a99ae30005a7273740368080082915256c817e475230010a08006f750fdac808208005d5016968800205f8b4007e080058f00998880040815edd002070801408026690007e8802408025270946408130053ee0006c08011d7000d988086637b5c000a080011508001e700dc990062595364010208920210000a08048080002b61f510803408092c30099d880743442c0000a080017f09e28c80681989d400720208e800400802e1903e688801e08806e1000054801e080028d13b90080601efcc0006e042724005a08002dd02d0108318080009d03278081802e31800210081c0190010a080100800641097bc08018a503f0004808005ab00738080140800d030012c8805e08022850007d480420801b9d01045880780803091053a7880181294f80018021378003008008e10076988036080004f057414804e,
  0xc97d4004a08028d90016b882862dff3c0156080a5d90001b080de39bc0400aa3f65200036080013d5184bc80660e0b2800120808fe1001804802a74d01001d8080013d93498081020806e93000ce4803e080018d021e0080ba08000e9080011901574d000c10570c005e0800e71001128802c69b7a000240216e80094080051b03ba30801a080004904b0c4800408aef4002a082df13000720800e0803d75003974805e08029ed02ac18808a01abbc003e8ff398004e36eaac022608001e70447f080620800191018154815a42f228027034de98001a080b3ed0001e4801808006c500446c80602d9b54003a08c16f300006082180800709b838b080100e967000aa4e34ac004008002ab0a160480849ca0a400182440ec002c08554ad00025480640802ccf015d4481c40e84cc0030083acab000074800c0800277007364803002e91c002e034ea80030,
  0x803805061b54801438a674011a2c7980003008000ef08002c50301a100960802d7100838c8058097b6c006238ae80001808002650e67108012097a2c002a0800e9b0253d8802a05e8d4001208003373b76e081f00800fe900108081ee0296a40016081b4f70000a880540b5dd00002080cbc3000514800a086e95d00007880322a592c0004449dfc00081455740028082750f0006fc806608005954b92a0808c081fc1f0004b8830609a1d400f604f69000180c42a0005e04587c00a8073bcc00540800e5700f2048006080b9cb000960804408002ef014008800a08007571dabf4802c06e3540046080f5fb0013208002977a94002208043c7021b288014080050355b8f08010046a1000602c367002060b50e4007c2afe940026029e00012a081941b00093c801e0801e1302f790803c08ae61100001880200800c9d0097b88028080012509e0e88096,
  0x291438006c01dd0000260802a73006d4c810c01fb8400aa0e5918005208018eb061c74813a08043f9001430806408024df003b58803808005f3004808801e100002568d5e48004171384000e08001a3023e48807c8686e000600800b15035a60813808003df0cfb70821e08002a1095eb480dc08075a1002d0c81b637c1700050023e10007008016d30092108002b8ddac0030080093500415c8024081d5ff00023c801e2856f80010080056500a878810e080b051000fe480180800d81005184813803a41c000e09ed37f000010800a2069dc0086081f1a70002f080400803cdd049cb0814c0f9a28008a031ea40226082b15300037880b00808b070025b8820802c9b800060810d1100183c800e13ca80004c0800c83002268805a080092307eb4c81bc03b2bc002008018c10321a480040f147c00181ed4f400f008362ff00018c8048080da71006fcc807a08001c900bba08082,
  0x80002f080028d06e1b9001244f4740028080084102a444807a175b10001208000591e5d64807c08005bf08005d1005b15017c0803497000914826a0de78800160809d970006b4802008212f90000c48046b353500080082090004270a6e400645b59240042080013321b160805408006cd0023588050080a45900a7d8810808071e10151d8807e0800b57013964814a0e27a801380800469011d288066080022300fa6c801c02718c00080803e33002d2c8010086416f000024805420904c0018a1081400a2b575c8003618f74400180800f6b295c44807e0214e000383aa3f001da43a80401ec0833eab0002bc80ac092bb1300000c80020814b85000dd8800408011c5014f40804224c7a40036285630005a0805f3b010dac80200802e1900977c8012332608004c0800d4f52b42080720800c6d0013448002080011b08003b903261900ac08000fb080010104e3610024c468d800480803db50499f88018,
  0x81e9c7000f9c800208010e70024e081723cc6fc00200807c8b001394803c0c26ec000c0801ab10b88ac807c080397d05f034801409070c00362176a000240624b800b8909528023a6667d400f208011393b575080d0278af000320818f9d001d148052058de80042080144520583c80d4082208100013c80940800e8726a3cc800ebdca4800c633103401860800af310e160804e0931f33000014800a080219507aa30801476dab8009a080015b03c39c80bc7c4bf402383a8234003009d59c003ed94bd00018080135d02a0e0804608023ad03b6948204081d6bf000744802c08001f30763dc802208027e301161080060804ce1000a448006cdd0e8006e08004e1cc7dec80280805615000b7c83240fce64004a08001bb0102d08016080011508001850b511d00260800f2900c4a880fa0802e0d01e02480140805ddd00335c801e08023f9124880803602f53c0048049a740006,
  0x1c524c04147c9884002408817c00420800011080007f9fe2510036080076d00ebd480088f5f1c00604d281400180800b9b005aac801e0800dbd2eff28803c080021d080042700be3100a8080001f08003350ecc21023808007db080b5081800232b0003e055d2c001c080f4a9000504801e08001fd44d840803807ab10002a080e5a30002bc80540810b8b0016dc804c08000719bcea4806e02fc60000a0800b6594de148012080d62d000a68801a0ae6d4007801e224002e08000e508001b701add900122c8a640068080235300136c807804d4d400a2080245f01250080300800d033d7e60802a08012b300102480600801697000ab4804e0922ef300001081062838cc021222e340000a08005992a993c80661d5c2000b011e780002890b250002c08042c5000728801c0d4b20001e083fa450001a4805a1b945000900c2c7000ce08004a901924482bc05616c003e080020b0d9400802e,
  0x805a0d0013088006084c9e50003fc800e0722c00012a0bd94002a7a79c8000a0eccc4000601c45800360a7a17100000c80a8080072761eec480e6083121f000760801208020c300eaec80ae0800d690a61e083f0035e40000c10df78004c082eb6d0000f0802c080276b029768801e08015bb00b2c4804208e3a0100002881bc0802849000880808aad1df400640823e2d000264803e0800de700b318800a0800b990051b48014080059f04a854802e080f779001770801e0807b71001dc480440800061d83214800a040de800600801bf708cad880e00808939000f38814a025fdc00163c0bb8004e0800e093a650c8054741d2c007e0800061080008bd39249001e081e8170019a4803c080483d0007748218080884300be0c80be0801fbb00667880aad5934400c4080019100a9ec803c08020a1000bf4802c0815e350000ec80060650e0000c080485900f098803c080033b0c9650800a0818e6f00011480a834d0dc0054,
  0x414ac0038a0840e910000dc811a3db218003a027eac003c08000ad0218f480185804340008080d0cd0007c4803c077ee40042080006d08005ad0290b1006401a868005430a320002a08021e50268148036b09a60004849f890001e080141b09f0248008082c6a70009a480460800a3106dea8803c08011633d434080182ded900038080047f1d5c608066080038f15bddc80b4488e9c006c0d4a14005408616b700010c826208096fd0026888060a2df6800fc093f30001e0800a21068a248008127934004c35220c0042080004f158bc88054023ee0001a080332b00067c805838ee6c006e0810d270000e0817e080047f0140dc837a048850000c0800dab03a438800a08004931b654c80141226d4001c0809cbf004434800805a6940036080009508001990180e9000c0abfd0003c080206900ecd88268030a98014c080309100151080fa0802cb3003a14802a,
  0x2609c00480964fc001e080007f086d9880d09f12180032080d2170033ec801c08000e5d913f4801251b598003803de58001009355800083d3ef8002a0802755036164802a082605d00034080702497e0003208165430005fc8018082714f0006d480100800fef020cf4808c080191b002f8c807ca4fd84007a08003c7080046300cd79002808020e700949881920b4f9c03301a94e4010e0881f350000a8819208003f100a35c800e08001f7035dc8805a08070cf00a994804e020888001e0800d2b10235c80126783880018ac5ba800601058380078080afab00a7f8801608009f5010efc80989ec7a40006499d00001e080074529354c8052482be00032bc4e74003401ceb4000e0800edb001d08800c08006f7028460803a43bc840036080177700aec0807808000652d2910803c0807f7900e298807a08006830046e480a80812a51000cd480520800bfb0037b08398,
  0x80160f004d58800e080631700236c809409fc6c00200d853c01cc04a7fc0008080089b0af0948016080026901a790801808011ab12b160806e08002832d622c80d61de57800740994f5700001080c01775f0005e08002a515a6a48128080024b009cf48280080a6ff002ea480b6080074b0d08c8804cdbe3a0004a0bbff410000048028081ed8d00086480620808995011af8802a082473d000b84803a080137b000c30811008002330a33d0811e080115f018e94802c0800ce500b18c803408123190043d4807e08072a3000618800811832800beacddcc000608006797dd30080780a55d000080811e5d000200807e2159d4002208063e901bb4080380a42f0001008a2a7500009080080800dcd00d82080529f3654001408011d1002a64807e08025010534f8800aa47dec003c030bc401920800b3f00424880f808010a30589a8819c080004f0b8c80811a12b4cc0338080240b034b1480426c7f480012,
  0x2a920000a0801d21000ccc8074080062f0339dc8018080035b1186ac80306edbfc00283807b4000208000c701a800800a08000830ff7a480121408f80026080096b00418c801c028f74002408767fb0000248032080510700171880181b6f68000408aff67000060801e3710ac00080800af1054efc800a080024bb0d600800e9dadec0006080018d185c688018080be800360c46069000004807205972800d8083f9830001d8813c080049300cab0809c0244c8015e08001b700eefc800a08000c55739d8809e0813ea10008a4812c02d95c034e0c594800b80803f8b04c0088042080246b0afcd48006062ef8002c4b90e0000a08018c10058ec801a056ba800780827cbb0002a880580800a990085c88038080cb590027b88114080006108000b509ae2101480b7150002a080063d0d5d2c802a0801537005f5880140c6040002823dab00062080293f0136dc8016080af5d008b80806c,
  0x44592c001e080009506c510809808414a90000a0805408006f100215880180800281da6078818c08000350800283049671002e080001f162c548084081087d0013bc80380802cef02a07c800401d3f400600800493109b84803cd0ddcc0018080009d2e0d34801a0748b8009a08003f5006ce484e0080004306221480480801f91021054806640d088001a59a43400184cb77c0022080160900aa4080503019600082124704000e08020ef046180806008a4485000040804628a6ac00aa0800a7f00b9e0800a388aac00380800db7001c4c801208a13b900005880c437be1000060a7277d00000c800e08008051b0a888024080083f004640800409776c1000018801e0801d8706c92480200801cb70023b480b408266f300008c801c083a2b500024c8006b9ffd000ae0813373000324819a15e080001e0848dd300003480600806ffd0013e4804e0800dfd1e284887ae4bd92c003c0804e05002dfc800c0876cc000e,
  0x8004a900972c800212c04000580811bc90008708008051a0000067c62c4009a10000135487c08018080023902c610800608033ad00350480865bbc58004c0359a0005c0802b27015428817208001b102c93480cc0801b650beb3c845e080c0b5003d30803a08073e50004ec80504855e400e80815f790000e4804e04713000860514c400900e7a24000408026ef0099e4800c0ef5a4002431fd94004a09ca84b000008801e5a868c000608001eb00aa00802aa732540030080115f0098e4811a080d535003178801008009fd0c35b8801e0801e4f003954805408020c3000e7c80560800469104f388034080a89700690080720817f350003cc804203fd6803ce3de304013c0800ffd3212348012c03a20000c325de8001208004cd493854800e3e3bd80012080448f0016e4801c08011a704c6d4805a08a06c1000018800c080018d4023608080080e71f001ba080be01e444012c,
  0x80005302eab880fc084207f000090831e08002e301a43c80360703f80062a445e40058080010d2812d480980801aff0721fc800c08009d9012e2480120e7968001c01b7b00258022380001e04016400020638c0002e080015107f26c80c808000c13bb8f4804808edb40030080394d00041c80466aa23800b014ae180024080fad9001db0800c081d473000748804c08001fd03e8808032080052f0518d4805a08010790a6f48807e08013910efa44801c08019ab0198e4838608031030007e880785e41e80090114448003c08650290002208022080c9eb00521480080a06040036081e5b700076080100594c0004e03333c000e422d0800100800035099708800c775fb000720804177016f2c80aa190a3801e493e3d001ce0805a67000bf48014080acbd00152c802a0991e80082080059f37a54481be09b909700000880c00800139057d7880de080bdef0010ac801c,
  0xca1b150000048024080033b0d1344803437e96c0012081150001808004490507c080180837dbd0007508038029de000ee3067ec038a07aeb0002c7a93780048088553500015880100802c2f001518805c01e710000c080121d006b188006080268f04f2a4808283c4a8011c08013f31b0fb0801008001a5486930801219dd9c00860398c0002e08054190006e4803c337b6c002c0203d4046c080e983006a8c8006080031d080035b01a8b1002601e83c000c080164501985c801c081bf130001bc80140800eef062edc8016080014b00f3c0808cbeb60800760808bfd00c54c80387aa3f4002408007c3002cec803a0803b1b00a6508086083d1401f60800aab3b725880782f1a3800e611002c00044de80c006e08004fd003058804c082963b0000608006080177700210c800e08107e70004e8801e0bcc2c001e0800bcb0023c080d008000a72bdb2080bc0ed4b800a0,
  0x583b480006cd9d940044080074f04043c8132080026b043340814809253b1000030800c0820429000198801e08000c10621cc801e126960007e084a29700003c801208000df0aa880807ed20a7400242600ac001ea46a000014133378003c8742e0003a081ea3900033c800e08002c5009b30805acc71b40024be94bc00100331a4001a081c1d1001b80800a08004ff0a2ef4803c0858cc00b60800aed018f28821c08214ed0000b0811a0801a87000f34804c080d41500065480540974e3500000c800e0807aa10018408060080031d01c10081e60800833087eec832a01bee0001608000f118b52c802620cdf8003608022a30ae52c800a09543d3000018801e080035f00eebc80061e8ca0000e080258d02450c800a0814b49000bd0806c0800b9900cd08801208067cd002274806c0800685046ac48018082619d00009c83b4081a3570000b48026a852a80072080100f0471d4800c080737f006bb4803c,
  0x8003050adb14807408075b9000dc483887efe3402e4080266500271c800408002592ae64c802a0819e1d00009080086cc98000345b3f080008172c18006a080044f05cab480320828ca500013080be0801a6b10256481fe080c2ff00019880380205b8004221be84003408000e308000fb0369b5003e080025900628080100801e2f02ac608036085a7330000cc806208004193e42308010025c500018080016108007090125a1006008008dd0128a081da080f2ff000bdc806e80887000420800de508179c80ae02c350001e08017b3006db480520835b0001a080035f009fc48066080001f0a0f90c0123956d400b86bf3f400085de50400fa092058001425add000645c2698004408025730c6d40801e0bb24c000a08011390103b0803208bf39b000014800a08042b5014a78802004cd18004608086b7000b94805608009259bc780827008032ed00076082ee0e7e5400e20621000024,
  0x2e30000429aea0c010e15446000660410d40006080073771724880220802333005094800c1208ac00540816c430005ac811a080081502cd30808a080a27900e814803c080017b08002e700b3050042c6cfc0004a080183500344c8042ab55a800be08054e90013d481220800137016478803c204dd00240080085fa89fd081a8d0bc6001340bd338003a06bdb4002c0e9e8400180c987370000048034080db1700021c802001c324002a1ab840002402fdc800d608000a34fd0ac80360800bb909882080e044e960018c16ba2800040809aeb000180804e08011ef494f1c800c0baf0c002a0ce08800600a6248006608020ff00599480967500c00242080049309b12c8018080095f017f748054080e90b000cac8004080ac6300039c801208000df019848801e087a01b00012c8020088c4f700004c80580801e6d095cf4800ea04990000a080096ba6206c8018,
  0x8035c30005e8800e0801e8f003b2c802a01a588002206bc7c003206a9d0003c3d9d38002808004450ec598802c0800a630029f080060802417002dac80161047a8006e08003f500463c8012080e005001558828c01a4000746d7321c005a030940002a034204000a69b358001a0410b40004080e189000bc48018a6c35c006e0800e5d0021d080100806857012f30802608017cb00205480060800fa3014fd8800a08ad74002c0800ab506d0dc800a080296f0081a8803002785800aa01e014001c0949740014080a55b000a2480546c8e8401600803e2f04065c803008002510a9284808408000d3128b5c800603f9a8001e050334000808005292dbf0c80be055fe0006e08008bf67db3c813c0800cb300bd3c80ccb3b86c048e615428005806b958005a0800e1d0015e48032082dd030000708010023a30002c035978000c,
  0x22ccc000a034c38000c0804a23017d60803e08017bf10b94c8010048c24004e0801777009528805a08004a34ee994800c0801655008dcc80260815f6b000e50807c96580800422bc134003605f658005609202401380825367000d34808a08002c519f378814e08012df0036cc833e0804109002fe0801c20e8d8007a322f4c004c080077905ca548006080334106acb0801a02b5ac001e080068318e02080280802867000a508048080003508d000801208005cf00477c800c93b574007a882dd000c408009d9002058805a16281c000c37b2040110080d84d000964805e080125f099c6080aa0c230c00242dba1c009401e14400b0080139d0118c48004093b6401aa02b0e002f40801d230012a8824c082882b000120803e2ac554006c06142400120800b993c8f488004076aa000240aa028004aaeb2cc004c01e4740012,
  0x80078b01637081fc08002810e56c880c808029830195c880ae08003cb38869480060809ef50002808070080003d08000b30595e10012080c6cb00038480020812f4f00030880e8082a2630000d880bc02d3d000d8080127d00148080ac081b34f0009d8802a080715f004494805a083dead000060820016b4a00064080a83700d128809606c39c00149b755400240800eb704cc348052080078d001ff88050080cca700095880c051908800cc09174c700002082280a8bb0000a0804bf70012fc8048163ca40012082a451000168801808028210271688054b78a30000e08005d5009afc804c14a2040020080079f08b09c808222918802f0080013d08001f306f119025e08004810238dc80823d84f8000208000e91ecae480dc0c38340018084148b00054c800608000c5449b20802c0a8ba15000008800a021e34001808013bb21d9bc803c0875ec9000084809c05c0c400560330680102080078d0031648004042b4c0008,
  0x80032966f990808404d4d8006ea699b4029a49a03800a6065de400420800fad1055b880840800a6101a0a0810402949800e47adeb00018312aa001140800a93ad32488198080148d00857880400800815004428804e076df4002a080294701012880308285e8001e0d947c000c1bf5dc003e0fc218004e08018f500c2d4801c0801835023ab4802008015f700196c8010643fbc007801a7b40006083f45500019880f008011ef00a458804e08002cf00c3e480a808147050001a4832a0802d07000d9880080da3f80052086eaf700003c80540804d27007644801a0399b800ea12e25400b404499c006c0509cc02680801d89011d6c810e080b6390012788032080327b0009ac801e08000f1037d6881789db5b8003839fa58000c09d630000c41d988005809c82e700001880480a38480012029dfc007801f04400aa,
  0x80011b080046301cae9002a080077900402c805a08004191f7400806c0ff9d800800805fcf000ab880d6d1e2e4027c07c05c00c002b0d401f8080276b0005ac80a808005ab03540c800808009252cffec8036081a580024080014b01540080180a5b30000ac76a3400442f70a4014a09b700700002080ca56400c00801fd35c002408010bb000fc4800608026f5007088801208003cb003a64801c5df5ac004e080159703984081460e0a640082a371f00014081333d0005f8805e0800347080042700d56d036008003b30072cc81c2a4dbb8013e080038f016ddc807a0a3ce80070049068026c089f9910000e0801008002bd31d1c080081fedf000180808c39001a808034907cc8002cd005400018507eb0005808190070005a080140807c310024b88018080010d0cac58800a2e17fc001a080269f00c940801c0c775800aa41ddb4003c08112e50008248016,
  0x80344502e4b8801408047870005c0805a044284006c08005cf007b3481182f19e40080085ad8b00016c80460800139080052f00ee39003c0e04000036db4fec0302019ab001b002fe1000040e2ae8007e080a2c50002dc8008040ce4007eb8ca6000be080dd7d002064809208a5800024514168003003d67800ac08019a901608080ea080463d031cbc803608006831dba408050080d58b000220801670a1fc00660801b23016de8808a0807321000744800e24e278003a218a3c005a08000a79b5470803210579c01c8a8737c03a23ad6180034020670006208043ed0374148132489868004c08011c30a6770800c080571302c148800812ad68001cc48b7000741d37b8008a08035c300c0c4820a0808777001480803c080467f016d48802e0800503329664801408005ad0800761003f5d001c08045f50007ec806008229c0018137a24002a,
  0xcb3bdc000408299cf00014480660d92300068a52fc00090021a6002fa0803d7b015f1c800402cc34002a0807255001590800873abc0000a084e00b0002c48020089187100008c808e080993b0048908008080110b000dc08016bc492400261ae988000408111df0002408056214c4c009608396a90007588052080062b006c9c818e080986b00aa7881da6e1524000608040bd000c58800a08003730ac7c480cc9b6a24000e089c2710000e08034029928002a080f8b300015c80120800f43001a40808ab5cfec000eb71850001064ef3000060800083038ed48038081412f000d34805e080010f11c3b880a8080247901cf6881a006ba88023e189a14001a0801a110bcf788196080155f080c7c8090080023910a8a48036c4e0c0000208002b304aa44801e080061f1274008042026da4002208017b9031728802608124750001dc8046080035b120ea0800208011f50095e4803a,
  0x80003d141bd08018206b80009608017cb016f7480ba08007eb041fa081222e960400ac0806ae1003edc8188080107324e8c4805a08050c9017780807c15dba8009c025230009e40daec00605a2efc02222391b0007e080003b080006504c52d005208008c3007290803808002bd025c00804c026e3800064061f4001824162c0018080156b0cf474807e0801e17004e0080628672cc001208017bf00101880461b7ac4006c08030c7038dfc82ca0804751026820823c7ed0780072979274002e08047fb002a48800e0872ad500004480040807aa1001ee4800608081530009a8803201e00400106767c400060821e8d00025880080801615000dd8802e10efcc006e080079d2894e08256080050b0051fc815e080524b002a288196d723ec0050080007f7e8974800a0803c97001c68801e08165130003b4800e080008b162140806a08011c5009a1480d40805d4f00215c8012025d20001e,
  0x6cf03c0024080464500e06480aa044c200070080099b224340807a1531ac020a0e5fb8006c080128f009be0800c0c648800c6080283d01916c800c08000e31e61c4803c08240d900077c80101d2af400120685f8001808485a1000048803208008bf043f84803a080774b00d02080cc0be5480056080024b02cc548064080098900f7bc801e080008b13c42880620619840402869cb00108cf33400010279d200096156744001205a15000420d04dc0036153c60000c080010103c4f88012080017b0404f4c0088bee6c003421d08c0242055f78003c080025f080035501aef100220a62b40024975aa400660a876800080800fb30907b88028058db80030080009701f008803c1dad20001a68fddc000a0800115080015b207a09001803bb980038080220f0440a8804c098760004e08000492dbc4c800e2dff08001c,
  0x80010d00d7288030042af80002040ccc00580808131000324802408002d7041f04805608001a3d03bd0807208013eb0087bc80060b08600082080006b08000a3292aad012e080016f0800281076a01000c88aac800240800265035b608040049da000420809a5500f12c80180806f1f00162c80867baf6000f00807271000580806a5ad9d401281823ec01180805c0f01d7cc80442107e400040853ef900026480448be4e4000c080097104fba4801c765ffc00c2066f4001500e9a20011259177400600800b150242ac8198080ab71005cc48248021ea400100800dd3036c3c80060dda30003008000fb02b5908008031a60003c06b1e8002a0464b4006008005b306c3ac807201b890003c86c2280184081001b000690806202db9c009a0ba16802b41c4bf00058080aa71000ea08030080064d114900800e08000c7021554800a08017c9033030808a,
  0x811c0300014c8190080351700449483800801ab90acb5c8046049d40006808006f105e370804e08002a53c99a480649db33c000c0500040012080c9af000ed0801a0800ab502df348016080259f00681080084a91a00024080448f000338804e0817e5b002284804c9ecff40068080364d004124807eb587a802e6080107301377c8026080163d00b98080220644ac008408003970b184c800691c3c8001e01aff4012e0800b89095a70826802afc0003e03b27c0166080038f00bc588074029470001c080021d006ca8800c0a6740002608000e508001bb0452b500beca9638003e13fb4c006008005291813ac80340420b400440ac42c0016080215f02be6080122bcd3400320800665c13c48800aab570c000c083efbd0005048056097ac000d63c282c050c0800cfb1d1b9c80301688b40070080001f08000fb26b9ed00b008003d701930c803a8ad6680048,
  0x81c7030005c0803009993330000208064098a18000c8ede800006080004f04617c80081493fc00400804eb50275dc801a309d3000040807a27019b48801a0804067000c7c801608003290d8108811a045564008ab74800002a045d8c001e08014e71cdc10801208005d1005f64800208010f300108881060801f9702c0dc80aa0800101016b3880dc080009d16eed0808a26057406183557340056c88540001608033a1001be4800e092cc73000038804c0965a00030080004908004450489010048c0cc90006808002e7b3c0608024146d38000a0a1004002a22eff000381a458000640801c2d009198803e22d7740054084783900028c80067ff148007208003df0da52480100470f40012080035f0044a0801a080a3970002ec801e08039af001cf080400804555008df0800208785c009a18c7f800380755f8004801d0c8000c0f8aa0005a,
  0x80004713253880640800d8b018540800228a104002a08cd78100003880480805f99000a1880100804a4100061880b40804159011fd0805008001c10800347011031010832d32000100800059080035b07c381409ec7d93c00ba0905f0010208004d5009694843ea28450000a0a2a7400360800e09001e30801224f9b4001e080001d080010d169d11002632252c00fa0218d0009008001e7045870809805c660000a249714000825a9ec00301440c40064080013940e35480180803143000bc48090080020955491c80fc080094d600f5480260830547000100804008011ef283380804809c3300090046e90002002c29000280524400002024a2400601a029400840804919004f9c805a035fc001fe080074f02b03483ea082cfa7000470803a05ba04017a08003fb004968808c09b5300024080f043004d98803602a3c4003408004bd0125ac803c04f95c000e,
  0x803dc9001d9c800409d2f0700000c8036080025f06bf408036080029508005a700b4e5008008184c9000604805ac97a2000ee078204003e0800067092248801e0803941000fdc8004076fa4000e0801279006598804808007e1060ce88016080beb70088d4803c080081500f15c8044088c2af0000dc803c0c371c003c0d3b44005e080062f005100807e02f27400366490c80038100002b3fa8b8801e03e15c0016080001f08000bf0f3241000606a34400504d55ac0070868bfc002006ccf4007e08002591733a880be080888500488480380801bef0a20f4801c080026b1cbc3c801408000a71e3664801608035ef000a80813e7709dc006608908801c2098644b00000c8080084209d0004e48232080844100117082f40802da100ead880500800a4953af98801801fe68003c080187f004ee08010080002f080004f4e0c01002a1205dc0008080382100b37480165af6f000242800003cd5108c0205cc1c80030,
  0x818f610022a0800a081e7eb000f54804a33e1f8004808006d900963880120804fb70070048060855d84002806a614005608039dd002e288082080630d0055748030080037108751c803e162b680036082e4b10007c4812cc7e8bc00ac079f2c005a0800bf5032b68808a0f2ff4006808058c70003a481c008000b502a06c84da2780400008054010001c0801d35000c48800e0808587000afc801e038120000c0a5ae80012073dcc000c0b78c07000004803a35ba580014d704d000520800b5100aa9480960810ccd00222080ec0ad4580082080326f077b14811c0ee0640018080568f00ab1c8034190974004a0802c0f04ec2080180800e590016f0800408050450077b880480804d8300d6c8801a0802d3b035854801e080015d00a8e880400307f801ee0800829309aac807c7b40d404941b14ec00060f29e00028080009708001d3052711001e0dcb540050,
  0x6f35c0070080cd810006cc80360803e63003a688018080599f00c13880500df918002a7100d400a29541f0002e1d0f04001e08002330bbb7880326e7f8c00340819ba30010a48012890bc8001e080092300363c802c080019108003d701a5b5000c02be74003c028ef4012603aec801ba1ff5cc021e082337d000418805a08012730039ac81e60821a8d0005d880061c8a9c005a080025708003f10109e90042390fbc004e080004908002c5145139000402d4200026080003d058c3c805e0d19880024037230002c9d99b800220620f40024080397d006f848006080024b0088e080b4065fb80054027b10001404925800282796780140d5eae806ca0837e3b00078c8006090f7800980802cdb03da68804605931c001e080038b005a0080a83b3cd0000e02e2ec000a080325d018180800c0527b8006808057c5027688803c,
  0x80467b0069e8800a421f14003208002a50800425012f51001c323da800260800a931165ac802208011d7306888800e27ecd4004808060650003d4800c022edc001008024cb00b0348122080037101670080a0080059500b1c0850408004cd005bc8800608069e501f17c800e08005ab004cf0801e0b7fbeb0000048024315b5400060812a5b0001008012038264001c0800209b6ea04805c0a3ef4004801cb2c01080804c99002bb480a208057d102ea1880221161e400687f991c0070082154b0005dc802608005b30203188046080004f02ed048074080121f001ba4802e0800acf0223f88014080478302e2708054066e78000408018e5001f2080180800f17039b10805a08c874004e2693a000680fb210003c080a76b00054880180df508008408002870a0fa0808a8f4034017408295f100076c8030845294030408003a911d564802a08001b136baa880f0080008993b62880b4083190f00006081be,
  0x804261012e64803e08002ab01d380807208002810d1a348072046718001050dee8004e080485900057c808469fc240038080006d4e005c835408117df000ac4812a04e5e80090080107b000d68803004c0f8001a137774002204b5100014080240b0cbbe8802e15263400360407a0002a08006cd2a3ffc806e4526f0023e2a23dc015e080625300edb8803c045f40007c080049303f1f880442a4f40000c01f8e8006a0a7e04100000c802cb01c94003c080085302227480586cf444008c08003b9003ee4802808277370007bc83860877fe1000160804208001990841e480040803373020f3480500801f510038fc801e05e1d8006417eb30003008017e1000c3080a445155801fc0800301080af0803008000a3041af080080800ed50011e0804801fe50001e0800347043814800c2977ac006a071e3800a203e72402c60800e7d005f788018,
  0x8ccf0d0000148102320f380040109ff8001208279d1000b7c80361243f8004408001752f51b080162bc98c003608001071a242880f00e6808000e0b9e873000004822e039ee0010649e4ec008c14d784005208510df0002b88026080774b01763c8028048da4006e652f600292081b4ff0003fc80cc08003cb70b47480ce0800955015fb880a0227fb800480801b05005b3880200a10293000008801c0fb640007a02260c000401bb7c006e0797f8004608021af06b484800e9c1c40001e452dd4001003f774000608001336446e8800608003df00ae24801e8a1fb0007a25a3cc000c080144d206b0c80a603a18800c2080ed070003a4802233f870002408018d10903d880544a310000740819def0001888022080222100294c800c08032cf00c1d4806e084b2002b208001f33e402c804e080002f08001d3100a61007c064bd800f6,
  0x80006d0800277230e3d034c0800685104db4804e080001f0e9a488050c8ac58003c9ebb50000a080ddbf00189c800e0802405003100800ab9de3400080805aef00301c80882d8c94000602b8c0000809307000340802969005778805408011a501422080022282ec001e0222e000aec6ee3c0022080b21300bac08020080033503e080800a2ccacc00320802f75002e1880580ad058000e0800d8706bf848010082a90b0002c480ccabb58c00080800cc701aa048058080153d026d3c816e9f9708013208001b72b1f4c802c4898cc00301d5a6c005208001eb05ce98828a0809a75000ee4829208028db00201080f60dd6ac001408123cb00121c801813846400b40d7e0400120800d85026020805805dd50001e19752c0014080863900079c801005e65c000e08001eb1bf190803c20b1c80048150ec8008408000b31a23c0802a080123125e9f48060,
  0x8015d70be80080320800f310209748040080055100c66c809208020ab0020c88058081bdf10001f88026080112d2543ec8070140274004e080069d00258080d208000b30b9a3c8050163c6c000ca118cc0012080bcab005500803a080a3f10001ec801401a8dc001e080496300038880a209545c008402b06c0030097c74f00001480520943380098054c08015c492fb004d86a8b4000300800161133da080320802d65000a3c8028085dea100003c800e0807f19010f30801c0819b35000fa8805c087b70d00002080fa0a8a1e300000c8024173d9c000c08009ef08472c800c9bb05c001eaaeba8000e06b48c0078080ce150004ac80480738ac002805a03c006208007db0b1a2880b8080017501b5e88146a1148400460801a21002640801a0801e3d062ec48022080045d01b018805a5eed140002037eb0001c0820f8003c0800871006a20812808018eb07199082ca,
  0x7416000327d6984005206484800440800dd5029890808e03fc3c000808006d3adab5c800a0814e1b000f308068080099b7c0c0084ec378c38005a8f4f7c000a083160008008058a9001220802a080060d066d048028033dd4004208024df00103880024404bc0004828f9c004e080063d6f4710803c062658007408002bd02425080fc0800905010d38802808011ef00e17880120806c29000234807a08003f132e510800c08006f102ba78802807ad1800662b1a54003c080052703c9e4805a0821b9b0014d0804a9cb824007c0208bc00440290540094082fc710001d4802a08099850001e0806e0800185080031302a905003a08012af111510802a08002bd2ea52c806e080bf5d0003208064082b295000bb880a252c35c001201dd30006c08000c70c529880726a47b406002e488c001404214c001801c594003445282c000608072190028c88054,
  0x2a71001d840c5600398080526101e83080120801bd900e72c8012080bea9004c8880160855f7b0001a4801e08010a5212dc080c00801d090042c080120800e87058584800e0ec980001c08004630086b880c0cb5008004a06d244010e0800d4f0019188040a558c8007409e32ab000010807808005bf00d7c0801608798d100003c803c03591c001e0655e00048af3950001e38bfec00080d05d4009a121f5000180802cdb0013e082700813feb000540807a08000c50800277018aad003a0845e800a2080a543000eac80f80803ae5005b9c801e09770800a8538dd800780802635001798809a040cbc00b452914c0054ae3dd400d47cd95400be08000fb080021d01a7c1000c081f59d0000d8802a096e9400e6b98eb800900cc6f800900355780016070adc000808001cd08dc14831e08005119de3b08034214a28000c080132d312ed08018,
  0x801f0d009954803208009892b5b8080840800b2d012518801c2535c0006e0757ac001e9ac0a8002801f54800120803c850511bc800e08ae211000038802e08000a707137c8014b877d40048242e64003c08560b9000074818c080122300aa6c817426a7b40004025e840030080a18d0061d4801e03bb08005a0b0574005a0800065082b00826a080307d01d2a4815807bf2c01d2080085900b748806c053100002a025a940018085d75100009c80328b99480054081a131001990802a08093f70038cc803001b2b4000a05bf0800240801c4b11c5e0806e225fd4002803b2bc0036775278000c0800dfd00dc508020080de2900047080a20353840076b913c00122080018d080061f017b7d004e4c202000580800c9128149080d20801d7b07fbcc8038cd8ab4001e034520007296bc44002a0800a6f01e4888022a00164010a,
  0x80232705ab34800208007370044208078022d30000c3371a8001c0800d0f1915e08018080017f08002410107d1001408008f5093668804c6c0570001e0800047032c1c80800800b0300145c8114081399100092c8154047bd401ee021b68013008107ab0046f88024080031300dc2080203521e0005808036b9027bd080b408104b3001d28800c08000f10d26908096643b9c007a125d70002e2beaa40050020aac001801b9dc008a031e7000580803517000a20802c02862801c0562cc8005c080013703bb1080420802afb0175cc804c082e96d0001748054084a107000144809808030fd01976c8072084171f00036880100800fd901cae880f82594d8002807f278000c93a080000e080617900e5fc804caba284005c02c8dc002e54829803cc0556e0011608042050005448286080025150ba5880620818a43000224801c08004bd0051cc8032080006d07bef88052,
  0xc69a5000381a3740006408ab3c100007880728fa8dc01c8943284015608097930024488002141bcc00060805ced0004888072065abc0042080138b0078a0801e036b14001e080f02b0007a88012080bef30065e4802257ea0000b00824f9b000160800a0800053d2a11c808c11005c0004835b8401c208053db0042a883800841a53000088800a080022317c45480380a34b400240800e3b0365ec802210cd88002608003a10be44480120804fa5000a78800444fbe000080803c29000770802a083ba4d00036480640804be300366c80600805827001be480e4080010708006bb00e005000c06b63402a208035b7052570809a08287e100009c803e04d9e000221858ec005408d3acf00008481b20b6830013c213588024e08001d3080043f01208d00060266300022080050b0096848020080017b0240f48046078960008a080b6b100015c800c0800d010016bc80720809d970089708036,
  0x3f53400026080279b00155c800c08002411589fc807c4c025400081ceb54004673f368000630879c00360800755077af08066080b9e70005c480440800d3d4e4f64808e082908700072080a42f687802b2080073713b56c837c080001f0942b48176694ed0002208016cf000a5c801808053630018cc803c3c578400440800137581f24800c08020ff030134801c080184d00c15c8032046f28000c081714d000170806c084fad1000118800a080397900bbbc814cc1e124001689ade000600800bcf030de0801e080033b019f148050054a24003408001bb0be5cc8008080007108000ef3a4ef501067b24c000020801ecb1006b48094080006708001910356f5003c080438d04908c805a0809fc1008328801e03462c003e080030508004cf00629100828660f4018e0a2af8100001082c80800371131e80804e080094f003c5480140ada4c00460e3d9000260800a490a3e44805a3710900016315d14002a,
  0x8001cf00979c80340a3d7c00122ada5800140c31c0001e02983c004208001a3029a80801c0800aab00a1e8802608023630f2fe48082080003508000472adcf900080e35e8004609976ef00000c8096added00006080003d13dd6c80540800251080065b0065dd00e00992e402e066ecc4026c0807393004b44809a086d2dd0001b0803e08184df0000ec8082552750002c08024d70151d8805447a410008a080094f003b9c803c05dc640022080a03f0035a0803c080276d000dc880420429b4006208c6263000020801608008c301089c802681ab8800520b2a3400cc16bdd400187abfbc004a082a7490003388012080280d0008d480827fa94000de080042795e0ec803e050548027c03395002b00278700338053440000623818c001003c9fc00440801d99024b8c8046316e000062109154008e2a2fa0002438f9b8000c,
  0xd9ac40012098e8d5000018800c27ac200006080134300830480da080384b0183a080ca080069d6e3ebc80260800047080000832e32451c01fa0800d6911e49080b4340b3802e808191ff0000f88052b3b89c001a08004e10199608052b28e1c005008002c5005044801c090984002a08004cd01a5b0801219bb1c000e08080f50137f0800a080024b04cfbc80060800a3d3a575080a42270c8000408000670413a0801a2aa81c002e08014590be7d0803e0803b210003ec802a080061108d74080820795840162080151f001de880a40800067801fd08066025dfc00b803f1bc000c043314006e0800829020a808004080e83d0009a8805408030fd000630807808061130002a080b6080751f0061e4838e081345d00034881b2241ffc00180489dc001e08025010039c8802408041e70004c0801808148990000b0801608000f104aed4800808016f7001d448036037e28007801c3d80042,
  0xa43bc002208000e902f880801404f29800a62e287c00e6080002b0800043056541016242761c00a6080d51f00249080bc0abf0800c00833380016080757700063c808a0503e8000e08001f303b51c800408008050059dc804a08006fd004340806a08004cd1089cc80c0080085d003e1c800211400800d0080061f016a58826a06771c00f0080015b055554801a080299b000ca080ee0802b31002b4480080816fd90003ac80368d8c78005a02674c01620805219000310800c080038f0099e8801e038a2c00181e77cc0010080521502a60c80360436800054601938009c4c38600024080bd0d0019c880ae0801edd00363c803c04af9400c208008f5c45b0081bc143fc801ea08010211ff41c8012027c90000208027e3000904803a080006708002ab1f11490008c765b80024080170f02014080e402589800483f5e7800220800347aa2374801825faac000c,
  0x804c1b014d0c803c38c5d4002608006df0038a880366a9c64001c24507c003008000f104d9948078080020bac0a6480563e8e08003008001010254c8801c10fa40000e08007cf008dbc802e08003fd0039a880180804c33002a18801a8df3ec0016287c5800b00755680040080006d08002591454b900020fc4c400280800c830150fc805a080e639000210808ac964bc000c078e94006008014bd0263f482e24069e0001e080009d024c3c8302080085d003ee080a22aa6ac001210000177dbe08801079eee80044080023b014030801e0b29b400100802f6f000ccc8056227fa80090080f847000308806608c564007011b68c001e080df330027c080b01010e000a6080e6cb00068480aa0800da30065c081c00800199012540803c080eedf0016c880aa081692b0004ac803a0800233080056501068100120800683002574800c08147e3001eb48032980120009008001c96e1ec0807e,
  0x1fae98006c08217810004b08054084952b0003a8803009fe58008cd9f8d000240aa75b900000880240800c0b005fe080f4033a08005405f79000240800c5b0014b8808c0e8f90002408240f700080880224d5b9c001e080333500c018815e0801357051614838e08435b90001b081080fdec000d80a3b3000fc080079d1bc3a880180808a2300094880360803e6305b41c803809adec0040623a9c003e033a900036020474001208002ef1bcd00807808006ad010c3080820800d01515a2480f00807a9f00b7b4801a3a61f8002a1400140036083b9ad0001d8802e08016150e42dc801449657400040df6d400540806f2f0004bc8020272cd4003c08013f30047548016080003d055da0801a04cb2c000408030ef00051c84d606731801ce8c1a6401b00bf3ca30000048010081cf910007bc8084080006508003fb0cba3d002a081263b0000c08018080080f059550802a,
  0x10338800880804d2f000618804e07f2b4023c0824785000d348046080099b379f38802c0801fb50d54f0801208008dd00b09c8064b9421c00140802dd3000df480100803d6f03dca4803808048e5000a9c80280746dc00c805d614004e0800a1300abb082260800a81002e44806c080376102d21c801807e204008c080072700410c8040a161e4000e080138700726880460250ec001e8edee000022d815c009c3207bc001208029a7000ac0825c08006d300226882580804bb5002c58809c0804c670107a0803e08037ab026584805259e68000380800c89003b3080720ae14c000c0816d7500011c801e08b57230000b8801e1a7c0400ee0800e35595bc08042080c00500017480546101dc001a0800c2f2147e0800408064750004c880260800295006874803a0800cf10d1aa8800e080535d031534810c0800d21007f44801862bf140290a614f40396080540d009148800c0826900034,
  0x802ff5059a58800ab8560c00260800223008cc880820825a6500021c800812872c001ea04c7800040800f29001350802a08004d5017fdc8026080179b06e5d0800ac23ba400260803daf006c7080760890e29000024803602902800200445b800420625ac008a0800cf70085008022024ccc001408027730015bc801c080b14d001824804a0801f850014088024080346d00c580803408000ad053c588026a4c89c000a08002cf0ca8788002d9373c00301acb4c00520800463008b50803208104cb00022c80160807d5300b460809e08001c1026834804e0275380232097b769000024805c0801ac9007e1c803a01ad480116028924009a08024a1000b2880449ad05003a020319000323e78e40012144028003405cee0006608013eb069c2480120804283022fb080082b43600022080095f194bbc8164080013700f5a480220f1470003808104090048208024,
  0x8006df003d5c806c08001cd08004ff00a08d00022f5a0000160800133080020902031d00360bf5f800361bf44400123757f8000cd21440000808008e927db70801c080018d00d0c8800601af4c00d251f768006e0bdd4c06fc080258d0a360c8102080191b04e4308072080b21300037c800a086b9800080734f800341486800030080152509f5a080240d9e78000c08001b7992640800c0350b8003c0806871009f3080b60803c710073ac801c6aea2c003c02472c0030169374000e080760f0107388036080022314f3a4802a080f8dd0026488018080036d1387b88022212724000c02394c000c08091030079d4800c87600c000e5b4300010e0801e6d09f0d480ba21d550001c06496800060805a7f003ce4807a09b2a800f40801d9f00d050800e978a0401d203e79005be08007eb568794808aa4b80000743803180018,
  0x8007516957a880c2080079d00b1d4805408034f100cf5c806a080160f01627880080882b8043608026c30768cc80a20800059085de8806c08fd9000020806c0500081480600809f89000614803c0928b4005204cd100104cebaa8007c27465001821352a4000c080047f00fecc80640800a570017c48056081548d002fc081121001f4001e19eae0002617ad540048080392900bf14803038aa04000a0801e0b008f70800e080022304109c801235d55000062785c400160800b570038b880300835c8000e49c054004e08002dd056e0080660870a2f0001e4807608004a3301c68802008025f9000d18807808022850132088654080247d0010d080300802afb0a1450803a03593400243dd8ec000e08001cd033f8880040801229002430804e080b0b100567c80c80801777003b9c80dc6b2524008008009d900245c8006085cfab00004080060800c830096dc802a0801d230050208082,
  0x8007272e3998808408009e333da408098080089b0061f0811422d8780034506280001a08009a9046754802e023e50001a08028f70217dc830a0800b2923a5e880b6080c8530002e4802a0a99a07000008802a15df64001002f72400140963a9500001480c60803fbf022940804c885618003208001391083d4800408d894001408031f700287c80640809917000234802a08e1c3b0000788036055efc001204cea8002a08009fd2ebb648006025a580012080030503984c804208007cd007ce0800608d527100003c802608b3e19000038800c08008510e795081d44dc1e803120806b59010c1c827408005cf00593480f06f4a340062045e4800520352a40060080883700573c800cd26dec002a02f4a8002a08002ef01e204802c038c1400780baae4003cb078240010080317300084c801a080036d0d6a6080460802b4b003cb4801e13b168008c080035f00500080dc,
  0xcc5ac00140881d40004b95d1c0068979e64013e080051500bc48814446a830004635b7ac006008012cd00b4b4807a0804cfd011cf0801608745e70000248018080a8550094bc800c3928bc002a0801c0901852880c60800067025cec81bc2ba9dc036c080909b0003fc804a0794380012080f08f00047c80100c60e400181062fc0006040e78001808000c7027e8880300a86d8004408185b10001008064080861700c4c880140801613002810802421e6f8001202516c007808002a5080049d00a78500f0080028d010804801c08d182500003c80fc0802975006ad4811409aaa3f00000c80020809d01000898800a10593c002c08a2fc00241117b400900800a570500748004080364f077cdc8050080698300349c805408019db011cb481b00801d63000a1c80f04aaa7c03fa08059b30003608012080add50004ec801262cda80024080025701af708008080792b004a80801c,
  0x829f33000808802803b658001480d2800004cdc84800a2080007f08000c734f71d007e08005bf01b4688044082faef00079080720425b4000a0825b770000d8803208e749d00003480dc10da84003808004eb8a8c7480600800cc7002b94813c485364002008aba400a208048070013f0819e081f25f00019481da08000bf083f80806a080150b00e2448006080051b9e2620802621534400a608007bb0b8548801e3305940024080008b08000bf01baa500a402a8ec006a021f78006c01e990022408125470005c8800a08016930080348012766e9000242cc3b800a4081c9af00088080160801583036a74803e0a4978005808082bd000f78818e080521f007e94808211935801d60815f9b00047c80540800e570a5ff48048080026500a71480460800c95091ea8801808035e7005508800601e954006e2ed0800012080048102d29c80068606300028080007102160080d2080020948f1bc8024,
  0x800e7d002bec81380f4efc036802c23c01780213b400b408012293eee2480180800259344c948020081f7cb0007cc801c080be79008eec800803aa840028449904002c08067510156f480420806ca100a2f8806408427030002d0800c3b03880044080129700109080784704a000a02257e0006208d86b50000748078080a12f00133c80280803a5100c4d4805408e00d10000248014094654004808002e303eb6c80c419d64c002c13b914001e0261a0009a0a4691100000c80541c344c00982ada6c005408005995c800480d6061ec003d2080008306299480b618721000d20807105009644800a243528003e0c31c4006c0810429004edc806007f5dc002419f9dc004208002e7015928800c0803209000700803c224fa8003a1c6bb4005a09d9e0008c0e4d18003c080040f59e6108034b2d178000c081e5bf000330802c,
  0xcd63b100000480167e5b980074081d51b0007d0802a4dd5a4000a08201bf000198801a0804997000304803604cca80058080048108006530071e900186ee1e8005608223c300085c8064096924007a0800259080028d01f0a1002e9036b4007a08035d50027b0855808599ab000160800401e2e800200808b57001438805e080013309fc24805c0801949000ba48090023d04004608000590677b8800608003550a18ec800c080077301cd1c8078081c36100009c80301defd4000e080076d003b08808a0800dab001514808809becc900000c800c0806863000bf4806208007d3001c788006ca74f4002ea6ab80006e0f4b6400d208001511f1300800c789c88003a08002415141f480260800595056b1880d8084e41500005880a02c9b98007e080051500e04c806e080288102486080046b77f800268fa88c01680801a4d0030c480460801c3d010650800808f020000a080905300030c802c0b33cc0040,
  0x71ee4003c0da0fc0004aeddc40012211fe000500800029394ac0800c08007270078e8802e0c588c00480211bc0102449b98002c080899b008720803c080005308006bb02f2a9032a08024d900086c815404ce0c00240599ac001e408918002a03c7a40012080014b08001c9050af1005a0800a3d0050dc802a0803469002ce881340803571001900824c080045502baa8801e080031303784c801e0801f750060b080220c546c001a01ae88002201a28c000608118610000d8804208013f9067cbc80120804b8500108080428f63dc00361f55700008080085f0c508080460800557cc87248026019b08000408003ad008a60803e080361100825480b80800d3f10cb3c801e01bd9801400802e9d04160881c8081c14500030880b208001c9080041900d92d00c60a80480378110f2800cc08001cd0858f0809808009f52ca1408090203c60003c080170f145418802ed65aa40044,
  0x812445000664806608014bd02df70839c08020290032f880ba08029a101c97c804c080028707e14481760800871007720820408165bf000398803447bb30003005d570002008007eb0472108016080013704bc0c80187b027c00421575f0000604ec3c00125ec8c0001a78c06400e208006470043f8808422dac000320bdb240042080031d00a298802e08073df0003b480423ddf88014090bcf800040813b890007b08050080014b068a5080280800b2995388080c608004b11091ac805684f8a8007ec2647c001001cb9c002c085830700005c80363d65c801440802897002ba0821046154003c01dbdc0005e075f9c0006082c671000528802a0800b231c3794803e08008bd170f1880240800e3505d520801c08000a70dc0988036b88f24009c39d59c002a08168490000f0800c081a0e7000378803008001af079e7880a4133ed000a6079cd40050,
  0x8004bd09ac048018047e0c002808003df020d84801206efd000600609900056080cfef000284803a1dfdf00008080166900280080820807dd50098948030080250100168c806808001f30956fc804e0807e2b00041080dc08000950217c880081d2ca80040088cf8001408002650356c08082047b74000c0802e7f0105b4800e08003c705f648800c08016251a8b508048db2c6000a801d150005208036350049a4817038039c015c08208b700043484f80a0fce9000014804616663800960804d810047048036080019900bac0803608008830052d4803208f665f000010801608370c002c0e7854004c08000fb106e548030080009702cdfc8084080205f0def6c80180800373010a34801208025e10043c880060803f5f01254c801a8dd148002208016eb001ac4800c08ef32300003c801e080031d81aec080260d0c840016080091dadc8988014037d20001c081da3b0003188048555bb8003e,
  0x8005270aac7c803e5f21f0001e080061f02996c800608000d3062368800c0800c2f00bab080421009e4002808032ed0904ec80021fb78800460816a410007bc81580800089020c4484027aca8800760802875000b9480185f8914004e66576000900801fe70930c0801808000bf080026502d571002a08004cd04ad6c8014080184300e5c48040038f4c00b47a0e140006027ba0004e0b06f40096130608000e02156c000c46f1ec002802f76c001401c1d4003a0805abb0055988048080794b004c9880240802ba3005be0802608033cb001fdc80040fea540056056d2000640808c6f0006a8802cad704000161bb274004a0800c9100d00080b8080059f02aab080063732e4000e056cc8003c080871f00c0b0802e03d1ac03d8080071306a29c84ca0801bd900535080243e0d58002e2439fc0044080595d003af4802a040f10001e,
  0x80146f0117c0800242a6640054089b76500001c804208041b7044b3080e4080116f004408812c6ecd10076e080b939006a94800a080010d012600805a080e5cf0006848024a3776c00120800745052920801408001f708003fb02471900185bd048001c1c3d100066310d7c001e01ccf8006e08017f526f0ec80060f6be000100b6040001a0801343005d34801c2deb74000c0ac92c000e0804ab100d820807c0800481081dc8801e8a018c004208abd8b0000488012080049d01eb3480fc3e3e14001e08048b90046b08026090bb6500002c805803a2b4003607ccf8017a12572400de080002b07fbd882a808126d700014881a80805b1f0007c8811c096e20002a08008150900dc806420118c0024080013d21fa5c80300979dc500000c804208e4da3000018818c0805dd30012c0802608089ef00e87c80220802cb3003a5080080805cf90019a0801e081a4c100008c80520801e9504a640805a,
  0x9eb8c0038080075103259c801606c6600018a5e2b0001427ebe80004080139f0aa94080569efcec0028298f44001a18d2b0000408000ef08003470197e9000e55b7c4003401da24005029c23c00120812b870001c0800c080135700aac8807603858c0014051fc4005e080444500ae4880206019a8006a0800b890220ec800c14ce5c00560800b1b012100801008e0200038080179f042d10800401da18008008000d301cda8807e0bd79b300000482f808073f300e82c82120883591000038817809a788023008017b90ac108801c08001bb0c9690801a083514100037c808e17e0800048082364d00015080060822e17000114807a0804db30052d08004025038001a080658f00148c8016080018d0093d8808c01b110004808006f10319a08010080033723e740800c08039bb066d3880140831b1d000880801c089cbdb000078800e0250cc004658bd200030,
  0x817fa500014480660800529d4ffd080724aff1c009e06e93000ba0ab18400160c1c5000020804ac5000f4c80d008136b100210c8008189644004608001e703ec70803e289e3400cc080346d009f2c8090036a1c00340801faf0007bc81ee080259d008e7885f8080e77f0010c8801a0800b5100708480c40801efd0198e480440800a31002f5c802a0801b370034f0803a,
]

theorem S0 : RSFrame.seg 52065332000000 52065332997826 0x410400000110500114000114110410414414414414504104504000510514410514504114504114104404514410514514114114144140155414455554104505514105104055555514414555515515555545541555555544115554515555545555555511555514545555555555155555545154555555554555555555555555555555555555555555555545555555555555555545155555555555555554555555555555555555555555555155555504555555555545555555555555555555555555555555555555555115555555554555555551555555555555555555555555555555545555555555555555555155555555555555555554555555555555555555555555555555555555555555555555555555544555555555555555555555555155555555554555555555155555555555555555555555555555555555555554555555555555555555555555555555555555555555555515555555555555555555554555555555554555554555555155555545555555555555555555555555555555515555555555555555555155555555555515155555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065331991808 0x0 D0 8057 = true := by decide +kernel

theorem F : RSFrame.finOK 52065332000000 52065333000000 52065332997826 0x410400000110500114000114110410414414414414504104504000510514410514504114504114104404514410514514114114144140155414455554104505514105104055555514414555515515555545541555555544115554515555545555555511555514545555555555155555545154555555554555555555555555555555555555555555555545555555555555555545155555555555555554555555555555555555555555555155555504555555555545555555555555555555555555555555555555555115555555554555555551555555555555555555555555555555545555555555555555555155555555555555555554555555555555555555555555555555555555555555555555555555544555555555555555555555555155555555554555555555155555555555555555555555555555555555555554555555555555555555555555555555555555555555555515555555555555555555554555555555554555554555555155555545555555555555555555555555555555515555555555555555555155555555555515155555555555555555555545555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065332 * 1000000 ≤ n → n < 52065333 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065332000000 52065331991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065332 <= b) (hhi : b < 52065333) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065332 52065333 RSData.cov b hb hlo hhi
