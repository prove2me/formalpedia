-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999720
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:53.739483+00:00
-- url     : https://prove2.me/submissions/566f76c9-5bca-4678-b295-fe2b6684df28

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999720. Every even n in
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
  0x800eb9009db08018080001f29e9208036081f3810009b4802408024a1002424800c080dfab0003fc80180803d75000e34804e08002cf05f868802601fd9c00180827af9000074804055491c00022f37580012495b0c000c100002f22926480480800d0336a34c800ab4bfe80044591fa000700800a2117aa8081fa07ae4c000c74eb04000a22f560006c08015c50a7ec88014075ca00570080075106ec80808e08009e308e3ec8012407040000e03877400100806ff7001fa4805a11f0d000260804603009cbc805408021af001ebc80305a422c00043b4204000e06ba28004c0800a3100204080380207b0005808009257ff86080ec6b2438001c110cd000440809053000988807210aa1c002435294c001e0452e00012080004f08000e51bdc55005e0a50c0000608007270272dc803c4f0cec00a2080010f54751880303241981610,
  0xcb555000ac01d628017c17a3e000544f8538006008000c7080458806c0b1e6000180800d1f00c2f0800a0cdb8400300efed4013852fac400d40834151000574801c0351cc00420266e8000608ccf400740801d7b00823c80ac080038f00732c803e76562000220801ad5002f7c802005b00400a801ac540018066fc404360800821036c9080980804be300f5c081c250b00c002e1129e0000c08000b302adc88002080a24d0022f480c412c72c003c080bb5b008514801404f6e400520800bdd06e1188068084d8a9000068809a8c070c001eb08848006008010af04771880720812037000dec80360800cf104321880200a82c7f00000880a00800e59009c4880c204a0bc00be027d98000270e6bc00768a2958000203b81c00224565d000141ef448002e1f15bc049a08032170023088394,
  0x151fec00920806c77000538804e146b9c00660899b6900004080402697c0000c080d1e30007f880a80800029080016f289bd9001804984800060877bf1000114800246d5e80078080284900b8d8800c080de4d000290800c0c60080042099bb4700001480fa080051502670081b80800e75004d30803c2258a8006c0425c0000a01ead4001aa365e8007e0801613080bc4800c4038a4000c082885f000364810e0a0ed000d802030002e6080b201001f4481a6080016f00a6888004997260002a4826dc007208004250051488168080020b00b71880f0108b8800502da1a80010080061f002aa880b408000df01527080ae6e1c9c000e08002a1080030100cae9005424b050000a080025112eb7480c608001af00c5d0800801a8000024052d48009c08001150800623010b810036081ffc30003c480960879cab00003880e40c5a2000a6086070f000084818c6051b40086,
  0xfba94002e061e78004808002ef080069d00601907020800ceb02afcc804e687168003e08024dd00407c809c080051777da1c802a50000026ff77cc0c401df58003e044674003c07b05c000ad4283000302405d0001a083272f0000ac803c08004e10090d480061817f8000c035cc000660501c4005a080e22b0004c0808a08013bb00136c803a080015b950e98800c082a70f000060801a085bf6f0002d480700808aa30013ec80800805fb300037c802229eae800a80804505001428800808047ed02d038803403b10000180801aad049b30801866f6600050275c000048099a70050e0801475004794816e08001cd061b48800201c2bc004608041bd000738805008025ab00db58807608070bb0002948078bf4384002608004270800593007f6100840807879006428803008009ad0017788024080041b2bcb10808a0800e4b1a26cc801e08002cf04afe0803c083363b00041880240c5660000a,
  0x2dc8ac00600807d630020ac802408021350157ec800eb5fbe800600805bf1000ec8806a08006a1017d5482e80800b7b31a33481980804d81004e6c80c608003e5038ec88036081674100063c83066e6070016e08000b306524480240807d9f0056f4801e0458d0004a08b13fd00007480240880a7300008c8028029c340062177a40002abeca6c000c08011c342d354801211f3f00018ce998000120812811001e4c80060800dd50c0830805a08009fd01be9c801008023c90115ec817608bf30039408007ed03df38804e080010d01305c805019e6f400064ff96000f409268cf00004880260a1a2c001c0802b9700270c809808b7e9b000014801e0e3288002210000253481d48074093a02d00001480ae0874953000040804608010871d4f248024080035f0a718480480800ffd3af434801408bc3e90000348052064770008a080169700c5dc809802861c00e2047fb800120800e9b000fe48068,
  0x83d4530000c480285f679c000602fe500018080254b0244208002080064d00ab7c80042ff2bc004a0a9fc000960805d95000c04807c080f66100321c80600804a810089348086080395b019a30807808038050006a080701b7e0000aa0801525054a6c802208015110b62f8801a0800aed005194800415a704009608b50000140802c35004c48800a08003e500980480900800ed113593c80560801f01017678801e0802fab0015ac805a0327b8007e02ad1c003015c20c0028080402502202c812e4a90000024080085906c4a8805488fcf001da0c2b67b00000486220802abb0460f880240960d3b00003080121f029c005c1177dc01e4080038f0bf724804208001152332f880260800779068ddc801e08000d3ce85e080460800abd00597c801e03a488003c02e260007808013ff002970803e08023350f50d4802221a7700020080096b009fb080283922e00008080069d00a5108022,
  0x8006c50366f0803c08001b101c81880480816f2d00076880265c5b5c004e080dfc30008008018080074b00ea5080282c0280003c08223f90000d88084080041976860080780802bcd03bbb080ae08016452c24ac80380806fe30002b4803c0945c40030080106900791c809404d3640134081c283000d0480820800e1d046c6880320473fc00de0804bf70016a8805e08013af005f0482f41914b401925fdd5002780800241012500805e080204d0beb3c800e0af1f800460400bc00060270300018146460006008002f90152a08002b982dc0016062a300002085e56d0001fc80040736740050282c04001e081962d00026880420800b11036b5c808808049e1003e9480fc08017e92a07a480380801b9d002a7c810831af840258091af890000348048080607300ff4c860a0801d89069618801e2ea8ec001408329c500035c802205e680001e080496d00243c8012080001f08002950e7c61001a,
  0x3b7f800460a8853300000c803208006a39311f88006379d84002408025e102272c80301317f400a20808f59001090803a080019901823480f20800e172933f880fa083b2150000b4800e4cb6c800360802e7f003704824408014e318b7248234080123707f59c81020804f1900214880262ab27c0016042f90005a150edc003040c59c001a0821401001048805408006072e2e00802a01cd2c001848d84c002208139130001c8801808003370098e88050080bfd50031b8825e0800469004964801e080276b001750810e0822d5100038c8168081759100023c801009a7b5f00000c80501a818400368034b8000c32a140003436e3e800308f5db800aa0873ed700008c843c03579c001a08055b7002e18801e06d63c005808022870fffe48078080705700e1e4800c0802231000a8c804808045f7006294801e080735b004548800612ac44000e08128150030d0808e08002a50c77ac8042,
  0x13c9a400249053940002027670001e080c81100833c8034071f7c006e027d1000e40804cf3006cb8804666774c00b40800db70078fc80a2080157f035f108018069c0000361e2c6400380800d2102daf4803cbc192c00a2b461a803160e390404b00800b1500189c806805840c00541493cc0042080032900646080546d9f8800420803173001b2c80280803cd100213c800e2c90680024080003d080021d10fa01001808002a101ac5080280a6380006e2f291c00160803aa9001f6880020d184c006a4aa360011cd730f8004608001c90389c4800c7eed9c0132080064d0320a0849e6a01dc0122080edf10005e081180d0cb001683fd920000823c17000580802395031860803e315d6c0016089838001eaa21dc002433969c002001defc0012adc650003604a8040006,
  0x5dc23c004c6ff69c02ea031ad801064aca3c010408015432aff64801c08000c51b2a9c80120887eb3000048800e08017e1007acc802a0800c912ca9c8801e04ce1c0060080ac37000884801e0dfed0005e100000b080006b5fe04501e67e6a08002a08034010008c48002080006d50f3f0802e0812b99003a5c809808022e504570c816e12a508018a080ba2b000c0c83d20800239216e70801ebf96f4004a0ba20000120bbb8c000c029704006a080001f0800029aa325100264747ac004808001c10086ec805a080042505d8e0806c901e58005e0809203001704809c0545f400601405440044080133700190c803008046010032b48016044940002a08000b30d86b482e8081e9730016ec810e080c433003180802008014d50152c0809008004e1019de080880807db70011d0849a08010b109f2e48066080008b080010748e3b1010e0815f35000884805a080410b01c8408004098f91d000018801808008c30ec1788006,
  0x8226b1000150801e6478ec001a0206e0000a080a2af00d71c808c022cb40016080044502eba8802608003590044cc802e08010910343e0800812701000be084cf7300006c80620810279001bd082880800293ab124080f6414d8402c4080051700b62c82d07ed78c000c330c640028a9818c006cd4d09c00121029a8001208044db000c9c80140807d03001b1480100f4aac0090198a2c001e08017d5130e008018028710000c08011450016c88068080044916e4b88016080166f292b248036129cf0001208001252a60cc80061495e0007817f2b0003cb09808001808abd090000a8801a465cf4005a080833f00dc6080460f0f840048b24184000c0ab354001a12d9480262084e401000264805a080ea890006c081820808b210003748004086dfc7000054804807db2c004818fe64000208018b900101080a010659000fe,
  0x415984001e0811953002680804608021e50006e480a4080cec9001abc8004bd5c34001208008bf07c380803e08005db016a3c801c080c0130059c4802608105430014808090080031d091520847e36659402828102a00042a7961c001402240c001e0805d3d00abb880364195dc004038607c00660800a853bd6c0802a086c835000024801e45dbf00062080078b002e54801e0800409030890801c080030100a218806e0800bb925ae84801e03e4a0009608591c5000124801606b05800260800f7f001bac800495567400020800fef0d4110803c0880480006dd723c00660950200030032c800066080fa9d0021c4810c5b4c1c008c0801073300dcc805a242390030c08002390b0e28835208059570014648176080491900c308803a08001dfa7cd2480061527d8006001a328000e0500bc0022080ec5d000408800608004ff033b7c801a5d55d8001c,
  0x800c7700216880c48670c0009203415c007008034450010ec806e08091450001a081a208002e70f5c94802a080903b005748815c0e14b0000808001df0079008028080034700657080de083e57500003c8080080556f00237480421df6b0006008008a52133b0800446687800aa080010d00f7ac808a080685d01fb40807e08007c9062794801e0806caf00027880cc08000bf0404f080ee08e9f9500003c80e6031da8000a0800dab03fe1c806c08005d10392ac8122119d08009a0998c4006085593c0002080014b1eece08226081564d00030c8018465f6c0008032164002a347e4000300a5260000608000fb18a814820e0200e800320800a850095bc809a08001b102cca0803e0809acf00085c81b008003f1b55adc83f00a4b3c00160dfd58000c080063d002460803c3f6d98003005cad80012080a9d900111c803c0800239080025900e0c500020b6b78019001db0801a6,
  0x8152650014dc812608013ff0f27a884be0329e4002a7b77f80022080087101167c805437d934006e080076119b64082160801591059cb480a22239f000761e4d7c00060dc5d8000669b88c001a080008308002dd024069004609cfcc006628c5c00014412fe800164334ac00384ee51c005a937da80018080277301c01880400800c91301938820c02330001f208021f1000a6480180836a4f0000ac803a0bca78008a1bfbac0090080084106e25c815008000e30800133042c0d03060257e800240e50b0008c024c980052080009508006f7026a3d00060800d135de38880020de9f40054080680302462c8022083932f0006a8802a03528c004a080025f0172908018080c76700088080160434f4004408677590000ac8010020afc001a028d98004e416f44004808002f5009ed480460800a67430bc0819a2ed27c00b8086ebdf00009c822a,
  0x80d59700122c8078a7477c003a080001d0c61f8802404c6e0003e628c84000a1315500036083be8700006c80140801f0d0c2e94806480bc440018080207d05d15c803623c2f80056080453100ca3c80640803f3d000b9480200816439001694805e01f038000e080183705f66c805e080223107d61080300ff0f00036bf1cfc004a040070004c03a1b800e00802cef0c24b8806408014a1025fb081f43147e8006a0bc6dc005a74f3a000cc0804adb00b3e8807a4b64dc002a5c420001d80503d002540800407af43a880280800e35049bd88026081439f0020fc802a06f8d800040d3cb00008080041bd1686080160cc0fc006c21d62c0030c6cfb4005c493eec00640c4f5c00320800151183a8880c40520b0007410bfb800360803f91000aac80400d54ec001208064930156a88014b8c6300046,
  0x4a2e480056082daf700008c8048081b179001cdc83000800053a512ac800a0801807127398808c08015f70024e08012082771b000364806008001bb30ac7c80300800c771f0894803a08006a31df17880ea395a3c002c3190e400520800185080033d03ed79006c08012472c8d4081ec47d7680134080044fa14d00808e239e5c00320f938000940cb4d800189788e8001a099844002e0ab0a80008080029500afe88460080115f030828812808145070000b88004080c70001e080a91b0080c4800c0e958c007806d3d4005a0802027024af8805608d0463000014800c01f2c400121281d00018744b6000421694b400289aa22c001818fa140026114c5001380806d0d000560800608001330184ac80e8346e54001a053b90003480293800300811041000648803808001cd080049300ef79002e06552c03a4080bfcf00025481ce0355180366,
  0x80274d002ba4806c5913fc00e6088cdef000028801208996c003c242bf4000408001a30286bc800c03948c00121862b8006c08005cb008520800808019330809b080f4082ae210002b880b6083c3cb00034c812005906c05080800c1102ca2480140812f4f00259480cc081e87d0000ac80060801d3f08f7a080040e5368000e081a93f0016cc81b008013d90a407480c60888a7b0000d0804004d7f0002a08026c900215480b008e9ca10000648016080206300df5080020807e470144bc805a0edfe800040800133011c708018080159700b3408074080017b080065300a86900400805d55010638802a080038f018dd480143fe59c000a0a9a2800500801ba70009c8807c08001670471f0801e0800ab500363c82c0646484040c1000ec003611d5700002022d54002808a3fc002c150e6c0004080973700081c800601fc500018080946300ab00803c021948001a0896b1100001c80a6,
  0x4415ac00e0080378d02c2e4817201ff8002ae2b8394005e9f7848004e37b8c40174093e4c02c61799a8006621d90c0006080062b00a780805e08024a1006354800608002513cb1a880320801253001f54801885300c009c08236a70006f480160802c9305bd40803818bf9000160803afd0003fc803c0800869001d4c801e08629b10000f0808a245244001811c1cc005a0f6588002408222a7000b708020ad1d3000180801af3001640804008003050d59c0804a0844fdd0003948076069b4002844ade080256080017fb1854482d20357f8005a080022dbc3aac808a14986000340800be10a2df8801a08018df02bad480780806871004fc4800a0800925002d0080121c1334003e080017b0a2ee08004080e71700013880620c43e9d00000480dc081a17d0003b48014080091d0050a4801e0800acf1463a88016080118110611c801a080030500881880465c18f40048,
  0x80098f0020e8805026ba98002e08007cd0736448036080039721f720801e0802c2f0726fc80926e818000e8080011903147082b40801bd1001dc882c408106bd0017c080760800e3b001074813a08042dd013120801008000a3065dc0802404006800420800083080008b0fbacd002008003e50056848030080875b0053d4800a080fd31003840802c086f371000098800ad3baa400064fbac80026cdacd4000a080322900a008808c0804e91001a30802808000a71324808054080463d001788836e0c05bc02aa0655c8021c02f0700008029860000a08000b30807b48050228404001e080094f002d50804e080a175001b8c805208011a10aa9108018ab1e00001a0804d650057bc80124da358003c1cc970007e0802813003434800408015c1000d2c8066080011b0c40e0802c30b738000a06792c0012990d50002608005f30e42b4801e29fe7800de0b3a0400481cb3ec016c,
  0x83b7f5000278806008016af070a48811808001df049758802002181801f23ca0e4037e06078802460850d230000bc80100b4e4c001808019ab000a748038201aac00287be97c0014080031d03109c802a080161919b8008052080249b0022bc801e064ce0003008019a911a240800c08005cb03bf58804acba464000408008cb0c2214803008014590885cc801208000bf01b318802a08001af0459fc80fe0b1ba800c40836f890000f0801e06318c002c0802fb300df9c80cc981ea4000a0800281013f50803c0a17a8003c5e338001740800257080076d006e29003c08221330005a083b608004490e7fa4813803a6b400ee0800841007698806202ad6c0022080211309d86080020805d67000e3c801008000c101d6dc80800800e2f001e94800c080e5930002bc8012080fb17000b00800a57561c0036080588d000d80800601b084005c03ee7c001c0888cd5000024801a0fda900184,
  0x80443f003a3880e00bb1c8007e1545d40166779370005608008cb35b2bc808e2c85a804820800a9f001bd4802e08018f500b4788002387cec0118085a5c90000cc805063e734006024a0c40016080637d0053e8800c3f2c7000423e4a14002a02c628005c08040f901138080ca08018e501deec80923c20a800640681000050117a60005e08005d15fb23c80380858f40052038550002a08029f301847480cc01c074013a98b6d00264080b8bd0014a883c4082f6950003608068088ed000460802653006384801e02101800200800427012bf8807828de88003a0819c3900138c80120803847025f80800c08044a10353288002080028d01078c8060128b6c0030114b3c000a08075fb000390800c08007c30f3048804808016f900cfd880b408004097b91e08056087e46d00007c80641a2884002c0d0f1c0066255ea80030,
  0x1c2814002a08002c5117988802408d0d3f000050807808001150139c0809608007cf36ae5c8046080005304099882300802a65001928819c080007105ed10803c107aa8004208258f100060c8038080078b2b5b54812c08374cf00004c80e418e6cc00480802a1d001f84805e080011b0800175010099000e0e95f400601cb19c00469fc6f000320bcf6c03ae0a2ad00004080025700e65880a413e460001008003f1008b80802486f358002623a3440016560f40000230bfb4002455ef8c002e083898f00031880920800b2301dd4480720803dc90006d0804c080047f01f248835a04800c011001e0dc005a028910016608007134bd5cc818008069c10007a48014392bc400164b6ab0000e0800b2d8a1f54804c7f446c000857d8dc001c08003290050dc805c5b4914004202c408001008003fd021b58806865ac3800422d7eec0046,
  0x5e83c0006080194500b658805a9d263c001e080b893001608802608a31bd0000448040080ff490021e4804e096c3000a80800557006060808408031190017e8800808002d700e4b88046085c8fd000084800e0800c6d24e560804e73c2740030bd023c00160802051001f68801e0801741002274801e0801ad71f3740806c0c652800142680c0001803b410015403b388002608006071f17c480ac08001f31ea85480061e65e800140800293030f50800c08576650001188052080416b001d7c803e080094f1d450880a8080c06d002c7883641e5640000e087bae100002c805e0800a810c1398800c080014b1f7f7080c608009d95ea46c8192080007108000df073e610228080003b353730802a035ed400085510240012080b65f0042b8803c2cb3700030080a53b0066b0806a01d094000618aa100020080214f001f1080a80800101036b0080a808004270051d0800a0800c5b00c30c803808045bb02e7b48030,
  0xc02f3c0006086b78f000178800a5eedbc006e1ba89800540802a6d025b40802808032ad054a5080420938c8500000c80081b7814003c0be964001c08000e301b15c800e50f470005408007ed0843688034080f413001680806601d0dc007a079e40002e082684b00038480304916f400188a3ef40014080636d00299c801008002931cce8480380804d33001664800410e75c001e080023b517f6880b408009fd015b108018080018502de40804408008bd28d548826a081f25b000c2c80cc0801fe10009bc804c4bb82c0176340108010e67e28c003022d74c00160800eef001620802a17222400421000067178d8880c00800053080006514e0f9003e3a768400d8080495500042480040801a51016164808c04169c0150080325d000a6480722e140800cc08135b30002e080104e7a40002408006d3002b9880960cef7c00a208019b512940881a60802ba50007f48334,
  0x8003051b0464801c078ce400260802e790015c88016080024b1c9d64809608012530017708002825c04004608000ad0d8840804808b35000260848ff700005c83e4030a7c02080809cc10010bc8018082de1700054c801e08007cd02a420803c0802141029718808c3866f000940806343000258807a94839401680cd144000a891e10003e06218c000a080007f026100807257afd40018080013704971c804405dbec00b80801d71001d948014284e3c00962990e0000a08002a17afcdc80ba08023950065b8804408016e1006fb080e27ddd8c00d208058f100073884fe4249440002081ea010003f88006a646a40036124310003c3d9c18003a570ec400f60926f9b000018804a0800a7b29a2b4800c089b98900007c80ae080299b0083f0802808005ad01f380801a08101ff0012ec80b866435c010a555e1800240800ef9080480801c080026b011e088032,
  0x80052700a2008026080015d00dcdc80300804357009a9480480801cf9001ff4800a0814ffb00177080080802ea30066e08016080826f001e3c80b416d94c03b608092ab001ea0826e16e03c002ac618900018080dd6f000240802c0800b3f053338801c08018b918b550800c08089ef000a088066080044f116a6c8014080098900bc5480040807c81001764801ab8778800421c21f4005e0861d27000048801a09b81a1000014800ca6cdbc0016084bc2900003080320869c6100004c803608022310024a0802809af500084080653f009498809e76e34c00be080032b1cfad080e0a9c55001200862f6300005083180be7e0000a0806bbf0030cc80080804807002cec800408f004006ea02da8006a1b4cd40086072958004608005810eb73480060800e75004ce080cc0802e07003bb8803806fa1800ee080111524185480920835b6900021881260814687002014800408009490b3f64808466f18c0008,
  0x82a68005e38988c00140807fed001154801e080008b039458802a0811ccb00016c807e08002652b81a8807201dc3c00100800065200f1c81ca0895c050000e08456070ce4028e08004d502ace8801c08010c900df208030080067f00b100804a0800d4f0959ec803a08001373b1618801e08007cd0232bc8096081b2d50000f080147e8038004e08046cf000784801003db0c008ab271a8003e0882a810000a480040801da5118af4803e0ee2280040700cc80036047eec0002c0b5e8003c035a700034099a039000018800808096a90014c88070080cb05000498807a080204d010f6c80940825831000084803001e30c013a27d6a800b40800a6709878081c2080187d12c11c826a0c7b98008808012df02f898804a071024003008055070051048076063fa800b40804b43005fd0813a080010701409c80b247e93800a80801229046a88803c08007730043b08006080040fa0aafc8012,
  0x80052f01b58c80600801bef0308e4814432531c01f2081680d0013d8806417f5200084080087116321880ce08bef1b00001c807c94fecc00aa08001bb0123d080a60215f401be5762d801c008007c3005628807e08055b102f574802a0d63080008080207d005878803608000fb0763b4802e0806dcf000480804a0940dc00ac08000c5080013902a2f500600815f0b0000b48032453c10000a1f07ac001e1da4200078080051100cf30800c0800335012648808c0800833005200806cba2f4800227433ac0068a6584402400a27b4018c080c0d90003ac800a05d8b800320800aab0031c48064493284001e080002b130b0081d602c61401fe703e8800ee3fa974000625eab0000608021dd04e534803c080098902b764802008003a9004fdc80168bba800018081563d000e70805a0b94b4002a08000e3088f6880ae04d8d40090080261500a6bc8032,
  0x6b114003a582e88000c086814700018080301f84200012080013d0800511012ce500180800ce505973c804213e4c800680800949003b78801cb0f04000e40855981000138803804f52800040800ce309a800803635001c00060800d3d0024488014d581a00016105324001e08092830077888014081198d001310807675cd8c006603adb8002044fa38004e0802275033fa480ca093e023000018807a15851c00c6089074b00005880280800d3f0033d880121b7704008a080249b07962080b40802dc7021c188056196d14001c1ff4ac001a08000e508001eb033921003408087f7000438812008017f31695a881da03aa04015c0801d3f008b74801840983c00ea080017b00f46880f60800c11001b3c80d212c858002c0901ced000020804205bf0c003015341c000a0803a67001848800c1ba2f0004a0c2bd49000004801e0340c0001e0832c8100023c8018,
  0x800517014e9480120803335000538807e1c619c00184dc1ec001c080172700f12c80b4080008307a36480a2080d957000288805c08000d31f56e080100a0500005008019a3001220815c08706310000e88480080013d049c2880040800d0f0073e080062f736c000208b39a50000b0801008008c305c730800608001b146eaa4809608349010004c880240800c953ba5108020080cd5700077080c4080314300d938807a080028101bf1c801c08002e77622ac80240801253230034807808009a300363c8072081f29b0007e0801402e0e8004c06e220002cb90c480154c8c8e00002242fd4000a01eca8001e080033712cfb48008062b0400ba03e018012a1c88dc01100862041000074812c080045500bb8481e6917e900348080005908000bf21c0a100ae0816bcb0001ac802e1b83e8000208009d9002ccc801c08007eb58f764800c2faf240012080007104cb3080303b199000ba21aa1c0008,
  0x8032e90029688040157a8800189d61580024080366d027de0809683dd8c0018094ba1100000c809608020ef053b08803c08082490004e0816811b59001080800059080038b03330100060891b05000114802008138b30003ac806423e34400320800bb739ec48800a07d8d400020839131000130800c08015250eb8b8801e05cf5c00b20801387000f18801e080013701338c800205e2e800240800dd50f23f0803c6a6d780012088eac3000094818618a50800340800241080040701b121045e080def10003a480a00801b650064d480980800469005bf4803a0802861014b80800294f26400de0830a790005c0801c9f63480008079d9802460800167023a8c801c08027ef03b16c800c0267b400304a8a7c00200801a2104b17c803406c33c000636b778004808146b9000618800c4280a000080fe0b00022080554f00267c8036080041935f760807e0a7b14003002496c005c,
  0x8001e7288408802a68c2a400021a8cc000f60800a61027ca481c093c1d403fe08029830649d880460801b310044348026081ec59000400802e882a740008046d240010080016701c53c802a080ce470001e08008184090002a080098522423c800a132c48006808019b50029488036144274000608a6e0007e7b4cc4006c0e07dc00040800371007374800c0812b110007a4800608093550032a08020080020b97ade08030a738c00340080092b23e140804e08001b700ecf4826008004bd00358c816e0aee78018c0f5ff0005e0800cc764ba5c802608050d50033388184027ba0003678294c0008026a1c00304f77d4005e08000530cfa988006086a1fb00003c800e0800dab22f96080040800827645978802a0801271029b4480024f23400082080159100171c806206c868003a11a66c005c080080f033ff480ae1e2d1004687227e000e4,
  0x802b55003ac8805a07ab8c0162071880024e60d71400340eec8c000202dec8001e7fb01c001c1efa14002a080101f219ed0801208040db0157d48014354a6c01a8080727700d2e480080811ce9001b4c8066080ace1001f48804c12dfe0003c081365b0002588014d507000048b829d0001c08007796a2d68804e0809bc5000174800c1f1c4c006c0809e810016148032066ef80036080211304f06480e815666c0186027900011608197750019fc826408081df00e234820827774c000e3427a0002ab62894002808001a503e9f480085a1c1c00ae19165000940802f81066738804a080093500183480a00800089080043f02f7e5004410ff0c0006090e457000040800426d7c8004e08000431c508480da03966800060fbc3c0006057350003409ea243000018802608001cd069e9c80940801a930b1e6481fe05fce801b0,
  0x80315d0111ec80520804327035da8801ab8633400162ed208002408031f7000bd08006159324000e6ab09800220800665071d3c80381537dc007009e64c0036080637101b10880a8c24168004e0800097080046906615d003628e810015c08018c7000b28803e082c89f0000ac804e841d6000b4137d58029e2ec35c03c2080021d0369b88036085bbbf0000448070080042d04a4fc80260803e8701e220809c08002e3008668802e066c24000c080180702f8a4800808005cb017264801e080458f000578803619c3c4001e01da400046080fdb700098480ba08007730021c08032599e1c0012286d78005e0800bc3011964802a23da380008080496301dfa88006dbd654001eb43350000c0800d81004588803c0804c070017c0801808008db005d5080a6080001f1bbebc83ec11c85400600e513c003a2b3878000c080008308001510d4ee1002a48b70c002a,
  0x8019310c49a0839ca73b5802521208fc006a0807d630131d0801e0800463a16934801e08007db189738801a080010707222c800a01db50000c080009d02d4f8801208013af000b7c80180390cc0078080646700042c8036536aa8000e197cd400a615e1c0000e04bbfc000a087ab0002a0893dc9000084801e08014a1000d80805608002f504174480120800eb704a530801668d42c01623a224000ecababf80052029a3c004420973400664d5a90004808086c30099e08028080e131002370801208004c70268ec809c11510400500f373401900604ec00aa02f4a0000c0800bc3002738803aa7acb40024080321d009b0480860800b93006740800a2aecf4001e9055500032080bc1d009ae480b424cd0c02140801181038f7c801e08001a305424080200afd0001d408002772a0418807808efa61000028814a3d3664000c,
  0x20301000ae0802351007cd480b06e5d240024080064d003c14804608000170800035a93801000e0801d230030ec80040f8d6c001408021b30668d4805e09aa191000018802a1fd94c001e0803cc700088880360475d4004808000c508001b71ca3f50026080146b05896080220800ae703ad1c800c08046e500078c803c0d70c4001811b11c005a0800f43003648800e0801e250057a4800a09a15d7000018836e0682cc008e0801945006e40801e412f2c04e82f05dc00e2080375d00f030800e34633c008e08002330407b8802a03fa8c0066080085307897880122a6b04003e17714800540803b8900c6d0800c0814dc7000c08801c3f1f80002c051998005201bbf4002c15e194006608000b305faa080fc0fa2980052080083300942c803808009890072ec800a2c6640001206a86c0024080283f01b30c801208000d303b670801a0803a2b00874c8054080275f001b74817a,
  0x80100f00217c80ac080240b001f5c80ec0e1514014e0817ff9001a5884220267c40064451b0c001408100c3002dbc80480800557097b6480f602c3a80028af0cf80002137774003c189004002408293400780800c830062448036081e41b000178801c08000b5133ad0804e093456d000024800e06ff98003a08006a102f10c812c7530b400126e0088005a0f2b2c001ea7473800321fde94004829908c000cc6da44004c22023c022a0daf6001481000011b4ab90857876aa2000848f71e80012081a90300132480220680700024080006108000e3152fe90026028d6c008408001fd05413c803c08082930009c480181519fc003c0c56ddf000004801c0710dc000608002831c5030802405c6280018080013965a7f8802a16adb400120590400014080bb4300503880600805aa30006388004080010f02b6508060,
  0x802a6d082d70846208000df3041dc80240812889002e14803282142000480f127000123d6cac00040c02dc0006209628001408275d50003b08016080051b00b69480540802605004e9c80626756e8001608001856f9ccc801a725678000c08fda0007e0b385400162c71f80008032908012661facc002a0802eb103f3f880cc718c3000240363c800302601b800420be69c00be080193300097880140800257008720806608027d1005dac80cc0810229000f3483d8080051100bbdc82be08003a90919108036083fc8300004c80420800133042fe080dec64f84004e080715d000898805208007550070a4802408000e516d48480ba0800713002a18800e08012310522448010082cfcf000414804e080109d001410803c0535c801320810efb00024c80062417e80012669f2400500814053002ec4801c0801db30350ac803e08010b11d9db0805208005fb06e07c80bc,
  0x8002ef0663f08014080026503a5e880dc0be050009871e7c0001c07ed380068080062b4d4178801c0af680002a07c65c0008081257d00064c80340801acf012654801403fe24003621d460000a08004a30800713003385001808036050240fc80060800125050df080a220ff1c00260851e63000040804c080019947d5b8811c0801877052310822c2a5988057c061c20000e08037df0144dc808e08015cd036e5880f608011c5017ebc800c13110c0032080be75000980802a58d684000a080013908002390997090012086569f00006c8038080060d852b14804641fc28005c28a8c0004827b390005854600000020e627c000a092dfd9000018809e69436c003c33ad24021611184800f405f6a001b07b17400008033110001e080d58b00011c807808293410000ec8054601c84007008002231358c48032080bafd0008188090021de80034,
  0x1b3e000f0080014b00b60080d8080059f2bd510800c01f74800700802a5f04e1f8802a01ec24005401e9b400600803ec30032ac80c208007db0c6338800408217ed000330801e08005fb37e654804e08005030f3d68803e02690c005253a49800180800e950015a88020818788004e0220540048268a2c021408092d500135c800c0805f950025a4822e022c20042c0802c93008d18800c0801069001530800808012bf0f9ce0809608f2abf000064801c0ea744003c594324003e2ca99800120807f5b0004e4802408002b306440c80180821ea50002ec80541d494c006cae865c0058a74174001a15d438005408005290bd8e08040080085300dda0810e08b35c001a081023b001ff0801e4c628c00520801d9f0bde70803608023c51037dc800608001b13193688032080715900051480be08b07910000788110330b4802c408000670381d0831e02f8cc0052,
  0x21ae94001cbe770c001a0800257007448801c0800209012c60803e0801a9300428c807e08069b301dc18800a080002f080009d35bca5000c080151100669c802a08003fd00766880600234d8001208001612bc9bc800e0820f270002d880b408004635554408016080092300309c83cecdc3a8007e71a8440012828dd8004c081f9e50000c08006150aec000e0803cdd01d198802a080156717be5c829e080568f0003488090080045d0082f880064cc9bc0008c51484000a08052c30069a880d4445b100048080121d024c808006547084001608009e33fd8d88014081cbcd0000a08094046ba80038565138003a0251c400e48138dc00121c8768000208004494a7dc4805208001c92ab28080380802ec10205908018090cdad00002080480800f17015df082acb94958010078e56800c67c80fc0044080023b8dd27c8022080ba610011a0805008000610800239091c010060083cc001b0,
  0x756880066057034001c085b5bb00017480120800b9309b460803008009850570c0804808338cf00087080180ddd0000304895a000063aae2c00480800c5f0c600c805a08004454537b080c00cfab000f20818c8900023c814a2e3c5800040803fd300099080840802ba9001158801408976cf0000a0801c01e3780054080701f0009c080241bbbc8009c089d3810000c080125b1cdc00080633bc009a080044f0d6ea8805a0800b11004e3c8206080495500e0f880e8080064d00b8c8803008e52b90000188032080824900a25c800a03de900012d5924c00080800191158c6c8024080baa30017e480360834e4d0000888054578560004c1156c8002c08002f9020bd0801c1b88980032d0118c01b0114a1c03281c1c7c0086080065300c12880040805a4d000450805602debc009a01fe30007803abc0001a0801b41123c2c80549fdebc0390,
  0x802ab901307c800608008290324b0804028a2500054080c64f00238880c221d294002893dcd400ec0a6114000422b3b40012750990000c4a572800560808225011f14807808080db0043b480b806c27c044c08002579a52ec820e080024b00ec2880ec080014b376060800a08024790024e48012100000ba61b68808a080010108002ef01539d0002891eb0000c20c2a8000408003770ff7b0805008002590800883007931002202141400c808047c3046e7c80061cc1f00028089520001e08001191153a4800c0da4e4001408206400120f344000d60ec064010a02b88004320809d55008a8c804e080006d0d4f8080340800fb500d2a880841d2290003c08007ed619b48800608009eb06426c804a5da4180060dd28b80360080c12b004018805e2868540054927204002608036e901ae2880280800083080020906b149006808009c700fd588004080289f09d560802c,
  0x8011690036e080040801f3900916880c6d689cc000208718df0001e880420810e49000b3c800408000354230e48012072df800084acfd80016080d32100425480f2080d50b0032a8813c080094304ecc0802c6b7c880174080207d0f100081e608000b51c23d48048214b1400de081403300300880180806899000d88802a01c3cc001c0378b400cc082270b000354802a0a92c0007831ebd000ae08001eb21858c805408001250c4e24806c080fb2f00021c809008001df0ccfcc804e167bf8000208064ab000b24802e042b58005c10000fb0105a0803a080033d0c9f54800e032c90004e0802b33002914811a189ec00046080010f0da66482540803847001bbc820a1d07f802a608020e30009c480fa08009232dd2788026083796d0000ec8022099498002a08016070013d480120809d2d00063080ba0813ed300054c807408162a90001dc8018080074fa5f4fc800408012310236ac801e2294a00002,
  0x8010a300566880340811bc90040e0805a0a065c00c80801613004dec803008091d9001c84800c0814fe7001ec480ca054cf0024c0ae138004408005d54debd0801c224bf8002c0806c55002b608012080100f00c3dc80d208021b500624880180a00def00000880180812b870024588024aa8c9000421158dc0012080275f007b088046027b1c00320818e210002d881aa046024020212e700007811f6100018080f56b000420802608c6419000014803a11ade0004808050d50002d080260810523003a24802a088fb19000050803401aef8016e0b10b4004a023458001c0800d81006ea08002080dd1700378480420800a9f02d5a8803407b390004e10233c00140818b350009dc805a07fbb80052033324031e489eb802eac25b7c004e901e980012080f0350021d4810608013ed014238805a08009f700224480440829873000154801608500930003908038,
  0x8000e542d3a480860802a55006af0808e5a744c024001dd6c001e33439800020b9cfc0034080815300024c80061e366000201e8c2000240801a2d0092a8802a08022ed01b56c801e08000a30313a8c00c0800233027710800aa22a0c0020084629b00013c804208103c30001188072094045500002c800411649c001adcd67800604a99a8003408019db01f71080140ee748007e055e6400720810dcb00035880060800c0b002c5c8004080011b12e844803c07521c005c54a88c009012fdfc0072080036d12bc0080be359934005001a8ac027c46afbc005e2f9bb00012d46124003608001f30399608006080008b08001d314795504da08099fb0004e0803c12f0a80062080085f0bf75c800a08002ab026430803208094a5004b14800a08009c7035598805c080e0030009a080580802975015450812c044c28005a080059f003264800e08053230015088060,
  0x35f08005aa467f4000405d2ac005a08016bd006438800c10a40000680824ecb00025080180804087020f0081f0047ee000140803ffd001f788028253218006e07e94c003a0815d490006a88056080044916c424822008003fb0c794480f208013ff1a4e68805e35c2a4009601c860002c4004180010080009708e6f8807238b464004432fcbc0136080262707d73081f813a22000b4092bc8001a080055102ad3c8048266494008a080041b6432a0801e12c94c007008023090e193c806e1b3d88001e08005d500fd3c8034080540d00041480860801bd101046880347372b00032079054001c080a8e5000a5c80480e23ec000852f054004602362804c87076b8003e082376500054481080802fcf0a885c800c080654b000604800a0800377004b00807a04801400344a994c000e083d9f100005880420843f40004,
  0x85c411000110800a080722500303c8098080e6c000c1665bc0006081d1bb0011c88028150b2800140800f59001330800a22d7e4003803a7cc00101e60cc00482dbafc001208002f9080048b00d369002008009a300279880341ecc9000ce078f8c043008081190006e4803e08029c301a87880400809eb30001f8819a0802dc7000b5c801008009350025a48018080099b0018e4802a0800761caf260803208178a300058c807809276b700001480d00800dc9008814806e08009a90ad1d0800a17e59c000608069c10005d0800808f2b73000020803c08005db007118801e080e71f000494808e04d9d0005630f0ac0004083bbe70002dc802c080031d0d81cc811816b77401b80c004fb00000483941cbfe40018080179b003ef480060802b33011f40801e083435700039c802606abe80076080109103cb0480480334d40026b9b4f000961e079400647112f40134080059f062abc8006,
  0x3fcec00069d7498005408017b3181c60801808037030025708028673320005c0802ea300651880280800af300a39880444c44500160080042d009ab0804a0803cdf006b8c8022498a08005608003a900f2b480643367a400c6312df800da0800c412f722c808e0800907002fe8806c08ba10002c0a073b3000008829a151e7c036a039270000e46cd9c00044ccb6c0012080160709f1c8801808001fd23cbc8803603efac002c08004550046cc801c0583a4008a04fb18004205b4f4003c080026b00b76c80440800233019dec80ca05829000440829f93000bc8801008767800380800133b2f98880420806d2700687480300656ec00965b7998008e0800df300198c80b40800cf700c77480a408bedc08f25bb3a8008a4652c40014081b7bd0000ec803aa89a0800300801163003a0880024b931c0052514d400038,
  0x80020908005b300a50500340801ebb0306b4801a0800097080010f01fcc100120803f41000994804802c4ac001c310cd4000208efd0007604959c003221c68000240800fef099fc881a23a0e540198080024100747c805a0800fb50ce130800808000c108002f5017301001e02ec2400c408001a300a47c801a080011b08001250167d9000a0259a4008609cfa2700000882940800241028fc0822002928001c838ac900024217848000e04bbbc00360845181000260808408c9a690000288018126668000a08007d3005bd4805013769c006a080d4830001e0803c0802029003d68802008003f507757880128e1cb40040080cbdd0018e4800e08009ad93b2e8801002269800440867b7100004080a608063d9000eac800245d85000ca350e8c001a0a550801603000005869c288078080015106ae78806208003e50714d480e8080d469000a8c82600a622c02680532bc0120055fbc0020,
  0x807a5f00258080147804d800a2080136901fba4803408011d706b28c806243f7c802a4068ee0003e080dfb500049c80720800e21005540809a24f954005a95b00800420209ac006818364400160867b7d0000788228694ed801aa3fb8a400500800bfb11a66480ca0801df5000f0080440ccce8006408021e90204f080ec08008e10442a8806c1db90000120324c4003a038358003e5e1dd400fa4eb178003008007b509a4b8802c08002b300a4c0803a08035a1000bf4800808005e70032a4809a030d9800f208018ad003fdc801c0800869004a6480560308c0007808013d9018170805a080458f001774802e08098dd00dec0812ccfe5080050082e8a9000b38807208077710109ac82402fac5c01c0080085900fb1c81a0a1384c00164c4c5800680800f53002d88804c275f10000c0d5fd8002021a2580076080019101941c81b8,
  0x803e4100052880cc0941c3b000030804208111e5000b7c800c080177b02da44800204d93000b80800199013c808024641e68002c08019450fbc60801e08001a5551d9480227bada00024080360501477880d802c1d80018100fc8002409b970008c080121f01c0888154036b70001a082b9f90000dc804801d2b400461334a0002a080334702a63c800677bc80000c1e00a80050124898020408ff04f00004085c479fe6801260cde1c000a597e58001863d668004ea3974c002a0800eb72dfc48802608000470c3794802204bfd8000e062f8c001603d860001e08000ad2003dc80321c37c000040800d134a03e88054080d415000150803608a8340032080001733a34080120e8094000a95ca18003005ef680048080478900a0c8817a141bf400e62af03800820800c9557ed3c8002bdcc700028,
  0x80020b11404880420800469003e4c810a081342d0005e080065f82dc030a08002d71203c0817417ae5802120800371080049d010b45004008003cb02994c803c0800ab5016c2c80080812fd7000c8c801695778000080800cf10203b08100082e975000210814408010bb0020b880980828651000298801801afd8005a0815515001364804c0800e5900ffe480aa02709800b817c2c8003e95c98c002a0800f6b002c488088080be21000408804a29104c002808010f30013d4828a01c720002a08119e700118c801008007133648548002137bb8001e080fbc50007ac80e8080011b035d0c803201de78006a100003b27b76c8072080035b0d4a00804a074fec021c96f044019e2db258001c08000f104c2c080181b7b30001e0813d8100186c801ed7a4c8001a0805b670248ec8034080055100f3cc801401b68c004605b398014008001990c26a884680816fa50000c8801208003c70573748016,
  0x908c880110064598017e0800ce516c47c800e08002cf0060b0800c08002390248d8813608295670001a4826403e5140038d190b400ca0808c7b0021c080de0800f290b2704822e08001f70720d880020d8db40060040384000c06dd44002a080366b002c9880420676e4000a080006503bd60802c08039e500668880247ec140001e080089f009514802ac2ddf0003c5c6548001623ff04003e2a2870004603fabc000e0804229001c8880280807993003d3880d4080010d08002ab0546510172028cbc021e081cf370000d0815608075f500f34c8064080115f002eec808008002cf018ae4804e08002c50053c0812608004eb00854c81fc0803703000a2c801e08001153897c0802602939c002a0817e87001ba0804c07012800020816a77002594801870def400240800b6f00463c801608007278e68608006b90934008408005ad0f3ad4800826e46c001645d530000c,
  0x1eb70006c08002f5482808800207b0dc005a0805b9702ac80801c654708002a022974001a348ac0000a01f9a4002c4c1b0400be73024800201f3b88000608000f115287c8070026ba4002a0f2f2800240800035080006b44acf1001e0804ee9010c5c802c080029301ac2c80c61412f000600804c010038f081aa081567700085480cca1b36c0010960ad400600564b40018c47a9c004208014a12de5b0803c080136d0144d880480801a7d096cd8801e08101270003b483c80800ed50025e48252080e7c5003068803a10fb54000c05bb9c0006031560008660e7dc00300fef3c00780800be900425c80a608002e70800305030169000210633c0004080312700e004803208002f9099d78808808464800503047d800460828fc100030c800c14286c0014081f943000694800a0807b4f005a48801e08001f708002f505861500420800151052e488138,
  0x485c5c004e080049d11a908802e084559900006c80480800c896293dc80cc08001c101641c800802cb2400e810404c020c080476f0014bc807c1f91c400080800133013b14801e08000e308000f10121d90066079bc40034080028308002ab01620d0050122f44039408018b907380c800c080004908001d3148c2d003008235c00a202529000302663d0000e081b1c30007b4819609b7a800b6080232f001dcc8006649fd0000408e9339000018806208009ef001d74803c0800971001fcc803c080026b01381c8094092c0403c2082753f000118800404b0c0003801c610005e0858fab0000fc80621115b0007e86d9ec000cb0abbc001208f2d800040a48b0006c080118100a2a8806c08005f3b8fc2082de08000c717b7fc80240832da30000ec8024920884002850e4640006510c480012080035500d83c800c1436c40090099675900000c81b2080023304f5c884b4,
  0x80d1b10010dc801c080358f009984806204f5f800040dd340001408152ef000248803c0800425186760801c0805ed9003c78802008087350020c8808e4175f40024080c8b7004a4c80540803af30624fc804e026b80000c0b1ca80074083f39b00028080d20263cc004608010af0dcd7083c02474d001b208063b300082c80e208059f5000528805a068a9c017a654c0001da0808ac1001e0c802008025d90006dc80047401cc0006039138002c08159070001a080186ad3b0000c080142f000cc880362749dc000a081d9ff0000d880147f40300028080307d0046208020080124130e4e080841bd8b8001611a5f4001a430238011808043f1035a4880bc08001eb08002e7022ff10060022610027012b270038a0ced4401a201ad4800840800c2f0174f0804a0800d2d27cc2c805408019fd009d9c80462cb5a8000603dd04002a060e2800c2,
  0x39528003201d93c002441dc8c003008047830368d48006135cb0005808001b101b66080c802cc50000ac03f2400020800139192b688040b08938003e3fae44001e391c00000a08000ef025044802c0800cbb014edc803c08021c7006514805a080106902f94880040805dc7019920802c0a7d6c9000008803003c578001607b6cc0026080d27f000230802a08030b905114c80060800e35315a30804008004073d9c50801a0519c4002215eda8000c08069b3000cc0800e0d7aa400f608000b31c1bb8801204e2440064083be8d0000e48026080003d044480800c08000f1080048b0109d9001e08027c50061cc80c60800a39003020808a471c2c0222080d5b50036c880940801c4f05b9e08600332b20001e0800853029ab48006080031d0800709004ae9403cd5f7e0002c0806ebf006da88016a656e4005090241400225ab50800060801ae301a69480a40314ec0030,
  0x800469292508802808ce9800240803f0d0299408038080085f2b5fb080280f3d80001e080eed5003b1c8024967ecc002a080017f064c688062b03a74016c7a997c00060805fbd024900803ed23d4c00580898dc100003c802c0806a69020614841408077ad00272c805a08000a73271a0801e0803701008a8c809a08010910326108006080957501086c80900800f6b00561c802408001df4610c48032a8e608000a06a74c0108080026b06d8cc804e082c111000078808c0800427047680806c78b648001005ca48017a02c28c017a05cee00050080008b1dce00801848a6f000e40802d49027868803a08004092c61cc80f0080872f003ad48032080be93002030810242b94400481d009c00dc0800371080045d00774d006c0800e270018cc804808011c3180024848c080025f077184802c2dd41400228e91e800564e1afc002a1ccd98006608360310004dc81b40800373332b8c8006,
  0x8004bd6f8de08004080510d02aca8800808003c7080040901731900720801d8908b834802e338538004a0887be700001c803a33de00004e0802479014a3c801408018850009ec800408934c004201ea50001208005fb01de74802a08004a3133b488032080ac930048bc8034094141500000c802419e1bc0036097ac77000018809e080443f000974801c08005150035948086371ee804cc02256000fe08007bb0ec53c8040080521b004c448024091aac001e02f520008c084981700005880a850b0280100100002908000b31c2499000e601054008404373c00a608039250408a880f20803145029f3c80e403e6fc001601e9f0001e0801a2300e604800c08002410208a4802408028df00279c808c03046c0016242e500084090a6b900001880321c3ffc001008021af00477c8032080095f0762a080fc48f15804982118380010037188000e0804fa9007ed48016080808f012390805c,
  0x80038f00f864838a080139308448080140219680060080ac39002098800601eb2c0018080e7df000e84804208009a90024b88016053364002a93c468008a08024d70006fc803e029de8001008011a1008e088030ddc118000c0802ccb04d490800807886000723626a400781af3a402640800b650023e480040800a672c922c823c081370f00080c80dc08981401c4084a0d100022c8034080078ddd6b4480a40a802c004c0a5414004a1843a800a60801a1700483c80260861307000070803447b9c8001401a44000ba01d114004e080efb3000310800601bd84001c5328b4000608011fb02a960808428f0c8000c7944c0001a09b951b00001c80ac0800241009d4483c2080433300c7f080106ddc70001ed802040024328a640060080028d00945cc22a0800761002d0880780800551004b98839602b3640058087125d00012c8026,
  0x786d6c000a080077300ba0080488034f001580298c001e60804faf0004c480700741b400120800dab007530806808004090048e0804008001014f82a080140800b5100b64880040807ce500021080120800053080019119dcdd0066041880003e0969640058022a1c005a08c53e3000060806606c2f400320802b6d014770801264933400600802acd00b4bc8064080005908002cf04a37d00d40807c670123f482e2311b8800060fc85c00b83511a400183ccc0c005601a5000018080035902989080340800e2f001a88801808027a7001698803c080009d08005d103b7c10024050ce800180f4548006e08065c502320c8022af5b88004201fee4001808058970019a480560d62f8002a08000f106dbdc8036bfcd38003c08017e9027590801c0800a492cf0b88020123a48004012760801442a8c7000c8d76380019c080100f0041b880d80802351021f488282,
  0xd1448000c3bedd0000c0800ffb0071288062080015d00e0b4805208068ff002e50802c080685d000698800607021c00a8080169f00271c80106e6b1400788132040048080009d080038f022efd002a080406d004a58803c4d0b5000dedbef040240080027700e48480e408001150aec3c805050c89c022c198504001e9c95580168159cd801020805215000a44806e08005d1019888805a2ac5d400304cae6400185ab4ec00a878d8bc001e06fa88002e08364d300009c800c69cabc003208046090046a0803a170bd4000e08240f7000250801e080145909332c8012080166d005d70805a080035952d6a48012048098007e0ac5040006080c1db001130801c091aa27000018801a94423c011208001e76540c080e00806fe900218080e2085a53b00024c836808ad7c00362c7c8000040800da3001c688018080ce15000cd880026c29d40018,
  0xa7ee0003e298c0c001605b90800300800a1f243618800801bb98002208002f550ef8c801e08196e1001278801a0817b910008d480180800fa3020f1481300611f4001408757e10000ec800a02788800540514e0005caf3fb8003c01a65000240800ffd33baf8862205bdc4019a0ff0500054484c18001c074070000801c840004008002e30117c080d81284f000687516c00040085b5850000c0800c1efe88002021350800061df294005a0801c991b61488040020fe8001e08005db036bc480961e8f4000c0034140010e4d697c002603aa1800120802ab9002cec801603d03800060805cbd0004d48050196654030621ca30028808000c7080010745c2c1024c08005ab0087688046080127d3e1f3c801a63536800300a067d300000880280826063000d08803808078850135b8801e29f3d40052,
  0x11c49000840de37800125d6354002a0802443017070804e080494500a434803e08026c3007918807208127b70003c48010088194004405ac740016080184d0373208036082d0f70001d4808c0f693404d40800101078244832403df34001c080373f004cbc800808006f723b2d4800a080af4f001770805408016f9076f0880062af06c01160f91300028100006d0d9aa0802c0a40c8004603021c000686c970001a08013372a9bd4800a08008e10b482880aa2f94ec00046b1d4400381f793c004208002b301d218804e13a4a400dc0812671000d14819205e1a001ce0800b5d19658480121a63a0000e1bc58c000a02c070004e08168dd0007ec803c026154002608b327f000050802a080115f0028c4802403570401fe02c938046e0801367000c64800a01d77800323720c4004cb1ea3c003e082274b000eb08118,
  0x5311c00420800cfb001658810608d9a59000024800808d2485000064800a0800ad90a336880cc080035f00a2f0803c667ed8002c08003b305de00805e08018ad042ad4824669e8680378080dda1000c1880300802e1f0005288002080008b08001010ba46d00120801607009c40800a08003d152efcc80360801a21001140801479e148012c0800abd381ac0802e080de9d001eb4801408077b900076c803c08278570001048046043f080020044df8005810a748001e9d8e4c002a552bb8004407dff0003c08018351af018800c6caba0001008003fdcfde00811c0801b9d14d338801c080049d00e1f088280399c0000c085c2c7000078804405b420000a08cebc000c08005b3008afc803208024dd02a710805203bf040002080044300975880f402a480001408098fb0018f8800c0808e7f0008c0801208037ab04b70c800c080abf100017c80340d1b5c00aa4ebfc8001e080154900188c802e,
  0xb90f0002a080396b00338c80060bcc300088a4aae0002c082ab5100054880d20804193008d8c8106084ee3b00025881d608001eb295aa4801c0807f430095dc804a080085f00202080120800161115814800408002e347d65480503a4be402ec0207b40228080018508003a101565501341a35dc0024a98c1c000408408d3000174800608015830aeac8802abcfe44000e080002b0a880880b40808ca7009610801208002cf0053b48048080975b00019c803601a330006423bc6800ae0802f8103cb6480ec467974001808b271500002c801c04994400363df260004e2c93c400140283f4024a032478002a144d44011c08ddcc023e08577810000c08050080003d3f8f20801801b550001606b934001208001fd013f20804e0810bd70048e48008033b0c000c0800e1d0274848034138c840030086269f00012c825a97c060008e080486d04353c8014,
  0x1cf4dc005601de4802920800a399f3fb4810e183c7800603e15b80014080134328f490803c1f059802a60cabec0016123e40002c080bb9d0001e8802a0800b5d030764801c080719500027c826c0801ec50c5854805208009590596a0808408028db081ac8818e0800f5b000f14800409705bd00000c804e08002cf7117f8802008f1d53000038804608069c5002d9c8038080130700b1bc800c581854004c0800665013c5c8018086784001a0842e170000f880b8080059f5215c8805664147400280803055089f4c80ae62dc000318080015b00c8d0809017a090000e08026270829b48046080e7f100010880080808dd900d3b8803c0802b7b0cb48080280800c0b13ddf0806804c16000120803cbf02ec1c80e408029210240f48426080019901eec8803a08491b70001a480260b847800b8080348b003ca880603f34080054c87930000816918000220a0764001827b9ac003e,
  0x800e7d5dc2b8801e083c7f70000e4800e080075519a530805808004071ae1408030080d08500396080a40801867000bc88024235990004208593c300002c800a08071510014e880140800f0b134710809a0809f8f0001d481142d02c40432cca6b0000213e55c002a130078003c01ed0000160800577005ea4804e0800409004b48800201f5c4002408035ef03b3bc80360800e71029480807c3c6a08000e04bd6c020e0809bb1000c9082ac080465d001d58805c080002b0d9040801c082ba8008008004d511fe18800c0802e0d016e10801608003350c9e4c8030080069d4c7274803e031fb801140871b3900014080ca080e837001b54808408002ab783a2c80260801ac90077688042299d7c004208058970007f080ba08a03400be080dd9b0001e0801eda541c00cc429d1400e014db8400360800be920f7a0811408000b314957880b808002a133c07880120922a1d00003c8086673628000a,
  0x3e284001608002e3005ec8805a080003d056ea480321311700058080321d02f160803008000a38cc5808084080027707c6388030080007f0b47f880c0080004f048798815c0803ad5001fe0804e08008050dc9bc828a6901d000600921aed00001084f201e67c000a057cd8005a08004fd01e5dc804e85453800840f81600050080050b0471808022b26fa400780800b650021cc806201bbd8000a081b27b001ee480140800557031bbc801e085f91d0000d0807e0802987004514805e0800ef9001c38803c02412000447a4bf8005e1d5f140024080007f0800281036ccd0008095569b00001c804c0802bfd000f84806029c8a40602080474d002ed88042081bcb3000854800487306c000c080015101539c8002080138b02ccc0803a080514700927c806c08039a100063c807208007c90413d0805608013bb214f9c82e6162ee80008081b60b000a188036a0fd9c0012080044301e0288048d673480010,
  0xc91383000004800619026800221edac4009c08003770094bc82780807e6700044c837e0800bdd01240081f210004e100cb14802e09864000180800a610204f0800c08001a3306468810ac5236c001e01ea78002208000170dc23c800804a89c000c081b9190000d48010080aac5009f9c800e0f0080001208a334001008000672dd88480720809b590003188012080044336ef348002c34a900082510e04004e0800cbb001d10803c0801ecb172fc88002134d1c005208000a70ed270809c180000b4ac928804808067370002e88638cd6d080054080110500395080340607980062a1c1f4006a087f3b10000308006080ad81005c1c8078a73fdc005c0802dc500ebfc801e08004c10f6b20803c080cb09003628805a14f2f400b208004bd08006230031b10134080283f0012c8807819fbf8001e8e8854000c0800ae5051ff48018080c15b000184800437a784002a08022f70116e88002,
  0x802a73000c4880020800a9f4445cc80180801d87006e74802a0800a7b7a34b0801608018d1008484801460082c0046061650009208030010024d480520801f0d00ceb8803603b82c009c46b504004a080cea500071081200800617080091d002bf1006acd362c0024150ad400300aebac002ab752200030577980000c576768002619a86c000a0806c7700f82880085c5fa8000408001fd1ac1f08042019e2400323b981800b20800397007674844408004cf1bd53c82760802ecd06a3b0811a08000e901ec9c801a08002dd004e88801004d958001e9c41c4004401bfdc00420800313023f208010027b400056327f1c002a0e3740000c0801f9d002e28802e0822db300030c80320800a67035d68803091dbe8005a0633f4000a080008b07e9c08042025d7c0032056c18003c0800ffd07d9e080e469d9e8009604402c003c,
  0x8000e903e8648030372dcc001018b01c00180a807bd00000c801808c810100008480c6080083f42b058803e08815cf000044808a06a798006c0496400006080179b0085dc801208025190f2110801e03c5a400640469bc0044080671302209c802a0d60700070030c9000124f1d5400fc07ba8c008a0800c5b1401608002074674010e08005b301a2008148081e63d0002708378080044947ce808126085ad5b000174824c4bdb0c003e57d8a000040800cb52a574880740801529030770801808002f9016c00800c08016db0cec4880640808843005be0803e077edc0012482380009008036110009a0805405c228003608008c3002794802804d3ac00126fdb78001208003b91afe74800205f410001c0807b5f000f48805a031494000e080235100249880c6104e4c05dc0800083080019903cdad00581f7274001805f31c007408257b10000ac8022,
  0x4f2fa8002a220be4001e0824b9b0005e880900803059000b88800c080006d0c9090802a2e659c00a208004930a86a88056080430f00260c801e080a7b90002308004415968001a080739f010ff480c613692800642d7b60003c08131e7000798811c0800259081410802a08016f902ca8c800a13b4f8003c080012502c0d0801a0598e400040dead40086080246b003ce8800a08002f9055d64812208011e7000d1080100484b0001a08022db02272c800a0ea2b800660806faf00fd2c8470c4639c00340801273005a3c841a08025310106808048080c30700021080267cd8dc009a08001f701d0d0801408527110001d88060080833f00278880289fffd8000e080121f035bcc8028087533b000144801e0800e21037890803001d310000c3e7d38002c084ac3f000440800c082d3eb000668805a14f1a4001e08008ad1195b8801e080b821002b34801e9b654000640800b030c13688032,
  0xefbe00024081d369001338800876b608006408004bdc52980803e02aecc0004080076d0278ac803008006a302eb3c801a08025ab017f08808408b58e90000a0800c036958001e0801e710067648034080444b00a3ec80243d377c00022c02580060052b6800a230724400220800c770ee410804e01c8b400b69b8798006a436c1401f8235d1c053a080384701b33080206a6f7000240803cc70060688096a72754003c14693c00160800dd3001db8801a03b3ec00540804f9100ab1c80104cb8c400024d48d8003a081564000e0823743000c38803a0801ab9001dc48174080287500108c8002039538001033a51800021a797c00c4080041900b4e480028e78a80084080b40b0006b081200800359564af080a2b36284013688b7e00494080033b080037300b9f9006a080040700e8bc801404561401260cb6f0001c,
  0x8181670003a88080428c78005208000fb0120cc8014027ee4003a080052f037d8880d2080028d01a19c803008000e5012174800208246050001c0801c080075119cd2880444ead80001673224c00ae084528003208074410005bc832801ab74050608003f500cdd8800c0800053599020802a0810a71003a64803c05618c001208d36a50000508078080033b0bb9408048080076d0031f0805808000890800425059101005008001750800185186461001c0804e190005b88002080155f0076fc80b2080003b08001cf2d4d4100420c8c3400860805cc30008308016122f64001e8b7dd800360801915081bf48006080ada5000e10806c0817ee10001f8810e0f1f4400320800ddb02bf18800608d4b7900004480282274cc003617871000843e28a8029c08010e70051708106086b8c040440cb5c00060801d69004c10802e0805f7b00506480660623e8000c0807aed000210801e08008f9012e04801e68adc8003c,
  0x8074ab00baf08014080800f000418806a01a43c00b60207b8005a080032b02733480340802f4d00098480260801169000f80804608019a300665480320826315000bf0824c0802bf3002b4880f40800b99008190815004f470024c0800209007fc882b801bb28004a0805917004c9c803c08003fd507794802808010f300af5c808608004a9ce2300800a08278510001448056080146f056b4080162266a4000e9ce5880006d6207c00dc7cf9d4000c01fca4001208029690541c880620801039045c44800c0dcb2c00300800db72893c48054089991f00002c80285907fc001a0809b77000fd0802a04dd14004e0802803024b6081180800e5905379081040f5338032a1282dc043e0802e3f0015888006080059f6d8fbc8028073c4400121afb68000606b91c008608001330170008022afa82c006c130164002a08007ed21e070803204fd9c001e085c59d0000d08034,
  0x8001b1021d40801c45c46800144be7a0000411f7780042081252100087c802a0800a6f018600801e04895400140801ec1001fcc80588514e400de08687ad0000f0806e08070ff000884805e080288100b8c8805a08006a300720c80fe08001c909086880de08082b100076c830608d16001080802f2705ac1080220abd14008a08000e93b4b8880bc6cbbc002f4176b58005a79cfc4003a08091bd001fb0803096c990001426b85800040665a00006080092b01cc1480441073140022080e8310004f8809808000b3080016f039bc90004080fed70006308084080071302e1588050080014b5abe788012080041900c2848016080bb97000438806c080008901a940804208005d50035c480ae080071f007020836c5316a8020c08008ad003eb0813208093950001dc811e06027000862817a400600935ef500001480160800d87001a28804208316330000e4800c08013ed009f24801e08001190d72808018,
  0x8030910062348018037a040014b86f6c0024080195b01ed0c8034080a2bb00033c807a08004e10087b08238080094309d68081d4d64ef80014080f6ad001090802808002517643a0801e0704f40048311cac001a097420003431be8800125bedec002408013d500b67c806e08249a10001d080be0a5909700000c8342080159704b5d080f6088efab0000848078082ee0d0000fc80260b096800121b3014003a0800f0b001890800c01a74800120807af90029c4805c7ae3c4001201d5e8009608974350000448006111c2000240816b49002698800408017c902379080080800935006340800a09da6400141dcef4000c080118d011d1c801c07b1d40032080033b05e43081ec0698c80018196aa8027ada6dfc008c033a4c00602bcf840048c64f94005a080358f001018801c080dd69004500821808c57001c20423a40006,
  0x8001250a4370806c7378c80020db8818004e08001b1008f84801e0800269067e80802808030d100bc70807283054401322e19b8001e0cf06c006ead6e70004e0804e8b00f19480220864751000030805c0800d2b00119880600c2df80372a49bdc02c2081bfd9001a70802a829254003e08036590020c0809602446c008a08001af080029302da010082080e4b50053ac80a8080277f063cfc801e0d8870002008003df171f1080180866cd900010080b2080707500687c8038252f8c01547517c400200801e4901985c800c03914c003a499878000c0801d75035e2080c008004a924b2e0800e0802b3100835c808e03f6d800a4091a9d700002080220808fb30033b480d80801c2d00129c8042891408003e08015bb0028e4838408010f30067e4822e0817e4f0005788036d156e400722cdec8005e08048ef048a5c80120800f590037c88048080148d003ca8800c06f7b00042,
  0x8001190372c0801404d63800060980fe300001480a844227c001808fff29000044800c0803fdd002be4802408069e3000c448070080747b00bcc4801a08038c501a8188028080abdd0019988020080bff3000a7880de6771dc00f60807dbd00692083e21ea6bc00063a6b9000560801f4b14988480300802da9000af4810205aa000028031a1002b40aca7800d097015800802372c8001604392c000c08004a31211f4800c080ca7f0002ac80064b6540003c01a658004a08028750363f48022c8a8d00038bf828000f0bc5120005e03426c011404fd34002c62e3fc001e080061713e1a8802808003b3080041b00c9a9004810cdb800485e7118000c50baa001e808023350156b08244080a5e900484882f40223e001081420b00024080025708003710284b90002088a54005414b72c004e080008901c6c0800c317708001c,
  0x100003d2d98c8805a08181db001814803a026340008008002773f9f40803c0a07c800160283d4019e08001f300b8e080b403664801d608001cd179f1480d80480bc01725d60d800c808011a7012ef883040338a0000208106bd000ae4807208028df0084e88034082ea030000f08036a3ab440014027284000a080059500b2088042080033d004efc8078c8fd0c007805dd2c00540800577cb6fac80560800b030014f08078080006b8c0f0080a0662c4000c2098c1b100001c803003b23c004c08040b1002d54800e01d708003a4369bc001208009d901ec9080922ea27c00040800013080001f375e0501f80820c110000fc83900804d4100456c812608222370010088002cf39ec001c0d66bc002c080146f1af474807608008e107735881d405292000560800e35001ab48024080006b55fe74802203d9f80078080018d039b58801e0811d4000e08094c30008e08010,
  0x3be7c001c77def4009803958c0010083b4b300006c837e08002810666a88570d0e2e80024080274d02c4c080b6081f2f50000c480284d136c0008032bf4001608010c900af3880201bd1f800404fe5b8000e0800859009d0480e858cb0c0042dad978006c08b03270000c0800c068e98000ed74f1c000608000ad064f00801e1bb41c000a080112d16f170800208005990066dc8042081248b000f088046129edc000e35bb80000608017b9000d64807238cbd0004e0802e3703684480c6080628d016318801808084610018f88198080036d84d7f8810208005a70032fc82d601b838032e080032b13df648006084e2d1000030808c0800a1310dd288010080004f04bac8805a08275870000b480360801f6701fc38807804def8001a0e9bc400400a0a97f00000c801801f314001e084e28004a080f0c5001eac809608023f906a9e88058080e0d70001688098,
  0x90ad61000018805a036b4c00569a041800a60b74ec001816aba4007a4395680078080041903a7c88562081e20500027c800e1d8d380042080e4550021bc8024198e240004a07eec005c08088910014b4800c3dbacc0028080d29d0017f480e6122d88003011d75800040804bdd000cf08024080a4b900043880120863cc10000fc802c080ff0d001a9c801e9e5f300016080015d0423b4801e080083300ea48803c02bdd000ae1bc8640084b6e4dc0048269de4000c0ee2cc000808028db00287c806c0809fdf0004c482dc85d9cc03640801025235adc815e080317f000aa0806c0800269016fd880a604776c0042100000db96dd8802ca453a0003608025b1004cac805208051cb0004b0802c7962f8002220d114003208003b33914f0800c0800aa90196b8801c0802f75016c80801a2327a4000a0800f5b00f7c880240262500002,
  0x1726700046054474001e5f1fd8003c41571000020800f6b003e0c81848db9c4011a01f7100132159dd40048267f0c000c02e53c006e076ad80022328cbc00147669f4001e0800cc708fb00800408035410580c8801a888e5400de04aa380298080b2b7006558821008000ad0800283161059013e080007f080059f03d4650014081ca4700044c801218e6300018080007130be4080100800655005220800e08040b7002f3c806a23e2f000140834069000058805e08001c94efc0c803079dc04004a5ff9680184080006b0b0910824608013eb012aec802c0801ef700194c80180800b1b04e9f4808406b534004c1a62ec002c12e81c006008021b501223c80c6172c78015608085eb0044fc805e18bf70005008015bb0419f0825c121638000608009c7564f0c801a080004f1846d880040807673001cb0800808029f30023e080c40c12480090,
  0x8000b5057c8880400802b6902e788800e080217d0123ec80360801459002dd0802e08035bd04c65c802408028970081e4801808068bd0022bc802a0448680020041858007603fe9400625d099801a40800d131179b0815a0cfdd400727245a8006625fb0c01b8af9a24004e24a060049e0800b5113b8d4800a0801475006630801408005290488c8805802d1980056080383305ec6c8046080124701f9808030249120001e0803dc901b6cc80089ee0e400188c1674005e12d3f800060800125080020900c475002405fd84000e0821e4d0001a8802e080061700425482d801a1a4000403209400500be33bd000004800a08004c7389f10807e64b4a400720f0990001a0800a8b2bb6a48078afa7dc0070080a7b10013ec814c0a37fc037c0802d0700606c803208065a100b578804e033c14000c04b91c001c05fa6c006030b034000e,
  0x80bab500039c8036ce4450001e080076106f2c48212081531d000df0820e932f040024080003508001f307ea2d002608066e300fe2080400877b7f0000608026080026500aa14800a080002515f900801e08003fd00cef4803c08003df010be4805030f0d4022e2eee5003ba0c538ef000004806049f00400480802e3f08dd24801e08005cf79a770800a02d654002cc6a70c002208cae0d0000608060a1af600060080002b1f39208054b53c3800120a2abd900000c802608029c3000578800a0803a790059c4802c08024cb0011cc8022080c02f0001988014080059908006a3005271002407c9b8001008023b104ee5880120800137cafc8c80200800071041974809a150e700060083408b0000f08090085a72700003083ba62391c01da094fc803bc074c500006d90c540012398a800016227904003208436df0000b0801c0800b8d0019f8804e02b1c400140f797c000a080a793000d208014,
  0xc683c800b80578e800b623353c002e03ea30006877eae00030080009502428080f008027e300bf208012082c4190000648016080658d00f8d0804e080001f15228c8002080337308ec3080100806e03002c7080f20814bf30021d4809420ea94050008023ef04447c809608051df000c88800a44a7a400382c97d4003c0803703005c24807e479320001608020ed09c924804e0800da33f63a880fe63c5fc003c080a41d0007ac8004080514900063c8018063edc021e0801279012a30803c496f480058080c51d002d48800c08007555e2a5080060800b15006b9480505c452c00821a4b40000e080a5d3001bd480466147a80026080836f000214818c0800101066d6c80423e1c10004cb0ea28000c081eb150004808026080bd5f00350c801c04bf0c0006129630007e0800ae500d50c80300beb84001a0d7fe000040800b57001c388066cc94440018,
  0x8002abc8abb880320801ba700a4ec80ea082b8af0001f0801c038598005a08036400d8080228700c2f4807a0404200004080040f004a5880920805aa1010b94812a071b2001bcd2208800e6187894003a081f3a900007880aa01e58c00306d033400060a0df8004c0449d000a218ff0c00500a3fcc0006a6c8200018026050002a081e4250002248042083988d00039880540845b170000b0802e02e7ac004a0801bd90142c080540800053032eb8803c19a8600004023508015608002a504ec2480e60803263002c20802e08007b507a27480c0096b9400aa3c04900006d54444003c01bfa4002e02e2f000e44afce802d8080098503180880523c072c02f483ab0400480802231000b04804e08004a30f4da0801a0805a9d00069480120800ae50032f88042b76cac002401ffb400720802e850017088078,
  0x712494001a08007450048888028ce1a68001e082b51300006c8006080052716cd7080140ab6c9d000008803a08007cd19adb480b40450b40012080046310c72880300803bad041148801408000b505d5e080720800445019d8c8070a10a9c00120800c9d00c138805c3b2e40003c04aeb80054086f54d000020800c083d31300011880043f4c800080233c8000d80813c5d000ad080520804d8300981c81ec01e50401aa0807f5b000c00800c22d5f800540801c131ad540802408016bd00d72883e6080553900adcc80f008047510017e48016789ba0000e0802ac500b314800a0804b6d016fb080080800517d659e080300800377006b80800a01eb7c007a03ce78009c659a40008808005571dd1b08012080003b6ad4e480aa75608800c604638400ea086f8a7000038803a080025f08088c802608536270000c8801e08065ff02092c813008006b9008a5480d808005ab01737c80b4024cfc001e,
  0x66a5b4002a0803b2305e38080080808a5f0001d0800c151d7800460a5fb40002080470f002858801605606400261cf550003a08011f5003f0c801e0803b2d025620802a4d78f4004408003c700e8e480340800b5d0015fc81140abd2c00744bc944038a0803e5700462885808a4b180036ae786c001a08034c900b94880040f6930003e42ef6c000408014750086dc8054063ef40006770bf8002408000530c98d0801e030c6c005605ee98007c02f9d0001a1966e400ae0802b4f0008e0801208006530188b480060856fa50000b0800463a5a8001279002c0026080694300bd28805a025de4001608001d3080044f009d0900ae6f9e0400fe06d0c0076e3070dc00461028b8006e080058100850c80e808023c506cc6c8030080219702088c803281c0b800d0092dc0d000018800208b6f9b000064800a2980b0002a,
  0x8001c9035840803ad6521c000e3af0f0000a01d514005a01fe18009849299800060801e0b000e2480ea08007ed00aef88004236a300054080025f038448807e02703c005a0801183023478805a0800fb3012dec803e08020fb012ae880783fcb6800540265f0031c0800a7f002058833814fa8800063d7f5c0004080eae5000a5c800806b39c004c3b1e7c0090081f5fd0002f4807a0800dd308334880300800d8b0011c8800a080004303a6bc801e080002f080005308fec900aa164df4002a1e45a000a808037f1000a3080340ac2a8004a080006b08000e3048b1500100812c6b001f448006080121f000f788078903cd8000805a65800160800e2f00111c80bc0807fb5000394803c08017c900376c806608033d306f68080220824bfb0007d488700937d4100000c800e0f8540006a1d43fc004e081e30d00045080140805da3000ba8800681376c00240a50c40040,
  0x8017410a040c8172292410005c089c4800120810fa30048f480b2043e9000082f7b60008409736f500002880ac080085f00bd0080260e185c04680825ad1000f7482d00fbd1c00160f3318004808041e70004c8800c0800a9f08e1d0803202c504000446983c0072038be0000208011470050fc80185b15ac004008017770711fc804208016b5004fc8802a10881c006c080ca0700018c801e1dbf80002a08000971160ac81740801c5500267c802a08145000080bcda0000c09fd28000a080149f259b84805008008bd02534c80ae0802f6f084ec8803c46714000042bf6f8010416d5100076080a10f00047480ea08d41d1000030815e0801ec100d4fc8270080038f182944825208044f9001550801c1eab18003682818c0134790954000619f5b8002e08007b501df648096080555b01845080420802fdd0031ec80320ae3f800b4,
  0xb0c97c01ac08002090134fc8030a1d464000a023e980042080241700573c80620809a8b001bb08010082090b0003f0800205eb1400487c02ac001e081ee17000080804c0800047032808800c0c279000cc080a42100835880080800d0f02a0288094bc3400008a81f7ec0222080024101681882760800a57007e9c81bc100004708000f1032d6d003c0b085c00320802bf9001be8807e1c2b8c0060080368b017cb4802a8fcdc80046080002b08000530613bd00081b2a4c001602c730000ca241b800720c1be4002c0800e6b05cc54806c0800565015a7c80b263cf0000d8080062300507080ae1b2964001408015b5014594809a12415800080d8bf8002a1eb31400422cd41000720804f250034b4800c615e74001201e2b00010da20b00068dadfa00052080067f00b2bc808002726c001ed29f4000480e2550004e,
  0x8076c30036f080560875e6500017c80b40801cf90007e480be08004d505a00080681727900018080636d00070080dcab4d2803a2340b3c009c7839fc02d81e609400064f2df000040800b7b030ee880263d05a400341ddd7400b0081aebd00032c8022080a6f100027080242b10580002036bb400480803a510022cc8030182144001e08005990464d8808e64b51c0012080b6470007f880440800ceb7973f0803c08015bb19dc38802203d62c002a0250e001b617939400807d1194005a0d2140000417e398000e080010103274c803608036b9000c708006080188509b3e4801098cd0c00b00800683007364801e080010737c9b880580805945004de8836832c5a802345ab300012c0a52299000008810008027af0505c88002088714001e080ae8f000658802e0bc2ec000206ae2800521e635400b4080310900da94803c,
  0x93a48000105ab3a000f0db6d800030136c200006067554006008010bb00e214808c08c818900001c804608000a305469082cc0b934800fa080a90700083480540c5d6c000e08000d308002a10160a1000c0809bf9000a78804e7479c4002e08009c701cfb0802408000e501a298800e081352f002834806c0231dc003c1d7d54000609f8b000400934d01000030803e0cc356b00000481020800259010d50804e08041330099d4805808003a1a293b480020a5640013808007c3018e308028037080003e01bb6c006c5e3bec00160804357033300809e09789bd00002c812c0801f4b00616481ea080194500ec58804e08014bd0e5b3c8108c59a3c02420237b8004208323270000d48106080009d87df9880480803eff05da388062859b34008201e780008601f6040082080023b00f9f0800e2bff4c002e82f4e8000e0b317c009a08003f10e60b8800c,
  0x81b2a5000184801c929034004e0800b23010590801208002590155dc808c0c77275000004803608636b300003880ca3c39b40116080b6e1002d98801c080e81b002490800c080092b2f2248805c1624000030496ee0000a0807e470148148030080059907b0fc800e08011a1028e50801c9f5058002408000fb5d83708048080019116260080260804f870004fc804001b99c00062d75d8012e0369d4001c080585500b49c830e0800a7b0580e880e8026898041602c954004c29856c003c059afc0008080125317eeac8066080028d026330800a0801a21002ed480320605980040afa778002c08001615c01408102080040f073b048036037a30001810f160000408006ad4910b8801e51d104007a0804eb3001708801e16af84002810758c00386334f4004018050400684d6a0400ac0806c1900335482101cc7f40204080161500e94c800e,
  0x1c236000320807907000ac480f0080076d00ac84814e02da8000aa1c2a0400040804a5d00867c800c0803ff10006e48014080035513357480ae1a77b800223dbd5c00bc2061ec003408004fd06d41c802608007cd0ad5e880347f5f9000020800c07001e4c801c0800347005e2c8074029714051406a1f402820800011080004f45fba101f8081892900237080147919c800123b35dc001e08001850092a880121af234007c080074b064c1480380824b6b00008c8028080130706032480440803e81008ac480060800119048f28800a0800d031424648012027e40001e08010a5020a5480780985fad000024800666034800e061d3a8000a36062400cea33f5800465cf8d400b001c5c400e20803871009ee88032028c6c01ea0806f1f0013b084beb86b94003cbfbf9c0004080051711dd8c800e02b8080006097e940006080060d00ec80801e,
  0xd1f64028a115e08005e082bd0f0000548002080006b08001a317b019001c08017ff0061508140034790012a080092b005424800207335800247eb050003c0801327207598805a08252df00043c8010080052f07728c800e0afecaf00000880403161e800ba080121d0061d480020cfa30047e08001a504b924802a080535d000540800c04c27800140800dff00c980801c080d925001c68805c2d305000780801741000fe083a05ddb6001d408322cf000078800c0436e00002087dc4003a080ebed0017b880083384e800121acb8400480808bff001dec801e080bcf3002be880360be0f81000004802208006cd047ad88020231d88002808023c501a83880321739b4007609891fd000018809218f0ac00c4084bf6100003c854e207cb0006a08094e100e3f48044080ab19004534802e07ec78002c022340001e0234ac000608038dd00243880460de0cc0006,
  0x6a48000422efa0c00280816ec100059480060815355000c6080e6080020b4fe9f4800430000039b1ed480020388d8001c0802ea300d050802a08202bb000d5c809808007611d0aa4807808014b70ffdc4806a0cef2800140379a0000a08051250083ac825e080002b08000b38127f1009c080089b01aa18800c08013ff190e00809e08003017fd9ec80120807d390005608006080682d01701480044555440092215198004208033b905206c802a1404d000a20802405001d0c81b412951c03140839923000164800a0c6a08003cc015300038d94bc000600801da5053200805a296e7c003480f2ec0056081a7fd000098802a0cc95c003a08028d9000db0803e06a3c400640800059080006b02e3ed002c0800b9918b47c802801d6340122081165f0002c08040090fc001220817ec3000d04821408000c77e6fe480020808639005bd080be0800b930078248002080fd31002090801c0801981001758807e,
  0x7e8a54008a08984530000f0802c01abe8001c08017d5218dc080440808d0d000fc880160811b15001bcc80f6080010f03d1a0c01e080013900ff9c801e02248800023c80d4008e081c6df0002288104021080007e08003d1003bd480360800fa10baff880100800a57004f688048080025f0935588096080116300bd24822e1be8e0004208004693d914c80f8033d3400dc080029500db6c818e08004eb08005d1004cb900960e6adc00640c88d4002a125a9000321f6c84001608005fb0114c08036080857b006ef4801a3cf220000608b81d5000014800a0806c3101b30080260800d8101626480ca08142000a48b082800305d2b4800c4080a28b0061b0815808006173346c0808e080016f080024b021c0d0230093ea5100003480ea082a9830000d08082080060d02ff348096080045d02e8c080de01e12c00620809737000a408022080364f000d4480500804cf300637c81360810b61000150815e482bf4005a,
  0x8f10ff00006080141225b8003c081199b000580802a2a1c0c000a081b58002c29a94000a2d86ae4003029a724001e0c51e000780819d870007708070cd7670002c08034a506ed28801e0800b470018bc804e0c33a00010110ac0000e04d32c000c08023290009d480587f3254024e080118124e74080fa0db9cc00fc0801b7f12feac81f40900f7300002c81a80802d4300216c81460bebb000120800c830291f4804e08b553d000050802208003df010dac805a080107b0cd0088012080e4230019a48026281f180034080002b16b000805a08073c1002a248024098dc4500000c801e04474800060266dc00443a1cb400d808089cf00a4a4821c7735240156b71ba005ac08012373cac18801c480b7000080800095117200802801bed000200800265080028d01fe51000a08008590223448002084c885000038803408009e3bb3d10803c486fa8008a,
  0xb1a51b000008804208014d500137c80840801cb50e0894801e172af0000a080153d062e448012036bb80020080800b0020f880700803d9101345880086a2098007c023f70000e0808b0d00ee6c803c01c5f4003c08066cd00343c80421655c0004008009f50039c080140806737001318801808010390118d8810007df880020080103f0787a88118019fc800c829db78059a04cf8400280627840008030af40024234be400045e047c003e58da98004e080a94300022c80c408005b31a382c8032261500001e095d7c000a08000a70324f0802c080079f016c78801c0800125080031d023821000c08036050014e8802a023f94007239efd0008c0800061042998801608017f30010a481344ff38400225a042003cc1264c8009008000ef92d408816e02e6d40186080002b0d1040813208005770075e4800208006c501725880b2080028d01926c802a,
  0x5f228001e04c9ac000404116c003885bfac00280e8944005408068d10021cc800201bda8001202e4a40060080501b00039480460806fe300f558801a08079d90004f4803aca79a0004414d4a8003a02d86407460817849001a188034969570001e08099ad00035480022d92b0000a087903f0000fc805a2a02b800ce080314300364c80dc01c764012e145bf8001603e9c40012098c76d0000188048080933d000b58800e08006831d6d7c803408002690210848020170cec00240803f5f000b0c803c050a34000618b8d800180802c770014d88022717c240002027130001c0c0678001e0800dc700188480f69f56d002fa035f3401ce254be0022e08466e10004ec80200834c3f000274802a0b3230008860f360000e08017cb1491348054044d14004208004ff01a9a8802408024c500f5f0800c,
  0x7a5650005408009a300e98880180a31b80008080161b007c88804808014e3043a18802a34e64c00900810b7d0051dc80720800355007b408030c80d20004006852000327ff5340036083a71b000650802a080780700026c801208002a5008b588054085e369000070800a0a7844002008abe6f00001c824c3daf7400820800043080073705490100600800409006fc0806008000ad03d08080260274b400c40808e7900261c819208cea5b00007885702ea9e80006081413d000b64805608005bf14a7f0800605201c002a28a590000c05b4a8002ecf399c00440d81f4002a048940001c080434f0005b8801a080359900095c802205b11000f208055d900292c80ca3ae0d8001208000e90240cc80780800029156e7c801408002a500dcb4809608003c701595080820806c5501b3b480020249e8008865c5c8011408003d10062d080cc02a22800860b38dc0132,
  0x7ecfd400640c56ac004808000a73580ec8020080082102a46480543432dc00e20811bf1003c90806e0803029000fd481c20c4550000404f0c800507c44b800de237274019e067c90050a03290c000a086e269000048800675c204001e0880e0002a08001a5080028701143d003001ff2c008408071ad00156c8066080fadf004e7880180800ab50805c880360811c03004c74802628ef1000580800b2d026b80806608005a701f6bc80140277f400b2081a0ff0003188122080f7870027a480d2080cd490004408004765b58000c08003c711cca080140af0603000008804c08000df151da080024d1574008408d9f40010427e6c007203d9b0001e0292a4001208009ad200eb080320802c69071014805208046030206b882f408000f10933008036080f0430040bc80b0080535d0021ac80a8080d1ff0048a4805e13a23803680342c8005e08013572367cc8006,
  0x8019450ca1d0800608110f500030c80960800065070ff880200800fd3003538801c0800097019aa0c0186e0a30001ad6db3400a0273e7c004e08108df0020a0816a08008f903a8f4814208458800f069643804b208024f7003b6c804203e300000c022618000c7487500058c44ee0001a2233fc004c0a28c6100000c802c08531c003c080745d0002cc8024028984000a0b884801fe080d67b0037ec803808028bd03b0ec80e80b865c000c0461c400720801f00078080002b123600803c18c0a800ce039394009c4d6fd4008208009890275108020080193105a1d080e205c66402be2f7330023008016e50194b080ac081a80d0006d880326268f4000c609c74007e0800b6500910080b8b1fa50003008000250d5150803008005fb03a6b080cc08008dd011bc8800e0801b37007414802a10c048002808097f7000d988032,
  0xc7048c0046080db1700021080140237e800b2085ddd900008480020800053030d60850a080013908002ab08879d0060081a3cb0002bc801201fd4800106960d800420800761012ad4800e080433901d75880544c5f8001c83d1a500004075c180002915dfc00c0039f04001c100004319134c80ae0800bfb0563d0800608111b30023648008081c52900111481da0800ac13c700080280801591262e308048080036d258ba0802c08d4c230000888024727e8000280805419003f90802408001912677f8818008315cb0003d8805415ce40001e16f59c00ba08016330015f081500802f570890d082c60bb4a401f80806db1000fac8040dbd2b400180800a6101682480020800853034c4080720842b1d00004481e40813d3300063c809e07f8c80018035be80006b78b9400180f241c00821acf2800380801e6d045998807801f1a8000c399250005208b8e17000084801e,
  0x80b9a100081c802a08030fd002dd8808c0f2740016e080042d00a49c80e4080051b089d5c837005259c000c028b540030c8d7bc00b00804dd7004dfc82bc09cdd400120800ed5008dd88060089eb1b0000d8802008010730025a8800a080027700c51c800e080064904d1b8802e08030230048e4806801c69400a60efa60001e03735c008a08019b50af2f0800e04fcc4004208018d118cc10804684eeec006e15d618004002f178007808001bb148398819a085dd4b00005c80d2020f000136109d4c000c0801349123e04807408006650226b480b408002c5027de4802808066970017ac819a0807db7001b58806c0801d530009d08136080059f066dec80060800301010938806e12f2ec000a0803c0d00ce5881d40801e0100234080620800f2900152c802208005f32ad5a880080a858d5000008800a0800137016b3c807e19825800540800fa71d4a508044cb7c58002a08039af011f24800c,
  0x12694000d6080047fbacaa4804202007000780832b0d000060806809e99000160721d4008609fc6df000008821c3fb1e002b605979c004808020470010d4818c08394fd000474804a0cd1d8009c08000ef1fd600804044f58000cc01d928002a020b5c0036d79418020619555c001e32156000520800a1301a1fc80540859c7b00011480028e3690004699a5fc000e080d4e7000ce8802210425c0018414e640060ce6994003e081b875001a1882a61c1284016008001d302af6c805008006830ce64480400806c970005ac800e0913347000010800a0801a11003f548168989f3400663da040013a0834b650000a482b8080477d00c9f4801c1116b400180804bcb0020f4803e1765780010080036d22fd5880180800d210a30088056528a3c002a080b4dd006b38804c3c033000206d9b10001e08e72ad0000148034,
  0x8003350698a080960459b4006617da3800362bf73400562d907000460abfb400f6048cd800200552c800ee08022f70148d480082d038c00d8063374001c080038f5fd9b48014080179f056a5c802a2c0728007808016f700a2e881c0070db8002608006233f6e5c80844dcef4005208002230a63e0845c08002b3005f28800e41917400720831e80004080387d0028e0802408010030906a88042080517100d68c8006370fc80080080051708006ad0048b9018048c32800a0100de8015208010e7000e9c813608003552180b8802a035b8c003208001d33795408064080269f007f38800208011f50b3bc4804608468cd000138800853415800482ff6a800a008589af00031880741eb3600078047d100280080d6550006908002bd92d4005808414f700012c803e5a6b0000161b88ec003608008f501cb18800203e0bc0012,
  0x8009710455a080a808004c702bc50808c07edd8007605a1bc0426080244100564081980801c090a2bd0802a085632d00003c800c9f60cc003ec7e4b8009449ec00007408029a7068fc8800608057890002a48018034244003635d4d000643bf5680044a425e00070068ac0003e1815ec00400806a2b00270c800e3b2228001208000fb08003fd01b185000a081ecaf000690803e846a9400300802fd10033a4801e05075800480803dcf002c088042080035b10c8dc814a038bf0000a86cd84007407c36400580ad694003e080039705004881780800277080035f00796901520c2780700000480405afe1c003c08224e900024c8074092d6400180800b290035ec802a08e6305000070801208001a326471c804201d068008408010a5110da0806c0809395000458801808004c7d2b0c8808e0347040060080004f080017b079af5003e3d210001f0080d8670001208360,
  0x95a29b00002c8028080302900447c80fc080031d0662c48390080061148b96480200c9a72b000004830c08010fd00b63c81c201b548000421df800014232dd80040022a28001e08004a30056ac80740873103000044800414e2240014120f7c00240928b2700001c80360804193002c508012d1801c005808000e5022eb480141b3124001608001e7128b0880f201bc5c0034a1330400f80765f400100801807000bdc80c0b83e5401bc080065500b994803c03df44002608000e30834b0821c045668006c04da8000b208025b10a302c822a876f2801de086defd00003c813408000c101405480060232e8001ea0dfbc00540802e1f083fb4800a0801f4b01812080067fff7400120800c0b066f90800869f0a000522eaa3c003e0801b7f007cc081780492f00096207aec00440804b31000c0480220812505000e28801e080492b00033c801e,
  0x80405d0009e0802e081698d0002ac8044035884000c01a0e400600811abf000154805a14041000e4283e28028e080052fc81b9c81c02b311c0054c27bac004a020b3000360800dc900774480108729ac00420d2cc0002408279cb000168802a0810601004b9c805060e5ac001608006f71124588018080271900157880140800089035a808036357b3c001c080045506abe480bc080049300751480040800581866ed480f8080c66500051480405e7334001a0801367006248804e0804541000734806617edf0010208003c70176bc85a40efea400f85dec74003c4340540046080594b002a30804e074ed40054080f7730009b4801a0805d050020688022081b15b0008c4800814c29c006408029bf01638c803008066eb002fac8014080269f00091c80a2080564b002f30809494015800141000a9900e020806a92af240008056444008808018850012e48050,
  0xdcb0a000de080087100706c8054080022d297c1c802e08f8e0018e029f6c01cc4e7764000208008a5001a6880fa080052735a87c800e84822800062b708c005829343c00840800ddb001af480301c629c003603d188007e2e347c030608006fb0024c0808c472e88010c080ae6b004bf080440805029034988801006e26800320803c35062b3c801808004c7021c04806608002f527d558825c08112990001b08258b600a0004211b7dc002001a6d4006608020290132b08088080014b00f780801804d7f000323df30c0010244bcc000c08020ab00078c801a083bc7d000080800c08009236306c8802a07418c0012048df0003002d2f0002414f00800dc0497100056081a34b00051481ead4fdf001a4080018d080045d01bcd9006815d258005a08001d308eb04800a0809bcf004ef0804a0801e2b01ca1480180a1a4c0006,
  0x2e9ac001808021d70054f482ca08003b3034f78804e0262dc0022080050b0049388006979e9c0062072e68000c0801d750300208034080074b019e4880a2081357f00207c803c0d3bfc00140809947000ddc80100800e5d3113ac80120800259b0bd708066080035b42390c80180adcf4003808007c902bf84809440dbec00384a79f4000432a534000c35486400320800449040ad880464ca694009608003c718489080900800b2d1274d0807e080009d08001cd11268d015e727a18024402ad500072080077900f5c4809208333df0003e8800c08008dd138b5080060d7b2400102e1ab401984994ac00a80800943010b6c807208001074c9200827208037c900526c800c08005c90a22cc80168f8a88002c080011b0f1a8080c4080746b001758801808109b700010880862b009c002444ae74000c0800e7d009b3c803408ae0f70000cc801e01c6c800ce080f847003964801e,
  0x800e71042bc4803e3e617000c604b23c00282e6c2c001e093c951000018805a080290300081c80d20803aeb003a80801e0c699c00300d023c0050036ed4001e033478005803fcd8007a08008bd0043e480120801df9067640808412bee8007c0800a6fb5e6c0804a0800a8510c0b480d8116b3404680809a610007c480100800a4903bc1c802433bba40092080006b080012507d6e1005808003a1338610805a1080840066080229f0a8750811a99132c002a0a93c8007e03044401b00801615086c64800c08005810075cc806808050fb0034c4802e08001e7080020901ca8900146999e00028080008b0af770802c083bd25000278802e0811179000534805ac58d8800740296800012b387d4003c04186400060424d800280800d3f045708804204b1a4001e081dc5d0008e8802031221800c00a64c25000008807208038e100197c842a7024b00032,
  0x2231c000a08022b700c7b080440a3424d0000088090080018d0389d880ee03a23c00c2259d680064080f7eb001260809008003014a82008018080160f01983080d40801ec5001c1882a4080018d0f5be0800ec6fe14034608001910343f880e61d2214003c09b80fb00001c803a080002908000a3abc48100180800fa10552f0808602dea400220816a4100180080b0080259f02386080460817d1900026480201085740250080062300453c801a06a300001e080365906b434802e369e28000806be580058d72878004e0c978c00c802bacc00820817141001038801a04f654000408fc367000024809603baf0006e2545fc0070080134905c6348294080823300461482701bfc6c004a0800167047ae880540803d4302a230801208c0359000014808e0801f3900dd70805a08036ad00750c8002080012507ea4880ae08002651262748016080020b88c2f08044097318013697a0340018,
  0x61bf1c0006080055d01cde0802a1fe034004e5c44f000040867d390000a8806c2cef500074080033d080050b005c190046080b34500285c800208000b5016b988034080042d084150800201e07c0072080007f19af98c2e645540c01b608009eb03dd70824802c980016608b350d00003c813808e97400200801feb00c784802402f65c0022035178008c0800107080030503e6e1001008000170800071252241004a08068bd013c24801e92f0500004080aeb90043c880600885a470000a880540800007445800804a080076d00511c80a0065ed4003e081eabb0009d080783ec6c000100bcca0003e080080f00250481501b4ef4060a0801d3f056cd08062081610b000f7c800a1729080008a5b2e8000a0800dc9002ae480180800a1f00672c804208025010783c0802c0800b5d016028803008001250105e8801008006170161888036080002f080003b2241850024080c685001b24805608001b10101c880120802a83060b0c8030,
  0x82a0410000f480340801ab100455480180982bc000c1356b4000ea1bc28001e369a54001c080082911336480240802ff90018e4802432cc9400069a6ed8000e02021c004e082d00000acfd5e40062bbece800340800751007a40800808001390153108058080095901350082580800b5d011e5084dc053a88018c082c4fd00068080180809feb0034f080280801517023d008008080e663001db0800a0800529048f6c80860801b051aa2b080100a2f300072afff2c001208010e711be48801a08e7f5f000034801808070630091c4806408013f308196c801208003139b36888096189714001808008235b0fec800e08002cf2fdda08018080010701d930800c08085fd000b48806a080022d08a78c82a8080098f02dd0c8244080247f11826c803e05a3d00274080049d00949880fe08082f1005f6c816c0ada6c001e0802a25001278802441289000420800115bf7d2c80cc0347340014,
  0x80028d166768800a0ebbb4009039834c001208024d70f1b30805008003a180bf10800a080006705562c80ea0f367800140642a0001c08043e1005b088030080057700895880440815343000100801805c05000161bc29400302daf44001e080033b262308805602537c005e08000e5c03f6080020801bd9002a8c80585cbf8c001e0800c6d8962b080063c372c00240806a67018e1c844a08f956b00004882f4081579700012080069be71c004208000a302139080620816c43002b6c80060860337000080801c710e38004e080023302817c808c08012d1001acc800c080b303003bb4803c1a0f0c00122e8ce0005a0800d550294dc80360800685122540801002bb6000360aa751900000c800e08082850001d8801608024b50006cc802c09231401020802db5010cd08010080015b298b3083b00cd510020a04276c0010080c8930014dc80c80d0cb401cc08003c7d2bcac8110,
  0x8016af000f14800c08047ed0048dc800a08231d30005e880200d84a8000a0807fcf00059480e0052144000a47f070007292334c0078080793f005574806608005bf0e175080261c42ac004e0800ae7257b78801802c368002e0814999000834804a849e08027c0eaa1004ae6bab940054080894500dd3480fc0800949002bbc80067646e8000e0802f0b00520c8012063e68003c08124b1000250807e08023f30056fc80780725b40082080215b01f320801818c0f000020802a1d0a0c9c8042080a5530002f8800a01e30c00680839bc0040082398700066c807e08016150398e8803216a144003c2074f4004005e23c007246a598007e033f240036036720000c4bbf58037a080ec7b000a5483c02e21dc00cc048a24005e08000c102dc00804e0b8d1c0014080008b884dd48004361b6c00186db234006e,
  0xc1ddc004a08004633a17808042080025108002a1014abd0096080aa8d00029080ae0802419001bdc802e08110870007688036080b65f0062c4803e08ec6c5000010844ac3f8440208cca3740042c74658004a0802a5f00502c801073e86400500659e4001e86a3c800c44138500018080021d6099c08024b6dc180054dc6b900092080727700085480220806d6101e97880c0080144d002148802c08494c500007080280800fa706abc08068080259d000a708034080013300c19880180800107188ad88006080425b008994806e7f1b100084024ea8015408000ef16ac4080bc08070190006b8841e6f43ec002408002397d213480f20381e0006a4c587c009807c63c001c08014b7001a4c800e0806265009818807e0800b8914d40c805a08019db0054588034080f38b0000f080660802221003ccc807a0800cb311b4b0804c3b09e80026080026b6c867480420809b95007f48804008001390160c88002,
  0x3135c001a08055d9000418802248ec7c008c080dcdf0019ac801e0ab1c000880825cb700015080de0804bb5027bdc80e608006b900c1e88354080024b08004ff00680100a20d7a4c000a049f08000810f198008a037514007868996c000408001a50dd9f4800885eeb40166088e0330000f0801e08087a100120c800e08179e1000428808808084610006188012022cd4009c3da85c006c071f1c00063e0928001e080c17900054c806e0f4e5000180801b25038fc0814803db3002061a91c40502080006d60bee0801408001c101a88880580800f67005fe8807427c82000300800119127600801c08059d100133880200800e2f0350a8804808018f500af488078d96b28001c0801a2d01d2b0802a080c6cb000bac8006080391d001590800e08072710010ac80f4b7408c0006080f319000120805ab0f99400120800df30013f8800c1137f000542293f8005a,
  0x8000a332486080a208018c701a0cc807c5886840042080009512516080bc0807027010be880061610cc001e06b9600090166d000064080028d019f08807808006c500d8d8808c08027e30017b0817e0a503c02700809f53000a74802608006112d338880240866c00018353a50004c01ce4800360916bc00620a04d8008296963c010207c140016202eb2400aa08003e502865880a6a9193400e00809e47003a4c80460800013080025922c6b1003c07fe48002a08002cf060c54801a080011b00feb08054081558900041881c808003df0e96d881fe080823100607c82ac080004f111a9c8022bfab40006e08002f900529c805a080125f040c308022080036d77d3e4800c0800b5100b81480ba08013f32bc32080481a3670003808002e70e9d2080460801d890316ec8032185d700052080020b2e0cd4801e08003379b5230807a08007f7013d3c80100800a3d003edc81e20800d4f00da488016,
  0x800bfb025cc0824c080038f00cb688102828ebc0040044eec0032083fe4b0001c080220800125cec1e48036080033500cab0800c747fd8002c0625a00016c8e61400300932dc0060056094008c080742d00665c802e0807e4700456080de08174370001bc8150083a31b000114800211cd80004e080018501a72c805e0800c5f017e38801e1ce804002008003ad0483bc836c1bab34016c080756b000aec824e0803f670003a080240801fb5000f2880785736b8001c03fe70000e8f2cc4002e2c0238000c08001f301a9a080a4318338016e08015c500580c800a02929800c008070a5000318800808058c7000578802a5e09c400520801ba700b160809207df8c016013d394007ab6498800100803367046cf88026020f140054033f94001c08001a52051ac82e4080655f00733c803a08000710858c080140bf21800060879dc0036,
  0x8006650029dc800e347090001c382ae800e408002870237f08024080025f10a328802408001df3166e08008082478100011080ae08a58d700002c805a08045770194c0840e0cdab40120080c9df0076e480100841db5000114809c76b9fc00da08000b33017d88052729ad400720bea70000e2ade14000c05e13c007212ab68007c080015b080025901e6c10018036f30002a080035b08006a10046a500420800061a29a6880365d3834003c24ed54001a6c8c2001a20ffe04002c08032c90069f4800cb34a3c00462ff520007209a50c002a0803d43063a38808a08007552753dc8006374118006c08043e7001fb0805010e710005808005cb0b7de08008082218f0001f08064085009f000048806e02f884000a0807781014418802408008dd10da3080e6081de810009a482ca0815be1000430810615264c02a008019b1005c6480080804df900800c80d659b8180014,
  0x80006508002e30a79410018080007108001a3020131006003cff0002a5e074c0060135c3c00060805afb001290801a0800fef0047a4801c080049316992c800c08016d3294294800808193450003dc80fa071028001e478b540054080007107863c81c40800b6f004864800660f3b0037e08005150067cc80f00802cb303a61c82f4080011903dd74805889892c0006082f339000090802c0800161613bc88028d0e438001e09069bb000054803e080007f01f130800a0800517005dfc80080433cc008e0d449000aa08063170002bc815c0ec08400520800be90178e080300813c75000180801808555710001b0801a02c7c4004225b3f8002e1b5cc4003c0803b5f00ac44803602dc18006808e018016c080214f003c30816e0311c400180215c4001208000a7232080801419cbe80084082d15d00047080160800c2f053bd48008080033b0391cc80280809a0f00825c806013bb34003c,
  0x79b4bc002c02872c001e0a9cd8001008000c103481880300813e970002288008216e48016808005fb5692a88082080055101665c800e08be9570000688114137720004847a370005808260ad0001e08030080011b08002390c3c01002c080c109000428807008187f70000a885d01205880078119cb8000cb36b20001408041770020d880c408003fd024f90805c596fa800100ece08001a08509770000bc802e0800d3d0423d8811a080198101b27c8026a18268003c08011c500ac3081ea25899c00c2029d2800360801e07001d3c804808000c5061094800407d4e400180bd054002c1cf2f4001e080a80b0014308132080085317802481bc0801cf300377c822801f27c02700a43ec000408012b31268f4802a08010910e36888032080057724f8a480108d2304005a03b010004808006c501b0c080a20e1c54002608003d712edb081fe0804d65003184803a,
  0x8010510033308026087b5630000f4805a080669b00b8f080120800ac1001e8c805408006bb00c934805426694403ea08026ef0748d88034162960002008002650bbf60800608f7985000014801ca96e0c000e0bad40001208d479d000064800a0809095000438804e55bd4400ba0f1968001e0802ccf0072b4802433d704003cb2814400720800e3b00b7a8801a0460dc005a08024f500db1080cc8ff64800a80830e09000098817808010c902bf68806008416230000a8805605611c0034080de4f005cac861e39fb8800542b10a0004804ccb0001208313bd000684804208346eb0002288056080010d013fb48042080025908a598801c08131710003008006080029510a2ec800808009232e819c80123dc3400036076b5c001008013c314175c803cc55224000208020b10023f880e46248500016924714002a07ae500014080083f02d5a880880ca5a800ae,
  0x80602f0003b480140803c4f01244c806408001b1c5f6dc801a28c3b8000c08001671b0080807208036310006bc802e080006b0800281033541000c08d024d00001880a2031f8c01f2596100018608001bb3fd704804208001391de53081e008006bb0058b0830c080538701d7d8816e081bd5d00153c8032327ce8001002050800128a6b04001a01b4a0000439c378006e15d154009617b4f0001e080049d5cb7cc801e088738001608068390019148008080055d0156f4800608007cd0080b0804e08005abb1cf8c8016b7b838002c0800455003e9080064f45b4000408002dd0800373025af50020080169300517c8036080028703a55080100800d791df790802c08022db07db58807e08007b540d9cc809008010930e47e480060800071051a90800408007510179e88044080074f32ea0080c40803bd1000dc880fe0816699002a4c808a069c08003c10fbd0000c0804ce70108b880120800833001e6480de080156b002c488034,
  0x800071081df88002080050b0237ac80460800dab01f03880b408017e10143a0804208c24730000248014080238f0010dc811a087a0000c0080202702458084cc02aeb8004407eaa0016e01a03c00a82c44fc0012186190004008025270de51080368c25fc0132080033b01d340803c0801541007938801a0800a8517f444801e080118d0065188022080197900393c803201a170009a24746400020804165015ba8801c08006111e39c080360801c0901800c806003e514007a9a8da000a2c25064007e0d9960001608015c12edde4802c977794003a08000c501db98808a08000d3460adc82ca08204e90000c080969a862400380825c67000ab480580801505243a448086080100f0332a880820822ae1000984810a085150004c08001bb0d8a98806e08001c100aedc806c01ef9403301b3184005a080728f01aff080100800d2b345ff0801a080011508003d101b545004804300c0028,
  0x8026050021dc80760800883001d1080022b427c00469c8b20000213afd400180800b7b0289fc80420800191015d788054391880002e08011c302c00480380802fdb0009ec807008007c9271af480780801c8b006a5c8012b250c0002c080a35100a238807c082ab450003f0801811244000b0080a4ef0008e0800a0c038400960377a0005a0819b9100126c801e0e3070008c07bb98004c10b900024c0806ff10003d880b60815073000e5c809c07a6840066076a780150b370c801e60b858c02860800dd3723a80800c06379800124bcc24003208042d30006e0805a0b9014001c0803b2d00d01480380802d3b00be84800a2c71b000360800dff0109ec8048080119b04bb7c801210b9300056080023b0c7564809c0824d3f000f6480902468fc0040065c9400d804977c00ba081a5df00106880a49a8320005836cff0006c,
  0x8000e90158708006089a22b0000e4805007128400ac08135310005dc80141d84cc003a08028bb00e6108428080063d07ca00804e08013f90048948004510e1c00ec1284dc007208014991a0ba080180bb31000523d33bc0014080d711002f44807c082b20b0002f48122213028027a080061fa42d34800c08fbec003c066bac00c6067878000204987c00a20801afb073a30800c0806da500641880300810223000f08806c100001108000fb368441005a04c7fc00040803cbf03e25c8008154ae40010162f3c010a939440006c08080db0023188028080006703bc28803c029ee00002080003d973f7c81200824481000214803c12bb4c008808137f500039c8138080e13500021c835619c598004c08003fbba46e0803202d06400161ffdd0000808000ad29fe008054c21bd8004e080067932230c804c01a24400b6080017500af2882aa08016190035648104,
  0x80733d0190c0802e08004fd01500c8032b04980012414c418007210c884003008080c90025ec800c4d7234001e2206e00038648610003a0801b4100b7e4806e0802e79030aa080280800c0b00efd0801a019f8400060f05f0000c080242901d9d88034084cce70003f08036027a5c004a1147f000240809985004ce88010081f03700100880780811e4b00064880264849f4018c2553bc01860824e0900099882800800083080009d474c49003e0800a752b0e1c801c03fd5c00060801ad50113b880306f133800921c76fc00481089ac00780802dc50007e48412080020b87fde08014ad1668000608005c900e824801601eb40001e08009d9012534806808077d5007f6480646da0dc00262320a0001c080465d000ca880180800e2766ef88835c076a80001c081239d0003d880206da27800580d3ea8004e08039a70125ac80260801c27004b708040,
  0x847ae300033880fa3446c4002632fe88000a08043f104662c8002080023b02bf008024a94a38002e47b50c0054080660700105c807207e1b0008a080046300bf7c80022db09800b40800abd00be70804650187c00423306c0001ab06ac4002410000131b466c82140fec6404e8034624003c4e7cb4000a0800dcd6944408006aab1c400b4175bfc0014080021d01495c804e5ef64800941de7a000b40802ec1041208802a08385750002dc803832c2e4002a08000675dec60808e88e774001e08009f5b263c8801e0809e270002ac8062b8bc08007215947c0028080747b00daf48024080179b00ba5480125d99a800d40ace40000a067b9c00083da4d400c00801f7b00463c8036084129300007085e02d0f300024080024b010db880540800db7015000804203c6b4005a0220f8003c01fd700008,
  0x80024108005ab006cb9004c260c7000d866ad40027615b064015c08995350000cc825e08004070880208002080135d00788c807208000d339b338801c0801eef061a4080263b787400840b8b94003c080a03f00028c8012be40b000660801813026c6c80162169a8003808042f10006b8803621887c000452a8740302082064700077080ca0800aab8bfa4c80a20745c80014a88d700070593d30000808000352083008028029a3000840818d1f000b588026080021d080062f007c9500060801381001d90807e0b88f19000004804201cbb00036080151100190c8012080094300c340800a08013450c32c48026085fc470000a081fc08716a50000a880920804faf00aa74820e080039707447882b4444d40002e02453400a4080015d01a23c81c00800ef900af14806e53c140002808001df65121080661bf83400200803b2100d1bc80940801607004d34800c0800bcb053604800e08007616681888018,
  0x816ed70003708016080015100d4f480c883c25400960800eed28f32884982034080144096b0f5000010802e080035b018d748036080013d78ab78800c080da7d0006f08072aee5ec009608000fb121e6080fe0801f9d017cfc800c0800d79029f3c80280804639000da480081f7344002405e234002a51de70006c41a2380004080008b080009516bf910066105864003604e1f800180801f7b007ae880980d1428000608000e50800161214abd00460800013102fc080e002fd80006a05aec4013808548150000548506026350001008000a30800119040111006e08016c3151cf4802e08002090b7d68835008033ad015d4880060257bc00ba08019ed02cd5880360bda70d000004805a08001e708d2d8805e097bb3d00000c803208165950006c88004080169700d8f0800c08036cd0043c880261473a4001c01a16c00304ca334000208013c3000b908022080018d080021d0d6045002c221d7c00827bcf3000a4,
  0x80d4a50074c4801a08007c3007f10801e083ad9b0005d4805a0800be1025540806c08091ed001d18806c080227f0699b0806c094cd8000c06b9e0000a970f2c003e08059170013d080280800223028d40802a080026b4abc2c827c079e3c00480800f0d0068dc803868b4fc002e0802e33017658800e08002a5125f248010086a127000204804e3a1f4000840416e8044c0800fbb288aa08196d1dbac01020800517026df08092080025101fec4801e083439f0002b080300800c250238d0801e0c120ff000004805a7a9b40001008032f900afe0803ea5292c0012080085301ca00801851d67000060800959a0e3c4803c6f637400160802a55011ee08002080052f057d7c807837d9fc006c08022f70010048016034398001e08465e3000084800201dae8001c080002b0909f08042080217d0075b480d801d3dc008608009c70092f0801608028bd000744801e08003fd056dd88020959f68006c,
  0x2735800ae080930b0002fc841420599c002a066cb0000a0815c410009248014021b9c00660699b801360805bfd001adc80380809df1009a04813039f18c00064d91c00024081d4010000a880420800209080028103348d400e0877f9f0000e8801809d2ec1000008802211fc34003008009891efe4c806c082a8b300039c8006080023308002b3012ea1000808033d3008650803003ceb0002a08001fd10a384801c119d240012036000007a5f747c0084c495c403be3f3108003608010fd003b94832608003c70c1250801c0c43c8002008030ef0014c8802a06c3bc000608002cf0ec7688034080e70d00249082ee48f4a400260809f2f0016d8805e061b9c000c37bf2400620800509032ab0803c5c5a78004e0801a7d009f4c80160803455003c30803229f174001e080011b2f04d0800a030fb4002a2a24d8002c50797000d6080ae130016d48510,
  0x801ba70df9ac801008025f70cfaec8038080213508c08c8030080097703dafc800c08149590001f4800a08002390065b8801831b7c8005608005b319de94803c2f400400280c491400022d40a0000c080327b00ba9880180800be9002d88804c02d54000320801855001a3c809c2766a400c608050a1009db88090029b4800421df65c005a4753400018081e199001430803c09f0c49000008802a9e28f4000608005db0027388078082063b0002f8802a08457490002fc8006ceead8003c0826a85000250800c08005d503405880588eaad8006008011270209e8800808027d10566388012080629b008da480f008000a3080015b074fcd000a0e13c00044086daed000068802a08001e728c5bc802201ab20001a08000ad076b4c805408c2ff900001c804c08027af033324803e0483b000301e4970000a080006b080007f089b5d00b4ae3f6c009e080033bd535a8802a4209dc008a08003976401308264,
  0x1421f8001209ce0ef000014802808013071004648012022cb00042b2287c00ba0800f0b001f68805005999800a2474584017e08199130005e8835a080df870060fc805008020690129648292072060005a0800a7b18af748068080886101406c80780800059064bbc8036080042d011000802804f770003213e38c004c08011810dfdac8012510a50001a08003a9007d6c80101e762c008a0800035b43108805c41aef0005808003350785408050bb72a0000c08139eb000e4880d208044090060bc80720800e4b0c9c8080360480d4006a0c7a4000980801d1b00203080160801609000bac8024080424302016c846e08001c9009b4084443e1288000606fc0c0014024d9c008a089e4b90000708010081c20b000270802404eb88002a086b5c0014a5ff1c0012083248f000938805408001bb140ec080409248400002080358f004ed4800c080139d00835c8060,
  0x80417b003d6880140835b0700005082701b2f300216134b3c0046091f38000e35216c004e080667301f72080580800e950015f0809c080178d000fd880126f95f400127f2c90005a2c3f1c00541454dc0044080051b0372ec801c08006b9614784805c0b590c003c082678b00031c8028180000708000474ddc850080080681700067c8016019ea8007408009a3007fc08028100014b0b73f0801e08003d1003c0c806608003c702983880a208014e7012c0c8060080066510adcc80fe02f18800d006e02800a4a7600000400800283accc80801e18af8c008c0810b5b000c64814e08116950016508620665350007c080023b01e978801e096cb40006c57c90000c08002dd6dd718805610332400420800209152468808a198cbc006c09f3967000014804e745b4000102b58a0003c21bd48000606c0fc002c25534c004c3de74400f2,
  0x80116f03d8d0800a035334004e08064c10025e0802402f1d8036291d5c4002e07a6e800b60908fb900001c804c1b792c006605d9a8007a0897e61000044802a0891e8500002080540801499000b3880961a974c01a808337330000e4819a0800b650050d8800a085c27f00006c800c0800c0b01eb4c80a8080164500888c800804b0dc000402738400740803b530006a4806605b600004e01a914007c0800b1b004a648026896da0016008125c9001260824827bbd000224b2afc00087603cc0016026670001a0bfef6900000480160848e7d0000f082340ca3f8001408001fd08007e100bc6100040834ff90000488014035410001008005cb0290708038320aa000520800dbd21d29c807e082b0000180e1f3000080d0ac0014806c4b00032080014b313b0481c8080020b08004a901222d001c08007cf006024800c08000490845ac811612cec00094,
  0x129cc402b20800a97087a288028045ee8001809216f300004880320f8f2c0042080038f010ae0805a53bc54009a0fe2080006080020906cf84806610000131bcde0c0500d54c000240839ddb0000b882fa01b5bc000401fe9c001e080139f07bcc08030045de000260801fe70068ec804e59e3d800364f04ec008a7dc55800040c159000c67d460c001208003b300ce40801408002a500dc788040020a7800601a2bd8015e080221b0076348274620dfc001e081095d000108803604493400480b3cdc01a05cf3140012040598006008630890000e8836086f73800280800281031db880186024d800203022280012082f04700016c80340880c1100009c801252bb2800420859bbb0002ac800e03609800160800397080077300768d00140802e0d00dbd48040081967b00156c825a3800002db6d34c016080092304a3648002,
  0x3c8a64000a08002570800313014629002a6aaf7c002625d888002a080226300175c8058080247d053a6c805645cd48005e0802db500654c804808006a107cca4809608004fd0a3b60801808023a70065d080240806e15001d88803608017b901662c803608279d70001b08018081e7b5001620800c080444501471880802d030800c4034980010a19dbf4022e03ce9001020614cc000a370848004408007510930508070084917d0000f0806e0986d4000a080012505bfe08012334494000e96fe20008e0879e350000248198080061f24f0fc80c8bbd68c004608018671f4bc883680800283b2f1f8802e50c2ec00440815a0d0004848054087980d000094803a4250b80008080e84f000568800608160550001b4800a08000ef0294d8803ca54980004e080134f000e64803e17834800d0786cd800a208004cd003654804208001df095100814c08001c10dc29880b26fc0fc008c,
  0x7757140076146c70004413d938000424e6a000080813ecb000230803a0802dd300054c80180800fd9014b74800207a608003c0800e09487a50803a0aeb0400060d527000a21222bc002a468c18006e0800a850262f48006080679101369080660319840012080038b080040f00958100ae08150b900325c80c41752cc027c080085d22d73c829442231c020408005ad0800841003c3d001803405c000e1b78c8002408f64d30000208018080233500985080420829e7900005c801c1e843c0008196bbc0036085b9810001e88042080026b006874800a0801a0300ae60802601b464000a02118000c008000df053700803008000714ef4e08086080642700bddc800c08005b3111664802408101ff00229c80184df27c001e08005db0045b8801c0801877002430810a080113904c22c802a0800fbb0030e8806c266f50047407e1e802640833acf0004608004b3d0d8000e,
  0x5f6c40018080016102331c80022b59080004080561700e13080320802d610037fc8012029698003008008bd02654880280800301715db880aa08168cb001f0484fe516668001869de280066080329900199c8004a629cc0002030b6000041d4eb80096202fd4001808814c004a255c08001c743790002613f9540040022f14012e082d56300081881a4022900014480102801362c71a4001808317510000fc8066ced69000240801b3b1ac3b8806272ee0c004008082150009cc805a08030ef0014108012080215f04fbb480864eda60004608ca183000024804208000c5732990804e08001a30c58d482fa0800223080024b009601000c0803199004c388002080607901736c803c080018d06884c8018082402f00118c8018471eb4003c2aeb340012024d10002a795ebc009419c9a400021ae6f004ae35226c023c,
  0x13fa68000a08000bf08000c109f39d001a0800bdd002e10806002ae3000784b3a6000be080009d022f2c804e080096b003498802007599800040426000018080015b020eb0807414eca80040080038f06cd08805a080036d080041b006ccd003059d0e400de03c4c80020081e63d00018880e4027cb0000608003ad004f34801e22a918000408001f7017c40800c09763800d8080013d05c9b880a20802d0703c84c80c6080201b0064c8815c080003d4e2e50832a08044ad01df1c802c0800599002eb4800ca6cc7c00120809e6f0006e8800a0b1bc4004e13abc800900abb8800241d7f900140713b3003601abb10003a0800293094f2c801a094e98000408075a7005700805c59eca8002408000057d0000808414a60800c6565f0400042d212400122b2cc000780e90d00060080020b0396f08054076cf802400800cf10054a8807e,
  0x8000a301836c80e03f897400d81d106400f008035bf027b8c8226080061706306080ae08072e3000264800806148c00ba08077b90171408088039750002c1467c800060814ccf00155c804024279c000c080017b08001cd0148d5002a2c35200006092a9c003608042b5027018800c084b56b000210802c02d448005a0a109c04740800481080074500316502465a0eb001e008116a1004ab0803c4a7068005408036bb0005b0802e1726a4006c45d14c001e080835100c00080480800aab005af080020811bfd0006d4800cb91704000a08004d5008dc08198080030104bab08024082cd9d00019880200804919007738803408004a97ceba08020080c3cb009220801008006410102c0808a08048f70034d480380808e79000de4804614c4f001ee0800e5901063482220808923001bb08424028128000e29ec34004c086424001a05e4200064080060763f498800c08000592e2d808014,
  0x80188f0183f08026080043f00c5e4804e05cca80034080677901d4c0803c08011d14967b8806e08004ff003b7480fa14ef38003008006fb17b54880cc08001193e1f0080742b20f80154080022d28ed5086ae06e9ac00920d4ff000065fd73c00180800b3f01d0bc8006810308001601acdc002625a210000a0804fa50007448036379710001401bd8801bc47dc50002e02a5dc001e08001f3013e78800e082182300046c804008005a7233c4c8012585f48000e0bc4a9f00000480068b6c3000341ab75800b40dac4000200814f8f000380805a0800fd100b12c822632bf8001d4080f8cb002c28807409c49000e84c3ce001a60842ecb00007c805208012cd001650800edce91c00dc08004e102a5c480060e84d0006c0800029080017f0cef59001e2395bc018c080d9430002c4803e080cab50033b880540802ce1011e0080a85d0a10003a,
  0x60c0000480814b790007508032080029502a16c800401c6140036080085f1cfba8807e08000491b9264806008000590f516c806e0800d3d004000801e081ba3900032c801043e5f4002a08011e70769b08008116fc0003a03c8c4001e080871700111080500ca1300070a207b0001208014990068048066080008b13b5a0802a080107b00108c8006084f8310000c080480805c7d002670802c08001a500d238802e084318f0003fc801408016bd13566480f42ab3dc003604980000483f525000c008010790039f080f2080161b002e4c86220800427049d28806008004c108743880082db85800340800107016e9080260839ea100009480f008030cb0015d4802a08002950094708096081a6930002bc805826250c005c08ed8b10000148064023fdc001470268c00221c83480032886dec000401cd1c004a0815c790024f8805208018d700522c80367f1f5800140c5b100040,
  0x6ca5800fca1b580000408017951345f8800e0803c290006c4804c380000359650c801e080143b00c7c8804e080031d080038f00a92d002408877450000248036628008001a03446c0052069d20004a04c10c003a08023f301eaf8800c08002ab0096c0801a02a38c05e6080004981b640800e2d695c001c10a604000c09afbc00cc01d87400f20800eb7013f8880dc0801d7b004ce08044041c980006082bff300022c8046029280006c08017f506d2a8801408002230cef80802a0802029003a9c800408001c9008844803608001cf144798803c0800ad900b94080242095c8002c791a2000ca0813d1d000b1c80ba054ee80032884a8c00b208005950081f080723354cc0002080eed50000f880600800fe9017548800c08237c50000708474080009527e52883c60f7c3c0034080550d000474802c035f3c009c02245c001c0801d41011334800605e0e00030,
  0x1e6be803420d0fec02e23000003503bb0c102082d8d7000a5c80020800313019708807852b2c8003a0dd22c00020800a39101f8080040801421068c28805a09149400442b7ffc0012a331f8002883e668003c06bc1000080296c0002a020a94002a4d5268005a01a62400420953c35000020805208d258300003c802008067450018d480100804ed1003b3480380800e7106ac9480600801a930027ec82dc08007ed001ec480a0089d237000024815608007bb0124c8845e071b0400481831b4002e2ce020001209b964000e080add100086080787c72f000060800dc700434c80640800bcf01032c8002188dc800182620580018,
]

theorem S0 : RSFrame.seg 52999720000000 52999720997536 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100014414000104514104510414514000410510410510414504500000114410104414104104114500114004114500014010504414410104000404510514504114014414104400500504414400114510414114504114400514104010504114414510014114510114514114110504414514514514514504504410110514414014514114505515515544515555414514554514555515155554515555515555554145555515155554514555515555554545555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999719991808 0x0 D0 7535 = true := by decide +kernel

theorem F : RSFrame.finOK 52999720000000 52999721000000 52999720997536 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100014414000104514104510414514000410510410510414504500000114410104414104104114500114004114500014010504414410104000404510514504114014414104400500504414400114510414114504114400514104010504114414510014114510114514114110504414514514514514504504410110514414014514114505515515544515555414514554514555515155554515555515555554145555515155554514555515555554545555555555555555555515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999720 * 1000000 ≤ n → n < 52999721 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999720000000 52999719991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999720 <= b) (hhi : b < 52999721) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999720 52999721 RSData.cov b hb hlo hhi
