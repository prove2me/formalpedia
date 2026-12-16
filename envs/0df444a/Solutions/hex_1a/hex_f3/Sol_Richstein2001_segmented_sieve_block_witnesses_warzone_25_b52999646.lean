-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999646
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:21.118905+00:00
-- url     : https://prove2.me/submissions/9c73b295-20db-46c1-9869-0391b1a2cbb6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999646. Every even n in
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
  0x800ddb00642c8036080026900a218802015f42800287e493800321a318c00040800e87076b84803c080020b0beaac803003b25c006208034e1015a9080180802f0b000e808004080f1fd000108800605aa2c008052a8f400be040590002408014451edd5880929ae6d4001e44dfe8009a090b005000054860608023b10022388066080b69f00a5cc8260032b7c0022080061f00a428801a0a4d1c0046081c8fd001248801e200000587fb6480020801b73004198802a080017b88e20c8004109584003e08061870082a0805408070870019a88082080189b00b2448060080041b3ebaac803e09eb575000008802e080009d073b9c80067ee79000380801619097220801608619a5000054801a081d9330002c0803c8922e8003c0800859040e10804208022a3000e2c800a06a548003263ad8c00300805bb10008bc80be080a8290009488030089ff0700007880140803d97000d708072081ef6b00034c960a,
  0x80019193022480ac01ae5c005cc680e4002808236ed000e3480260e89780186074944001608549af0001b0803008001910349b0806208027530076fc80160433e000481ab050009e084545d0000ac8100647ff4039c0800cfb00116480e437d3f4010208098fb002f70802a08001fd075bac805accc79800260805197000fec801e0809b6f003800801e0b2684000a01c830004a0840faf00019480945f47a4005c03040400de25598000b24bd164000c431574004a01a0f00052080006508002770ef4850014035444001c08077b3002574800e0817063000710800c084f0d50000b8808a08009050c8264801205b900005e01b21c002603e2280078088d980682080123132e71c807a08011391cb3d0801c0812db7003678803827b198001002cda8000e8e60240094097d8d100000c807401d9b401a4080835100055c8010,
  0x4ade800460800c730064ec800c0444e4002c087784f0000448004080096b23d684801e021918000208021a100247c80ccba68a4000611a85000400800bc35bcef08044080029520a7a8815c228ad0073e040b4400f601cef80016d4f8bc006c01faf40062080010d0eab80800a0803bcb06e46c803c4e738c00140ed784002e02b230004208f5e8b00003c80541c45140042080045d1755c0800e47e52c009a0800b03016ef0803c0800b573fe6b880140803aa5021e90801608001cd038d24804a08012d1015a3080040800581022fc8803608000e3029e2c804408002b300bdec806c07b7f4002a125db8002208006f700243c80241f2b4c012e080006703e20080100bbce0003c082b56700013884a60800f9500c604801608004fd046f50800e08031ff002dd4811e08030cb000ac880624c6f2401740ead94000a032028002c1faf8000f6,
  0xa0488002c0804c33001960801c08010210312d8802016e32802ca080f2ed000fac837c080069d4ef2dc8096080d8230002d0801208005272b5ccc801a080031d010dc8807ea4bdd400a011565c0036080074f0033f0802c05f49800ca0815e210000b4804808058030039848038080562300cd7c80c4080241900069c80360de150009c080161300a8d8802c080008b080058f02a701000a0811a4f00081c8018080962f00077480141ee854001e10a5780030080041901902880040807577000810802615841c028c081458d0000fc80260802fc3036bc08094081bd93000258844c03458000820690b4002c0805aef00c4dc80b240a940006608008e10029dc805668fe48001c657d50003e1cf00c001c4c500c003e0801da708dc20801e080008908000b5a7ad6500e808003350a19f48012080018d092c708062080540d004d5c80600803857007d2c8012c11068000a080259d0020dc803c024ce40092,
  0x19e82c00ee435ba0000c080b1f10041b8808a080076108a2c481d60f5788009c2a3ef000040800b9b028968809608017b9029a3c80140711dc01f66fb4d80026080add5000434805a023e58001c080abf1000e10801408002e70494088034080133734c980805a0800853003ce480241aa6b4005613770800e4220f90004c080202d0011e88024080454102313080a8080150b0316e080c001c4a000cc08040b70004c8808c0800a8577db508018080b8d5005f80836c08733803048831a0000e4cb9d4002e0800ef9009678810e08000291704e4800208082b1001e38803c0800a7b012e90800c0885fdb00003880120bf9f4d000004800a08000531491c0800c01e8580014106600003a0d38e4004e08002093ead5080020813297001cf481f624ab0000180800b1500b1f0807a080085d020ef4805a0851a0d0001b8808e94e5f40042080042d0814f8800e30b03c003a,
  0x2f408002408020ed009830802a082b0ff00023c80d008007510033cc81740f642c00480801ead000f54800e02c708001e13a414001e0821fe9000d10819e156d34011e2057b8003605106c0030210bc4001208007e121b56880140aa56000e2084535f000504800e08056e700044080cc0d5cb800d8081061f004f7883cc08008510744a081b60800241067c3480420801849008a1080220a14cbd00000c80240814669001c2c801208006071e5f4080660802d7102f664804208002ab0fde30803608f4cc00080800517018244800a08007d302d66080120ce16c00de080071fd98300802ad72bb4004405674c004608016f9001008801e0838ed5000684800c055374002672ee48002e6f4efc00ea08051790253f880123c30fc000c1194e4008a082058b000bb8801e08066cd022c2c80540800b03002afc804a040400000c093698002a08006a3004c6c800c,
  0x800655c1dbe4800a080028d031d58801e08012b3002b5c800e072130001c0806ceb004338800c080e7cd000540800617307c0026355a680016165e7c0054101ab400560800fa10a52a8804008008510072a8801a08003e503daa481f604a02801f4080606b0153a08030633580008a08151270000ac80160800ec305244080482558d0002a0805563003ccc80548124cc00fc083ddb70000b480c802501c001c08020b904d784800268fab0005a08e72400c009256c01060809319009f3080c60800e2f09fef480f80800d550010f4801208007bb594fd0805202f01c00440800305a6d82480360dd678004c08ed0bf00006082cc0a52efb000008822079d5680002080096b00b19480300a493c0004244404007402980c002a08000710efba0804012f5a00030315480000c0836229000288808c0801433008dd08054073eb8001e08012370dcdec80ba,
  0x8004430040c480840808ed30041e4800ac92bc800380800373004dd880dc0c0180002408013eb00460880380800529016aa88118080121d0045d880f826b3e800820807885006dbc810a745e1001b4050a78010e08003f12c8c74804a0801db30e70f88028081a9bf0005588096080040f0800833004a7d0074081c5dd00193c804808006230038148060a3994c0018024b3c01f657a12800680802a730060c8800c08000b5053fc0807808554cb000050803a4ec114006808002876c04cc8016098e20001e08b87ab00005480540815b77001a948084080132704bf3c8054080044f00582c80360800c6d009120801a080202d00079c85a40fa734002c0802ce1007c6c80825d0f18003e0801cf300f07480960803e2f000da08006084c783000064800c0ca8340028050004000c080069d002394805608037d506a4c880303d3e38012618142c0268023844002a080130d0048a8803cbd52e00032,
  0x800029074814803c67178400b4080a6cd0069e4801a080050b0b1290800608002a5077d1c8046080279d0ad1d8802a0802b7b000894802a08bd04f00003080262b32f401423a91a0003608000e9072b34864e022c08001a01bc040066059998000c084e785000040801608005cb00d284804a08080db00388080a62c63f400ba08000d30585c080540760380050b232c8007625008c00da080bea9001928801e0803d6f0036ec80365d3850005a0b94e13000004804ed18d600006080003d0800049284cb5000c39fb8400405a2a54000e086b60000ca578c8000a08000670800301172dad006608047510008588020080c9190018b88004080016f0287a0802a08005ab34bb4c80aa0800f07003188812a0369b4053c042efc014231f3f8003002dc18002c080003508000e5143ff10010080100f00219080380804b3b0005e0800a33d2b400601de67400f026aad40014,
  0x80047f08004e10033b90066080274d0b0f0c800c021a1c00fa080008b08002d7104851022209051f900003c8032c706780012d8041c01cc081978700180c811c054fbc012a080039741c580820a162c84027c0a8dbc003206d570004212b2fc001c42cfb4002608003013076b880181d73e8006079a2e800168f580c00420f1758000c083de710002d0806801c18000064c58740012081d7410004d080346f05b800a2835c1400c00800c0700993c8164080125f002cec81ea08006a1033d3880120802cff0207848014080c5770003148042357748002e080008308002ef0352150026080101f00e5d08214080143300a84880aa080009d0541dc805a08003f10182e0803c0945a95000028810eab1f6c002a0a7938012c08001af08002ef0174a1008408046df0003c8802e12d20c0048afec84001405534c009c0800eef2adc4c802e0800d0104e7b0801e082b9510003548018,
  0x806e330003a8802406efd0005a080380b00423c807e54060000120c564c0006081e8650019b080120810d9b00267c80380841b6f0000448028251dfc00023ae148001c084ebff000030800601fd6400300806ff10007d4805a064ad0005078241000a008005cf00a770809c0820ed900073880de05c9f4005a20b188005a0870c9f00003c80140800551017c3c808a080a39f0052e8805208000252c68d4822417626c00060210a0001c175ed800e61148cc026e12e04002a20800c89015634802e076620003c0800043039b58801a5324240036086fab500012880d2080c81d00296c801c0806a69003024802408004bd01e80480180800ac100771c80620802e5700acd0800a03008400f0080033b092c348012080ce47000c488020203ed8005a08099cd00058c804e0801c27049078809a5b7c1c0006080c3b5000b58800608f66400140917f9b00004c8006,
  0x118b04001c08110b1000d8c80421cdb38003208005dbb2bb2c80e202d4b0000e8fa15400be081d8430003188042080013d114aa480c8081328f002bfc80300c031c000c17a8a4008e0805aa3007470801208f214001208000956a516880140865eb1000200801e08875bf0000ec807c0800293012c6c807414bd4401da080403f004490862a0860bb900008c80580804fcf000f5480a2073668000c0802b8d0009f080080810001000140802208861400420eadf8005a34bc3c003c4792bc00660800be114d300807860add0000c08a7dbf0000d8804411ab30002e18687c002008003b902687c801e0801bbf0b4b68803c0800755002da0805e0951f7500000c801208010bb0117c0801e6549b40002049f00005a6a6b64030c217204000a577b60004e07b93c0014202bf40228324bd401260800b2d509cc0801e08004ff54ec748046,
  0xfec840006080038b007958800604103c003c0800dd3073f648036235dd800d0712db8004e0804897003bc48036082aaaf000090802c14ee68002e080191b039b7c80e00d38ac00484a3fe4000c095bf2300002c8046460a88003c0801fe700d5f080981b0820008a082d35f00005c82800808e910001d480ec080cd3100183481c809489402c445adfc00066aff3000163256a4000c080021d00f87c803e0d50100054080dd530043d880181649d8002e086815b000144803e0446600028080024b22a1f0803003cbd00054080075500bb9880240806b0f005e80804808006fb03bf108032b3bb2c003410a13c008a080010d0a16d0811a08005c901554c80f6080477d0225f080140802921000e98800c01bdf0001c08cfd7900004880d404a51001380bb22002c4087a0bf00002882b608161d70011dc8090bcac0c0038102f2c0024,
  0x2e72bc0018080a1050005ac800e7e533000ca0eb9a4023a0800095080017b027e8900440800bb939afa080a20e17b40040075dbc01ce0800007780000c11a08095e9002dfc8042488148000208051f50006048054081a2a30006ac8004410e2c003e03ecd800a00c145800cc059ac001a408004bd01f488808c08012cd1552608006048e540048080092512eec4802a0800577003c10803007153000e402b68800ac080010708ed70804e0815b1500012c8078302c1c004a02c8f000100267f000e608142e1000ab4815c075f5c02da3d7088000208011ab00292c80180dce34000a08001bb008910800608004cf02268c808698a0b8001008007e114da98804408041bf014ed0802a02f92c00361163f000900800dff03d550802e01f3a400c6080122924b9e88120080060d00f6188372080013d0ae2c48006a66d58001a0813a69002e348018,
  0x80051b0788e8804e17d54c003e081368500109081b008048cd000310807602e194047c084fbd900014c8016080161b009d808054080001d45bfe8801209b9c8f00000c800802e66c00661688d800424ad4e4002e08006cd00a00880420802be7002454801e0804bb300034880a8080150b0ca548806e0a114c002408007c3027854802402ad3c0012bbd7b80052080446f00ffb480fe1164e800400800d8b023fb8805c893c80002a0802f41001f34802e080619d0009908032452ac4010805f5fc00e27716a8021e08000c108001f303f8a503fc140f3c004808039e5043a0c801234ae90000c0802b6d04302880460800dff007734801a6638680010080315d040698804208001c908001e701a16d00482af714006c085570b00003c805a0801d9f0007f8800c06a50000960804d95007e9c804803114c011c19d45c00f60801ab90052a080cc51f458008e0800cfb0b124c8018,
  0x80a561002858806a081836500200481261cdf2801ec080000d080058f1d9bb1003e0801b7f01997c802806b75400f66651d8004808001f7007968801e08f7b4022e08004bd06e0108002c143b4002a13b56800240800ad9001910801e08043e10013b480a2080490d008390801630f0cc0044536f24008e0805045000fc08014049eb8000c08028610083808036080107912601480b409a59e700001c802a0803f65000e38803c08013af03b060801e27a36c00961ab2880046100007f057bac80a80898c9b0000cc80a40819c930013fc80c675f9b802d0080078bbc2f28800408015910298e080120801a0500342c803e08acfd900008080280809f610004508080080c9df00169082105e9070000416cd28004a080a0bd00988c81720fb790001e0802ba5042e1c802a080067f06db00813a082cfd10001e4805808000b537d184800697b75000ce0815f970001c480940289140092199f180070,
  0xaa40cd00000c850c1e7534000a1b9cd8004205a1a4000c04a424008a0debe80068612a78006c38e700024c1ed7c801020613cc00169dcb78007204abbc003608043a5000dc8800c08016cf0260708012039b64000c512a840014080015b03affc801827b86c0042080e71f000c58800c6dda2000160f03e4005601a248000a083f86f00003c8072080174100369080aa08003fb07978c808208030b9000f48811c080028108003f10086c10004080b2a9000cd8872c042660005c083632f000118800a248a9c0014081a99f0001f4800a0805a1100a4888032080fc970056a48028081c27900038480480801d5d000dec805a1f73a0005c029e18004608003ad0d2c9c80140aef94001c04e18c008a0800eb7027c18808008000df080010758acd9000c74f950002a632fb4007008002a100cf9c804e08000a708000e3043141004e5b2b4c018e,
  0x3597000062a45540030cf23ac000ea98658004e08066970051f48138382f0403008035cc00ac08031ff028554839e0872be90000b8802aa0139c0004080018506f624804e0491d00080bdbe100016080061700c144801e08123df000a98800c08378ef0003f0805008029830c54b0802e5630c4004408401b70004fc802e10eb700080080370105635080340800313010098802608007790a867c80be19c50000080801d53002cb0804608029d70c6f8480d4080da7b000efc82860800a490c5310814aae864c0020a40d4400306a4cfc01ce08001f70fc9e08156a2d5ac00160800ddb004db880da08005a7189244809c081e97f000a4c80280812a5b0021cc801805fa6c00bc01bcec000a08003d70040b080141067d8004013cde80012080058f00aca480260820c3f0000c880700800a6f0051d8800608000a70994d4801411f2fc004c536e7400e4,
  0x801bd1006808842c080a2130043c080108c30a0000239d244001e0800251449120800408040f70059b8806e08038e3000c8c80a0081bd99001344801e0802fdd021f00803c08008ef175d5880240802a1d026ac0803c0c85c80110142d1800428d0724005203e580003e080da51002df4800a080202700081080481dbc20005a09951c004208004cf55e1c880660800bcf020b8c809e080575f0064a080ca02480400501e4834001008157c1000174806e03db50008812b5200092080319900175c81300802e390092ac842e080124115e200805a080483d00ea8c8022109db80024080310903b1c0807e10f7ac00d2080005308ade0802c0835e01000818807208025f700100c80960eca38008e080021d18b49c811006b81c001c0813c0f0013ec8044047bc400d808200e1000e3c803a0366480038310438001608006bb00d50c8008056bdc007c080da9f00168c80a2,
  0x8000fb0800335016271000c0800be9008098800402a930004408001510800185072b49002e0920ac000e0860ca1000290808a0800115090c04802a214f180028089ac51000018801a0805705002d7c801e08008590671f8801e3781ac003408000fb18aefc80124f6d4000143c1058018c0800c2f2fbf00804e3b380c0016024588002c08155030000e080c40802cff059f2880a8080024b080035901201906e07c6d1800340676e000060801319009114800e1e8c4800100803ae1001d88805a39bf340032081059d00578080580800611002970802c04245800464760640024abaf5c001a092030004e138d4c000cb6c91400780801163112fdc8022080013914d3a8801e0946ed900000c8024082996b00024c8072050a6000560801f7b0ec83c801808db7400840802e9d00080c80be080e2f3004ec080b60801327000bec82b881ad2401302aeea40060080179500165c8056,
  0x8193310000ac80880800e4b472b9c80180801d890071c480300801d9f115fa48096080002508076080145557b8002a7251ec01180904bf300002480c211f9b00040020eb0028a08011a102cf0c81d40808641015cd48216082e205000148813208060f500062c80122729c000040803dc10003d8800c0800095144a20806c08024bb00dde8801208000ef080049302754d00120821a09001200802002a940000a072dbc009008006173e20bc80120800115215fb8801a0800b11002014801e08019db0041d8805407b83000ac080064d004cf8801410b5f0005e06519c000c58b98400bc08055a90006bc800a089e3a1000030805a0a39b3d00000c800e089024700002080d809599310000108028080066500462081f808001eb157d7085760cb214008c8142dc002208001d3021bb8803808000e3ce858880040e4e10006845f46000240803853001e888006080273704494480cc08108af000a24800608019b5006478806c,
  0x11cbb00038a075c0001c0801fbb004a2880200840a3500023880be08020b900da1c807e080110502d2d0800c01a448005c080007108000a703148100cc080152b29642880160800e71100914800e0801f8506a1e0801c3149e804c208009f56efd8480a2080384700222080140800b0301d408805216695c0036080050903280880480263b8000203b53c0024ba790c0046080002b10fb0080200801247061940807c08007db5f884880360802f110150fc80562bec7000280800623296a60808c08002ef006f58801808104090026c88064750c30009808000d3074860801e1cecec001219a9c00052067aac001e393960006e08038ff027f4c8064086b53100003c829c1544d4005a01d95000060802479015b84805808006d9080d9c802a02e440000e17b3240018080c029001f1c803c0803a4b0041bc801c080031d010eb4803e080917b00ef688166026dcc002a080283d000738803e,
  0x806a4b0017c480840469d4001e0270f0007208010bb000e1c8036080106901dd60803e0328e4001e0800d2d06b58880ee87eebc00e4080002f080067f097f2d00f808052b1014b3c8186080024b01d698800616ae6c009a022cc800561caedc00220801fa5003348802460a2900036296a3c003801daac000a8933a000862d57a4004608316670000a8829441166002be069dd400080896989000034806008057130091fc8006acc498001e08ea3d900001480fa087ffa9000078800c08003f53e6d00802aa5fb340030080d0c003e08007f70cf8b081b408018fd006c4880aa2007c4004808597b500002c80060adfd800460ca46400a40808837000434824613eb480126085fd5f00016c817e080ff4d0011d08050275dd00064043a58008c025d500058b04a20000e158e7c002e0800745100bd880180943380024,
  0x80029313ab5881fc065bb0007a03acac006c080096b00218c80fa0800cc701179080123235d4000c03b03400380801ff302fcd480485d1c54022e0af9a801b004f80801860b1ddc006408089fb0004ec803c080018502c0c48084080be8d00036c8080080c86b0006a480b87201bc0006082c89f0000788018974268002439ea90001e903954001e08000490800407067f9900260343c4002a08016e100b7e8802a04324400580e9e44009808045c7002aa480760800ab501cf98802a19c4dc00306e69640014080222b0091b4801208001fd00b52880280810c87002a7880ae0938fef00000c80a20801583008418804408ca3f9000040802808003fd0dee108044af7be800120801b4f000e3c81740800071038d4c84fe4391e00010364a4000080801f75000bb0801c75f4680008081f5d3000158803408000250b4780800e0800397029f3c800a080015b06c9f0804e,
  0x1ff6000462e75740084081bf2900051c803247cfd8000a089748900002480b008006230bee4c8012080f30007852a5a0002ad0d6bc00d0080e933002754801e080006d025ef080d40803e650007a883fa01f104002409f0d9500000c801e080b131001050801a08001d302b03480b43453640046045a380116080857b0001dc80181af00c02dc0805b4b004ab4800408025270009b4805a01a988001e79a13c0002077498000a08007c300e13c803e0800065040f78800a08213c5000eac80c808014750014248064a580c4001e66ba6000380425b00022080091d00c41482a0080016f08005770162cd00b0080c2a70074cc81c608000a325f380803c9cfbe8005008063eb0024e880760804511000e94805c0803c85004d2480720816e830000e0802a080ffc7001cfc8054098957b00001c80101f4604003601ff38006c080380b001380807e080008395ed9480b002ab8c001e,
  0x21c88000408012af057f608060727aa0000e080e47100359c80780560d4003c0804205024cc48048116e94001e08008cb1e94708022024f3c0030130bcc0168080e2c10054b483d4080545500c604802a0818895000220803c4ee188002408000430807a08012080903b000a9c8022080159114b6c8800c529aa0001e080d74d00015c8008157e8c0012080189b0e885082da0647940284039d4c005808074b1010f7480022bd1400012132bcc000c08053ff0029e4801c15a26c009c13b2c4001e040cf800022de90c00c0081f75900043c80a60800e7102d288815e080fc410007fc80520801a351c0ae880c83832b8002a022ae4001c08001b700a97480080800a3d00f34c8004080e8af00063c8026070a0800a00807af50007f88044080001d08003fb0c24e100420806a37000814807608001cd0290d08200080de830029b08072853cf4001608038dd00c1208020,
  0x277240040128754000663a3b0008405e5d80018c9ee68008c5e1d80004008000590800373092d0100740800419aa0d888096080152b15815c8004039234003e0801381096c0880cc080b8270074f080301380b000520294840060080036d180dbc801e08005150089d0806e08d6e8300006480e80faac400de080076d0046f880d80243d800200801ab9003f388138033f5802860857c3700003c80a808011a104f74c8086081a7010000e0802a5c906c00960800c0b00b3208006cc298c003c0ab4b4001620000072e8690c03c0800167052ea8800c0800851018ea081280800de50032f08102080017b02699c800419430400ce9734f800a008007c30023b880020803e23000b2c8208080a33100092480620800527058190803419b4c8002a08000a70262d4808008037490165948102080108500209081d80800d3f05a96080a22dbe740198080122934f224809803aa8c002a,
  0x111a78000a30be8c000208024df0102d08028080538700342080181799d0002cc297b8006c030340007004062000121d4b4c001e080007f0a500080480a1b50000cd23cd80042bad254000c08175d500123c801e0800035080031d04578100e403955801220802fa500ac9480904ce854010008008290068c480840800fb3004584802a10b7080056080057700c56c8480084978100004481143bf59400460800287006af88014832690006a2b04dc003c0810b7d000774800608001f302aaf880080800dab0f1c18802402e840006408204d9000498805a09aa0a100000c80141366c4001c08002f52cb0d480120804d05000b408044725f7800c40321f0006033c75000c258bfdc01360441000006023154008408001eb08003d70260dd0008081fc27000884805e080013d0292e082c0080a4ad0003e081ae0800047080073703315d019407b1ac0060,
  0xa5d78c011a1f5800020aa89c440018b6bc6c001e0800049080011906508100160800125010a04803c1ea884005c79146400a205f2a0001c0811bc900166880b40329400024080059303eda880480800773026fe8801261ac940048080003511844c830208018eb1bc01081c00805c5100585080fe49858400300800ceb00841c8082080218500c7b0809e080ecf30006bc8016080594d027fd88012081087d000144801828527c004810166400260a8068000608002690ab7648072150448004601f674011638653001c20800c5b001e6480a2abdf280064080011b0225008038081386b00107082f4080127d00e3d8802e87abcc00360f07e00024080061104a53880722960dc00ec080039708007d3003f3501e0080080f0022248058081795900009c800608002f9015ba0801e080b9b7000d74804408aa5400700800049509cac80088d0ea400760e4fc0005c,
  0x982b94009c0c26feb000004816208000e9100990801e14816c00a0141bac003808003cb0514c48030080bf3900146c801204718000222a64d4008a081544f0004c8834837f7880026083be450002bc805819749c000e080b28b00688080281ecab000445cc03800282ff6e800c60800a49079ac4802c29117c00e802cbec0180084386d00009c81e6080009701bd088150080041902a198801205f3f4002c0809df100f11c80060800287047690800601ca440042080055101df60804e57fcbc0006080cff7005878801e08000ad15eb0c8036028d90010827c940001215e1a40028036f9c00320801223026c7880b20801bd7024744800e080933d0004b880420a10e4000413533c00ce42b3c0005a0800647276034812c080005905c494815a38148000140a7b00300000880220804807000504801808000f105651482760828fb70001f88062,
  0xc86108009a500814006c0800b2d0036fc80e60ed0200010080018d01a100810a2a57a4006c080033b017d1480485ca2a4001c0803a1501152c8014122894002a087ef000220800db7002574807a0801697000cf880e8748e18011036cf38015c7f1d10002e08001df856adc8018080008308000c7020e45003002c6dc003202cce000461597bc0032080025f00aa5080640807aa500bdd8822a0800f47005374807608001c9b63c8881b608128e10006cc8062460718003c08000ad08002bd01b201005228010400bc1aeebc002408003b942fab4804608001390345f0816408130cf001ce880f40800853d48b6080f0080009d03d98080c8081aeb500011081843873a8002408013ff004e60801ab226ac00060a8ca0000a08019b500a53c8032080239503bd088030d07a88004c08015111e621080060804067000bf483b40800355006bf4802a080015b116b38802c0803e410217708072,
  0x9e521b0000148292080969d000210803608005db30cdbc80320b6860005a080d685001f24800a08002b30073088020189e3800061d44e4001608001b7160f20805605fcd4004c08015671378a480080808df701361c80580d5f0c0020080c277001c94801c03d7ac006e08030b901ce08809aa9e39c00800833cc100004c83460800959001c9882fc08000e9010f7080060811351000154801e0c89d8001c0806859017550802408002a1006af8803624dcd4013ad52f98000a08151cd00024c8096080999b000fd8801e080363b043524809c81c5ac01408e46b4008e080a06100ade8800c14e2c0000202bcc4002e0801c2d1004a0804ebedf7c004a0808413004c30801e080138100647c811408859a900001c81d8080075514cae4808608027b90009d0801c080f8710003d8800c7b33c0007231940400243cdd4c004a1a3f80005208007bb12cf3c824e7af6c001a4,
  0x800bb900d03480040d53b404c208001a31d0e08800c080068507f110802c01c1c8000c0800043094c008046080033b03c654803e08007e10f5e1880283415c80014a98880003a4a4d2c00301a8a94000220e568003c080ff2b000190801e0805bfd011c74803c580f340016084ed8700003080060801c2b00dd34804a0ee8100096080b6090095a4801003630c00860839ce5000058806a080aced00c2f4802408314b300005480fe080003508000470653c1404201cdd4008a0802e37005b78812a08811c0080046b94008e0897c3300007881fe081450300378c804e039ae0000c035598008a080108501134c801a0802c9f00164080a001dd00000e0428e40018092e9400702cdd5c0068083632300022c803c7b1bac00aec3a7b000d23d8f040376083659b00012080924013cc00f6080017b27df3080b2080035f1c24d480660800da30023a080e6,
  0x8002c50915cc80320947b001da087b7a300003482e2155338000a080028108006bb005dfd004a080128f008db080040801dd700496880780803c4f04636880140800119038750801e080087100fee480402201f400740803aeb00272c805e1d57d000063a9d1c0020084a5490001f480280800059062214801814568c006c0d7f340012080940100f7f8802a0800959004b9c80060800fa70a4ef88024081cbdf00036080420eb5b400300813cb500324c80360801807002bb08014080281f0116a88052080110537cc4484e23086c002ca3e3e0c01920801979082c58800c080024108857080820801855001d7c801e080049d13fe308014d26f38002eab951c000208000ef059fd880182ebde80006656b0c00522fe878005608b8bd10000948064681cfc00c00800c250c10d4804473b73c000a0235680048085f2810000788030080430704f0c88032082c67100046c813c45651c04ac,
  0x80130d00d7e481b60c0488002e0961b2700000c802468d1bc004a1b01900118080337900f6608024080201100cfd8800e0801fa501ff84804606f6f000689d0a2001b00800107083d4082c4115d48004617529c0024254de4008408000adc910448030049fbc000208043b50024b8800a080010100f7bc805a080007f08001eb06aef100368dd11c001e0800a1f214098802408000355c97c080266274f4004608072430121f88090021588003c10dc700026044f0c006622593803b8080009d033588811405e560000c085e92b0000d8803808ae0df000068805210334400120418b0001a0803b59003ddc802208000350ac488805c08ba4e70000a0808e0800329ce588480b608001d313b658804c02f580001834f7d00038080191b03e4e080120801247102a7c802a03c5780102081476500095c81aa094a44f00001081f04416f0004808039a705a2a08006,
  0x9f01c00123bb078003008001611d13b8810e39b0ec01906b0a3c01580800067024f4c80640805c0b00b2ec80068daa2800021f426c002808017230346d4803e2a77c8001047c8c8003808006ad00c628802e0804d51001cd4800e978c50000444bab8000e02566401560801381005480801c08007cd00aa5880080800035080004909a26940b2351f5400901c7de4001a080312108738080600800bb90f3ec0830c032af8015a0e09ac000c0454bc00840802629062cc4809e881c98001008014b1006048802a082682b00021c805a8d67b0009608371930001a480e6080035f102278810e0d483c02b2082fe97000118802a08018c1007ccc801010f674001808004cd012ccc801a08093970009e0800a06cbac00666f84c000626868640084b89f34007c08063ef0234b4806c123abc006605bea80194047830007e,
  0x80010d019750842607e0f40012aa2520004092a060004e080062f31e5ac80720226e00024080157d00a0c8803c58692000140800bf5106738803a31a85c00385e2dfc004e62634800161791e400062f97c0005008004b1077560801208023b10440cc80280801a11006ccc80920801ca50018988184080655701d28080260e52f4008292013000a2080279d009d2c806e0cfb500010818af0009c0800a6f040578817c5ac7400060695500006408002ab08002e7005d49024c0800125044d608024080158f074628800808101bf001c888012080045500427c80400998dc0204079464000e3b48800012080170f033c8c800c080240b00137c8040229ddc002c1ed2340030081273900033480124c0b280016080006d0d0854801e0802683068880802008001bb0412c08304081af9b000108807808005111f06c883424a7da4000c080001308000976b286d0020,
  0x80013d5ca2b4809a08254800020d505c0036080a0db0006f8804e082557300025c80b208004c704f998806c02ebc0002c080166f0011388064b092e00038081c2890000b080180800d1f057c808016080556f000cfc81a00ff9c400040813d8d0001ec80c6080028701b18081a6098071900001c81f008002a503a05c806203c6b0002808046270204c0823c0805a170057588036080020b080027706bdd50010053e44006e4cebe00064086f7a50000788012080430f00054c806e240d280048080010d13bed8801603576c00563851b000600e52b0009608069c500bf7480760888780134080bd8f000190806606a7e4017408004d534c37c800a08018df002dd880120802f4d001a94802a08003df03d9b0803c08001a33bbe48801a11dd34001c0a89b1100000c802095a66400a208006650046a88046080122b002124806c1295940008154dec01e60800107522ba881c00e46a801dc,
  0x3142c000a0805bf301bac880980818e830010d88096081a3b900028c801813bd5400540de2bc01000813b4016e0800abd001ff882a60800c25003894821c082665900048c80140836c0b00010c806c08001850e5dbc803608006fd0815a8802208038d50020f48038090fdc000a080085d0b98e083660801a1701349480ea08008e109e64080321ee314000608327bb0001d0801202eb74001c08030e50017348026081c46f00015880b4041ec000060d3ab4002485594400124ee79800060f505c001808016b503b17c8010080014b02994c806c080024b9e82e482f00eb48c001ec507f80054233e1000242a5138000a023f1c0038686384004e0b3ceed000008808e01bd1400120800da3010788800c4a2950016a080033b042884804c080358d008b5c82be080102b012e588020081f80d00024880a8084ed550000c8801208047990005cc808802c43c0014,
  0x80016f117d14809808006794c50048066080035f00559080522a98ac003841c42c01ea1889b8000e04a56c001e022bb000a6080160f08c58c802008018d103321480463dcb4802d81242380246080cfef002dd48064082823d000174803c088ea4500006c807e0802e370296a0803e0800119094304803605a128004644f604003888618400300800c5b00dc24807c02283c00020a0ae000822abe14001808001b108001c1013fbd009c0820c8f00071480063038880012033e7c001402557c00c40a3304b00000c80bc07103c01180800e2f0a104c807e220b900132080c64f003a4480ba1b08280194081961b0004308234080a7930001e880781d5e680010493a58003c080011500e040801e0808b1300240c801875e73c00ce0800b89004d988018080086900fef8802e080188f00e28c80681a639c004608004c100b4308042060ec40008,
  0x1662b80016080483d02a42c80120e77f800180802c5900c3d8801208031610852b48012080001f07ab80801abbf7cc007c2197a4002c08004cf030c74807808004e100657480300806f8f0003348004080028d049adc8042240720001e08001e70b7da4800e0843a0f0003b8801008000713dabf8801e01c0d400840801de100813c803801ca24003c08001df00798480540802173003a4c808208000bf016b30800c08021dd001368801e02f37c000608483a30002d0801816a7c00068406450004c029178004e088434000c01d3c4008070eb5c010e0800d5531ee7880c408001f7be81808078080175d000990800264d76400122cc558014e08016db003abc81380697a403ce08006651669408010217fe0004408176710002c8807e03fe2c0060033e8400b2080c3c7000a68812c4112a00030080986f0003c0800c0805c7d00271880080804f7b00eb788076,
  0x800f0b67bab8816e5082dc00340423fc005c173e24004c32751c0008080692900af04805e093c180212080a2af00200c824c080026907de24809a1e889800060b0e8c007a05a44800240979c9f000010802208003b307f6bc802a081dee7000138802c0922f2f00002080062bde1c009a164fa000060841e81000324803c91aafc000e0800511192b00803c080a2800660800a1336142485620807a5f000c188114d53b100012082cb6f0001bc805c080041b0142c4800a08005db059820800e2ae2e400420800b99005bc08006029e64001c22620c00a213e048000808000ad02ee88800a083467b00027c8048080103d02fb5c80aa60c110005e08033d300185480060800151080065301cf9900021f3f840006080259d0089d8807e59d39400181a692402580800c6d00121480063ad2900708acc360006408001cd013d288030d319e80038,
  0x80025900e4c080aa1ccab402d40517bc010e080014b6858d881b20802047000e5c80e808008a52b64ac831e080017b024df880020f7a6c004e6577b8009c0811f87002420803c087e7800100800b896e3a48800210713400580e2f2c0008b7beb4001e2d66280024080013708001bb0432810004082ae8f00031880360217ec0024034b54002a082a011000a5081d612616401c0125ba400140800c77282acc8072097a380066081c94f00160c82ce09587c500003081880811a79000340803c0a5a67700000880720f179c002208000655d23a0805012328000a0080b5ed0006c0803e3df4fc00120800d4f007520806c0808003003868801e080207d0310c48022080bcab003768802408003fbdb0600807a0800a49008984802a052fb800dc082681900030080063fb1b4002c403ed40030147c1c00ca080386500553880d803bda8016858180800e0,
  0xd949f4000604c1d000b408000fb0e5a8880680800af1011098801c027e400020087f8000229abbac005c36c02c00220f5f40002408008ef0bd678806654d4c400fc080035503293480c813543c00061eabb8000c0802a9704a780833c080017f35a2788288b0265800ca0808d4100038480c6090a68000c058d40003c08030d10042188012061efc000607f54800aa024e0c003ab7d6b000427f0e9c003613b2a0008008002e30240e081a219cc2c001a08021f50025888012374794003c03d12c0060080092503dccc800a075978002003e8780028080091d0338888002191d1c001ca4865c007a039458001c08002e719a2808014023de80046080003b080047f0f470500147be15c006439bfac001e143160001801b4500012080d195000aec809e081e8bd0009108028,
  0x814603001d0c802a08017230a70308048105500003a08006cd005dfc802a080a1fb0005588092080132d06d43c802a54c7c005b801ee30000a0820c4b000f8480180510e40056812960000a0804e5f007f8c8272080b23f00084880de0bf3a19000004800a08003730276a8806608142610002dc80060800f0b2afe40804e02325c000291a5a000340800e4b0062b8802608007570de92c802a0809ef9009158801e0803e4106320c80100800a7b0027cc801e065280005008007d3030d6080060800607094d44800a080047f036b40801e37329c0024080153d1051bc804e0800623004b6080cc0800f5b007188806208c1a4005808e41c00241a58e400ae080899b010410802a0a107c001467f4bc005e08002ef0100c8808c080052f13aea0831008005a706e580803e0825a4500053c80de0dbed8006a06786c000602c0580006080035902bb248018047574002c080051b11b234804c,
  0x800b298cdcc0809681addc05d03570b40048cde4a400140766ac004201ee9800640800301080041b00a3510056082f4bf00038c801e341768004e09e6fc000a2c82a800240cb670000c0828529000078800209d514001e08040df000d1880300800b47001978800c0870225000040800a08005db08e254803e1eb690001c080634f0272588014a7a770000a766f14004408e052d000014804e3baed800242503d001b66b10f400a2079820001008000298e1e80806e080079f00b39c80f0bbbf340034080847700042c809e08004d5119ea0801e080065b00319c833605ee88028208114c010206c730001c4fbbb8001209cffc001409c31400160800097020940801206db5400a20800e21428da88036364d1c0036080894d00f18081440e7be8008a0800043b417348020080a53b000314802808007cd0104048038,
  0x4fca00028045f30007e0801087012c6c8054023fc4005a080694f00b62881282db04800040806a93001e60803008007eb021fc08048088d66b000030809203c4640046100002b345f0080428035ec001202341800566076ac000c05a1f4002a0800565902ec0803c0804a6b011138803a1d435400aa0801fb5001900816055efc0001a080927100815c807008009d901d484805c08010790d3fc4807e0800a8b02f858802e98103c0218054c2c050e080014b061410801a08011f50a4524801c0801f010007d4802c08078bf0003dc8006080002f0b8000801e08061ff000a248036080321d0011d880460800119080044502ab4d005a0b3748004e075954000c0800283061f8c80020800acf05a1a0805e9bdef4002a0800773042db0809e0872dc9000074805208003356d5e7080446ce318001e0534c4000a11e038003c080543702dba0803c080085919b28880e607f414014e,
  0x1388ac01803481bc0284085f3c001e0bf288001c0800b939976e0800e08014bd00773c8082080009508000a3409801004a54a0ac050a0803d190073888088080098506ad28802c0801609010ed0805e828e64000818a3e400363f774800120485cc0058080529d00378c802a08012c10de87080c645d56c000208012b51bc8008076081191b004164808a94aa0001dc03d778009c08000f11bfe9080400800d85006510802608002570093f4800a08050930014d081320800067080023b03a9d500d80800be1022c748056029bd0006403a09800480915ed7000018806608004631c0ac481b20800ae78e481880cc53fdd0002a422bac02a4085b24002a080010708f22080020800e576a730c802e0800017203a00800802b5d00016084c2400c2080179f00b9c0800a0802a13001a6480080800493003fc4801e067d2005560cdaac000608005a700604880320801613010f648012,
  0x8005950884f480300804771011c1c801a08106eb0005908070080396b0004b080d208051d300b784801412184402740800c07004fbc80e61daa7000d64d9d6c001403b8dc0198080118d0116fc80c60801bd9044d20802e0800f4301875c80140803f670016fc800a080071f024468804a167be400180806ae7002ce4801c08003d722aed4803e401710001602b7c40060080055d00b9dc801e31b618001e080007108004270c0e05001e080035f041550804417e5c801960800d2d00303c81be19ca800016100004f1809e4804407ea04018608015170044c082c8072ed0015e01c39c009c3d5b1400340800a852c130c800e081f5fd000878801e08b1e9300001c8004028b6c005a08002090417c080182cac30002a5c16e400120802d1d00508880067603ec00ec080063d00a0ac806c08010f3001c9c805a079468002a0803cdd000fac80040392dc00060800511003e4080d2,
  0x10d17c007e08009057f32f8800408001a5012a808018608df00068023f8001fe0800dd500164c82620c1140000608003cb028644803c080a3db000a2c804208006df004818801808008155bbe28801a0565fc006a09948000980800b001ecc5c75800067b6f7400dc0802b4f000b7c800c05057400060b21d0000c08005db007d2880362431ec005059ae9c00d808000c508000c70811b500640a698c006c0800fa301e93c80182571e400148afd9c002a08e15ab00001081cc0800101d405c8834e2d3cb40158080060d08006490027450022b4df68002408003fd094500801e39537c022eb678880026044174001e0800b150c99a0803a9e86d400143584fc0018ab46e40046bbe0a8007a01fae400120800f0b00c3d08046066e4c00da54367000160c2b7400f80a648c02644812740034,
  0x1963a8000c08008530087a080300ed2800024084f8af000038801001abf800860802b9701055c801c080098901f7f4800874ded40046080405d009858804809bd985000018807e87312c00ae051ed0001a0801bd701c8ac81c608002b3a45710801a08886c90000c4801e0800125069f208036080093560effc80067b0ba8003412a5c000c00800313023940816e08044a500338480d40801dc512c884801e0800bfb034d0080ca0814017000b1c80021dc3f8003c0806ac1006290804204a4ac017208001cf2edbc881c2080006502ad1481e8198d3c005e0802bf3009f78800608023630278dc80b0080032b0cab14817866c7a4004e0800c2f066d80803e08013ed00251c800431a27400440800b2900866c802808612610001448024080157f008f948042031cf80024080371b0249f080320806a8701912c807881412400de0805fcf001700811408064390033088078082415100018880fc08671e90002308036,
  0x7e67c4010608005ab215c7081ec0800e8748a458818c080009d08001b12daaa100080814f000480802e2500f28080120cb2b7b000004800a08000ad080016f0cbe690002151fe4006c08004070042d4800493065400324a1b0000601eed400016080035902630480140800a316ce51c82dadca3e8004e0c792c007808011810019ec800e08002390996d08084049f7800760800b47003dec80b041aa6c029a0801b231ed98881782c9ef8010ed6b99c006228b09800100a06080086885ba4007e164e300010080130d00be508012061f2c000e6a5e9000280800a7f003d2080660800c8300324c807808d51c002c08009c7588e54807c0f8154000c083b52d00018c80b008876fb0000dc81ba01cc080080870028011a08040bd000a34844e0d03c8009e08025f901573c802a08032f3001358804608000e908003df01a3dd005601ddd000580800a6726d1208014,
  0x8003fd5fb3b08014047ab8003a080017503f32480144c019c002a8f51380096039b5c01d408001cf070a1481441430140006c2d950000408010791046588012080021d2a6804801401c4bc002209acc800127c2bf40050081a231000094802e9da4a800866106dc003a08019db0a8b8880480804e2b00d93881aa080017f218bd4800c67ce2400500ca954001e08014bd0033e0800408006a141d3a8814a0815db100039c84aa0808fd5002bb0800e080202d000fc4803423628c000e0800713004bb0804203590c0018080aefd0019f480a2080003b0e34b880d003a3f80060080026500db18802c0800c8320bba080102e0f8000a40801d23000ae8803c080019161aa4080520806be1000744800e0a8a0000a6080296f0515f480f011a8dc0008857e3400520803c9704c0e0800e083d09d0002d4805a21ab7000180801cf90060a0806608003f516ff6c821c,
  0x8026c300ca28806402ece000c81fee50001c5b78680020080529d033a788016046674000e29915000460800eb70580a4813a029f50015c0800119013df88192b28dac01ce0800445005978816e13a18c03360816403001670803008038990372d080281838a0003c08000350f6888804a08023b1009ae4800a0801069047e80804a08c0cc000a08029ed06a728801833c0a8003c023d3000124bcc24001808024f50350c480060800199039b70803078c63000f00800ef90029d0805009f408d000010807003e49000260800bfb02f8ac8006089d680028080075502713880807f05c800a803eb48004608010f30103ec8032080187f010a188004080112d00cae0802c030428007c5112f000240d0c9804580688a802260800b6f08954480686c3fac004e0808e790002208024b9a17800040814f21000390801a087448b00011c8016,
  0x8003b300dfe480720800107014170800a2293ec00248b146c00146e14fc001608049df0212a080d2053b74023c08954c002a0802cff0064d0804008010af211530800c7b8dd800500803b2d024ba88028080058fd6945880680857d2700005880960837fa300013c801292e8880136100003b6cbd3c81820804b8502fdf8807c08005a75ade60802609649c000a0558c0000e025d2400b80800d2d0052a480f00800199080024101077d004806d434002c21da6c0022024dc800322b4324007e03741800400814a01000468806e0816a1b00083c800642fe6001620800a630052fc810007512c034410129c0018083dbdd000094801c08ed68f00002480ce0804f0901343080ac087ec7700016880fc08002e70531c08254043ac8001608001335b575c805c08032a701374480100805afd00174c802a080023b08003050155410066074fc4007a0800107080013d1ca80100220801b250065ac804a,
  0x9bec000360801795008bcc802e080003d0b24b8801ed7d8ac00120800dfd6048a88024b7eb5000061971e4004a0843ced0001308016080351d002b5c80c608005650060d880180800a67008e38804208182c5000e64800c080002f06cc3c801e08006a10323708032064e4c014a08000830553e8857008003b96486c8823a08a9d6f00004480e4080062b00364c80d008023f903b82c801e080038b0f9900802408004276b197880060800989011f9480540804787011514800e1303b8002207a1cc00120800083607980801e08030c7000d5c80260bac580004080006508b590801e08039230451bc802026597c00040801915000ad48018b09ae4002a08001eb1246c8802c080099b00a03080100b0730001e080074b01194c80080932fc001008095350053f4804808028bb00d3a4806215007000f0080628d0006d081540801e1704db388266282cf4008e055440000808000c101427080340800a13014838804a,
  0x2f3f4c000608001150241988024045060000201bd6c0028093f9c009e080844700325080540800c31090638809c01f130062408054d102694880840802ecd00aca08040083fe8d000360802a03b6dc0044080690d000df4806a3012f0008cbdf9f8002e0858b8500003c801208004a9022c3880660800f594c3f74802008000530e174c80a0aa5fbc0006080009502eb008068027b30006008265fd0000b0801840d5c0009c473198001008002d7097c088060080008b08000a31c0189000c0277b00024080188f011bc880d20800cfb0172bc81220800d8d04cc6080fc641b5800041f8ea000780800b29004050806c08678d300013880380800bc3001b98801008000e901e978800608003fb005244806c08001b70f6c54830e320ed802d00cbae8019e08025cf000b3c802e0f04b0004a0803983001034800408009efcc939c800603c8b8002608003e507e65c81b00c127c001e,
  0x802395067a7080080752e0007084864000840800529590a488008200698006c0496f00024091894b000038802e08001df1769ac80a423610400d2797b400046bf24f400121a72100006080749b00320480e6081515500059880a2081326500053c803408952f10000cc806c0805e4900990c806e0804955041f78805210d52c0002045190000a080a44d009aa48006065130001e0807d77000294801808000a305594480960663a8001808001b1008f588014080355100e120807e17dc1c002e0801fe70046c8806c38979000600800551022ad0801208058bd0017f4865001d194006a08008a508a97880180586980002a3387400900800a7f015f8c800a080092308d990800e14fc3c0070d6133400da612b80005403c23800160803c4301914c800e080085d003cd0801e080146b0f39d4805e09325800da0800d0f00526c801808013af00212c8040,
  0x800269907cac80160814065000288800608010fd005d54801a0801093023968803c08011f5001df080100800329172b908036b3c5ec00ae08005cb96b41886f8083ed49000628802a080038b180cbc805835f40c003c9bfe2c004e0800167cc6d2080780801c27016e908048080007f037f208002080e25700257c80401618ec00564ef85000300eb8b00028086214f0000c0801a0448b400540801b2500acb4807e031508000408001b1080023b05f6a1003e0857947000124801e0804e3500b5d8806a16c9d4006e08019c700728880fc201c80008850c13001a60803463000e7480480805c7700be4c84ec02f0240042080326f056648805e942c0c0020033e0c001e08001c1080030502bf0100042175a8002a080024b1746fc80200bf3145000004803a082a0bb0002d08084082f4170002b88062080db2300152c800a0801b3712a2f0802a08002390d779c800c28e84c002c39460c002a08000e5038f188064,
  0xc5fbe0005008039230007c0800608071f5000e3c8046080040f003b5882f4080a1c3000b408134080d1590010e881ae2f7ffc015008000e90175bc80721fd65800500806727012568803c0821c850001a0801e157c0c00780805b49000cf480540801445118124800c08002230312ac801218de1001140800b11070d38802208039010020f4802a9b2c5000081352800006080042515327480420800d550018d080820847f8f00042c802483c6c4005008007b549585480b208012bf2ac12080ccb8216801ec0998d001a474875802e40800be903ad6080220800aed065c04800c10458c00120800373081ae0801e0806d7f007554803208001991b0400806408006070174d8803c01ecc0011001a4a001080805035001070803c02b29800ae48f884000a0864d8002008e3780040044dd8001e0826c2700009c800830780400120806c7d016378805a0800133195fdc8168,
  0x26df800ba085b54900008c80fc08129d30000c48034080166f004cbc81fa080b04100028080e801c470006c08031910053e880028e115c0010080169701e63c805c08003df034abc81dea09bc0003808002e7012a9082e00211b000200800c73314210800608002810148c48084022b8c00780800bb907a29c804010742400600800607006f548012080010f016428800c080103d00b1308018080289f01ea20800e0800101080037701657d0010080aa5d00057c80da0800c6100425080603af3d0000608160730001b480400835107000174800e22dbd8006a080071f0026f4807e05008801a40874f6900003080aa08003fd01b2fc81d2080148d2eb738805c080004f080022d08fb01026a08557ef00008c81440802dd300ba1c801e08069170021c880100803a6d034e18807808005930b29f8808a05790c00020800427a5dfc0819203d69c004c0800b7ba6b75c8042056d00001e64d93400566d8ff800160871ab30000248006,
  0x8001f7018a38800c08039bf00ba00803e08002ab03ee0c804e0803e63016e38805808019930009d881bc0f6fc002e808001750f669080fe080078d1812f4804c0805245006534802a0801e710034f8802008089230002c8803a02736c0002c212f00028080018502d9008008080014b06ec3080224b951c00123e0ec8005c08005d502bb50805a0800a311f2ab4802e08031d5000b40806e0803e0501e7e4808a0800b47002a108040080be2700273080d453028801200803c1101f0a8800a3076d4016a0806d0d00a48083fc0882c1500005880100c4ab8004808000712480288008beb6f8002a03661c004c080064111064c80ba0801cb5000fd880242a17a000540cbce8003006e3b8004e09917400200840c400700800ffb00363c800608003fb034ad0804e08005cf131bec807a08015c11fd240809602be4400580800bc3244d7c803c7479cc001439343c00340806085008c64804a,
  0x93bcc40044d8c4fc0006585f880004bb89f00020143c30005a30a6e4000a0800df3029088803203588400f40800bfb1217dc838a080178d03b38883bc080ad5d00505080040801bd11cd5c8800608004eb1132bc80263bbf300072082f09b00013480a00760740044080070902f1348016a14cd80060080a98700ba48804826e4b8002008007131c11f8800c15c9b0001e08010f1060f4c80c612345801ea080179b0035f480ec0cd3b4003426cc1c000ecbe3a8004c5c3a0000e608001610157ac838803ddac013a0802e03024410809a1272fc0012080074f00a0c880300800eed4df0e88036080eb9d000e0480300ad034001408007cd1f82cc8028318ef4005a244500005c087e4d900018880ba0484240018080016f08002770327f500480804ffd001bd4808208004190480f0818c08119ed0038b880e0285e0800064e4814000a,
  0x3b214004a095eb8000c08033350004f0800a0800083080041b01e54d003c7d289c02060828ba70006e8801008036d100e898800c42c840002c04a1e80028070e480026088c66f00001c80284b698400da08005170953f8801c08a946f000030808402113800448a1c0000ae081f7ab000c0480ee06bf5800fc08008e1097e3080b008209ff000c1081d213899c001808009f5003ccc8002a0f9d8000c021680003a08006ad0931d4810e0800d6900159080c2a1b964000408013c3001ee4801a8d94f00196080133701278c828e0802aeb02068880320836e1d00005c801c0802581051e7c807808001d300e7fc8038080332f0004b48006c5ab60002204a58c004a3fcd8800d2409b4402d60847f7d0003b881624c65d4000601b7b800045eaca000123c549c006c2f6904000609631ff000018802608011f5004924815483100c00fc,
  0x80a15300297c8054134c7c006208021f103e1e0806408081bb0025c8801e0802d8907efb4804408025270067ac80361053b8004e0810d2300163c865208002234f7bf8806c082ab1d00093080500800ce34d00b08180080013d3a2a3080342c15b8002408007f7431ac0801286f1cc01101cdc84001c0bf4cc003c081db3d00057c8060164b74005008d640900001c803a5fb488003c0801565002100802a0803ffd042dd48014080728f000224805807743c00384a038c000c5461040048080bee7004bd4801208346870001b880400401b800420800397ccb85c811c08022e501575484862d6d70024cbc6588003a6a6a64003217416000881faeb000240802ecd005b68803c0800233006f9080900805eaf00795080804d3390005204f05c0024080b647000384800c05cfdc00067d48a000ba3134dc000e0807a2d001bb08004083d7f50001988006,
  0x8013ed014424804e30051000360809f8f003144800208032770010008018080006103d0f0804608007d383b524802c04ba540046080046904206080380805dc70002b0816c20ae28001a03a514005203e1c000440802f7500077880d6083b6ed0002f48038275d7c011e080580300ed60809e044a7c004208082b10006a0816208449870004fc801008005cb008b5c8006083cb2d000210806c8c8d8800b60a514c006408ac5f7000024807403ca3c000aa30818008c0801d7b0301108012080164f00772c8016080008b080011b1674c10068100b70007e08086a50021348292080becf00021082b2dab65c02be042810008c081642f000208801243e71c000c0800251059dbc8018325b94001808038cf009bcc802208085e10004f8803c0805e070009008042202f44000e08000fb0174e0803c0d9e08000a0802f83090834804408009a90180ec802a080095f2afd58806c080229d0065e0800a,
  0x34998019ac58c7c00603b458c00b80800815012edc80d8928fa400b408004690b6a2480381f5e84003608046e5007570801e2e672c0006080112d002678804ec8ec3401920812f3500050881620825e190001e48136af61b80024080009708003b903bf7100ec080a83b0004d8809a3f4c5c001e06b56800140801f49009c80807cb50c3800060a292400420caa5801f20879c9100005480a4081aadf000ca4812c216c94002408041ef013dcc801e064030001008173e300015080140801d63157af880580382380096080048159010c805a15eaa8000208046cf003af4800a080005308001670fbd01006808012cd00101080480800515008b6082d008000bf03ca0082ce08006d9004e6c80920800293dcbc40804674bdac00e63d5ef8010c08009f703bcd0821e16f37c006c080bafd0002d4801c638094000e195fb80004932520001e27cb64000c,
  0x5065a4002008037df00d57480242a5dac0052cd0848003e080029300a4e4804e08004090046f080480803401000ac0816e08001af00927483cc0825753000064807003c5c400b4cdfaf4000608016e5000a388042080672700d344800808198d300055c801cc640bc0030100026501e984805408763c00060814731000678801e9bbf7400ec2105140030080493700c35c81d45a0884001e28bf4000640800007280de880a833517800380800bc305c30880603daf1800540844f0006a0433140012078d0800240801949009750804e0818c6500152480063f4488001e1a6d6c000c080179f00af1480360800191126bb880a408455e3000220819008012d10123c0821e087541f000064811a0968b0008e12d1ac001a0801d3f0019008034080184d002028800c067c800024080038b00a1b8803c0806ccb0003c0804a080e2d900013480280d437c008a,
  0x81a23d0015cc80020800f6b00ab0883c60b3a6400180c9f44000a08069df001d58804825759800440800a3111000080b2adec740018428bd4001a0d6da800460800dc91c0d04807a080d43b005ea8806a1046c400183a092c00c00803b9b003bf4800e06857800a208011690b3b64805a080267b0017208022061fa4001a08123d9001b58805202604c009868792c002208029e90050d0805408cfed700001880260812e770014148048080013308001f709cc4d008a080077901b4b880b80802b9907d0e8803c55cb90000608019c70bd9fc803c080425300120c80f8080024b08003970083750478080d40f004bfc80660847e6d000060806208036d100083c802a08012c11d8df88024080023b011a80801c0801039010218805c0801cf30a8430801cc4fde802960b19a400fa08001850444a8802c0806e030006a08004080472f020b38805408052b1014df0802a495eac000e03f7c000042d07380012,
  0x56c4001c8080023900dc5081d003e230002808045f5006b40801e0805e9f0053648008518c8400600ccfee3000004802820679c00060978dd5000018800e084fc3300004c8040086364001e070b00003808012410375b0805a27fb24005208069a30171d8802010df48005802d6180324080dca9000600824808004a30080908006080074f005c0c80420e4520002a029794002e08001b108c9d0806808009490300a081c02ffee0004a0804dcf0008a480e2080153d044a4880186eaa6800f60989f401ca0316e8002a4a5dbc00280803bb900189c80120830191000090801e149424002008fe6c004e03e48800720800ed100a024802a034340019008001330109208488621170003c25e7a8007c50baa0001e080a06100c1a4802a0835b730000f0800c080033d288948807a081334001807b20c000a145740002a,
  0x8040df00060c8024080009708000fb5c91fd000c08001df0cb19c800e02e498003a0800c8982d0648012080204d09c810806e03e60c03b85aecdc000608133690003a8805001cfa8009c080035b01eda0805e0806c5500024c8036093d3800a820e248002a0800b7b0283a4803008001f300b0f4802a0869c37000120803203282400604325bc0024635f8c037808f294007e3efac800220b6c34000c0e93c40116080078d31c60081e081db40009c8d46780036062ce4000a080f3590001c8802a0802acd006d2c80680cc41190000048130080002fbcefec800c08f18e300006c807802f0dc001808004b1490f8c804808005770038f4806e08014990028a08018085e8730001f0807c0df3c8006608004455cf54480a4058a1400f00803ae10004f482580850fab0000f4802e0807faf00d548806c0a79a0002a080009d018f9c80260801df5005440809a01c8240066,
  0x103ccc01300812d73001cbc800e082a7b70009508022080061108c48480260800425029e0080460805045015aa480300c86dc0018288654030008016d90042548080098b1c01600264e4026a07425000b0081d2cf0000b0801206a95400a201d63801480801d3f09ecb8801aae7fb400223cf180002419dce8008c08004634147a08004080001708002ab16774900080800c5b05db38807001bd68001a04228c001ea6f5880060080069d3de128804c080035900636080e008007bbb0dd60807c0ba7f8004204f6a40320091853b00002c810e0801ad718764880b4085a7270000e080c604db54009638bad800102fa07800480803631000438807a09b29c005a3114d000e2089fc4000673d58000900800305005ee0805408000470c7cc8801208676e100003c80440801c4f0949c482160800827a8cee081b6080f595000ab480ac080183b005454803c,
  0x807115000670800a0856a910002c4802a08049ab000d988068178e58004008002cf0f1938800c080042725026080a22ecaf4001a21b3d8028c08086a7003750831430704800040800f0b122b2080264d64bc002808001c9010464800817cf0c014208008db005cd0801202df9c005601da20002e4d4a2c0062045a40000a08005f301119c8002080038b16f28880ae080e545000d54805a458768002e0806dcf00b3c4815c080187d0014ac80061cc21800420800419132f54801808002bd7ab59c801408b4adb00002c801e0824e0006008001370fb36082aa084bc7d0000548312080014b0280f8802007d61800400a0698000e080123132758480364027a0000c082cb8006408012cd0e0d00800e08002e70d822c803c3061540028070d04001a1a7e38005408044590217c080240a69bd50000088058a63e18002a08000c51c949480560800595003188801e,
  0x80035b020184804a0800347112468809608021e90014748082237948001a698f8402c4080007f080028d0c8ef502a408001a300a9a481165b1c1802d00801e6d00b6c8813c0859827000030803c08003fd0046f880425da38c00320803d730003d0807607550400060821ae5000af8803642c51c001a09fdd80048249b68002a1ee2e4002803d95c00120803263001680805c08001c103579880280ae22800060802f410028d4801e08000a3017d3080480800101013920818e97e65c0276080094d03fbf882820800c0707e6448162b889b0000a129114001812d764002a080011b13e40880a401e6b0006a0800d214e3c848048080045d0a6704800207f53800181e5378002e0e411401260800eef0257d081aa080733d000804800839b8ac0012081023b000c58800a0800029178d4c805a0800e95437a60806e20aa1c00300f543400160e3e680044,
  0x8024d700066c807408010910041bc801008002bd0ac56c802c0800923ca9ba4807c0800191111b34814608088cf0050d8811e0376a4017c080084138f32480521fe1800002033ba400b8ab68c4002c0b7b2c001608079ff0002e8802c5b5c50024008004190066b080dc08001514f1e98804a080033d004b2c8028080946300063c802c10a084000a08020510073388044020da0008208039a706e3ac800e08000136ea200804c0800f592530c8801208003df009a2c81ee08000610357f882081a85a8001e287cac006e081159d000740804e080098f021c8c8016927738006e0802bfd00136c805895f6dc044c01cf34008e035e38001e080316d04fe24800c06281400361270680048080045d0070088008086091100009880161acd5400626a2cf8000a08003a10175bc802c0808aa300df1c8016081744f0001b08008251440004202cd64005a0800175080026509fa290016,
  0x8d51800d00801391005e08800c08005a7005be08026245c74006461a3f400545f6f4c004408006830dcc9480481d843c0016a27fe000ae081cb490010d4800e163138000608003ad019fc4802408003a900dcf480e40800f59001f1c84240801b910012248044085714003cba21c4000408a654003206f8f800047ca550009680aa14000608206f30003a8802606653c00520ddd7800740800f5b068600800408004e190d5d8807808002e3a571b883800539a8001815bde800180802d9d029198807c08011d1004b30802429ef38003c080207d0016b080361743cc0006a03158008615d09400f00ec2e4002a0de6f8002808002dd87c3a8801408001af08001bb00e0c101fc080013d0b0118829a0578ac000e0804207011fc8801c08000ad01b6c080840801163117ac8801e0803f0b006abc8014574c6c00060800b8d0177888046,
  0x58e69c002ca23a3400160800853af0140812008170530001808014816f6800ba085e445000034803a0383d0004ed1c8ec00128d0330008c8cfcd800cc0801a870fbc008034119a4804e8084c8801380801025053cd8802a08052810035cc808a081f421000ad0800c0801ab902e918801c91a16000089738d000460525e40050077e8400ea01b79000780801a89024ca0801c0801acf02c50880240801b4f00c72080180801139034410802a03932400920231b800a2080010100fa9480b2080003505d390803e08193ff0011fc803a081ad230001e0800803841000e808007bb5ad20085400800a9300eb808042080118d0543e480a20da7a8002408000650e1510805a80a12c00202332dc002a080085f005e4880120800dbd03ec7480b20800d690f1aa08038151570003a0805a29014ebc8050080397d00199c801242c0e8004e080095507dabc80a2,
  0x66624003c08124070033b48068b5577c00a008a177100006c80568e529800280800eb900a6c8804e0801231007b3c801208575b9000078805008007db001f18801c080010708003d102cbe10066cee014000209358b900001080460801a6b0038ac806e691708014a0d486c02b8083c2ed00009480aca38dec006c080a1c500183c826c08020110012c4804608004eb01e9f0800208000df012ebc804e08000a308000c70b9ab1006a13cb3c01260c9e10007a574e64001608003cb2061f0802a0b3a840038136fb4000a08000e54d4d38804404a7d0002a0801147001cac802208000c7080010705242900362b068c00420803173065b38808c85b1d000600800751094cf0803408006651a01d881ac04295000902e8cb003280801cf3000fc0806008006790b2b00801e08002f51150a480d4ac1c8c001802ae3c00122f15a8002a04fa8400a80802419000f7c8052032880001e,
  0xca35f0001405241800280800ae5529f688008082e505000058814e0803dcf00aa948048133e3c003808018e500611c85404e973c037e08008591a52b0803c0800a852e58a880342c88f0008a0875f8b000054802a0e85a80026087525f000044800a349bd80036072f540042069f18000e32296400300800bb72f501c800a080028d02cbc880480b197800064e78e400203e614c002a08ce5cd000038802e080092b0ac85480063e01f00074080007f02a968801c08021d7001110801808002830232e0806c073a2800683200f8001c08032ed016140807408003a903d988802e0816fff0025d4808c0c166d700000480545d72a4014a95e5c800520803341003b4c816a01a350001605a08405ba0ec630001e03d0f400043cdadc00300800ce500c324801e0e1570001261892400980802b3d0007ac800aa3bcd80066,
  0x82a7a900009883ea080092b14972c80a002ae0400120800f17017010802008034370032f0805858b780003c08007c945c348803e080c17b000154804091bdbc0018080243d000d74800c4add8c004a08006b90a1210803c46292800dc0800107047700806e458e24002274d8a0001a0803373003814828608003fb2c11e080320800f430a576c805873a87400fe05fcb001201bf350005e6cea540042236e5000141fd308001201e55400460800be9024f78802a0802231025ddc80720801d2102c400800e08003cb0174ec805e080ac4f000b28825a0800107080018d0be82d002202019001be0938fc03821403100042163a4c0086bf36e0001c080c109001428805c080023304def08042085a9f7000214801e084cb650000b0803617d26c004608035bd02c958800c080477d0362a0807408034450004d88034088aae1000030806008001d33d6ef0805c01be680064,
  0x5e4b0001607b0fc000c09f74bf00000c8096a92d8000061980cc00540439bc019202af1803b6080028700fe3c804c0801c190396fc809801a38c0016c07c3800060800923260f3481382df57c000c080b0690004a4802c08005030060c4800a331f68007808041ab0041e8803c08007c300f42081389e5c500002080014b0228a4800608003730693e0804607c4f40002c25f10002a0800a3101c2f48064bad824005c081439f000aac80c6080d3150008b080760502bc0062778b400060171a00012647565403ba059e4000160ab17400f6021b88000e8626ac002408000d30b127481020800eb902d4408100080006d08000ad1a55c1003008014750190208024080c9b50007c8801e024d5c005408015bb00144c8012080078b07c0b080080800a81002c008048061990002a080023b9a710480306f62240016080080f003e108074,
  0x80170918ac0883c24c1564001008000ef02621480080240ac0072080704f000df0803c0803925002fc88082080bd6b005bec800808004cdb07c14803608058d3000298804c080006b080006d0679810014080043f103088803c05ee20000408001374d5b18801e080135700282c805a0864b79000198807203147c003608015f70a62a8800c080276d085f80808008379f300008081480800c9d1bf030804e916ecc020a080064715dec0813e0af11c00981451cc001e0800e7d00255880280800065027ee880200800923006d288064722d00000208077350064cc80180801a7d000c5c8018080f8d700056c806cc35dac010e4d901800480d461800d80bffd801f0080026b08007cf00730900260c7e1400a803032c01f208003f10a65f880340dd2200008080105100eff080420801c2b01379c80280a2219700000c80c80358fc0036581840000a080024165c7fc8018032f94010208720410000788044,
  0x85ec2500007880140800b9b0122508052082248300018c83f20806b270012f8801c0801d4b030390806e0808b13000d8480c60335080024080004f1192a0c0060800c3100139c801e0800685d7052880223d22c4000e0845c8f000308803408000a71d7270800e068edc00120a40f0004c0803c71003348805abed904004808001194f0a4c800c0802ea50311f4801a080031d251608802e0b6dfc00443308e400d80800841013954804c083a8f100072c87da0829ad70007c8809208117ef000104801263e540002410000c7045f58806402b83000600800035075b70805a0cb5d4001203b4d8000e080a469002294803c081b4190018d480060213080018081430b001c288010059298002a080022305a744806c0803923011d24801e08aae990000c0801e772b9c001824dc8c000208027a7026270800a08013190dcf2c801e0800293011100801a2245fc011a0802ccf02a3b8802a0802e1900659c82ce,
  0x801a3f000e8c825808711b300002c82e6076c500048080002f09ed00801a0801709000fd4804808032f90010f4802a0906f6d000038801c0df89000de073fd4010e960f1800ba08001e7143ff4801a0801df9000dd0800608027950190b4801c043c8c0002035e58001605415c0050080035f01e04c800c01e46c001e1206c8000408000c101d64080548fba58004e08013d50670d482fa4a830800620a6c8400120808551000220808208000e9905874801aab918800368f3254006a08009fd009f48840a082fad100064c801e0838783000058801808191dd000508803a02d9240032be1f90000402ab28002c08086c50006d08018080064900c6408010080100f0ec6a0800e080061f0bf3548012080bb97000aa08022080b1110008c4801834e444009208004e1005698802408001a300c800803c080d4a5000b18801c034f50003208099cb0023a480a656ef2004d4,
  0x8015f701b5308052081b47300014480f2034a98004608136c90000cc80500813fb70000f480fa0800e6b0b0bc88272080428900cf94810208093d70005c083ba080029508005fb00ab45003a04ed6800300800e9b070158801e4ec39c004a03edb8000c01f19000ba0a29a7d000014807c094f4b300000c80180395c4002a080026b256020802a080014b04686c8026080007114690080160824dcf00008481220853e09000070813608029f300a4f4808026f1ec03ea084310000c0401f8003a0816c610009e4801a0800175010070800401a5f800ba08000e57475dc800c08000df0c37bc805408000b527e604801802103c00f608005d5c603a88018082c03f00064881bed57bbc0012080130d0022a8800a0803c65007c5c801a0800751003e60800486cef800600878da90000a8800e105514008861eccc003c0800445019b2482c05222fc00520fd050001257c33c001a08000bf0800757013a490096,
  0x49cc98005408004cd0165c0802a3dade400260800ceb0211a0808a0814b4b0015a4803a4230a801ee0800443022834801008000b30532d480020802e7f0005788046054ccc00200e809c001e06ed50001608116f500024c801403c56c002408055b10185ec80a008061e10003fc80080800a49052f7c804608001f3080020b027559000c08000d3014a008012081297f0010d4802c08020a10013fc80de08020650006e8808809de180014645f50044e201894029c080166f010edc800a7cf8a80018080094904a0e8805678526c001808988401bc03facc005a1bd6f000168d129c00302931cc007e080585d00046880320801bef003efc802208025bd05934080246bf92800180826c80050081fd3b0000e880ac642b70003608008410023f48050080a937007b44800408017a5005d9c801e080a1ab00d380801a08008ef004a6c8010cecb740008080a03f00abd48066,
  0x608a800054054a1800480801e1300d0788006a95434006608236ad0001f080700913ddf00003080123dbd7400140c81ec00280802e0700770481e208f8105000010801208002331e86bc80466a458000305c0b2001bc08013d9000d6880183b37a80048080014b011d78800208014bd002e4c806404bf540006b69070002a8425ec019a510d88017208d6e0500003c8012095b80002c409288004c1388d0034a01b314000c770a1c002408015410465ec8022696588007a715834010e176ac800b4080092b13ed60815a080083f0141cc809e0c2030007c08ac8350000a8801a73c3ac00040803f5f001224804e42a860002089aa60004808000c508000f1619d51005e080618b005a54802403d74c00a81337dc00ce08000673664a08070084a8003e00d874001000802ecd04464081281019f00004,
  0x35288000c7fd32000340809a9100028880440802f7500ec90804808016f722f8a0801c08081c7006a68800e048d94002e080006508007c302607100a23d91c4000c4a53ec00120800bcf00ca50808c9383d8000c080448f002540800608009230671748004080018d080025901491d0090080399b0038dc8006340680001e081d6b700066c801e080336b0048d880600800013080001d1641a9004a85fbf40328080914f0003548452080015d0fe5c080060374e4008a081304b0001a0802a080268300775c801c0800d8b00216c800831d74c00220803af304ee408086052624004608006fb01d2f880f6080076d00512480c2430b88007008050b7003f48807a0778f4002e08004c70e8bd8800201a6e4009a0800b1541ac9080240282a8004e67e9b4008c1809dc003602c788004e08253db000ab4804e08087a90013708052086fbd700003c828e01eed0004a100f6c01fe083fdff00056080f0,
  0x22c1c4002c0804219022f3480609bd0f4000a08000fb08002e30278e9002408001cd055d7080480800071080021d185701003e0808a490016c48022080d94f004bc08048c93330006610152c00920464c0001608000e90534e481e2080d3a5000530817e08016d3001b9c801a09f2e0000a2d1c5c00440801e0701ad2c807808059db002fb480a00800fa7007b9c81384e40440278080151f000ca481ae08003fd027e8880b60804ed700104c8046378ba0001a0b280400040801247001104801a759a90005a0be0dc002a1eccc8004e08027c50a4eac80dc0800b2d2581a48050089921b00006480702d90b400740800c311f4ecc8070085ee400a2080a0db0041e8800c056250002c08043eb005cd8801808067ab02468880280cc9a80030044d1800080297b8003c080fe630012508054080103d01386880240c1000002426e61801907aa018051808198670011488258,
  0x9f383d00000c80140451540028086afff00009c80300800e955a48e4801e080003b186c308050629990001217bcb400162c20e0005c08172670003c8801c080169300da7080660a42740012149c40006c0800dbd00715880683236f801840800cfb017d9080ae0805b970003cc817c08025cd00527c84b08348cc01363f49b00030080024b0abd5080420801433001524801806caa4000808003b908006fd00620d00220800125080016f02be49001e0800a21298c5c80420bad380020074498001e08845ff000044800a09c7380026dbf07400d208206f9001388801608007db00519c8006497d90002c0800425005828806408036d10113d080020800bb70021f4806c8029fc0052080234502271081520852e4700032c80ba097bb801aa08180bb001d44800412d71c04d081568c0048450734006a10a7d8004a080006d0c8edc80580689ac000e0800d870d7c98800a,
  0x575400020197d80003608002dd00749c8052081548b000a50800809f7a0002208014450031bc810a085f411000058801e080124100a664800ab1a188008c08024f5042e208028086c64f00021080a2080655f0004748110081c8830018448444081165d0002fc80100800e3b00920480020808a0b00e6c08016080009508002830cb8d5004e08039bb0005588024080050b0439b0805a08194bd000264800c891804002a089c78500009080b408007ed01d2988056080922100023c8066080051b577010804e0826f210000c4816c080069d32118c80de080100301f200804e0800b6f007344804215f4e000326bd584000a4f948800ce080420700826c810e27755000884bdb60003c01dcb8003002170800984fa0d8001c080061711ad20802018632000300800e5903914080ea42856404f8659c5401fc0804f3f00072c801a0805cdd0003d0807801ffa0000a093c41d00000c801ab94658003a,
  0x489784000c0fa304005a1550b00024034528000604addc00420808ad70029188078129968005a045c04007c080db23007284806c080009d08000d335984500501ee1c401180800955022c8c806e02cdc80042125cd400360800119080015d0fb8e901000c9228011c27edb00066aa962c00420800305032b408030080112700f560802e0d1fdc0042080016109c900801e0800089080062302d385016a08001370800449010ff10346080041901683c807832b824000e08026b3000628803a08a73ef00009c816a33bb300028081cab70000c08024084aed3000258806208096cb0110ec80160803ca70007f880080376780022080629b00036c809c91c28402ac082a0f70000e480de08029a7075348803810e98800361b04fc00220801163027c48802a53f46c006e08068870179f880360801999094504800a320658009e3d6414003a0808209002c88800e08003f10800455011c6d0346,
  0x801d6918ac38800208018431fe8cc80dc72b784003006d9a400e612e90001aa03d8f4005e08010f108a8d0800c0800cb30a6c08801e02ce440006b3961000440236080054082d5c500026080162fd95400aa080645d01ada080f008b400007c87055800060801ca500887480060357f0001e06c624000e31a368009a087204006e08005a700312880040800599004c80809c0800223032238802a9bb4dc004407710404a208471110001388012088dfc5000084803c080009708000a3148435003008007cd8c0d8480b408d553b00003c800e627c38007608003a90a578c80a2080025f1050488024230910003e02e0640096081babd0000f880240800fa30016c0801008002e702a960801a081c38d0002bc803035b06c000c0a31ec007004415400927718300070080383502c1f0800811f18000060ca064001c021b640260,
  0x8010513f286880321538cc00101937f4000605f11800260805989001f64802203c8b8001408003a90185f08048827ce0004c082d977000078809808ca3800c62908c40246069380000a080018d060b04800208011c3005e2880c60f6a9400fa067218000c19ca700042080055100657c8062080a351004748819e08005b301f81c8372085f1970000388004aad420000c080015b08001bb05cf59001204c38c002408007c30b505c803802f33c001e08087c5013150808208e314003c221244000e04ed4800300801aab070c28800a768eac0012080003b681000802a08013f9193a6480482e644c01d0083569f00019c82ee080007f08001fd0521610004862f0800242b06500006080ae4f0030b4800e080059f005a68801606e60400120e13d8009c08000a7cedd20807203e244009608b7d0003608000c50befd48012081b4a5000f00800c,
  0x80018d0295e8816c08008bf07203080e608002ef00707c800a0801843008f10800c28d148006808239e900044883a82cc0d8002e080ff8f0005dc80da49b36804087cc56800180384f800460801ac9002bbc80364d7a500042410964005a2879580006913b24000208007459bf36880300b2d18002a080e0b70022dc802e1be7a8002412a7d0001e0800bcb00de84800819ae6c000a194bb0002a08003050090e480ba08007bb001d88809e01fdbc001e08004070bc81081185a3600000c132888002a241b6c000208015430041b080420801345189494806c88204402a40803e87001b9c8122026ff8014e01cd1c01ec080031d09395482c00808ab50003c4803a0800209035640801412e6380082314ab4002a1f5b4000260a6984005a0848259000040801e1c3894006c7f8e7400220e71980018,
  0x800cb90c440080520800b1b21d77c81341025d4000ca922b4001c01ca3400ae08002331ce6d8811408030e50041a080a40813531001cd88004021630021609c3be500000c80f031a01c01f40802b330007c48210020684019e09ae8000a60800283009024806e236158003008034ff000f588004080013d0939f080080800095080026901e821005a217c1c000478b13c003c080021d00c474801e0fbf1000260c559c006608009eb0b5958800a080605f0062dc809c47d11400c608006bba8be80818808000fbc99af0802a0800be98738d48016619f5000d808003f100d5c0815608019db00482481d663fa5800a2042c7c0090a9f85c00240805cc9006a3c801008003fd1eaa64805a6ce14800120800b154d8e6c802a0e5fb0002c0812ce50002c8803a034f8c00300800eb111376c800e221dc80022080008b08000a70435fd00e611fdb8005408002230264708024,
  0x8200dd0013d88066083bbbb00043c801e0826f0f000100801608001192b86b483f8080187700c56c80dc07bffc00fe083cf0005a08022b70804c4805e1731c000142d21880042080015109463c801c11bbe400620805e6901f978807c080138100ca2082c0da5720000a087700300005480141e1c24000c1ee614001608007570040e08020080078b002320804e0fe6a4003cc9f4cc0046393cc00002508b8c004e8c6060004608005d505430c801e0805f65004b4880121c2a14002c080208900308c80a636b55002ac08025d9037e7880360829b790005f482dc081962b0023dc802c08001d300b8ac809c0edbfc0130078b3401d001c7e4000620ace800241dc270001e080037700885480520800061080042d0c7d110080035110006c080700f004f488028080606500d00880200800abd001f188016081bab10013a48038080030107f22c8024050ad40042,
  0x80375d03ce6080340800ed1022d288044063970004e251e3c0070d32f0c0084a0f1c4042608010b110d0a081023d70c4003c08259f1000a74805c11aeb4001868dfec000a09f553f00001880140800a49631840804c09d12a500001880387217a8007208d00e500002c8012080bea9003190803002c0b000480478c00030088ae00046080035b05175c805a080033d02e86085c60812659000164801e08003b91d7238802211085c000c098d2400261f99f0001e02c584000608004d5479e48804202b48c00ea0312700070080099b002c1080200238d00078080531d002e00804e088a5400d008243cd00089480c204c3c0002805ba70002401c5a8006008000890331c8816e080022301bb3480cc0afe54000608001fd03e41880660811c1700072c80d2080026bbfdc78802a08000fb040bfc800e08014e3000ae880ae080b7c0012,
  0x1fadc0116080061f040600805e08001df235eb48062082e2dd000080806a15dd7c00367431c000062e4904003815c98c006c08e20404de038d9000ae01d904020608008ad8002288040080dc490005e8800e981184000a0922063000018803e1ffff4001609e85000564bc1e400460c337800060800a3d0606cc800e08048b9006cd0805a080151f005a1c804c01f794008c0e242c0010a8f96c001811370c003c080019105d45c800627bd48001e08e65c00840800a7b05d99c815ec1e088021c2223a0005808001610800259077b5100f2083e25d0000448016151ce000360a93a400606bb59c00260ebc88002a0802b3d0007f4800a080026b033c0080240801e4f000ca88174236fd0001a0c75267000004824a132eb80006868d64000e08702000400dea2000020811923000b2c801e,
  0x8000ad0800683016651002008042f1035ff080360848cc0028080813b000ad4801e08008f90ef1a8808c08001cd00bf0080164f0ac400a20313b0000c0801d950ab8e880120a0e24700000c803c0801669002b14803e08004d558a0e080100800e571809c0801808000950828308006080093521bfc480140800a3199f2148052047ad8001e0800dbd05ca54805c271d54000408003a100b40c8032021c68017408004a900ac30857c0802867000c68834257c46c007e2146a800044f73d0004208000b5061e6c802c36ba4c00220809e1700d7d0801e07ea44000608021fb000978802a081fb7d00012c804e08042e30399a8802a64710c0012080238300c7e080060b8224001a080010d02576080120c9a0510000048006100007f1b18708012524e54005208002e7178d2880140342400010080009504056080181b435000d2080009708000f10b9875008a0588d80026080033707637c8136080001f0d9f80802a,
  0x86088003c080010d01e4b080143b9e58000c0802eb10038b0801e6d824400280277d4002407bc6c00540a97940002080079f047f50805402af28000a38a834004208cea41000030801a442eec001e0800a13157c00808219602c01d60802353002d50816c1a84280294080017b00aa708204080595700700880540801b41000ae08068080bf6b007cd08088080110b013140803c0868c5300004880a41dcb0000ca56f964002c0803775000c04802e3072a80012038214000e2803d8001e41f504001e08006553e240080100812079003ae08018080b6e1000270806008913000060b0724000e098c78006605e54c006608159130004d0804808009f709b120801208053990005fc80460800745007830802a79356c00e608012b50010d0803c152738006c15d78006a0100004f1d58c081c4122578003008072b30053688004,
  0x75491c00a0081651f00069c80129ac5a80008080403f010bf880340811abb00018080504152e0007808a7afb000070802e6cb4b401760311f800461ce8340092080540d000f68802a044b4c0078080038b2171548004080d6c00300817c1700023481ac01c9e4019813b48402aa0a569001983e3ac0001a0a5be400c404f524006e1bc2180028077628003e0e0bfc003054f75400700801a6911069480120809f53009a38800c08002e3355c2080020832e0700036480601c891400124a2d48003c08007571f9400804008001eb0dd280801a1c981c000672dc40001c0821ee100031880480803b39002a7880128cb4f4005a331f2007b222291c002a08011f50026088012501e2c003408de34001208017f5004878801201bc24001208003370081308020aa6db0001c080001308002830fd1b90048,
  0xc482e0001c088d5802ac01a730027edc9e5c00dc080006b0298748050081badb0001cc800480543400e05fa344000c61f06c005408866e70000748012080cbff00557080be088e7cf000024813e080380b0143e8800c0316800008080058f007b7080b80802527023700801808043ed0005708048080059503b4c08044080127300329880180803c35000958801c08000ef353a908008082c8d9000c408048393410009ab05b8401b20366f80112080e2d900123c814617858801e00801ebb0086c880d8080e629001058813e1bccdc004e0800167a30de080640800397005c588002080198110b53c80060800713002768800a31823400060822ae90000d8801e074034001a0801d690c587880a0080017f013c6880680ac07800a008001f3009e8880540ec280001a08010f100cd4c817808058a30005dc82c408001af2ade3c82900c7e44006a08005f306dce080ae080910300dd348014,
  0xaf6a40008408013490707b8800802d66800160855fd90000e480442259ac00120800c9100af70800604dc6c001c0d45d4001ab223b8000c080037101e8c0803c080560f003e08804e0802911075c3480062dcca0005810ed50003203c48400520800b65063d68808a07d7cc003801c364003603a898004e6023cc000c3490c4001c080062b10854c829c080044f02921c84ba080041b127b60803213367c001e04214000a6080285d0047dc801208000fb057c90805c13622800c4081e38b0008708048080352d001f8080140805b190107f8805a081ed6300037c806a5f51d00024ade368011c049a90001608025ab00f834800c72e01c0012080c1e7000348801808699cd000048801408017b90012b0801c3b5a5800b65531d4000a09c9ac9000018804eaa313c00060801ec700291080f208012af05727480525bc5180044,
  0x803df30006d0801e6e225c0010081e5270000b4800208005c90800751002bd100c6dd2534000a080003d947eb08078080298f05ad20800208021f10844e48076aca0d00036080501b0097bc80240800a130716c480260809037002c90804037ee10003c080033508003c701657900063422c4002a066dc80012080080f232584805403171c008c030e5c00dc493d940320179a5c03ae080a3a90005e08058080017f0cc39080200804483000a70801e01b55400b83521c4002c0a4f3c000c08064f7000674802e082c0f9000618801808009711d2cc88012080122300105c80244c86cc000cc5e2fc001208000fb3371a080201d0420007c080007f0deb288230370da8001c082feb500021080080ea880001608362990004d4801412535c004e0802629005410800a2119d400666ccd5000d81dfd000024087b2f30000d8816e0813e8f00029483b408011a710d25c811a,
  0x8013eb097d4c8002081e74300090880460802c23000534800c080ea1900042c80080802b9900b4bc807802734c01000803c53012ccc808c080035f06ca24801e8dfeb0001e0b801c004002a1a400560b310802c808003e504e228806e080034700ee848234a9e0a400d20343d0031c0416b800361fd7fc000e09a2cc100001080105f391000383047600022037d1c0030080507703207c800c080074500ecdc801e93e868008008030850060e8806c03c370003c08000a308001df0e41d9001c1180e0003808003c700769080542a0f88003418ff600014044f4800361f235c001825fa5c001001effc003c080210d020acc805422e60c00540814d79000bdc808037a654005e0823cf90001f882607bb15805740816307000390812e08051e300067c800a2bf3e0005040b8c00004080035b2ab20880060800827053124800e,
  0x80115900642080089b5a5000305af3d000060564ec004e116108002a77fadc000408084ef005c048002027c6800faad54940078c48114005a08008ef003570845e0229c402441b282c01d608325d30000e08006964ef400280c6144008a0806ddb01b810803208e5dc003a080003d0c7a8880480800b3f1505e8804208015b5003cfc8020082aea5000c9480280804337001824800c122394001408166370005748094080a35100047480a49d58540024068024000401c29c0038080287500206c80ae0826ec7000bd884544b42c004023913ec0002093878000a08018850b00f4805408001a502ca548056659f50001c38d8e8004a08179c0042080c41f002c00805e0800f4307c98c801a17ce300006078454002e08000c102b548806e02a63400220801a8701fcc88024080003d0efc40804405db480016,
  0x81b2d50017e8806c0801231076170802a107f34003615147000180800223019380807408005034074388270190ee8001e03355c004c08004b10058a4804a0800185080027705e631007808f83d5000020802e08144130026648072763620000cab3a3800480800371017b68c0a839b68800020ca346100000480640809841004af480140804193008a64801008000c141eb248042080417b004cb0800808012af00da808010083825b000360800c08012530256988014a180600004080051101ee28813215ac5c00ae12fd080068080e5a50020c880f0054c28001e0800dab0020ec80640800c5b00177c800c291c9c000c23a4a40002024b9000b805ca00007a1da0ec00b8266e2c007e639de001985de97000180800c8324624080480800949280e9081440917880326080016f00a6dc80460316b0004a1c388c0066587a5000640fb6580084,
  0x801cf308aba88064065a60006c8fbae80044080012501144080160808e7900c6548006332658001408176a70001608036c5f8fc001e0646e800e477fdd001ae4901c400fe2bf4d8010808001bb080042d018b1901300e2278001408000116358008184081c28900106880a807b94800ae0802cdb0493748026080017b044200803601b644000a1000017966a8080bab33b5c00260800a9f0065c08078080100f03f5308046080e4f500033c80023ba74000460ecbbc00a408136c70019248024c2e82c003a08aca2d000030805a080274d000f24801a03e6680090026488004c087cf0009ea992c401b608007f7034be884e6081432900013481e6021610001e080480b00067c801215ac90001e1027c4005e080017f0800185010099001e4b01ec00662f6c10000617f1240030080aa8100042c80480800c61291e0480540800cb3001bcc8042,
  0x484de0001c080b04b001c988054080006508000fb023f41005a08002ab027ef4800e0800e3b00cd90805a0804eaf0062b480640803cf100ad4c812e1673f8002209a1c400f805b98401f608000431fb2e88062080229f06be8480e408082f900058c80280800517076d7c820c0800ab5024134807608016d9038958805a0800ae701fa1c80480800fd3013974801232bb900074964598007c0463b0000214ce3c005e8a8d30005408000a7035c8880420801d23022cbc801a0810fb5000830809c020f080016082f48f000984803e01e4d001d20800d87014eec80f0d6bdd4028a0814c750000c8802208ac54002ca29064000c08000bf1d5b14808208002b3251e8080440eb1f8000c080002908004c705cc61004008018b3273a20803680f04c00200807f1300f5b480948c541c018c97fe9c01e6034b48000ca50330006e082d683000acc8010080103f001adc80320aea300024,
  0x800a3101bc6c800ca4fd6c003e12b00000480802cb7008ad08054080c4010018c880880fcc78012208008050171ac83420801b5917f1708028080013d06132080ea080042525143c80e40800a75445ee4800e2777780004c64020005c0800095080011920618900dc0800935003390801408017e90a3688814a28f1a402520802ec1007870800a081897d0004d4801e08005cb55554080447a6698003a08000e9080013d168d5d00360805b6702a3d880380800b2d2b289880ae0800b6f086834803a053568004408000e50668f0800c3129e80096084b5a10000a4807608000a704362081260e71140158020f74019e080022300ef78811408692c5000200800a256f44003608523d900018080240945d8001e09afbc002408080ad006bf480180802ce9010e9c803201ab6000d807ced0027a0808d41002124809c3a4b14003608043bd001308803e09a955b000014802208002cf109b488072080931900aa4c804a,
  0x486778002a039754001cdc1d24002a1124b8006008039290006d880fc080013d01c6b0801407d7f80046080098f0074f4816203d36800a4080fc6d00175080c402d22803f208ff9c004c68496c000e080d1e3001010800a0801e710b678480122d54a801c2048534000c3f665400620b1cbc700000880a231bf94001e0818e4b000e0880300806be10020488024087642d0000b0802a90626c001805a7040010080e1d1002db4800208009770097588006080167502100480480510a4002801c8cc04380801b6b00396c8162080010708005c900eb090026080112d063014801008029d501a274801a08030a9039998806c08014bd0ccb30801c0800cf7005988801208001150f7eb4801ab2cb2001440800d4f03bbb8802a843c1c000c0c2518900000480600802db306ffc4825c08007c90083ac80ec9d46fc0004080010715e9f48006089cafd00001880500801a0504c6b8800a,
  0x8ac14000a08071330083408014844b58001208005a7004c6c805e080dcdf0008288078080279b0175688048080db1d001b18802608000c10839748058080014b82fadc801804b15c003802de24001c0800301360b94805c09ee940036080164f040840800636f16400120800a93051bb0800c08373eb0006b8801608050ed006834807a0810aff0023d883de08000d301e82c803c6afea4035a08012710021d082b80cf500000435d6d8004e08013f939bc6480120800943043d5880182bc9680048080b11f000f4880120801169025ee4801a0328600016348e4c0032080bd9b0081b0801c081b6470004f8801808025ab003d388056293494000608002cf082ed08082082b1230000fc803029325c004209cccdb00001880180801ebb00b50880c6080564b001f2c8068042034002e058f2000140869f0b00002880ac0808411000720801a087730b00004480280800061080035b0c7fd5006e25e440000c,
  0x54ca8c000621af08005a06db5400261a0bb80082080247d006444803036c2ac002a136ec0011a07b9b400d8080064d0247d4861a0800ce54cb0e88064d0a820013e080127d00558c8030080009501a04c8002b67880001e021124000c080735700056c804c08029bf00fd8c8054080a2430059f4805608001af08001df012bc100060807a65006ed4801e080060d0f99c8801208dde5d000034801e36c058001e5347b4005a0a76380030135808004008167630000d88038098c3cb0000288040080f863004788801a08022b701e58c8028081c7b1000b0480a2080ce0b0019b085c0082171b0006508006080018d06e3fc801208276170001a080780356f000460804dd701851c803e4d366800ee0820bbd0000e4826401a4b4002a0802c4100a830809e0801efd033fa4804825211c001c080006b022ca48008081c613000cf4802e080004f0a350080081685b0001ea845a40030,
  0x8000e3026b0880722e5fe402480803d9100043c810e08000a704ed88805208004690c990c80320804273001c90805409ff3c7000008803c1ca27000040803341000b28801a2624fc0004299d54001e1d067000061bf29400a20686a0001e0800b3f02709c803c021f8400aa0844a470004d881360800139344004849a0800c6d00e97881680a20d2300000880900806b57002ca88354052be0002e08000c108d1bc80020805b3d0074c0800a08010a502bf74802608001c100a4608028a9c59000264d816c0046083cf3b0000d8802408001eb01665080126e36940008080066500bdec8016bfacf000081358800076080010f1de37480ae0ad1a80048036198000608cd15700003c803e08000499cda20805213c68c001e08034570432c0805408146c5001e18800208015970ff49c80285c81040012183f600002903404001e08383a50000a0805208017bf0d419c809c,
  0x8156610007c880140800aa900b6c0813e081447700113c8192b46fa000be0805d0b0232ec81040c958c015a080003b24d998801e03b22c000e08001c14d2870806086b190007611ca6c003e0806dcf00327880660843d1b00037480a6080099b002610802c0810a4b00030880b208698f500003c8012080bee500045080c00800a1f32cc10800822a8a0000ca7a3c8001c0616b00158198be002d60800a993f4b7c838808127630002048026a06d3800640e1a5000aa08044bd003fac800a08008cb162948811c08041210547d0800a06d3ec001a0d4b4800520803d750036e4807a0800be9001b10801214fcfc001c08000610800097037f15001208001fd0bf370801e0803e29023484800e2fff48002a080150b284bc4807e08021dd00d048800a050c1c000c088dd8500002481a40801115009294820008ee5f100004480ee08026c302db8881520579040156c7bb3800462c3574002a,
  0x80026900903c81940801c5503f604801c08004bd06cffc801804857c01ee43c23800ac2000005bd2880828e08001df0424d480e60806f2f0048c880580800737002cb880260725ec0004080064d2c190c8014020944004e083a367000430801e0e61ec004c4b107400420e45580038080010d0e8378803a0858c390000e4828208000bf8f6010806ea5b194003a064bc0004a5f908c0048080bdbb0003ec80042115b400020800397006a90807c08007cda847588152038104001c080006d0b72dc80029b5f88012439f15001da08842a5000144824e06526000280801c99000ab0801808023c9001aa0800608021590013bc80320838281000430802208000fb04dc34803e0260500018089b40005a08014bd0f895c8036028720001e0837d09000394804c080215b018564805a02278800d4080082158f570804008000d3167df0815c035418018e0807ba1004c54809a,
  0x800565015c9c829a080016138e8c080c608001330984e4825a021980001643c584002008066cd000284800a2c5e00001408015170183b88010080003d083658804e08001a3a0497c803e55bc200030019e40001e449e1c00100725f4009218fec00058027c3000540277c800b6094a9c000a0805afb016278807e120d2c005a0f7d280032ab9424008208004cd011fd080e6081684d000154808a3db2300456031bac00280803e11009b04809802fd14004608043570009d8800e6155b4023a0a3f3f50000088030080712100fb48801e080bab5000a6c804c08ab7c7000024803223cdb0001008001b7024c9080120802573001efc80781a1894001e4243e0004e03744c00f21bc0a00010624f00002aadc1cc000c246aec004405344401364f75e001260800b570beb2480ce47b238003a,
  0x80dab3001ba8804e0802f05000c3c802a07ee280044080826f0089e0806028e620003c08500ed00008880040803f0d006f60805008004cf00e78080e80800359007cb0805008001f74369d08048080090713688080160800eef003b7c80129308d00020080e9830003108006080033b01e71c800408004b10d086c801208180110000a880200802159052da880300e43c800780803c97011ab8804808001010211b886661ef9dc03000800d85004cf48018080055d00827c800a325e780042048954001845597c00080800e0901244c801208041590222e080520804a7d003e4c803c0802db300291c80442956940064080062b0043bc805403837c003c17958c00123b80b000080a802000540800617132ed880760806fe9013a6480420806ccb00c528807808094e1000498800e0800fa300190c800c0cee3400760800eed006f48800c080005308001f71181a1008a0805567004bcc808c0812e69000b4481506e5a2401f0,
  0x7be048003008003770423f88010091748d000018804a080286106251c8030081d1c100125c801c08001d3080037300b88d006e080c2bd0003108022587fc4002a08075b50008b8801a0811c9b000244801608002410377b8801a03d9e4007e11b5f800040800269006120801e0c5694005c080100f00305c80dc0e9a0c01748eceb4001a0800e75303de8803c67dde0005e081ca3b000dec8014026e34005a080036d00963883b40800ce53044e0813803ba50007e0800fd31986dc80660803acd02d2f8800408011470382e0801a08002cf06688c81381033b40028038c04005c77d97400be1248a8005a0c51b400120373e0000808bb7cf0000508012097c3c00100800a9f395e748042116ef80036082be890007ec80081cd6cc0030039b0c00dc08001a5080026904da6d018608526c7000078804e0800bfb19ed14864e0800cbb17ea108050050ab0000c0dc0e80010,
  0x80fa210017a484ec277f4c03420800295033160800c088a25900002880283ac578002a09734d300000c80080801dc50034e4804e01a9a8008831d0e8003c08104cb0027f08072036ef4002008022870a5cbc80469c2340003208d702f000014807008000bf0843248002064468002213f23c0006053c580054080fa6d000d80805a080074b584d0c804209bd8cd000018807408b6eb50000a080120800b9900182c806608000b30441108076080283f01e72c801e0801ec50031c88036080015d0156fc802608012b9001630804608cab40020188ffc00301825cc001c5f7bdc00480800a57004ca4803608001b10800481019b31001e1465bc006808009c707b2ec800457002400840bf5d400f6080004308001eb146479028401f8e00226cc79d40344080832d0055dc801c16992c001e3fd63800e00389a8001c080017f0800223009f6100543f77b8003608003c7041d9c801a,
  0xd40640002584ea800421b7b8c00360800b65025318806a080026b06a98c803e0e3c18001e08052ab0006ac817e08009073065d0809c0800139021e58802a35670c00d2080955f000cc08044080006d080010d0e6439006c080037700f5e0803c080016700e5488024083d9a3000220801e0618740130080010d080098500d5e502f4032484018c0801849007b0c81b00873e5500002480080ac6ac000a0cbe80000e4221f40060450ed4005408008ad008cfc80360806227004930801e1cca74001008019b101b9e480800809a250001c4800c5e771c0012d9a3f8001204798c003a08004c70043e080200803f5f04aba0800c080585b01a588802e08030d701af34800609f9600014172298006001a2e8001810bb18001808057800041c7610007a081212b000224802208000df080011b03a1b9001a02599c00783f7d8c0024530f840172042f180086,
  0x69be00270268c4002d0080481d025660800a238e3c0036080738d0007e08066022164001e024c48008408035c300a470801408178510005488010064d280042322d34008a06a1100038080095f0075408042113edc00300809203000ed4803c027404002408caf4500001c803408004c70e615480c6935538002a0785dc002c01d66c000a0362880024080003514b860803008a8b350000c0804a48776c001c080074f009f248002022c300046259854003208003fbc57200810c0b2ae801d6149164001678db90001423c398001cc9c390004e080eadf00024c809c0800061080031d0cdbe500800803bd7000824804857188c00466195c000440bf758015a08127850000fc8038a30d8c00220800977019e908096082b0c01920800a9f007f8081981c26f000206df790001808001332a3fe0803a,
  0x8004930340a480061123f8002ad4fa84005c2ca19401320dee68046808190c1000e988096781e7400061418e000120206cc012c03577c01201477c40022085b81700006080780811b0007e080dccf0003fc804e0800aed0048188084042f90002a08025d9007dc4801e5d690000240c48a8007e6b5c2c0036037ef0001403272800420800649308bac805a0c7df00030049af0003a02b6ec04bc080132d3ea08480380803a51003a4c801e0817239001498806a0805e3101cb848038100006b218c5c8022100004fa1451080c60801127008bbc808aa88e5000f2362774004e8542100018080026903ffa0801e08020110ab86c807e080035b051518801c0800a5700c51080ec080f233000478804c114540002c0a12b80010b72988005c0815b4100157080a60806a4b000b4c800608002810c7ea8804e08007c339c8ac827e,
  0x9461280002080dac3001da4800a14f88000ba08002e72dbdcc8002080a65d0032c88016ce759400a2812e98001e08004c701676480240800bb7002904803e080092301116880580865fb9000258802a0818e0300057c81740803b450012cc8254080835100baa480ee0802c590008b880c80a09b8005260ca5c000e0c1c58001e080012508002e308e73d0018080023bc584b480be080031d0049b0812208003cb1a563c81b408006d3004a0480363cce28000c080016f00ec40800c0800101209cb880660802db5073aac807e08001910c62a080d408016c301d398805a2043d4021c0800cbb00790c81060800c3117f940801411c8b800d0080476f0150d880500805cd10017688048029ff8000413104000a223d17400300800a130027fc801a08023bf036ce880beb42b14003808019db02b8a4802a0ec258001c01b5d0001e08011ab050b2c802602bf28004246f1e4008a3048d00016,
  0x1d73d80026a5bc740016081be6900087080264cee14000604cbe8001e118ccc000a89be180050105d1800a02f026800600800419032988802c15c5900028080013308005d50192c1038a080017b027ccc83540b952c002608005270297e8801e08001df012d7c801c779364009c08026290839ac800e08754fd0000d0800a08001511a67b4803e08b3fb30000a0804e080247f000b0c801052ce24000803169400ba0699a0009603d27c000a08055c9032e20803204aedc0052080944500f70880140386300022b2ea2c002c08006530056e4807201a8d0002a987dcc003c08015910336ac80dc01bb4c00620827575000188803c0800c89086530810208046c901a4dc82c407222401502a142c014a0807b5f0003b0800408007db00bf8880ea080b579008d9c82900d4b94003408016af001914800e080062f0033108046406e0c0006,
  0x5ab868003008043330008e8800e047aec02a6080037101cc70830a083637900021c8014251c8c0040039c840012bab7f000300357f0000808002d7007c4080820addfc006e0802dc701e5e0821c22c9d801aa07ae24002808005510678b4803608a2dc90000d8805c080224b010ea0802208b2a030000248030031b240006573cf0001e0800ed5003834800e645268003a0802dc505b284806e03d1a800040800a13003a80807e08007515fdffc800208024af0beb8080f60490dc00402814e4003c196764004808722570000cc801e0811e9100015081940a46911000008843c029070001447e9b8003a0804a89003ad4803c08065c501ce6c80cc08005f30d5a2c807408038e3000c94803a79be88000e01d414001013893c005008cbaad00001c800cc0d0b400ac0d0a4c005c0802a2f06072480b80835c770000e481ec086a24005a,
  0x8016251e4f6880260809b930008fc8022080d5fb000828800608003dfc6878480a40801a4d0011d48006a1141800160802441003a14805a223038008c08003a1027940806008029f3013480802a085a847000064802801b59400329c16e8000a482394004406e734019e08005954b5f20801e08004a3039c8c800a082d1f7000090804808002411d8ec0803006ed6000420817a7d00063c804a0800101080018d06f329000a08100610000fc85a804202c012008f481300001c80700800529002f94801208004bd005ee0804808046790069f0805408012c1028f3880260d674400120817929000b68800a0800185032d84803c3865bc0084080033b07b3e481ac0860da900006480d008037f70217ec80483020dc00260e9b90004208005570149e480062d8c0000400801ec11783808068635ef0000c08025bd00368880180fc63800766eb95c0002052b8800225072f4002408007eb199d7c808a,
  0x1a16c00300804bd90015e4819202032800500800b1b0043588034611cd00026080161503e29c806c5b2b440024080013d20d6dc80780808a5f007e8c80120802fa5001870806c080022308004270142a9002a034dcc00e20b80e00002080121d32de6c80163cc750000808030850035208036080076d046774807813bca4003c0a972400940804ec100a20c80b60800101046fe881181c2fd8006c1e44d004080801bd10eb9208032082c1c70001848046081a4e3000db0801808041f3001ec080748c8d08003c0807091000b608030080085dda4680806a080032984144c808408005110c024c806e68dc88006c070e7000340800757b0b788801410aea0004807e9d0008808000b50cbc4080145377280036080083fb094dc808408004190165dc813c08014330ac38c85a808015c10016648006080019107ceb0802e0878340018080138b01161c800804be5c003c52ec7c000a,
  0x8017cb0052348058080002b6d2a14800c0e41d4004a08000c5075538803408010733ec010805a08014450209f4803608002770070b080267537fc0016120e28005a0845bab0000cc804a080037300913080520800167011f1c80300363cc000608000e3052ec0803c01c4b800080802fdb00612880061720e4000c06eb54005815df4400c089ff94008c080366101165c8208044b74002a57e9b800f80800e7104fad880f414b4700284080177b167288819e080b50d00250c8024080a987001ae4800645d8f8003c081f64f000080800a08011a718402c80d807e57c000e08002e7028ee0810c0800cb32b7a488026080a0df0006f48004080844100045c80548e0d04000c01c3a40026080015100be1880060697f4006a08000bf01add880aa0801d71016d8c803a0800295126480805408e39800300892bc700007881d40803acd0006f08426080035507f74c803e4dd2680076,
  0x8001b7195898800408001376d4d608074081b13d001fb8801c080015d1ddc00800664a0f400bc2f7284003a0800ae50223f8803c080002f08005c9094891001e08013d51d50ec80140834a6500006480400c97ec0024080032b09d65c80720ed480053008004c102ab608240332fe000480b833000160801dc5013d7c800c08006b910b93c80ba0816ae3000348800c02de400008080015d04d350801c080763d000408803e1ef1040028081729900021c8008a3184c001008001df080024102643d003208005954d5978804608011d10e7e1c802c024074000a080060715a6e0801e08e5b95000054806001d4b4009c081cd930001a4806e02981001386b74a001c8084f7530000b0805a0269fc04b60800bfb004390804c056ce800180801b550091f8803c0808dad013110800603f174004e0800edb05c9e88020098828002808008dd0552a8806e0805b1f00035c800408007b52834f4803c07392c0014,
  0x8042f10015b8806c04315000040802c93002e38807a080c38300077c8090455144006a0802ccf00b520806818f91001e0080594b027b308228080019925f300805e0a5024008633ee5800042ffb500096138744000808013af0019b48034080625f0005ac802008002d7009974819671f8e000e40801ad501f48880540e373001aa01f5e40020b35b14005808001cf0098f4802a0800a93009948804803e47800140221e000160d898400680801ea100162480820800c83009720802c9de128005a3484ac004e0801849012e0882c40f251002f445540800040372c000740802aeb01ccb88012081758500014c80ee02f6e8009e08004c77213e48048032f3c000a0800049080017f039739001e080018500af8c8012122bf800320e2bec0100082665f000684805434a6c400740800c1101fd448004381894000e0c5e00006c,
  0x236d0001e0800445349e6c801a08006fb01fcc0804008382bd0000c0803c08078ad0024a8803c080564b004f50805a080092300261c80a804908c009e08016332594f081a20804c8d0373a480ae0800049080004f08faf1000c080e2ff0003d88006080183500459c8002ba9db8000c080078b0030108046099bf4d00000c8008c6b08c0132080081500535080480a92e0001c08025d901e8b8819e093267f00000c805c08003d100ac3c81d40bb1fa30000048240b90fe4008408192370001cc81480b7564003214cff000340805623020148801e0800dd30ae2f481940802af1002c8c810008029470d866c806612fe88000808002e3006fb8805e082ee71000594804a30bde800223027240030082b1d700012c801e06c3180026099f740048081297300010480dc08000b5017ebc808a01aaf001a0139bd000d808001a50b2de080e808003c700c57080127d5b5400a80807d09003bac8002080010d3200c88078,
  0xd6fe4010201dbd8046c080091d007b00800e08078d9000db480401d205c001e080d369000378801208007e1466284802008003290096a4804e0718b800e408002391985e0800a080002b08000591e714d00a4642524015a03a23000f20806d2b000974801608001990800301042841005c435f2800280800c950064088024080022d00b8b0800c08694570000488020080007f08000950215c9004601aafc00e408003fb0fbdfc810e0800bb902fb38807ac9a46c01440809cbb0007f480a01a72ac016408007eb02a25480100800f6b00137480020800d8d0026808070080020b080021d00a5610018081a9ed0010b0803e08127fd000e9c803a080011538328080cc08010f127afc8805608029ab04082c80ae0b2d200256080c64f001a0480a4085af83000274801208351410003f88066080285b005e6c80420e70b8000c080004308002572c3d2100960808003000ae4806608015c1006bd882220801b37011cec80ac0800125667f5c8152021bd8002854b8980054,
  0x4224b4000208000e308003050136f1005e0cbde40012082ac6b00021080b0364df0002a63d77402a01cfaec048008012c104141c8036080148d0027d080100802777042e7080361f14b4006699f8b800c00801b7f0ac398806608013af10f7c480720ad3e80018114ac8004408001cf03b330800408039eb01f008806e5a5d2c001c59b374006c0800d010124bc804e801b40000c08002a50054d8802c0826849000e9080240803209080db8806c03c0b000f00800f0b00f850800608107c30008148112080094300606080fe03610c01420802b8d07b360809c080068502c7188066080109d009dec8038020adc00a608d9f4b000060803808003c70063b08036a8b50c0010080300d000dd480d4080ae23005af483a00801f1b000ce480ea02d018000e0800d1f7a8e1480040801fbb0026dc8008387dcc00408cf88c001a13f240001e080025f027a4c80164f94e8003e,
  0x800de700b3908130080013302adb08362039acc02260800c7717c040803603c0840012b74710001269dddc00420814ef700046880320800ad900fa948010080008320088c802c0808ec70008248120071a6402080815a0d00024c8062055a780030080110b01a638804203e2f4000a0c3ea00032080189b0d342c80240804fff000dac8022061290008c0800935005008803c05102000ae080330700064c823e0806a690013f8801e083bf0f0000cc802408056330004bc80380800fd105926480100803059019bcc80660800f3103ffa88078080076107ced8834a08004e102e034808205f220000e08032f300205c80540802ccf0007f4800609f51d900001081185dd7a0007208011c500707480120f6f18002a02847c008008003e551331c80be0800a85228a088158080ea43002678805e10008c00022c4638005a33a48c001608098cf000d0880a2080ca9f0053dc808008f3a8100001c8010,
  0x80006708001150e2971004e0804243004484800425fa04007408220c100062c803a08006a302f5b0800e5f333c0052074a3000ce08014590e3774801c081133900059480f208083d7007828801ed1845400160800edb0026108012080139f01b8648026087190f0000e0832e030aec002437d9340018080404500257480260c7d8000a2080155f0119b480580800241020b5c805a4bbb08004e0800251450bc480ea091acc500001880a208000b32a92f4824e0644c800b4081b67d0003a080280802ab90097b0800e40c79c00700a8bc4000e03d64800721fe8b400fc2c3a9400f00802a6500134c80cc9ac6f4001c0802149005f7c800c6bfdfc001a02d0a00022080015b1a652c81a008002ab0068ec8282029638003a07b174001e08011ef07db6880202e7698000a08196b70014ac800608f71d70000188054147de0001a08029ed003ecc800a080071f00d6988014,
  0xc3fd4400b43ee04400aa08018d90971688036080283d0a0f8480660800be10740e0810609e84400780820ce3000144803208005e702194080300801ca304772080840800dbd001498803c0800335006560801c15f3d800360800dab003384804aad66180126083a4a700014c844ac404c8002226232c003c080033500b91c801808551e300020480480e865c0098719014001233c9f801907985880080cd0598004802744800181e00f800100800259007f08800208023330ed17c805a0383c00064080041900cb8880a208001bb009a5c812205257000a608005f3007e54800e10d6080022100006b5b8e7c802a21e2b00030080224b016a108036080023304dff4807e080118301b7f8811a1f69a40090081b803000bac83380274940096144208019e45602c000c0801d21000f2c8024080510d00076c8016080720700f9308056084d63f0003f480ea,
  0x801c090c7ccc805a09b1e00012080419300104c804608009a90065108006022764002408009f52bf854803e87d820002e0801cf3002c948006031788009006238800420800be93851dc802c0a3ec4002209c31800840800a63012030800ec8a1dc002a080f38f000c8080460800b570014dc803c080010f080082100e1b5001808009eb00264c800e107e7000fa080ded7000ccc80060800af1a97cd0801a01e01400406ef28c001e08001cdb7e4c081c2080006508008590266ad004e080aa1500a86080300805b4900924080080810e8b000bb0802e08001510800283012e3501b80806b7501a5e481a208001f30ed36080243efb0800aa080170900127c80ca08002d76d78b080320254a400360800517074020803a08001fd08fb2c80146dc58c00300b6cec00fa0819b910002d081a608948c00a60800a8109e7a8814c0800595079b808004080109d008c88817a0800b29a22acc8110080048b026884800a0800199037cb0801e,
  0x1a5d00007e080089b09013c800c080005908879c80469d9da0000608bf3e100002480720801acf0d263080561fb50c005208047050014a0802a084fcc010a03cbc800ac0eef2000080828487000170804c19e43803440800c77013790816635dbc400ae080690b01b678806ea6fbdc0196080019908001d3016e0100780283b0004808001df043080803c0802ddf0007f88050081473d001e28803c080180710a3b08072b99d2c003c1f921400281074cc0096051d0800080804c1b00312880701affe8002c3a9c70005a2c1bb40070080007f08000830a0b55002aab3048004e0801ecb0052bc8032080032b036e48812c55b130012608032b703d59482c208001910099c0800c45172800020809b45003c7480401ee72400320ee1c000040fb5980048192f18004e66ff24007a0c1f88038a09a11db000014803608002590223d88222,
  0x929750000a0cdb24000c08003fb0a17fc8012080fa210002408068080017b03ddf0801c14fe38003002e2d8003c0265e0003827235000048c67a80048080032900c558800c080035f251c40805a081fb310007a480420805d79004de8803c08016150814b08024080094d07c728810e080035b0069fc811c0800ce36afa24837c1a4ec4018802abec006611c620001e08001df0800209016875001c0a337400080fc364001e13b32000402bfe6000140800d033ca0a8805408b9f0001e0d1a8c00100cd314006267f0100058039e40004e30ec7c001808414e500039c8042080028700b370802011d55000821098fc00c660ace0009008010a3004800814c08003fd0194988486b5ccc4006a0803509007218805408001a50d6da080a208072cd001ee481b2735808004205504c002218ae900018080017f08002b30249c10020,
  0x801b2f1ea67c807608011fb00a3508048080018d0120c0801807aaf0004e0801ab9004044800808006b90037dc80460800f2902cda88012080027700a47c8002080023b1c93f080342018e8006c08000e901725080842b1a1800f0097ed801560802c0f001854800e08057b50004c08010080055700a4a08006080006d7bf78c801e046488012c08012b523eb0080322fdb54007808002512634dc800c03257c02c40807d53013eac809608003b300b720808221ea6c00180d199400560802969019f008046032ba4005441f39401b20aae78022002db580056080052704c214800a0800511702798801e0800923468a2c801a0800aa916a978804c080582d0010e080681942d0009c02aff800040f15f000540a30c8023c0801c2b004ab0833609163c003a08009eb039d50800e080dfd500040c800a080ec4d000660804a080097101e46c809a0438d800f80800e35001d38806c,
  0x80010d026ee480300800fa112e92480522a7b00007841cfd000200800295018a9080c008003f505459080e20800377009204802c080c69100057484320801b730012508006333904002421212c002a40524800c406672000c2080a3550083fc800a0800b0300bfe8806608001d3092c9480427b586800a21eb58c001208624470000f0802a0801ec5018ef4805a080027700d21880060800095080046302250d000208046df00aac8807c655bc0001a0ce23400de08001bb0b35d080f008010bb00731080460806f8300024c803c0800139080020b0eae65001e08004550097b0802408002d7100b7880360800f2500225c806008279d1000204808408001cf0b9ab480120347d0000c08047a50007f8804408007550031f080280b742000d2080055d00767480c001ba44044658b0d001d40801dc5062f68800a08059b101a304803008000e508001a302b05d000e08053150103e8801c08008715a4080804408192110001b8801808673850000388006,
  0x805a4d001a7880420201640004038d3c0084415bb4005408013eb001e6c808608001ebb14420812408ccbc900001881dc0800cb54b992080ac39f1c801b608005ad00c774802008004250203e4801008031a90263c480360801369001c5080060800359004d4c807404594400401d0f94028208007552140f8806804d6a800ae08001370800209011d1d008408001752bada4805e97f2a802040907e0000eba41bc00180804511000a04805408208cf000094800c01b5cc005e1ea03801b0472bd8000208ed56300001c806c08028ed00256c8022080758900aba8802c037d00001634f29c00080844deb000374801808018f5001814800c0223340060080ea110002e4803c02c18c00d60800d855d98b8812c080025f00a44080d203fb940030039d44001a08002ef93e8788042064de4001e08001af08006f1008849004c0b013000265a9fbc001638ddf8019a,
  0x9577c001208016d3021d8880480bdc6800360814ad300050c801c080299b030abc803008001373060248084026964004405837c002a08019ab0a9c70801c080059f70b408808a080544901074c810e080698301b4f881940802d43004d00813809173f7000010801008001670179d08014080094300cf5880582627b8020008075d10004d8836008001c90800373022599006008011c3002fa880300800e95002a688054080dd35000530801c080049d046938803c081c339000d208030080245f00120080ae07ea14002a2f4ab0001a0802f7500376480344e9234000c33786c001a58ca7800be6c933c003c22725c004408488400b8042abc005a06577800060800eb90d43048020027e5c00160800cc70e7b1080320801dd70029bc80340800fef00e4b4806c01ee34004e0800199080035f04cef1002603c49400fadb39f00218308b60000408133730021d880502394580108,
  0x8018fd05bbb4800e080024b009bf8801208cae2f00001480305602f400100a6104000608000fb36a5d880020801e070c0a0c80a0080e3750002dc80060805921000288801a0800c7307922c80900a60940084080005320757481da26a74800aecc669400dc8d63e402180fa06c001c065f4c013208019790081488264068a60011a02a8c40002021ba8001c0800355c053d080260804a0f002314801e0800161026098804808008f900d6288058080006d82e67880c608180530005ac805c45cd24000a4a4750000e8bbd94003a08000470800425090481011a080047f10a01c809e08198910002508114623e58000c050230057c08001c1080089f00af59004208b91250000148036102b4800220801633027234805c080dae700286480823a34280018080051b002c588024080b5ab0004b08002080cbb3001b64804608236f3000ae080206dd6e0001e080b0470017cc801e08007db009488807e,
  0x52b6c020a08008ad2ae4008134081443b0002188006028f240040083e6a100018c80362780a000140807159000c38801e0800f7f06b30c801e0800d03003800802853fd3000125806ec003608186250002a080e008419bd0000e0807c080cee7008508801408004cd00fd40800a3af224002608001992427a08054871ef801b4080493d0004b080f2c42a04003c296e1c00dc5c4354006c08002c5005e74815e18120800120baae730000048004080236b0abbdc803806cddc0040083b7410000fc803801f18c0036a31c300046082147f00041483e408f7d5300005480060800209006e708054080013901a02880f6080036d83a60c830c0638f4004a01beb0009c0690b8004e08004fd00ed8c8030226334006612cf700006080166900a8f480d608057d1000b88806e809f3c000a0800d692a13c88050080136727aaf8800c63587000247f3528003a,
  0x801279005ed8800c08008dd2561c0806c130ee80016534bc4008c08086e900c194809408000e304464c8026257a7002da0806845010a3480ae080025701a8e080600800bcb1edce0803857efb0001008077050002d0801808021fb00126080c8080044f021df0805e08000d3015ad4802a080000b63ab0080122aad040050db9e5c00fc0839bb70003d482148431d4001a08008230a0cd880661a93fc003c0800df300c2ec81e40800a6f1e4f2c80360802a83000b10806608003e501523480500268f40198080016f02d93480de080281f0193e880be6dbbf4003e080d535003c20808e2c5a1c012854856c0028080377f0004ec80020800151d897a0801e0805a2900e264801e080080508f948802806346800240b91300084080046903c348804e082d6b9000bdc800ec33bf0002808d240004e08010fd0a76ac801808002d700e16c81e67834f8002602897c0354080011b010ff480d0,
  0x6eef8c003c08001670a78a48002080253101ced080162c432400140801d5310e9bc800c64f5f40018080038b00b26480609ffc5c00240807b01000424800c080037700cc64803a06bd00007806b0d000aa114914003c08abd4b000064803003a15400f009aaf3d00001c80b825005c004e1a0bf800660800ae549b77480bc0213f4019008000676064a480966cf22802b4080056501f600800c03e1c8038e081c9d9000a2c803808009ef043184806c0803d850005ec80480863ab1000154800c01a8cc002ebfd4800036063f0c0020d53e5c00580c6a2c000608195070004c880140418d0005e080028708006a10058ed000c026d6c002c08011810eb8f4800a0801aab0015f08032bed26c0028080136901d274805427a2fc003c0801087023c348212084b64d000238835809bef8005c0801517023230800c3caf58001c18d8000014,
  0x1c1eb8004c1e5100015608003474cbd8c805424663c00087488740058376a7c02420800ed100258880cc04027002dc0640a8007c0df9e000608399a0004e08002090162cc801208007bb05a5a0800e135794000a01daf0004208005a742390c8008080006b039f8c809c01c9c400940801a170015e4805a080024b08002a5017a790014ca9be0006a6a88dc000e08001cd08002ab01483100640800083092b68802a02fed40006163938001206e9f4002c080072700473c802e0800aed0a419080366ea024001e080b2f900067880020816cc70010b480460800199029898805008000a717556880180821e2f00012881122b0fbc007a13a5f002d46518e800860bc7740622d471380032897a94001c080fcc50004ec801808fcac00060807027004740800242cae4000a92854800300801d6904cba88014462da0003a,
  0x1ecc6c00480800a63215424823a0841a6d0001508276080089ba2e664826a0808fad0092d0818804f8e0002408012470ac148801808009c7325298802208000b502031c80020818f9b0004608030080af4300824080540801a23001598800c18590000b2020ab40006080007108000bf1f50f10020098030001e043abc0012080891100623080343357480002025204001e0752f80028080009708000c50b5a89008c080004f04106080283629d0007408003b900905880040c0ae000bc965cf801a208008331d47bc824803592400700801ead000cfc80140807d3900357480c41c893c00b608002dd0772288364080008b060810819e01dbbc00360735d800020fd3f4003601dc08001c080997d001ec08026053b4c006404f1dc00260f03a0002e2af98400c2062000002804bf9000e60836ab100004c807e293a98008ad02ebc001e,
  0x3f5b400ccd3f2bc080e08002d7080036d020d01002008014b7006bc0804208027e30033148060086ed5f00002c801c0510b4003cddea04004408000bf5810ec800437047c00260802dc50034f08028080003d08002a10a12e1015208047290031c480040801327003fcc8006080011b018df8801208002c5021c6c80367214b8000c6449400024080221b04e138802606335c000c080183500364c8016b0a9a8005047a62800100800577008ce880d40235000022021ec4002c0b2d2401aa0dad1003ee080a913004ac480c27cf0d0002e08011c3019014804a080b6d7000440828808020ef06613081140802fa5060d5880180803941049f5880280e4648000608082f90018fc803e080214100c5808058207f9000180800305080035b004b6100625cfef40016080b1790006f080120a94ac0066080f9fd001740801e08183bb00192c80321baea0006c08005db024f68806c0800185015b90805e,
  0x5218bc02400803f91001efc80442fe7e400060800dd3045b908054080922f00299880b40800ab512364080100825769000120803208018df1112bc804203098800060800305013f2480a808004090b6ffc809015442c00060804f7b0002f0802a6b64bc0048074fbc0034830b7400120803103000540803c0800565007ed8804883ed58005a0801885006c2480c6080047f052518820407dc70000c01c458060e0802f45052bd4800a08001b70a2828804a05f3bc00540801f9d000b7480280800cbb5802cc8038085d5db000034801e08010a5004190809a0209c40032026918000401c9b000068c51dc001808003fb08331c800808017cb000fdc80520801da70139e08002c22a3c005459321c00660804ecd007be8808e1c227c0032056728000a15b8ec00420800347080062f0095d1003208107650004b480100d92b4000e090b90001008012b31769d0806e,
  0x89125b00011080fa0805441032d5480840824589000c6c811c092a9cf00001c812a0800bf50044588290c9ab38004208013f90051dc8006080035903978880765c730c005608037070688a0804e0812b3f0024bc802e04bb28000201d98400ae083bc650000e880100800083080010d0f3409004e167c4c005a080277701a328823c0800eef00cee080520c363c006ca5da340012080024102400080601c47c00146082bb610002e48046080122b05a528806e08004b1008a3480520801f4b00b3288222,
]

theorem S0 : RSFrame.seg 52999646000000 52999646997596 0x410400000110500114000114100000414410014410104104000000110004011045104000545404450004550400401455051151044551410450410550514441051550151454414510411444541411154550550411414014145455444511005554544550550450551445555501551515544511454154150455151551541155451511451155454414555451105551415415555454555045411555554410451515414545555554055454555555451451451415551555554451051554554551515455455515554455555550451551415515551551515411554555554555515155514555555555510554555515555555554554155551554555454554554555555554555455555555555555515554555555515555555555555554555555555555515555555554555555555555555554551555555555555515555555555555515555555555555555555555555551555555555555555555555555555555555555555555555555555554555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999645991808 0x0 D0 7524 = true := by decide +kernel

theorem F : RSFrame.finOK 52999646000000 52999647000000 52999646997596 0x410400000110500114000114100000414410014410104104000000110004011045104000545404450004550400401455051151044551410450410550514441051550151454414510411444541411154550550411414014145455444511005554544550550450551445555501551515544511454154150455151551541155451511451155454414555451105551415415555454555045411555554410451515414545555554055454555555451451451415551555554451051554554551515455455515554455555550451551415515551551515411554555554555515155514555555555510554555515555555554554155551554555454554554555555554555455555555555555515554555555515555555555555554555555555555515555555554555555555555555554551555555555555515555555555555515555555555555555555555555551555555555555555555555555555555555555555555555555555554555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999646 * 1000000 ≤ n → n < 52999647 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999646000000 52999645991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999646 <= b) (hhi : b < 52999647) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999646 52999647 RSData.cov b hb hlo hhi
