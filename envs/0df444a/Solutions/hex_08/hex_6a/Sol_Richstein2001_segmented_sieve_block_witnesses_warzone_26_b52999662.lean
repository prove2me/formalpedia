-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999662
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:35:29.174528+00:00
-- url     : https://prove2.me/submissions/a5c184fa-1c10-4eaa-bd11-704eb4d83ac4

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999662. Every even n in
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
  0x80e61100019881081081980122087e4df00007c8024152b3c004008012230405cc83ae0800161024de08288279b70001a08290d700013c802401baac00227a1210003e08026f5004204804ec7f8c80024123fd00072081a97500086c8046080b3f9000540800c184cc80014080009d185b00800c0807db700a5688010080146b001008802a080aa3b0037148002c4b7f0007801a080004c08002a100c6a88020081589f0020f8801208092f3000bec80880800a5700237c8026026b18002809e148005049e0e8000c0800469890020807208000ad02179c800a08763cf00004880669543cc002608004d50072d0805a080274d00b1d4801003b424000807111c0006146960000c080a0f300089880188109b800060801f970196cc80840d2ecc003a28a550000e08004ff07148c806403e5d40030749cc40006028e00002008498bf0001409564,
  0x47b58002a020884000c0275d400400b9db4000c0800fd157950480144efebc0058080008b01baa480020d8bf8003a02a7bc00a408556f30000c480300800aab0055b4803008031c7003dac8064080634f00024c80fe08008e10031b8801c5c0c1000321884f40058083d8400ba2bb79803c6080164f02eb6c80320802eb10004d8801c8dee80010a2c48bc00ba081196b001dd8804e0803995000f0480162f6250003e080028d40a2c48006080247d0009988078080015108002b300c549008e08003d700846c802c080008908005ad031ad5007e051f68008e080068300324c808c080d6d90001c480be61ca580032082bc510008cc800a0239a000020ea6a40040080472300234c80540800ceb002acc809e081505f000118801208027b9012e5480360248f800661c9b740018482554000c08006f7034544802a071a40005201b894009c0800bf5006aa480c6,
  0x800199080061f0174cd002a083575b0000f080360450cc005408013ff35be9c80422087e80086080074f00358c81c8080a76b006c1c80100aa85c0030080427d02a12c800c080393d01e83480300800f670094bc80061cf5d800080803923043928800a080033b00b994801a0a8100001601b9cc0012032d30000e0809395000614800a0800089080024b01e481010a08024cb000fbc81fe0f7f100096137ffc005e08008415c5e7880300e6028001816a5c80012080127900534c8024139434002a08284ad00007880486880680044080045d0145a0805808002a500849080020804327004984803a08d035d00001880320bc6bc01c20801bbf0008508108083fcd1000100807004d2e000240801543000ac8805a0800b150a170c800801d6bc001608000fb20e06880020800e5d03ee6480160722e800300801ead000d38803c0807853001b6080d8b6d210003c08001f300901880180843480080,
  0x873e2f0000a8806806c8f8006608551c005a237a78001e03496400400800a21005e5c80320801c09003298800a029cdc000c08000350c669c8044080246b0019fc808e0800515537438800c120f00003861abd00016080605f02a42c8008080337f0007c48138225f7400640800407728904818005c28c057808425c300037c803a0805261029e08804809fc78001a024f2c000a036060003208028c1040844802a082e2800060ba8a4003c24a844005e9878e80008080005308001cf0e3469000c080011508002a5058dc10010a10a6000500807faf000700804c0a74a80032080079d0040dc81b4033a2c001e08002cf0500a0802608203e7000d3c80040807721012ccc80260800035080003d06f041000c65a4a8000c08044a10015508076728eec0050080d45f008b0c84e008000df08004fd01007d003a0802b69002d9080b608007b5295cfc801e08000e500f938813e01c16c0064,
  0x76b348009608001d31d754c80360800653008280800c0801ebb0163988006080062b0312cc800e080013d0692c08064022878000608334c006cd762bc0054948b0401e2035a38002425a8a0008a0800a75001804804208064c100042880426c7ba400460804d410066a880680801b7f004a08800a08000a7181d64800608003df049818802a087cfdb000024812c08017cb1fb2f4814c080ef9b004334801c08019b10c183c802458c98c0002080001f080035f10a681007c0800469008e6881aa186bf4005a02148001b8287b700054080d2a3003d48800608035d50801ec8046080e02d001d1080180801feb000a2080ce080006d08003f5026c8d0048226cb400520800fd901ef90803205221c001c0c7aac0002312f50009acbee9c01f8952a4c0008611da4046004c20c00080802a4f00cb5480660800b1b00d16080d201f4b4001c0800ffd0083c4802cdbc944006a,
  0x9d6dc00844ccf0c00043a3efc0038068024001c0800065080008306611500ae081c703000d68854c080ad5d007d7080d83be38001f80531300048080007f3b9700802c7dfd2800280dae380036139e8400200825a2900008c801e082adf1000550805e0801ab908a06c80140811d53000f048072027f58006a4b9c6c000608000ef135498800e0801b550149e4802403fd040072034180002408042970273088018080632f01bb388024080041b006040801205dc04009c080060d0d849c8028080e48f001cbc801a181820000a08000c50bf004802a058cf8008c0802f75085f608030080c595001900801606bdfc00080801b6b18d2c4802240db80009e08024190020848138080348b0006ec80a823850401b62245e801ec080102b02b240801c0806065025698812c0d15b0002c0d8aa801a80805957000b88802c56c630000c0f90580040,
  0x1c04f400180800083075654801e08032f307d1c0803008011ef006360802008004a3010760806021c2200010080009708002931785c10030080bdef000c60803e2917b4003a5e2ff000140849ea7000238800a080e4af000e648032423730001208008cb0019b4800c079dfc000c1797dc00467298d00056030f34001c09fd5c00020806e930007a8800c0528b0002a9bb66400fa04a6e80090499d88010a0e88d400060800c771410b880460802e79008e4480980801ca50013b4862e08168cb00225080a8080048103858080020803e09001984802e0800443058f20803c080045d0fe808804808000df015fa880327822340010080080f8d15fc803e0800815005938800c0800d55188b00803a080090703fa5c800801d594002280ed58004e0800b0307452c8012080015d061b78816a0806db700701c80040dbf3c00145349d4004008e5fc003208558eb0000b0805a,
  0x474a50006e0801051597d4c805208345b3000270802a8d7e54002423e25401521a9b3000040801c2d0312a8805c048590003a78f3b4002492f334000e08024fb000ce880d207cbc400f01870b4003421fb34002c0805e31011ffc805408016eb007bec8010154d9400660801a891051808246081b9dd000ccc822208017f5001110805a2ec47c002008016f913a114802a1233f80024080d12f0027a0801005b80000ae08002b3318d5c8078073f5c021813248402161fed78003c080388f001be080360800259024b74800c1f1f84003a080043f008148800c0806c9b001710804408000ad0a45b8800a4156440014053234002a7f35b8002279de2c00021775f00052d1e9a40006073ec0003c08111bf002178802c0801b3b001af080100ce4900002080062f02be4480ac8ca5c401e2029f3005c2,
  0x81598f00094880244f55a0001e90a284006603f138009008022a3066ca8807e08177b3000dd4817c249ba4000408044090019d4800808215590000f4803c9aa624004608007cd221cb881860814323000d1480aa27e30802f8080052f0863b880a2080023b126a5c803633eec8000602f5d4006e2fca4000420819259000244801880cb24002e1122900008080035b0056608114697348000408012b90480f0803208003b943a00c80ae4dcb10001609ac1ad00000c8062b61ec0021a08000a73d4c1c802c0800107015d0c8028083f5650002dc806812fbcc0130081ef130005c4803e0a0695f0000088024080230309db708016b384dc001201ad6001ac0815be100261880de0801f7502707482922ee4f800cc0c051000240803cd1021258800208009c79f83b4802a0800971024b9080840dd9f800220800a6305a15c80060806e2900f01880960802d1d01c1dc807e,
  0x2841b800c60807e5500071c80480802a6b00187c813808176c02d40807e29000fe48302352510001e080ceed00122c8070080282100b004805c4ccd8400ee9ff060002c080bb91003ec8802212a8b4000c0d5714006c0af28400680481f4008208000c10c1c8080020800c773a36cc802e080038f216f608018081ac5f00009080680a0ae0009a08008ad003f9c808c08360770005d480e20809ff500417080204f9d9000180d16e00024080008b022ee8802808037010463988054085ec0d000060803c080085d028698806e08000bf0f6ddc80a001ad5401b835c22400f0084c187000214804cb6e89c003008005ad14e29c80743e14dc04ce480000275d124c02e0812d25000654800208c883100002080a607599c0024081925f00011480080a379c001c0805e1b000294804408da2a900004c801e70910000400802665000a808056082966f0002a480d208011f517a9b08004,
  0x80c7070006f8804c0f087000840800923002448805602da540276032630004002de70007a08006b9056a7480280804ce7000444801a080048b0032c8803c08006850172a081c2080051140397c807c07271400f0026064007e08001af03400880fe24029c000a08a109b0000488024100000d08000f12271310066084672700005480bc9d790c002854b9c400440801529002d048004080bab5002004802a0ed2b8006e05d80c003670dab0000c082065d0001188156042ca40210080025f007684800a08000e50f5f28805a2a47ac000208003370272c0811e34ca64006e0797f8005ad0fc94002884a944004210001cf00972080080804ac50293f082bc08000f12535d880fc08fa85f00006080061bc11400020809fc7008150806a01f0d4001868df9c000c0ae0cc002c38c314000c01bdb4001e0d1998003a30dcbc0086,
  0x80010107d02881401196f800580815841000e58800c08117ad0003c0800e21187c00240800dab00588480580804dcf00039c8272357cc8016608003b3006c6c80e607c270003c4d4ef8004827e87801620800727129ebc803c8a24d400108ffd9c002408000e30adb74802608002f903b648814e0809575007dac800c08004a9129fb4800e2772b800060800bc30016548010d610640012080be5d000378802a368f1c003008051250010ec80a2080033b055aa0804a091190100001c828e08040b1023b70811ecf4ac400440800ae71b1bf4817204f42800b00cf4780160080017f0598088018080501b0021d8801a08000477be33c80f008003b3006c5c80460800b6f006d3881522272cc00360a7e5800700269b800743fc28000041306f8001a0581ec001e08005650d013880340805a1f0083a0801217b61400660800419005250808c0807a57009ed88048,
  0x49021401ae0502f800b408179450000f080440804a0f001dc8800a0811eed000c54801a200ae000c60ac1cc01741c06e4025c04dd6c001e0801e17018738805a66be14000e0a2388006408016b506ab608056080099b00200c8046080cbd70001f8805672046c00400805db9014b5c80540991bd9000024801e0c75780012080059971eddc8086614de8009c086b58d0000508028080098f075c60805c08101bf000878804808018490067b8820e62f82c02d81338ac00d2080e8750002d88022080012500f0fc803026a444004808000c111ec2c80aa0806dcd01f8a08070080f82100180080802f690000b40801307012178807e06f3bc00280800f4f18a4dc805a23eae80006077d9c003c02baf40032141b5000060802e3900526c80b80800c318186f4807eac3488004e07da24011a0800125080016f0ba6a900260bc27490000048006a1933000c4,
  0x2985c80016080eb0700029480b608004fd16610080840d1138003c0803325054e8080540804e37006b4884840800a310017d0815e3c394c003c0810d9b00013480580812b9900018c805a08008c301471880080800e95046438800a080009705bfa48026349918001608046e500099c8030080281b025a4c80ea085938000c08005ab021e70808c08001fd00ab0880b208155b900024c8062af6f90008e0800f53027da4802a022aa00008080049301b110803c5c4938004c0800167075480808608004630061ac810c080136703aa348242081435d000178805a958174007e0816dbd000ba8801208009053a9a748364080ce2f001824802a080046900b44880024d41ac0054063b6c002491172c001c0384e400023dd64800180800d851e4af88054094cac5000020802e02a444001e080a9a3002b38801e08000df080010f0b7145007814928c0006080dc7500123080780823f9300012080d808025f7001ef0815e,
  0x80061101e9b4805a022098001e0f6da40042080004f480828802c0dddd00030080076d5edcf0801e08003b31c50ec802408007c900fa9480460801fd3018c608006151a640014080a4ff0037cc807608011f5002e80803e6d0a0c00d60801163009f78802008022ed06245880520d6adc0002b0adf00018080480b005cc080340800745016878802001c0a8002e01d4b40050457a740018055ffc004252295800a2080b9d100517c801229788000180811545003e90803c0aefefb00000880340800175080029500c8d1009092ffd0006e2132bc048037e8e402a62ee0f8014e080078b8d6a8c8012080c9eb002aa8800c080018d05a3f0800608037c9000fcc801e0800b0302110880240285c00006063a74003c04f61400180800427007c2c805a089e3ed0000d880320800097018bbc801204aef0007e0322cc000428065c001205d1380008,
  0x80065b005a788018080154102ff88807e15a98c0020080071f18bd4c803c1f3acc001c08004c100d8cc8096080013302cd30808c18e13801ae087411d00003c80b43f38c40026a6b4780096b27b3c0040080b2f900174c809e08218ab000dc0805a080094300c47c8004c0ea6c005678cb48003c2e5fe0002808025bd062f70802608267e300040c8084096992b0000148184080236300359480ce080c4d30018e8804008009f5ae2da8800e04045400429fcb48005e08004bd023904809e1a9c80001608042430003b4803814cb2400d63328c801b6056004026a08243190009a8808608006d900326c802e0801f4b0244b0803808002931142e0802401e118000c3395c0004807dd500006daf9bc0016082df710004088020080099b03b798803608011d7075df480180800e2f11b5a48006080051b0b7e50800c079108013008015c51d31d8807205f094036c,
  0x80b4bf0001ec8012035520003e9a9cac0006080d783003628801e5a44a400420802da90410d880301dc4f8001c0800293ae3a80809008047dd0232208008080259d0154d0803008001cf0ca670802226af6c002408010b100369c80cc01d58c006c12570c00500c36bc00940803457005a3c802083a04c001608068d700aa4080620a230403a8084f07b00022c813c08018c128164c82d60807fcf0039a880962e7a8400200c970400460804b31008af080122000005ad055c803207f7d800480ad76a9000008800c0800d810010a0801c01ab38001a0801d6300221c80240fcfec003008025f7082984804c080042700444c806818e30c006a08005ad134490811a08006a100cc248066095418f00003080b00343d000481acf20002208002e70449dc801a048058001e08021dd06703481a21d155803bc678bb0001c08001a50377e880062c9844002a,
  0x6fa0dc006c080189d001bbc808e6bee180050080268f004d9880063c87bc006608005bf2d0a00801c080269f09d9c880680860e7700014880ac1c90e00146080cc230001548220081d740086087908007c0c82b00030080079d430cb0804408000a308002a504a2490010275b9800260800b6f0d9e44806a080083f002268815851d34803ca0a518c008a080539f015db0801e0824fd300021c801e5cf418008c0afdc0001622b69c001e08012470396a88044080044f00c7108066143abc00063c770800186db36800a01cbb58009e0806a7500058c80b807d82c00e008020ab00098c8006207c500006094d54100001480b210182000565372cc002245e130007e278a9c0032080197902da308010c2a6f0008a01f9a400720836f8500013880da080195105128484cc327b4c008c29576c019608017b900af088012,
  0x4ae30002e06a53c0024080d65d00341480da0813af3000238801e036a6c00ee6039c000180801615084810803c08128d500013880140733d0003608003fd0062bc802a080410b0174d081180800a572efe00801e04914c003e0c14d800060856ac1000034806a0800ce30029888096080a63d000ad4820c0800f53022d2c8658d3709400120802a01010ef08014478df8003c08000670a22b0800c080563f01c378803412aad00018083b017000300800e1088fc001093e46c0020084059500010480180801c4b002d34807208011d1042410802e0819a27001674800814418400580844bb70003fc804a073540006c117c88001c080022d034710805439fee8003c08004630036f080060800233018f9c804803297c000c081a30500147c80720802fa505e4b8809c080546d000cc0807e091305300003c80cc352ecc01b8a3f6640088080014b349fa48014080271901f8ec800c,
  0x8059e301bfbc800a0806f5300e790800808007b50047c0809a080074500492c801408001fd098414811801ebac000c080011548210c809c0801c09045ccc81e80815bed0004ac837e0e1e08012446d6d00074098ff8002808000710838388050203b18004601ebf4001401b1fc00280a93bc00126dbbd0003e546a6400660803cbf0005a880600800bcb01f138800a080008b02fe8c801e0801633006fd880660380f400b608006bb185140801c08043bd010f6880121bab6c00840800dc9003da480441ad8d4005e0807703016398804208001a511154c807e0801b9d00fcd880a4080db43006530808e01dd6c00842097cc00d21d902800a80800683093558811007a318007608002b30dd9dc80c2084fbd30000588060080c12b004fd880a808005b30661d880ac01a04003900800a1f003f60816a04253c0006080a59d000dc0801c0803be300bbc880180801ab1000a688014,
  0x88050000e100dbc001e0826fc300096880ee0801efd007e5480de08009ad01cb00807e08001c1015e0480d40ce234000c080151120d69483120d29a0023402c978006c96b72001181374f0004408e3b8006008054c50057c8806a080b1b3002544801801dc1c009c08003d7065a54802c082fa0500038c804210e050003026dd700028175da000064a2ca400d208007090027f08012080025931a34c801e039510004202c7840020080107b03406c80460803e29000b40802a080093501266c806060bf34011c04a0fc00760800af30028c88012080392f013bfc8066080555b000618812e021574004e0800a8504b46080ac0f41e8003008001a3058db8835602504c018a08025e10d9608800202f3b40022163ce0001a081a35700024480180800823001f1c801cc1824c00a80800b7b064c4480147ecdcc00a8085023300014c800c,
  0x807dbd00e6f480080bdb0c000a08044bd0017408092066b6c001608023f301d5b0802c080045d056c788040080049300fb28809608071ef00048c805008038cf06862c807e07f010005408041ef0011c8805222b2940162080043f2486408068023170000656c1a4000608004cd01e0c8802a75635c0010b2a934003208050ef02e2808028080135d00fcf080a213ceb400985f3644045c08065fb00047c82d69644f800220800a570029c480020800b111937f080040800dd30019f8801218744c00260913833000028803a08004cd005c04803608032d1003198806c0569a0001401ac98001c080c18d001080800e080d40500861480520294c0006c08027190dc2d880600801fbb0157f8804808039e500043880b4031650000c4054c800020aed6400066f8998003c080035f90b0f08036490c6c00220960600018080045d0225f0804408024d7000de8801c,
  0x848be100003c8032080008b020648802260a0bc002402b41c000205e98800100e6448000c080021d0113a08026080d745002e94800a066240003c080e8010004c88002080064700d994802a08eab27000010800c3b29e8000a054fcc004e08002e30438d88074080114700f4c08010087419d0000608014aa567800041f8810002c20c97800a00bcfb801200805209000ca8808a05a20401f81d75ac01980801a87002e2c80260818af3000ea8808e420fcc018608000e902139080b61c6bf4000c081e5b300014c8006080c5770024e0801e08020650015a48078a486ac002a6e49a0005808000495cc01080080f0e20001e0801c73050eac801e0a03ac1000008804614430c00fe1926e00030080025703e6c0810c083b63f0000d8800e080002f08000e511ca5d001208015c5009718803c090970007c0557b80044080153d00193082680800ffb1bbe20825e,
  0xc5bc400060800dc7083ae0800c080062f57ec1880d8421d4800e2080013d1f2e648272079450008208011fb04b8348062064718000ca53e3001cc0800295717258802c081d18b001120801255e17c00b208000952b4c88806606deb4002001fb0400300800edb08e87c806a50c2c8001808001f3193c98807408000ad08000c18b9a01000a1874c4009202c5e8003a080c56b00231c802a0800e4b0a2c0080120885ea700009c808c08217f10003a4800c08087b3006e2c80f0086b2b10000f4840c080170923ae4c800e08001b7d9745884380803a3103b638800401ba20002cc3c728006a2914740050080722f012cd480540800bfb03cfd48024087a275000074802e0b7b580012080303b007b54802a915f30000e080364d0047bc8018056ac40006081415b001fa8802201bbc40048080dcc7000c2480600801ae300567c80080a66b400f414e89c002a0803c710006488006,
  0x806a4b001d048078080072758f2fc804e04e63000a202f0640062084d4e900003880fc3e7a90001203f29c00f00895681000034815608002b30800833005e01004008033b903198080201c124000220800c2526d51c80360811f33000150801e2f1a2c002a080000d407400801872ce700060b646300048100001f46e480802a08001fdc1fbcc803c0a6190b00000c806c080623b0262448012084748f00007880120800949078534803c1eca2c004a080136d082fd8808408008bd083a808292026dfc00de295ce0000e0daedc00d8080207d00442c800608001990593f88094080075710f6e0803c0801337134b9880481162c80032316424002a0800d03011c2080464c75bc0020080c3e3002d2c804c081d80f00021c80148a8a2c005a08001d391df2080360265f40054080010708001150101fd001019e68400b413d06401da080038b4675b08014116378007c383e500002,
  0xe59d4012caf4a9c00d23050e802303435c8001e02d62c005a083fe7d0005c88094080110b192600805408006fdbc503880f60801021018384815e080064d00d97080ea54fd9c002a073a9800040804087000a8080ce0aa1ac00d80819e2f000d8480040800b5d001c2c801471db5400040805c4700a29c801a01c508009a0221ac00720806c77002eb0804408003ad07d07880180ebc480064080f697003ff08132080279500137481ec5e002c002008034630005e4801c080040900c054803208019a314c638802442b770009a8efd94009606e7f00288056d60003208001c9010964800c6b497400100817c5900009c8024080064d55947c805408040210074dc80c20800ae70428f080060824ac1000b248024073f7c00360811f2d000110836c200b1800040800509251d30800c299a78003e081048900236c806008122c900038c800c0894c5d00008c8004,
  0xbe86c002a8ad2f00018080009708001330334210014c96e48005408e4b050000108070080052f0221108036080568f000d14802c080247900899c822e0248b000d2080424302194480e40801efd00329c80340802c17000ce4802c06c4ac000a080b4670001508014194e88002e0852d1700003c80300935247000024801870aeec0002d01168002e0801bd900092480360842341000090803608004450045e4823c054d9400905eb70c031e7d2e50001c0801ddb023898803c08022a300e10080120800c9500921c802a1bf288008602acac000a08006dfda5c08809075844800a41817000064452628000802c6c80034080059f017dc0803c080247d009c488008080015d01920880640dabb000120357cc000e080039739595080660da1d4004c08009712674ec803c080057700704480300804be30003b4802c02d284003a080ce150042188018080029301e7c88042,
  0x8003cb00513080ae08081bb000d4480b05fe5a400f421a74c020c08039790307c4807e0872f2f000058805208001fd02bc8c8072112350001a1d261c003c08f169d000014817a080008302fbd081c601b234004208000c716b24080181bf1b0000c08257410000a8807e08004e157e874800213de5800160804453015fe48026080037740390080160811d670002f48030252084007e051618001a0379840060068b640070081d86d00011480260800241a26f9880b8080037316f0c880360802ce304f0a480060800a81317a30801a0800425080049d00e36d0052080240b001ae8807a08095b90012a4839cab831400c0080343707f60c8252080143b31485881620676340010080aaef00105c805a0801139457dd0800808020ef12eae0806a032c64002a0800f0d3973088078080281f01fba88030080024b1172588060080139d077c28803c0c573000300800fe9003e708044080377f000488801c3948300036,
  0x8008ef00bb7c805e0800265007248801208000b501e6cc801458e79c002808209030001a4806e080017b2d44c0825812a39000460802ce9008214803e08011d747a5c88186139f7c002e08099d7001b608018032f10003c0fa60800843c09f00038067700003a47b2cc000c080006714e7048048080019901080c80d25529c0003008000430880e0806c0ec9e8006e080169f00273481240809c23000294801208001eb080040902afc100360800463035f7c8002a5f61000ba2ca394023a7ecf98019808019b1067708807208577090001c4802a082900002213193400420f62b8006c08013c30344a08096528da40006080035b004e7880180828459000738806e080a8b500023c80e20800a7f07f9988060430038018c046c80005c087db19000098807608006df0840e480fc03e6dc007a4fb6700036080555b000724803c080018501937c80060804a870004008028,
  0xbb53f002c4080010725f66882f4080112d0453c08036080266f018d148002150310001e0813427000bcc8018c94c3400222281e0007a0803c1100238c801e4cbad0002a1d920c004636fed000201af710002801a700001e858e7c003c080009d10cb54816e199830010876b360000e081b677000d6c80cc080fd850003c4801e1f477000420800e2f5cd22c80be0800053080021d0de6f100d40800cf105ba68800c1d42900012c7f9840036404c60001008021af020d0080b40800a3137e2b880020d0b8c002a080091d3cd1c08088080055d31eb1080540523680092b5b6ac0202083ecc3000060815808129af0000d08006080252700070c80040b907c000c0800f53002c4c800208000ad02a980809c0371a800b808000f10162a88024022b3000740807b8b000fb8808813cd88003e02627c02fa08542f500033881900801183005fe8804a,
  0x8068ff0012b480480800e1d0b2e6c800c08009c72115e480f8080484700058c80c608006110395688028059658002c0881cf50000b08010080d0ff0003f080187a8fe0000808000676dd53080640800fa71b95b8802a024e04004e284268001438b9900052080990d00405c80482c2df4004e08018a701d0a08048220f50006c08009eb00fc48806208000593206a480941adce4002a08190090001688090179f28000e0802a9700da44820808000a30347dc820a0801a2d004e48803208019930053d482f8080044f01e3fc803e01bf2800340800bfb00642080c6080326b021204800809473c00120d7b600060080085106ce2080548b3d18000408031b101cbf0803e227f840022839790001e7c63ec00860376e8006069218802140800607780f0080085e39d000429a6aa4005a0601d8001c080179b0c6a808008080040f0417d0807c0800b5721de188024,
  0x802cef0148ac806c8c3b1c007e080574d000b78841e041a54005a0804429003378801808100790025c8804413a0b00028080005908004b1069961000808119a500265080060807835000a6c8010080259f057abc817a08004a9152df0813a0800f7f006bb4803c0802be7004aa4801608004c100325880080800c7700446880c67c54ac006c27041c001008021b300306c80240800bf50568ec803c0800cc72909dc800e0800fbb10b158800605e6dc01540806d27000c6c805ac957c000320228bc004608033250665d080442cb4780040197ad8005660145c00600801b9d003f448046080280700135080a80800f0b053880803c01cb1801fa9e3eac016808035c30012448162c020800016041b440032a6205000946b2bd8000c031410003602d0fc0050081735f0029d4828223bea0001e1d090c00342fa7d40020154db4003c0801c810009dc8004,
  0x95253100001080060802b4b06b06c80044d127c00120e56f8003201bc9400280804bdf00390c802a05fa3000060801d89022ac4808a082ceeb00015080660883ec000807522c0004505b9c00120807361000438803008029a1003618802c14af1000340805e1b0003a880181f86d8032408314450001b080a2082bafb0009b48038081219f001e648040080529702d42c8054802cd400560440c80054081c08b0009e08088b93790034e1c695c0032757e70008e2eab5c0048080a2430019bc804a082a1850001308006092e0c003c0800f9503877c80b4080018d222a9c8072080010108005cb01c6c100160801b3b00e22c803c08002230800727006ded001408003a90759f4810803986c014806d62c0120080017f07ba5c80262fb0a8002a084b79100008c801c03fb7c008c3a5194003c01f4a400480415dc00181dbd24002e1139100032,
  0x66414001a0800b51175f78807c14e4d00092080d549000bbc81480801945000e64818806ce9c0072d94588002e0803d4301f044801a08000e30142a8803a08246430001bc805cafd8cc003c08004b1a54dbc800a081824d0001e0803c080004f08000ef1b0829000c250dd0002a2f2e6c00fe08086630001c08022080015173f734848e0800eb100d760803408002bd0827588014589fd00046081001500056480e6023438007c0da28000360bb4c4003c09a33b100000c801802cd9c00440ec0cc000c08002a500fd54805a0804b070005f8803c6c36a000960800fa1039e3c801c080170f01cc14808618455000ee08051170033fc80300e991c006c01de4401047269ac00b46b92e401800919071000034802e084a1bf00015080b401c8d800724542e4002a6db63000260800dbd00ecec804808004cdbb7f6c82b2073ab000e204fefc000e,
  0x2efe0000e080010f01e2cc80188c55c4002a08003ad642bc0803408000650337c8803808020b9000a88800c0806c2901559080662bbe24002a080193317ee5080ba119aa400301000067327fd4800408850970000fc80060801c27173ad8802408000e3067b00801405df580076047a3c001a44eca8003c080b1bf0001c0801e0800655009544808803f0240080080011500d1e481960aa41801e2080e8790006a481ba08005c904f7d0802a08dbac000608000ad20b110800c03c5b800141352f0009c0f09b8000408015430672308020082887d000110804e16d714001e08102f500068880961a7e14008ead415001fa080035f59c39c8046080474b01455080a2086a57100009c801e080011508001cd0550b10074080a7ed001fe8802a080b5d5007634800c080332b000e54806008011ab00e5dc80a608005cb0c609081580801e01008bc081749738f802440852e470002d0806e677b7c001c,
  0x92138d00001c802a08038b703bbf08034083d68d00028880a8bb168802845dc310002e08021b5026dcc80203fe2940078030614007e0820c210006f8804c0808a4f00027080bc081f09d0003f880660803929000c5c809a080032b02da6880202c6e88002a0805f570005fc804e0814ee5001dd8808a084158d0000a48168082f8cf0002ec802a0a02d0008223049c00c808002930a0334801c02c514002028a294000a48c6f000500843649000050801e038d4c005208d462700003080781d6ac0001408156a9000598804c08056b100cc00801860e97000483e7cc000b408017f30482e8804e0780cc00a2d73b68024c08135e50002a0825808012b51987b08014d9b5380048081773b000d8880fa1a8adc009208113ab00316080040801bbf032688800e0b29dc0028080017b077514801e080076d058590803c080564d0013988168083cb0b0000a8800e0800fd903fb0c8076,
  0x8045550155a880be0800503071784812808038e1002164857c066fec00340800185080023b01eedd00860a1a50003c31f1480034b3aab0002a58eb640026026ed0004e08003b908f18c80340a30d40012080016135a2b88020128b58003a0800ab502ae9480600804fa901b2dc8006b6e518002a01d91c00120801feb00be50800e08000e5032bac80461ea968001a081b7bd0008848004063e6400240805a5b012b4c8062025c40009018bc60003a085a1af00003c80501809ac00720801bef00081880c4024ea00194029b880568080030100be988048080033b010ba8805a080a061002b5c80080d239400f0080010108002cf02681d00fc0801073155a04805a0802a4f0b1c38800a08006fb004c2c802008000fb0800265016a0d0016082f3d50000a880120803437004ddc80c0080b93900b4cc80263e2918000667b05c001e175cd0000c081058f005078805e05abc4002c,
  0x43551c004429c7d40082059ca00024080a3fd0005e8804a080c293009dac80de1625d8001e08033f10015f481de43dc1005f606793c0042080110b015220800c08055b1005978800a080015b080031d0176050048da7954001a9f4ed0000a0d9c74005c08017f3000e8c8028080074b02e524803c68bbb4001e080721100c660800c10a958002608713f50001e480060801529001010801e05063c005215969000260800599039f6480220800e21285540814002aec0009c0801e4f00483880040a0b00003c08015c500af38808008009a37329b8800a0811aaf00012c8012080093508db10803c073d2800189d0608004408156010004608082103ca4008a031f08000e2fd3dc002e08343d50005d0800c116e0800540800dfd0034b0800e0491a40048080078d6b5ef4803408091db001e548078100aac00260800a9729608080e8100002f391bf08014,
  0x80103f0085d480480800295b13954801a033938002208a3301000024801e08002f50383e882be0803f6500039c8080020924001ecc7a30004c080011901e2b8808c08000d305aec081ba080040f086f4c805c09c5240240bfc15c00ea67c0c000648a11b8003008004270800445013d59003608004cf0688d4801a080014b00ed58801c0bd5400020080011b21020080be0897feb00003c80120808e15007020808c3ee8580034080d4e1000960800804b6b0002208006d9003d8c80201dc00c0018028a8400b8c11e44007e11a450001e29a09c001a8211400060080095f00a78084e4085376700004880d20802b3d0c1134825408079cd00059c80ae08003d10fd3d0805a0298b400125078c8000a0817c950000b4807a63c830001cbe642800120802d71001134803828d51c002401f61c00160831cb10003308020080286100629080b208021f502ffc48030,
  0x80085f38a2048056080015d883b288034080f637000d50808c0805afd000698802e08000e3080010d2ba31d005a1e7bd8003248927401fe08003d162da78822008c3a7b0000188182080085d2504ec81ba08040a90028508014080571f0015b880346398a0001a080161500268c800608132f10018a0804608118e5000b6480080801a7d0d682c80240801f39161ce4803608000b508001e7013cd100340800f17014778801a08e15e300001480286cb4fc00680875a1500009480a6437bc8008a08001b107a6dc805a080060d010b00800608332450001d480d20bebf000324f1954001072af7400a23e5608006216abfc007293e1a0069a105c3c008a080026b08003c7006e59000215dcfc0072082c8750008508010113bb000240598f8000816698800420809cf100556c801c0a680c004266e808005a089dcc002a080085d00c5d080da54c37c001805f05c00301474f400a0,
  0x271708004603f87c00141baea400de37b6b802920cd62c00a401d9e400640da6ac0414080012502ce7481921414c8001808004bd293f588008325a08000608009850218d480220806c91008dd8804408002a51c1920803c021cc8004e0802ff505018c800408abc2b000024802a0800167080030102253100080318e000120801acf000cbc80180800be100643480300803d73000ddc803a080015104f308806c0f966000eac60e7c00b60800989001820814a086edbf00019480240800d3d3906d480b408032cb000794831e08788a500002080a208000bf0a7a44816859a0ec00fa9583c8006c080050b01a640801e080bac10003b48054080017504eb9480320a0a98000a026e140012080998500f3c080960772a4006c0285cc00ae4a3d6000062730b400321a51900028080208908ca6080a40b53947000008800602063c006a2327b8005a,
  0x800da300328880540800b030e3790807a0800f53001f5483d806fe24011e080013d0800199011851003e1e3904006008024430193f4807e080094d224e78800608218990008848016b9b9e0007a0c4b2c002e0837e130000f080120b4e6400420831a990002888006052fbc001803d0740090080014b01d55c8042443088007e9b10cc005408190a30001d4809e08137f50000f8801008002bd1211588050080013d72900880821967040068080356f04cd5482e01b273c0258080015b01b204820008e6ac005a33d5100012080049d003ab4801608000493337e08036080048101461c80740815f9b0000dc803c476c9c008251ba3000200f8090006468f1a800500a5ad8004cc7287000188429a00074080076d18363880544f62b00076080468d01be7c80500803215073b7c8022084ae0f0000c0800808005cf01a6f08046080042d00627c80120800071186000808c,
  0x20d84c0110080d74d00053c805a08176d70000c88168087883500002880306b83b80060b2ba18001c08039fb06e490800615099c00f00803ae501c44c80600803c53003e4c803cbdac74001825449c004862aad400020876f0f00009883340801a8700222080740a49c2900000881c80837ab70000688180037b2800240801271012ce0801008014450069008084052d58000c080058f00c1e0801ea3b33c002408000591048d480307a0fc4007802dffc000e0806e7700173080b2084439b00021c80b6080008b0696a082649182180012a173740102080061f03f610801630470400ba0307b000480801223065400802c0818929002818800a08002411cfd3480181eb22c0072047e800006080af9900069c80320e94700304080035900520880800853a8009c2fda90001008005d1284d30803208000490368448052080eac5000c48800c245490003c,
  0x622ff801ee080021d00d0cc8232082ed2f000a6880360805d3d003a148020080399b0125fc801801c604002e080071f1c089080620ee9b400a20c44c800d218dbd400120801393223220801601ee4c000e080694f00797880120813f550000c4804608016f9012fd88012080319f0372e4802c0474d4004008004fd0d779c804208004eb0039d8809c080005905d57080da080a4b900052c8298bc061c00c6080002b144d8083f017a7e000ea083ea40056055ee000240808d5f0003c8802410a7700012080b2b7000c4c80100bcc1c0006031ec000aa08098150002bc800409bb3fb00000c8032083fb5f000080802827e85000061c9404004a0472f0003008001a302f770800c740e180018ad466801a808010bb01d89882761524240042d474680020087e43f00002880a80809c67001f28804808210dd0000c8804808094b5002258807e052d840028,
  0x8002511ee4a480e2081f1ab00042080800cc0a0001219229c00223db1c8005a080b69f00050480120809355007e608038cff47000840d4dc80066089ac4002e01f5c0003c081a1c50012a880140689600010080002b072000c0ae08005e700cce480aa03f530000c4b12e8000408033070028b0805a08001af01175481a0448b44037e2a8a40017ad51bec00060802807004f4080160f387c003608014e700ab7880320808e75000224807610d478000c1b8c4000241e601800b69cf0ec00940b4d5c000c0800a9313cb0c80240a860c0048081b9370003fc804e080006d28c458c03e4e0ee400a80576f4002e08613850002108008083799f0004a0803405eb48008a08000f1025494802a080026504833081280800b7b00e38082aa08012fd00a614806c41af3c000c0773340096080132d0091b0807a87a43c009a,
  0x80009519e864801a45bfc0002826ec500018155ac00020023f00003a08000c103f114802c09c7b400461082e8003e20479400360802923000a4080cc08078d900072881c008013df01e1688014080015107d7808028086790008c080125300804880040de270006e01e8bc003604941803e40e57000064080157f02d82880240800d4f0013b080660b307c0042960120004808005cb022830807a0943c4001608dbc89000030807408002ab08002c502f9690016037c8c00420802abb00073880d408001f30b7610803c0800089080009d02be59009a23a89400243dd31c00140800f31003494800408009c700780c801208000c10cdc68804208004cf11e224801eab553800562c6eac002e080022301b4e0804e19d85c00142f7d54004802932400cc01d554007603b32804580856cc9000278814e080673700107480180488340074,
  0x92ac60005408000b50151388008080187d006068804052b9d800140908af3000040800404cea80110089698003a0806869000624802c08500630001c48016080dbc70022208014031f2800360c615401320806d5d000368855008031c303a3c880323af4d40004080042500a2b4800208003b905a578800a0800251034cec805403d614001e0801f4b01b36080080838c090000b0801608002810768fc801e0636a8002606cacc00525c0bf80050084819100044880040210f000b47dbae8000608201a100045c80263a8d30000606d4ec00900802429001814816ec43228002e107bd40050080015b097c6c800402124c00180800083080027701d64d003c738294006c0801b2504025480721a3d600074081d18f000b18826e14d89400a805364c02b20800053080024104ada900e0080095509c48880280374580036538fd400020807ead00a7a8803a,
  0x80064702744c802a20d370009008000df0800107041c51000a080028daac93480ba08001371a902880e004f8b8031208001f3030674808a8297f0001662f5d400480801369001d0480780809743003b64802a050250001e1105a400b4080a141002d9c801a62a2c8001c051a80002c08013bb3a66e8803c0800097080017501909100ca0800dd50131c4808c63636400ea080076101e350812608003010109fc800a080373f000ab08132080163300d59c80fe0809cd9001a5081549de7c8002a7fbfcc000e0802027002c1880161b41940030080009510155c804a0805ed90024088046080115903702c808084edc400460800fa12954a0802a2eee64001e080001d0822f0809807066000580800dab0073b081920800805310be482c4080064d00234c804425132c003008002bd00bdac802a080016701781880ae18900400c40800373007a9481e820782c00ca367680002a4c19340006,
  0x170c8800540809f05000390800295dafc00220808609000918801a080080f0981bc80a608000b5023118800e08056ad002a8c81b6081f901000f40846c0802345003eb8801201b6e4002012bad40018273e4400060db84800360809031005ad48022327e5800500242380048343e98000408001395938e080aa08030c70006bc80040801d990076a4804e0800623090c18818008003590800469014e99018c08018350b0c7080200800bb9004c308006288bb400460367c8002408007b5037bf08038080071311fbc08052848124000808007ed008d0480480809841001bec817a080504500791883dc08029210009f0814661a74400240801c4f00283c801601f8300002080240b04008480102aa47c002608ddfe7000020804008003c7108ea080380dc1b0000c0804cfd000f2880401359d8003c48ac200036080037100eb44815e08000a701ba88800408027a70794d08002367ab40054,
  0x2c6f84008e6d012800de08202c1000dec801e026c10000c561498001a0800e3500d3cc80ac08166550018cc806208a166f000028800ad0f5fc007802a3b400840ec5bc01c20802a4f0060488354080018500d23080080831a390000808030080001d080002b7d8ca100160e75ac0056080173302c578802a082983f0000648028080138102169c801e0333d8003c720330008a01a64c00b6080a76f008e30821008051230145908018080244d00556080940800061080016705f5c9009e1031fc00100dbe1c00ae6fe3400056080045dc576d480042eb8f4002c7e04c4003462d8f40032302e58003028ef58006c08127330005508048068120005a987784040808086e9007cf480040a00d5900000c800c080002f08006470a008d00480800de502e2e48006041a60000208136f900071c800a08086b70134e8800204886c002e1b84780066552bac0012,
  0x70dbf00004080083f215298804849c908003870fbe8000aa8e79c003201f8100058080107308dfc08020080621701fb80800a2dd14c0026080f0770009e0800a043e240054c5505c00b4080151700db848062082a70f00011881c208026830041b4800a0ddd60006e1158dc003c01c444001c08112a50010bc801a0503600012081aac50000ec8034085a185000084801a8db4e00046091b90f00003c803e100015d0169888028080005308000a304c3f9003c08116f3000390800c081e521000c488012159ccc00740589fc018c0800a6150060c81b4068cf4002c08054490002d4846e0a6b1ef000008800a0800f5b00381c8038020504001c0800a993b087480ba313b18000603909c006c0800259031adc80300806817000654819408021dd00640c80060804a0f012890802a0414f4000c0809fc7001c54801c09edfc0050082896700007c801604c260000e,
  0xa5dbd800486e9b98001a080038b1810e480be155f88024008012df005cb8800608047ed000654801e080119b0dcaa0806e0800a9900229c81600800167029db4842c15b9f400021b1da8003c082dabb000110802a5712a40018318bbc00220215b80044a740e0001c0806191002838801e08013f30020dc8002080025700bd38801e046dd4005e080addb0046b080300886f03000030808c08000fb080017b0399f90052080244100867c80c208000713364f080dc3065280042243a2c00180800823001cec82f0080364f0007e480ae251bb80148080152b0014b8800218682400120819507000430802816e5a00030080156b0e6280803208151610003d480640800377dbc66c8026076a08009c080015d03ef9080fa0805f5700759c8032080803f01125880040805eb700057080481b31e00048080b33f0001508048080059574754080f8082d4930001d0801c08001c946f57882000808209015b7884d4,
  0x1d2c5c00020a35680096098be4008208001f3009b88804441983000120801381050d44804808000b508003d7030fd5003a080112701cfc8802401f020006208032c9002eb4803008000a704444480b408000710800373056235002a032380000618578c00409fd32c0024698ba4003e036b5000360edf5c004e0800e571ecde8803c08664f300007080c0030230013608001b789688c809c2a510c00c804108c04b02858d4015c08026dd0248cc80220801e8f007860801e0622740006080042d00cf48801a080cce9001d448006322aa8001c0226e000f6503a2400308a8bec001a0b0960002202b524004208009fd030618800201cd2c00360414c8001c0b18d0001284b034010808017cb00366c802624e99000280800e4b002d60803208027af001024806a0800151080037702c6b900020802b3d0024048004080a9fd0084fc80ba,
  0x8032170400bc80440807f13003994803c0c55e4002a0a6858011a061214000a080e6ab0022208038080016f1630f08022087308b0000848008080955d00021480280805cdd000eac803c0802849006e3480020802363000790808808010210290408002a75e9400605a7ed400222947c8004e080025f01bfe480200801fb50532f480c40ac459500000c80aa2a9880062e0800095099f0c80322176400028a08b1000120800409797acc80780834de700042c804a54b4e801505daf88000408080f50096608030c678c0002a0800bb71cd214800208000c10346588012101dc4002e08002810082f880a208001330191f48018080042d07064480140800e4b00101c80600800dbd0024a480180586e4002e08000bf1d8800806e33ac340054080003d574c94802e0809bf900b22080c6080003d0bb1dc8228080028700cf6c80620ea68004d8d00d100038085271b0002e080300800a1f117500803a,
  0x4086c002608244e70007888040703c6800060802f83007794801e424a40005c086b845000028803c08041ef0014f0801c08003df44857880203a7668000c09a280006c080311909dfa8802a354a3c005a09427cf000020812a0802eeb072c548054086309b0001bc8314081ad19001f6480b4081c9c7000184803a1ad0600050080138b00d70080180a2139b000010800a0805135004df4804208052eb034f08835c08007bb04a380801c095a1800320802b5500463480ba0a1050004003ff900002080150b05864c80166342c0005a044784002a0800c950035b88068080dae9000158801867ef380052087d4400080216a400340806fbb006294800e08004432ef480804025590000624f86d400b2047c88021810aeb804b40800bfb839c40802a08064f9007bfc8066c911a00050080351d005d80801009a4a0000608003370ebcd4804408008c3016d0c8028,
  0x8057a10298d4805a46b4380264080001d080006116a941022e080353b0033b4809008005bfd9aff4804408009ad6820548028089037900003c80a201c1e800c0080023b03cd0880440803085026720806604033c021c05ee4c004c0d9a9400020801b47002c00802808001010284d08024080021d010fc8800c080004708001850a45b100aa1a5edc00369766100046082f95f0000e4800e080009701a308800a91adcc00203e605c000a080e747001680806242f4e40360081e34f00164c8096080cd3d00461081500800265014c5083c602b5bc004003a8e400360600a8001e0800805005784802a022ba8001a033cd4007616eeb8003c0801181002b50801e08000657dc46c803c080020939e4e4800c13eb4c000e023728003a3686f40044025c24001e0809ebf00e6f0800a080648d00bf04804e380000370afc0810a082d68300007c803a080015d24cac8803c4b9e4001b6,
  0x23a54c005aa4d1b000b008019cf04a470813e6372c4022208038990007f0802e02423400f810f2f400343c4e84004e03294000380800a57012fb0807806ab20001c2dc2b8003c0837fc9000090802608001010396348058080039700906c802a080025f0203a0800e080983b0008ec8022080033b010980807416dc38018a083c78d00015c820a0802135020490801808145df0000c0802408601ff000078800e080224f004f0480060801b0500d9d08004195948005a0802ccf002cdc807e080004f040128801e050b2c028a08004c714016880ca4b5694003e0809fdf002908807c5739c0007807b810001401bec8007e0373cc001002879400140801e0100157c80461a9a7800620c8c103000004806606ab58002808955cf0000788068124ec800240de76000364d9fb400cc074984007e08006d32bd5a080b40b2f28005e,
  0x251f4001ceb2b41404d4080049d0dc8fc803e08086a5009500802a0800925391d3c800418aa34002c0801a051defe4802e08002b3007d70801808170bd0000c08044081397b003908803c0803c650143c0801c080013908003f1011599000c0803139003390803203fe44002a0a673a9000008802a0f9154002eabe208001208002410068ac80740800a8108182480ea074fd80048beb3380016080e3e10004bc805605dec000b822c17005be1fb81c00260809e810001b88016080079f02d0548050c03f94000c08012bf01bd1c8078083a8e90002d4802408009710205e480180ec3d400400c18b4001e0800d2107fc8080de08003b901901480320a4920003621b0b4000a0819df90016e0803202810c002e08001b7575ee0802608039bb00388c803c06450400100fd1dc005408002573caecc8068080010db48e84804c0836013000114807e080a5fb003ab0808674b00402e0,
  0x80052f00ba84800e56a98800700806193001428800c08002e3035190802a080b4430090cc807e0ed8a0001408036d10031d880780808e91001ce880160804ce1011e8c806008062170148ec802c046a74002a49805000460805e57027c248030db9324003e691c580022080074b046464801a0db8b0001e0800709018f4480b849106400de080062b3705788186080f0f7005d848026080041b03fc108082b6bfbc0150084b4c028a01b42800420800a6fce0a04807208346ff0002b080400800fe900207080ba01fb840036080006708006d303d471014602ea6c00d80630c4001e0801e3d013d08800c080099b001780800a080017b080051500fe65003808052730004e4805a08011390aee1880281157280002080110b009754801608008710aa26880506cd44800342ab940001208001fd0237b480b047072c009c03491c0136b969e800140d943000040a02780054,
  0x5bcad0003c08035bd028818800c08018df262320801e139b9c0014186604000c0856597000194803419dcf4004e08011d11c93e0804808000bf08000ef0ca65100780800107011fa080720e8a7c004a081c6750000b8801c080ab730039308078080037308009ad00474100680233b001da059f440004080217d0c534c803008012b902871c805a08003f100b5e0800208087cb00205c80461342b000140801cf30013a883a007e1f8003c08182930000f0806208019a90015dc807e0801a21034510813e080334100182c801e08215cb000328808e0800cb5002ed4804e01d280001a025dfc0024080332b045af4809a080004f080028320ed710042a09a640060184944000c08034910482f480140800aa9015e9c80340800cbb005904807e148728008043737801ea08005db08006a1002eed001e080582d02b5d88036062fdc003e1738300114032ac802dc0b023002d6083cccd0000d4800a074bb00006,
  0x800137090ec0801c08022730a483880060800359255ec480260800db7221750801c0800c411751888012080033d235e6c800c398fdc005c080166900253c801c080a3af0013ec80ae08004ff2561d0802c23ed68000c03958000460800b2d210714820c1acf8c01000e147401c20801e070f5898846e021744000808106310016cc801e242d50003c0803e570082e8800c0376600010038b80001205a0840014080cd97008d44802a0805c6f0123e08078080044f6c6fb08030080067f0043108064082b78001a0866f3b00002c801c0808d5b0001ec801e08003fb0292e0804202a2dc005c1582cc000a5e9e30006808017e9000b008006080183b0a0f648072024e3000dc0800d7901c6f882fc08b7431000020845c168c28005e0803127008964802a08000c51e25f8800e9bd31c008208027d100088880260808cab0056e480240801b6b1016a4801643f00800360833be70001ec80ae,
  0x11b2200006080fdeb002abc803c1099c4001e08000ef03b4208012019f7c00340800d3d025f44800818df3400420f5bc000a80800cc7006290800609d69c0064087130b00005480560803ee1008c9080883d1b20015e08f8f400be0800035080019118a309028408001b718b7e083420eb5ac002202f6880050a8c6e8000a08092bf00c30c801e0814651001848802a080013308003b302283d009609757fb00001880500ab0f80030124a78003a024cfc000e0811da1000508800a080009d0205ec804a111a10001001d7f000560fe7a40040080475100645c80300e3a0c0008151bd400220802b310008d081080296a0001e0b61b400927232c0003c081a3710003b88546080b599000404829a0800409007738801c9fa890001a08467950000748036171b900034512688005405a420003008001a50aaac080066b11bc007a,
  0x1dd80002203969c00560800d03085cf0803c0800dab1594d880041f9ad000600801147096ff0804e04c26c007404ecf40054080eae5003284864e9228e8001c080038f1b78308014095601f00002880048d08a0009017f1000014082e5e90001e8804c0800ceb0458408018d40130000204b6040094080098f0018e4800208002bd008b608022080017b18723c807e080480b00b9a08030246b40000e080cf9b000164800a080011b104e50803c08004d5007cc880120707c400a808012af0b169c801e0800c9d00de48807a08023630018c4803a0802159007380802c1b60080034389940001217685c0044080130d000dac800a080002508001e78976010008ddce7000a008079f3005e508086081e731000224820e0800185080059f01093900f0080d67b000c7885000219980024610f6000e208005db007f44802a0687d8001e5f41a400a20802ce9000948801208085ff00045c8002,
  0x8001b108003e5021bc1004e080026905600c8142080041904f3e081be0aff640090080d84d00112481300823cb90012e4806e0a52780034080169f004560802a0511d4008408007d300249c800808017d500c014817e08006b94ea0388024080004708003d70e67310320080036d00e47080a04b735000020801433000b448028055524000202b768001e0806d610020fc801005526c00860801e0101c5d0803c080a58b009ae88060083534d000118803c18394000344a554800a808000250658388072080babf0023f480123f8d00003e9dc0e40006080022d02bfe880ee0472bc043e08027b301512080f63f456c002008047e10008ec80e434f8dc0028080014b08002f90546b50002080042d6980d880581d053800260800cfb00fe14801e08043a5003320800c02fa58001e01ea6400580f426c00323512c800666b777c007c08006530b38ec81b20976071000010801e080f277000584802a,
  0x8049970024d080a00829c0f00009080ba081207700098481503e94b4001e08006d30050a080c20800a8500a2348072080059307b12880600802e370821d881000389280008050c48005a42127c000a0880200014080051711180880a6080119b015abc803201f1d8008a1acaf401d213db500236080161900380c8004038e5c004a0a7078000a080a82b000354803208106c7000290805208021350f37a4804e36291000a802670001586adb70010c082076100127880320bbb8c00700236ac00443015040076081259f000780801e08021e5009114804a080061700b170800a02e584008605e0900108080011b0338808006083e2c70001e4809a0809e330018c0808a1874dc01220800f4f08e5f8819808010730429f880c01e43580090084503b00042880820807efb004224804e051a08000c10000614ad660800808000c72002f0801006e8b00038,
  0x8015371141ec801e08182c500088880440d115002acd3b248009018fce8016038ad380036080236b008394801e13d970004a33d65400be080025f0085e081b0080181d009240800ca04898004e080008b080015b06cc3d002c0837cf1000344809a0800029080017b072781003216b334002a081077700011880460804a230004ec803e05d940015a082e75d00009c804a0faf8800a2045fac01c008000df025ac480440cb76400ae080014b06b090816e02671400de01c588003403bf70015e49a15c008a080002f08005fb08540100700f6de0006808080030012508040080a355000210801e28455c0012100001d264990802c0803bc3021ad880400205c8000202419400162835a80012080010f2cc3c480307d7264007804f38c010a76e3200058086b8e5000030804e0828a1100012c81b2080025f08005ad006671011e97f554003208194e90014f08030,
  0x82e7a10000c88072080014b1e6d94800a080077300291084a61fdef401ae02a6a8000808002871acca8809c15c820000a0801a890031bc800e107510000c0806dcd0144f88046080f067001a4c8008147b74001608010730035108062082357500020c804c0ae77400d269ea30000e0806b5700748c80a60818ed7000318807208001eb00f45c80060800a21041a48804808000a3037398802033918800249555e00072080016708001cf02c44d00100801c4f00e6ac801eba4fe000021eb84c00180a48540090103db40046080089b3534c080680c8bd001ba080066546c2e482ee1e74a0003808000fb01a27083060e7584001e031228006c0bf7d00006225e2400180802029001a74802e0801b250089b8802409c1b0001208001af080063d0105e50080080f2bf00010480460805345025080805a0812e0b00012c8068c79d3c000608000a30258508016080153d0c324c8078,
  0x80163d000a5c800608001677bf7b0804a1f132c000a70819800780810ff7005508802c08002dd2dddc0800c0f5af80036080392f06ddcc801808001f301abf4804c080035f0421a48054090a5c008a24c4f8021c080dbeb000780821008551c90000608042080574d0003b480380821ca70000dc8040db0b7c00302ac594001a080405d008308801e0dc15c00b4080096b0228ac81f60800371006888810202a32401142ab61c0038080003d1c406c800c8bc574005a08021b300b660802408176b90000b880061a546c00c688048000240842edb000038804c080387d0043e0804e08001cd00eb44801a03ccb00066a8b5240052334ce0009e080199702ddfc801e7b3fb8005e02a92400a825b564010a7d8e88000a0800821025a0480021a0db000300808041004c3080280800679002400801a6619f4002408f8da1000014800408003fb0127a4801a,
  0x80013d080016f0234d9005a081e34002008e514007008016ed2ebbc480060800f170082c880080802d65000658802a088004005e0c29b80006044d54004e8a414000780f1cb001be08001f31218c4800a0800b99002dc080e6162a34001e09b548060c04726000488dbdb00060673f90000c08000a701d488807e691e04000c080366b0018c480760938e80036763ddc002a081248b00073880120800089080044f056305000c0aafac000808003fb009d2480780bf2957000004801c021444000c25ebac001208008cb00d09880cc0ea090009c0801b7f01a56880a432d97000600800aab0743b0801608019b105b6d4801e08001070af9f88012088fa400d4080262700826c8016081a42b000090866e0801877003a848012137470001e080b201000394806a080aae9001f808012931314002a080021d08002810173290044081e76300008080a60afbb4003c,
  0x800053059a3c803c037cec00244b17f40006032790001a0800b2d0162c480de080b0b1001340803c298b98027608005d5003a7c82622c9ec800de080009507e0248144b247b4001a08110c50018a0801e3e3ee4007e03a3b8000408001b10ae5a0807408033a300b2e8801c080959b0027c0801808001cd0e409080080802e39002800804890d910001208091850006a4808a040b58002a0826e690003d480180805567006b0c8022080035b05c3d08042080210d00ca148062b133580058080ad53000618801e080004913419c82780b8624f000004802864ee1c04ac0f827c004c080096b004d34804a1a59180022080010d900fe48006035b68000c07107000260800851003efc8016080268f03be98803e022354002a08020330caa38806a0fd9bc001208014cb1c2f30805a0c0dbc00180803d790025748006042660002c0b063cd000008801c08158ed000a5080b4,
  0x81351d00053480bc082ed5d00022c82ce0801ad7001fe0807208af7f90000848044085e6a300027482f8116c040024081510f000d74804a01a998006a094ceab00000c802c081906300016c80462fba1000120813bb30030848050169edc010e251ed000160809e17000714802a6c4d10004a08240e9000734804608170ff001dd0803808005f3006e80801808059ed001df0807e3e8c5400f4080032b01bad4805408191b900104485a2057e80001c080546b0044b880060808ed301170c80420811f51000fa8801a0815d31000c44812680049800060800a1f035df48030080ada50007ac802808103e100039c8014081191b00031480603a99b40042149150000a08000d302ad8c80182e0cec005436266400660803581000ac880e01f7648001c1f15e00006115c2c001a0800683a4fb6080120802eeb0004fc813e08011c500118080480803871000e50801c082b88300052880720558b4006c,
  0x159820003608130b70004948042281f90008a0b30440180080483100043c803401f0d4002c092d2e900001c8022080051b0213a88024080007108002810331b1000e666e8c00420800bf504d3b080820800de711370c8098080148d01534c801c06392400865159d8004608034e1003b1c808a0808b2100043884bc0800ffd0067e0806e069404008208013ed015fc0800209b5f40012c7d94800342333100018080040f081a8080560818d150001348006080026b024ec88012080509f013384801001eaa4001a2e94b0001208002e308003970084750064046d4c00ec0823c95000b0c80d219ca1801da08009711f24cc80106280bc00060818c01000258803e06c9d4000608000c5182980809c2377b8004204036c0028080019903b93480204109a4000a068d60004208033790010ec802a17bf3800188120880018094c680032049e7c0088,
  0x80076110e2c88060084636d000238800c173900008e284f640104c0b06c074a07bc8800f608281cb0002cc801c022f44007e1027380032080325d002294803408000f1080015b021bc5000c9b0ebc004ec9718800180268c800240802e3700357080680bdc20004e043c6c00120816bdf00046080120800a6703c25480de098bc000640811f2d000708802c09b92000288ed5b000541a37d8005008488770002d8800420a000002a0801b3b03da648006080016108001d3119d61009e08004fd2236dc813061e9e400260800d210171888058080872f000b5880fc0e001002d008005572409f080720800a7f00d7f4839c4e755400060801247006dc8800801c61800780802cdb0623a880460adc1c0074880f64001e0eaa7800101be988002608426c000a03e9880048080004f080016f06e9e9001ad5cfdc0012081091b0002908048,
  0x808fc90008208004931668002c037c40002214a3b4000636c870002a0802b9901b3b48026446d70000c08081af0005c8800c02e2e000124410ec005423f50c00367a7278001689117400541347240032218b9000180802a65011d80802a01b1fc0016080029559340080a2080c6eb000b94801e08000ef01128087e008005fb1101c080e40821b0f000918802412ee500092090f7400120800da3669218805a6ac36c000c08006df4e104c80223c0ee8000e0800119080016101298d005a0803847003b18800c080b2c3000230800c080cbd10004e8800c01c6400010080475d001c20805a100006114fc9480300800f95129c548056080044f0392e080400800ef902e560803e08017950051a4802a2834b000485dc680001801e3d0004c0804a7d002118801e080511700d62c802c080122b0036ac80880dc1ac001a080e8ed0015e0805e4d7dec0026,
  0x802b690b396080040805c2f005b388002080621701200480247afddc00040800061d91cc48060080540d00d14c802a0481500030224250006808000350e0c00804608016b50031a481d46ee6a401c2c49ba80120080009da2028880360800bfb001ecc82de9998e0001e084eec900009480d21b6e00008e04a0c400de08003710074e88050080753d0184b8800608002390feef4800c0800e4b001e8c802802f6ac002c195de4001808021b50350a48046080799300e700805a0800955a5faa48084294a14006853158c00dc3207b4004408012710184cc803004b3d4006c080033d08d97c8028274dac01be0cad30003a23ef5c00e408017c90014dc806eb397c8032e08107f9000324824008000a3034e54802c080179f002ce4803ca4f89c00106bb854003222b0c8000408102230004e08030083d6330004808080080065b002a8080220800e7501392c80ce,
  0x80040900b914801c2285c4001a2a33d000580814dc7000240803c08000c5076c9880203b62e8002806c97800681a000800540802ff5001fc082740894180188571bc8004e16c394008e0807fb5000450806612473401fa08003050079908046080a229000294800e01b24800361283bc002a5c4838003a080025903138c8168080015dc4f35c801808a28c900006c80140812c4700280c80160808fb30004208008099b7e5000010801608007c900512480aa080001f0fd73080120810015005d2c80a00ceb8c003c087f6550000548038080065b002f5c8010082c41d00017480500b71ac005a19c4f000645dbc58007e080019100bb4485a21380e8029a08010e708b5648052080f08f0000f0800e0c8a73b000004801e0800517003218801e3c610c003a09ce8800480800959085de88074117010007008000fb0d3e90801e0800805433a1c801408714110000ac8006,
  0x7a9f7c003c021f8400a208007e102caf080780800cb9047a008042080008908000d30a4a8500500c095c00480805617000f6480360800f4d001de0803a08002e704d5a4801e0f5310005a080199301f6d4801a08018b30d7b78802207dd9c00140809f2f00458c8024981acc00669ae81800d60801f0f000dbc81e6080006b0d8270802c052f880078022148005408007550049a0802e0b41440014196d8c005803351c00060805e45004620802c0802d1f0154a880a001f9380026080428304fa74807c080098500596480680844fdd0002b4807808009d920359c80fa071970006608176390004748008057c7c01b40801613085d6481a008001d300a6048054456c3400be0807d1d006378813403a580000c361c780054081503500034080d20802773000cc4800a0800d0f0020288066080006b08001bb0499bd00500f885400280854fad00030c8012085248018608007370109748020,
  0x802e85021b9c8136086e20032c0800a1f0038f880161e879c000e023fc0008234203c001e035a00003c080210d000be8800e07e3f40078080151f00407c809c99719c00a00a7449f00000c803608004eb00b2f880380807dd50003088024085803d0002e0803a0b51dc0006080045d0ead20804808012970ef1f0808c5a4e980048080122b00e2e88094163500045608087a1003ffc803002052c000e08231800782150680006080548f02bd24802a0286b800580b1888009608643790001d480840212640030064df4002408c2b6d00002480740800ed1344054808a59e10000060a86440018082c5a30000d4801e0801a3f0a9d4880de080061100634c80162326e000080b1cb0010808698d700008080040800653005e98805a080041b05f9f4828404a584000c9e7dc4000a0290d00090402570027202ac1401f0,
  0x80041b09e86080100800833186e4080140800259013c788012742abc003a8b290000120800925002dcc805a0800397394728800605aad400240800557119e8c801208023dd001cb0801808009856c37808116080051700481c80a2080034700b0b0803a0800335080062f004ca5003c188f1c00860a76180028080685d00187880120806d3f007be4807a083276b000130801008298b70000f08008a6a080005a08b71eb00004c80403eda5c00ba0efec800b41aa7b001260801c2b0cebd4834a0800e87006bf0802413c56800163f123c00480804d8300066c80bca746a4003c0636ac011a08003b3011408812003462800e44830a0000408068ed0004688038080032b005758807c08053ef0127b0802408008ef6b0aa88054080f503000c00802c0803a510029c8800408008e9a17c60800c4a329800a8045a08005c0800407006f80804c080259f01dda88104081c4930000a080b808002a104be708092,
  0x8000c50245f4804e080006508000e9086bf900681f9ce8001608001cf0dec8481b8080092300504480240801b7f000a3c803007beb401ec0b6bac00160800e2f028980803c032aa8000202cfa400d6af6a28002402b0b0000e08094b500da74800410c1940006062820003209387b100001c80640800e1d014574800c081a353000ec48002080314501ea58801c261060003608002ef1811dc801a08002c53e8dc0808a08005cf9050d483720839bdb0004d8832408002dd047980802408026cb00f7a8801c080003d08000978c9701003c01b9a8002a02c664000e0800751006b688004344970004208046a9000a2c800604038000900800a81226da0805a43823400120800d8b00196880080801b91013c1880221d634c006c01d15401140ff204000280bab000040801f7b01d5c88038083f3470001b8802808013910ebfc880c20800a49078be480304e970c014a46ecb00588,
  0x8011812298d880149b36f0004e082eaa500006480ca080602f00768080bc0986dc900002881080801e2b000c8881a4080028300691080905b613000280808a5f007ec0804821ca50002a0962640060085beb500006c8032080010d08002dd05f0990006129c64005e08000fb4d05b0803808000bf03e900809a080161b1442ac800602fdc0007e080008b07fc74808a08005b3002c70836c189948001205916c001a09098000100825519000360803604f8cc000208eaf89000050804008005f300b970805408091510002b8804a080021d011af4802a080023900b1a0805e02d3cc00743fb7dc0022c2089800540655b00038055e2000dc0802e6f0046688320080f6370008d880400805c09004548804e0800b8908c8d48050146c5c0046080024b1fc020806e0adaac001e19fb68001c68e83000240803a130061388026053bdc0264081978300012481c208007d3237e30811e,
  0x53a14000408000b3045aa481100802f4b00088c80460806e45003120807e088a13f00003c803e080223101e038802a0859a230000f4806a64bcc000620805383031a0c8196100a100092080041b0366648214d5a71c011008001398b4be480d820d3ac02ce080ae2b0001f8801a0806e1500025c804c08c7f2100003c807808015b5047f7c8014080011508b22c8034440f1c0006061a40000c54ffd8008c185e70002a0812157001b5c801e17f80000fa19b9e4000cd4085c000e080003d18ccf8c01608c9a6900003c800e4a9d10009c08027af000a28847e0800047080006705dd2d02d8080993d000bb4800405e2e400480802e9d062c0480060803f3d038dd8802c1489700004208ea80006080187d00cb7c808c576b2c00760802a0100db788020797d28003c08002f908004b1015aa100e407d548003c08092ab0001a0803008006ad027740802298ff04000817b9e4000a,
  0x801d530b16e0800c0803aa9000628803a080016118d074800c08005810721a480ba08003130109c8800c0806217023bb080de098026b000024802c080033505e9e4811e048d2000920cd0dc00c602531001b408002cf0091088068085396b000068805203fc3c009875f3f40142cfdce000540c0408002c080c4870002e08010707f4000f608516890000fc80121fa01000240f4638004a202eec006008028130042d4802a0701c0001e14f97400041938fc00900800a9f00c9e480c80a6d8401ec0800cfb2482f481420865359000090800c0de2e800380801c2d000c0881421b3da4002607f288003a01ed74000e01bde8006608020ab001804809429111401aa080195110e540802c08001c9008258803443d700002c567ff800422b2e2c002408004450080fc8022080327b0652c880300801a2d0fb9b8800608001f30700a4808c,
  0x4a394c0020047a2c003a0802275041a188038869b48003619933400dc05daa40584080b04b004b148052080150b04f7888020d967980006080abb9001b1c805226ce6800080809d55001ce8803a08008cb003c24802a080006707611080a40802a6b000638806a080035b00936c800e08007572b4678800a02aa74003c0800ce552ab44803008008272372ac800c04353c003c10d64c00260800647007d9080280942c0024e0824791000efc800c038f5c004e24d8b0000c080610900a748806c0800043080016f04168100664ab3cc00b43c127c007e080028d006d1082e80804021001d80800a08000c502600480066077a00018080049300441080360823e090000fc803c44aabc0024171444001eb455380026084ccd50000f480dc080031d51f06c806c0801867001824815e08005fb0037f0823a080076d0761ec80c6080323500adb080340800f670deaf8805a080002f09ba3c807a,
  0x800b6f0387608006368b2c0078080005308000896342cd02300321c401140c18040004043254003806d6dc001c14946c00380804b310003bc817208062e900b3b8803808145c700188880160ca2e400420806947001758805c0816ecd0008c080280801619015630804e08397b1000624802a06ae000008da16b0000408028810010c880389f2468004c2e8660003c028518009004ae38003208319c700010c80cc35f0a400880358d40036a040d000120a7634004806bf4c0066080163d01dc1085541fb4a8004891d5e800760c2f3400240800ac1994704801a01bdf0008e0803127012594804808019970991bc8014081cc5b0004cc800408023a70023f4802a04d58000540804333004c9880360cc084007e0828ecb000e70801a034fe4004e081095d000e20806004da20006c16f67800fc0875ae10000708022,
  0x4b9c0002a0803ea1000a5c8024077574003c080013d00b8ec800e2edb90001809050fb000020804c0800115080015d01ffc90038080b6b1009998802808002e35e792880a80801159029fe88020080006511997880702d3918002a0935a0900000c801a080432700e650800a0803b1b000b7c816808176ad00012c8020c8fac4006c08002cf29dde4804e1a5d0801ce080174112625481c090285c005408363f50002c481b8081cf9f00007c80103e9664005a02e5f0001408000bf0800617016ac900b8080040f27163881b60816cbb00012c80a407814c01200c9f399000004804608015650014b8800c057cc000240800373023b688090080451300064880266b947c00820800df32244d88074378620006a08004d541bddc81b20800ac12b5968802a0800d0100931c82160802cb7000688804615861c0018093268900000c8014028d6c007e0803afd0130a8808a02d914001c08066b9001a7c801e080010f6e73008030,
  0x91464000e0800dc90147988024080045501f3a0801034a940007a0807e710045bc803008443b700010481ce08099af004a50846808000b31d510080e40802cff00e1088036080071f0def7c802e080011b038cd0801e08004c70978e4803608394bb00013880240bb680002408001cd080025905daf900240804d8101f950800e05302400220801a231c1430806808005bf00c640806a071de4002a094cc8001208217f900084c80ae1736e800125775240018081451b001b24803c080008339a1948006040ec0000c9378d800240406200060080004f062220800e080059500743c8040082293d00006c800602a6d8001e08001e72ff8a4802a802cf80002aad724007e7062e800460805441000eac81040800b2300c37480b84c41fc015e0800fb50096e8814a080061145ff2c800a0800107089b80847c08098410085e880340801bc500eb208012080015b95a18c80300800d8500c36c802c080238f08fd948082,
  0x80004311969c80300805e9f00384480580f04ec00140801139008b4c800c083e0400340804dfb01c53c80920ac5f8011208021f501128c82c60a5098015c0800851079c30807e0819f3f00032c8070080058f005a3c8002080088300ad3080243b22f8002408007f733f380806c264f38000a08020ab08eefc800208096650110b0803a2df39c008408c13c0006080010f677f28802a8292e400a8080f35b003714801e392088000c01f9b000300801b231fae508144080f5f9003738805a08191690002dc80bc0800ab50ee3b4801c08007db0364d4806e0807b9b001d38804635901c02ba0806305000a4882f208021590ebd9481020803143001e008062b809b40054028054001008002690a2b4c8074080811900176c8004a8b81400180413f400960801609020388803e080653900376c801246bd2800c00829ff5000238813611a5f4002c0814011000e2c802e08027370007c880d2,
  0x80055ddaada480320bf1080022037584003c01db5c010a08cebf900002880340813b3d0006c08020708080000401cab8000c08000c108002f9044521006e080006d08002830ab7fd003a0807beb006030805c08120770041c88148055f6800d206dbfc005601d8b800280800137707fb8807415f2c000be0802a2f01523482f608087a1000b0880820a401c00904830e400420800b1b07c8f082721f18f4004e08039e5003af0802e0800eb9098e44803e07f328001e08004a348f2ec805e023ee0000e149e1c00180313fc0034080020b062d9c801224a36800e60bab84004807b07c001c0800b1100410480800a3534016c0d0d3402580803a790154bc803601cf8000c808026f50013308016080017503c654802a0f8a3000600450300002713e6400703f8a2400f03db5c40002080060d16436880420b1a1c0018,
  0x8005d500bf5480f408ff34900002480060802831001b3080aa0800515026d7c803010e19c00060804f6d004030802e080365900558c804e080a54300d15880540800061080006d653df100960801e8f0069248012080002b10d100802024e5c0000606bb3c002408000df0de86c805e0871b000c2022e2c02b008002ef0c17dcc18e0492b0002836d7a000601133a000800800cbb003e6083a8080bd8f001ed0805e4d19fc0002166ab0001208004a9008b0c800a0802eeb005748803c0837d1d00012080021b0fa400a6070710001e6c825c002a080118343a7008038053ff000220808dc50020dc800208008bd5aef98801e080024b811cf48046080091d0d7b8080320843f8d00028c80b802105400060805029001f208032080a5970001e482c206d30801689df968004a9031b401bc080026900a4d482d0080061f0c258480420803d9d0070d8800a0800493004a94801208019fd0010808012,
  0x14a5280002087a540012bf068000180800d0f03edd0804208001f302d2bc805e0799b000420812ca30033cc80440840ee50001dc802a15b2100096223bd400480802e7900059c815402ce2c008c02d1840064080033b050d3c8696083839f000240800208000e5080010f1a836d001e132400002a0800115038e1c801c08011d10156e48110119c2400d8bb5adc0036081ff8001e02f3bc0006603cb0001008007090079b080060800b9b006e64801e08167d7001068801e08039a10296948080080636700131c80164eeee00066080042708004fd00d4dd000c07104c00183ceb5c000e0800ddb001b7080420258c4002208c28d900001880081d6de8007009fc46f0000188008100004fb25cc8801e0800d8515ac34806c1bbc7401f0080001f080043f1c16050434444904010e0807b8b003c5080ee086a9d50000248006c7ca8800380f7eb8004e0805eb7000a1c800c,
  0x862add0001b880040be7400132080013d55862484b00801a6914e7f48020034b2c001e08004250ca18080608a1b400042080569b0003c4801c092ea3700000c800810a6bc00300806ac100647c802202e110003c1351080062d41c64005e0266b800080271480006080229f04ce7c806a08037f1030498803808612050000288034080004712e070801a6f2504001004f7c400ce02fc60001e069a3c000a08008e107ebd0803c0b641800720801e89071574807401b38c003a080844f000a08807808002e3007ae880e6080149900791c80ae2d1e8001420303b400f00a2dd400440802753001b4c848a080002b080008b0dc38101020800653015cb4800205adb800280800b2d03aed8809c0800c413e2470800c387be800120800161549d2c80142a7f24004e880eb0004836f920003608009ef05de0c801c1be994001a08019a90008d88070,
  0x80062f0acb7c801208006473e86b88004212400006e1c5c4c000408008f9001c2c806e08001390365c080280807fcd0025b0800c080074f687e28802008041f3000428800cddea800036282d94009c08c2ddd0000a4805a08007b5471e3880100800bb90035e8808605416c00181781cc002e080003b07e3f0803808009c7002300814414fcd8016e08003f50118dc82760802e1f04141082a608012710b515c800a07cb90003c0800fd14f46288042080a2c500de84806008106af00092480ae0557e8008604aaa4014408078a1002c2c801616cff8001a788d7c0016047118003008008691d0088800ccb00a00012080735700155480986353fc001e032d50008e0654e400244cc5fc009e08202c1000070800408012d11cb378808408046cf00bb2080680800a13005bf080d2138b14000a0800335007cf88078080327500cf188054080062b22be40803008001190587a0808c,
  0x8001010268ec80de06f078001a5678a4003015800c00100560ac00b079cd2c001e08adb8001e03931400180800469018ee4803c14cca4006a080055100735082f601b5d4011e08002b300ae1880624561ac002808005f30a2d74810a08200390001a0823e0b765400241a0e2c005cc89d1c00120801855032e408024080bb09000878801e08016b50010e480123bdf38004cdcdd00001a1169cc00880800dd30041dc807a080103f0ada888028080c2cf008b68801e04d2d4004e1000059492960800e0800709008164800603d4c8001c272340003c08ec55100001880720806ca101536c805608000d36272d8803408002ef080079d0087f100e4632718002a082068d0001a4849e080374f06532882d044596800080800af306588880040800400018080015b04b9f080603152100086091e0400060af9280042496a740084,
  0x13b10400340806557012dd4805a082b00005c0a6b25300000883467816740150627ef4021e080001f08001df2557610012080165502cee480a6080050b561090801e080144d0013bc802c0cd0f400243b4b2c00460628f8001805c5c8000208007eb00e45c8028080172300c4a480260800d2d003aa88016020ea4002c080221b0007dc80040809b1d001d7c802a0800ae5012b8880fc630ea0004ed7d69c00020419c00024080518f000c68804208005775913a4802408007cd3ba77c8028151134004841e3ec005634e56000880811ccb001530806e07591400c40a3764012025d4cc0060026ed400321602b80022037fbc029008013f3001244820208000a3080014b0590a1018c08016d90294d880062f31cc000808012fd08126c802a085927b0001188072080704f00f46c800a08001d3026a608030080028135e20080aa080b5010003048042321268009a,
  0x49e78010e0800f59009fcc805402928c00600a747e700000c801a0800bcb00ea70802e0800097044304801e0831801000168804801b7980006025bcc0078082bbe50002ac803608089cf000ea080f60800265025d4c801e15feb8000e0b062400640eae04001a080004705b4e08016080035907bd2c80200802c0902c05c802e08031c3000c7881460880add00011c8222080011b080050b013719043208023510017bc80eaa5b690003cd59a780010080028304bbe8804208001750885548030085e05500009c8072080036d8756d0800c0925681000018800e08018d901ec8c817490112c001e080f82700287880583eed580048080705700430880140801bc5007a30805808004455c28c0800c0800977023118800e05114c001c0801b9106ee2c807e062658000e2cb19c003417121c0024080009d08ad2c8008080546d03268c801e080465d001dc0800a3c096c001e0800859ac5e10811a081568b0004ec8050,
  0x1ebe800aa44b39c003c08006d968689c800a08018df00718880fc085b6000bc0808261014a0880340801f9104a4c080660801d3500108c806e080008308001fd01df6902b00804c550046c880203e0c48003008260ef000a288046080252700173480c21ab118001e4cdd7c000a14833800440806695003ad080a003cf90004811fe2000621bb75c00a0788a9c0002bc9ae8000404a4300024090e280086085209d00002c80f65c72f0017a633bcc0016bde790003c08070ff002b08803c27558000560810f57000d0c806c0ed34c004807b494005e08b20a9000030807e02367c0018080007116485c8054040bcc002a1968d800500800595003e088426080015d080016f01405d00060800cb3002b1080222ea3dc001e058d70000c0843a8001203eb44006c0802ba5019c448030022fbc005008015b50817e4800a,
  0x808fab0045ec802a02d7f00292080153d00c15c80122c21880092080062b00bc6c801c91eec4001a080010f063fb88366080952d00028c808e117e70012e0bea540010080a2af0002f4800e08dd18007008002a108003a10054a9001438fd70009a0828c250005ac80060deff0000e18f80c007279fb7000106c65d004100464f000060801079021964801c080ab9d0040148002c09688002232022c0042080671f00e760801e08d7887000024801a060130004003b73000064f34f40066495ac8003008059b30048a880800801c190038a8806607185403de080089f01879080126122e4000c10ba6c0004080019108c45480ba08255410008e8800204f004001608002d70800305004f99001208031ed00b97c8012080000b204cc08012119664001a08011454a1a88809a5cbefc00ea080049327fc6080c821a9f001c0186c30006c,
  0x5f9e7400841feb640054035c34006e080051507edc0801608124450003fc84aa08006adabfb40808013834000520acb3c000e0803d1f0004008018071710000608ce51b00002c80344faa9c00e60800a21857b90819207252c00e20801795001b78807817bb48001e240dd4000e0af7e0003a08034690130ec80264fd4200052080686900a17c8002080038b017de8802e080468b000f0c800c1000013a05a14805a79cc50006e081230b000104801e2e088801062eaa8400b002354c0430080672701e3848002082ec130001a8800c0202d00006080007f08005650200e5000a060270008c08000bf08001c90cfc390016304eb400d4100d3c00c40800dc7658614800e0279a0000a48cf6c00060800581cb7f00801e15552c00080800f4301e90480900f5b6c00e20829de30001b0802a0800aa9012b4c8044054f64000a0807dbf0002a0803e,
  0x805a11001d508070080003d080035906ff9106620ad57c004208024cd000fc8801609344400140820f830015bc803408005273ef07c804401d9ec003a080296901b5d08048035580002a080065b009bac800e08008f5002230805a09f824000a0906c390000188020647b48001623b6ec000c02a09c006249f6000024080a580082049af4002c0411d400160803e81054810807408032f3001928801c080d559000150804a080266f00172c801e080ca39004dc08034053b08007205ccf401942b124c006a096c27900001882b40ba1d0014203792c02900800aed00ea64800c54d1fc000408047cb002f3480320a5164b000008804e0800fe9035a8c800c17e19c000a080183701b1e0801401dff8000a0800b0325500c805a01eab0006808023a70021a0804603773400380b39e40010ac704c008c0803a27007f6c80520904f8001e,
  0x800527337b60804a9825bc003acfd12800fc0d33e0002401d08800020800dbd001f9c8048080023b08007450099f5005e0803ec5009198800e0806ca90005448066080069d123ee0836c01d498005a0d72e400520800de5411e1080383403c0013008016f9114a208030080008907e900824239a69401540b295c0006439a5800361521cc000e080059f0b7dc0801e0800355008644801c08cb2c00180bcf1c006e0849c3f0002c080e2094106500003c81980800d010012b4830208012530047f880060804963002f3c802ecbcfa00014082ee5b00020880583d03f8003e080018501b634802a3e0bd800300c40b800540812d0d0003d0800a080098501707c80301bb97c00620804c4b00ae888018116968000a2a9c9c00301560b400260800e8735f72880e40664c0002a080d37b000ba4801e084b1ff000370800a299eec00723064f800a4,
  0x80e66300213c80428531d0005a02178c004e081ab8b001c80802408034bb025d58801a0fce2c01bc1e9bbc000a1b1788000808008db0043788088080061f11ff88804203336c00560803cdf02f2d8802808042f101015880480800617004698801ebc7a740014080240b00d48c80300800de70539e4804608037d500052880360801fa50ff36c8050712804002e0800281018e7080302b26f0006e08070a500450481800806ff50006ec85020800e711121108006040a4c000c01a5ec0014080153700238480660f24e800460810585002ba4826a354f4800320803581000814804c3075fc0020472cdc00169e7d500012084c00700012c80861091c0001e080204d00163480362ec0180004080009d8bfe90802a080b1dd002ebc805602b43000942d59580074076d80016e18af4c01ec28eebc0046080020900d44080061861d4002a,
  0x80df67000118803608001a308003a902465d002e13380000260740140010080189b00bea4804a080ea35000100849e09f4840046080006d067728802a0273fc00060800a7b006be88024081623500039080720800167080023304efcd001e080194500945080364187f40062080c3bf000140801602d3e40014a9b90400b408001016c0e2c801e2491280010080007f0aca28802c07df3000821f383c006208358730002f881d44445600064052e4800020801a93003cdc80040804efb0040d4801803f7440048b89c14005a08010850aae38803c08019db114720800c02f08800061e8fdc00422b8e580026896d14005a08091ed002b2880160808e690011348030080201b0020f4802a6a49e8001208024f70119c48032019e5000de0800097080017507663d023809ce4e700000c835001fd24001813d12c003a080006b1256a0803812faf000040801cb5002118802a,
  0x963c2c0060051b1402b613d2f800200800c5b0204088082080035b0106ec800e0813d930001a8810628dafc00b4084ff4500021c8158082682b0003c48028bd797400500dfa6c00060807a1b0082788046080134f3370d4802a721ab8001a714aac005e0340c8014cc46ff0003009cf70002e14fa84005a0800371008f408032122344050e0282c000084e08900028023820000e1a2aa4006017d2d4001607723800240800af10082b0801e076e3c003e08171e50000c880120bac99100000482e6080030506f97880da0ee1bc0010776e2c0038081add700044c80360800fe90f7df8801c23f580004e08095cf002d3c807a080177702d2508058080024b013740808c0805111030db8805e0800c6d00135c801a0801e4d0161988016082a6d70002ac8006080042507a70080380804ded000a3081440910185000038827a0906840026,
  0x80036d1d20a4801e119bf800fc0808cdd00297080440800e21005cf8805a08028c1000eec800a021660009008005930057c080080aaed0001c08000fb01a748802a080685d000444800c0801f9100311480ba080035b5eabc88078114f18002a096873d00000c802ab59b00003c08009f52a8538804208009a321b22c803008001c902cb2c8020024694003408739bb0000248048080002b17d744804210ee88005008000c5262988808408001a50b1ec080880800065080006d123e7103cc059088005a08032a7004434800e53a7e8004026dfd80024080286100600080380612b0002808006d90030c083c80911e4b0000108024cb7568000a141dd400320a1d0cf000010806c0800f1700d0a88046080b8f70005f48042094a28000204856c0018084b9370000c48036b65df800540547c00070080378d00b6a081340801ead000bf8801e0800ac1009b6c801c31bce400183a48ec0008,
  0x8001a5080021d0905fd00120805f4700043080600801d41000850800a32c91c005a088b601000108801e08008cb810624807a1747d80012083709700028c8022248eb00056089d44003c0802bbd012134822008011630f0bdc817c0495a400960ea1e8003006c778005e080254300078c80380809b4500071c801c023de400060800a81099fd8808608031ed00ad24808208003478f51e8803eadc26c0018193f7c004e03ad80019c23779801d605db6c00a8333e54001e0813927000250801c082cb31000078800c0318c0002001fd8000220a87a4003e080074b01edc0800c08013910010d885460984ec006c0bf644000a020a30004e080648d0009fc803c0800623045f6c8006a128f0000e0800305007d6c80340800eb105283c8002035b7800ee08000c5096a14806e0815a550005f0801208003ad00464c806605d1600028080002f13a5b08096,
  0x80327702c3d0811008125f5000130804802fb0002160804bcb007f7c800a69c540002a080b4bf000654803c080013301ffa48266860cd800600809a2500dd1880040800cb59890a0801802cbb0000e031bac003a1e8160001e080063d1fad2480021f31e00034136338015e084922f0001348226080073701e8d0800e03dcc4000a080bd9b000540800e0647ec002e080850900f28880b00542c800762582dc00e6086e14300017081fc08000ad02e24880620ccf6400c4080122b1560cc80140493ac00be0740880060080001d08000e920203900200809c970021b8800a08008bd03957c801a0800083486400803414548800ae08002770064a480120623280050080091d002ea8819001bc7802a608147650000b4804a0bfa080144080061100287080160800779004bb48008057a7c00420d933000962b05dc00eec80388004e04d10c020c,
  0x80d04b0009c48028094494006c0800ec34a86a480201cac8c005e0b3e680060080082900f7f880501df0d8000a1eab5400b634cb68008e1b1e0c00320df5c801720838c9f0004a4802401b1d40036080024b2b5ea080ae080048b94e27c802c086b240024029ad4002e01ed68002c03c250004213d20400100801f9d0010a484da08001eb00f79881560800a932aeba480081bb4d4002829865c00bc14c24c0016080204703a698801208025810ac92c80020832ec100008080480801d750011b080180800f4d004b4080060801b7f00796c804208000355ffa5080d23e13f400184b754c001004f77c00120800ed50010f8805610d8040046452ca0000e083be150004ac807047034c00d208001c17fb0c0802a0802e3700057c813418fcf400364990b800728a5d94001610000435c3898800e080366d0125e4811e,
  0x14c90c001003eea4002ad5aff8002a8a1f44003803bf74003408001a308001bb00a825002002b79c002e0c7470000e04ef7c003a3cf0c00012080457d000564806c0f98dc004806462c00127266f0002c08017270077688030080025100a348815c080635f0060a0800408003470290e881020c3d5c02fa08004e100dda0801405aab80078131a5800603b3ae80004080134f04a7c080c608c17f300003c80d208008bd00735080202bf85000420801795003efc80a6080018d05fd0080f8080274d00d870816611be6c005a1bcab0005408014b700e38880560802b7b006dc480a817dfbc007c2ec2240006625de8001a190bac006c0ccc8c5000004817a12a4f8006c01b61002a4080028303b118801e081e2e300018c80920dd108002208b47c00ae3e01d8008603b14c010e0800527017ae08012,
  0x2deac00621ef2080018080048115798880180801183002978800405ac60000208011c501b2e48046080018508003b900c9f100868aece400040874bbb00009c80020820cc5000458806a0800cbb19853480a2999d20001408013c3006218801608013df25a40c8036081e04d000360817c0801079068fc8831c082d55d0005d08030080248502dcf08030d8789000124a9e74000c080a5dd00029484640801a0500a13c805808f484003c08031c7009a44801208002ab6c6f6080200800f31028520804e0800265515554803c08002ef01aaa4802846a154002a31f6f8001408000df0115c080060801db7001f3c807e975ff800300807d09000da8804c116c40003e20a544002a8931b0003a08001c100bc3480ae08002771f5d20803808d3f730000508198080184309428080cc0801bc50512f88034082875100048080540800aab68fd48814a0807b5f0059dc826c8a830c02e802a20c00120800985004ad88036,
  0xc423401ae38ef5001d00802fe7000b508024db2f180040080147100ca38806212434c001024c8c4007a08080db00415081c20a2b5c01e4414e7c001408174ef000124802208003130a7538801e62957400de6cdfe0001803e610000608005fb0033cc806202a020002208070cf0026f4801e0806fa300192080140801999160318802a3ee334004e03c518000a126714007808067910243fc801478146c008e0846f330000c0803624d494002401d0dc00720c00180162449c9400da08002cf05f9b080760a9e0ed00000c8002080e7c5004240804e080075141d06481780801cb7000abc81440803e6500068482ea034178020e08b6bc100003c8020d73f3c001203f638001e06c5fc00040800f67019b0c8012285810001e21060c001a10300000184e2290002a01b94c003a08009e3817098801e,
  0x8009a300bf10804e08073210004148006049e48008408001750111c0804e0807fcf0011dc80f04dd804000614f868006c0800709006c60802a0800061040ecc8042080003b0ac1e8800e08029bf011fd4803c073e94002e52db68004e080023b0ab2dc800608026d502ecb08060080007f040bf080fc10d328005c01a20000c4021b88003208003c702bafc8054093e88900002c806aa3cb180066150bdc006e0aead0008890cde0023009b680018a08000a309c54c821e0323f0000a0801a1700237c80380bd68c005408007570094b480244ab2940030456e8c002e25ce00004e080634300033c800c08032090016d4801a0801efd045a8880340c97b00002935f8c00c43562a4003632d018006c0800097080062f023a6100060802fab02145c805a08033a103e9a0805c094b12f00002880ae080035f13d854800a025b18002c08037d50042a0811a,
  0x17ea2c001008027b302076c801a0802047000be08058080440b0006f0802c0203a80030083af2d0001b88058b285e800360801607004b0c8024080101f000edc800c08091c00480714b400200ccb5c002e8edcd0007239ed0c00420803d370391988116080259f00110c81909797f4007a15aa68002aac5d0c003c0801a7b101b64808e08023630cdd40807408010a50a40d880ea0800af30088fc813e6c389802941043e00168080067f0042108046080156513c7f480020803ea100ae808018081c4bd0013d0804602285400243cd56c000608000fb8c3d90801e07fddc001814163c001e10f4e800240801ab106a680808a080189d0095048048080008904446c800c080f95f000e7c801a0800eef564a1080be1ea7dc007888c7ac0056883d38002e614964000e044900007601e57c0048095254900000c810a082f1cb0000508040,
  0x4d9b0007208851400ac08007273a0cec803c18131400504fcfac007e08018b3006c20802808000f104cb30802c080f2a70047d8802805b6c80072080363b07e3b48042080cb9f0018c0803005e320005a0801327001d9480ba70b7f801fa5f5e7c006008001a3529e648030084aefd00005c80ac080658f00099c802602830000220800e8700333c8060755d840002081ddd70002088016080154303b8148206080013d017fc081a4080c8570024b880be587f64001e0990c000125e69bc00ce08003df24830080b8081482b0002108054080cfc50002888002357844009001f9f4001e0fe4b800784c622801c80806155016688802808001150130088012181c740012080092b971850806c080700f00b178812e081e93b00076c8090cdbebc00180803c1f00532480d62634c0042c0800ce50080e8802608d2e8f00001c801e080238f0012e0801e18ea2c0078,
  0x141b9400140802fd100409c8030080041b0ea08c8010085cb1f0001bc800e7cb2900034081e51700034880300800fbb001a2880061c2234001e08006cdcd94a0801e080094d18468c802405c1fc00320929cdf00002883fc0800b1b0848008214266ec8005c02902000d208006df0053b48018350204002e50eef0000e044d940088170c4c00541cd37c00147680ac006005d71c00901167d4009c0365140010080074500300c8026038230000c08004e11e0cf8803abbdafc002a01aa90003012d350003c19afb8002a083c0fb000384819208012230081c0806002268000322e283c00109e73cc00602f448c024e0800ffd0015e080641a02980026d87f9c02200800907060aec813e0804337017bb0804e06645c00720901e73000030800202ca5c0030082a6ef00012480340810f37000324804a,
  0x20a6c00fe34e18800d22caecc004608c1997000018801426a410004205df5c001c0800be93eef4480142a5cd4044424d114004008012b931755c803801e9740034055b9c002a08556f300013880b01db528001e0255440034080132d002a9c801e080077300952880060acc44008408003df0069b4806e08000a30760e8802a08005097ea81c81a2080150b021ed080e41678c8007e01b1a4003608000430510c0803810393000180822fb7001120807008009ef020940806813e1f0009602e82c00b80800191078f9c808c1f764400a61000011b764b0813208028810ef4fc82f01e3b14001209d23800300800ffb0055488016080a53b0029f480320cfd2800349e2950002a482334006823e10c00beb7aef0000e08063ef00716c804811593c00a608002bd0aad48802a0801a2d0041f4817002b6c40118,
  0x8014750035d8801001c7e8005008000fb011e788042080132700cddc808a080051b006010802e0801777000e1c8054aa298c002a0801d2102c808802a376e6c00801cbfec00040801741007e248054080b915000aa4800c484cd400020a7b5ed000008802408305c3000070805e38829c034a068fc0016c08004c7029b3882be72d9a40068080195b0b170480185618740004080051b00717c806c08012bf1fb6fc8032781bf800040800fd1365b20800e080daf500349c802e0825129000108801e02e6a4008608013bb0e4c208034082e7b300007880540298500042084c41700003c803e08019ab1770b0800608ccb7500004c8072080922f000260800c048b7800280df87801580802abb01127883a6080116f01ac64805008013d5000c34802444863400ca131a0000200727c00028080040f08005db0046b1002a0847fed000084806c085622d000054806c0803517005334800e09e13690000108196,
  0x802ce90113ac801a08008a521a390800a0808e910077c48026ae9910002e080011b080017b0159850092080058f0041f08016080146b01dacc80480d6974003201af5000420800139080035f0281a500362bb2c0001c36c948005008066e30003b8812c0800a8118bc5080c4080016f0c92b880a4d48c4005e20791d4002e08000251b0f6080363ff3e4002ace9be0003608009e30242f4800608000c5018c188078028b18001e080028100a08c806e4065a0000408103490001f8802c026f80002e0800bb703513c801a0800d0f001bd0806c1ff8f80070140f280018080051700ba7880ae08014330072cc8048080268f001374803e08a1c77000020802a0c0a1c7000004804e08003290054d080c001b89002920800e7505adec814608001f31e7d80818a0abe340014086c19100002c801e080096b0593c8803408001670a5f60804e080002b08c70c805a08007f70026d080480800805001d4080740806403005a288198,
  0x80258d018eac804a080b27b00482880b408000a303952080280808e630018f08056052db4003c08001af1017ec8046081fa330001e0803c085f06b000078800e080e717002f9c8042048148009408016db124320815608005810032648314080b3cb0018a480820f415800ba08071f5007e0c80140eb7140042086c16100002881ce945a3c013e03d270007c0800e8f13f248801408108c7004fd0800a0803a2700066c803608ea7000381dfd40002202bf14006801ee6c0016397500001819a490005c033a180022080118d03ecdc801a0800871251a208054080c1090084c88004513f90005a08001af05cc9480aa54b0d802e808439850002d882260805827000324800c080933b0035dc801257e910000c9b8d2800180803cc700ea4882de465b0c005208000df026f2880920822ddb00062c800408013eb0c46748018060ef4007a0800511006748805a053c8c0040,
  0x177694002a02f440002a0810d3f002294802e01d4300066c5a06c00360802f4d000a9880862755540016080006108000bf059a61005c0801e7106138880a0021fa8002005ff08009a0801aab005ff48164080169300121485142901b400562e7548014206800400320e5db0001c16b048002610cf640036045a400016280b0c0024142a94000c083311b0000e4800c030dbc008a1a7d08001a0b03d4002a0801ca30028008046080905300030c801444d3ec002a0800eef04713880460803dc101293c8032082563100006880301cc9d800d0b888580090082f89d00022880668d54e4054008000c7011f04828e0808963001980809808645850000d08030807890002e080210d00f90c801a0800125020020803a08002510123b4806208002090139e8800a08012cd1856dc80025a8450001c01e348001408000df0660d0800a,
  0x22e480005001e32000360800f07004184800444229c00060800ad9182160811447ede80012080229f0362c48006181998001e20ecbc001a08011fb0010b8800c08037c904be808010646ce00032080028101f5ac801608006b9dbf150800c0801ea105e3c880745657f001720590ac000e025ab0005a08029ab0dccfc80c4080150500912c803e0801f0f0269a88016080c9cb0026dc804208000ad34f6c8804208001cf00a0a480f608077b3012c788210080008b039df8841608018d9250cb480100814e0d000474800c0800cc70f2f6480569e6638001008009ef002568800e08184310001dc8048080e7e9000b2c803401d36400120800dfd0baf90800202fa3400241129c4002e0800cf7064ff8809cb8353000020800853026c24801c850c8c005025dc6c00b20806b93008af0800208249c100008c805208005bfdd479880480814167000888805a080928700395480381686a40030,
  0x8017e900eea4806e080d43b000700807e34ba4c0142080000708000973b5381003c08028c1007698804482bc800004ada168001a08007090029b4804803f1240034080755f004b6c80083d534c004e0863421000160807e0800ed109fc5c8064b593740050059494001c080003d193ddc802a0800277006210803842acc000540aaad27000008809a06ecac00725d5b800026080218508bb1480de0823513000608815c02bfc0008e080051500890482a804459c00dc71ab34000809df6c004608018c105190080300356a0000e0fdd3c002e0804a230003a88018080660701db38801a01b874000608212e7000cc8802e080025905e344808608004811539d0803a08060e900bbec807e080405d0011a0805a0801b47001c14802a080123100cdc8801208061c70008c48042080009701af10823008004eb0039b0803009ae5001aa08027ef004e8c841a080ceb7003038802a080b213004844800a,
  0x29ab801480809ebd00310880369983f40066080305502bf80801881edf0004808005030030c0801411ad280030080138b004388801e087e8c0108080dbcb00022c8154080083f02b74c800c0813091000cfc803008018a70036b480260800fad0d0e80805e080010701545c805403540c000605e3b000260cb12c005a08092bf0049d0808420b9180088080020901e9d88050080480b012c2880b43dab30003408f176500001880129b95740030080df85000204800608021410014e8801e21600c001a08010911508d8803c0800935005c30804e0832ef300025c8072081bc85000110804c080097100bf88801a40c51c026202d30002cc080027710f1a8823e08001a308005510113c50008d88eb4004e08003710071c0802292814c00320849f0300003880422d0fdc003005d484006008006bb5a02cc803cd8428c005e0801ec7030e4080484bef10001209aa25d00000c8018,
  0x80387d001590800c08051a100ee38801415fb50012059335000340800cf10020e88006080a98500108c8024075fcc001408112f9000c0480c412b9ac01404a11cc029e08006a10073c8800c08021b3019470801201faf4004802edac001a08004812109888022370ee4006e391ca80042080002b07e47c8006082439d00071880601348b8000c082298b00092080340800c0b047fe880c60783cc010e087079900003080c6080541101278c8008107884007208011c51b55f080120814b5b00015480900275840118080110b0f039c80ae08150f100018080ea07e7ec00480801a2f0019ec80e008002412619f480dc16599c014406c02400380ce201d00000480f68e934000180812a0f00151080604f0e500234098938002276f13400664b27480044095f9fd0000108046d6f6ec001e08ec6800261b63a4015401a8ec00e6,
  0x80454103c890800c080119b01277880363e39b400046d9ac4010ad5541000064a9bc40048081241b00019c80240800cbb003184801808004eb75faf4802a080040f01053880ba236c5c005e180000b724e7880240801343008d908002b8460c007608001c10fee20800e08026ad0040f481bc0800935c23b4c82820800b9b1027288022082e77b00089481140800d5500155480c2883f480100084d065000078800e01ad04002e080136d004560820a080035907cc8c801e080035f2dbdf0800c0ae37800261b55ac00427fdd38000c0803c35004c9080fad494b4002c136e44002829b10400721b429000362777dc010a0800185014630825808000a30282a0801008000a7080013903810100560807027013dbc8096669e780072534484002405b1e4002208008ad003f18800810b8f80076acf224006e0800d811824a081440800a31b971a8813c080064d0328208168,
  0x8a83c5000054800608000ef080060701080100242102880012020664001e0800841034d5880a828eee80482080ce7b00439c81f808058d3017ce480a004d19c002a08006ad00f780803081dc20003c085c08011c08001bb12473080460800f67003a4480260b7ae8003a967dc4006e0886089000038802a71483c00280d131c0032082abe7000140801846a210002801c8c00018be99b0000e84a52c0010080280d005bd4802a080028700f0008030080011b08001cd069ae1002c08005c9bfd5a8802408024d9057100805404be4800880805d470007c880d43a0660001cbd697800901a09580456051f2403360805b97002cd08038080063d00d0c080460805209004bb48050871d9c00460802cef001338800202014c000a089c3c5000030802a0823125000a5c8038081e7b50001cc800408000a708005c904107d002608087b300056880060adcfc000a0807f430023b88014,
  0x1c8918000808640df0000c8809a081fd2d00015c81020feb8000ba16845c004a0875275000068818408005270258f0801e5a75e4001e0802e6f029ec88104080715d00181080b80815cad00018080b00800be900a46083ac4a63e800ae08000a75e187480261061e0001c0800029889ed8800e0ce704001e1d77f0001e1d4004005e0800c77003a68800e0bbf7c003a27d8780044045c8000180df690002e081ace1000ccc80140800f4d018e9c80d2080022d0ffa58800408000d3165660806c084734d0001688066081c5830004bc818e7f71a005340e0048013c55b48000560802353021fec8054106dcc007238166800280800371a609f880020802e7f0a323480100803637013704800c0800259080027702082d00080276dc005e0800edb2f83b0801408000470f06e880721ad85c00ae01a638002a0801e95004c24803c03413c002e056220002a,
  0x8346ff000594803e08002dd0052d0803c0afca8003408000890258308020505c70000a181af4004e14ce20002008009a300256080e208001bb00a3d4805c08015f70081d48042086d2001c6023acc014c050804003a08010c90076c8805a080125f0d377c81e80805d6d003ebc820208004d5d6bcc0811408030ef038a1880268c7cdc003408000ad04c89c80120204c000b6059d1c000493726c0014080adc3000194800a3b96d00086080db250002cc800c24037400648dec1c00c26a65a000a608023350169a4800e0835f9f0001588054175630006a212dcc002c0801b9d000c4c81ec08b824100008c813e05bc10015a08018e50ac8248008083f7b700047c80a8080a1e3008a5c800a08008e90081d8809008000e50d5678806c071130008c074458007608000470adb748062080073701e47880180801ec70205d8806608096c10096ec804e08005956daa508064,
  0x306af000e209c39c0014081116d001c0c801608014b7003588804e22a40c00c0081112b004c8c80620934fcb0000288058084fc33000378803c1d6d90001e080c917000bdc800e05532800a00800e3b0038588084021f9000260c00757000004807e08907250000f8834c08000c711919080fc098f92b000018815e080e287000f1c80767c95900060080007f09acb0806e0800a630066dc80281b21cc00fe0b5f91d000008801008002090142388038080614b0003b8806408003ad0525f08086356c0c001e083e653000128802408000f10286c0800408214e10010f8801808005812b80d880328b4e0c000608008db2e7248805e087ffab00006c809c69ae84004208000532da920801207629c009c08c542500002481040800167a0ec3482ac5b1b4c039a08296bd00021080260f3244007e0803215044d3880160800137080013901bfe500120807973000ee880021c109c005809f75c0020081c14d000a64801c,
  0x8daf400120826b57000268800ad0de5c00960801d4110336880f2098752300001482d008012b30961f480fa08000431a25c0800e0f5d04005e0801ba712afc880242e25a000300801c450009c080d40e9888008a08302dd0001e4826a08071c30032f0805a07c0c4005402cffc00402e7c04004808009a9786cfc80a80800065326c1c80060c6078000808005bf06c4b8803a0800a8500594c80663c1c38003808026350c7118800a1b41c4003c02481c003609e1f000e6178da4004c73e71400c27a2fb8017a080015d01070c80821716f0012640b2f4001e0da6b8004a08020fb0014bc80c425fd94019a080112d0017d8827a6bfff40032c9a4e00036036fbc000a039ba0005a0356040030080099b0fd8cc8026061ac0004c03c738003817acc800660800e710030a481c80bf1640006,
  0x58c0ac000408001070a70ac8032084d039000038808a0883ed9000064803c1a820400120801367131e28802a0ca59400be13d41800d475cb6000fc09c2a8026a08049d301ea04800a080220314cb8080a8158f10008a080044f00450c805ab57808013a1982ec00161fbc18001a0802351017084819e92c2b8004e2548e400285502cc001a30eba8000a0b90f4007808559c0014b2d854009a08019330189788030080163904c6f88008080028d07e5d8843c08059ed002790801eb836bc01020800b2d26df9081e0080004908002c5046231006e02fb3400223b109000260760cc0006069a58002880aca8002c0229d0003008000830803908064080007f08000a322ed690030b50ff800062922e4000e08008e15223e0807201fb64008208d113d00001880ec0801d4b116d2080480806dc3001310801857bc600042,
  0x2b96140078080045528be0480121e2c4000c008005c91a3f4080684a329001c8341ba0004c203d48005a2c487c008a080157d002280802a02e5cc019a022f8800d608001a5081a44801e01fcb000088a1f00001c08327eb0000788032080129702e61c808e126d6800022231b4001008006a10026ac8084080003d05c964802a08032cf0015d8803008009f7004278807a080363b00108480124a2eb0002829160000129d2bdc001432b84c003c08001cf4a9d2c805e08508000125244240044080020b00a49c8018081097500023c8054071894009a0233880002080037300f1dc81a24a238000c0cd4d0002e40806731002cf88466088dd370000b4801e08002f5071f70800c08023270226088002b1541c001c08155dd000144800c0331a400120801db303cde0800c080160900d75880080856a910000588016080005308000ad4288a5002c,
  0x1a482801a008013690f3668864203193400300803b59000acc800c08002e724377c80040808621002d9c8006080007f08000df2413c9005008e950100002880048af810003608032cb0144cc809606fee8001a080543700c42480100812c1d0004ec803074fb740014284944003c082d7930001e48010090e7c000e08152330001e880160800ac1006b94801e08024410106808098027d10008a4b54ec00160810e65003d50804e1ef03c000c080048b00330c8080080143b02a0bc80045456c40054d2b63400b4096eac002c0862ce900002c8186080a0b7002ae084ce121a84001208001df5a7ee0800404cdb80012080a1290001bc80060803079006b2880185cdc4800bc11ef40005e02bddc00960802b6d000f48803c063960005408000fb06f708805a0c4974006e0806f85000e48800608011e727af54800a08067cd0045488030080010f035f28800808043bd040da88022,
  0x895ee10000a48006b141c8000c08001eb0092e080400800059080006d0c6ea100e6076c04009008004a906bc548004123a5c0026081dcb90000a08090088425700010080120ed484003c080485900e294801c09b4240026082543f0000e080a00802b3f03ada0829a080281b0045e4805608040f702ddc08016187ee4007420bdbc006008491ed000224858c6f636c00540a9b2400360df140001a080159b0af0c480220803e050025c880500801e4d0d8418803a0801c8b002724801408474530000dc806601b040004808005cf7c44508028080003b0937e0800e65b8c4005a47a4300004080064d0fac6880080800065080006b5515b9002a080ab19000874800628c028002a08082310011e480820362400012059b5c000ebba18000960800b9b0112dc802a08008ef0a3300800a0885121000024804a08004d50998c880044791f0001a0800a7b0223fc80820af06800a20522240066,
  0x25b50008823eec000480d7b5000020419e400645a8cc4001a08011a5071110803c08003f1004628839c0800c5b266c00833c0c1238004e2f7d9400120c3598004008c388000c19da300018080006b22bc0080500801ec1062920805208007bb007b0c806208000f100fd1880460971f4007a5f6158000a0b985c00080800679142a2c802208026c30282f081020800ae7018f9c801e0800b8d0089d080180e1ba00012080161902d6248030080c109003d2c8020080033708004490095d5008811bc2c00140cdbec002e0f2988003808000492ce7c8801208002878b967c82e00bee84010208062e9001fb0805a08006bb00894c84980a13940006083100003008aa2e7000060802008015b5040b2080c6020254001c08000bf060054805008462730000dc809408003776742a48006255498000823dc08001202784400460d80180002,
  0x8db38c001c080161b035544804202d21000240800c2f0c1ae8806207df0c002a0c4450001808b4a750000208058089a42d000030802408001f71ece2880381f6978010e08009fd03123480880800595022c2c846e0800209bd2b508036020d8400320800a61004ee080601693a000f62dc6d4001c08182390002c48024080253100090c808608d3ed300003880220e765400200213ec001208008bf2fe9c0810208005c9d1a8bc8012080ca4b0007d8800408001a30107d0801e080215f05a87c80080807f43000e248012080006508000951cd661000408eb4a7000018808008213790012e8807c01c4a0005408010851d0658806eb953e4014a08b1d8025e0800869042d9480ee080050b006cf0817c0a0bb5500000880fa458bbc002a080091d187dd0803c08006790a60f8801412d990006a02fc4c00fc86eddc001403db2c00120800c0700cc88800a11d744001e080b9a100a668802c,
  0x81087d0001808060080008b0a53c08018080031d0add30801208032c900402c805c08a162300004c801231cab0000c5682e8009a1568ac000e751e8800de04cc040010080015102952c801e65b71000080caa000018080082181d1f0800633410c00f608027770a2758816c10cb0000e6116eac03c408005ab2eb354800208131e7003f288022761cac007a08040df011170804833bd2000ac080022d0bd4c880420239c400320807ced001ae0800408567d10000a880726fede400660801d5d028758800c0808cad002550800c1caf280096c19dc4001408006fd08a1ac80fa0810f3f000330800e080094d014bb4809c0cf674004c789c54025a080017b10459082a407aec800b408010c9000ea0817c331438019208011451c208c807608036af061818800e02162c0028c9a794002008a48570000ac800a0652f80012080013902cd3c8044,
  0xac067500000c80800584fc005208080a500024080300cff60001a089e28100001c804808ee2c001c7226ac02a0066b34000e0b4ee8f0000088012080854f00043c8034035b8c00421d4408000e08051df00916c80a6b3d21000c608006a3c5cb5c801408ad905000034800c81301c000a08012b30011d0803008000e31c48b081760848e3f00032c802801d0ac00380c886c037e1514080120081098b004df880160800577002fdc805603b6b0008e234d44004a4c95e000c494f2780018612648000e0646e40034acf8b4005a08237f700087080320241940046080096b877f8080321b2e3400040ae8dc0014080009d1dfbc4801c01fc8c003c0800287403ac4802608000ad100270800a082c66f0003fc8048080055d00525c80120800a61036a3881bc28000036c6390803605c93402900c1d9d1000004813608e3af5000018821c,
  0x802141000e70807201a8a400260800833a54060802808013490da250801e6a845c00022efed00030026c50000a03a50c00780800af10022ec8020894fec00de11ec300046080098f00627c8024091c71900003c800e0800287382d00803c0335380006080144d0089bc8036080036d0a46b0800429206800360837b7300075c80660804b4902bb30801458bff80384083460d0004a082ac08000e3080010d014c4900880800cb5229a5881040a51f0023a920a7400040803901072f3c805a0d80000018080675b008b50804e083c34001e08001b7182bf8803209af5e1000014801c77e88400060815a0f000510800808020a1020140801208139690010f480040d3d1c001801fee4000c151b0c002a1487b800380800e57002758800c2a48100004080040f00cac880180800c8904390880c0080035b0052f881b84d6ea802b60a0fd40014080017f0567648028,
  0xcdf07800160805cbd01170c805a0713580008327ff8001c0745b0002c080026504f34881860800581008254830403f8c401340804601008e648250089b19d0000e480120813bc1000f18801e081f4dd000b34803c081bf2f000ef480082ac2cc003a05ac000078080014b5a83108024080191b007c9880a8080830b002748805005300800060803335000acc80340ed594002a08002f9101e5080566f3a6c001e12b698000408000e908003ad046ce1003c078a0800aa14cfa4000c08000bf08003a901cde50064080048b0032c480a476aa7c0040026cc40020080c635003f7480420810015005bb880d0042708014c080038b132ef0802208004a90519fc866202a4e80016036f9c003c0801cb706f4148002080008307a000801c082b8490001688018098e7790000188008080026b0800493005df900600809dc3000688801007e04800300803f0d0004f8803008bd61f000078801e1c1574004e,
  0x80016704e51080b0080ac930082d08048080006708000df1bbc01000c794378000609015f700002c800a08005c90039788174080a0b5000960801e04034400020b3360003408082cf000288802c0800cbb002fe0802e0800c83009384802408003b900e31c809e08000e596e20080ac0b69b800ae080065501c6a4844c1d3e34013208040b101a9f080822b587c0032080013318c24881980a49c8000a086dfc002c93e834001c16bb4c00665d4db8001408010bb0120e0804c0803d4300ba48802a088c2d900003c803c08002091075d480443f7f24000a08000df1d75a0801e080030559b8b4802a0806d3101293080180800a1f003d20803608020c300144c803e08001bb02bb8881363b8fbc00a26e54b800120807e6700030c803601d148000608277d90002948030082aeed0006fc8002080fe4d0007a880525ff5ec00a203e5e0000608020e3016b0c806255553000049878280008,
  0x8012fd070f9c800a5882d0003608013f900a86c800602cd7800385bb898001e04e71c00180800ef9008b04800a028878012219a0240190080010d055f2c8188080f13d0002bc800a1b42c0005008007c3006220807602046c0054080d1570024fc80120800b5d05d6d880aa06226400cc080014b72fa7c801c0208d400441bdc1c003a08071c900157880600b4be8001e1b67bc00068f1240000208004bd00a6e480120803899002eb8806408214c90000f080445812d800249ee70000300801ae30008e080760911a8500003c80180432fc007edb7e78011c1046b000a604d01c00de0801cf906a8a88048106f3800a4080139300fd90846008008a500813080fe1d775400101b294c004a02de00000a0801e01096cb4806e126e9000767358ac005c2c13440030080af43000ba4805ec5ae100030,
  0x814651000924815c09b796900000c80a20801a2f029dd881807da1080104114430029808001c90229808038da7710001e422e7c001808036f70005fc80184084ac003c04f534000a08074fb000a9880201293f800040800c25649b608098029630004e3defbc020a080141b000dc0802a02a4240028082f29d00059480b40801f010017dc800c228dd40030242a54008c0800551002d3480820802ccb001320806c03c8e800cc3c4f5000fe0e434c0006092a380040080011900e238800208000e51bbd2c839c68f6ec0028080078b0271a480380800cf1005c44805816c98c002a072fd8008a0b337c004a1e1480004e022cf4001e080008b15dcb880b808002ef6a747880c82ebed8006a08012b5143b74805a4ea020031a0800ae700efb4800a0801cc900e148801e063ef40012080085f080089f00235900080805e750007588012,
  0x80174100be3c80780915dc0034080eab30002c4805003fd9c008a080083f0219f8812008111830005a8818c8f6b90025e0382ac00f45fa3540036082d011000060805c08010932df7588022080017508001f30c41ad003208001df035800801c0804ea10003a8800608005fb00552c805a08d9b0d000018803203045400ac0800a8b2761a4804408007c3054d4c80b8111c24006c08aad4700003c800e8d8ae00046086a0c003c0801de1055e848006080006b080036d02de11000c080222501ea08817c03d640000a05deac043e081311500039080480804be90014a0800e1a7344002e0800e3b0f46c8800e2c27ec00780800c95176444805e08406c900006080420855f6d00015c801a0435580096080f01d0001f4802a0800833058058805808010bb002418803e080298f01a7c4803477ddd4007e08008f5176178802c2237c0006c0229a8006c073730008e120bf400b6bf1cc8006a,
  0xb1c14005a0802f11000a18800c0eb0a0007cae5f58003c09963000060801253005b2c800211d6a0001c08001cf08e1e8805408000d3075780801818c3f0003e24109400400b01fc018c08001c108005f300d3a5013e080152504b540805c080139102da28807c08016450d2ed08078719e2005040817f35000378802a277b6c000e46923800a88a09e800284e78180008d3fd3800720c4c24001008047a500459c8008080040f858afc802a0800151080058100bef10012080004f08000d309217500040801a4d002b2c800202566000ae080402b000394802a080d481000190803608324c0042405740003c08086210002a8801c185850000e082e19b00007480240819469000964800c080011904ef34801204d330002a080d015000eec80360d53b000060804cfd0217b4800430a74c002c0801b47072bd4807e0821ad50007488018080144d018ef8807008000970e33288032,
  0x80c7ff0060788018026bf80048445ea8052806d2180002080fe95000374800602f548000601cf7c001044d0540032080011b0a15b8801208008f900736c800c55a294001c3f1fd4001e0d56180042057d74003008017c900225c800608145f300013880020800a755779ac8066080d7fb0007b880a608001fd00bf4c812808887530000ec81080daa9401ec0804c570003ac80fa0800ed12011b0802001ea90009493f288000e0584a4001c08003f1008a54801a057f40002a08dd75b000064804e080bf870002b0807801c060001e0801aad005bc48006cfe048007ca22be00002080031d2ae57c804621d3b0004e080002b4b73bc801e0c91c8019e080009d1d15ac81fe08001fd02b80084e209e60c004e0f28a0005807f9500002080909b00b57c803635af80005a080115f3dfe1c800608007094ce8c0801808001af0126508072,
  0x8337ff0007bc80320800925036dd08034080235300b868800c01bff000143063c8003008002dd0224a88030befe88006608336650003c4804608083e7006750800c08005c95c7f48800620441400ae42021000a80800bcf01c2c080480803eef021330805a080091d01cf8c801402d64c008a08006cd05d14080100800059080010f0370e10096082d3490000cc80680800db709b8b4807808150a300074c84f80a753c005802d2dc01e60807af90022f8807a080b54b000e24801822ff8400360835b6d000428800404a430000c0c9b28001839f7f8005c0800ddb5339f08090ba82f0003a0807277001074804e079e00000c02b398000c08002cf080033701dbb10026058054001011fa9c00d40afeec002a8026d8000c0d915000280b5500003008005f300432080240871d9100013880a208106430008ac800e7303a800466eab940206c512e0028c,
  0x8045c70125d0808c1a8f18000c0805cbd00244080340800a6105e78881200800259871ba8801e0403bc000e06ac40001208000ad083974804c08084130002c4801a0800d3f015bf0804c08000432758f88048080025f017c8880020c4b5df000004806c080095f01a1d4801e055b700168089ec001840800047080006105b9c902a2080011b033a34822008b3ec01f40883a17000034801608114610027608066080157f003dec80389c30a400522000005b0ff40c0360805e45001404804a08005b301c3c080180567d0002e040b84002ad6cc2000020bba4e5000004809610193000420502c400280800e2f005b44801e0800bcb01cce0804a08008210119848024080032b03471480d8ad575c003615018800700801993001d8880140800301061ee0800a08001af017a84802c0811fed0019ac807608004491f7dd88062081458b0012ac8148086333b00011481dc080098f0eeedc8432044b78001e08111730021948034,
  0x80619101dbc88002068354002808004c700f27c807e08071c3003288802a109794004408000a30bafd4807e08000fb08713080060802173000e9c8046080025774bc3880180246180014089fb59000080800a087978f000024807408486190001f48004412fec009208037c900200880b4080041b153790810e6b47ac05d608009fd009d4880220e00040086083b1fb000188801e42c1ac0016503f100012080078d2cd6cc801208002d701ace88014035c00003a080065300f114802a0800713014e3880e0575308002e080406d008e44805012271c00640803b230125ac80bc08009770d261c80047ee52c001e0811f390000d8801a0863019000094801e081888d001168800c089d50001c09a529b000018801430a4b00004080010100dd888044080ec29002a80804673161c00ae080015bb9ccb881d40398d000b40e0ce803660484d40134080023b0135c480a81357e4000a,
  0x33a218011a0812bd50001bc80cc0800e7d001cbc81260ebf8001380800c6d1bad7082762011a4006233b32000120385cc000a459048003e080056501457c806024317c0096080064900dc40803c08002573cd49880480a4a380054025cf00012080262900109c804208093b500baf8803602936c000c08352930003148058080035902d9e4802407077c000208036e900656880661df1bc00940803c35020cc480840b0bd4001e08565af000030805a03972c005608005951748b081740808f690026988022122304000e08244f10002388016080128f14ce2c801804506c006c0853d730000cc816403739c028e087e96d00007084c6080139d008364800e15f39800160802c77012174801e080008908000a78ae3a1000e2ef8940010080469d0047f4800c2a3e0400060806415014b8080201dac40001c08024cd000798802a080314306fcfc80020801229002630810c,
  0x2fdec400120807211000750802408009714f08d88036082c63500045c803e1325e0001c030768005408001eb0159c0800806d510002808026d5019e60807a0801bd718768480280800c0b01220480303e9ff4005408174070001bc803818c34c005801cc5c00f20800b2318cc7080b20800065080010f21f115005671620000581bb73000144d91b804920800191008fa482640b0dbc003a08000c72da6c8801a0dbbcc000ad1b080005608062fb00119c80ba08098090029e0801c06d608000208000ad03eabc8016080067f0050b880060804f490003e4803608011a7002e8080060800b2d0749c4803c0800b5d001a94801e62274000180800b990015f080200800829003010801c4f83d80044080004f08000710fa0f100580377a0001408018e5061bb8805e211e54000808249d300071c8034430eb4001e3b51b8001201e6cc007232f9400134037d3800a0,
  0x846b430000dc806c08002f500644c80521bae1802160b6de4013208d4f3b00007880720826d29000ad4808c08023c5007fdc80280a5bc401ee06c9b000184c5b60000c08002e301548880040801ad50660c0801e0800209ad3ae4800c0800aa901b60c802a045d9800800223a800b8080062f03fe8881220800fef002824805a0802e010508f08024080003504b898803a08001bb080028700caa500c805759c00d808008f500232c807e080597500377882ac16df2000100800eb90e4840802a0d5f6c001e080161502b8f0800c08005290041e8803603c2f4014c080980b00024480ea0800d8100a940805e08147c7000114801e08216b90011b8801e081ada30007ec802a0805705024798801e78b61c00080c5acd5000004801e03a6f0003408021e90504d8807802e4280008a097d8005a82c8ec005e0800191524f8881fa1dfb6c030c0648dc00360937a0004c0802921022098802a,
  0x886791000090818c08015830020e8814408001af01f530802a28f65c04d48f1aec00083b626400ca080006108002ef042bd1002002c9f00046d2eb74002601ce5800160800cb3001b54805608006fd0291e0801e0804a230037e4803608008f902751880300802eeb0011f8805e0800d2100c7d4802c08745df00005c800c07e4b4003c57f184002a0e3ce0001e0254740016080c773000888801802a9780014b790a0006603f994005ab8402000040807f33012ca88080080031d09f2f88030099fe8001c0c6540000223102c001e100001308000650f5001001c080387d074328800208320e9000154806408b3b1b00003c80020b1898000614c5f40024021e8c00d2082c3a500010082e00800125080018d12f84100e0080263b05278080600805c00084080146f0010e8802409269f1000010801e0656cc00040800199783f54800608d25ad000060800e0800ceb079a3c8120,
  0x7f860001e080013306294c81683a5b64025a0f00a002d008009f700a3c081260237ec0082082e53d0005d08024058cc8003c277b3000320800dd501124c800c370cb4001c039abc00c008001a50d9d94804218e9e80038080037322c078800a0817ba300023480062d9c18002c0800f4d003a90802406f38800840800059082f40808210cb0c001e69b8800002080020b0289cc8030080060d00cc148076080c9d9000e108186043224077009c0d4003a0907dad000030803208010b121ebb4800c15856400060819c39002378803c57a9900012618734000a08004550098e8801e206d8400568bd150004208001a5234574801e1388f000120815b570000f48018216d3c0012aca0a8001c0807f390002408060022f80002482ec18002c08992b30000e0801008039010012c0808a028374005408002b314622c805a,
  0x80003508003a90932a1002c0245d8003c126fd001180805fe7000720800608047050087e4806e5ef958001608100b1000654800253e4d8006a080100f1aa2c4806e08002e3055a388010080092b0f2088800e080217d01b1048004081942f000e7c805a08004cf054de080628814f4003a02b518040208030b900c6cc800e56f7c80004080a3e7000180801a081965500185c800c08009c7001fcc807c0800161035424801208019fd016bd88026080292100166c80a86a333c00f4704454037a08000bf07f5e08006d059ac0028082af9500062480380802479008954802808007c3004a64802c024a6c0054c7588c001e0800e59019cd8801208061c701a0a48004080038b20b224800eb68c00003689914c003a08c460006804e5f0002827960000560815ae100049c809608126190020a88034080085910a340801e08ddb150000548002080050b316880802808063170042f080e004aad00028,
  0x3fbc80036948a4c008408049e70009c480160801bc5101358803803fff801085c2e58002408003ad005e3081080853017000160811e08004d5003414800608004b1069468803c34de2000680801613043db080a00801b4702019082f006e9b0035250e3bc00020800293113768801c0d7190006604805400020804553002740804c080016f0fe088801407fa80001803d3d000100804ded021390809808000e501c300803a0800199080028101da25002606dcc0006a937f2c006c080738d00429c80300807dad0022ec80500800347019744804e0da078004008c2723000018802a0800d4f001fec801e69175800a803a608002011fb780090103a48007207e8e405f808002e31cfc1480b6b11348000609ae4c000a08076db002a78808408023c5007530804a082d32b000b748042024248003c0801867037dc08034056c280084088131f0000308018,
  0x6a868c008a0849385000088816c08084110011a0803297987c001c1fa43c00260319d8001e0808f830067548040186f6c002a091b78006208147bf00334482460804e9500e528841408040610257908078082a3bb0000808016080055d01a25c800e0845491000038801c1944000026042be4003a080ad5300234080a20833f6b0005dc808602dbf0001808029c3007cc0804c0e0568000808e4d800100882c750000d880b60800d8d004f9c804023d45c000808000f12a186480460c81300006043cbc003c0801543000e94807208ab431000048800c6e7510000608404d70000b480960801511026fe8806804700800fa0800443a0766481e608000a36ecaa880de06440403b45553fc001208007d30068a08038041e300004080af8b000c78802a0815b23001554801e0801f4b018a38800e084d6f300019c80600808c170002bc803a043c98000e119f0c002a,
  0x8000e902da1480bc030a64002808073ab00bed4800c08000fb18c32480020801a89000f7080640800c5b054f788044080307d05e4c080460800a671f4d8481b00805efd0214d480de0be30800e0080023b7e81b880042682f000800802531056950801602706c027c0e5a94003e08044f9024a90805a08005b321019c802a01ad08004c5948d00174080022344635880c00401b800120800e7d0123cc80620801f75003bc0801e03353c000c98f8dc0016080135d0018c080080800f1761c1f0808a1d97740024081a11d000f1c803c043ec401a405f39c028009e97c01863a89d80012464d54001e496d280024082fe0f000060805c080015b080029501c0490022080049dad564480a4076f6c0006406b50006408002ef22ba388044cfe8c0002808027b90029708080080745d0014f08028080010d0da520800e03d754001208001cd965de0804c109338003e,
  0xde7d4009007cf5c000608012bf18b160800e085ce1f000274803c4ad0c400ae080747b001190810013c2900024080072718fac8806c0800047080006b23f1f10302080101f00a694802808002690064d48060080021d08002dd00f45d00180a6e51100000c801a080481d00d7a8800a47ff1c004aa53df002e604e204000608000b508002e30543a900500800fb3001a688012080059f028e148004080637f0008dc800c09d059d00000c80740812ff50001cc8078522f74003c0e01dc0034080032903897c8038090eb400060800ce3025780801c08004ff05a28881320813faf0002f4802008005cf00292c80480800ffd000fec815a0c9960008c080014b0788c8813069be38001a0822f910008148034aee7b400122367d801d008009f57929c8811a8f9f9c01fc093fd8d00000c812e080003504c30080060800fa10318bc804608011d1067ea8801808012310438d880e0081ae6700114880d80801279182008800608000c50e4afc8064,
  0x2ededc0006d219a00028080378d0006908030274b30006608001af4a8ecc80fe0803275000f3880ae080508300f34c819e08007370da690806a0802eb70015e4802a08b0de500007881400800b11007be881a2080c54700480c818808e0a2b000014807c0522cc0018081594d000114807226af1800200348e8004670fe3c003c08009770bdd14804e08519a70000a88056081fae900025c801e080021d0496c0800c544b88003608008e1113f5c804c080e2af00012c80e61184d800de182a44003c0801df50dc73c8136080060700ae4880b0080148d1f78788034080121f14d1b0807803e5800044080004908001c904d8490010196c0800620800ffb008ef4803408010f104bbdc8218080038f08003c70078dd0370d1865c001e100000dc8b86080540cffd8003008438e30004f880d821c2e8000275344c0018080296f001024805a08004070cb7408024081f3810000c8801e02e70c00360546d00082,
  0x21be4004e021ee000580550500054080073716a0e881c80800955003d68809e0802fed00158c800603c9d00402080316d0056cc805ec6be50008c311498000602fcec00485d998c005a1d34f8000a062c1c008a08000490bd7e080180801a3f09f2d080540804297036d38805a08003a105624480484b5d0c003e08139130036c8801e080c9e3005c5c8094080254f023424802630b19800361efdf4005213c90800444e72400240083d95d0005c08246af648c05080204e400180800af307b95480120800a97276e108008083efc90001c0800a080184301f434805a08045f702bff8800220941400ea0802065001960801208034e1003104801c08001e761f044802c08000df01a6fc801c080222b00225c801208002390374108048963780000c024528003008019a9036f78801a08002870061ac80521f0ef0002a080397d006ec4803e080071f047a20805a,
  0x8068ff01aa00805409c7080020027fe800220800d0307a244807408048f7000a24807c080051101317c800e5e1038000a08058df0279e48062080035900aa00800a0809f6100056480321fde4800120800a4900435480ea087e5690000708006080af57002ca480e8023c9400140805675013ccc802a08002f50aef28800a0810421000abc80261b44c800220a62d0b00000c8014034ad400240800ce300904c801e0879085000028804607ec0c00540800a850c9b7c801a08586a30002808036080043f02e27c804208013df00479080de080b609001bd4869a0a092000141952780066080eec9005c9c807c03e13c00b653ad1800540800115044860801208009f70025c4800a08002397b4e48801e080784001e084d893000030808c23ecd800700800e1d007fc880680abfc9d000008802208002950064a4802411460c00060800fb3010650803c22d5980018080016f2cf1d8800c16afd0004a,
  0x104728007008001610b230882423d32bc0010080233502a6cc80240807087008b14800e08000e9080028d013721003c08045770003888016080bfdd00030c81b608673ab000150830808005cf0401c0800a08050a1001e9c80a457928c01360b068800ae0803847002b44801a4a5fb800a21effdc001208091f3002f00804203b97400040800a9f1a5c14800c080047f0156e4803e6c85a000240801a93023c788006043e5c0030080224b018bbc802e085d637000210800e0800b1103a48480420966a81000010804c0801813000e5880ce080027700b504802808003a12539ec8008080146b02b9f4809a081fd8700019882f40803d3f001080823c080089f0020a880703b99b80008080132d21da18802808554ef0000788008033088000608019a900138480120800e27009098806c08002b3187450801208014b734780480103995dc007e08024b500843080080234e000660a6e640130b47764034e0800097018858824c,
  0x2976402c42929e4023a0800dc90138d080d09f21f0001a0805617015b24800608017b915d330805208007cf00900c80067efa20002a577b3c00180802b6f0006fc80080e15a40010020a54000608007610face08030215040007a0803d7301342c80306b9d3400d2,
]

theorem S0 : RSFrame.seg 52999662000000 52999662997562 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410400010114500514510114110100414414014510104104010414114004410014514100514404500004514410404414010114114500014014414500104410414114110014014514510504504414114514104514004414514400514514114510505555400514551514554514554500155555554555555555555555555551551555555555555555555555555555555555555555555555555554555555555555555555555554555555555555515555555555555555555555555555555555555455555555555555555555555555555555555555555555554555555555555555551515555555555555555555455555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999661991808 0x0 D0 8004 = true := by decide +kernel

theorem F : RSFrame.finOK 52999662000000 52999663000000 52999662997562 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100410400010114500514510114110100414414014510104104010414114004410014514100514404500004514410404414010114114500014014414500104410414114110014014514510504504414114514104514004414514400514514114510505555400514551514554514554500155555554555555555555555555551551555555555555555555555555555555555555555555555555554555555555555555555555554555555555555515555555555555555555555555555555555555455555555555555555555555555555555555555555555554555555555555555551515555555555555555555455555555555555555555555555555555555555515555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999662 * 1000000 ≤ n → n < 52999663 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999662000000 52999661991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999662 <= b) (hhi : b < 52999663) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999662 52999663 RSData.cov b hb hlo hhi
