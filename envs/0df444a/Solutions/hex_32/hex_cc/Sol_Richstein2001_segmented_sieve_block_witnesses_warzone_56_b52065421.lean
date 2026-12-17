-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065421
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:06:21.931692+00:00
-- url     : https://prove2.me/submissions/e222a06e-59b1-46e3-9b43-1b7511673225

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065421. Every even n in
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
  0x8010bb042654801208351d9000060801208003010077c4800c080d9eb002f04808a080cde50002d0801410e89800580f5718000c2158e0003658125c001a08002a1006040804808acd0009608017e1003ae4802e080033b0d69c8800c080064702067080180ee260004a080146b005aac802808023f309666c802a084dcf9000078801204a5bc002c3fd394001c08000f101f194801e16a1480026404b6400240824d3f00039482c4080749b011a5c848a0acd5800f608090e900b07c80e60d4170001e0800f4d3d787c8018080014b02df948036155ac8001e082a3350001648064080229f0912b4806808030550052048046080016122ad48801403eb10001c080366b00061880080800641003358800a080a5d9001764800603e29800541dce20002c08b7db7000038801c08000650f40b080203e56d0002a0eda040064105da400429d4310004408000df080013d06b1091638,
  0x804e8b00330c803e0e33f0020208001cd08009350080f500c8080675b01d0d4807c0dd124001a084064f0000708006080491f00049c805492849c013205c968007208005c93db2a4804c08001a51391c4809ec82a60007e0802a2f016edc80e40800115014a2c80ac080013308002c500bdb5006c0931140030080046922868480300a7d22300000c8018594d74004408016ed005adc802a04b92002380962d001b80800c0700370080524705ec01680807ced0008f4827c0803e570065948014080cfa9000a4c8034080f99d0001a4803e034b280096094ed4001008009ad0329ac805a080297500c8e8803c3b5d700072081ad1700057c80620801343006428808ab84b04002a080004715e000807c2b6f68002c0821f710000708018080183b006880804c080005908000a313fd8900480800517005c58805008004bd035408808401fc300084019df800d808005cb01b7d8843203e2fc03d82968540010,
  0xeb92000360815529000b348006080044f030ac88054080585b000840810e080032b00dadc82cc7fac0c00c4080008b023b8c80560800dc923552880d2080008304711c81240806c9b01ee948008080019101a32480300815b330001e48024cb0c8400185963bc000c080358f00858480f01eb19401cc23b55400d44fd084000c0800425377dec804003f0b4001a0800647015800802e01bfe400120801a2f01128080960800265008a24802a0800943cf8a00803c08005db00cbe8805a08000e50c777c817682c5c800ea081a1e3000ff480d60800cb32635c8801a17c51c00cc2e798c02262559f000440801c13006e7880ca0804165000e34803809aebc004608006ad08e39880181b1ba80048150e580062177fac0052089970001205d6cc00ce0abb90006a03c9840012080028716a4a8806e080184d0b509c80a209bed2500000880d8081082f0003e880ee,
  0x8007eb1db4f0801c08055b1000618800208117ad000cdc80462c614800062f9124000c082a45100012c8072080019908d8a0820c0bae6801300803f79000dc880c0081a43d0004f88014172c00038a0804801002bfc802a0806b9f000ae8805808079c90138a8800c08116450042f080147cc078004c080012567b5d08066080083f03878480080801ad500764c804606ac6800ea8ee624004e04729800500803c0105a0c8800a0803b1b00056480a807488c000c352e24000c8eb93c001e47233800065dbb5c000208040800300828111000158816e08003b305d254844a03e0d800fc02c59000401c5c30002a15ef640078100001f25f8b4801219e9d800ae080549d002c7c8080080299b02ba84803a0807e9b0001f880142c2ab0007c062aa800080800bb93a8c9880160823327000204802a0805ea50082388008069b98001c080004908001df084e410030,
  0x80753d007e80802408001190148588096138dac000408292c0156080010708001d30215e900500a5a78001606deb400c80804a4101d7bc800c08015c50016ac80241f4474019e0801093278e60809008d4dcb00004081da01f55c02760404600166080139f002454803c080416b04815c805a0800fef0b2458803c0800655322170804808018d102c3a0800208010390899d480a601c6b0003206e53c004e043c90002e080100f1079c4800e081cabd00092880225564c4001e080469d036c78804801bc4800fe08216ef0004f4814a48a4f801540806e3b001e30802c87ad1800820842f01000084811608071d1000ed8805a08026c9080f8484b00800665002fe48004080031d005a0c8006521160004e080d8fb000504808669554800100441a80006080032900699c808608000ef011000800608014b103b0bc8046080160f001a88801e08e4ba5000054805a081411f0037988018098f3eb000018802c,
  0x1aafe8000a0b973c0026080088301a878818c080179506dbb080c008015912447308012bd1cfc001e0b855000280809185000540807e080626500d254806e08039b3001b98806a0800371004c2c8018080059901e1bc80260ba2080010080098900a218800607f074004e2b5e7000805f3cf000041668d800269bda4c001611ccd0007e080186700102c8014136ab4005e0ce5b00090084bf53000030805008006c506cb50809c080d7270001888046080bcd5000c2481260827e990002a0803c08a61f900004882d62964fc04d40446c40014081cc810001048066080b26d0079608046080676f01308c8012081ccdb0000f080320808483001acc801208000c1080016f18bb8900540801709002b008006087435d00007c802408039a7007ff4804e080303702081080c4239ce8006808105d9000bf8801c08001f75638808002080159b0e98b4804208089c3001178801ec2a0f40010db44f4000e,
  0x8000c10800373057cd9004491d3b00018080614b0088a0800c20df3800ea08aa6dd000044804002dcb4001202d69000140803299012188801c080077900fdb0808408098dd000528806c0803ae1002bb0809c080007104d268803c0801d530aeae08008030530017a5f79f4007c0800a7b005664807208000d3598200803e0971cdf00001480343741cc000244a758000a25932c000608005ad004c68802a3a815c00b008024a100c20c83545a19dc019008069f700f83480180806a8d0093fc804a938d28002a2200c400340801c2b0200348012080b52d000d98802c080c0bb00128080769d0c14003e08053ef0150f8807608002dd0154d4800808009a302c2cc8034100004f8d5c9480140c2dfeb00000480281b081c00420c403800202000005dac398803446b750008408002390084788132d6f4ac04b29a0e40011408024430009e880480840080076288f24001a,
  0x8024d9002aa880c2c2fb4c02ec0801c8d00195c80a205e008015c0800e3b0f3bd0803808003050143608046032f3400ae4997280056b5fc9400d23b91580142080003b100af4805a0800a6f004650808c5211380016080930b000774801408043f900d90c805a0821f000d21e331c00420804903000cb880ca08012792112cc80140812efb0002e4801808010c100bcec80040801fb5020c348002080451100401080a202c05c00ee0803fdd00591083d20800371671fac80920800bb7652ad880825f4b1c001e1000011896b0880ce4308140022080009701e5e880447b84e000c608001cf05d67481f60800a1f004188809801c65800180809c010005f8802a1bebe40030019a6c000408007eb006a748008083816b00008c801c7a442c0014b0fefc000408003f503327c807a777ce0004e59344c0156080a5a7006f3884840800043cfd230803003ebb0000c,
  0x8010af00cf78801e8f4ec4012608006cd00ae30800808001df02d32080042074080080448b98002a12593c0022080003b03f600c03804fd900042251d7c008a0209380294086e0fb00013080700801dd7000e108338ad7f8000280808f650054f08050885010004c080063d006a6880020a151c0058abadc4004e320bc80060080bfb9000c48831e080cd630008f4803c923a3c002408006232c9db4801a03f2f80030040978002401cf10001e0811557001b74802208459d3000450806008018d70172b08174080229f050e3880207fb478000c0802fcf00b210801e0802ec3051df4807c08137c500039c823c080078d1c339c81a20413a00006080a175000894800e133da8000a0835b370007ec802c7119dc00420803ffd007b08805a10885c0040123e9400080814c9b000334801683adf8000c3780000050081058f0003a0813c,
  0x37d78c00300800bcbaaeeec801808181810007ac803c082946d0000bc801208083e9005410801c080068301c2488014080010f19f3d0806a5ea3040036080004f4f14f0803808003c701666081121aa5ac0002399248007c0802f4500ae00816e080d01f000b7c80e008083a7000b44818006607c020a0800e1d02fcb08334084456f000168805408076850009c0801818a7d000c20801867006ebc801c101b5c000c1d295c0024081dd610002ac800e08020e714558880b20801d950eed04809e192ae80060081b0770000f8803a38f66400320801d4b012ce08010100001f0892808042cfb4cc003008037d5000804803c08125ad001cbc80120800b1b015900805c080004308000b507c91901d848724800121d3bbc00440801c4b00e9d4804e1412f00022096f2401a0080741b0002d482da0800aed01a2088014684f100022024e04003c080556f01f9ec803c144144003e1df4400004,
  0x3244980048080025f006618801a060c44004208002f5017ae080d03cc840000c09219090000188050080b6b1003f8880120800d03045a6480120bdc40007c0adce8006008002e7015e28802608019b50027f4805e08000c51a1000821c080ff6500010881521d1d3400d2889280001c080267b01654884aa080570701aa9c801225f35000181715a000500819895000b008010080002518a920804a15d834001828669c0070080002f0f5c94802c0808ba3007bc48024080378d03406c802a080457d00045880120b74e4001e52104800540deac0002803513000442b1d68000608004fdb45a44801617a5700030096d50004208002ab34babc80aa08026c303d37882b0080457f0028f8807a23c41c0574080009d04bce480782dd9bc001e0800089080014b084211005016f030005e188cac005a08019510472808042080772100120c803e080078d73a0808012,
  0x800469004e84821008001370361ec802a0800fa70b9cd08026023644000408001b10796d48026080010f4e953080347ae8180026135ed4000479e53400b0037bf4001208002c5019630805201f3ec004e080226700147080180803209000e40803e07f46c001e8e0da80030080480b001ee8828c08004435bb4b080c6bccebc003208000a71c9fa08082b8a7fc00b6083e3f3000070807e080004f080022d06ee9d003a2c6940004a0826fd10004fc802a7673780036a77874005a37c31800d809fc46f000008809c0e26d0011a087aac01021e20a800940800f1700141080c008103450002d0801e289e0c0026076b68000c473bf000402030100030084d2a3000030800c13fed8001244646c048e04f438000c080013323aa008082080016700d67480261279f0015408026290cb538815e064e14004608005cb00eac0800c,
  0x8006ad0021848170080177702483c821401ffa4027e2103880006081a4e30002548030080014b1591c48042974678000620c4dc001c08002dd047ae48060031f8c000c08002bd070b0c8018080366b003dd4803c080026b2674bc80300d2abc03020801edd001060802e080085900447c800609760e3000018801803d4e800721a4e1c0038080010708002ef03274d0046080065b00a368813808028d50407b880140800a7f0019f080040802f75000888809ec8fbe400600803c1701bd54808808003f519bf9c81440859749000054800608000490800455041929022ab0b7cc0196080015b6732a8801408008530159808060477ac000160598140002a29ad000040ad4d800980601a800b2027a2c0014080132d1a78d4835e073b90006608004190075b481500800119063d8c800edb5c08001e0db814004e08034bb000eb08012082c96300078480100801c99001bcc8056ad0fc0029e,
  0x822b1f00013c80040848a1f00009c801e0801ad50036a8801808010e713de98800608001af08003730094ed0060080006b03360c803004e95400206bee34002208003a104eee8802a080149f0e1a8c80d2098d0000320802e0700071c802208998800360ceea4007a0800a9300494880220806a69000c3c80620806317004fd080d80807b350002c0807e0a79d4001e054b98003c2db1b0005e080601100231c81b21000011d81f9080700279f0008a08c5bc050c0800281261ab480d056991c015001b36c003e0967ec70000288036080247d03287c806a085d8c3000168800808022f7001198800c0800923011bc0803a0891bbf0000e480380da65c002e5541000078080cce90031b080140639e80018080010d01757880180f4fe8000a033d8c008c08000df0316fc801e0809e2700682080220801d41000d8c80440805d1300367480b8357e64006202366001e00800713002ba080b2,
  0xb1754000422cf65c001e08ce00005e022824007408015c5004d8c817808042dd0067bc8032080044300564880580818235000108820004b44802c20804135014dfc801e45c6a8002a0801b3b01e594801a0c1c30002ab22604005a08103e10002a880161c925400240800d8b00e43c806e4c7b2800fc082ddc3000640819008002f50587a08066aeccb4005010edb4004c08013930358ec80540801af300cda481920800209080051500e8b10038080097700d1608054080477d012a18800408000350e0370800e08129d3000464800c08046cf00a57c80101838dc00080803fad001574800a0f7ba800b60802add00404c801608005ad85b36080380800097aa12b080185a2900002e080088302562c809c04713c003804b79401ba08047a503391886f2119cd4003c05d8cc0054022e9400180b63cc004c0803bd102aa74800e05b660002408001d3008de8801e,
  0x80594b02397082780800f17043a608010169a4002a20806983000734805415cd24002801cf4400e008028df007c1c802e0259f8020a038d9c0026138b68002e0801ca3000954804a0807aed0008f88006080154900209c805e08015bb13665080aa080033d080034700ce25000a0800d130054a8805408002b30318c080660a4036d00000c801a100006145de40803c546118001208064db0002ec80186bb3c4004e08057a901614880041f1910001a15064400120805a11000608803608035c30011cc8184080864100189c832c080026b01532c8232080c685007a2882060820897000cac80124841f80052085db590000cc800c43f9d400120800b110073f880d8059688003c1151d0001e0800139079224806e47522800363cea5c000608034af00c6808006080158f000c04801e08091db0023a880180612b8001809ab880016080147500a1c4806e1f84f0016c080580f0003a8811c,
  0x8046c700d024802e0809a25006ea0800c0809faf003be8800c0800db70057f08116081b2c5001574801604eeb8001208004bd0a4d0c8030161fac00f22cf7500058080010708002590209410020082a3b5000380809c09db08006a7f5cfc000e08018850279588114093cbd90000108090149db00048080147502a580802871b83000120800d010d002c802c8d554c00f003da4404a425da8c001c17d87c005c08000df037ba480405e97c4009c0802cdb0390e480a41b677c00b208005271d37788116080109301465480401f0e9c003039378c001e08023330065d080300c0b7001220800dc7374bdc803001b96400243a022c00460294d8006e0805aef000b3c805a08006cd006b18801008001a308009eb00958900121c56cc002a1c19700122080085f004c5480cc14e994003a14cbe00024080648d00e208808c0805713001fc0806a06879c004e,
  0x7eb780076080023908c4548014080244d0419fc806608002958b811881a80800d03037878800208027c5000974803c08c052300001480700801de1004a34801e7fd8e0001407d3d800300805b490256e88070023ec8006608000e901cb6c801a0800b1b03ba38805299e67c001a0846ad10000e08022c105b40006080027730597080200be550035408001670543b880341ef54000141f5d5800c60800edb2aac1c800a080033703e0e8808402109000cc037bd800540807b4f000930811428add8005c2007b0008a080253d02b4a4814e081be990002a081403b6c2001029b0f8c00180881ac700001c80220e752800240801e1302c220800608056d5000bf480180217bc00360801d7100b9b88048266ad800080b2798005e0803be30337a4815e3bf3600538653730000607d0ac006834751c003cad042c009c038b2400b4,
  0x217d5800500800139222e388010120b2800380801d0914ba4880100a1928000e04d50400720bfcc8000c080085d008a7080ae0801c33010cc48094097a38f000024814003b2ac0058080006503663c81fe081a1d30005a085f00800029080055709c401002255e6fc000e08148df003820806a082e0c004407a524002a0804a4500043080061527dc002208004b10053a08024080004f4a6f288096080312702db048068309334000402f9ac000c08017950125ac800e080011b0247a0807e83011c001c31847400560317c00078080144504a270805808010910a1ee08038033b50002e0b741401260800c2500301881b20801f7b002fec818408001df0a14b4841a08000e5055848800cc2cbb0002008006c5008b7080720e8b4c000c08002ef2a72a4800a0800035050280804e0aae8f900000c8032025d80014ec619ec00020801d350069e08036080042500e0b48006,
  0x80263500bfdc801808000df0193bc80960800b151901a08078080007f03e1f080ae369d8c002a080032b07470080e408011a50012a8802a08059e9026c94803c2a16bc003008010a5001df48062480c88003c08906ef000050805808007d3012ba082c6080cfef000b24803c0800133080036d037a45002402c4dc000407aa9c0036080a7ab00d62080d20c2ff4002a080c5ef000138803604ce2400200ceaa4004808024bb0020cc801608001f722c80080120a27c6300000c81ac08000f10272cc80d2080083f9903e0831008000590cb040802c080006b0d8a888004083818b00042080301b6c000062550544000608a08950000d0800a0eab04004a298a78000c0804bcb0059b080c0080007f080027701cd51020a064c8401dadb75e8004611e0ec0006080341b0018908026082335f0012ec803a080017f01c2f0804e08005b302681480180b238c0030080071300486c802a662490009c1720080090,
  0x65e6dc007807da7400760837727000048804808003010d85e880cc419ac000360800ab500b634805a0748e0029c344c98040e2e41740024036424000a0869da900003080245fa7f8006e080a83b00332c80520801583008388801408025cf00278080a203185c002e2e4be0001809f9f0001e0771e4005a0800257008040806c10d1a800b40802975003a80805698543c002208053e9004110808c080019904a2a880c00ad3e2d00000883960b35840378259a2c0034083f7610000cc80020c1e50001e080224f000b5c800408084650010d480842e60bc001208007e1002700809c41cec8001e0491dc00061597800048024570001e080438b00b85c804819979400569513e8002a08078fb00f52c8046080015108004e102e5a90008040df8003c0800853007f3080be0807de9003f0c802c32af7c00465e0b30005a,
  0xec6780024080032b00c1608066080011b080033704b1f5001608296c30000d88020020798004e2e308400840b9f1c7000004804608d0ffd0000188042080f257005eec806608139d5000c488002081683b001d2c80960808d7900122880b209795c035c0861c2d000034802e08052090006008420080a0b7005340802c084e080010080bc230001c88050082a79d0000e8806002c3f8000a0a27ec006c06e2ec001a0834f130002d8804c080066521db30800808000b50620e080b4080015d041698806408001c1014430800c057738002c0800191009680804cb02548002008f858004208002f903de34800408013c304658481ca08002230b6fa880c0080092b1c3e08817408390d3000220804c080012505c508802004f6a80016075bc4009c0805aa900146480181c6fd400680805efd0003a480100801c8d001614800808023b1072f5c801c05b5cc00120f78d8000e08002ab017b04804602efb000b6,
  0x1799c000103308a000c0162f60004a25b784016e02cbf000940fef58000e083c8510001ac800602ba6000be0f7b3c007820271c000c08009c70048e48032080267b0bb05880587555380018245e080002080010129b72c80243c457400ae898270001c080e9e7000108807e08006f72f64cc8032080065b01cc48801612f69c01a40800b9b0a3f5c80480e5794006c0800f0b13a2a4801208014e30013f8800209c8a8500001480dc080051b004d1c803608004e100471081a41474c8029a080293f08828483b008025b101067c8040080b46b000a74800608003b303280880320e44340028085326700014480680800f4f3016c480040e0fdc000214c06800a859e4780042080fe6900256480700802e9304fca480020800f4339730080340804b13000918800e080024102f0a480242dc3a4000a027360001a0800167047e64804008008ef0041c48062,
  0xd84f6c004e0800a6f0c56208036080619101933c803a0ae7800008342970002a0510bc000c02207c0024080022301c28c80c6080206901fd30807c2a50e800b0083069d0000e88016080062f02fc4c80ae045d50001415f8080006080089f9200cc80401b3204010808003f500e58c8056080a24700422087080838ed50001d0802808006b9433f80804a2c6a4c00900c3243d000004807e08060530004f08088079140002c12e128000a0d9c44000208031b10480d08064110d78000201e65c00060800e3b6d02e880163a5ffc000c0800239053934809608062090207a8806008032b7000cd88020c28be8003609bb34001e0801c9903f6208004081ab9d00013880fc0b11200194473368001808f5a8001e561844005e5175900014045c08013208019ed00262c807c080026b0e7684806207221803f4085dc6b0000608050,
  0x8032f3044a60806c0800c31006e28803c07d55000140815401002dc8804608000f123cd3c808a0800e2f0c0a98800e2ea32c0016080083f07d1c080180804e5f023310801e0820663000354807e080115f00a6f880187409e8000601ba5c009208020e3005c088082080436900120c837208011c50b535080c8036280001c15835800540801b4f190020810408055b70004a88040080032b0059b880540800d3d003030801438d668000c08000a713a2108010080d3210071708062084db51000034831016923c00b6183dc001180800e350682b080120800509031e9c80086f5d740012084c68b000038800c0272e0008408038c50054f8803a0802c9f004e84803c215304003202ec4800460802abb000b04800868d1cc000602cde000100800c25003c0080c8718bd0019c0c7cc803fc04bcc00042080246b0662048050080f8d1001fc4802e087c2a30000c0803c080016707a2f88026,
  0x806df7000c94802a0804dfb0113d880100238c8004a0801ec100376c805a0804bb30024d0803088bc10001c080010d00db18801a03b79400d00801a93001e84803c01a82c02040800049060174819a080092bc0d250800c097a18007c3d8c00003608004cf007c5c801e080045d34b2b8800208032ed007cc4807236521000a008c38fb00003080e6394c0402080853bc00440800dc91877ec807689d1e0006c828b5800f294127c005a0800f0d001270801808013d523c14080780800c2f006710806a08141d30001a4807a0805a010076a880c0080141b3a7a6880460e58fc005a6370c8004e09f804008408007c302b98c803613630802780808951000ed8835a7729c40016080051700e08880b60800059091edc804c080ec21000fe480208682ec004e0800de50219e880466e0fc40018831e940062d35068000a0833bdd0005dc802603fb180004,
  0x8003d105a25880440804789002b90800a080c5db00024c801a0801b2f001b28803a0800e5d5ce8cc800c0d26fc0014080025900757c803a0806fcb000600800c18eb08005a089e44007e453558004808002e308377880740853e57000040802e06f9cc01d4080118302c2ec829615c950005405a51800100987d950000188018080046302c568800c0d2780006eae8a9400b8725d8404c40875bc0022080647500b3e8800e61fbec000a080623b01e5e8801e20afb4003e08031c700ad80803008055e7031d60802808007557980f0800262e87400241390fc003c0867f3f00008c803608de77f000020800414ffe8002008002c555b0b88030080b1dd000568807c020400011412a12802b808009a9005f88800e0c82723000004803c0833c4700019c805408002a1529c64804c06e2a400020802bf9026b10801249c72c00a20803e65000668801630ff540008,
  0x36688000243d88180016ab0234000c0f978c003e0808329000328803c0a6a0000d00215a0002a08168f1000f0c8018080b4bf00044480560801d23197410802801db20018ca5b1a805e804354801320801e8f01167c80660b1738006cafcf50001a096e3c001e692c80001208060cd00769c80a6094230700003080381aeca000100807b3b00bb80809817b7f00006080550d00bbb480540803599000634801008041b7008b8c8068030e3c000a0800805b702588020080024b7c86c88036083c2ef00005c802805574c000e01df8000303a2fa000540800d3f012c88805a080187701259c801c8d2a6c001208039ef000ac881040f3ca0007257482c0030babd1c036608000f19cbf9082c4080321d006388801e08007bb134bc480ea0801345008b48822208089ff001b94807c0a7ba400120c1b78001e05970c0012,
  0x80061f00ab6c803e044458004e08510eb00004c802203409800e408007739349508158080653f009a40834e08003fd10d95c82aa08020ab0062d0807e996084000e080031302caf8801cbda380002a081654300033c80140806c2b000f1c802a78df30006c08001514a60a8803c0806305005360802a01ddd401207f9fb400fa0a4a78003c080019102e6e0802a0801a050ad45480300807a5f0002dc80120802803001608800202fb24006048b06c0004084b1eb0000fc80264756d00004046ab8001e02beb400620a0595100000880c4080a55b00042080de03e3dc03c808054c5005b4c822c0801aab002fdc80c608003a94125f0806c072ee8000e08043e7000cf4804e0f1b2000c64d24d400305be844004c08025270a8fe480388b02a4000a080aee5001d888048080bd1700a6c8808a080013d015054802608086e90072e8800a96a3ec003e027308000c,
  0x324c800700800e950423d880360801df50009e48044020bdc003c08001cd0113848010084672f0001bc80420b62980006080006d03366c803229ef78001205c464006a01b8700006080cd8100111c802a08005bf008cd0806c0804c7f000528802a0e00f4000805eaec005a080ba29005e6080be080020b24b5448096392cb80008136048005408006bb0091c0801008d120003c38bcf8000c0800977529ef08036080aac50052ec8068080e3c000605de6800542343a0001008008e911fb8080120802501000fe480202ca62c007819dd7402f80800c9d01041c8114080467b00189c826a1e684000cc0244f800f8080576d01d218804e08003f10faed4802e13494000184024b00014081437d0002988084025120001e08001fd0800223097edd002a08ad6ff000070803a080030100a794806e08004494d7380803607d2b4002848a7640018,
  0x3eb1c4015808285bf0005848090c8a004002e080259d0200888056080735700cddc800408055ed000b4c80900805aef0289bc803c080036d007284804a08002590087f880a00800f4f012a088240080276b020b38805a08021dd01254c800208d7f0b000050803c5ca32800340873f000780809d610002a080422593440018081fe8b0005ac80500810bbb00022480de024b9001f00800233014910829c0800a630022a880240856e330002b0807e0880cc005802eb2401e20800a21af2080800c13d7e8001e080ae4d003f7c80160e310000140800ae70042f8806c0800e3b029c00801e08001991603f480424af84000540d77b8010613f79400060800db7005280801e080510b001194804e0256f800142c93800040080073700ab00801e080215f03840c80600801aa715beec800c03933c00320656a801f86b2148027408172390021f082e408032cf0048688042161aec010e,
  0x813919000218801040ef48003e08070f9007c0c804e08e94000346e35c8006e088778700001c803006ef14000cb5a354001c080006708002c5038c350002080109108c948803008017330156f880220a874401ca082f27300031081aaa9d30c00ea0800053346ad8800c080a42300413080300fa6d000120384dc001e33e0f0001c031e78002a092e1400f20809d010006a084cc0a1478000e080c0ef0012f4802e08189bf0011d0800c080048bd182a8801e037314002608002bd00f410801c8d3b5800540805281017a908024080003d08001391b5da9000c080079f1cfc5080140800611004cb880120801c8100086c8036082739d0000888052cc54cc003c6c894c001211086800260bcb4c04260804423000da0800c0ba0e8002e3050ac000c032d5400205fc18c005e0805471000cd880922c74f400a630a728008c08021f100a0f081ae,
  0x1844e8001808000bf029b68801e08002810c5124813841472c013a0800c118f8f78803602dfbc013605925001e20992d9f00001480c00809b6f002a8c8058186a1400e60800481080049d0039d100160805461000fe4801a28dcb000960d07cc0064db6abc007a08004a901ec08800a0800287007cec804e080002b0800313101899004a02db24011e0357d802462aa8b4003208039eb007468803a0802ac5000a2c80506242fc0006080067f0442b8808808415cf000078800c0807beb003a5080265fa0640082028aa0003e6ba974000c08c007900001c80a62835c0004a080602f000cd484fc080006b8f003480303f6534001842d5b400084d1fd40034080015d00e37c8066080022d006660803853525003d608001b7080034701658500240aaed4005c32ff14000c080035500ce748060080051502347c8046080018508001bb00a021000c0806d5d0008e8805a080073707ecfc800e,
  0x483a4000a0f35100008bb9720001208013c3008d3480ea080a6b5000518804c08046270136b0803808001eb01fbe080f6080ac7f00026c803c080b49d002e7c81fe080013303e6c083cc080349d0009f881fe05f8cc01ea07240800b0c28a6800060800bb943864c801c08003cb00750c801a02fc000042080564d000fbc80100832459000834801eaddea0005c0800cf7002de8803a06d95c0014080004908000650812cd003a065da80006080031d01fa1c801418bb24005e3b5788001e0800101195bac807804371c00ba680748015e080214900923c83840cf7e4000a6e8ad0005a02433c0036081205b0026d08032080078d03996480480355ac000401a4e400f00802029000aec800e75ae580078058b0800ca01a7fc01560238680060080074b007068802c0801aff051c5080d80816505000260809cd2dbe800220800b1b12930c8006,
  0x8000a7607988806608df49f0000348060080314b045c7c8198084f2730000f480060802f57001a3080040817ab90000a8802008033790309f8801c0800c1119671080060801d4b08e3ec805a080023bca3e90804a1bd7b400340801fe113b12c806c080287500228c803e08004bdc37a80803a080260f01326c802a0820b5d000618804a0480dc00220804f6d00bb20806001a6a000440235d8003c0823ecf0003e0812408007c305194880b462667006c00a317001b008005d19913b0801238ea94003e17299000040941a01000018810a080b0b1002d34800a080074f003cc0800ea3432c00062c99180006032bf400705d6b94000808004491290bc80400800925003834800e024200002440d708000a080059500d6bc809e09b9f8000c08084cd015cd080300809e0b0009d080240242180016080204702dc6c8014080cdf100024480280800d3d18c8c4800801c18c00061267880012,
  0x820400024036398003a08015cd05c0f48048cda2a4004a0800665008c20809a08000710213fc801a080c401000bc8808e246c9c001221e74800020e9e1c0084081978300082c804215248800ac2f94f000261903940138048e2c02200804e95006c548380080f413000884803c0800529080058f0071d5003692033000180801a6b0d21c0800c03e1e8007c0850b6f000330804a187db40018127c64000a081108700013880f60800b7b06ddc48042080005908000c5048e5900260ba1f87000004807608007cf089df0804839e76000660803b4500131480240dd07c002023e57c00280801dc502a0fc801e080b76d0057c08062080103906034c8052080a5dd0001f880066860c4004a24440800060b1f64000a08e013100001884a00805e2100072882620804f070010bc8074139b14000a0f0108002c024ec0002a05a5fc0060080013d018074802a,
  0x82dbcb000150802a08002a1058e6c800e1da86000220801f01044bbc8252080577700b80880560807991005d14803c080378d05bba4807008001a500e5ec8032080033b0f3890800c28c5880048080202d1390d8809c0dccd00018423e8000123908cc0066d4b5d000760806f9b00ba6c805c1bbecc00a608060110010e08396026ae401ec08005d5028c4480307ca2d4000e0801d7d0014e0804801f2b00024082cb7f00057880484dd368006c0802b99015860800c0815c19000838811804c1880030080c5a1000ac880da08072f5000664800a0f47d000145577b80054080348b0104608076089a70f00003c803217485000580803095000ae0822a0802fdb002c3c801008034af002ff4800208005810195c88012080760f00cd04801027677400920802c410062c083e208003a909858c81280800119080042500f8d5005808010a5002f0480aa0289b8007c645330001a0c699e1000004801e,
  0x3bb100001808f510003ca707b80010903b8800d408002a1355b1080301a6bf000044a7768003ec7c1b4003008624c00d250e4a803480800959005af882b208001370436b48196198ee8000208034f1003e6c80720803bf502f360800408001df00ec88804a27c3a4004608418370001f8806225bc8c00520801ddb00b5b080a80801fbb00ce408072080275304f9748006849810003c081e60d0000788018020cb80038080025918bfc88012930514000403b3f4002a08007bb014778800e585cd401b0080035b0251d480d608011f50587d0806e156b14007c08015c1000b1c837e080019907f5c0814a0805c6f01ddfc82220825bf50002b88024080315d02cfa0804a08001d3080025100ce45001e0802beb0006108016080500300371480620800757001e2080284a613000321d34ac00420803853012718801c08000d3080014b07f3b100f808000fb014f00801e29881c003a,
  0x8001cf08007cf008ce903020800e2100286c804c08670c300002480ae082d937000060838001a5a000ca6a755c000209a0280030027268000a08000472051ac800e4519a800dc0802263090fc080420ad6c400120800b5d00253880060817eb500026480506a7e9c005811d84c000208012730058b8801008d379500007880080b56280004080003b452280802a06b24400140281e400120800641008ea0801208001af010b1c80cc0801ca30b2edc802808068bd001d64802c080050300c2bc8070054f9c01da080041905b488800e0805999000e8487fe08019310040d080362524cc002e0804fb70005e88012076734000c097a4c0096080004708000a72fcee100301391400026059a74001c080591700044480180800761021e4c800208145ed001b38802e080033b008c64802a08011690218888008088399f000028803c53de5000480791c0000c1318d800181b5348003c,
  0x80115f0055dc802208010212c0b68801a0ac1d40072080edbb00155082c2080026503fcb480e0080170f00979c81da083e3d10005388360028e68001608fd4ff000054801808008a5003564801808003470b4c3c802a054b88003224c2bc0076080b9a100022880d202130c00500463e40010080063d0568a4800e040e580052080025103af2c801808022a3003054800e08016ed004b688012080b4f70001f4800403f2c400300800ce56eef1480de0800f25136ef08342080031d015b04800608190250001208024080161300151880020808f9f0003f4803040fde4003608019791d5e0880b80804a8900031880d42c8fd00138c5e880009608007d3029d4481f604eaf80012080819d012f3c800823f294009608003a900804880e80b4048002608020b900637480be01bd50005436ef8800240802c17000780800808001df0800397021cb1003c06acd8001e0801a3500e8b4802e080142f002a6080e4,
  0x80b0cb0035c48144080078b1756a482e208002d701597880021c45c400300800407377d8c802a080205f000710802a08014e3020204801e289d6000be0834b55000144800808000bf09895c807e081bd250006c8800404947000565e547c000c080298700152c80b804b9e4006c1dc7e400c60802eb1000bb8803ea4597c01e608036350042b0802a23846c0004080010f013884800e08062410006e8800608006cd0048048078040414004c03528c003c080ac0900099c804e08008712e47f082300800a7b002ed082260800eb10023ac8302088e77100002080060cbab4700000480a00476c4006c362c64004e08024bb08fca080180800a75075c908042022ac4002cb0cd7400102ecee400360817d0d0000a88038086381b000118802803130800120817edb0000cc804a0784d00030882f7000540807ded0116a8804613d73c0012728808003c8be36000da,
  0x8000fb08004250280f5003c54698c00460800fe90146d0800608005f31e3da4801408004eb01d3e48012080b21300036880360800d0300c994807608005cf1a7a208054096d9c5000018807e52cac4003e08849d30000408006080685900070480180801de101ea1c800a080f689000570800208023950006948064d336bc000e0805723023498802268b704006c71b0ec000c080015b0f984c800c08054c500096c8006043170006c08003cb080060d004e19004a02a664016608003a107a8c881800800551016368806c080f21b00222081ce0801763000c24838a06d470006c0275e8019208037ab0007bc802c080165507243c800a080125f428b9880141c34600054c6c4a80028080144d053b9880020824bf50001cc803c0802cad0199248078080014b01ce94800c0801c73006fbc802a2013b0003c0b59d80040081313b0011b8800208047dd00f884808e08006f15fc3b8805c080227503a1c0801e080085d00985c803a08002f9019a10816e,
  0x80010728a3888186081e4eb000204803c08000ef0a6cbc81a4083cebd00033c802008019810ee2ac80580872f770000e4806c458ae4002008000df08001510807ad005a0810321003e00803a080166d000b0482ee03d9500020db0770002408787970000588072080024102e5ec803008004cf1c91d4801e0800cbb0034588022080061700321c801a0838ec700005080301450100004080a7e3001f3880e6080910300faac801202be0800e4395c90000c0800133096ed88054074e1000061a77b400120800061080019112f9210018116e9000700800a93bc11b0813a08017e900250482347ba664009408198d30001a4800e0810bbf001570800a4e7f2c000e14ad40002a08002a5007a448016056ac0003e08700e5000034803a043bf0001a0800fb5097e7c80246997e4001006f84c0036062a780042080116910dc7c804a082d1f70003b083101a50b005241406f8001002e068004a,
  0xbd0a1500000480343e9f94005a080028d00e9d08024087a2a9000078803e081bab100146c8012080e37d00714880400803f670323b880120483fc002017bb940006261628000406f51000440a0a2f3000008801c08001b1080039700c7b100c60800ddb0241d481b20800d1f0055c085ee039314001c0806a870003cc806608001c1026160802a084c91300018c8008080c71b0010cc801e08454d5000140801c0801a4d019338800e080470500a3dc8058080af5d004bb4807208091510001c880381e0f2800220804ecd039ec48026559b08000c109540004008023ef008940809208781070001ac8004080524b0045b48002080044f00e650807008009f500bf1080de0801bd90b0fc4807e08003ad01993880180e05c8000e026cd40048046ec4002a0803235006fc8801c08041b70013b0803c080139d0988c8806c034d40015ed3d35c000a08bc83300003080242ac228006e0800ef9004784807c5948dc0126,
  0x1ceaa80012026b8400cc9a5c34022603ac20002a08010af03c8dc8018081171d0000fc800e08147910001c080480803e63001c3080040280f8002a14b6bc000e5d435800460d2f24013e0800377035970812e0b5474015048989c0054083c9730000d48012080233300aad8804605e9a4009c080ccd100042c801807ef84000c697b6c003269224800240800595004510803a080768b001164802c01a69c0028080b32d001c8c801208004190a9a108002080135d00f3a4802a0688e800a6080057700aa6480261a08000124080013d065dd8805413c41000c201d9a404b4b7a734041008e42c500001c800c0e0a1c00060537a00070080025908002a1012f01001a289a5c00160800115080018d118e61002008001af01a4e0802a08003cb03f40c801009315c000c88dc3400f2080033500743080400c56d000aa12ca340018,
  0xce36f40032080078d1ddbf0804e02491400180813e6d0004dc802408001cf02713c800a080032b004c68804a08000f1038fbc800a0800049072a208062085d6ef0000448030082c0890005b4801cdb0a5c004a080166f001d90802e0800a99121a3480f208007090068b080e80d2ba0024e25ad34043e6a7e28010608000b3080025f013f75000e01f120005a0235c40028080097700357c800e080025100f880804c14fad80018099c180020084418001c080118d00b34080c2080652f00e30c80a8080119b06325480ea08114350039888010080010107f4b8800e08001fd08005ab0080e5001e9b9020000a0801cb7019dc4809e043a900010080043f00d5308024080001728dbf8817c0607d0010c01d7a801320989ac00500802e8500070c805205db1000500800e4b007a30800a08002c5006e64808a080bd35001ed88038080025708005cb00db6900a009d595b00001881040802ba904a2f081987da100024c,
  0x800da34d8cf8813808001370753188074181250002a08001158a8eb4800a08000e90156a8800c080004fd31370800808006d3020120803a080019103912c8098c3aab400ee16b5a000665367cc002c0803e0504d05c801c080622100045c808a08001bb080085300b8b1000808048a1000ce0802a0818b650018c4806c080125300347c80240976e7300001c805a0217a8001802ec88007e3ba52c00e4036e7405aa197c700002022bac00a84de1b4000c0a091c000ab04090004e0800dcd019404803e080955d002998800a04bd740006080005302f9b880440800d3f01b7d08024080236b000958802208001f397305c800208000fb7a81e080b808018df01983080a4080741500074880901a86a801a20dac640066d8d36800600802519009108850408010c1026c7081982925c0002a1aec2c005c0809949001b2c800438a9fc00506063ac003cc4553c0040,
  0x5633ac00600b681400e63680a801a80803145000738800e0801f67002e0c822808238e1000064822004b864016e08013691f89c0806637770c00060668b80020086a42f0000c88052080127123fff48042080095f050100802c0800fb301fcd8800a180774003e0237b800360821ee1000664801e084167d0002f080840f43a80016080bd61001c44805c081fd4b0002b4808a065c5000300801ab105d6b080580430e0007808005572c4030800e0803c0d03ba1481d4080028d140bf4827a9aa118019e149ea401e27407e8000429ca30002c066338005213d2740062080122302171080427d16d4005e600d5000385133400042061ea400040937140026bdb6980046162e64008c248dd4002801ec84002017bf3c00361d77a80100082ef570001c881f203a62c0102080754d002ee0830c,
  0x8003297ccddc800674a81000c020e890017008049d3002b70803001de100006080043f007f64801c080091d90335480440229ac001e0801981020828803a564e1c00140809acf000e3c804608002a100e76080483a6bf000540d42c800060800151080023300e22d000e1424000024080004908005db0728090034605850001201a5a40030081cbcd00060c802a9f9c78008a06a71c00780800083080025f05154d00240a03f3f00000c801483fb04018608003f5003f8882560f5f4c0030080cff7000474801e08000e3080028d0bc43100f008007bb023eb083ae0804b3100978c80dea53858006c639360002008016e100796080600460a00004097e4b1000018804409b7b0000c0b1aeaf00000880123a324400244aecfc007e08004bd0051d0801e080711500a3548036137f3800ae08fac400b20290b8002a0804dd70385bc81220514900012080247d0008d48004,
  0x8031c7018d48804801e98800be054f24011001ef7c0076080067f002c10803e0800c07009c8c800a08017d50be980801a0812dcf0000d480720f7b580060cf3d78000405c0a000980c0910013205530c059808001850b727c800209f2d8001c080011b08002c5051961002a0801253003e4c804249d65800360479c400b00807a9b007fe480be08000b399e58080140801b47001478801c080009da1ad2080420c8d540038080001d08000475848b5001c083c2630000fc80680246d400340bae4c00084bb624019808098c9005794800408136db00014480260800c5b0021c8803a080075108253c80806cb7bc00246e6f6c002e080003d08000c718fe71004808013071db08080440625e80198034c4804e625fd0c00789d0cfc00521894380036183fcc009608002dd0d76d0804203b2bc001a0800af1002968801e080ba7d001cac800a080065b0036d88036,
  0x1e3368007608001f70158ac80185616cc007a08041ab002608803a12a1ac008a08000d308002690c50d1008c089cd800a8022e58005e0802063000ef4819a5c6a8800de0831fcd0004b481cc0214d40482088ad2b000020808402ac380016096d4f500000c800c0a6f5c006e0804ab10068c8804c62b560008a08008710063cc803608000ef0800907012421003808003b901a53080520801e7100bff48018058614005a080238f0020b8804408009770ef960802e4779cc003298dfe0000c03f548005a0805afb002bfc800a08003c70f3c0081ac080033d03b488810809a1a8019c5b506002a20805a7700a784811801fbcc0006080842300ada0800808034f100155080ac109ae800121a766c002022662400960da078012a0236940024b95f2c005c136e4c008e08002a110a2688002087315d0000448018c6955400ca4b40b00044,
  0x38b5c0008197314004e0800aed001c4080820811e9100027c80a42b4f8c000608009d90028d880400800b6f011fe8803e08147a10007cc8132084eea10002f8800408001850fb58080e4c6622800ec0800cf703fbe0801839f89002a02add3001500dbf1000d20800dc9011b84803002b4d4004208c03800d0080032b2266c8802a086746b0001bc80380801273004b64805a080b4b5000370801c080008304951880c00800175033e28808c08000b3080036d02a6210028080015b57d7d080300805dad0012f0809875e180003408c0a4b000018803e096454006407a6dc0018cb5d3400542c805c001241881801920804bdf00aecc80560806f80432109024026e06c168001a0de5bc00220802dc50006f0803008019a30b0190805c082461d000088803c080035f1126c080123ed73c003a080002f04d328806c089002500003080c008012df2458b0800c080089b3333188008,
  0x905158008a08008c3003bec80040759e400549efe5c000264096001360801697046f14800803327400421e2a20001e036b0c00780803e8105be0480f60817f83000118800c086c3430000b0806a0801e9501b4ec820c02ef3c01fe1b12b800340800ffb179d6080360801c9900150c8002036d30008e0a84d5500000c80804176ac00300809e2d000b5c80d20801565002b908016080102b016e5480c608006fb00efe8809208546cb00022480220e3910000223c65c00460800043040560807a080098f0028fc803408002ef05b17c802c080448f000e8c80880800a7526d24c8078080033507a304808a08008710c5088814c08000b50ce240804610ad6c013208001d3184890805c083bc17000158801037207800d225b72c02d205da7000ee60114c0038058cac000a080187f00105080264842bc00340800119529f8c8132080003508002e7096bb900140dd3b00052,
  0x809fb3000e28803211d814002a080112d001130807c080003d087c488050085c50f0000f880048bfc50001e080035f0a50fc802c0816789002fcc81a4080a98b0001dc8498080ecf500406c800ab618d0000e08076330020548076059178004ebc649c001806501c001203a908005a0801c27041244804e080150b051df88014080491f0007408028080004f080016f0471f1005a19e924002a4ef22800680add4ff000008828801adc8001c6edb10000c0800083a257a88012215afc002c0fb4c400420890343000028804008001afc20508800608051b9007b84801e080022301923080500800ef9011170803c080ddfb0002a8801c49b66001c2080066525215c8138d6a40c049e08077cf002310801a0802f4d00fa24808408032f300085c801c3d52dc002a340f08001808d0e91000018802c28f7e000220801093011f34805a080dccf0003d880503f6188002a079eac00c6,
  0x3c982400dc02729400e609954a5000020816208476f900007483540800059028144801e081da3b0000888028087d6e10000a8800e37c81c004608000711f21808036a73934008a080003d059100801e3e09040012b4dce0002005f9600168033b30006c1cadc8008e0800b6f050e7480aaa594e801ce4560740028081437d00135c801208018fd001158800e8a635c004208004a904053880460800683049ee4803c0dce9c002ac27fc00030053520003c08005fb0ddb08809601fcd4004e08000ad0515a082120beefcf000004833a0818dcf0004088036080063d2b341c800e0800f07088480802a080207d005a74808808000591aeb54802008000c502324c803401e9b4002409ee4400320313a8001c0563d000249597d8009008009fd5d51188054102d8000080c2830001e01fcac02f201b33000320760f40022,
  0x2c37580088081019f002b088050080427d0016b8802eb8fd040086081a4a70000b0812c081807300009881380920eb3000028800408006fb114a20809e024b3c003a08d6300054080eb9d00532880120825dc9000204807a080128f045e9080040358c8010e080075500ec4c80900800641003d5c8110080d0e700048480820800a3d0022f882c408016b52898c081a002b180000a080299b0419f48002c09568008208002a100c42c800e0800ddb0125f880600803d3300408880482c2b380046a3836c000c0565bc001403b0540040589d940074080a5c5001184800a0e085000aa06736400c40812d87001c5c802a49cf8000200806b870034c08024080094900cc88801e08000890800167031f9d000c0800577669b2c80e201bf60003c0808413002718800c08000b5080010f03ac51000c534b280050080116f147ce8807809ff591000008816608005170032dc801408000470b40dc816c0808be100aa34811c,
  0x800b47019c14802c06ddfc00120805aa900066880645de2b0009e01a49400ba0319a002760800c730229c4809c0800a6703774480462c5830003c080040f009d0880125058e4009c04a79c009c02d384000e089c6af00003880a008008db14bde8800e08030a3001c3c804c080b4c7001c14801201a250003c080030524a00880b6080026b009a6483e20800d3f002928800e030a040046721f20001a115bf4004008001f7015f2480020a7078014e548694004a0807a0f004a188042b79994018c0807f39016eac803c080315d0084d4804c08004a9050064802a36a1e801ac08072710003208028080a207000a50802aabf6b400300801271195294805a5829d800326872fc00e85fe98c0062080064106031081f204a77401cc0adab4003e080009708001bb04328900ac0800db703d020800808000c1143570802808004490ffb40801e080013396e7cc803e,
  0x80085925786881640802795008830802e0804e1d00465c828e0800823003a38803803dd1800600800cf70068d880d03e71f80098082296700011880526e35bc00249715a400145d5654005a080356f0042d0800603dccc004208000710ceae080ae5b4c8c0010086276d0001a4801e0800a811e313880e407266001b25ecf6400be080285b07ea8080140802beb013fb88118080056503967880780804e8b0297788056030eec002a187978016c091ce003f00801e4d0010808032154db4002a026888003001c3d80096049054000608013c3000e50800c0819cc30001b88046080ba610022ec808a082bfc10005e880140973700006b64124003608000c503d448803c031460002808017330039f080060800e5700123c804e2e97b800060801ad706fb7c80f6080394d0084f080bc0f05f8018608003ad0705dc806a080003d080082104e919019a33ac240028,
  0x1b1fc0008208006f1021bc480021307f8003c0814c81000ac0805232e56c00260804c8d0234d080106c18f0000c080d4c50009d880120802cdb001df4809c0f0b64000e64c720002408042f1011678802e0c0f6c009807ed7c0042080118d00254880f404a2200230080a0e5003b0081b07b11e001cc408a6800e0080b8af006f5880de081c0190000dc8004080bc33001d04803208014b70038208046080205f00957c80620e4eb000c606d2040186043648001c08051170006008018080e9d7000ab0801208000250cd71c804a080e2ab000818801c080166d013860802008005cb006fa0801c0800cbb01eb588002080219700389c800408007db060ce4803c08024f506ceac802a032730006643c20c00060806c5f00d7b880720803551000edc804e0815d490026e881ac08007cd005860818a08009f7243b4c804e08023830379b0813a1296ec0082082cc5700010880920801c810152fc808e,
  0xa1d60005050000028d05c2c1d4080002f11ef78817ebda59c021e08025310011e0800608004192ecd9c800a080346d03db00804214ef5c007e080004305b680803ec4c93400120819fd50000a080160800a85b13c2480385ba03c00520801b3b003a20801e080003b08000a3097a7d004a08045ef0007f080880807973001a4084dc01fc88000417fa0000180804b3b022710801a08355990000748078080788b0004ac800a0800779157ab880660800d8b5e47b4800e0804f6d007370807659f724003e243ef8005411f86000400ae5a0003c0801d7d08c268807405fcc0000c066ff8001e04a77c003606d300002e08004452b3fa48018080457f018f6c8152366770010c081751300025884260480cc001a9cf638002808000ad1d89f8800208bede9000014800c080042705f7dc8064080812f0003e4807408003d700410c817201d748011c0800305050200800a097aa1900000c8116,
  0x802bcd008620810808005fb022eb080c008000ad052cd0806c08006ad004238801602172c0006100002506cfc080301b8220003c08e445b00004880384ea3d8002ea39cec002a486198004e0211ec005408000df080010d01a64d00c20802029002b00814e01d09403e403c59400602249f4009e080198101e22081a208b704003008019fd050cac801a0804ee901188880280800773008928801a08003f5021214804e0803463003e4880880809c9d00d248815c08001eb0800373035a610020080068500236080280804c1b0037b0801a37b19400900830b8f0000a48006080115f386210803c08032290035988018b8b8380040080033d06892880560800bcf00e2e480780805789013304801201d828008403bc0003886ae750001e0803cbf0045cc800e080150b011a3880520801e2f16f91480680ff6440054137fbc00580efd6c00022280b80024080023316ec8080181e2fb00058,
  0x671214000808012710063a48012080728f0004d88016081c5c700015c805c0efb4c0100080001d0800029a59d45002c0800a570096bc80040383ac00369ade08000c04aac000740336f8000a02c574004a0802047010390802e7e264c0066042948012c53b59002d80801727004d8081b03ca8a001b6d0bfc401020809feb005a10801008353bf000090801e02562c00067f1e08002008020650028d880060c6fafb0000048034080215f10dde4805c080170f00198480120800e87006ce880162722ec007e2c12700018080060d0e4360801a0802e370346b48036d0bbc000580800427400fb08072070fec00560eee80012c08010f1000f28803408180950008408066587ea4018c08289270001a4826411d8dc00b00810b8b000c1480161aaf18004e08000c508002410dcc8d01103d63b4002a0803e05003ab880e40803c71027d30804808004a92735e08060,
  0x80043f0140e880920b8a96b000004800408018e504db2c802a14182800320e0c3c006cd37c8400300800af3006acc800a08013f9037ed8803208025f9005bf4800a21c870001408a638004821bc78003a08001c915bae4805c0cf4b4001e493670001203cba4001e084aea9000370800a08002e3006414803608009ad01a19080745b434802260800da353873482fa080004908008bf0347e90032043a3c0016083f7cf0000a881e00822069000be880600801349194cb8801e15129c004e085a44b00006080200806c9b0003208012080012525b9f4800629e930002401f7480084080010d080011901d4a1002a0800c5f03a87480120a2c2800c6080015dd3b9f480520a0c9800740806037002390807c16531802e4ba33b00042222c7c002208a4c230000d8806209b17c00c669f608003c08007cf61658083720837f250006a48058081977700024c800e08afd000ca,
  0xffcd00018a102400030082957b00016080580803071008610806e15b59400180817c8f0001dc80a80802683056c1480420800bb9006230801806fe200030080003508000ef0f85c1005208430c00060800ceb12e070803c4b352800500a5ac2700000881142e4030001ca52dd8007e092f52d00000c807496754c03ac08011d1001ee48030a80abc000808048a10029a4806c1e9cd400840800e5900c01c80a0086beaf00003c800c020b14009e080d7450042b8803408002d702c310800202e2c4003a08000a7080012542adb900b6064c4c002e0d9170007a08000e30b03cc802804a5d400140804c5500f79c8016080042706a9f88014065470003068d7f000160807ef700066c80d803b22c003e080044901685880883b0b0800ae05586c01320846e89000048802a02c9340002092f373000010806408005ab0149e882180aa1f804ba08000c501a37c8036,
  0xa3989c000e080b69f003eb0807e0894b3700005c800a01f140001a080191b0696f4801602b0e0001a0800239015814802806549c001a01d28800280800b7b0c37c8800e0833e9900057480f60698f001aa0834e5500053c816607e1b00072080046304b26480920549f800640808c6f0017a0801a5eba0400be4e0030011618187c00a8080042d0058ac82a006e1bc00f60801f9d0026188004784e00001a0803821079bdc8070080059f00d05c802a0800097156708802a0879b3d00005480ae0800607038ef8809808005a70e792880a008000531433b8804808024df000648802ac230dc0054080025700d1dc80745f0b6c0096723218002420deb0003c08c43800549b395001180800aa9a58c408054da047801040820cbd0004f080281cf1400048080015b19ce9081bc55702803840809e330024308176089a63d00001c80040d01640026,
  0x9ce84004e081f55f000118800a3c0fb40030077a0c002447ab7c00da08151e500099880760452f4000820dfec0010028f74000e080067f0024708016080004708001190fdc8d02de080002905bd9880ee10797c01ce01f35000a4024268004621d67401ec08006c59778a4808608001b70207e880e40809a2500035080c61b23bc005e08006850096488090118c98000c0800089080018d06e371004408027190153b8800c0811563000190802807b84000263b47fc000a3604e00032081b9b900031c804608021a10549f08038bfd680000a08319850001bc801a0529180046568c2c0054080402503d0448116080bd190009c8820e08003e50eb04484380800a815e22dc81e2023d9800300802e250245f880485710e80004406530000e2ff05c001e080cee3003b688028080061f060708800c1d3fd000183047a0000606d1dc0054,
  0x801e6d00f7b4808a0805147001b08805e38595c003c17a36c00440346040010333fcc000608001b7040e90806204cf3400240800593002f148096b25b08009a08027b300732c801e08095bd0038e8802a3ff5f4004e09b986b00001880f208003050491fc837608237ef00016880f0080244d0107e88054106c200012061884005003f13c004c764de400740804b1f00589c803a08011c502149880082649b8001e080132d0496248076080006b2f0bb0802a157944005a0807bf100b1a88008457fe8000a080ec7b000174800208001d312020080480800649054170830008008050104f082a0080023317c810837008002510082b080980818e0002e0486fc001e7b9738002a6c774c000c08001b10237248050025ba4001808058f100115c8034084945700003c8066085b1dd000108804208000c70800133022e6d003c08002b306ea848068a55b64000c40a2940030,
  0x5af7c00100800b5d00ed0c805608002e7a5c9e0800c623408003c4aa7f0000a03ffcc0012080089f002d788198054198038a0984fc01023331b000080800151073640803c089d0390000288036080e2d90006dc802e080048b1d3d008090591ea0002408003b3087348801402b930002a077b54004e0807ed3002a8080280298b000aa086a05b000064803408d3b4700005480120800097080070901bb7100020452ec000c054124013001c71c000ca7d474003215542800120800751be144c804208013df003b5080a80800ab5072fe0818c08042430018e881a808000bf08001a30f0799043402dd10000c0445e8003acd53cc003c09f715300000c811c097d14002e08015bb0d14188018080862f002f88803208007bb47efcc8006b181f8001612143400360800161080026b00c9c1004a08233ff00109480040801e8900171c801a080107b002090801808000a708000f1064f41005a,
  0x73aa04001608020ff061878800c08013d9135fc0802a08002a101d1cc8008479c84009c618cdc00de08005ad005fc8827008007db003328801c0801a11006d5081a40801acf005328802a0802ee704caac82fc1e7a540118080031d1722b48096080402b00a4a0800e036b9c004e0805323015d888082680b8c0020080214f013094803a18321000f80801393001d00800c0e8148007662aa4400de0800b2d009240814a388344004808001010800151047f65003e152360000a389a84001a0e0498004809ae88001c080121f013fb0806e080083f001e1480840800e4b0160dc827601bc40029e50973c017c20a3f4000c63ac3c0006873ae800040801337024960801808006fd1579b0802caa387800120800e09009d94807c0831b4005a08022750229c88042080026506651c8050080013900e27c803a0597f000540800277008fb880565dc4940078,
  0x80cf0b006b30804808079670004408016038ea4004a08004a9429f80802a0829d2300008c80d2080004725a96880300801a351d2d68800a0447cc002c0801fbb0073c4803a08005d11a65f880320800e9500ae74802894ea44002a0800355022d40812008000df08000ef07da0100202287c0003c0801b311de17880ac08000c50e4a5081c2082a7550001148036080151f000c0082ca080075500215480140805c5100057482f48a257c006408003b900b60480060956e800080800af100b21880ca0cd8b4001e0801f750022f8805002cfc8002408005cb2065c0800a08000d3221c94805a0802ea302eba88008064d0800600803f7d00bcf8801e4c75b4006a0808f45004b78800c080127100720080380800d0341db908126080145901adac80100801bd9000d748002035660005edbaee4008c18c59c00be0602d0000808246a70001c0806c080064d18d558805e0800ac102bcbc801408227b10000a4809c080028114fbf480e4,
  0x844ac00018080dea7001e7080fa7b821400020f164800220a2eac300000c80560802ae3001e6883780803db50346a8822e548c9c009a084eb2300013880321fd60c002e0800b5d029478801e080916100dd048104110e7c001608000653ff738805a16f884001e080170f02ac78809e641554001c080214100ca1480563270e8016801ce980010080020b0070f880961abe54007208003fd0150788008228a780012081a7f50010f480340801537000abc80207bf07c001e08006a3004b10812a08363c50000cc80a20800161080016706ac3902480bc8a8007e08914110000a4800a07a358006c0831e490000c0801e9c240c003008611990000b48032080f9a300334081fe3d151c00f008010a344175480b40806cb3001d7480a20825c63000088801602cc1c002c080302301b9c481c22fb870002a373c640052425c5800960244d400240801115004d64807a,
  0x8660c008e0228a80014080673f0003708048084bd31000220801008001f70e364080ae0800d6900252c801282f8c00002080046311d57480deb3de8000040802b130ab52881080800907006348817a0c939c004e080013937e31882040803d2100075080540bcda8008608d65c0030080073709356c80280802db50134ac802c18f0ac00420800c2f1137d080220806863001ecc801408000c1b596c48030080047f0052fc800ca3c90c00540801279001f3c803608002cf20c70880e2080a5e90032ac83ce02b498010c530ca0005a08c194b00003c8008082433700013c8024080dbcb000164800a08009f5089a00800805abf0001208001cf017d2c8004080b1b300015c801a0804d41001270801e0800bcb0074cc8030080236b002914802401f12400960803dbb05278080ba08000c1017e1c8034080269f002124804208000e902016080d408002ab006b088004712e90001a080bf390031c480e473a644005a,
  0x8008e902be5880480807705000c38801c9675300020080125f000e30801c0801c9902875880a408031c30141b0801062c550006e75400403902c0f1403360802149006f3880044bb460000c0e45e8003c187d1000020823371000074804608006a331d100801e08002cf080035901619501880c5b149000004807e36f1780180cdca48001c080008b065580808005ac8000300800a1f00da608028095734900003080360881f4000c080002f597d5c8068052d44001602b110002607f63c000a10b090002a2a3bf4008408046e500149480060c21180014028c60000401da7800c6080142f0034bc80180a42bf700000c8170080033711e9f483d208163c70001188012080086901c4d4804c2dd13401020809749001a58801202c0c4002a01f6e000a246847400c2080cdf70004e88010da73a8024202306c00520807d53015870800e,
  0x20072c005208000df06b0d080680802b6d00ebc0816608e28d9000054806c0800d4f0221dc803e76f76000100800125bc5e00821208007090044ec81f80801bd9108e14813208002ab0dd788816803c2c8008226013c003e08649800de607cac00165e2870001a07a51c001c0a5028f00000c805408036530098c480240800ef90083dc802a080177b0104a0801e0800bcf12f96c805a080161b04eb108008023ce0005ed8e70c00260812a4f002be8808e080cdc10002f480aa4d8a48038e8f930400620808f9f002968801201a45c00a208012370038e0805a636dac01ba0800371548298808a080919d00684c80840573240026110350005208004bd070df4802408007550026c4800e08004eb2114f8807090c94800600809a61000ca88062088ef7900005c808408036f7000424800a080042d05c238800e2df9d40036097240001008000a30370e0803605430c003e,
  0x8097b10004f080060803457002d1c801008012730078cc80cc03f05402ca080042501d68880ba08275b100075c810808009ef41a00c806c080337300297c802c09b5cc300001c8004080065304839c800214c0f800046686d000b0021110001e080023b1007848078522ed4000a0539d0002008332ad00007080060812e0b00059c803c4ad68c00480802a8b036394805408091c100085480a6126df800085640380052080179503834c801e19bb58016a33026c01dec9b23803b408000596b24a081761cd534001c02f364003244b3a8005a085e8f10001f4806c12196c006005f5340006142300001c094295700001880560b876c002223eed8000e0f7154003a036948000c34dc700008080013701eaa08040080236b04bae08032234cac00285297dc004e3003300062081a309000424801c0800c3100531c8050,
  0x8007570022448002080071f03913080220809e2700809480240800fa301e7a4804e08003b90113e880060804be50132e4802c08fca4002e0880f800180804783002358803008000e3080018507ee2900021d86cc000ca7acf4001c0800a99001764806e08013f9002948804e4710bc00180800c110260e4802e080074f00a32085000807a9f004f60843808001cd0d54d080360802b130b96ec80301e010c002e0800c0b05f5f8803e0800761004dbc803a080004308000c1160c69005a186504004a2906900042080041b030904802e025b3000123e898c006c6fd2cc000208002390b8490803c63c1e8000a5f370c0056068548004608001070678b4803603594000125b9b54001881831c007853928c0012080e1ef000b88807808002570c97c8801e021d5c000c01ed74001a080099b7e3a608028233f700014080ffd900255880820807183003bc480ae08006410072a8829c,
  0x443b4400a213cc080020080184d1f95388036081e76f0003dc800c0802d43078adc805e041ef800ae06a53c010e6f5970039e8461dc00be08038050128888008080051700a9a880d201e14c000662792800520801f9102a2c4804857fb64000c8c7804003258da58027408000bf28566080e44f33c8004e08002c5042a14800e043fa0001e084338b000434800a755070007408034c9000b38800408c020f00006080f2afbd6c0012080202900153880300800f6702d848800c79d6e0001c97bfa8003218723400d608207df0002e88026080086900916c8100080074b09177c82780801d2100169480460800137080017f00c21100a802310000020800de700afb480189b4dcc0012241858003003c2080066085c3400d20b16380436080014b019104800e08000490800281340011005e36f4ec002c08006110050d4805a0803857003cf8800a,
  0x800a631424108012080082907c98c80080809e95001d9c801e01d3800040080026541f400801402fb880078645568007c0219f0007208000653cdbb4801e70d670002aba2334004e02d2a0036e0803ee1008f0c802808002c508004c1009ead024e08844a30000288090080017b16590880b2cf56c4000808012cd03c76c816c7c416c01b6080025100b1c0800208018b303eb3c8004023c0400020800949003070803601f4cc003007f0240016081439f0025c8804a262da4002e0a36c80008302a38002e080bee50018e481eebb1900025008004d50092a0804208000df02522480505072740004080279d0191ac80500800b5d74e2a4802e0806857000ac8805c132e80005a08009fd00577c813c0705cc01760a401800b2254e8c00c2080d51f00638080641b9858004e504f5400740800f17196904800c0212b4008a0800295524d58808e,
  0x7ec2dc00140800c6100dda48054069e5c007e02a698001251aa44002a08003a100578080040804465000c488044086880f0001f0800a1f080c006e08000df5f80008076080116f038f0482826e3970014614a79c00645ce53c000604077001be04db34001808006a32d29e4803c080119b00142480241be75c0016080363702f298800208006070076048006042a18004602385c00180d028401400813bd100147480460801c4b0318c0805a84210c00420800cc7016968809e080105100845c807e3100f0002212f42c00f019c05c00e60924200420080cce9000a6080040308280066080016101b24c806208049e7008e28800a080b25b00204c803203a85000660804a23001acc801c080081565462480361e7ce00060082773f00006080d432ceb801080800679003d58809405e680000c0867439000048801e080597b0003b4801e,
  0x404c40000e0800283005ac4801c080c92f00030c8026080cc910030a080e8075b70000e0758ec0006184048004e475984002a08001d35e922880044ceab0001808006cd373f80817601a174005a6cad60020a104cec001c08006ad05d8c482f00425fc022c07128c000802eb7c00160800cb96f19e08018080021d13af70802408010030c4c98807a08115400962088f800660253c4000408043cf0005348002080a321000370804008000fb08003d102b6510042081c6ed00012c801e500370003c080004908003b90e28d90018080470f007fc880380802c77019d9880520af2b400120800d79006f9080f80831f7b00052080ae82f13c00645bc62c015c08094b5000a1480aa0803eff0167b0800c5d642800ac0330000008080016f00e930808e6837e4046e3e0ad80042937d34002429c99400622191580046045d2c000c,
  0x8009e3d8b330802a0eb90c00941777ec0032080008905a890804608001b7953f34800c0a05dab00000c802c01e77c00220861f5500003080120801e490013ec803008008a5005acc8002083fd370003e8809a52ac34002c080a83700208c809608007610dfc90801808000430800071098601417e080100f116b2c817001d84c006a08001c9080089f008f1100aeb98d640102080358d05faf0803e0800d79007dcc801c2800005483144c06e08054eb00c620818a0a7d1bd00000c82d608008e9103ce0800208017cb003d4c80300803607004b14809608004fd14d070800c5742b80010067008000c0818fad0003c0802c080aa470007d880300803aeb029818800c2caad0009001d2d00010cc8f10003208007b50eef0480820800527124ba8801a080011508003df01480d00b8087173b000054808a0e77b00048c3cf0000560803e57000ba48078080a5610036c480d6089b44d0000a880565cf4f4012470bd8c003818f47c000a,
  0xaffca8001c082b319000a808006081b4cd0018b4801a080040900f640803408000b5080026909388903540800af101e2708158080051160e9808070080006d10572080900e3e8000249a23d8024c5bc4a000ae673fbc0008080065b0c67dc801e080035f080058f00b1090096080399b001694804e080afcf0018d080240801709002fc8800a080f02b0030e48026080154925976880840887b5f00008083341020d800ba04d9f4003608003e50675d8802476a250003208005032310f480ea0806803004fb8801e768bfc0010080007f08000bf56133d000e1000011baab408076155814003202951000600800c070df9f080788567c00018d627f00096a8a51c0016080c23f000318817a15fbf402543675ec00460812e410003f080140ed3b8003c28d65000460809efb00c4ec80421060e00116080336b07163c80fc0a665402fe0801ac90f12c08020066e80001608000b3080010f15ad7d0062,
  0x80380b00ac44807ad8d5e80034080007f4b17408038080060d09c4f0800a08006d951183c80080824feb0010b4807016713c00b60801df9006b6081e0080010d57322080d00800f25107e8080c625d1fc002a403da0004808000e9022f50803c166ff8001a22b4e4001831e9f4007005088c005a0679200006040c2c00540b916c004e01fb9000de080033b080041b0118bd00321d50f0001e103e8c001e084a36f0000b880720800a9721ff9482d6a783d802265ab10c00960810583000db080380800c9d0413c0814a080023906cfd4802a0263980024031eb00034037fc8001e0801021000fb48026080994900092081da08083b100029c808208018ad0081488006080013915fd2c801808003a113cd64800c08a7309000054806808054490005a4802a08002e70a861080e8080051b74e7a080061a70b400240800e590433ec80146d4464002e080157f08a7c880c8,
  0x8000e3018db0801e080065385df3480c8641f840042080011b01090080fc877298004608556cf00009c80120801e25002148806892e9b800a008001f30800233009af9000608e630900003c801e08002a1567c0080361ca724003208004450a3c108010172d70007816d0a0001808034f102133080a402553803240800da300166083540800071080037704370900ea1bc2d400284cd3ac0006148b480030084517f0003a88038087b3110000f880360a82bc000c25b8e4000413ca4c0036080184305b8c0806608011a1007434801808036b90069548090a78fd40062080d88f002da080348578f8002008093010070e8811e020a6c001807041c0030039744002a08000ad080015b26c0b9004e08007130055bc80500a9d84001608644d1000210805ab18b140018080b303006d1480d4080062302199480229d3620000e03acac004026159401e891605403ac,
  0x3ff60001e1718dc002a0371d00018080033b080037101a6a100d20320f4000c08539410000b480080803eef0004ac80be1f7a1800d80800b2d00cd98806002bf98000cb1f690003c08f6f530000188006534054005a0801f850112688032311b84004c0d7b74000e0800cb30980c0800c77d968001c0800b3f01ce908018057540008a201cb4038608d54bb000020803a080127d0c7d1c802a080094d007fc8800655506c003802375c001c0f67a400300b0b44011c0728fc01c00392dc02120c21f80034080001308000ef25a701006c33ab78017403834000080825aa70003b080600f91d00010080275301ec9080740ee408003c0803437057c10800c087c9ab000058801c0809e0b001fe0803e0de5cc0012080002bca580081a40800f4f4328a883f00dd1680046080066500cdbc800208006bb0325788070082d4ff0001c8800c,
  0x800125686394801826c1fc000c080078d028974802a33850800505793080046056124005a080018d18061880420829c27000684802a0800199080061f00a8c1007a0806745002e64806008510010000f4808216cff80216080064120856c802a74c718001a080224f00a6cc801e08020ab001f1880640800517004bf080261f63ac002a0efab00186080f25f0009c480fa080002b080004f2746b1009e0a5cac003c2f160400dc0e3e7400840792fc00262bf6f00028080c8030007e0800e0801a690d10cc8030069884019e1d2408001c30b610001208000c708002810b087500bc2ef9840010366f0c0030019b0c001a080d469000220805ea520c40030080191b1811f480449c0e24003c08003cb66549480a60382c8004402dc70001c0801433002e688050080597b0002a884928802d4025208009d9009cb0801e0801a93008ef48010080007fbb6df4802a,
  0x3778c00cc0805b4b0208f481e0c7f334008e088ecf7000060803808001190b509080400800043043050803c08027c10840d8801a08006f100ccec8258080164f01c4448004080285b001ca4804e0215d000020802ed3006334802e082421d0000f0801808002411cb36080060800f170682a48014048814001208149b1000148802e080184d103c7480da104df8000a764c1c000616c3c8004a0805fa1005a9480842d44540112387cd801800800c41008628803c0801c550abba081860812c1d001e8482e20235500110027fd000100824d69000630801469bcd8001608034af0006cc8026080348b070070801ec4f30400286997440072080fd7b005ac0801a094394002835f61c0104080032b007afc800c08007550097f480180801ec702110c80640801d3f0008c480322df2c00168035410013e08010a5469c6481f6080153702c02882160806ae70092dc802008e27ef0000148004,
  0x803bcb0425a080060805d95000fb480b6033da80076084b32300003c80300803379067a1c80320802d9d0815a880548b6cf000102c7c30000cc851b80002080146b030de480160800ad900d008800e080118301cccc80b80ba27c000c0537cc0012080007108006ad02046100245d05b8007e031e9c002c08016bd0096d480520801a1700492080fc065ef80062092dc401562573480076254bbc04c4080783d000794803a080009d08000b3952dd1000e08018a70035b48034080080f74928c800608000110f7800800e1e94e40012055040007605fd0c00624d315000160816c2d001e3c80e608004c1b02b8880460803899004614820008003350c283c800a27d2a8001e080157f00c99c80260807d63011e90809052de70000a080a99300246c8030080d5230005048014088f98700004c8046080098909dd88809e080004f080023302c9fd000c0284fc002a019d000130084953b00006082c6,
  0x94830008008002dd8ac8f0802a05b8a4001e0807cdb008f008088c81db001028a27cc008608252e500016084ba13a1cc000204d60800409fdb18001a0800bdd03fbfc800639203800288e5a08001ec96ef4008a3b6ec8001a080079d0039a480960800a6f049bf8801208003e5013f7c806c0800ae50282bc8084021a6c007e08083d5000788807c080033501dc7080f803f5c00144285f8800ae08005fb00b17c800c08002e30a4ac4800a100003b6c3090800c0811933000be8801208063410025bc807202811000800803fdd002570800a0840f030000548048080024b20eadc80420808a19000f78818ec4bf8c057a162498006e221b04002a0e4008001e210b4400340829c5f0003cc801e21e928004408003ad021bc0805210af340036080022d3263d0802a0a0a6400da0800d4f001d48800c08163db000550806c080042d00f538804c,
  0x83acdb0000d8852e0800df3004e8480080800cc71d226482201e234c00320a0fe8002e09aafdf00000c80200802d1d00e984804808172bb00061c805202f9e8007444d5e0007013d700006c0800bdd07fc3880020626bc006402a1140006923850003c3d3938001a08e9db500004480300802e1f004594802a0800fd903b570806c08030670038a880060856d0700004480360800f3101cba0803008003e501144080a0037500000e0b80eb1000004806c080039730635c800c3d871c0010080ba7f00198c801408009230163dc801808033eb01405c805acff90802a408006bb041280808408d8e7b000048824246024401201c9afc00826a3e30004208009ef008cc482883b7294008a142f080026080218500b5b480360e21f0000a08002ab3d4a24804299cf480032080b21500261480220800cbb19a8b0800208018d11868548078457034003c080e4170004cc800a,
  0x210c00005a0201fc002a08015250051a8803058d74801100801cb500771882143442b00042080012509af74803008007bb536f1c80a20800685002e68802a080048b005fac803c09c18c003008176a7000b04803608003e55acdb081f408003c71e55a88112175a9400d484308c00d608329870001b080ae0800e171f9ee480202ced2c0016200a780020080079f058508806402b8600086646544005a54022000060808d0b00099480060810409003b38803001e0680018080e423005288826405ab500168080038f102560825c137d78000e0801229001634800608040f703f88080220800737021e048024320d240096080013d0a51c880020827c2500010480fa080062fb9a2d08090081a693000090806c01d3b8002608029e901471c803c094a2f900001480040803e570316a4800e0800e1d0020f0800cc565e800360806d0d00022c8078080048b09f54480b20810a8f0005b88138,
  0x3509d0000201f8040070909f9c000808076210002b4802e0802b9906dc20801a080037303aea4802e0800017080021d30f1b1011c031c2800ee21b69400bc080048106115c8052080004308000e30f9d2104d008001b1092440803c2e1798002e0800cfb007314801808000bf08000e3699c8500560857ca30000508048080035502ee8080102141a00060080020b012ba0801808025ab04a130802a08586fd0001a480180800d6900384c801408017e1002d04815c080016f080022d05726d00340283140038080177727491c804e3a44e8003408004d5080610803603e31c00300800e1d00af5c809802f90c022e0804969002108801c0803d0d01b120801e08002c54a3d3c80440800a6f07a03c8034084eec900030c801e0812fd700205880200a1f48000a0a379cd00000c80306d419c003e08520f1000068801c08073bd000870801e29fff4000e080312d0034d8801c080834d005340803c0ca9980042080e431000a44803202c7a00070,
  0x80602301322480b6054f88005e0451d400180807dbd001a648014094054001e08a35fd0000388004069d80001a089812900002c802a0802065005618800402ca30009eb0d25c0046080017f042708802008000df00fd18865846cf98006e4b37e4000c85109c00be0800c9d8519e88030be9008004802488800022d212c00660873ea3000178801002e7e800446f7c60001ea7a0ac00044117bc0024080005928056c8096a4e7e801080a5a08003008020a10008e8802a10f1f4002a37f530001aa9e82c002a08288c10006888058080045d014f28816202cbbc022208008ad9ad0d084e64b2bbc004408004e11a02f4800a08009eb003b28809205ccbc005e58f8780002080396b01eb3c801c0828f0300042c801a2016b800060802ce1005b2480300f4354012007e3c4009608026830053c08028,
  0x5727c009cb6ad140012080006d0d8738800e050c9c00ba07e9f8010e0800137080031d07e77d00f4080015d219bdc800801a75c005e08011e7392508800e24e7c4026e080a0df00843081160800f0d04cffc80045d31a40014d13d74005a0803e2900a2a0801c041f28009008000b5080060d016db9000e08bc24002e185af00026080064702eeac81fc0a4a9c0014084bfc500006481da0c245000222baa5400721ffb1800240801241025ec0802408034c90166688050113fd8001208052db00061c804203ec3000700800233012cf0800278883c0070d79f3400d83b5254038601e3100120188350007008004fd0126f08006353d3c001e03a66800503e6168008e682e3c0036080025924642081e8080a2a9001150807e0808eab00b4f4804008061b500816c8096080174100148880240803d79007f20801e11c73c00f0,
  0x802e250014288008189a18003c23ccc000040f8568001e0802a5f001fec803c39057c004e080195b002c8880543099c00042080003b03f0fc803e0803bd1000940804cbd547800b01b08f8012c43a1100022080013d17e944803e01b2b00078081dd3d001540803a08102df00027c80b00800af300b9d480220f7cc8003606a9a401f2080004708000e91303f90008416648000c08013270410f0806c080f517000508800a04485c007e111ee80114080002b0f10e081ac115e88016008001a39ae6d8800c67d3700030084f1570000f0800c06d36800aaa4092c00d0b8509c00c6074d780032a0bafc005a080149f126be0c00a39f3fc00e0080020b054d9c802a57ad680136081187f002b148008070e14003008000a708000c74bc54500ee080018d080029301e48100362eba2c01f41554440084080062b0de31c8028caafac0078,
  0x8ba0080010037ff80020080922f0051688076080011508001b106aac5001a086f2a500018880580802abb012078800c64f380001e12786c0060080823100021c80da0800bfb0689508250080005908005030289b1000e8ea52400280807b550053f48012080c5c3001320801e01a034000c080a31f00081c804418b11c00120803d7b030ca0814e08000a31cd40c80120803bb900d860801a10ea4c003408010c94e3144800c09b65bd00000c806608efe00090080201d099cc080201abd00004608000d30bd024805a080020b6804c0800e08025bd001aec80040221c4003e0801471003520848c080167502f7b8839c080022d010b50802208024430043d4802a080100325bd98806c080735701902080127b9c9c0036023c700030207f9000ba0801d21001d34800c235adc0032080033701a180800a06884400260cbea0000408020770132d8801e080c21100948c800c08009fdad86a4801a4e59300064,
  0x874a1900003c803c147864002a0277c80014147d90006a080413f0113ac800c9a743c000e09ff41d00000880363b30a400180282340060080019108002b303917d0004ab0c9c0002468da0001e1281ec00300800869011edc80766c4a580044080018d0990b0800c080f0170001b8804608004eb04b03c80684a9a44001e88a02000c4423c1800bc0800ae514792080100843c0001a08026c900607c801e080043f076cf0826a084084d00005c82e605dcf00018083856f00018080300815ce5000ba081a087fda002509b94c00018080038f041df080560868f030001cc802a080a291001690801e0803d0d01772c800a0c3e40002608007ed005e24801c08022630052a4801e0800935002100803c0d3cf8004a0807b3b0017b480c40e3cf4000e763850000c080157d003d48805e08797ab00005480ae08004d59e8f2080ce0800107026c24825e01ed580300,
  0x8015670c68dc8038080478700094480340cd5b4003229b5f8004012c9480024080dcb70014a0810429f518012a041f04030208284000341967e8002a01c3ec00600800f530049bc8018c80e1400a808002ef060b1c80481e74c4004414edbc005408007db0153d480361053f8002850bc380228841ea801ec21b5e0004e08e4dcd00003c802a09cff00008b2ba60002a04114400120810a7b000208803a08000f101488c800eac92b80174080e0b90045d0804e08148df0000c48012b292b0000cd2c6f800120800043063c7c8016460ea800383723b800180803fe9000d88806c0800ceb046550807808000b50294a08028080030102427080205242f0000a7a5e0c001a0807eb9009f288054080116f0122e0802462fe1801308bc9f802be085c083000144856c080c101009b84808e08008ef0d2be88042,
  0x8002dd7348a880300956d800360802b9702a1c48046068940001e6f06240014041404003a067908006c0d0410001807db2000ba06f6fc0006058fe0000e0821ab500016480400800e9b1cf83c801e0805213005e0880923a9a74015004a414019e9d36880004b076000008080033d0063108034081198005a03828c006e03087800100832c8000c0800bb7007440801e080042ddace7480363f3648001208045ad000ad4809ea060b8065208322c300066c8056086ef0900003880220804111033aec800c0d25dc000e0804c79009cd0806a1cd5a4002a233028002a080060728b33c806208001cf04a9b080d0089fca30000f0806c08070330097f8800e1cf13c000c03295c0010080139f02f2ec8026080da770015e88052913a34005a053340011c134d28007e2a010c000a080b80f0007f8802a,
  0x1ba34013008f5cff00002480260526c0008a0845e5100046c8028080048111304c8018080b21f0001bc8020081830b0005bc80041a874c001a080085949ae908024080024b7979a88004080081596f7208042080eaeb001c5c812c0c213c0108082a8d100033c864e0800455007cc88020210fe8007208004450bbd44801208010c1006710803a100554004408012fd069cc4805e7cbcd8005c08a7f1d00002080ee068ba4000808233b700008c80120803a63000430800c080176321f368804834f178000a080102b363aa4801e0800dd500a188801a1a81840066087270100002881020bf6cc00181bb1dc000c1dd3ec004608003370339c0808aa68084002a035358000ed90afc000a0930780014080088301e58080f0c41f20034e100c2400ba08004c10136f080280800e5d001a40800c0e3958003e06521c0064c720240018080040f0044dc830e,
  0x6ea260003c0826c29000098802e080030114ab048002a8cea8001e89be7400063da0c000101742a000306dc140002a95f82c009c080073700ae9c80320424f0012c08335e30000c883840806809001db0840e9a69dc007865d19c00400800713013bfc800c081b557001b0c800e080059f0248908072096053b00001c804c0856f2d00006c800602cdd80006367f2c00720809c97000b88804201bb34005008001c9008ffc80cc77c344000a08000e508003e5019ff9003c088c6b100003080261ea8ec001c0800aab008214802a08043eb0007c8809e0802e5706c3a480be2c0a6000aa0937861000014801c0a2e940680c14c6c003a0803e0f00366080088ad430000a080358100149480c01d24dc000e080952d0060a080580be89000a2284fdc005008000ef0c9e848018048764000c080051b00a604802208002330264008018080009588e7508032,
  0x80215f042d38800c0800bf50015c080080801d35008a70804008042050073b0800e0cda74002408003e5114a4c80100800b51001cd4800c080045d1dafb4803c830b14007808cf4c0012080c853000d9880a8872f8800a20801ddb0079a480c6080003b0800065079cc905480811fd1001a688016415a1c008a08091c9000f7880b405a87000aa08004e1002ecc801e1da6a00004080cb290028f880300842503000048804e0873a7b00003c80020807c490040588084d0ee500024080a27d0096c880960800329006914801c07c7dc005019b5ec0006082a5ab0001e880409c2ec8001a2c417c00243e3dd400360803a790004f080121c8ecc002a03af28001c0874e0007a0800ab560058c83e2120e2802e401b2e000040801c09003d3880d4080c595002db080d009d0b0001e01f6d4005a080a6c1000de080d8080085f002310802a2306f400c00800083080008b02d235003e,
  0x806251017b78800a08021730019ec80060801ab100ded88044873ef000280718200012791a6c0138464c3400803b20cc004608000252cd30080840800293009ac8824e080f91100179c80ee0814e4300078084dc16aed8011208001990094bc80060803ebf001bd8802c08006df0055408040080011b0381c0801a0801fe700617c802208000590cee388008080038f005b188012043064000c0800b6501410480120801d0900e7088024087035b000130802e05e16400480800dc91d6a0c80480f5a54000e0802cb7014b5880a008223ed0003788020080115f005a28800a080010f0115bc804408533990002548010816204005a08005b30528d88026080174100119c802e0800fa304d16082a854913006ea0806791001834807e0803c890061c0801c0807e7100055880440dc280003c0ab658000a0800359007fbc8008080770500091c802a1faef000400800977005970803008005a70a7b50803c080014b1be4a88030,
  0x67e0c003e08072d900a2c8810e08007c903431c80f60800c77023c3080480801d8702f3e0803a0959ac002054247400343ddd9c004a1ebcb000400803d1f0008d080060800175080062f012f9d003208026dd0011c0805a08cc19900002c801608008db02a8a08030080009708002e701ec0100242d21a8001a11dcbc001c0800c31004dac80f60df6e0001e1be67c01220800c6d0babe0810808003a1024650809a03335400063cfbd0000c08019ab008ef88002048e2400a608004491b53b8803218d58c009a056bb006981ea1e000964b143c000c0800a6100186480ca06f91800300802bf90014b880240804601002fa0800c0803daf050a78806c0800e6b001110801e080622700222c80380801a7b0ae674800a080013305409080860800829080098f001d4500368f6c38002808012b900a818801e080afbb001584802468b5cc00480800ab5025d648018219aec00621376200024,
  0x48bd6c002a080089b005160800e09924ed00001c804608000170e7738800e09427c003c0801cb70531dc80e8088a7d9000024802c08001c1080028700f785000a08019db00abd8802a187194000e08004b10038d880104972f80054080bc3b0002708006c7ccd400480800907003c548084ac7454001a8f77a8006c2167c000040801777002cb8802a0800b8d00a04480303d8b3400386b4104008e080c7070028c88032080648500080c81a208001af0468f0811008000a7080023b0e53d1025027dfb0025e052c2c00a40be8bc0012080050900aca8803a76bbf4006836311c0010a17edc00988f195c003a076620000c08052c90015188032085b1cf000064801208000c7080018d083d410016080058110a5a4804a1cbd000054080189d002e28804225b5140010080037100c774802a3fbd6000a208001af037f44807410cebc000a080023333e82080a4080232f0018f88472,
  0x8073e50014dc800c0a16ac0014154bac044408000ad0800287015165023a060bb000e20d37ac002a0806d27003558802a08047e10004a480080803fad01b994802e01fcc800ce2e4ee4002208005cf006768805008003a914b02880346308d0004e080260b00185480cc123a74001208003350095888008024a2800100802ed301d418801208000e31c0e0c808a08000e919401080c8080016f016760802a1184cc00240811cff0024948420090f7c01fe080d82b00333881e60800e950012348030438fc400600800e5901706c804c08036af070b84807a080cc190002b0801004fa70009c02a138001a61f3dc000a27b910002a08010a329961c809e05596000040801591007ba88018022938003e081043900062c802208002330e767880120818a430000cc801e08002f9d68528802408081a700024080200800b6f01bd00800c02d6e80532a52d2400260804b4900a0288322,
  0x80219707f6ac800a08080ff005d4880e4080110b32010080500c9ca0002e0e6ebc0086080d0ff0003c880240800a75013250803c0392f8005e0800c11624b7c803c080235304fbcc807a03011000de01b514005808011e700120c80020801ad7010d20801607fadc004e10a98800809e90a8029e080c9af00111c80260ef03000220800095080037707983d004209cc1800320805aa10154c48010104e2c00a80803e87005f948032080a7bf000610818408001610304f880020802f810086b480885da1dc010a1442200202043c8c0200026f84004008027a700f414806e083140002429e52801ae0800ad90842c480020c5638003408006830041108012080035504692c80260806e290026c080460fa3d4015e080832d0029188022034914000e08002a5024cf8809a080541100e58c801402ba5400c67ebe9000521881b4002408008210af2cc800c,
  0x8003fb547b6481b008084ef003694826a03ee48002408261a7000790802e080011b08001251aa6b50060080134f001914805c09123cf000044810220640800fa08005bf1a1954809e08002331a346880880800347017ad881220802b2705005480460800049032658819a037eac000401d97c007246e648001a03c494000a080011925ef6080180801bbf0014708042080d3a50009e4805408007370dd7e4802608000a301b0f88022080a09d00026480aa081579700176081a40801e49006a4881d408014b100355080f0082674f000070827c080a4cb000218806a1104840018a1bb9c007a0800347017020800a081ede10000b4801235bb180098b10f08008e3e9ab40008080040f17221c803a080033dc19518802a09056a900003c80800801a0510613c800a954d50004281f6fc0210080df3d0001d48008080079f0d053480760800665056970802017a9d000041cec78006e70837c002208047b10019088386,
  0x57e8a8001ec05d1c008208002ab00f6488054080022d0956d0800c92d0d800120803d97000894805401ba74000808108c700071c827a0802485015ee880ec0897b0032e095ade900000c80508d2b94000a5f9340005a074904003254fe080054108680001e1050dc016e08044f90041d880ae080109d1057f4800a0801c3d0009a880360800f1701914c80380800fa3115aec8028080a625000dbc800e22e7d0002a08002d700a28c806a065928000e0800d5500338c802802e764005a091dd8500001880124e02ac001a099d905000010802208002e7005dcc80b408eddb500006c809e04b2f800dc556590006608045af01500c80ba01cef0007e9a0884016208010bb0a3530802a04185c004a0800751077468804c3d92300008080014b0800683018f2100e80800b230031b0804a0800a99017dbc8010082cf2f00012c80080801b47005944801024849c0080,
  0x8125e70022808002134fd400360803217011ab0800a080258d007eb48038082eac50000648082080ba5f002f588012023e8c000608247ab00022883c6080013790cf5483ae080277f06b4f0805c08073bd000a18807e08080cb00c314800a080089f742368806208008e9002b6c802a641ef0002a08033f10009f480700803f79001b3c801808002570c4f8c807e08011ef017f10808003f6d0001c246be8003208027d1000b2c805e0806f79001d588042081ab0900012c808008b3b2500001c802a060400007202bc4c010008003f15662ec80840862d4000c08045d901955480684feb3c000c080dee30002bc8012039410001e12cacc00340803ab7003714809808044c903553c81b60802c170093d08336080b69f002584807016563c011408024cd088284812e32a0e0000c0801c2d000d188010083d4ab000528800208411df000044803003fe6c002808010f14186ec809608025010c3bb880180c1cf80050,
  0x80018d00e36c809a939de0022208037f300074481580e01a4002e66729000480803e05022bc084b20672ac001e080078d0f8ea0804e0a1c24002e0c44e8000208021d7002abc8078020a44003a03894000248f82a80026080f7790001ac802409f25c002a1beef0002202498400268cd38000124870240090b344840018386aec0052080135d001e7880140553c0003a080035f08005bf0060e50048080002508001850a17fd001210720801500811f750002b8801a7c969c00720800821035ce08328084405300015081c208048a100d2248038cc4d8c00a6080023300fab080180804783007ce0802a4ff7040020141794010e5d3f7000dc07e738013408018070c91d08048081a5ed0005c0803cc0bd58002a08003f50128d480060fd13800a23dba5400580800bb9014ba4801e080006708000a7b09f29013a04553c0022,
  0xfc60c004e08765dd0001808002080031d0048bc809a08007090050b8803008000c5128148800c03dbf00060033630004408007b53b1268800c8ddd300016080458f00183c806eb4ab380016080034717589c80564190b000480811ba5000100807e4abc4c072008023090007348016080035b019f6880300810fa300010880300d86a8003615c2ac003001e594000c02f064005405fff40002088e92d00002880040276c000121fb84c003008020ef001644801e0809a4f001680800c4073280024080008b1ddba0802a0585fc01041d28ec00b408000c1035174800a08008156db168802c0853ae5000070807670818c00441460cc00282791ec001e0802b27000a50800208048b9010e4c8094380000357ecd4c00c08cf1c000207b4780054080011905080080100800f4f012d2080120b25540006062130000c0801fa5001ba88122,
  0x800d690057c48024400fc4003a080065306150080b00804a39000ce0803035f9c00078080229f074ff0802801b60006c808d190012c080102500510880903aeef80010080082715a908801a20089c002ec09798000e32a704001c02b5cc000c1590e4002c080b46700031c804016ab4400300800bb7024b1c8030d66cec003e62df68005e294d1400600804e1900b7fc8068817f8400040cf6240006052a280044521da000780a4576d000010804808037a90004a0808808004fd00de30800c080010d545208800c0803037001aa0809c0800dc90244c880140800fa30017c0801c08111fb00010880742c156000883862b0024814f80005be08247ff000ca480580ffccc001a0869935000160808808023f30144308018080de4f0001208056080055708007c300383d000601a248000c080055102a3d0801e0801b55000824800a090b400012,
  0x9a1b0300001482ee159de8010e080006d0c1624856e23cdf000181d3a0000241b6b88002a080069d0029dc80020306e000100808957001a4080120801ee30cbff480960800577bb041080482576a00008301210001e362a94005a080033706fb20807c08038ff008628802407902000140803637000478802486627000100c6cf0001240ec5402d6099e40000608000e502475c8008080035f87688c802208000716d42e08026080a7ab00085c803a53d960000e0800f430018a4802a2e4d1000281a74e00038080218500145080c613027400240800b6f4eaf4c80ae02a2c0007c46111803e408109c900018081440979159000018804e1283c400180fd8b4004a07cf28001e032a3400160806553000c30803e0800101a11994808803615c000e080a535001f88801e08007f700b654801208012fd001658801e02d2e40018,
  0x800a970d5d7482a81199ec02a00e429c000608027770577608030cb8a80001e02585c000a0800d1f04743080900800017100003b0f65710030080009d08000bf024db100900806db1000c90804a0916a6700001c806024bad400220825cfd000318801e080e5670001ec80180807f79000a44800c028614001803444c003caaaccc00061989c0005476894800180800a7f7875788066302a0c001a2d6a1801cc312db0005008000ad0641908142080160f089b44810a06b2780010080009d0800101604819003008057070009488074025130016c0818c07001f08821c058260023c7c3bc8000a080094932c85c80560ba8d8001c1aacf000060800dbd0043d480180942cc0002101210002a08843d9000034800a08005150800883003d09002a495d8c000608000df028488805c080045d05f210804601be9400420800d6901ec60803208088a5000b5c801e08329ed0002c080de,
  0x80010f1ef374801c08000c706b9ac802008092e70015448006c117b8002202364c002408001370146f4803e080002f0747e0801008126710000c08036085af4008a23fdc00018160b3000240883f3500007880720802659025b3c802408295c10001a4802c08018f5016dcc802408007c3003764801270b3980066046a8c001608003a900f6608092080188f0015ac820808010a50031148014037ffc014216530004c8302f1000d8057e40004e0ebe0c0002080195b1aed20816208002812f072c8012dbc878004cc8d060002a0800cf7004fec800e0803235001bb0800618c194001e0800251515c48800c10343000060caa3f7000004802416b6d4002445dbd40034055b6c0008083390d000424805e07c500003608000e501ad54815808008f9030554804808a59ef00001c81020800167080085100dc310016080074b00decc80bc080228505c0cc80840998440094,
  0x38f2bc00b69c932000284951b0002008000c1030b30802a0807d8f000914829208005cf32d76880ce08e715100004480060a1192d00001080040800c9d0032e8802401a1600038019910001e0800d1300206c80b808089fb00fe1c80a808075b5000aec803208000df015e9080d0080038f005eb08102080205109587480502ff12c00161fb8a00014080157f04fda8808408693003b208008410041c481ee01d09001b008025cd001d50801c0810b55002fe88002c2a8d4000a1b3900002c0805f950030c8801008001c12a0f488060056bf8001210a51400180ac68c0012516d5000aa08039a1000a3c802a080069d1054d880ba080aef500317c8042059170008a91a57c004c0827d370001d4807e073f6800260800d8b114b2483ca0818955001b48800601ddcc002008488090001f4800a080065301d08880b40801d71005be080b606102402da08007ed00c0c0816a,
  0x1a398001028309800780800773024d38801203bea4004a080ea6d0022c08228171190002810001bb0aa3a080744c560800643d45500018190740001408676c1000058807c08024df0008a08048080007f080044901ce3100260801051000efc803608074e700671880c408000c708001eb01377100ec09677805b00807c31000258800891a7c8001e02390c0034080095902493c803c03357c004452740400e208002390800527010f21000608013690e1f3c800c0890e63000024804204957800180bafa800780800199301e18812c0800dbd03e100800c0801b37002d48802c08052c9001510803c08032e900128880420200740012034ff0003c0800eb70051c880120771dc006406732c002c9765ac0030031d0c006a08012c1165480806e0800a637e40fc800c0855ebb00008c803008043af01072480460340e0000c080021d025a5880840800167080064900e28100c69b5e240594,
  0x6f540002608045e3001fc4809a0800dc94ae7408078038b5000740a38e8001ea46264001e042eb00006038a5c00220800049080029303d3e1000208079b7018efc8052080220f02f3e8802a88410c000808001bb009e14801e0a3862b000008807808040b7002818800c3474d00184080325d0348a880140b0060027608030df004e14817a080015106d240803608023ad002c0c80d203f1f0027047b81000100800aed002610803008e470006c1b7038002a0800305038ba48002080169f03e7e0801c08025f70062288030080e4470008e8803e0bb5040016da00a00054080c6dd005ec8801e0d2b64004a08000ef0acf88805208001c1107f4c80180801e2f06501c800208000a30800517039851029405ddb80228080056500698881962641a400a208003d14288f8803e0baa62d000004800a823ff800480805bf3000588805a044db4000e0a7588d000008803408233710000f080a4,
  0x8f1bc800280801105054b28800e08005cf00951480040812c7700150c8072080032b91a79080245f3718001e026d9c005030e2040078d9edb40006265d30001c08297a10003d8800c03f420009ebe64e4006c0d003402460801c810128008106081f9b50000fc8018024f2404281c02a401380806ff700021480b208207fd000ba080120808209011bd4802a0809c650011b8801a081d4130004f4800c0e2aa400460800407016ad08014166408001c080020958e93080d42bed2800465398140026080700f000cb080345c7588009e080ba7f00223c803c11e99400a009a0ed500000c8018cc4824004e71c7a800aa0801837003a34806c063ae4000c09914c005a0870b7700005080b802eb6004980808a49003ed083480834b910001e0805c080062f0048b880160464640014081f8ad00007c801e08239c50004288010021b88003c,
  0x27250009a03f32400320809d97004168801205e66400520817f090001b0803208002950067e48016294cc0006e08020a1002174802e069ac800da0814065001b04812608343800340331e005604b7c60008e391efc0002ca2d400030076720004801e2f0009401b258003e10b76c00220801cb700dc0880424618d40116048638003a0803325000ec481020800a21015e40801a08020fb01186c80460d488000180802635025a70801e080023b01eabc803c19626c00420a3a58000e080059f1c787c800a081018100268880a2026b740012081815100048080500822ced000860802811769000b00c6e9000360d3514020a031e70005a0801db702be1c803489cf64058a75058000be0801e2508e044803019841400920bf080003a8c2cbc006008001b11d46e480ec080919d0052548006,
  0x58a70007274784c001a369ae80040a914a8020402049001ec66e6b800565cdb740004081933f00033c8002080010f117d008012030014002e080333501ae80800208001e78d7dcc800a480738003e79f60c005208005034cbc4881ca02f77c002e0800f5900154880742c9e10007eb576ec00de08000ad109c888300080033d68b20880fa08006492385fc800e05274800820804d810019a4801808001f70778a4809809214b3000014804e08010bb01553880244463e0003a090e101000024807a7483b800820826b3f0002ac80080b7febb00000480100802b27099984800c0800fb3001fa4800806cd8400280800d790027e480362e46a000120803dc10010a482d0086485b00003c835a082c039000498809008009d98d694881aa08000bf1566e480180cea6c001416ed6c004e0803d73000500800a1fa2d40002080bf5f00105880600808f230019b8803c,
  0x802fa500714c8042080073700a36881b20806c31003004808408004270120ac802208006ad11a6a8809008003f502cb68810a1493fc0012080130d008a5080121388b400542e163c001c04062c001e09fdb0001a080016f0543ec805437411c00760808fad00025881889a9b9800be088a86f00002481f408086cf007354800608006bb47e1d88022080594b00a2b4800c08183a10000e480780ace17100000c8054080139d0041ac80020fedd00022080031d01f67481f408047a5007984816e0800e9500881881a428d7a00052080875900db848012225948005a080024b080044301944d00120800133080016701e841002c3a85380010102f78001406fca000a0087b5e900006080981dfbf000d008005110044d0805c04db480076080102b06882c802408006d32757fc8012080011904fe0080a808049e50004b080e0080794b00035082020e3844006e02d1d0004608001250c6054800e0800df30ca6a8801c,
  0x78d90800c201a7dc001e04fc580132080aabf0005b480ca18ba90004201bc84000c080036d00b16c8072086b7af0001b080180809527006c6081f80c88b0001e0e1a4400c0080848b000a2c801ed294c8001810324800201917e80072080267b0b275c801e0efbb8000a08d06a300002480564fe9f80018083185900042880ae0800e570441148150068b9c0186082d2ed000430810217c264000a30cd68003808113e3000a5882a03e67c801f2080081501cf6c803c0b5154002208015671839a8800602250c00381875c4000408f008b00002480d2082a88d00006080600803ab7007f20805401be280036093c3c000c8decf400060839a1500007880208b1fd8000a080c4a500014480b483b53c001a559ca800c4080357d0019b083020a345c00120daf38000a7c0be400420801b910024f0805a,
  0x652cc007208006ad005b8880164a610c029008001a301b65c801808002b30226fc80223a78c8004808000655e9ae8813808002d70762d88048263b3800f654d1ac007a0800a93254b28806c0803b45000550800c081473d0003f8800c469be000240860c0b000028801c60bfa0000603db3c000e0801a3f02a4d88066028d5c001614a18002f0080cf5f00076080a8080089f23e250816801e88000be22f2fc01fa0800de5004070804618cfe4010e0533280110080468d000ed8805a08018fd123824800a0800047802c80801e12627c002008048ef03e7648012060d6000822ed40c00ae5e6980000e2dad44000c0801003000dfc80400832c0500006c801427d22c00a608008a5020d78801e08002c52da3d480d40800dc9050fcc83a008047b102d474800e080015108003f101b65900120681ac0010dbf774002a343c800002080602f019a84803a,
  0x8022750122c48168080139f07319480380f86bc00424c30e8004008045d9003fd8805c0fbf90004862e5200046083c78d00006c80ce08af21d00006881ea05e53c00060268c80036080b4dd005c64800c13d5bc0068081157f002024807e08050fb0002f880780800419501658801c1bfba0000c08004a30949088072080005308480480d80800c25012354809e2cdb0800180a8f3800825e77b4005601af38010808333c10000e8807608006f14ea5fc80fc080ab5b0001d48350080033d01e71c80300801c09002dac803c029dbc0018a6231c002408176270009648034021d2c00500ba98c001c0fbc4c00187f626c002a08003350319b0800e532a54002a229e8001740802ecd041468800a0ec0ac03e008033d3036e2c800a01d13000740812adf000578801c01fbf0003608010f1024e34801201c200004a5cecb40018,
  0x12fda4001e1a3ad80014020bc000040804d51007bd8804208a81430000b4803e080019108005950101d90016027774000841d57400301cebfc001e0800a21214ee0805424ef0800540804fb7000cb080280800ed51e27c080740b978800240659f0008e0ccbf4003e0b5737300000880426bf33c0018080c019001dd480a0a5d89c00600800043039864823a08001f706ecd08014b13ed806160871bc000e08059ed0012e0800a08b9e8500009c802608002e308008c3005501003c774b38002a1f988c002e2e3cf800aeab96fc005c61bd94004c080273500756c802a0965c5900001880121282d40026038c38001008036bb002bf8805a081ef8b001314804208000a3038130800208032f3002d748006186d00000618fcdc004ebb11e8000601c75c004608002d7775bc080e04d960000ee046014002c191b0402b0,
  0x8000251699808020083caf90001408018080003508beb0c10e080005908000950d6b45022209b0f000221424940146080010f080013d0ae2e1003a080cf7d002dcc802c08056d5005a2c805a080588d000ca0801616fbe4004e08c8db90000188006080814300117c80180800557006d4480b60800713001ff080f07de13000580800089108c60801a03f704004c08019b1003d7480380800ce505c31480cc4dfd7400ae0800463205c90831008000df08007b50164d100c608021dd006edc822a08003df01d270802202df8401da670ed80050080b263000cc88016080078b01dacc80380813a590027ec80226118380054047af0000e01fae4002ab74d20004c080801d010ba8811a06d14c003004446c000e02bd38004e0800d8d0033bc801e08020ff014680802acb5e34003608032ad0016c0800c10358800a20800bb7012adc806a0801a2f0035d085180923bdb00002081240800119047bc880066cab9c00b4,
  0x80235300152c800a0813e910013b0808a9c5d3c008608a050012c3bf008000c080026b08f44080420d5d0400340801d1b0114e480a20b6130003c8778d8004a08dd0f500004c80a20c1340004608001f71ec42c8084080067f02021481e81e9a24039609b95000fc0bfb580076097fd7900000c80200801cc91b632c8058080609d007e248014ac53ec00340807439001194800854d48c002e036120007808001c10ca1108060080e6210002d080b60695ec0042080219508c6c081181c905000600a9890004a080026b0800455017045008808039dd00d0748024080396b023b2c803e080014b3a673880120803d850045748096c12b68000a0843e8300003c80180fd8e4000e0805bf1000d2881120805c29001dac810e08079b7002568822e0803af3069dd482be0803e2f01f020807a082625d00056c80305e9d74003408001f3080026b00a68d000e081fe53000598804c0808eff0007b08018,
  0x80022304f5d8805073abb800161c4a8400d208000350909a8803204aaf400163aba68007817d91800060f576c000c080351d015ffc800c08057af016a7c80180800e8707c494800cd7efec00c00befbc002408013af0a2a5c800208003d1260c788016b70b1c002608057d3000d7080b46dfad8005a0814f3b0009c480a8082be59000074813c0800ae7222b6481a0c8cb8402bc080040f062f34809e080014b0211b8804c74f0a0005051a9c0008a0800dff024fec804c0800fb50030cc800e082f29f00012880060bbd81500000480641a7d8c00ae080194503fe88803e0bbf4c00dc08002f5062e7481020808ce3005d9080f043e0f00020082223d000530802e080003b3dbc2480120a395000aa0801c5500220c82520af778d0000088006080100f157ff482940808a85000e4480660804789004ad8807605f2a4002a04e7c8006c080f7090020a0803608006110081cc8008,
  0xbd872c002e08002cf02289080e42567880038032638026832a49800d810001c103bbc8813e571e84006008013d90026dc800809f08c0006080109300242080182b3fd0004222491400420805c4b00c0c880125e19d4001e3c9f6800c60801c19000c94844a01bba80066080022d01246c801c08003e50843fc803c0803bcb00078c801e080052f3619508018792240023649de9400d208064150138b0804c18ddb8002c080244d000d40802a02123c008e08003d100abf080b43572b8008c08005031145508016080325d02cd3c80060e9c28001231e5dc002c080922f0004f4802a08008c315d928803a04290c00086a309c000a0674d0001e080eb81000c6c804e0800de700b62880de093b34022a690068027607570403a001a244003826a184001608001e72b2f00800e080f20f0047d480227267e0000c,
  0x8004ff08007c9004aad00720800dd504959080c00387f0001e55bb64002c36c764005e081246d0008a0804208011d12d8b5c800208002a101493880461cbe3400304b6ef400360803d1b03a740801408028bd019888803a3d37f400326449c000520cabb4004e0800ce300c300801416ef68000a080034700da34801e2efe78000c08005110980108006c69da400060c26b8002cda9600002e16fe84003601c7880078080028303c7c880b00c2c9804840800175080019912b2e10098038e1001c0080862f000a50803c08011f5002aa8801e080026b036eac808008002ef02126c80d8971e9c003a53a70801c408001d3421510801814af20001e06017c00546ce21c0064023454001a08087dd002140802209a1bf500000c8074085c8f3000254804c04308c001a0800dc701b6988034081fd69000720802a082cbdf0001ec804a080191b053c488096,
  0x90c48c00260803925000748801e080377f0037e4801821a694001637bab0010802af0000c8080353300815080360800a7b01e7c4801c2337b4005021ab4c0004a35e4c001a0802c0f03a390802a08031a906bdac802e0540c000ec0a3d7801f0080013d08003f104666902ee08015c500317480d2080016100ab18803e08002b301298c80660800ec30e4ec0805a87ff5c0024080dc5100094c801c027ce400065161800044291a7800161640ac00d216b768004409df6001b40800fd9004698801403aa50002a71744c024c0e512c02580800c61014efc820a081466900032080040800a57019f3880f00804c330186a88006021c3c00181a088c001202341800260830c3d00008c80182ab5f400a0080059301fe0c80740737bc000a08010694f79a0800c02cd48000c08e5de1000030805a08003591539248050082b9bd0005248004,
  0x80038b0129d480820800acf004bd881ca6060440028c7ad6c0020063904000a0800617004a70801497cf28001c966090001e0821ee100021c806c0802e9d080c04801e8e8420001807fb9000140805e8b0004a8803406b820001a08001f33e8bf4801c07afc4006e13ecf8007e08098cf00387484a414941c016008330fb00009c802c4672f4000a028158003c0800bfb213510801856e080003008000d301d2e081709d37c0005208006cd02943c800e217d800196134124007a1833e0005208002b3b9c874803808002f9aa989480160277200074035b18002e0827dc000e080160f063dc080b4080019904edd8800c08010af038cc08016cc6f540006080123100a3f8802c18541001b4080051b00439881640828723000580819e0e819c02d44fc7940114804ec4008608006cd08f288801c08019c704d850801e,
  0xa882000704cf980005608041bf00364c80180803a510018bc807ccbc4fc002c04488400120800397d9819080120852ed900013c802e08012c1000bd081b8083f7a300004081320800c5b0c1214800a1c0818003601a13c001291f7b800240522900042080112d502d94806e8f42f0013c08021b5001338826c02774003540800fa3003058808e082308100006c8054052efc000c08004ff433884800208060f501a038802a088c90300005c801c08004090fe82c80080805cbf0008d4801c0800925001e0c803e0807057004d0880283f40f8001e03c384000201fa38004c328740001809ccf0008a08001b101c85482249303bc00f66dcf58002e0806f5300828c807a08000a308000bf04aa99002e6b007c00480685ec00301417bc0072cb14c8001208000e301a7fc802a080357b086910805a08073c9007af480420800a990dcd5880840847f4b0000f08002,
  0x8000f114aa5080b40714a800540800f6b1b9600801808008694aa4b080ea62a1140122080a231009e08806a405b7c009002c0ac007a064b50007c08008230ce9e8801a080036d01858c80060801c13032348800c08030fd09728080580800e4b231450804e65d99c0048484be4002c7d4d0c00120800e5908bb08806c0365b00136080076d039c9c8224023a1c03700801307001f7480180801ad5080514806eb28e300006ad7e2c00280804d29029e2c80fe080022d00aa38806406db900008080102503368080482c3510008808171e500012081d608024430185d4801608001b74fc338802a512694002a641160001e080ece900093c808c1460ec002e08001c100fa50800e5103640006021688019c08001c909fa5081e80800655094480811a08067cd00671c801601aca0006008010fd002b20801208d85a50000548056080029502fa1080a60802acd0bd63c80f2,
  0x63ee00022252da4002a080253102f9b8802c1982b0009c280f78000a0802507006e648012080008b0f7ec0802005d700003c0800233ae495880820800f2500cabc807a08002774001b082503d7490006808053870007608084080033b0fcc8880ee0318cc023a11b2a8000e080074b00d90c803a08001a508005a7011d79000c0800209080049d00b161001a080ae8f0003ec8006034fa0009a03a11c02000813f3f00010480d608002a51e300080500800c5f00286080040801dd702a3488056080035b01b524801813e874008405f1a40016817188000c080041b119cd08014080394100a828807c605f10023c71c398008408026ef0094d080c008002ab5b15708042235d5c0054acc86400f4080013701403481a6085d5a5000050806408017630055c880840dc1a0002008047c300346080280b1c30005408005c915a9f8805616fa2c022637b930013a1244e40016,
  0xad5af40036123a20003203fbe4000cc0b87c003c415514000a08158800140800eb7003bb080b208005a7009294821808013490225bc814e080001322e2408002148cdc00460800061080013908b65100020805a85003dc48132043348029e080c6cb0029ac80c008010792374a480626b8fd800541413e000820d03740012080222100f438805a08000df03096c814a0800565a656308048080afcf0011a0802067f960001e080028303d4e48046023088003c0800151032e208060180ba0006e080015d0808f480d2180000d6a7f208142194d2401280800097028c34810620e6800048080b377009b108038028d80000608010af03b94480ae0800c3100a778802e08004250f4cd48044080016104cb5c801e0522e8001c08000e307b0c0800c0800239080028d00f3a9003e0276f4018603b26003340d9668001208014e30651fc805a080161b0275a0800c0801475012ca88014,
  0x4c566c000e1d51480018b4b198000a0804ce100045c802a4e5e80002c08015910e868880ba0ee96c00480408a402640cb48c04b4080ae9d00060c800e08008c3002228801208000670800329033af5001270df30000421d09800120800b5d2b2b04802a08380ed000330806e0223cc0010023b8c002a080c3ad0012c0808c080f54700084882149469800002080273505b1d4802e027f6000023a8974003a0800067080008910cdb9001e08000a7039fe480448b2c94005ac1cd90005a3da83400f435810400260802a5f041b18803a0c33cc00c2080031300b830819c08000e501c518820c08002f906d40080ca0800e1d0016bc8354080268101398c80020c4e40000a0801a6b002afc80720367c8002c0805f11015dd080302d2f300040080100f017c70805607849c007c08a6b400c2081034f005458801808015410026a880126054140004,
  0x8025bd0695b08244080123704d47881a020be080274021cc0002c080b3f9004e6882bc08008e9015750800c213d98003008001bb114b2880601d3b08003e0d1e840064099f84000208d960900007080640800de50059288020058fa800280801f0d0056e88008080015d02081880060801b9d0008ec8036906950007e0800be108fc5c807211a790004e0800e9528099c8028081881b000294801e08cce3500007880200f2078001e0affe4003008009ef3cffdc810e080004703e35080a00800f950150908030081120d00075080d408003a10800425014fc90624174380004834ddb000400800061044fd0805aa9aa0c004a09c0b8f000008802e08009ad0017f4815e08008a50e5a908042023ee400120800a630030c8800a45dc8c0006092a249000018801e08000b5080015b01ce3d0018081574f00024c805a080191b012258800c08005570ad130802408007db0ea94880483a93f8003e089d40b00007480c4,
  0x8004a31bec40804e80988c000c10fadc005c034e9400ae08005ab743c0884a202b74c001a681a00004e1daeb400161078680054049bf00012080159103fa1480080801b3703fcdc80280dfe6c002c01d0fc00120529f000342c86f80008081196f002368800a080b7290007d4803c08130e1000e04803008000e5073adc82c00803b7b0005a4805846a7240026080183501e41080522274fc00140800eb90025b480c00800c5b002e6c82e0083df7b00012c820a4f5ed0000c0803c5b00997880320800fbb07ddc4807e080d65d004f8880dc0c4fe0000c08006f1036438802a08059d1000594805a080233500bc40803208023b100fb74800401b8f400020329b0006c08003a9006458800c03aca000300800e4b017380801808339710000b080240801ae3060fc8803c16a9b000220801c2b00513c803e6668b000609b61d0003c0800359a61e188054,
  0x8001b72b6600802ac8680c00280805ed900138c802a08051a1000df8800ec68d2c009c080574d00061480280803e33000f9c81b20800dd30b2000835408765a10001188070108438000208002a5008054801c214f7400c818be84008a021cc8000a080345704815c802c048dac001e080114500bff0801e5ffda400460800841012b58808a0e322c005c080063d0bc8b481b40818fb90001a4803c0800f0700387c8054080019103bebc801eb89f38015c0a8060003038000038fd680c1040806109000a28800c0804e35005260804808006f11eee1080061be734000a0801c9900465080542a0d0800500851fe3000088805e2fbbfc00920802a6b079d08803a6195b4000832f384001c5ec29c0054080e8eb00414c8042085972f000120804201aa0c003627f930002c04ef88006c084647b0002808072bdac64028e080035f00428080881e58500198,
  0x837bb9000438806e08000f11bf13480342338bc003e08003350f2a88804e05a67400be080ac37000e70815e0ee1a4002a080224f09e440830c080358f02916880400800b897c59d88072081cd6f0000cc80380827a270003148070080510d0030fc801808c349300002480440917ceb00001c803a08018b9000ca88018080010f05bdb8803008001b11349e88116081ae3100049c80827580280036080051101dab48092b18398000a6d086c009e080dd39000308801e0800cbb00328483c0081708f0012a4813c034704002c080131917604480040801ae3000aec80124edb30002092efd000ac0801e6d02f808801a1571ec0070081bcef00009c80120801e4f05532082e208001850c12fc803813780c00241d71e4005808009a30237548138618924003ebd61e8002a081008d001eac801c0800bfb01812c801e818dc00020056080007c01ac88019408009ef001d2080120800cf1005adc801e,
  0x801273003a18805a9cbbf40034145cec001a07bc2800fc049df0000c08005fb006848801008039fb003a988054074d3000903754500002096884000a064b1800120815c8b0010d4802a080001d08000251a9641008a08086cf00027c802008000ad0489f48018082515f000db4801208df8800062f08f401b408005f301f26c806c092de8f00000c81220849ff9000218804e3af99400d01041fc016e083ffdd000150809e0b760f700000484ea0805cd700a6e0800c099708006208002e302ce0c801e070c88001882a878006408000c1080019102c0d10030080889300d05081100800ed1001190803687aa240004080143b0a319480b6080125f0384d0802e080071f008afc80140e7a04007243106800460609e40006081da67001770800c467cb8007a01d3540012c71e40004608024c500162c80980808c6f011d9480540802861000de4829e26dc6000fc,
  0x8014a100715c800a260250001408000e9035f48803a067d4c0002084047d00005080280313800050080487900262080580859b8d000150808c08000df4c2968802a08040df0033f4801246b8200024080311900f6e8804008038d5017c88801a08028ed00da8c801818878c00221bc1b0002a085126900033c80680bf42c01a83ee58401dc0814141000164805208000132fbb6080a808114d300015082480832e03000080803a08000ef0c34ec805a08082c700052882580801613045d0880a209f7a9b00000c809e252628000405346000440849b6d0000888016cb2d94001420cfb4003c7ea3cc002ec9e37000080c21e000540800d13052018800a01f65c00140ddf44000a080fdc90003a880600800be100145880020800c2f00c47c80c608045c701c3a880707c60c802d2580d8c00c439f0cc001a08000a701a54884a292bf44000e08000c5016c588030,
  0x1def0800620802027068f3c802a08002e7009220803a08a95c50000cc803c3d81ec0030080023b015e64803697f66800180815c1f0003a8807e7f53540018483534003c737fdc003654d0680014080002b05200080760800cf70056048018c2b3bc003008001f73898ec8096080013d080015108c3b9005a0802a4f009f3c8042132d2000182b2f9001e208eedc00640870ff90000248018049b3c00180a89cc0048080055707d7cc805406ee2c005a08030df007fc880140597d0001008004a3018870807e01d6dc0066418e78003e1d7c7c0006080199901108080280800049041370805a08001b77a3b2c801208104990004c880020c9f2c008a080462700afc0804821f1100586080933b008274808c081a11f0002a4806a0800d3f2404c880140801139003bb0805a08db44003005de3c0040080221b009c24801a0802e3f00e8d8809008b1180012,
  0x800a21007b848062080b3e1000980801808412070004d0800a24de9c002a08013df0021d8805a08007c9057b1c800e05b678000402ee9000204efcb001ea080162503abfc80f008346cd0001148180080009d090c8481d6ad64b000360802d65085b1c8066037e0800ea08010f1003634819208000f102c2408034775ea8002a0803d1b0006b4801a0800101080015b0be2d1009a03ff6c00ec083648d0001048016080028704a748803008017e10262c8802a08013870050f48030080a52b003174800208002c5034a0080420954ec0034080006d0cfe7c80bc8e2e2c037e08ce2a900002082c4080004308001150389c900840e4350000a0815b470007a480d478302c0010080013d05f94c800c0c582c0048080427d0010d4801e2fd93000140801f7b07e6b881200c1a3800b408006470d6e80801008004c71c58a08038080032b059d708010080116908d630802a080a4c300a3ec80240800185024e4c80721e7b90000c,
  0x801eef0166b480840850d850000dc8148080002506dcd4839008037a300be14813410d4ec000608003ad30bad080042a11b8004a080b82100a484806c08002f90083cc800c176c24000c080690d0014bc800408032c902519480360806803015918803008047c30019c88050080236b00fa78801c08109d50002a0801a0803bb9009604803c0800de50d8aac801c080d6af0001448026080006d05177080460800e6b1407e48098879d3c005a206e40000a09541cf00002482a816c804001c080035f0052bc829c040fac01a808004cf005e148050264f7c001008001150156cc80600800af1019bfc80240bdbdc004e97e048000e08058d300058480483c2a5c005e5fc2500002080089f05a2bc81126fbce8002c0801bd9001f1080040d25b800020800989287f84806abe5690002c073fe801300c8d78025a080095901488480700800c110037d48002058fa0001c08022a30157388012,
  0x180000b8402b8807812ab18001e082ae5300078c801e081f2cb0000908036b567dc005a0644d0012e08b287d00001c809606fcc801a4080023301f960800a08002e33d148480ae195210001e0823461000c24801a344b400012027f7c003a08002f50968e8805a0809bdd00e31c804e270e5800c0c273d8000c080045d32a5408030032be000b40e09e80018bc3448001e08552f500005480120810607000138802408008e90344a08006170b2c000e070898005a08017b300101c80ba0850b910000708394081df800ea087b57100009c806e35bac80090061b58000a0ca05c00188f4a5c0024250f74004803e27401080800d871d493c80d804e4bc00320f7828002a03d0dc00480803703000c6480120f0a100010080004f1d13f0802c3df94800061a99fc002a080025f74e7f88004080156500f630822a,
  0x8008f502afe4802c0fbcb4003a0265e00012080166d0033cc8018029ae4002408001af08001b709cc85003e05cac80058080300d054fd88008080aee90007d8805a067874008e08007ed0081d880c677021400c00a74cc0012024ca800cea9a804000485f9ec003808006a1009c4c802862d7a400da0800ffb0096b081380803e1102188083c008041e7013900839c0240580034080016100c4e0805a08016db000d5c806e032e1000220802ea5016c1480120800ec3007428801408003e5081ac0803005db600076bff88c000608000ef1d1dc88074080032b09b50080760800515a10ebc802a08006a3017340803c080dd690022388008058448004608141290000cc8096873a8000f00800c95007fe08042080014b2bd9ac80301e1ac4001402f71c002a1a59c0008808002f90a0f508036780b940024080163306bbd4804403b71c0022080018d645db0809c,
  0xa2f8740034082cd2900009c808a0800277019cc880420800e7d002e8c802a14ece000180802d1d0024308008037ba0003a08012b502ec5c8008c1b01c001608000fb016530803001ab50000210b6d400a20801ab90d4c18801218f394008208025d90c756082e4634b380640118fc800a808002f9053c88800c0800c0b02d870800e03641c00104c539c0086080006507f52880a00800829005808801808003cb019c688006089f6310000e4800608000590800089148b6100140861ead000028801e0800a7f0082dc800a0804423002aa88020080019901fc18800a31eb7c0002080c4b7000170809c08001eb00ea88800c020680004208152f30005bc804c09528c005a05bb9000720a6164900000c801a0823b8d000338824044bee800cc0800a611a3f80807e2f860401c60802d890301988464081aa73000dd0802a080402100107c80400806227000ef480060802755005730806208009a901564c8070,
  0x3b400800b441822000c00800515063be0814e02757c00ec113444004e0ee0f0001608017ff00126c800808000c508000f127e39d001c080993d00021c803e0801db3006520801c08001b717a8b8801e075954005c0802135002ac48076334c0800960ce784000808001cd0f437c821c312e5c01ce086e8d50001b880780c14a800040802063049140802408004bd7f825880200801915003608802e08007b508bee480a201ed98003608004fd13542c809e0800eed001490808a0801f4b0129bc8064081387f0004ec811a100004f05832081c83eee90015808005570800593003e61003a08003a900c3b4809e0812f79002770804259a364000608004cd22a060800c080b9f90021f8803415fde00042d5bed400e408702400360800161119cb883fe0801e0104d9ec802808927af00006c8038097756f000014815c10474c01448c045c001208078bf011d28801208001b100efcc8004215a240014,
  0x804ed1002820800c4f41d8003608009a92631248012080d4270002b88008080810d016238805a178dec00340801d4100e01c814014746c00660803d2d04c8808028080260f05ba10812c3956b8000608002e78b1ba4811c498e24001808073c900023c805403d5bc000c3958240054080247d0a3ec4809c885c140012052ea0009408007c94123c88122080055700800c80cc15a81c00040804903009804801a042920002e085ea4b0000b480180803307000abc80600228e40072081a8f900051080e458c87801160802947003c6481de0be080002a12096c00260800a13112d208154369f78003228352c00420815601000110801ea209c400c40801f91009024820a08000c5018348811a45c27c0038080208900ba04809a08019a90750608060049f20003c08007091127b8804a0802e5b000574802e080007f080029504d509004406fd30002803cea0002c,
  0x25358004e08a77d700004c80ee08001bb0a2300805c1e672802e002ef0800ce12f6a4003c02bc84002216fa100020080a6c1005d7080045059c8004e080cd490015fc80740817ad300050c80460800eed002658809c080187700ada0801a10b79c001e080457f020530801807b40000b20800409628e24800c0800aa900240c81d408017950aac6482a808102fd00049480dcc8e7ac013808050ed0099cc808c7490bc00122ca8180066cb9294011e080003b03e3a08026064864003408029c300fdd48026080f65b000260801008004a90dc800801a08eb7e7000014801e08016cf0171b0803a08013ff12dd9480f008164a70016d480ea08003c70db108808002c7b800b46a81000162db2b0c017201b9d8009e0800d1f7f8934801e080230905b96080d0080452b049d40806e0e8d3c0004080298f00b3f480560800059199150801c080030102614881f4080177700341082f8,
  0x3d45dc014406051403c401fc2c0002247de00016057e4c003229cbf000820802507003834800213f778002408001eb08006df00dac1001c0805273007ab8801a080049d01ccc480104f5bdc00184e3e7c002448fabc00260804c15001570800a08007cd467e14804208013d9002358801a08011273e19948016080a0bd00094881b8080017f080021d010bc900420800067055324801002dc3c0504adda5c004807bc3c01ce080003d058d7080f00ac65000980b60e0003693dc240024080850900b1c48042905a3800121e5fec00520221a0005008002ab1aba80800c089a8cd000058801065818800360802a1d058524800211ad4800100800ac100aa28800834aca800e810a74802642c5d1000620e621c00180801feb000e3c8030080a463000374800c034dcc004208001d34ff2e080480801ba700e4b0800c,
]

theorem S0 : RSFrame.seg 52065421000000 52065421997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000414510000510504114110114100000414410514514504114100100114014110414104500514104500104510004404504410110014104400514510500114500014514100114114114410414514410504510510510014404500400114410004414504514110410114004414100104110504014414114000404151550545055454515550515514415455555545555515555514555555514515554515555455514555555555555555555555555555555551555555555555555555555555555555555555515555555555555555555555555555555555555555555555555551555555555555555555555555515551555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555515555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065420991808 0x0 D0 7594 = true := by decide +kernel

theorem F : RSFrame.finOK 52065421000000 52065422000000 52065421997534 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000414510000510504114110114100000414410514514504114100100114014110414104500514104500104510004404504410110014104400514510500114500014514100114114114410414514410504510510510014404500400114410004414504514110410114004414100104110504014414114000404151550545055454515550515514415455555545555515555514555555514515554515555455514555555555555555555555555555555551555555555555555555555555555555555555515555555555555555555555555555555555555555555555555551555555555555555555555555515551555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555515555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065421 * 1000000 ≤ n → n < 52065422 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065421000000 52065420991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065421 <= b) (hhi : b < 52065422) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065421 52065422 RSData.cov b hb hlo hhi
