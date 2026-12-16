-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999631
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:41.951488+00:00
-- url     : https://prove2.me/submissions/70c0ed6f-1320-4962-8886-7c8a9efc2516

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999631. Every even n in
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
  0x800095080064d03c985023c05fe9c004e080023333a430807c320f58004408002bd043670824c082d1010002d880a608001c90103a480c80805149004084801c08e2a5f00002480025135c000b80cce1000c008003f104ab508054080860900058880420b72dc001408001e701e76c811a226d180184080045d482c4080180405f0003008015bb009d50800211fb1c00061055e000c608010f1003004801e82b6280054098bdd100001082ee081fcdb0003f48102088f771000050801e0800f0b002bac801c0fa65c00020992c8000c08009554a534080280806a87000570807832b800003012642000ea02bc74002408000590800071072d45000c0812565001b84800c08031ed01332c808a67e9c0000c080570100ee68800e081d1c5000094800404b00c001a084cc7b000310809a033f2400260dc690004093d53000240e620800c6081780700024c80746d64e415ce,
  0x80a4ed00382880b433f300006e080146f015bb480580826029000084807809abfc001e0da3e8009c08154ab000570801a080247900a774803a080325d048318800813afd8007208017bf01a9e480120809efb000a90826808100b100288081920801cb5158754800808022250038d480220800223013428801a85009400040800e87008394800607af4000c2084547b00022c802a085c2ff0001488018082296d000188802208002c506cb1c805c08002f50800551004b5d0004094256d00000c82480800cb300d2c4806c080077901dac480729455c800220802b6900f2048122077b60002a081fe6100008c8048082a63d0008bc80dc0802ba9001d9481e8547aa4000a080380506ac20804a3734a4005404f654006a08016f7002130815e0800125080016705ac0501da0769600010082d79f000840801eace83400060801c73059538800c08082f100336080120800059080010105fdfd00200800aab01201480249d4bf4005208027af00f87080c6,
  0x878e890000ec805208000c52e698080140800fad39eac880100697080012080077900fbc48020037424006c16aaf4002e08004d500b7608038316550003c080005904b84880a0419e98004ac45c14003c080047f0139dc804c3e4b94001839c2c4001a045b5000180a9640005e08001eb01757480b601ff18001c7e8160000e0831a5700088c8048080f63500019480189a1bac00480812c95000424802a0806fe90003e080480801d4100a67080420f413c005410006c0096080ac9d006d7880b2088933f00006c840453fc8c001208002bd01e598800a038a8400362e36f800080800eb14c1a08800a3a11b4002604622800240800a93005ad0802809e6a00008a6ca900048540580001e024c8c000608005a7002b48801806c848007808007e10036b880a805388800342180a002360803167031d6c81c6,
  0x81b27b001a0480a8078ad4000c080f3c100038480540800e17002b8c801e0802a6b005b50806c08009c7036f48801e0a5e94000c080051100ed9c80120d97400098025570000ab2e6b400740800025080002987c4f500340801b4f03e3348042080078b002bc88068081f7e9000128800c3a3fc0000602bad400220806791000b108030080028db74c50806008018fd00a59082120803d7b05292480ac089f25100003c80de70219800260800b230c29fc80be0800067315e7082a608055fd00ea6c807e08002691b30188008082a08b000058802a082d3590000f48058d5c3e40026080033721d388807651f33c000208010e716ffa8808208000ef01f19481f8080a5cb00224480060606a800680800b89016c5880128ef76c00240800265014b4c805a05bf28000c080065b0516d0801e080246700d26480cc838d54001e080b6830064608060080031d012520809a08031c70102e4839c25bcfc0038ce15240030,
  0x30ea8000c08001eb1bbb4080c0080e73d00284080121ed0f404ae080bc410003c08002080a0df0045ac8012122a28004608001f701cb9c802a0823167000138806c0800269148f20802a0800949013a0481b0080142f00888c805a08008411ce5b880060800bfb46f2e4803201dd58002208145f90003cc802c0800ab50b0f5c802e0806ac100225080740800a39009ad88012c7a6a40066080038f215f48800464d2b00006080031d01827c801802ba7c000e793c580042080035b0060bc81840927e1d0000248098092636500003482ee0809c0100044082701a58a0004808012b50e8030806c085570f000058804c0782a0000e0806887013e94806a08b7fb5000030807e08019790e3d3c80260800d012368e8805e01dbbc000c080045d00f3cc812c7fffd40012080006d151db880120808bd500d6ec8014152bc4002208013ff0033a880120806341001c14802a080017502faf0802608005cb003a6480120803ba50451a08082,
  0x805c05000544814a14f8780006080911300020c861e080060dd65d60804205f3d40018086371500004c801c1997c4004e080abd3000348801496fb9000702e4a300008080006504da8080b80809f05006e10801a12b614001c341e8c002a08005fbc2f3d080500804ded001e5080040800755003a6880060e5e0c0012080052929ab88801e47361c0014080060700c73480fa0800e870271e0803c1fdd1800960c1bb4014608001b7080026902165100422e77dc02c808021410269dc8084b3139c00320802fa50aa530804c080683f0052f88008027328005e06f654007e07d3d00360148cb0003008000a7080010153ee91000c539ec80026080246b003764804e446d100084c2d968004608095e3004e84800e08005ab00cc4080300b05a00082080166f11502c800808033410029cc803409ad1f700000c8050080115f0037548060101df400420c75800114,
  0x33c8400480a1cf4009608000a308000b50c3c01002408644e90000488060042a98002c080badd003220801608460450004ec800c0800139080015d01afc50012080013d19fde8802a0c2c640066818fe8000808000c5051cc8801e08001d300c5548042033c08000608064c9000404800a34b91800300802e7f000798803c080feb3000d508006847eb400a209ba00002a082358b00057c801e7f3d10001a08048590005bc804808007d30071d480521ac1a801c8080134923c2f880a2080004f08e56c8660a54b240012080006b080019931be11000208032d10027bc80480800419006a6c807c024cb400de40b16800780800dd5050b68802c080244100694080180806e770015b0800c54daf80028040a880002086a8530000c4800608001e70800655009b990022269bec005c17edec001c8f93c400b02956240022080079f4386c0804e080015dc908c480181469ac00565842d80066,
  0x8007cf00606c803c036d8c000e0806c8f002a68801c0800011292200801e0801655199c2c8050080377f075224800403ba3c0030050ebc00320f1e6800340800c7309fe10802691c8ec03760e0118003847733800902d40480010057108006003685801920800e95002afc82ea0863d250000b080060c779b500000480420803517001540804604d904017a21dd400006080232f1137fc801a118f0000825c6b74002c0725440012089dcfd00008080162ae9f400380c586400180800d010757f480a80820b1f00031c8348080269f01b944820a080005308001e7031541001c086298005a14f8bc00420402f0004a22a1ac001c08011e7048fe4805a2cb9b002a8080007108002a103f981000a08010fd15956480501ad0c40066080074f017f0080645bf578004ea29054004a0860d5500012880360ec4c4005e01ae200012,
  0x2c218004812a028005a08044bf00120480660809b1d0023a8803c080dcc7002b3080240800b031669588022032b4400260802813003ec8801c09f240030e027514011808000fb013d34804e08001cf0233e880122ad7c4001e0de768001a0a309c004e97572800a80812bad0001b8800a081bf2900083480540800c91004fbc806e28cfc00022bd1bfc000208b5bef000028800c03f26000060bb24400720807295000970807808008e1003400804c021378000e08017c0006080034712fec0802408084910078988006d6612c001808019330043b48004080121f02badc801a081479d001580817836baf00014d279b804b40800bdd32ee0080d8080035b68bd70820c9b2d68001c5d0000003801ad70002a092e2df000014809625e130001e09c734001204eeb000060801ea1006bd4813291a140001c080021d0a4aa8801e,
  0x605b840328080037303c9e481c2497c88002408000470800449101c4100023fdbbc000a0800bcb61b5e8803e080521f005e6c804808343630001948072021ff80018080395b019ee8809644e0dc00be08009a97e942080d88bd8b001d01ab310001c0801e8f019398801e08000c7080021d016135006604e690002608b27c001e3000e80046080023b080052900f56500140802f6f00d99480be0801c2d02a2888096080041b008ebc82d803a3c4000a1a071800021c019c005a08075eb000370829808013810876c0802408001a5080033b00b2990032082b7c000c08077b3000224801e08016f71e1c4080300cf620003a08009a300548480320804f490279b880280805cf90002888054080855d004e90812828000072096c08010080eb630001208012b8af640008a59fc4001e0858f0f0000508078080026b080033d006f41000a082a1190008ac800e080c0d3005e30821a080545502c37c81b0080470f00467480500804963001b4c8042,
  0x85bdad000074803405f6c400420246a80068080490d000ef8804604746c0032631e28001808037ab0107f880a69e6e4400bc0df3b4010e0870ec100003880e20804b5900fc84805c0805b01000d84805a156e18032e080080f03606c806e0875f89000080800a02c094007e0816cc10000f0805a181d34000c080010f13bb948026b58808009a035d0c0134081a53d0000bc80f641287000460800fd305915481100fe614005208001c1b572808014068578007036c58800c2080098900254c82040800527005e0c803a11b0c8002a080083301e00c80ce072448010291d50400be03c198003c0800463044010800c8ea9b800660800295288ef4801a080549100623880340805b4b01b990805a05dffc004a0800115080025708ca39000a08050c9000a74802408010af00684c80080802da1002b94805e24e76000d208349010008dc80260801faf036fb080ea,
  0xea8a00012118674008c08000f102c62c8058180bdc007a01c54000580802beb001b308008080019901b38080820803b03018dec803203e6a8008e082a0e30000b480480800029080003b08b1ad01705f2ef403a6080552700054080683dd6900372079054001c08047cb014dcc802481075c000608006f75c760080a4077ac8006a08025310134ac8020080b98300021480de0854389000068801c08966cb000030805608028df057fc4800a0828ba700009080180267c0002a05f64c001216a598004e080011b01ad9c802601f3a000180801ead0ebf10801601b1a40018146424009808000b32b28fc821482ee64034e08004271b5d608168c92a90006e080074b00367c801e08027a701b54880660800cf101408c80b80b6ab4004208040250253c881f2080d12d001d6480020a4470001e0800e7d042d2480d60b5188000e07c3cc003608030fd03b9e0801e,
  0x8001a30988f88026080023b4e62a4803a08011d701b5b8800c15f360008c08071db006c98801e08096a900f58c810c74a36c004808005fb0ec9dc825a2397b00028ac7220005c0801f010008088042096adc007c0724bc00500800287080028d015de501de2149b000660801b310201cc803c0e5c7402340801c8b12e43c80e0082008300016c8030080004307a6fc8082080002f124440800e4917d4009408039bb00071480600800e6b023a6c801e08004d50121808002080003d08000f1061905000a08002ab01f068805008000e90141688126187774029a0801b6b108a88801c0806d7301c8f080186298e000120814d53000b04809e04e080002e0306b400140e67ec00f608000430800293154911002206bfc400f6080006d021a2080ae08021a109119480c20265000034080008b080050906100900540800cf1001e308036095ca4900000c80ec01c1cc00040d581c000c0bea64000e569cb00028,
  0x80017f084804801e0829bff000a3880b401bf9000140800529272e88802a0800925061ef4808a024e60012c08025cd0d523882d408409bd00006080440b4d4800a8269978000a17427c00480804a5d03a50c800e0260a800420801e070072ec8004312eac008c336bec00120804b070033808142052a7c002405f76c0108cf65f400c806dc4c00d20800c91018890809c0801b47001f18808a03bf44002e08019cf006c18800e080115f012e0c8096a32b80000408f22d900004880240800095021b70802a08000492b7ba4801e080023318e520804401edb8063c120ce000060874b73000064800408032e90032c4804a084a4e5000188807c080033d08003d1018301001a0801ddb037d14800a041f88006606cb4c004a080d549003ad8800a08002cf01c2cc80300807d4d0008948012033540004e080f7bb00024c819a08049df0007f08028080021d08006c50089a1003c0800e710110e88018,
  0x1c20c005409c973f00000c801404168400d0080387d000654805408112a50033b4800e51a6a000160806b87004e84803008016930018cc803c0800241009fcc80720809fa30003a8805608001070209b4802208055a9021258801eb247cc001e080024b0b55f080420800c77008ab480562088e0001c08047b1000e58801406494000280800509022410804486454800460804ac5027114806608054df01e810800ccdd0b80024789150001207be340036080120d008d60808c0801885000ef8821a0802c0f019e2481bc0313d400ba0803f0d000ca880840873e710000608008081ce7f000190802a1ce3f4001c7f2c54002a0806c5b00075080d808005bfad58c082c008001cf0832408010080026903f12080200802ce1030020804e0800f470245fc800401f2e4000808b394006608007e100416080102025c00006084c6c70000cc80141b590c0046080238f001080801a0e9584001c,
  0x7041640006080a3a90001e8804208f63cb00001c8042242e30017e0800125080061100cdbd002a080a76f00222080260863b1500014c83ac0214ec01c457de44003c76743400240800295018fc48004081a63900048c801e0801bd70174f080360800f950039cc813203b220007408017cb018128802808006cd01f518805a085be4900003c803e0804e950009b88042a8149c000c0801741022934802a08167050000b88058080008908003470323e900120802ae300ac5c808408001070146f4804e05db7000562d8a040006080023303e558815c13fc60002e082ea1500063c81a002aea400960801837001018813ecc2d0404bc6e8afc008401a4a4003a01b648003e0402d4004c08002a10096e4807208001f705409080240804787000cd8804a08004fd01c52c801c269ea4001e08017f3055e608002080019108005ab00ad9d00520c7278003008570ef0000d88024080399b012630800e0815d2500089c8010,
  0x80b8f7001020802aa0754401ca080746b007df880ca0a5294009608007eb354198801208000c7019ddc805a080bfe1001560807a1488f4000409ba5400740802b3d048a1c801e119cc0003a08019790ac76480182263ec00200800eef24b3fc80220800a9f229a58805c0802e970006e0809408003fbbc4f48805601dcfc032e08026690005d0801e01df040072175ef0026c1280f8003c08013eb001dc0800603cbb400220817f35000270802008009251b5ed080a60211ec00980244fc002e207a6800420860dc002c08a267d00001c80ae0801e250138a0804272f16c008e3000003590b00802608128a500315480703cd32c001e1b541801700f4b980142080049330ca8c8014732cec001c080863900330c804808005775b755c800208006496d46c080fa08286d50002f4809e080052f8b99d080b208005fb0cc9b481860804325026820800208000e976e224800c,
  0x8000a70c34b0801208023630027cc80240805dd3000ccc807e080068301a748820c100000b881a7080586f60000020083134b0001c0802207c7dc006005bd640092080069d0035488072080919d00077c81de08000e301e648801eb30e74000808001eb7349d4800a08013430056b8808c98be80000a081a16d000384802604c0a00016087da7900003c8170104504002e460ab80308080013908002ef00cd79007c2eb69000aa3abdf402a4080181d257a9c80080808c5d006c7c802208009f50501c080300802ff9045060802a591ef400320803109002b7880a211723c000a0800409073e9080260cd1f23000004801e5ec37800b457c9a0006c05cf08009a080240b06b67c80540750b400546e26a400502edf84003c08137f5000314808222f428034a3b2924002e0369480012080242900a1dc80b0348a9c008a08006bb2168608048a5e2d000b8,
  0x1116b4001a0803d7b04f9308010896430006e08003df0a2b84801e0802b550709b8801e0800bdd00204480127b3118007c0fcae004b801e730001c080013708006230174d90078a103b8001e3d4fc4000e080079f05a2b0802e5f73fc00140800083080062f0354ed007002d474008009b997900001c8088080075100abb4803c0804859011fc480ae0800b89011bc8803c080be7f001d7080200f37f0003a062ea4001a06d408007c10fa1000200800a3d00479080180803199009fe080060a59ec005e0804ded003bb88018080cc4d000be8805008005fb53744880062ced6c00363021100018b70860000c0254d8001e0810b7d00034c80900802bf90769dc80400800427398de481d608e4000240798e8002b2080c61300019c8052080019900ac08801e240b940050080acf100238c80183ef9b40004080146b000d7480c01ed5fc00180808465004cd48042,
  0x3dd60005408006831a5ee880040803a1500f3f080960d2fcc0042080155f238bc0803c0801147001578805008a4ed30000e8804e0812235002df4809c4b4c4c00a201b2b00124028158006e1b71fc0070650454004408033ad00e47c80de080986f005f1880d6080bc8f00770480e008016e501f0b48174292424010202cd7001181d60400012081333d00029480fc6cc3cc0066100cf800e0038fd80084620cf00028080051772f240810e0800607a59f9c80180800c95014b148030054714003008000b3027f24802c080016100a93480300cef84015403dac400300829d0700012c822a0802c6900346082704bc0400078881ed00028038d000020082b400048080166d003f1080a63fbff4001e2c1ee800428c1aec0024080474d0003fc823c504cac014208000fb6f9ba080d8080028d0294f080ae9eb0440018,
  0x8c082f000030806235a64c00a008040870012fc80e474bdac003c0804eb300069c82ae05da30017208047bf04af9480ba1635780062081c05d001c94802a03fac0000c08007b50889188148080587b0100688032080059f03ec9c803008015c1071d4c8018248914004e110f08002204fb84004a145b50001690caa4001e01ee8800aa08010fd0e5a24816001c83c02824cb5100062042ebc003a080204715d308805008007570105b88016065ba4000202ce78002e08020ab000a14803208006234145d88016080139301e264803e08000950b0840806c0d8f3800c408001cd040f2080208d946001300800c0b7d99408026083c4400240801867000d1c802408043a9000d648166080043f007fc884623c72b4025e088b31b00007880320802479003df4804e02b718004609fc58500000c8020ca2d1c003a08002690479b8805603506c0006,
  0x80001d08004cd0b33d100448f8e58000601cabc001c080c6dd0003548002080206500566080060801fe1004ed4805a08009070042e0802a645914001008a89f100006c803608007276e4480803808009890182b080240811a4f003a188046080064706c21c803208192b30001e8808201cfec0012080804b0003f0802608003010c76648016080085300361880480817a7d0003d8807e08245e100012c806e090e89f00005080460801d1b000a1480480806e8900a43480240800a61047f648018080066507a6f4805a022c3801a41530c003bc0ec678029a100a4400e2ace63000182f7de00032067d2400360836f0007008276830002d0802a080078d006864803801ecd4005a0800e2f003bf88016b87a5400ae0299d0001e061be400560823f6f0007a880840800133011600802a08012d100895c804607e960000e086bd6700004c800c6a8344002208018d700c1f88008080394d005fd88064,
  0x8012b902bd3080640801fff004ae8801e080024b025d1c8020abe9e400640cdaac002c080122900aa84804208214a900090880183db3f8004008003fd14a378801e0800ae7266034805c0802f4100679c80c6080549d00c848827c08001c93f2800823a083cc4700013481b0085d0fd000104804608207bb0010e0802a08100ab000174801e080788b0003f080262cc37400e4080017f0177448004cd758c004e32fc58004408000a7021790809c02c8880040080c23f004938807e0801079256e2480302242ec00020800ad901da088006591f64000a0805e8b00f348800c0804b6d000a80800c187db80030080060d011fb880300806859002c88801208038a7001944802a03ec1000b617dbd400460806439000dc880620b3344000a0807de90005a080180c01b000500800a7f0911b0806a0a88f40018bcb3a4076a080009d02763882b80813ae30004b880040800b51148740807e6f9e1c002a,
  0x80bfe3000130817408027350326688016573864003c08244f300093c8008081195f00067c803a0423000006b3346c00ec03f4940360080082905054c82a60a6185f00001080160206dc0026080012508001df0fb8e9005208002c50afefc805a0800e574206c08024080006b08000b3095e99000e080050b16157c8006080063d27f830802808000f1804a80800c027fa8000c0808a230003f080260804e1d00646c802a0800191010ff0802e0ab57c005477eefc0006080031d4466a0803c020058007a0ca6b7b00000480300802135001964801632c298006c08008bf006db08036080127127066c809e08003cb070c5882b80804ce100eab8802e26843400c60255f0003c08000a7040968802401e51002820800ed1006b9480c008196b1001e6c800608005fb186180807a024e14003403659400d80820467000084803216d95000042245680060172b48001a080a7d70084dc804c0800f95008f3480b6,
  0x8001fd475ad4805a080c1bd004ea08028080010f05f8508008242840001e08008511c73d480480802753057c64802803056400300801b47018a748054080990d00017480300814905001314801208000c108b128802a08005fb08006c5002b45000c0800a490ca8e4806813541c0016113370006c9b70780074899170000408002dd007c988042080042d1949948036b523d800060804e17034a34808a08023590120a8801208009f50035ac80661818780056d2b21c03ba0cad9802be080a10b00485c800aadc568006808156800640a78e000320800e956114f4801808032cf049d1480344d88cc0012083100001e15ad64004e0839f07000168800c0dbbd0001e080078b00597c804e629418003c08004fdc71dc080800800083078ec080360bcd5c001c09630c003612a650008a08008dd00429c80740801bc51566bc8022030c9000846b2188002c,
  0x802303006eac800239c8f8003402d6c0006c18b6b8001808001f300e8c88018080dcb7003e8880980271280022080160900180c80180aabd40006080015d189be8802c0820fef00058080421a2dec00400805efd00221480d8509d84033c0800b57002b1481e63163f8033608002e301cc8c802008708950000c48012082f6470003e8801e01a914005e8b41c0006e08002ef07a26c802e01dad8000e043f24001c0805ebb00027c80447a146c005e0800fb300a1d0801a034c9c00ee08021c1004f208054080052f004f9880120800b8d03bfc4809808024cb0749cc801e080017f05028880461d9ab400029794080036080063d17fe9c802a0800ef9005cf880d00807ef70049f8801a080363b0039f48030107a04001e0800dd31f2e78804e08cc440012226df8012405e560017ca2a28804c20800c779af564809a09f450002425e8b8004a,
  0x800cb51766c0822008000b303d2008018080179f0038108056261134009644bd3801aa380f3c01360235f801d01205780024110510006008084f7000370801608296a700018c80620802aeb003b6080a0252f60002a08017e90013bc801e05b23000840db97800322b90dc000408001250be50c801e08033eb001da0805a0b235c00021320b8001c0800c25013ef080665cf364004e0800c0b0029e8800c080473900c3f083c8082cd2300016080724da0ac008a0801fd3084508801c08c7d15000090803c08004c70069d880721a76b400301a8524005c13297c00c627169000040733f8015e10bb6c0006080a0fd0037a08048107dd00030080006704763080580800047080074b0685810054080240b001c3880120849cf900003c8048080094d0092c480bc0802875001edc803c08000df080018d28b07d003c6e5d0c00fc5b692400281c9f8c0024,
  0x800cc700a55880a203f66401960d5f48063e08084950004b4800a1005a8003208003f5008dbc800679c538000408000292d96c0801823ab700008102700013004026000429bc094001207fed800060235a400240810ca90001a4804a0827f0000608022910532dc801808022b7001984809008018b901fc2480180dbf7c00a808001330136b4805a037780003c10af68002a28f3240028080004708000670378e50062080003d05dca0800a0db81c0102080134f321df8823408034e10205e084ec1a3478006c080183b000c30806202621c004611dae001c80804645001ad0803297bdc40042631528000c08079b1013ff080060807e6b000c74802a02ac10000a02a8dc000e1e220000a608450b900003c800227e65000420809b45001db48006268160001c0847273000138802a0e769c0074080204d00e3e48036,
  0x80030500feec80b4080046335bd44801e08001b78c93308036080958f002e3480465df348001a0800e6b009fec804e0d3ee8003414226000142c87d800be020094000e08b5537000020826208028f704fc1483aa08000a708000ef15512900ca1000065410fc48068080a0db000b24819608116bf000a088012082d47b00090c8012083042d0000f0805c0801393001688807e56bf64007008043c7004d1c801e080061704cc208078080079f00bc70808408032f9008898800808007b50b0d38806c18f040000c0c05f80028080105100d81880200807e050018c88006084055f0002fc81da042cb803522d33b4025a080071303b200803007b560001008030cb000a80803c6fd368000208176a70001cc8016080004308003132517490014076bd00034080a81d000318805408003f112fc60800c0800dab005208801e0800fb50fcfe4806e03d630005a0800a49393bcc80b208003550561d8807a08135af0008d480040800c317ad5948152,
  0x802fb3001c4c823a08009710789d0800a0806a070002c4802c0800ceb002114803c0813ec005208035bf051e88806244fd8c002a536f30002e125124004874ca24000c08010e700930c8006080160f000b408008080064d0b2ab0803408000530ae858800c0814c63000510800608002cf0edccc802401df7c00800805fd50032a480a083a00c001a083098000608007d30be81c8004270ef400481d202c007a07bb90002a10dc14002e2e13a0000e08201e9000494803a082b03300009080d208003df133164806c080158305328c8186956f28039c080051b5eec308270080025900ab308014080ff070008d8804c08045d9037c50801812360000381ca1700018080185501166080180803bad00043080420802f4d00610c803608517e10001c080e408008f900b7e88052080872b00213c80782edc1c00123e0940001e5caabc000e09031b1000058801e080201d039fac809c,
  0x80220908b518801a080079d07a58480fa0800053041f40806e4dfa4c0024043dec00060802923004010800c080003d1e059880480b9a5800064abdd400e844658c005a0d7d18001e3680f4000c0801fb501f6d4801a0800175080038f018471001c0801945023928802c080177b015140802876d9d0060002a510005a08024c50134dc80360759f00074080127d007838823e08030d700d2cc803e0804135003b90801c2953c8000808030850727b880763ceff40048080029581ae0c802017d244004c08017ff000c8480140802c1703719c804808000b308005e701a0cd003a46e9780024020a600054080c2d5001998801408006a103abd0800425bcd80014080803f0007a0800c0800239009fe8801e080008b045cac80600803401005c6c803403e0ac000809b0b4005e081a6bf001308803c080f319003960804e048984002402a654003e080002b0607c0c4ea0801cb702af248104,
  0x80023316ed64804608050b70033d8802016f9a8007860ef48005a08065ad000664800a080199908a630801e02211c003c44ab3400261c99d0003419087800c606ba54003c080036d0075b48038028c0c00100753cc0024082619d000ec4808a3fff7800b608147310003ac811a080d0bd000a4883ca08001b10721a4813e2e42080096143e44004e121860008608017270e91a481ec0802f7500c80c801e082a13f000ac0808a421ad400300930f730000148036080364d010a60804e0811129001d54802e080116f02db588024445e60003c080181317bc388006080074f3562a480a48aa5a4000a0800337023340805430c1f80078100218006608001a5080023b0ae7a500da1fe50801b0080029302ad78834c08007c90100b0823a0814dc7002e5c80120a91880008084c8a3000118803408060f500072080840ea3180036020ab401461af1e0001c,
  0x2d4580046b77914000202d3f8002861207801200801f010010988014080014b08cda0801e0801d53001804806a1800007249b108014051218002a080315d000e9c805a3b34e0001605769c001208027c100fe108054080065575eda88014020e00006a0231cc001e080c0d7003cf080021bcdcc00d005229c00c64b6840001e416c4c001e4452480086d0708402be08561590001c0808808019c701671080ea093549f00000c842201d06800580800f310038b8814c0815f91000850804808025cd010dc0809c02dd48001c08001cf0a1c1080240800e090126788054039660003c56bc68001a080052f0e5e6480040496d4000c09293c100003c807208000b5080028701c7d100c222456c007008002330853a4812e08181990001708006050b94005e08136f1001b4882960812c8f00181c80ee02e7a000ec08003b9004e8882820801e490010548048,
  0x800373777ea0801808006d90048f08014275a08002408000c54dd8c08004081666d00055880ae033c9c001a080899b000508801c08dd5000200385d0001c08045e30280f88140080e053005d38808807e2b8003c14c13000b005bc100468265040000c035488007e0800313005e4c800a08053f30006188012080018503f5f480a414ea2c00120b0428007cb8b810014008002233a5ad080d80801159446ba0806cb4c68800100800b8d313848807408003d712e300801c0a5888002a037cbc002a08001b10acaa0802603136c001208000470798d080160801db7158394801408006df005b04801c08202930001ec80fc320244001802b37400600801273101e2c8018080089f001b9c8012084195d0000a8802a080198100599480e6a9aae8011208009d9019c7480720800905008f4080ec0803517080488810019c33801b806eab8043888f9b80030,
  0x8007d3010838800ca62130001c0800293006798802a0800d2d00123c80ec023b3c00360883fc50000e0807e0b8744000608332ef0005a88024082c5f700023086340800b15004908801a0800dc901024c803659b0b800400800335aceb2880a2080025f080038b02262d032011c0bc000a080940100057080440800a1300272880100230880032080b66300013c8054080da590063d4801c0800a9f011e2c802008016d9276e54800a085254700003080020801a8915d37c801c08096a700122480380df5440022080006708001613d3081006c0800083180858800208011450035bc801c456bf4002c0820831000734807e083a2650000c8803a07913400980815bef0001cc800a5e7d6000200801a35017960803408175e50011b880186285d8001829f358005008103630005d880c43652b0021208000e9080051101379d050a0802c5700c578801830b608015453b260009e0800355021944802a0977a610000108034080098f0671588024,
  0x576070000408089db002e98806c15bf7000da43932400fca023a4001c08087a100021c800c08016070a55f4802611573800581b8b0800de0adcdc00d4080575f00d63480100800407080052700d26d0032080052f0371f080522d12fc01c4080133701501c80a6080189b01c9c880cc08004cd004bc080b6080031d026d3481ea0800025b1810081080807621002730802a01ea14001808108af00194480260bd82000061dea3c002e05c1d800080800af30ec7b880d80d4608000c03a2a0007c09bf44b00001880260c0964004c08137e10003b480680800c9506cd6c8010080fc37004c8c814008015412f1a4c80ac080d5b9000b7c80801781d400700c437400f00dabec00ea080a04f00184881d408294c7000600835403b2c800140800aab1229308004080014b4548788056080430700149c802ea18920001805d150001e08007b501edec801a0800685034a80803c,
  0x79644009608003375092e0811c0a7ecab0000088154038a0000743e177801b6080019908001fd035ca5003412e97c001412050c004008009a331de5c806e020d40000408002a100e2c8801a080124727b37481c00803cdd042d5c802a2e4010009208011ef1206ec81840324fc02900800a3915e86c806008229c700017c8004081ca030001148038bb5f1c001e048c100016b92a3400147a44f40016080fc73001050803008000e508000ef00f9f100020824be10000ec811e0802bbd04ecf080aa0800151036ca4816003e22c00f6602eb000381000029134ce08006080013901fb44803a0800fd104eae0801a3ff38c00b2080035f008d4884344eede0014a0acacc01680f32cc002208001c90440588024080035908005ab008c710014082e6800160800611026a84802c85709c001e029ac8004c0800d1f088ef080ae08038d700054c80b0080634100427c804e0812c6b0004b88084,
  0x80051525491c805c0984fb5000014800404854c00423ec5b0004acad4940010080109100111c802c0803e2f04c42c803a08009e31bc5708030080003b04fdd0809e68f35c001008000e57fb0e48024080a05b0005648014080019100f5b480220800d2d529380808081d480038252031404ce08001f319cda08068080062f0c4790804009843000240800359005fe880e4080130d00cd80801408015c50044c880ac0808d71009c0080180c429000183e44200008055cd000540802519007d98801c0801ee3000f90802608005cb08006fd00418d006cd612fc001e08077d5000310805a080025700c5ec800a08004e1002ef8807a0801b7f006ff480e8093ef5300000c802608021b50087288432080544900df1c815c2af21400105f262c0048a6f3ec001e08c910002c0c17d80018cff5d8004c08011e701dbb08096c10ca4000e080157d001be8808249335c003208014d50025a080ca,
  0x52b9f0001e0801ae305fa0c80c6080006731d6888008080081514c4688012080130d06f10481960839cb30000a8813e09ea2402b2091e4801fac14cfc0024020414001e080055d004c708072080b69b00a694804608012af154440801a08084cd003134801e2858f000540f9cc800100827e5100028880267b82dc004c0803b110028748128b665dc00780f505400224e16e0002a8382cc000c080170f001044800c02fd2400ba4d5b480032080025707cb8c801c08d2cf700005480500313b4004204be7800420483dc0066081abe1001bb8804e080085926393c80b20807121000a38804215e4e4020c077e9c0066080001d0beeb080520811f0500044480300800f071e1c5c8032080153721108880fa8f91fc005c0800dd50023cc80be0803d7b00126083da08552c00ae08078dd000830800c08003df00521880100800133018768800205c5540010,
  0x805a7f002454801e1e2238000c08001a500dec080e40837a99000078800212cdcc002a0427600040b6d72000366144fc000208007c30c0a908072080052702b634800a043c0800fc08007cf003fc0803208e2f3300001480a808065b900d06c805e01fbf0003005dcf0005419ccf8000808008212cd758801206697c00520809d6100021080626cbbb4008e0801b7f000c90802679ad7400464b1f6800440801f49000a30801608000bf08000fb0390e501e20841fe70000408006080160904c9ac800c9f3ae40576a4bdb0011a08052c70028648054142d44000a0705c0003c080161500262880a40800709050d80804008007e100d800800619ad24003208002f900c37080220801a691ed71c80243fbc9400660806857000ac88030080020b026478801a5c5ec4002e39cee8005a08000590d6164800202df1000123a4044003a0801edd0134288024,
  0x8023c901d0b880a80804067000918802008003733abae880a0080122b00aff8811608013c300b72c808495125400b8082ae1100009c80201b484c00c60f2df80040080079d002868804403b920000a07b174005a08002ef3b3e68801e080030514805c800c25baec00020800419010840803aaad3e40008080006173657c80040801cc9001b3c808a02dea0004806231000380801b5516ada086e21e8a540008080004f04054c800c094b8c00160800b89035e38801e0800a6f004fbc801435e964001c0893b2d0000e4805a081a4b30005888002080003508001b104918d00e228e51000320809bdd0056cc8048bde384002e080136d006a20806008342d90007e0803608008db078e048048053fac0066301878003208012fd091b14803a08000c70120c0803e08084910010c4800cd01914001e3a19500022080283100129c805c08008ad07e02c849e0800aab042908823208006f7019dc48060,
  0x8cf9b0005208010af000e9480060800f0702a600802002d640000c08b50210000b8803a0800ac1006aa4801808012730014348026083aeef000218804e01a1440084080094900ecec807808067310070fc8240057f2c00b4080cc0d004b94802e080076100e0a0804e037e84009c348c24013809d044000c07c89c00260208280028753ac800c671478c01280673ac0202345678001808e8867000018802008016bd00285880b22acdec015e0462b80006201ca40004c22c8c00020805e690008e080240666e803840800b932c0dd080e8080031d0057c0808c080245f0035c8801c0557d00008085a84700026080100372c00008080398306ad5080520800bf500642c801a08012471acc7880584c0908000c080f8050000f0801e0a73dc00662bb6a8018803ed5800240527b000a808127010002e082c8081014b0059108054,
  0x80195b01479c80d20524100096080279d0007d4802003ecec000c32f5ac002408020e300239c814e080bee7009bb8827e51d6b4003616fa2000120800f9502648c800c07e8bc004243cba0002a082b5ef0008a48046981b400006080013d08002cf01140d000c577344012e3e3740006606092c004e26d628004c4cdac0004812fcf0001408033b900093880720bf3c49000004807608024d7017cb880bc0800d8b0035c080e408006fd0038a880d6d2fdbc006c080159700920480c80830527000154800c0803979054ae4805805ab7c001233bc2800780981a8003608059d100053484fe0800161079fe080181758f0004203564c00c8080003d0504c4804801a7440028080011b080013d0d305d0026080002f0b045080363f4a3c001e08000970800191124ee90012054304019608001f7064068804abf48b400a8080653f008aac802855277400aa,
  0x80007f1b9990804e08011a7009a74800c0805975000da4803e0800101094a8080b40809145002098840208065ff0082dc803008001750800509014045000a06ae60002408000710c81d8803c08000650341a080380845e7d000370801e2f56ac00a0080015b049764801e080009d080041b053779005408051710307b080428b3c740192080036d00cfd8815608031db004af4817008ed2e3000044802e0827f350004808038080881b000bb080940811f8d002fe880420fad9400381d32fc02d00808e690005548012080274d000fb080a817fde0004e0800167508ec48036408c58001c033ea0001e5b57d400bc08066e3003e9c80283e01240056023b100040175530001494c958000c08004bd6abfd080d20815f290004c4810208003e51b5ea8802a08006ad008b24801c08006f702f3c4810a42ed680094080002908000df69fe4100480c77700024080ef1b00034880e6080010f569a1480820801f3900679880ae0a720b700000c8234,
  0x8005d1012b84803a080006108001150366010020080c8dd0010c0802e080d891000e1c80540807f63000a2c805a191718002608073c10018ec80160af710003c080018d0283c8801439f3d0004218a2ec01d208c48a700001880380803437004ad883520801db315d7f48116a7a068017e279174006c080771b00aee4801a08006d9159b808054080061700e2e88028065ef8005608002ab00749c80040f9b4c00023b17d00016171744001472fd04003410fe9c008a03960000e403982800c808002230c2fd88148080017f0bc1a8816e04fd64001a0266d8000c0ba550002a0da06c00184284bc006a08000a3552fd8806e080052f5c2294801e147e8002104af96002fa05159c001878a5740048080336b00d91c8022080170f0010c8803016d958008c080076101e5b0801003b4f0000c08004c74ee9b8800c041b200078,
  0x8000652e5180804408a8e110000888006080b17f00185c808807298400e40804d410007d4802a08001e700e4c080a4081bb5100134880fa13746c00780a4361300000c801a535660001e854cec01f80816f1b00221c8060080040f025684800408002bd2cf064800608002b301662080140800af39c55b880a80a2f26b000008805208177df000294808c08005d51954c4821008018d90021bc8196044460020403f2280002046cb400660806a7b0010288004080028d325e0080020803259000d34800408004a90035dc80360806023003fd880140816a150001a080466ce43c012e1a43e803a603705c001208001b11cc4288024087a8390000c0802c08001c100e0a8803c7facf0000a080029300969c8002084fbe90000b8804008005db4b5808803208011ef013ef48006044288005abe8194018a01b1e00084080003b175f9880da5fb5ec0178033834003c059c1c00065ce590003e,
  0x8008bda06c8c801491a6fc00121499780024080a5350007a0800a0804fd900cdec800c0800f0d2db16c80320543d0001c09cf33f0000188084080566b002fd08026080368b000c5c80880800fad008a9c8050080008302764c809a080245f0beda08084080020b0236b8811008000b51d5a7880605ed188026421719001fc0801c8b0aa328806608079cd00d5fc800e0816ba900025080120f464c0076080258d00078080a8080ed07000990817607704400a208005c909310080400801297043980800c0433c8004a3fb62400a80800fd90803ec802402c32c006a021d080038033158001691437c008408002b308c0948114080fd0d0001a4800e1ee980006c193bb8003a080006103933c809807993400821f8000035c975b1801540800d2b00eca0801e080127d14e314801a080078b0262d080ac082b4a7000348800e0809a570011d4806c42256400840806467000254802e,
  0x6b9940003806ce5001441000013515a888012062d7c0048081325b000e5c802abd64c0000a0b130c001a082f02d000118801e080279b0f409c801653db7000c60800269c5970c81b28be22003240801d7b09339882f408002ab08b7f080100a1c700126080063d00296480180800b1501ec9c801e08007b503a938801808211a90001f8800c08001b108002810469510012080e27900573c811604fd800090080125f007720801c08012af043c98802640c054000408ce14001a080252700082080040804723001188800e10b964002e08856250001208026081990d00019480060827bb3000178809a0805e390032c480061643b8006808491cf000158801c0bec8000780816baf000c30801e0b78f400a20803497007230811a08003f1004ddc80b00801ec5000b2c803c083d33900008c80460814f15002aa8804a57ef0c07f602e008005a5efb540032081a2a30003e0800c0ea578000a,
  0x98c158001808006fd53597880120829da300006480120804ce700052080460804031010ecc8002080103923d6b0802a1ba76c008e01d5e0003808007ed33013080f4080112d0afe48804a080585d00121c801008012cd007e9c80120804d2701407084080802b6f0062a0800860d0f00016517b3c001863489c00380943c4000608002397b27f8801c19f2c0000e15af0c003c09e6cc00a67a42a0002a08064f9005e74806209c33d500000882ee044aa4005a3a4e2800360801df9000f0480a22204f8005a0972a401960614b80012080033b06882c803c09ec94003208008a50041a8800a94f314003c081a98100126c802a04c4280018d17588005a02922c034208010f10017a0807e01d97c0080113b0c001e033628002855ed68007e08001f308002810177550048080050300a53c818612e1c000480535500078,
  0xbd6b5c0006081e2390000b08018040960005a08009c707b33480040800be910ead480087aa724007613a47800321071d405b6080351707c8a880120729e4003e08d568001c6d0980000c08004c102aaf8806804cad800400af3c8001806f708008c05e870002806b88000120c510c008601ecb0005e080023308002bd00d4c5005003d3840004080373f00a95c80146bf98c00240801f75002d448036081cbc5001330807e114ba4005e0804a23007c08824c08002f90396c0811a4ae0ec02ae3a7510033410000711c01588020080010101aba8801e080521900044c805208133330001f88020080060d184118804c081af5f0002d0803208012fd07f3b480520800943001d5880084ddc580078080069d002fa88034080063d0080a0801408005510a9d98802a0800b2900731c80060bd088004e08036350057f48040076104002a08007c91a61788068,
  0x3d60d0008a02f5f40016080176308bbf080980801a2308eac0804e080737f00080c803002ba3c00fc1f5464002a7e07d802386d0a88000c0853f5d000090803e08000e9267c5c808a0805e2d027520809c080611b000568837ec9b08c019208020e308f3088004b48280000608001d3080096b008cf500300553ec00241c89e400b4080035b54db9c801a2565b000240805b2500b7e8803c080095907a5d0801cbb7d7800020265fc00b4081bb5d0019b4802209d42bf00001880060850f8f00012c81740803841004ddc806c08000c5080017504e8f500a4080c473001aec82920800443007470818c08019930024d8803c080007117c040800e0801bc5003964800c26003c004088a8bc000e04be90008e773e7400900800a7b00555c824002357400420800373113eb08020032ad0002a231424003c080065500367c80b2080961f0002408014080013702eaf8806627ab440018,
  0x6df1dc000cd4892c00840830c110001748080c5fe940042108908015a082961d00008480c806729403f608022910cafd8805a08010bb025d54802a01c520001cd251a8001e07659c002c0800607028664800a080036d3a6c808056080064d7f762c800a10000895dc54080180d5c300042080074f026ed4800e46ce7001ec08238690002c881fe0905a4004c092fd4300003c803c08003fb0065f4800c08156d7002d0c8006083f5f90000d8802007280800ac080064101137080bc08021e9050938801c021c6000480f627000080801c730c7300804c080800f001638803808435e30000c8807c68bb0004208d2ac001080801a2100111080540801727069f188042a6b7bc000e663c9800400de348009c4b3450000e02aa7c00246f3f2c000659adc00018082616b00059080780800dbd09302080700802cb3000b40802608010850032bc80a2,
  0x803b5f000ca483b8064f2c03929e49d0020264875c002a0809cfd004878803c08007450988e080241f9ed80020a856a8000a080152900381c8012080006d0b5c20802a48369c007e0d1070003808124bd0001a0801c0380e800320279f4001e03539800060dd95400420212a8000a89d02400300802267052254800279e200001848211000280d1580002008001c1067840810c346ab8019a07195c01ba080052900618082d203a8d401360800a1f08cd90802008286670006b080c40800d2b16c8a88054080071f43fe008014080caed0010488010080067907d3e880440814435002e308010080ac39000d508014080036d04dcc880540824f550007c08018080705101825080640481c8001a0d52a4011e390ee80008080a31f001538800606f47c002e0296a00012105e7c001a08059e30007888082080336b0010d48264,
  0x8091f1008120803c06464801061faacc012608016d90901b082ae67df2c00481e2d4c00280807295000624802419b744005a0826d2f0006a8805c08043930335e08030080055d6f0f8080be03e93400a2080092501d4c0802c02d83800f41f54800018080016100b370802608086b3008854803a0809ded0035d0803e4c7264008a086d0f900010081420815eef00279c80261934b0007208003ad006e2c818408006ad002cc482e408ed69b00001482ca3add580058080132d002178806c1717e000126f645c00380829ef3000134800a080035906e1a881020805a3b00060c801a03f380000a08ea7d30000248020055c1c0022bc0fb8001417f440001008028130041a080c00800239046020814a021a8c000c08005b3023cf480a808000c14c488c805008001512f776480100800ce501b21c80ae0836df70001c88066080047f10c02c80080800925a2d5d480600801a050040cc8054,
  0xf1d7c02b404b8bc00a647487000143912c8001c080019904f6b0803608000bf0482ac800c0828ca900048c8008022f64001602d5d0001a0801d99000e9c801e080003b0404208096080018d04022c80840acfdc00ee0800359017d9080a8080025715a440802008000ad083680801c173e6800360c6bf40044bd0a4c002808448610004ec803608006d3008748803208029a7003c1c80dc0807b2b00b6f481040801e0b0418dc80dc0bc58c0026082e44d0000b08012278ecc00a808445b700007480a63925500180088edcb000030814a08017f305b77c825a0822e31000c5880400800a8101a8f8801a2175dc00820806a07000690800e7f735400106292ec006c05cafc009208019cf0031b880b843207800500898a8005e08002570072fc810a080112d0014d88064152370013a082a1e700084481a20ec1a8002a339a4400800858ced0000648012,
  0x14bb3000b60800373004ba484920800a85013220801603ee5c00060800a491ac0e8802a080244302f7848012b3d5d0000889cc2000703eea4000140800c9d01f748805a080ba170007e4801e0801a2d008cc880be080170910a2d4801e08000b5019050824e5d274400160349980026674fbc015408021fb00326480803563ec001e0f40e8007c7efd80000608017411ef2dc80060801229223668801208007573ec7e4803846d4f4001e08069890103e8800c04948002bc08126ef002aa882960351a4000c08007456b48e4803a104d30000c01d418006c0307e000c8043730000ad6362c01b81c331c004c0d494c009239a930000a025254001408626630000748042080026526c4b0801c08023e300de7880560801c8d01f45480100245f400fe2b9370000a06df8c005631cbd000a23c1f3c0334,
  0x80051500e4b4849a08002a100b54080520785c4001205ec6800d208004e1209784800e080335b003e98801c6a7b800026088d48100008c80180560d40054cd6c6c00340800a81a9941c800e073178003c0ca460000668e174000a0236400008c17ef000180801f67001300802e3e7f5400540804f2d000d2c80080d7c6c00580801cb507526480180801247021b1c8062081d393000118806c0801b7f003310821c0801c2701568880180800139080033d06575907fe0800337178cf4800c0800ffb0033f4800a03e3a0003e0800b9901ea0c80120800bcb011e40800408995d7000018802c37e3a00046080090520ec148024083ec3500033c801a08033ad0010b8803408010b1013c50803c022a28008a0800f5b1eae24800e02a60800100801021013c68800c01c0b000480800ae7048c0080503e82e0007e080221b05558c803c797624000a1a08380018080048104bdf8809c,
  0x80048104382c800a7e96a800780801dd70af7288008652b58000c0273b0002e08008e9021e94802c080c49d00013c8042049e58007c08094690016e0802c080244101469881ae038cdc005c4e820c000a0807883000d208012080a3d5000fcc807e08008a503d140801e03141c001a08007610d1e70804608284db00030c8032150c20042c141788037292bcc40064080031301dc7c801e08003f1418020805c028828000a02ea34002015a5440018088d140022080700f000ae080329309d4003a47d678003c08083530002d0801228dea4001a0806bdb00149880940801b3b035010807eaf91ac001a58bf20003c04bc88002e1c5d2c00140800925074414803c5518c4005408023d50007fc8018080bfdd0005ec8010080485b00615c8006c99348006c0811bc900387081140800d8b004848804e1bb16c0024080036d00a05c82e8,
  0x81c5df001910800a0941d9d00002480200802a5f0008fc80160807eeb001b908080084cedf00019080360808bdb0004b4800608002ab025c88800c0d68e000340800043080042d056809000e107c74001e32e8a000721d279c0016080017b011550804a67970c02140808c530002948002080c691002bd081aa05f51c05b007e12c001e3362a0006e4d9d4400100807b71016314801e0800e0900ef88800c08000ad052650809c081ad590001f8803c0800a61007020801e0844b2500006c800c080074b046d34803607a0a00032080016108002f503a18500060800665002e908018cec3c0002408014bd0011a880300800eb9013c788004082e3cd00009080380800b7b27266080340800305139ae880aa080863900652c801e08006cd5c8a7881c208117a9001504821601b1880022082a8390000e4802a3262200054251268001209dc08900000c814a08002235e6980806608106d9002124801a080008b0791808094020d4800ce,
  0xdfbf0005a49073403f8035974004e37c3d0000612ef740006d5ad08006c6d9060002808049df0006f0805a080243d001b548056209b70001008322810005108054a718e80038080becf00396882b80800595124468821670864400180800c250098cc8010080de4f0011ac8026033800007608e404006cdb53c40006200000bc226b0803c08001b108003b301bd090026442e34001c08fa0c000c026e8c00420800823b28b288042341b2c00081cabe40024080031300d7448066093df0000c0800b3f004e8880dc080801d00102084d003ed80000a170d3c00140682e4007c08011ef2efadc828e0807019000570815c080143b01c09880182a67080014521e600036087da5300013c802808123bf00221481140800f59002154801420d4cc001c07f64400265dfc50000a1ed2b40002080432700f5088024,
  0x82b5d700084c80e4171aec0048189744009c0236c4011c15707c03ae08004fd0a134881aa02310400c008054d10343c4801e08168ef0000e8802408005b302db008070080003b08000592f742100ae080085900237c80d25e85a0000e26f0a400ae08003590cbd28800a08176e30001d48024080150b060294807a0802bf300a118803a0444cc008408000d305148c800801b0d400a628218000c6080010781e0f48032059d70000cdc5388000a34212c007e0800cb5133008802a05a954001a0809acf001460805276dd9c019e0800b8d052e00844a040c1401b80ba3f7f00000480340962f4900000c803208017d500be9081da30422c0028216e04000201ec5800229d706400741b50e400043932f4000e08004c1003d48807c157da0007a080015b080030107544d000608004a3006860800a08021a100989480a808001a3058344803e680000274357ec058,
  0x80006708000c50506b9028a03dcac000408098f900cb1c82c0086362b000034802205cce8008008054c5015478801c0801279000c60801a01bbec000401a994004208029e3005ca080bc08005a708005e7005b89002e08026690049bc808c0b80b4300000480be08003710433988036080019103cf2480a82691fc006808002e70060ac80360800d4f00f7c08016118c4400c60800301006cd88078080d2a30005b8800e2b5bfc00700803bad0008f4803208cf52d000038803c0801d23067040804275ffbc0124080e431001e9c8048d354ec051208000ef20fd408006535d3c00167c6c0800023dd2dc00160800a990286f8805008002dd1116e8802408001b1070d50804e080038f00ad8c81da06f0a0004205cf8c005208001af0152e8802c0855e6b0001a0807c08006c50a7958802a08020a114d624802a7e990000120802f8300713480480800fa116d28c802008085a5000a348094082fbc004408002690a18c48070,
  0x80039708005a7003ee5002208098830060a8801431b010018c0cc8a800dc08016c301824080480bc970000608003550aa25c8024082913d0000fc8030093517b00000c803e227980001c080083f005e08807e0801c450072b4812808008dd002c14808a0816bd30001e881980806e17000e388210023a0800420210a401f20800f4f19d69080fc23b8680004044790000c080004f08001b105bd89002a0805a9d010314804801e1d4002c5aec9c006a061e7803200313e8004ea1fe5400060741e00004088488003c080015b01fce0804e080a5a300369c800c0803401000cfc808a08005cb00ceb8801e18b51400e4504bac022808017cb000a8c80080812f910000f4803408030cb004fec804408006df5e028c802808002650a3554804a023020007808161b3000f108010080055d80bb30801408028bd003cb8803408004430627008030080142124cf60810407da8801500800305052dd88100,
  0x7f4d9800d0484e78018608101f5000a148096080fc430002d08026d3528c006011d0d400360801ecb006028803c081005d00386080245b274800f60841423000064806c0800709be3a748006080d393000478803008024cd013168802e080146f00c354804238314800380b13c800ae3f47d400d00800a9308223c82d2080337f02853880be0ab954006201a37800100c9f48001808003ad33751880262e8fec0076019e9000a2212d0c006e0ceb3000843fdef8013c0807589003e70806608003e500954c801208e9899000060800204bcbc00de0802c9f004b208052081975f0000e480c255d1b8016819d3d800040800139127260807a08070330003f4809c080214101304c832a08002f50213e080760802da90007a4802405994c001408002b30874ac802e08020270c9f1880b40828b2f0003c080e06d1e000028080064101cdd08012080bdef00057c8008,
  0x80f7f10058ec804a0a7efe7000008820e468f240014096d7dd00002c800a08000fb080021d0cf601005601a504003a80682000240802eeb00f31880240800377d2267080e6441b1401f81d215401726196500068080191b0201e0800408467870001f88014094370006c128f680232027564028a0aa1a0002408015b5000b38802a080c7cf0006f4801e0801ad5002be8808208098c900549c802c0808d9b001c94810c0800833004dc480200ae88400220823035000330804a070a9c0034306c24003c08000a7037ecc809208008230210e8801c080024b080031d013bc1003c08002950800883007ae9003e08008690046b48066080446f00830081ea03abb402ba0801de1001108803a080a0c9003024803e0805cd100039880280805d79014a78803272bdd400400806c3100b64c801e08006b90087d8805a0c549c00420800bcf04236080260801f6700f3a4812c080428300872c8034080432703d6bc802c080227f013bac808a,
  0x80065500c9c880ae08015830053ec8042094952500003880caa9e0fc016808b81c90000b4813e03d9f8039208007bb149a94809408008cb2cfd6c821001fd3400200801369096f64813e08000890206f0803c080230b0444b8801809d5cf7000008801c080006b04e1b0805408009ad005178804231d1fc006c51cc54000208155f3000c088054080003508000611657010012080fabd00181c8006028130004624447c00900853e070000fc803c168cfc008408005290052a4801408000e9080023303dd2d04e608223cd000a70808206033c0272080109d0943d8800a30d5b4000e0aba657000008802e15378c0006080229f136b9080488d3ae000b008d3951000040802e08098f50001d4801e088a8800062cf6dc00840a9638100000c8080d5b524001cade974000e1c93c000c608feb5b000014808a98cc6000340516a8008a0806f0d00327c802a0f7cb0003c0808f4b0002588036,
  0x839b770001e080080814e130004f080100800ce30ed330804e13599c00305f69dc004818000132d450c800c080008b01ef848006080092b0021c0803008658f900006080423235bc000615bc10022408001fd080057700cf9904a808002cf005118804a0800175013b7c80240a3e440046080019908bdd0803016c1d000361bffcc003e082dac1000358801c9a329000e45c80c80012178854002c920834005a0811a73001b288030080010d49a8b8811a086c6cd00002c805208004810061e0800e9f620c004208132970003808090067720005e0665ac00262200d80046164acc01ce080ce4d004230808c080012501d578848609ccd4010617970000560ed784005208ecb0000c19c15800a808004c7019a28804a692da4003a080228702d540800c0802c2f04dc28806e0805b7900209c80182399b40054a8f77c002e4b17b80050,
  0x877224000e080427300eba8807810a128013c0805c510037508206199fe4004808000f1080014b0224850022051e10001808034910144c0802008033d3062c00805e0800de50076a4846808000a308003010db66d00923904d0001eb14544000c85a3a4003a080049d270978806002a2b801d60a3ce4007608000fb137d3080440801f0d00b8d8801801e128008207eec400380fbaa40046080002b08000490630d90080105fc800fc8cfc800018134950008a0803c53000404800a0800199021498803c080127d05c7f0803c0255d800120aa24400e608000a7080018d02343904bcb1b8d0019208104cb000d3c802e080008b080051b020c1100301129b0001808004d50345c080080c6a7000180ee78000043b9538001e0804f07000804801e036300001408006655fa36880040800c2f2d14d0808007a35000a83fde80001008040a3000420802c080015b0597088034,
  0x8538ab0002ec807608002e302ea40811011f960002e36aadc005008006bb005a2c802a084a261000050800aaeaa4c005405d42c00420808021001d1080186947a0004a080582b001b5c80166c02a0003c08329ed000348801442928000301000025c755e081780cb490054206b60c0094a709dc00c014f85c003c08f2ecf00003c80260d1cc0002408cc38b000088800a080f69b00060c801a0800097052f308160080077900c3308008080262900b360807007770000660800251009294806855dedc00060418a800820802d65087054800808010fd1ef6bc811408000a357500c8096095aa1700001080049693d8003e080011b00f4f480127066a80124080102504320082720801ae31c369481027b488800824a916c00d4304364008e8f62b0001e08003350069cc80500808eab000af4805208012fd260a3080302caf90000c0801e250382688042,
  0x80749b00176c801608437350001e080500800101243c40803408031a9017208800208007c916612c805e08001fd0082388018029f28005c080089f0e2610801c028f9800300800955003b888096080011906b9f48032cfd078003a30efdc003e0815d130013888064736950025a0819a270000d48096170ef0020e03444c003e03e968004e9d73ec001634a85000260807ce501387c802813fc8c00a20802795000ff081164a64f40042080006b0953008060080fc001743bd728008416d210001087a2300014080ca9300237880220802149004bfc801e08001d3080051700e11900a836e988001407ed7002c2084462700026480d20206b8003208000e508001671bbfbd0016080001308000b32a9e29000c0806f7d00b4c08012080159b076ee480482ee95400620b7bd801ba0801a21006f9c81880800713008a2c81a208017ff003300801e080035b00b30480080802ae300233c8084,
  0xa605c800120806253010bbc801e02f788001e0802c1700dfac803a0809133005d18800e080c95f001d44802a8908e800a6081a0c50001a4803e8c73b000280800025a29d80801a050dbc004001d034001292ecf8007a08004c7055c24803c083606100032c80421c6c5800220802395002b8c81320bbef0012608013eb11e44c8606277218006e080021d080064900b3b5003061949c004e1fcde000300801fd302998080042570e80030509ad8004e10b6540078080103d00c44480382c8514004208015d703612880760836d5b00015c80140806ccb000aac80660818827000ed880ea0804f85002ec480061acea8002a0800ab50062ec806423423400141e3154000c05464c0004080438b00063c8084082dabd00038482841bae7400ae3c4958020808030c70349f8800c080003d4d3be0805cdde32800129554fc005e4df74802de,
  0x80026535453480060800e8f03af2080c20c0784001e08078d9012820801c1dd0780062dc68740004080ce7d0008c480420800551002e688018091d46d0000188072089cf4001a08032f3003fb0803608013810c501480225d36600078a803f003fe081eb290009f4825c08ab7c00180a926c008054112c001c18000072bdcc4c01e0801b2f00f1f8809c0506a0002c1f1608000c0ccbf0004808004490103a0802a080597500547c804008001f7007674803c0552fc000601b1f8004a0800e5708803c8054080090500b30c806c1d1e9c0072082accd0006b0801002b11000960803e33003714856408006cd063024808408007f72ceb8482c619e6380028120708001a097d5c0052080000d67f980800c08015b5018e2880124182b401260800101020658800e08000251537c4803601c690001008006a1009b7080420801073022e9c803806d98400a2,
  0x1779600008093310002a0533a4002217773800540b36d0008c390308069a080011508001e702334d001e0580c800921122ac003a033870006e080f9e900145480585d29c400aa08091c100019080720806c73000e3c81501fcdcc001608011a70ec2e080120800f7f0095c480260800833003d708064029cb8003610095c00080800779001fcc8016080176300e70080500801c3301ca6080160800665002a9c8042080e08f000690800c0708a800fc9251a00006080016112dd4c8008223c64004008091510025ec805c0e6d7c02880801979003824800a08021c1007188801408000e301ed0080ac08005d10078a8800808010731098b8805a26188c012c56551c02e208000d3073f7880048adec0001a080150501ab1c803a089f6a900004880360800125122d24806c080059900c15c803c0804c0d024cfc80c878b234001c0800071084cfc8054080723b0023ac80c0,
  0x800e710feb8080a8080d6870002d08152d90564013c08026ad003e7c82720818103000190807008003b90094b0804e083a90700030c8008081284d0006dc8016c4f8d80048080427d001ae880f206aad400a808001df00b924808e080247f003378810a0800e5d078f148016085fd470001f8802602d2bc003a0800abd00b628803608006df0c099c80a861a9f4001e08008a5047d60804a079c640114086cad50000dc812c0e9ffc0156080243d00f9e0801c01f33800540800aa9001800803c080010f08006c500ee3900180696480074080008b080048103c2f100120755cc064206b5b80030045c580016080018d02145c80240800f07005ba48048936834000608001b708003e5030be90048cfe9280084778d40002608001a303657480642648dc00720800397086b088024080220f003480806c9c81d8004a0817cb7000134804c0801d990940a4803c6e1b0400720800679016860804e14c79c00d2,
  0x8021e901979c802a0804db30033e8801c3d4f10003c08001998731c8800802da2800360673b4001e08007eb0085a0800608001c10282bc81d80b8374001a080c101006050800c1a53880072a6544c036c080038b04b884801c09595e300000c804802f79c001208001fd02cfd0805c080018d5fa9388028081cc030005288030080329f02f86880380800e1d0f4228807c08000f10214e082cc63b2d800c6081aa3700018480a6746730000c021d68000201b7f400340807c6700084c801a089f4a5000028801c0801e0104b600801ec3a2fc000c080067f0800737002b5d005a0801aff00133880fe1e91f4003609d694d0000108052bae58c002608001d3037360802e121c1400a80800089649a34802a0298200006080428300495c8020080f5510025648016037ae8001a3952c400160800a2100616880a2325e84003802ba0c001610edf800480801e13024df8806c,
  0x7eaac00220810e77000228804a5f9ffc004602c41800d2170ea4000247444000a860df90001c08001c9018ee880449df69000d808011f541f980807e08c239f000014809008051250030f480220801bd9005d60801e0800a130061ec800608050fb000e5880422000005080006bdde32d003208053fb0194b0806408002e329c68880da0800b5100af0481ba08005cb003c00806201fc4c04981d0c3c015c081228f00089c801610b10800724fb894001a0439700004142038000e0800c83001ebc801c0800655003cb480120800b11001f50800c0800b65004a88800c0803623037f208006a2da1c0020080567100067c80848024d400340defcc02f411e37400ae2f20e0000e08011470f895c80480810b9b0001048052d2b07000321391bc003a08000ef025878811a0235ec00f60804f2d03a5188042080e875000da480a40840b1f00007483d6080003506d9208002,
  0x80232910bb9880b40848f070000a0805808036f7002e50807e0610d4000e06b668002a5cef040034199764004e0800035080003d6db0010008183910007008001eb080029306801100500801b6b0032508082080274d00198c83f60802753044280813a0809397000c0480e8081961b00021c802a09693850000188030086ba79000168804819e708001a155e04000a1652700002082d1870003d48012085f0ed000238806a2cbd7c0032068d50002208000fb08001010a7ed5001408108af0000f481060800eb90016f881ec08001c1952800800c2f10180014145fc0000a0883440050091c44f00002c807205b3b800483c9cb800480805afd0002c880a88f91e8047e08021d700ba5480cc087ac4d000054801808277cf000084807805a59400140eae5400240804b1f02089c805a0802a8b04f6608022080275f000a748002c5f0f8001808008f50722c88004080139f000c60802c080110b0024c880de,
  0x47978005251c4ec007808007db002b74803802cfbc036c08002d701252482e008002a5028b54801808005fb005b44805a7517e8001a0800d2b0027ec802a0801d9f1587a081fe08019310040648058058d040008343c9c001008062fb008c04802408011391290e4800c428034003c2852c4001e08036cd003d50804e080d4590005648062c8a610008e0e31fc000c028b9c00080ef81c002208ac7cb00001880b02f172800b40812af9000280804807bfd000060e125c000c0800ed501d77c81a808000b308002230dc11d011408011f50d454480a408dbb400240e8ef4000a08089630002d08068081541f0001608036ad5ef4007c87dd64035cd3e7fc01780822a710003b480380816c8700037c800a1d2a10001a28dffc003c08053b9008da4800c08017a5008dbc80520800dfd00a99880260907b400420503f80024042b900024,
  0x906e40030080006b025cec80124fcb1800740400c0012c080015d015538802208077f900095480180801dd70023948006080033d36d0c880025cc894000a041eb0001e495e1c002a080b2c7009fc08098080033b160630800408289990002e880b408003d70076e0802a08001250115bc8168080013301539c804a084077b0000588028080010f020dd880080823fc90001d88024025240004cdaae88002428000039a0ce0c08a2b7b14000c8365bc002a37da60014c0b61c31000008816c02d270064a0685340034131244001208031390074108002080148d02033c80780800305077a4c800a073c08001802fa48001a08016550035fc800a08000950d7cd0801808385cd00006080083dca90004c08060790002e8806e0807267000b0c805a081c1ad0001288082077094003e07ccb8002a0802e2d000554806a0800dd503684080900805f090070e080ba0801727002fdc8002,
  0x297140006054248002e27e19c00020911c80010080c55f000a08809c0806b0500024080ea6b379c02700802c3501116c85160800551005d60801808001e703b6d08092080357d0027a48010080063d004344801408016f700319c800c08064010050748042abed28009c08009c70048b0806489f298001408003b3136880803c18ed98007e08002871aa2fc800a08000ad080026501c909005401f5f000147f10080054039c8000186f47b000640800869025db8801208c2f1100003c8026080085900be1880420648ec0058717bdc00305de36401220801fe71732c0806480bd580194080d9f1004b10807208007db01ec7c82760801709007180821601d21c01e68cb2f8004273d51c0040b174c400240800047080028314da45006813bfec0006af35e000a0080e8af004b608030080008b080037303b941003830cdf0005e08010730054848066cd6d58004e,
  0x2a4bfc000608010e709f750802a082a209000dd4800205b5f8013219fdbc004808067e5013d4480dea5e9d8000a02255400320802ce9005b70801c039378001208090df00084c80180807beb000444801210ffe0005a0800a132dbd9c802c576d34009019a02c011205967001880813b95001a0080046b8128002a08005e7528ce4804a03607000280c63c0001a088c0c006c0800455034bdc80100800419004284803c0801cf303b72482e202d1080524021670000c0800107080045d01b149001806c418001cb3a7b000206d38d0000a08002dd5fc694806208673d5000088803c08006bb002500801224bfe4000a08011690048a8801208005812db3f480660808923001158803201b5bc008a080062b0050e080160835f9500021c80500800463065e3c801801d464004607a358006c5fac0000306f306000e4080092b2cd10880aa,
  0x37d4000c008000c508f34081dab7093c0018061074002a0806949000d9880840800035080042706df810044243e48005401f5d000540802eb70307e8808208002b30308c4801e0836a5d0000d880360800eed01899c80b0186d3c000c678f2c001808054c5019bdc805a0800cc7001d2080540800b030259a88138080010d080077900fde901de1af30401102ab3a40072081a1730000f881d40800c112757a0801e08f3ec0046089e8ff000018802019a9a8000a03e99400a41472bc000408030290171b48092290750005a566434004008004bd2e1874804808011d146e1a4801813e5dc00cc0fe82c004e906708000e080049d2e49d4801c0aed2c004811a3540108170934001e0802333000b288002082d793000104809a054f00001a08003ad359314832402c57c016208015d71f21408022080008b08002810af495006608002bd064e90807808000c708000e503e0410012,
  0x619eac0070080080f002bd4802a2004c0001e08000e95935d4801e0808fad00019880380f43d8002e08001e723de64801408022f701e914816ca0679400860800f0b009f7080fa0801021009c2481fe0801ab9000d8080021a047c008a08080c900546880460800cf716aacc80062736f00038080492b0273a08060080064d0159a0805209f5f400bc080c0b3004fc481260ee4c8015a080059f008ebc806e15e9380054afc00001c6033b0400020803eff004150801608017e906ab3c804402d4c40004422934004208135f5002fd0802a080c41f00017480bc080834d001234800c33c97c005804473c001408031c3035aac80540267d4011208023b10038288104080179b009e608084080276b03527881da044eb4003a080106915e6d0801a360334001608006f101581080a2056454023c043054004c08006d30283d4808408079070190bc808a0808b07000d208030,
  0x2518dc002229b308017c0802b4b000d10800419a538001208020e30007bc80b408009490173f480b408001f7010374808c08010c10ad23c806c0800137080035502b565049c0829a40158149824004837eddc01500893b6f00006480222b1b68007808025f90039d8804ac0557c00346562ec00140880f4004608005090040388026753724005408089ef000284802e08000ad01ff08800c0fac80003618c114002634c138001615e37c0042d37fe800440800329028e7080061c72dc002805064c007208001917d943081fa16d44401d40807e670035a48046869388000609bab1d00000c80420ea918001e250764004e084a6630000c0800208031450027f4802e080a0d90005a0800e33bccc0094080094f001b24801208002930df548803c0800049138a8080080800bfb001d3081f60800cfb484a7c825a11a3d000e808028bb00f3008086,
  0x2b11c01f408320930005d4805208000d308000df02fdf1000e07f1540024061d8c003a080431f0184c8802465f070006008043e70478b0815801fba0000a08011d7026b1480120272280020023048006a08ceac100003c8002080349100b93080600d9a50007c0fb7a8001e024ffc00bc0e9e6c006405dda4001e1739a0002a082d20b00039c8048ba7eb4006e080151707a5608010260700001808d53f7000030801201c4dc005c08007eb0023248030917a2c000a08010390b4d80801e0a680c004802d714015208147c70002f084bc7e20a8029405add00028032520003c080d0cd0003a8806c080040f021ff08030080394d01f3b0800ca27d88006c082dd9100078080200697c0001c036b2800320932b830000148004052e9c001808073f301547480140801607006b2c80100411e4004e035ec8003e,
  0x8c5ce400040800281027cfc800e041e40006a08000f105f2d480180804a0f001efc8014b04de4000a08008290418808038364730002e0801343073974801e0d5c7800bc0800a21b43a00800a02fd5400421031e800a873924800c8086f8c300009880a201aa7400360802fb3005a0880100871a730000a880b40802eb10009f0807e01d484001e080016fd6e8b880b40851bb90002d0801e0803191000834807202973001fa0800445003c1482e208013d5001a78800a64d484001e08374f50002b88020080021d02ea68801829c708004e6cc31400a008017e103cbac801208001fd00d3688096080013703591c8002080009708002f9043019000c080163d250bd081b60942a4002808040a90119dc800c081157f00138c801e0d8e40009641c21400124d8110009c311a480048080003b080017f216679004405c92000360800c41017e0c805a080327702870082100802afb0017208292,
  0x8001fd02c92080760329ac005c05d8cc00702e56b4017c081a5790000f484380240340102080188f0cfc10806c1fbf98000408bea57000030804e080392f0015cc800e080b2bd0009b8806037ebc8007208003ad007fc4804008005fb1476248032082351b000790800a080298f0108b48060080cc8b004a7c801808009fd00165c802a0c9798001e0acecc00b40802b8d002f1c8008153a94000c080919d0008fc80ac08028f702058c800808046270003d4800a614a900018080135d004a408018080ce93002e5080c00df1100072035ea400060800be90079e080180801a89003c30802c08001a3138338805214ce2c001e080083f00ebc880b4020fd000323c7594021608014e7003c40800401fff8003c0800fa7025740803205d8240070080010f080038b01953d006602bad001f40806c3500209881e00f3fc802e2081534900071c800a080010d02fc1080d202cde40014,
  0x4a384401320803275039a38822208406db000354823a080c659007230808a08805670000cc803e01c36000240800cf1018e9880280804a87001428809607b96c00080800f2904da2c800a080149f0031688074080205101eb5080644cc1e8003218846400062f0e1800a80816dc5000788800c0802e7f000f508028a2396000300804adb0405c081b275712c01ec080548f001b8c818ca516940064084f0b700029480080800aed5c369c80160806f4d005f2880620800b5d0df334834e3add28007c08001f301551080961181dc00060801c990036a880540800a7b0020108042db82d400a80800c6d00e70c801e0800bfb41fa60801a1b4da4001e6f72100070080021d00f4b0802a1a1b64000c080038f4116cc801a0800727018bf08058080038b030d8080182b70d0001263d4f400c60809a2500042080980826dd7000eb080161ebdb400a2080111502040080680804eb50066708048,
  0x80100f023a3c83f00809409000c3c80380804c7901e65c80103b478c000e080c277001d78804e081089d0005cc8006080010708001eb0a2021000408000fb080033b01d65900320800443092eac801e302a8800880812c5300208880deacc8e4000e1719b000580806b2300f4e082580803b9f00099080420827c650006fc8072082f0690001f880380805077003d78800c0800a9f48454080a80800191011f9080360801d3f04c1cc802408089630021c48072080569b00f838840c0800c7700144080f2156274001c0801f4b0127bc8138080006708001370e426500e608600c5000028809009d6171000008801c01a910001208617b30001a48014080017f188c7480040803ec30009b4801e058800000e08054df005e0c80540d3574000c0712c400c6812d68003008007450033b8805e08000c501b8ac80301a8b8400d8080b6b100020480f208057b50002f880360800f4f16e974804208002a10800455007aa90022080059f1d39c4801e072a98006c086dc0005a,
  0x82ca950001ac802a0801f9702e8d0802408007bb038d388030082ad67000068800a5ff55c008c1eb92c004208916f700005880100800829003d68800208001850b630c801c0223bc007a08133cd0006988042080dfb70002fc8036043e08005a08001b105ab44803a099b1000860802cb3006584800662e468010c0308a0002a0813b7900056480da0800bb9025b8881ae08001eb00866480560819f850020b0801c5d6828009e026f84010ea1fcc000e40800cb300d258808e4bdaac01ac06e24c0252931220003c086faf3000068801e0833ceb00088c80160801a7d0172808078080085f009f30803c080a6cf007a8880067ef6e4000e11ef10002808001df00afe080360800f95003144805608012372e41288058024078001a0808b570119bc80700800d031c983c80b4962cc4000c08085630009cc8048c884dc0026289f7801000800bb721f7f8803808013672c8d6881d2,
  0xf6ab800b809d368004288a4b40002320110003c03051800a80fce18049c24fbd0003c08003732015e880620800b6f0014bc8004111ec4003844a48400100dfa940108080040960b16c82c00825aa5000ee481c008003592159948008080673101136c801008badc001204a4a800020806fbf0026cc803601c628001097a3b800060333240014030f5c001e080011b00f93880042c0490010e080025f08c36480800800ceb0017ec80663d7f08008814df48019808012970024488002080e3d1003c8c809a0803be10141f080360fd98c0408055d34000e0801ad5002338801e2d6d0c0268080753b01181480ea0201a800560802063000c94801e080002508647080b4080007f3f5048800408182470000c08044061e9800a204e25c004c17b0ec000cad4ccc000208022e10094408018078df00036,
  0x80035511f92480280800c9100b37c80ae080a4ff0079b081aa08001bb00ef7c826609b1dd5000010818c0802a1d00987880221aa47400c80800445005f6c80060813ddd000178804268272c001c08002cf281cc480bc080264b002864800a0800c6102a3f0802a0805d1700791480200800c070070dc80c4080061f01dfc480720800dd50f3090804ebce6bc00b60800f43006238802e218f7c00bc6a2e1403ca08003470270c08020167600000c1af0d80058080074f0141188012080064d002a84802a0811be70021c082ca54b454017a4f23a8001208019b5061b848026080282100194880182f4e6800240800dc71bf190805e3a8aec00261ff798004e978274000c0804945007e7c803c46783c000408d6cc0038494b84007608056b1006a38800208002e31530748012308f300018080004f128920809c0208b80004293760003c04bdc800569ac9ac002a,
  0x78edc00080800061080006b0e5925003a080028702c53882a0dc14d8026a6f90b4006208000430ee510c0840801b4f01970880a2645d54001c08ca21300003c8026080002b66b0808006080107b034ce4800608011a727b848801e08002cf11518480040ab844500000c803801daec000c08020ab0b855c8016c6d5f000140835f03000088800a65b71c005405714400d4080804b009e0c80a004b12c029c0f32d4005206baa800501d7ab8001208008dd1f5884800c01bf94003c03e5940048021d640042844ca000040818e800480b15b800060800af102f5bc813a080052901ce28801c0800581009ff0800c02a3a800361078bc00660800ffd00384081f40481e80046080001f161dcc80c2080015d0277e881b6b6aa3400164ceed000ae080396b077184801a0800095504aa080180801ca3001e70802223b7f40020083ea4d00043c8018,
  0x17bb3c03365bc44005e4080146b0030988094080230b0ee77080069c1adc0042080007108001390486c1000c084711f0000a880200801d71001168802208005db0069cc80020802a89009a60801e0873e5500008c800c0c530c002a080457f007c5880240800503014410800a08005ab00461480545498c4001208007c33cb2508006020154000e08036ad0005f880468f8f74001a0b3ef33000008805409a64000422e64fc019e080061705f980825e097ad401300829a7100098480421b77a0007a080040900413c801208033070568188034080cce500492080dac9c6a40046747ea000180ac9b00030b82450006e01d4ac001208000e9010cd0802a08013f9037b0480cc9307040136080350900bef880360801337065a0c806013d604019e0801607005e5082a808006fb010a8080043da95800020d0f9c0006053cc8003a080015dc1d6348020abac340004,
  0x8000e90324d080280800a8b1321208014080093506356880220802735056fc480741ac2940090043a3c02b68e4940006021c300001e114684001a08089ff00a310803608256f9000364811e20fa7800303a4e380044080146f045b0080641623a8002caf12600006081423d0002e480180801b83009a94803a080079d44dff080060800de500498c800e088eeaf00006880160804e3702426480500b30a4004c08029bf013f74811c104af400f4650afc054808000c1029144800408005cf3ceebc8060080023338c8a48020081cb25000a1c809c69a98401b02490640064080316d0035ac80860810337003880807e01b56c003a081c3930009308018080cb630043e080480803071002310806008004450040b0803e080003b080015b03fb3d000c030ecc002e08008ef02efe08030080062f0e25c08020080061f0c71008046255b34000203bd1000de0484dc004608000e34d5908807e,
  0x820b5d0016e08140081a7e50008e080baae454c00040802875037fec80aa080005908003770809b1001c0800d8b7c0a888030434c58000c046e60008c0800ef9002c38801e08002bd03ebac802208065b90006d880300dea68004e07fc740018029a6c001a1e16a800ca56ccac00f80800a93b7acdc8426031228001008012fd089868806604509c00500837cbb000604803410206c002a08006bb0e7cf08030080164f015990808a32b2fc0066655350000208008a56d86dc807e0800aab1db4b08078adfde00034106848003008001e7013998801258244400a2080159b006270801408001914d5918812a6d7a840090515fac006c082103500128480022fda58001208000ef02fd64802a08275c500068080163c3834003c08006d30ac9d4806e6c8600009002456000e20867d750000cc80620819f7b00024884ea18e37c001207b9600038,
  0xab755c00ea1b4ef8040c05c580004e1636d400188e3ac400a80806b8900738c806202f1e0000a0800c9529f274807e6282f0000e08000590d732c82fa080396b000c808016080074f02ace4801e09ac0800620800071022b14801c01b0cc0006112b300014d502d8002e0800151160134805c080094300f854806608006df113b88805a28b14c00d85dda2c00be08001bb00f7f88066096da4003e0800a750141a0801e082d0a700088c8046082d56b000a388054082ae8d0000908114080480b024618803c0800f5b001a10802c0800455004b98804010000710294d880260800281006964802a08007610343a8803a0801c130cc9fc80cc18107400420db858035a0808ec02de08038d50023f8800c0865c0001e0c060150000048078082074100007c8042080069d0063108012080059325cb9480a60801a8701a0a080aa083f5cb0000ac8006b13140001e1bee640052,
  0x80e78900238c832415dea400ae08007d30553f0803c7d13e8000408145ed0006308030384a50000c08005b38cea588030080011900cbe880200b8208000a050b74001e5e72c8001a08822eb000034802e289008007e78f4ec00900800e950f221480384eddec002208008150800829001cf9004a2e4b34000452ca7c00387a456c003494fdf4002008b5ee5000034801057a3bc00360800c6108e0388008d57ac8012608001eb08003df033305004e0803c1700e71080a8080020900f28080040800a3d272ef8801801f728001e0800053080009d0d503d0048080253d00099c83660800de73fd1d0816808009439da76080c808000e3079c7082b66a806c004402958400780f555400c408010af0b904c80ec3736ac000a0800355200658803c080010d0d7b80801a0800013462d64800408001f3008274802c080197900178c800419b0fc00200801a8901b874801808004e10180a48084,
  0x800f5b5859f8803c2b007000040818b59000978804a0801db713607c80420800a9f2fe430801808048130042208016080004708000b305184d005a080004308001cf47b801003c01ee88006808043f90014d8803c0840927000040802408009eb003c28801208048e5000a348060a54a540004cfac44004a894ae800346249300038080a57700b86082640342680138080098904424883a2032fbc0006080020b08002f501c0490046080089f00288c801e0a6d10003215d484002808000710685ec800e597380014809fa5000088ae120001e08001f30a300c80460344b8000c080013919b000801404e4780010048e88003c9c1a4000060a6b0c00260807a7d0081f8802a087ef0700013c802e08008ad4f873880b40447f0003608047a500f45c810a033ef000640451c800140802a6b0037a0800a080e9e7002364800c0a767c00964be7a800263bd83c0564,
  0x22926400660802b13000e98802a080028123f3ec804e080366d04aa9881540803a87063e10803e080acf100178c80e4080398b04870c802e080076d68415081740959e801d0055228001c12861000bc4325d8017a0426dc001603c7f8002c043d20003a080067f0c978c802a080010d13804880f009544ad00001880e04caf9801861ddb54019e1407b000a8d0e760000c0813d47001e388012217384001ccb9eec001e600930003c0800133091db880180813ed30004f8801a080064100d0cc808208000290eee90c024471858015008013070017e8802c0800dff00421080220d8b7c00062e2540004a082bcd3000194801008002ab0065948018a81be40038084bd63000364801c08003d108005db0097ed018c11ba7c048c2ddcbc01384c662c009608002c50ccfa88060081e143000078807208005775e766480180800a57016824808ca2f3ac002a,
  0x8002930072c4802a459320007e0be085100000480160802f09002508800822281800040634e0005a0800dfd001f7480a813e00c00020802f5700d49880700812fe50000d880120810769003114801e08004430460f880300802e0d0048a880ea080475d00999c80360801613002538800e019fac004c080c181000f8480140c3ac9f00000480040800851006ec4804e08007c9c65fe8805008001f302b5988066258a04021405313c00fe080300d0058588052069b7c008c064dd4032a08011ef011dc8802a080013728dadc801c080003d5b020c801e080079f005550808a0a48d7700000c80565a4df0000a08004cd43493480720800167098598804a13e76c0124080007f1f005c80720800581032e08802a06318c004a080024b0124f0803608001a301a88480780e92cc02be4409f800c00800e87648298804c67d880001e0805035001b84802a023370001808026c90266408030080c2930055e08026,
  0x26d584006c080015103212c8012080004903a9108034080854f00bb0880120e0d54001808036b9000f6c801227399000441665b8003c0376f0000a08000b31e059480480801d99008bec8026080028d2df620800cbf7188003c0800c31001db080ea0845f23000484806408005ab0d485c80ba08000e506a2c08078080260500645087d4080bf5d0001f88042764184000260bba0002e03e9dc00180804eaf026c1c80920d73f00040085d1eb000030805a06e0ac005008029bf002d2c8012080024b0347388072d07cd40006ca4ab8001e40b104001206422800186316e8001c08000a308000c10189c1003e080dd3500091c800a08031b103ef70801263edcc000c080cee30019a480982aae5c003a25bb70005a08001611c4c1c80784ea6440030092da2f00003c8206086b5d300004085a62523a4001c07f7f40026080f79d000190801c08013ed01f5788002,
  0x3061c000c080046900a154801254abf8001008011d10157f8800e2b44d400960800f0d002380805e202f44001a1059d00024080038f067d38802201ebac0032080326f04a620807e1e34cc001e08021e50883a880583aa2080038c47e180162146aec003c6edecc01ea09775ed00001882e2080018511699480025f1bb00048cfc0e0005a1f9fe4001e080040f418990804001a070000e08000ef114d04805208098a7000990801a080098f03c94c802a026e18002a08177b30008cc801e2946f8017203570c002c08000bf274e4c802875555c00b608a85c30000a080d6026154001a08028c10e9fc08022da49840030080ece900018c803c16dcc40026085a98003a0800dab02366481e2080075509b1e080347f630802e460463002fa08123d900010c8028038c4c004ea2b850001288b42c0020,
  0x9033a8001a0829d890001f480f007392400347abc44001e0b06700008103ba00040080024b0b5aa080264b3f74004825a11c007208007cf002de0873008001fd080025f00d2c100200801843056680802820d870001208019b500627c802cb703ec000a08000538905e080aa062504012009624400ae08001b701e670800a01eaa4000616fad0002a02d594001465a4c4000a0c150000240c1e18001808001f7080041901a2f900c8080009d080011951a719001c080038f032dc080140801f1b03ee18805808018a72149c8800e080059f0088dc80a21115a80040080045509e058800e215744001008030b900414c80200802bcd0005b4803403bdcc016e0801ec5054e8881c8081f541000588835a2951c40150080005308000839ec1e5000237c76000460801ddb001b6c806e0809af30070a8805e079c7401c208088ed00f648803808191ad001108800c08156470000b08006,
  0x228d28001e01de0c00c0d3f17400100979d400660863f610000f08072c39c8401080803e0f04f6ec807a0800d13063308812a08024a103b01c8614115e4c004e2f7f70000c1771e800280800cf700cee880240800853674760800e084f3cd0001fc80220800827059dc080841559280020d80cc800060548b40078082a98300031c80f6080025700b750802202cf3400180800d8712c9cc801e02cd60000c0843487000198803c080069d008970806008013690040b0801e041d0c013808002871fec24805610000a7050e48801608012d1119bbc8020862714006a93ec28037408009050573d083400803f0d001050805a081608700072c801a0800bb7075878800c08001150323b0802a25e344008a0a21a7100000880e808028210162a8808c08000e508000ef025b41006a081a7d30001a480480865a070001ec807e0804d0f008760803208023a70079ac800408041bd0322ec802606d6780040,
  0x80353b01585880f2080860f00152c80720a3d0000100800dd303f2a0804808011a500ced080024c93f400a0578a84000601d100003672d5b4000602dca8000e1f176400120805fb3010ad880340801b830a36e0804e0e001c006c080008b0a32b48008080db550057dc800a080001708003d1224aa9005608003fb0089148046089430002408015d70154c8805c4477100088030900000e08ae8c300001c82d00831477000964813208906ef000020850a080092502e174800a0803ec90028f88032429a4c000a0861a290000c08020039800001e0805d4f000f14801e080003508002231e9a89004608111eb0001a4802c638e6c00420800f6703ce6080040800a39264b88801208249950002648030025c74002a080013d08002950467410006084de37000324802418582c001a08038470024b8803c080121d003d4080700be260001a5cefac00226a70b8003008062db010e7880540800cfb0025208074,
  0x806b11001f0080722fbf9c0024180000b6f1bbc803005d4c4013217d7d00016427854001e08000ef1c0188800c085c33500021080300814ac10002d080020cbe84007e08000bf08000c14cd77100a2080472902202480124241c800dc08019a90094508068058f4002e619b03c01aa1dbaa0003e02c3cc004208024d70c34a080dc083d4570002288264080152b004560813e08b62c0056080128f023af8806cb12120000c08022850074f8801c0800f7f345870801ac65b7c002208001df027708805664766c002834d90400383291a4001859cbcc0040157b3c007e080009708000fb018fc1001a0800a6f0871dc800601b08000300801a7d018f20802a080079d08ad7c80be0e3c10002c0ef0a800580800a31007e488020080fe2f005f08804e0802405119944817a0819edf0001188106080913300027c85961141c000d00801c27104fa0802c08021f5004a688040,
  0x8002690222908188080dac3000340801c0803ca701399880f00800f530024188098096ba80358559f680006b553fc000e0803b9f00e4e0800401bf4802100325c800444a09b000480231e0002a080039700c7cc803008000c503a3f4814403bffc00760804e67000978803808000a74f0b88800a082707f00084c8020022f2400760f199800a20800bb900c7ec81b0081aaf1001cec828228bba00008080acf900071080124f577c000a0801ad50015188002066874000c082da4000a0800a9f00e478800e08be12d00004480fa23f358000c08001b7021fc0806e2aea2c01ae0803c170016088180503e3800b008057e50003e88030081e78001816bec800520823f6300054c8018080d0ff000204800e47fc68007e1df7bc00f408ae881000024807825701c0062080142100e47080843ee078001208001150143fc803c0996740036,
  0x800175300378801a85b08c00940581ac004e080a349006ae0803e46b40c01f20800101441c4081860f001400480804e95000724800a081c14b000150800c1ac3880060050b6800020804d330028fc802a080064700a420800408fd3f7000048803608299950000fc80bc590a7400ac5932d4001e089c7a5000060803008043c7000780801e3b559c006e38cf48053a11906c008e0800139080015d039a09000e08240550000c4801e5504800096081b5930000a4810c080033b00a85480aa0801fa5004ac8801c290310005c0a4908003c080163924ed808064090f2c7000048806c0583e0001e080020900747c803603b74800060800053363594803008002ef01b2048018080075700a14c80660825055000c908018080afbb0058e0807408051710150f8801008002934de248801204cddc001abd8a400030080092f0036208076080071f003084801e080032b012a988048080121d01f788806c,
  0x80249b04af9c801e3d6238003c087edf300014080be0808369000654813e09b148039c08001992e47f0808a08003b3a1052c802a08005cf320a1880602ef8a800d20801d63011b1480aa061a9001ba08175130000b480140806ebd00026c80360ab4b6900000880300a9708001e080691700bd2c802408064390008ec80405ce3d400200f124c0082147cc0001a01c084003608054a90005e08004080280d020478801a06dad40072080052f637d808042080004727440c804604c2f0006202587c004208007eb1c11588024060be001ae080321d0035dc80ce0803a8703c7a8810e04df44002a06723800100df60800cc080010d05e140809808009a30036d0801c0800b470027188096a1be6c006e061ff000460803b45009a1480740804c5700166484c01d0f940018a5b2ec0014099f14005208005d100aaa080020316fc00580d1de4008a,
  0x81ed8d00150881960800c418a5724801a33b9d8006a0811731002e2c804a080777100968080ae084f74700037480040800329031b6c805a98b6f8000808122530002a8801c383220001e23def4001a9f74b0003c73f498009608003a90115c480c408005950909fc800208006a30b8a80801008003b30d812080180805f1100e0d0802008025d900a5d0800605b5f400360fb188004257457c000402b344001e08005c9003c30808a080018508003f500adc50042b71758005408273ef0003f080961b2c3400c8074114013208f2b15000010805208678190000b4841c080527300a32481200b395c000a0803d2d0005a0800e01e13c026a0804b490003d0802401a488000408001390368a0803c0801a11001de880140808f1d000ac0801ed7669c000a08001a500a3b08030080072700d110809608000891f0b6c8048080004704f2e480c61119a8001e0422ac004e0801a2d004e30803e,
  0x805399035958803208027af003b7480300809c7f00415c80340357b400621ad758009a130e6c005c03454c00282e7f040036064470000c0dba380098d66b58003a26370c002c0803551044164809405802c00d408023c901772c849c0850995000204801808003595a222c804a07d5300042a09ba400060827c2b000160809402b758000208017a50189a4819608043a90009d8802608018df001c04805e08001010800529012541003076d9a000200803a03029b608016030dbc0072080b569000d5080b604a61400d60800067080011504606900540801dc5010c50803c2c9658000e0844a91000034804e218c20001e01b5e40036080254f0008f8800a183bc4004a08246290000708010299b50009e0e6e0c006a1156e00018080052f003b708020047d500030525d10001c080016702a558809e082b36f0000ec838e08003df0060c082fc,
  0x18638c0022080189d002f28805a080bf8900753c8078038a0c000ca0160401140a85ac00080af724003c4cdc6c004c09a854007413a63c01a80822d0f00018c82f40c399c000208073e7000590801008001d3198450800e25cc84005a0812c1f003e00800c0800cc700245880a004bc48005627a18c02f80ddd9c0050081075300058c801601fec00066080c81d00027c8042082820b0000f0800e08035810016c4808a08005651a6540801003d6e0001a08009710017a48010080030506507c803e0806e9500049080061c57ac00340804ac3008b7480200806d31000cc48010020a840018052be4006208002bd020b48812001ef680106080048b12db6c807a0ae6a39000008815008c2e31000058800a0316ec001a0800f170078e084b40389e800f201eba4002208001b1117690804206aeb4006c08019c700ce4c8002080c55f005e108064,
  0x6e1054001e4c9de800545835c000420807e9d00335480fe0800dd500a940804c04c24801983fbdd80020081c14d0015b8800c0800071080009d04fae1006005a9a00040080009515bca08020082e30f0002e08010080067f0151808014080202904eef880281e8a4800180800a7f001de88054080038f350c10802c08013ed0056d8823a0801d9f00109c824c4fb1540160080197900eae481460800ed10017808018057550001608077cf010ecc80420800577132ea080980c7b10025608aea1900003c802c080ca6900093480100a358400120802c9f0091688036137b8c001208155d7000168803c08000b50376e0808009533ef00002080040ff2b80008407888004e1d6ee4000a058398002a0d9134001208022db002a6080c263049c01e60e20f001541caa1801a6080072705e754800c4d68dc00a829389400363a3348002e080009d080060d031b3d0008,
  0x15ffe8007ccf64b0001acf071c007817095c00228fedb800ba027a8c000c0320dc0032080a3790002f880640bb71000120800f4300296480960800e171ed56080480803f7900a7d0800c0b81e8003e08002f501f21c8042080094d6e3908808a080076d00bce4802a7ba75000760805d1900b6ac80140800b5d00495480040fde540056080d04f0040e886040804eb3008580837a08049d301e28c807e203c5000067a6714001e0222b80066065da4000608002d713387080100801541004d1080360819b230001d4803805f7d400b2124f5000080804c7f024e00801c08011a5080cb8803c080015d05d5d08054080009d04759880120805c2f00d3a4800c08056f301d8748008080374900ac9480d0a8ec1c00180801597011e748026081d789000dc0819c08007d3005928803825d198052c082afb5000cc08008025d50003605dff4000469888c000c,
  0x4f75c00ca07f2780056081ceb90015f485dc08002bd00aa1480180285040018080371b00106c80cc0805071013b1c800c0ac85c00124aa8e00028851c70001a0275a400542ad24c00100800097074814800c058674003008003ad2b3014800c44e29c002a066330002403562800d2331af4001408044c005408024d7000cac801c080049d03e5bc80020b3f180006081acb700022c806a54dcc8002c080b269000340802208051d30019d480242939f400060807aed011a18817a08013912191bc800c08167410003e4809c078dd4006e08003df59657883ea08007ebb2ca24803a080fc6d0003c0801208653f30000cc8014aea2c4003c080008905cce480180c3700500000480f606c760015a0807e7d01365c805a3efb3800440279d0003a46521c006e807e60001c080062b02ae2880200802149030bd8801c0800f250a79708014,
  0x80008308001af04f501003c080056500fd388012052c740002080038b005720803a383934000e0bdf5000a0054390003604290c000c0800709002814808a08002ab0192488114086565700009080cc08068450179e8806094d8c8006e192e74001e09086000041c3548002a080040f0187a4800e0801a031f7998805a080b91d005cfc8036080e7e9002f98801e08004a300acdc801e0602b000887cdac0003234d2fc00420cb18800043123f0008a080625f00fe64800829ea8c035a02001802b80b9df8000608b8ff900006480cc1511cc0030c57bec000a07ddf0000c099931500001880cc080100f0a524080145bc9b8008202b7f4000c04176c00120404b8002008041bf000b68801c080268f000c60809850087000d01225b0011a08005d100693c803608002513856b080d20d6a64001203fbe8006e,
  0x80352d02ef90805aa7d97400c6080634f007690805408014bd000ea880a60808231000d44802a087fa4b00007880b40805f7b0003c0801826dab0003807e4a00028080048b01ce30800c03ef28004408062410130108054080b50f0017d88006032384012008198fd000214800c05c29c00fc080970f005b6c80c4080018d0b8a048020407e3c00b847661c00ea0801df900afe080e620dd2404f2080195b015e3080460848f4004e1ec768001429cf6000160801bf70027cc8042080254f014cd0801e074bbc006e080f88d002a0880e8ddb4e8005c08009350048108018a2466000340802303000e8880540e7d50006c087a059000138803e35b49c00d808007cf1ec5e48072680008001c5ef410004e06221400440264a40046080164f000cc080200802735001900803a08038d7002a84814a08a28b70000d8851e08029e900098c800608006230088708058,
  0x8001af02e7c0818653b63c02160830295000188810206804400d80802da100505481260800427006a2883300802d890129e8802a08006f13266bc80280803ec3007e54808408048f7000dec8008150c5c001c1b22bc007e08000170800029d3b9a900423780fc0002026ff00046ceda44000208003b9d5226080220b045400546ba96c0024085e07300024c808c08069df008ddc80460920e800660911f4000c08001d32e7bbc801e080007f2567b8801e01a5d400960802a4f023940802608db29b000064804811acf401fe0803e230004e88016080021d080027703060d059a080b989002fb8800c080062b270e708014080002b0eabc8804608019cf07f224802add9718002a0cef34000645d5a8000e080159b00d4a480360801d7b016880802a0340e4003a0802b4f00ed488020083550d0004d88040117078003c080002508001d30a5a8100568e3d5c003408a654009c08097f700087c8002,
  0x7b5b5c00300801edd00dd4c804204306801820801c4f000a9c809008024fb022cac808e08000f10412f8839208065a501172c803002af7c002e080314b07f9f88042086641b000024804214064001340260f800160801f75001464805011a01c001e01ff9000180800ac1719de0800401e048002a0801181124044800882e8ec009003322c03700807b3b000594802608002e7006568801c05af30001e08af3c000c0a5384001408017f300beb480341299e4008c08060df003b0c82d60b0eb80112240aec012e0802141074ae88024080016700f8c0801c226c680036083247f0002ac80060800d3f00ff90803e31638400160324180014a8a040002e384bdc0014080245f03d5d48010085c899000054804a080003d37518880a05cb338000680970c001e080550d00060080920801c130010548016080183b208e90809c080474b033498805c,
  0x174eac00300814dcb0000b4805409755dd00000c805419d8ec0006080024b0e8d58800e0800751003784808808001c9033d8c816e08000ad08001512ec8910002080f8e7000274801e3365b000a2026a040076080030508005a700b161001e0a089c003c10f9ec0056576b8000540dc1d8001c0d3860000c0dd988004208021950dc8b480360857e9900004880060b6d0c002c8fd3d400240209fc003c080044900558480041126a40006b90520007a08d6a0f0000148018081f6a50016f480542f83cc006004756c000408015bb00303c85a6080007f118080800632f6040026140c38000a0903fc007a0803c6b000e60800498f4480008080dccf00074880122bc94c0034080b855001ac48006080080f008670809808da4000360381c400540805c51000e6c80240800097080035f051f5d00360809bb70021f8808e56e35c006e080a7ed000280809a,
  0x83846b0006d08070080155f0113108006080067f3edb7c805c080094d7ef2e4802e034c5000384bc2c000120da17c00525a1a580092092054008208013270089d0821203c8d4042608032f300f22080160825caf0002048050083ee19000284801e563a08007c35f760000608005fb971d84806801bc1c002e074538004a0ace740018a4686c00340800da30624fc803c084e7a300018c8060071b7400120803ffd024660807840ac10003208020e305a4dc822c099086500000c80621a82d000120801565000c1c802291a2c80024042180005a080042707e1448066082b177000300800c080062f323748802c0848a9d0001708054af8418001e78c794001c080aee300b0048050080002f087ba4812c16d8fc00d2028c5801624645cc03de0800f29001ad8804608001f3080079f0089f5004e080012501bf90803e0801f9100425c80a6080029374bf08802a,
  0x4015c8000205d734000c08000e901945480302e2c3400760801ea10014a080c00800067479ca080a208004eb32802c824c0800d3f0781ec80620814f39000140804021e640003c0d71d8055e09d6a0b00000c8086080011992a50080125f05dc005208000b3080010d319de9006c025260002a0800b2d0073bc803e08411a70001108030080058f0932508016080e90b00150c800e0862f4b000148802208008bd0023948032087d51f000040801e336824004208039a1001e80803604e7f4000c04406c00f608005ad64591080460912e4004a0800959004e10801e08038ff000494804e06cc08001206ce44003c01e514003487063c007408008156d3264800c0808bd9005bf4805a080003508b4208034047e68000c080292300fba08008430930002a0c392c001806460c000cc61a740004788c1c002608012af099d608006080034701030c8024a602a4022e,
  0x281ac00300800b7b02bb24801e0442c8000c08011fb1ac7c0802a08074e7001b8480542382240032a82f60002808008bf02adb080a4081238055608a3e4000e0800a57002680803a0800265015504800208021af014ab880060815fc50003f480060a33053000010802410ce5800461a25fc00300807bd300087c804201c7e8002c1e88600028972990003e08001fd2e412c80180821fc1000d3c80040800329044e8c806e381b00002e08039a7000aa4832608025b10014c8804647ecbc008a0800281080042d009a090024cb091000620d364c00060288a0004c08027d1004db8802408010a3034440804403cf980162080008908002b301c59503fc83cb7c001008004c7912fb480180ea65400300800be102655c80263cae80006008ac8a9000040806a08031c3009e34803e051df00016142adc0056bb677800161859640002080244310fe588010,
  0x44511000440801d87000fe88054795500003a57ff6c00440801d230378c4800425446c00200801fd30761fc8004095269b00002480320802225000970808808003c7068040805a62ba04004e08000fb268cb0821208031730147c481fc0804a4100c95483e00559b401f6080045d05ce0880320506e400040800d8500519c803e0800a9901b1c08012281c6c004002706c0014035fa4008a08015250065e0804603eb5c002c8c550400762c29b00056082a4d30000c48022081237f00072080060719dc006043ebf400080803cbf001c4c800c01a0ec0036081037f0001c0805e244494001e080127911d9188084d0c2c0000e08139510039d480fc13a52401f808012cd056a4c817a0802353001e988136a33d9403541c164c001a2864000012083238700022c80240801ec10a2b748060080f0f100062c80360ab488000403c8a00036,
  0x2600c00160800053725a00803c080015d02806881ac04b1900004080015b01c1b885ea324764003608005db012848801e08212db00009480640801eef17ecbc80ce0b6110300000880040339c0004e08009e3001f2c8002080bdeb0053e0810e133dcc000a0c2cd0001e0940d6500000c8048da2aac00ba60a59000300800815503c70800208001af0704cc804608033eb029f4080143bdf580012a78f04001008043c700ff54801ea234f8004e080136706a9d4803c0ba87c002a08017cb009db0807808005090045c0803c0801607003bb880620801d39004a44816801f3cc013c42ef3400180802e1f00a50c8006080011903ac808042052eb40024027204020c2a283c040204c7980052080006d276bc4800c64d10c005007201c00ee0809c7f001aa080980a3cdad0000108004080092b005b38800208004490062d4805801e53400602b14240042,
  0x8014d50017788054081de4b000130804808056ad0077608250104b80000c08466690000a880c808009f7013ef8801c05b02000f00802669013a40800608008e90089f480060800dcd068a788014333080009008886070000e0800a0805a170032c4809001d58c00020804e370007e8803cdc23d00058080150b0a7400805c8f1dd8006c0800059070bd08006080015116147c8028080fbb1000f0c801408005bf00de7480240268e4001e10f378008205c2bc000e080cdc100308880226a2f9c009e080187100093880ee05db9400c808028db02446c83f408000290800061112165003e08004a90079e88156037b440060080855d00026c810e24c0700030080035f005450802e29736c008c080e04500037c80240289c40016080b7f50016388024080428900306080f25fb2ac001c08003fb00644480660800269020328802a08008ad010cbc801e08fc4cf000018804e0806e9f006b9480480eb4ac0008,
  0x8002410d3d90806608052a5000a1c802208000950297608018080025901587080486bbce0001e0808945001a648050a786ac004c044f3400860803bd7002ce080124c613c001c0802231004f748026087967f00017882280800ce303eeb884ec08006f1159410801c091cf69000018800c08114b9002d0080440815f290002d8801e03a4ec002811ff34001a08001f70d45e88094931710005a080d187000354801e0b98e00062178b1c000a025008002cbb10b0002e0819ecd0006548020080f7cf002084800a0802531000cc0801e08a9a5f000024804e027ee800200806727009278808e0800f290024b4800608001cd013380804e01ef84003610a9e80050097ee8002e080100300522c80243c8b14004a92882000060a601c00880837b6500012c80e4080038f288c0c80b00800c41003fc481441c2c0403f408009ef00198c80264a356000160800c313a0a34800e,
  0x100010f02b20080364052dc00bc080079d6e663c80060802e33000e908048080009708000df13df81000a08088610004ec81ce0800e5d003db0836203a94c002403805c029a080056508006850059b100ea085cc4003c01badc011e081b979000ca88014080062ba1a4a080120804ab10332bc80283d7e74003608003a100ae00802a02ae4c005a093588002404a97000200808e6300da90800a14bf8c0032082288001cc3e4c0001808000d3080041b0327f1004443d498008a12014c00848da0c400b2ab547800f0080079d4b421885287021c8000c0948c0002a0e90640026080314b003fe0803458ce4800560801cc90ff3d480ae1b8e70009a08002b342669c804202d91800122b5114015c0807ced00021c80442c092c005a08484870003e08018329090000c0804d33016bc8805445b45000fc0803b2d04e688801e0699ec0066,
  0x29eddc002404bb1c00120800265161d60801a397b940040054cfc0026257f6002d0080157d00988081da76061c00044d56bc001e0b9b9801a00a1d5c100000884980800e21003188802803c9d8000e0802c5700ae64801008007c903cc6c801208017bf004c38802404dd6000240801f9d000708804408308cb0000b08016080002b08bb3c800808020ff003c04800c0806f79001d9c80460202b0006c08086b3001bd8801e18b544001e103020001e0253d40032022e80003c0800eb901ad288016083495d0006cc80120802b550198d8802a080026500819c80180ed08402f40810a4100038480500800cf7001b44802a1efd5800dc08081c7011820838a080006705e644800e0801253013cd08016090354000e0b1541f000008805a030fa400480801e4f00b0a480180e8964001807f1b400400801b47084e9480480800305120a74803c0800c914c65cc807e,
  0x98ee400c4080247d0d289482be1000011bf54a0830c064578008c1d7130000a080004308000df05508d000212eed800880e6f8800244fdc4000600801b9d036d808012080061f1dc9ac802a080071314a7f8809e08075e501c4148042080e42b001118804e080096b6943b4802e3aa4f0001a05174c004233d9480064039030008a032f34006604eb100080494cf0000c1822e8003c0805e3901df6080520810b950034ec805001a1ec00120800455014ac8808a080130d0013dc8040080b26900161480260801b23072f88802a0c41f43000004805a1dacd0013617d4d4002608d9a23000028805a3dd09c007008000836ee41c806608001b70285a8810208032a701c02c801a1832c00366080815900074c81240801f67006054804e2a98d0004215acec0026104e4000a8080042500e6f080701d1990001206462c00020896de7000088802e,
  0x800c310023c8804008051cb017aa880720801a89001704802a66bbb0017c03af4801c608da1400500cfe3c00060801e25014960800c080028302873880100811bfd0019388014080214900f40080180800641022cf0803cd56ef8001c037e6000cc234888004408009f7025900805a080040700a8a48048ba0b9c0006168af0000a080c11500146480780801bd10f91148044080e5a30001b48016209568003c0800abd00168082289e5710013808000a303d740835c0309e8004681d1dc014414eb5400c801f1ec0046080595700fd08812e0800115011044800c031bbc00960800935002ea8802a0806341011bf48024080020b007c24800c0802fa5000c04801e093b7630000388034080008b08001fd0997e1003008388000120c61ec00121bd8780072086de5900014480140800b150097c48016080002906b400804403d088001c02d3c000260803a1302b42c8108,
  0x800a972c3268806e0807de90004ac8010080022d1dd1d48002d2ad18001c031dd000020802b550095a4800c0800607b94c4c803c0803ba502dff480e4080eed5001fc4812a08007b5b5a5e080200506600010236d00002408001af503d48803608012bf05acb4809c9360cc03e444b2cc0176080538301e1a080fa080c98f00075c807479398400041063440030394224004e0a1b800120080006514394081100800137064d2080400804f190280e0800e1706bc000608025ab0263a8807601ba5c00260800e9515ff40805e082bd5d0004bc800808026f5001034800601a7380066b0d86c003c081efcb000334806c9315740034050ab4007a141f100132080268f0007f4804008000673b073c8042080c65500202880ce0806fcd0027f480e20801d7100142881ac08006c50cf31081c607875c011a0471f000c622ebf4004e02e3380032086894001e,
  0x291738000e0ca54ef00000480120805a1701ebf8802a0801acf04d834802e08013eb0a2648803606bc04005608006fb1180a08070080006508000c1042c0102c60f1cb4045c02f8f40016080059929bcb0800c02fad80074dbe690000aa07a24005c08c7940058080c3cb0015fc801808889d3000144809c070cd4000c08300e500012c80500800407003ebc8082080009d02355080263fdeac0016336fa80012080055d24b60480ea0800977014580803888a7d00010080f6970008d08038080004707148080e80814e4900057080d2076d1c010a08005cb07b5f8805e081708700273c800c0a21bc00320800185077a40803008017bf000ce0804803fbf00004b1e7d800b6214774002232e00800b0080010f03cf28805e02a8f4006c0812b6900027c856608007eb2d2f9880900807c31000ba8804814e718003a08016e5000c9c802a080024108004d500e2e1009804ae900034,
  0x5720ac00380800b290a00b480ea080013d026770807c08001156f7a28802a08002dd0069b480ea0d143000800edf7000fc08016db002ab8813c0d2f0000ae08080ff00a8b4803608000b508000df073609000c0d926000020800c5f0014e480705f34cc002c510a0c0078a1240c0082080222b0a3290802a8c3dcc00e6081909f000550816249c05400720800dd55ca1d88204081c80b001820800a1c869c003843ced400042b2d7400ae08e7bb3000018807a080963500062c80b40802fd10006a483d802f764003a09f228001a1f6ed40010057414008005bf84001613f93800240801e3d0f46508054032c28000608003f51fa43c80300c012c001e22a8e000240800bcba90f0880124bda7c00240800c77352b84803c08974bf0000e4807808007551e2f7c801854f6240098876d3c00a808002f506ee34801c08cd8a100003c805a,
  0x467e400300427f400283c066c0096080b5fd00633080b093a45001ea0803afd00444c81d0a61bdc002408099bf001e4c802ea32168004e080e78900144c8020c47584000405f3dc00380831bf1000064802201a64000ec06a838016209a4d6300001c80720801d9f126bc0804008000c7019bc080a80800eb70d02f0805c08011ef0082d88028080259d0134588050362d2800d0076ae8003008014b700df68807e080052f005c4c80c612eac001320800a97003f9c83a47cfd4400120800a2160b15080420cd2c400060803e1100956080a20336f400e4080439301ba6c812a16a700000c02df780018080011b09eb9880ba0802263001af480260c3a58004c478320006e26e12c007e0831f370003e8800a08000f102e20c80720f16b0001a0801613016f94800c30cd6c0084080071f01209480ee34d220016e35591400d8,
  0xb1da2c009a476c58004804d778001e08010f3001d3480380800061061fe4801805f3e401e408054c501c8e4808c0d6d240010314b2c000e062aa0003608005a7004f1c800aa02d20002612ed640082080035b09de908030081c5dd000cf0800e0ee2340034080335f00081c803c31c08c03ce085cff500003880e2080019108002770204b5007e080010f641838802a02124c009c14bbfc0092869608004608005ad007b3c800e0861f3900004080061803d4002e267348003c08003ad0050a0800208225c500043c80a209f0e80190080da0f0001f882040658b0002c08001a508006fd0113d90006558afc00044fddfc000840a00c003a1f6f80005c02a03801f617b7dc010a08010bb2881888058025998000c0801b3b041a0081440999bc5000018821640e09c00c0080078bb3dc2480260800c41026a8080180800a3d008d108012,
  0xe346c007412e0440016080007f0568f880069f56f4001a080a8290002d8807c0745b000a208128890039e484be571e1000180804627001280800607847c0040080098509b73c803e083f46f0000c880700781f8004e0800089080023b08ad2d015601c83001980845be90001e0803c7667b8002036e52800060be40c000ab20c08003c08005d5008c10800e12f88c00300800eed005564811206f150003608015cd207144805c0251d4003c08020e311e7fc803652eb480054080004f075e80809a0800a1f0219cc804408191890001048058ce93dc002c395c44044e71f3a0015c100001f080002f277b4901882fdd28000498013000181e4c20004e0800cb514dd2c80080800139269944802a0245e00012080232901d8c4800a080f11b001998801830e7a800560616cc001608000c708002bd050461006c100007f17b66880b60819787000dfc8120,
  0x8075070004008534b216c8000a0800bf50024cc807208614cf0000608080080142f166b2080300800c25003340801c081a7d70003a8801a08446bd000034802208011590506108038080119b161ce080420610e4005a089a60300002880400864a350001088096a2ba9c00240800ef90012fc801e08ab1cd000078805c74f6000042037ef400040801e07005ff4802408016f91549d4801a23a008002e08001991470e4802608213e300035080a22d4bdc0016032b20001208140fb0017348008080025708005810086e5001008170e100063c803008000c108000c7892cbd006c08380b9000384800e034bf8001c0800047197700801201b42c00ae080586f011280801e06702c00d208000490421e080ec0800a1f061eb8804608178af00099c81b80805dc702851481b0083cb0b00007c8094080019101f6bc802c644f5400403eaa14003c02f9640066033108000e1043cc001c080013716fa4c800208194bd0002b0800a,
  0x29485400d808028f7002aac80d2d074500124904f98003c4eca50000208021490018dc80760804d1b039a8080020e43ec000c0a4474004e08000c50800233014a69006c082d17f000050801c0800419114ee880ec0af2a000100801237071ac0804803ab3000440808ef7011698800a08c67c005483e7340276081000057eba03c40070080428300450c804208005937498e0800208168110001f4802a03956800240be7000010080026502ee608006314bec002c08030d700ae1c80ea1d05a8000c037eb0000a4a9c6400081b39040016655a40001e080006b08002830814d500260801a6b00206880060ec0e4003c08004fd00a5f48012080315d000670801c2a3e88002c08005bf003080803c0802c9307e9e880040800d2d0606008050863f20002a0ff884001e080238f0f14508076027d14009c1bc68400745938dc02e2,
  0x80010108001250198cd0054080acab0007ec8066b2476000320f2e040148080037101adb4800e0251f00006080290301e0bc802812f0b4020c0820f89000a9481000807e91000f9c806608021f1014190808001a330007007fcb000080805d550009e0800408023ad00c048811a08005154e91ec815c08012b50992c480de08071db0038d083480c1e600090080ab190009c08002045ca4003004493c001e7583e000486c9490002a094f4e900001c801e081ddd300058080100806c91000360801408bac800660808ba90003d4800a0807b55002508800e08b28bf00007c803c0804db100430c808a080139d002dd08058759900011a39879c03de085d7310001508012080083304d2ec8080080771b00034c80360802cef019880806c081568b001928800a045e340030080036d152b44801a080006d080010f556c01001e036adc0036080a10b0001888034b684100062080af7f0006ec803401ec6c0020,
  0x8112b70032dc800c134cf400120690f00020080016f6d343080e808000bfca59c080c2059f84009a080018d01a9b881d402ac6000c0080013d00f420803088a4000014c693c80064080041909f8d0801227d77c00240804f63008eec8074975acc020808044a101b51c81340804ce703cf1c80240cf334003c2ba7c40120082869d00007c806a080017f0800305043651000e051e5c008e2f9e980024094110000c54adb8003e08000e30455b4806c08019b105359c80580801b23046794800e2b75e8005e0613a401761ae13000f6085d25d0000ec802a0219d000160800191037be4801208011813aae808026a429fc004c088fa910000248512236a880012132914000a080b69b001a4080e6080137b0012ac817a0801c4f014f80800408b75d500001880e61002440012062458000a0819c3d0000b48044080091d034dcc803608069f7018e808016,
  0x801d9f02be94803a78c0c0003208bc22500001c80420816217001d98803c03a5a0007e3d93ac00580802b6f03e7e4801e0801fbb07306880420767c4001e08014711f7bf882a8196f5801fc08031ff014670800808c14ed0000a0801240a5dc003608002ef012eb0801c08001af17e0088036081a1cd0002048078082ce4900027c8026080055702633080340802b27037cc880121bbeec003008005f3004e0c805008293a50000dc803a155b50018608c1e4037a08028c1001990800608523b70000bc8058219f84010a0817141000220803ca924a8001836b82801ce093f8c500002c801c0802c770017dc80080800b5102bebc800a01c98000320804c7301043c82a0080041b02017c800a08001f7883338803c42b8b0008c10fda8001c08038c9068100800c0a3a88004408001a50800223074361002202a7bc008a080663b01c7e8800c0800abd47961080361660bc00680c031c0094,
  0x808dc50002b480d008008330c6eac80481744140092074e0000040462d801ca1dc30c00a0080014b7a0c7c808076f124001e0865aa1000028806c059f90000c0800eb1002f08800c08184490004a0803c0805f4700a328808a080296f045f74800c08003b303928c80ca0804df9020388808a080018d13bcfc809e18788800f408051a1025dd0803208224e9000c348012080393d006f8880580800a61068628820602f1ec0006037220003008b9a85000040803a0804b3b0015548072b46228016e0806139003da480180805c7d00453c804a081392d000e78804632c43c00320552b800f40800b7ba04e5080a283748c01c20800b9b008fb880123229bc023a0800653031cb08002081b27b00083c802810a55c001e0800acf123c0080e01ca140001808599000f0c9e6b0004611bd9400d80a57a3b00000c812208007272cb85081c807f8e0000a080074b002c7c80ec,
  0x8002ab07b48c80143cbb7c006c05ef7c00940803c6b0056f481a605f3500078081acad001b40810e35b79c01e007d11c015c03631c001223a51800340808189005820807299b9dc002471f8a4001208008270addf0808603fb140030a571fc014e08002510276a8803c0800fb5001ad080180801b41026e20806e059e7c006a0831b95000090801492d6b8004c08165f70000f0807240f71c0074080472303dacc80fc08181ab0000f4805808008210053ac802a080120d00d7e880600811cb90004f8800c08000df080026b0dbc910030494c70013208013671a61cc8054080102b001fd482640807e2f00030c83360f7590007e7d6cf4001a0800b6500e440800603355400180800b930bffe480060518380022085995d0000cc806808024cd000cd4801e0818d80066041474000a0866c7100007880785d2028000e0808b5d00028c807e039bc00036,
  0x89748001e08247af000144830e09097001b00804d6b000a1080e208004270bac6c803c082e49f00062480180801ca3005f4c8002083ed79000100801e19ed04002e08029bf09dc38802a08011fb000d448002080005303bb308028080041901d94080060800cf12bea44800c080457d000984800c0a15d4006e12c42800400800829d9abc8801859b6c8006c080042d01ad60804803e9100230030a30003a38d6b400a40e830c00180803071000db480242eea94002e0802ab90014a0801e090c76500003c809608038350689e8802c04c6a000180803f0d002a7080045ec2d801140800481963d8080200801bef171c4080160f968400e44ad86404860800e870543c0805608ab54004c08013d500c2c4800c196ca4002603333800220d30ec000ececb580046b106e4005c08004250045748052080062301e7b080b021173000240800115080041b0252590082,
  0x801ddb0027848066081e44f0002a08072080161b0035dc800c1076c4000208013f900242080f608001c1011b04802a0802a9d0308e08030080125308920080540801faf0007e8807e08067c10006bc800c08000a325187c808469a684007e0801f01002ec080280a4bb002165f663401325948a0000e080275f00ccf48084959f2c003008036b90363dc802431519c00d20801efd00533080ae080271704e77c828080a57c015e0ca7f8006a779a6c00380494ec00240816bf10024a4801834f70c001008009230075e480140a30fc003a746e2000680815a510000b0802a03727400d014df24007e08005ad0589e080ae080015105bf14807463c1fc0090081f787000b1480580805d5b00468c815e080843b003f7081ec0800d55164de880e80326e8002c088390002408001330122a880420800da33ac604800a0803577016e908002080118312472c8096082e5fb000340804c,
  0x6cc82c002403c1ac007e0800683079b8080780801ca30762508082080848b00d32c803c3bef5c0140080166900274c81bc0800209016ebc815008004a900445c8124080387100fd8c801286fd3000180804ce7002460801e3303b4008cc1c09400b87fbec400242dba9c0012255c30003808075fb00754080de081a975000ba480046f6bc4008c2e2ab402b00830ac002a4c66b0007808856db0000c080081e0c10001699a554005412b8ec005a02590800200802b4b0a8b38803c14e010008e081232300014480de222dc80014080dd89000f70807e04089400840812c95000e2c8024080038f05b424805a08095570001f08160080017f07689080c22fbc04013c080f8cb002bd480c008030d70a27a4805601feb80034080000b34c1a0813808b7473000030829a08003a14e2afc80840802e9700056480360b7468001a08004b1006cd48034,
  0x3fe980204080002b08002f505a50100ee082746d0000cc83080802e9d008b9480060ba1a8006c03e230009a3ac9bc003039e964002a344f880024a3aa00002a0802d43039d1480a20800f310013c88074080009d0ea28080ac78e17800260808bfd006fd4802a1b9d88001808138c7000178834208000610d19548096136498002a04711c00160ef5980024080950900756080ae08000bf08002a10c1c45007e08007cf03dc688104080412105c38081a80800a995942d081881f0a6000600802eeb070ee080120811ac000a0800089080012508836900061a715c007e0802bf904b5a0803204f664005e0801223073b008024089398300007880180233b800422cd9cc013808000a30730748002081da0d000110800a7c0d0400ae039de00060077fa00018080556f0243308002427e94001e080038b00dd90804808007ed061e2080fa0823e2100009c813208065930043988122,
  0x4bd500007a080bfdd00736c8022176118002c02d7900030080282105a7308126be3c8400240800ed5024784800a32b42800b608473a70003c4801e155740005208060530005c481ac01d0b4005a080155f00cd1080821c8ef4006008018d10020f4800c080201b000bf4812e08029d704dbd884ce099f1c0012346598002208007130072e48030104ed4004e080026900a48880786d2888000c1715d000608f4cf0005cb62fd8003c082c97d000460805a02a044001608005db04d700801e0802077033e1c80c0080e7610013a4801e080215b011c28801a0e2a2c000c1e9a0c0010094072300000c80f6adf49000607e83d0008a6a4e2c002c080b11f001c0480169ae078001203012c002a221b2000ce08032b70021d480305a0fc40046198888002408002a1014130805a08018d9002934805a01f2a80050,
  0x817203000e30807e0800df3083dc48018082af1300050c8046080010d080010f03c7c9004412899001000801087001290813abc4fec036c0801e4d00bb3c82080801b9d002b2c814008214a90000bc806a3f3fc00006082e2f10000b480320802861000b9080280800209007080807a080269b002b2480341d02bc000801a7c4004608003d1084bb880200843f3900003881020800e71011fd48012080affd0083e0800a08038c50003fc80e6080013d178f4080281387b0004808032f9009de08012076fd400180800679002a9c804e356bb0005a4246ec001e18fa8000121bb19c0002460cd80046080296f0040d480b61e81a000d20291ec013c080149902880c81080cbe1400380800b8961f6fc803a6e36d000721852ec012803b56c02b608018df0033f080bc0800a210098f8807c0800c5b10764080ea08079cf004aac800c082f8c00080b3104000a08001cd0105308018,
  0x300bdc000c089eaa900002480540c9ad403a40eaa9c01d408b3fc0016a59420000208035e700b0d48016080004310000590bdbd1002c17ca68001608005c93c3a5c801201cc08003605e40400068093d000140801d890021c8800408001c91b2ee080120dde8c001e080001d09e34080300888cbd000060800e0c99ec001608020c5008718806c01f8c0006208005fb27919c801c08005ab22fd04801a0801a51004130800a2f8fd400543311dc001e03b9b8021c080015b8498a0801808ca0cf00003080505ec2d001b0084dd590001f080d608000b304e27c850a1dcdf000ba17229c001a8312d80052084e58f00017480de0800b892a03488014080094900544080040b4648002c080229d0006a080945847d8000801c7a800d2082712100016c80c0268cfc00160b3e080030ca8e88002a8a030c002a03d0b00050,
  0x81dc4100019c829e08147650011408020080132700140080a80803f0002a033c3400160e0d90000c08002d705c958801a7ffd8c001e593a08005411a7000022064b0c00de080015100e1008008080010d08001b1014471002e08114d30000fc80440aaeac001cd3ee4c006e081d4290002f880400807f4b001098805008094010034b8802e080003d03e9f4818e074da000f60804eaf000f94804609c9d802580900d4b00004884aa08003010146dc80ea0800e3b002f70802a0391bc00260800871381c508006080184900092c800a0800a630028b0803e080015d1069f480122f53d000180803b21001d80800602508400102593a4002c0824641000ee4801817ab5400a80806727010acc807003228c002062ea8c006a08041bd025a58801408008ef02f2608028080014b00b130808c10628800f01934f8031e046c3c0042080051104b44880540346d0009a,
  0x801ddb0fb3d08008854ae0004e45511400ae08018df00630880464645a4007e08012b5008520832008001850b7160804606e58c000c2a1734001208223cd000348802001d1f80010080dd7d0009a8804a080319f0018ac802e0805761003918801a0adb3400ee8dd93800140a1a3f3000010804e080136d00841c80649ce0dc001e0800f95003ed0803607d3dc032013a93c0082100001f080006d24ad4101be1763e4003604a18800180f03f800de080187700fcbc803a0a3f6800b408b21990000308014080013908001910144290028680f28000c0801df5000f00800e45c14c006add28900078024ea00014067d18003626ebdc001c0800bdd00588c80060800d0f022f68802a275a9c005a080028d02cc408062080bd8f0006dc81180832a890000cc812824289c00cc65f804000408001f3048054808c0d225c01d2080204d000a208212,
  0xc21878008e080189d046cbc8342208f9800300801dc5002f88800602115c002c24c4c4005208eaeb9000030800ecf4c1c00060e09a8007e0800dc7008bc4803a555648010808aa55d00001883200a78a80070081fdb9000ee8803236ecd4003c0acc34003c1fdda4001c39ff0c0026080058f0090b0800c08003c71d3278802ead5374006802543c000a0800dbd0063788026081345d00049c811a01a678004222ea0401e60801c4f000ef88072080263b0017ec80a20a99c000be080015b080018513effd001408008a5010964800a082cb6f000258804810942802120801b3719e6c4802e084bdb70002b8801a070c6c000a0803565001650806c20bb7800c06689b8013208062a501c49480149519c4005e0299d001dc094ff93000028823a4511a400280800aa905a21c802a080005908c1c0801408012790040b88024317a100010,
  0x7e27b400aabac340027008001eb039aa081c00808a23001620804e080f2bd00056480080b9f673000004800c081af69000c4480228844a8016e0800a977289048300080574007e0800d8d124200807408a421b0000c880220600e4002c081cec00542896f4001e0806601016c28800a080493d000e94804408046f901bcc48012080161b1fc2b8805408001915eb4f0801c343b18002a08000e512d9bc800608010393d8918804a08001b101b524804e08433bd0000c88054030a400042080006b0585ac80360856cf50000d080be485064005a0800bcf0026a08090080d23b00018080ba09923a300000c8204177fb4055a0c75100012318fdc000c5011e4003408001e766789c801a0b5ef6d000008808e080116326de64802005f1ec001e61bc20002408002b303539880180825033000598806a0ed81c001a1bbc60000a35ef8c003c08057a90009cc80086ebf840006,
  0x800a6706db24806e08004cd143170809a02e50c000e08133390005e0807617820c002c68a734002e1150800062082fe150000948004080032b2b6014800c0800fb3006aec801a081a95100098880a208000e91ad98c803408003c7082e6c8018080d1570052d4810a0800e2110d018803008db671000068843616d424001808038cf00432c809208133c3000208801e0801c1912562483465f043000c02b5930005008006f70063108022080f6cb0002ac804a8c5b98004c0800f4f5e9800800e37ff54001e0806f7900065880340803d7b01824080120890e47000054809656dc3001260805245030b0481280d79140022073cb0008c0f956800060800d790fd34c801007575c001408145c7000314804e080b6a5000448803a,
]

theorem S0 : RSFrame.seg 52999631000000 52999631997610 0x410400000110500114000114100104514410054550145104045040110105114005514545545114544154555114545445414555515515115555555501115555155515555055514155555555511555555555555555155555145555555555555555555515155155155515555555515555545555555555555515555555554555514555555555555555555555555155555155555555555555555555555555555555545554555555555555555555555555555555555555555555555555555555555554555555555554155555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555505555555555555515555555555555555555555555555555555555155555555555555155515555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999630991808 0x0 D0 7684 = true := by decide +kernel

theorem F : RSFrame.finOK 52999631000000 52999632000000 52999631997610 0x410400000110500114000114100104514410054550145104045040110105114005514545545114544154555114545445414555515515115555555501115555155515555055514155555555511555555555555555155555145555555555555555555515155155155515555555515555545555555555555515555555554555514555555555555555555555555155555155555555555555555555555555555555545554555555555555555555555555555555555555555555555555555555555554555555555554155555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555505555555555555515555555555555555555555555555555555555155555555555555155515555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999631 * 1000000 ≤ n → n < 52999632 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999631000000 52999630991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999631 <= b) (hhi : b < 52999632) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999631 52999632 RSData.cov b hb hlo hhi
