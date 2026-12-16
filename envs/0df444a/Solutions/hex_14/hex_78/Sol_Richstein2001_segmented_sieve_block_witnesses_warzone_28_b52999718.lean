-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_28_b52999718
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:42:42.727959+00:00
-- url     : https://prove2.me/submissions/30d11ad5-f20a-4602-abf7-8c585f9bca74

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999718. Every even n in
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
  0x80030104bb0c826e365088006e080021d08003e500b2fd01860e35d0028802f6e00070080035500dd40806809d2583000010804e08016f7000cd480a8080035b25e34c8052080074f4eae608056355d740052082ae210002d08008080025f02158080100800a130ac020803c073338003c47bd10001a08021f1021e6c801c6ee89c00a20800599017340800208000df012b5c805a0808d23001c5880660802e3f0013e4801c0332c400d208002519cdf2080e495977805d008019a900736882e81c4538002a0809f7d00084c80060808b2100ac08800e1573c4002e043350000e20069c0028080187f0029ac80540802ddf001014800e081c1cf0000e08028080793f0072908056498bb400180802f45001cdc8012157d90001e09be2cd00001480340abad4000808003f5080049d00399500181072ac001e0a0549b00001080065d33c4004e1351a8001e086848f00013c806a01b9a81600,
  0xd14830003a0800cbb00f47480b416eaa40008081574f000164800a6153900048486fc000a4087afef000038803c06020000220823d0d000204803213cd680042080554f01475c8042059fb0003c080b40d00057880040831f00050233090001e080076d03275c8046080086900b268824201af5c00300800fad001ff4801c50790c002a080154903eaa8801202c9f401040800dd5003404827a0801607003bb8834a0300f40042080124724a540801e0971bc006408038d70259a4801808008a5004a9480140b8a191000004800a0e1030001408010bb0ae29880049991e00018080116f0a9230800835a520003c09b398007c60b730002cd7918800d20803cbf000ed480ccb7f9ec0016080062b17c970806e080097129ce4c80be08e88a7000048814408083e7007a1080060b307c003808001cf02c59c8004074afc000608005950119408026,
  0x800f310332908006041b54004e08007c39b6ed881f80800fb5027f688384465e3002c2082d39b00089480240800ac100dd348072112680001a0803b5300656c801014dd2c008c1727e4001201d270000408020690053588006080a3090021e48042873f78001a080001188705c81060530b800a2038c7c002c08bc34002a0800ddb025af8800401b720004e0808acb0003cc80ce080063d005a5880420821e450004cc83b2212a00002a13c224003e36b210005895d48000605cb140000c094548004809ecb80012052ddc000806bee4007e08000a706f398803c080a8fd004bb080360874d8b00004480d2080232901ea608010840240001436b1980028083f96d000048802c080d96d00017080785bb280000c0a1b58008224230405ca2c89b0000c0806c05010d28802c02f860005408cbadd00003880b4,
  0x80ede50008c480245477ac002c0806a750031fc804c8e56fc006e0a438000d2080118d3967b48022080277f039138817ca9ca6000404f0f20003e9927bc0406082c5a50005288098080e159006268809408002b300bf40812c150108006e699c2c000c080766900827c804608000b3030468805603cf1c00c010a824001608000890617d0801a0814d85000dcc809a6da748003008006fb255288801408031430137e080400801e2500b3a0800e083563500005c80060a6ad80058048d680042910b0c01d60802c69000e08811a08048b900501485fa022f1000360807c19008be4803c080b5a3004f7c809408020e300081c8032080f0f100430080de0800c61006ea480465a1668001e7d520c0012cb02380014076a30000a0804f09000b94802408033f101031480060802063000e58805a080b82100045c80060802fa50869e8806608000717044cc80960326d00020,
  0x190c0802a0a2d3c800ec088441f000020819608007550707f4803268fbd0004006a35000420801b41007344807408f8e4f00001480fa080009708001b7024631021e026b64001c080115904743c80181ba5cc0006080010d0800151014a0100200fe6c0001203580400180804b1f03b00c8006080683f003f20809a0800ce30302ac80389de2d4000c0805fd5003d6c80160bd5b80008c09c0800de0313340006081f3eb0000a08078080199707cab0801c0800bc300277881f4081088b0001108118080de9d000120804a0ed6f402bc027e4c0084046cec000815f364000a08020fb0252188012080061701acac808010cb14001e05ed7802680801247001848806e104cec00220cb2980002080009d14a1f4807608043af00082880480b7f48001435a6b0000a08014b10caa94805008011e7001cac801e08014a12b82c0803c0800f67025eb8805408047dd00fc208046,
  0x80021d49df58800c080005306e370809613dbd4008c086bb40052080311902b7b881524b966400220805afb0016e0836e0800d87002f5c82b808001bb648b5c80a004dacc001a0606a00072080139305794c801e0800259512f80807c34c668009e08163430005b480460800ffd1babc08018241dd00038080038b820fa0807208012413de824801827949c009a9c6d08000c3792c0004408007db0036f8801e08031990038d480109b3ed401a0032e540168085b56500011c81da081daeb0001288064080689f01b6f08054080461300163880300801ab101f9c880689424a800220801c2b02a2ac824808003730213148024036ae4000433d6a4002a11c700001a08098f500206c802844c58c002a081e475000b28802a675f9c001408060bb0106f480ba053f4800160802d1d09c2f4802a08015250ba138801a5b64cc008a03ce5000280806c59009a208174,
  0x85b0b0049e1cda1401560aa158003a4b6ec400240801ecb004af4804801faf400300801f7b00cc84800601fe30008008007bb0021b0808e57bba4001263dbf0000c9a8438009c04d94000141c27a8000408000e9092d3080180800d010aa3a0800c5676d8000808001b70172e88034080009508000a74efb11002c0821cc10003688058076b180062381cec02280314740012048fd0004008005db040cb0805a0806713002d248414097e777000024802a3ad5e0000801af50000a3e8d7c004808003f50051cc80260806ee9000520805a0802e33002b7c80248b72b40024080799300024480344683fc001e1e6af800020800e7501c63480c408000894943dc8008080058f0b9b9c802a08006855f77d880960d710400960810dc5000190804e01e23c005203309000d201c14c008602a34000300817c59000160804c,
  0x525638001c08021af09d620830208009552b519c808a08051df0002c883300800419a8168881620800eb10076f480360803833000538803c7d81c0002e06984c002c0884fd100010c802a8006c800540828d8d0000d0801608220c3000744802a0b1bd000320515e4003020e414017e080010d0120f0803e89af640004c527940066080005308000c5133801001203021c006008001cf48a89c801a637388005ea17c0c001803734403c04cbf3c020a080026b074b08800e08009e30acb94807c33e4b4003e08005d500944880220a011c006808074ab008cec80be080014b0471d8811008a7e150000288066336914001c080051b0301ec805028ed1c0090a29434004c0800b9300927c8062080033700dfa8809008095b9002df8816e080028100a24c80c0084764b0002bc802208039eb001008800618ad1c00203ee46c002803036c000617dd200098,
  0x800239107e30801208105f500011c80520689e80048043d8800bc08006fb105b808028080037700cf3080203ceb9000600acc300070080006508001a302715100f008025f70013b081ca19737400a001b114002097b01c005e285de003607cb4e000c20800ce300af24806c093236b0000148028080ee7b001914807205aed00006080007102c13c80c8cfb854017a080288100b6c080240410d8002e0800e751bb7b4808008002a101c7a480160806781009ab0802c57df580004080070900315080182113e00092063a640216d1f3f0021415b7a800e408002f52e7d60800208011a10127fc8040080137b0052ec803c08001c198e0ec800e296c98008464a80000280800853048450801808005d5017b8080f6080020b02387480c2c34fd000dc08009590142c88066a5657c000c662e74001208008ef00717080080800623022640801608008c3009dbc803e,
  0x80715100d10c806a08000fb019b00801a08d40c001cc7229400f002bb8400da02cb00008a080028708004a300c07d014205b9c80032080790101adec80362e5ad8000a36288c001e0804549004788800e086c8c0022080ca25007ae880440801fff05eba08136080055109548481d60800655d688788070080a1ed000888802a080068500e01c803c081379900222c80085892d4026a080122300f1b8806608297830002ec81c8080947b002be480600802b6d0045a4801024e7e4001e080125f1e0b408018b90670001e0800a7f001a34804e218c880026177014003408eb47d000024807e0805ffb00b058802401bfc001ca05adcc010008020e700c6cc804a0800125cd308880120229fc002a0804681000620812c08030cb0015e884e40802a4f025c8080305bbea00062080012501230480220800dd5003b2880ba080057700468c800216bc200010381d80008408013f903e5088014,
  0x80413b019eb480d208016eb016e60807801f8f0003008017e1013830801e03b934009008000890800185045a8d01dc5436d40084080069d45e47483d6087883b000048800608006113a16dc800c03c684006c93123c002c08097b1000bb48010080326305850c80120805d0b018d508068080005906cfa08016080166f009d7480da0262c0006c0800fd301d2b880f408002efb80f808060080002909bdc080620914f6b00001c8046ac1370004808001df039c608032dba664005407715c004c08014bd00558c80201bc2bc000c481574000608039a700953880460800241080029301ee4d0020080931f003c7c80700800989005f7c801a02591800d008001bb0be2d88056087f3d9000124806408000c108000c705fff50596080130d000e9880360803cf703a15c802a5ee5480064039990000c0891d8001e08001073f6a2c802a0a1538006c74b950001e242814003c0800709442f7480060800de758c770800e,
  0x8091450001e4802e08058030049c88006080011904f2cc801208002f90258a8800c080161b001fe080480808dc5000210802a1cfc74004e08000073453608060112aa0001e081c0d50000fc800e08027b9000968802805be18001e153f54003008006fb0085d4803c08044d7004bb480540807705001c148062080fabd0028a881481413d8004a0800119d031cc800a407d00001226907c00300800a93034a94800c0784bc02c699d3b80030930aa8001e2e89ac003a01e018000203c35c004008030fd00087c803c2582040026074480006408064f10008888218da49f8015ad9d874001e08c2f69000018808c0824f2f000080809a08021f1000e6480b68a1e20008a0801ec501af0c80c003bfec0216062420002294d0c4000204e95800220800e8f097044800e080489702e4f88022adf84400602ce8e4000e0831403000238800a,
  0x802b3d0a33b0801808d5a0000c07543800360800c9d621504802c03e644000a59631000060800fd944b9a4801e083e1310000d88006064554000e08c2c0004c080166d002088800e0c99a40034204aa4000e080cc0d004c8880100801d4b07d4d8802a08005e7004bcc80ba080094f026460800c08002f50fc558800e4eb444005820b82400961ce330000808095210005008040080015d0800175164e8100180804ecd028710802a08000a321deb4800e081b5e10000e0805408009774ab9e8800c02a760008e05f1840006068418009615dbfc00381774ac00a60f5af0000e08000290800043a5ff95026a080ed8b000e2080460ed5f4065c5039bc000a080025909fee8801808021b50410e8800e4748bc0064391d94000202daf0001e0caef400520800859121110804457aaa8005a0801127002b0c80160801367007188807a0894340018,
  0x797d9c00500811bc700025c805ed5a1280002080025700fa948022080f1a5002af080180803d730020a0803809a1f5f0000108028080741b0031e0820c04e7b800fa029b740042080ef9b0052b08038081f99f000ee0803c080026b0372b88042084b48700008c8012080341b002cc080648877a802b208fc287000024835c08093d7011f9c801021a0bc0024080025f0accec804a0800b11001be080280800a8b002b508036a34fac000625abf80014066770007e08010bb00aeec80122707300022080f2bf0002c480202d1e5c0004ad463c009808068d70178f4808208002e31466d080440805077000658800c0803b81001bd080900fd0f0000a080020b07e21c800e1160e0008e77dc9c009e080006708004cd065a89008408001510503c08192082b56700099482880801f01000f8c808467f1a403480800fe945760481600834e8f000084801808006df0043ec802a080085f4d8b9080180204000018,
  0x800be1055598800c502c1000d20806811001aa4801608001390f8460800801ba300016082653300054c80440321040048189de4013851ce14001c56505c006c08003a90093e48030080049301cd648024080004705307c801a16b6b0001c03e2c8008c0404e00072080065542985482400800fef54bedc8216080229d02809082320801723000a44801808001b7aae53c804201ccf8001e087fcc300015c80120a37b8003c10026000080800209014a50804608000b308007ed01818d001205e7a0003e0722a400460854bfb000258801445a010004613a75400482880e4007e056628003e02c36c000a756048004408016cf062d80800c08053f501583880ea09258400eebae1d8009e080a2290001cc81380803d3f000a4c817e080043f00b1f080503dead0010e066e9c000608000efc9993880be3b60dc006608001a308005f30126010006,
  0x231ac001c066c9c0026a4062000040f3f18002408030b9016b908014653638000669d48c002e0809d010030c0800208c6fc00c608027d1013b5080360301cc0046025ba800080825a750001e88172080033d0171e484163bddd801e60c08e4004008004d53bdf2480060800fad0546c08092080b6e1000a3c8004097016700000c8078083bccb000444806e0801163038668804608006b906be1480b06b0b84004608ee900134029b88003408002cf02fd00800c08005fb0161b8801e0d6974002690ea20002a23ee94019c4c491c00441920d4002e26ab70003c7e8b68003c0801ca3035d00800e0800d1f00147480660800049d21d98800a080e2d300429c83f20736a0000443bbe8004201ffd4001a0801bbf018560806c0d3898019c080028d41dcf0814a0800bdd1b0f6c804a08002bd4659e8803c31aad00054,
  0x80933d00ab508018496b80000c066778001e2a6c4c005e080c4c9000270802007f3f0000a0800f7f03e10c809808004250fe2e480466e18a0046a0802bf90cc25c844a0519c8002abfd47c002a05bff00028184800001a0861dc00fc0476b4006a0800ae5076b00802408023c90b6f888044238010001608000972f421c80120842d3f000120801e0a2b7c00020994a0002208010e73c51b4803ea08b60002208047e100278480540298a40014113f2c0004134e8c003001c1c4007808002f50b2ee4801e1e025800960d8d74005a080024b6be60882a8080ae05008d68801c02ceb000060e1b640054080928700186c802a2e74a8017c0800e170028f0800a0800581c49884802a865158001208065fb0015cc801808001912461ec801e01bc18022e0803463037f5c811a086f36b0001988132080015102d12c8020,
  0x800b152fb254804a080b309000310803408055b7000558804a0798940244080e0d7000dbc861a08002cf00a988801e079f54000a0207d8002015a9d8001c080060d143bb0805008008590230508070085118100039080020800e5700171480180801a89000b9c804291b68800540800cf700119080c4144a68008a0801069000e04809208c21000160800727436fd4801807b654005421df5c000c080026508002d700a4c5002c39578c00424ac3d800a808007c90064b8826204737c059a0800ce5002070800601f2cc0054080050300a05c80480ab88f900000c802608042290043608030118b40000a080038f09da1c8002507da800240929d6d000020800608032f9016414801808095b10001dc800608047050071c88078080d6030004288006080037300eca480ae080025101b5c0802e0feb14000cc84924001edbf5d00044070738005a0810d3500431c800408000b5098fac800e,
  0x8004d5129fc08014732dd8006c0dfac00082085bde300003c81880852ba3000374805a086b81300017880100803c0d00b1788156080a0fd007404847c0603bc000a7222e0001e0805d3d010884801e2d27780084288a2000020604f4003008077a700797c80ea1371380042081f35d0001f4803c06be7c001c172d7c0036ab5cb800920c9ac400480b683c00520416d0004e0801a05000c6c8086080078b20bda8805a0801c8b00262480ee08011a1019a58833e0806b41000b748078080187100532480160800503c884a082d824fcb000c0080c4f1001030806c1dea78002e6dfeb40002080020b01907880040800c2f03717080380b194000340802e2508f74880f8162538001c5a387000060990e4900000c80180803119000ad4802c03eda4000a0802d8900bb98805c080003d0ccc1080300805f09002ab08076099354000c08056330046bc8024,
  0x8004eb005e2c801e080b1650003a880541d72d000027f518400280800ef9081c548054046b84007216ac700006080135701500c8068d77b14000c024be400220808e910001c8807e7d4114000c080036d01911c800608012b900394880060800071080038b08a81d003608000f1021f608098080130d00203080de08567cb000274825e5985c8003c08115070020008022096da4003ec205c0006a08001bb01b4a480200800ab5004cac80280801f3900e3ac801402018c000a080021d5e3e60801207a3dc00c608093b5000d50811004ebb0010c081b1450000a8801e08007cf05b1ac82960800737012e3080dc0801517026d188018080110b00de18800622fbb40068080a475001204801c08215230001148110080384b000bbc800a080315d0061e0807e1b957c012608d7213000018803208072d90033d481081628d4005e02da680056080095f06460c800c080e3e10003d4802808006c505fd0c802a,
  0x8f6ff1000048809093e238003e0800c1123968c84bc4eef5401a20806c190002d08080092cc11000010803c080142f1752e8801616cd94003e098dd00010408ed0000213ccfc00540800cf7001394801c0801e0708d1d480660800e17002ac080180800f7f117270801408026dd007438800c0803acd0306b0802258fe3c003c03d0d4001e0803653001bd882ee0800fd900696c815e0806697007640800408006cd1fa80880380d28f8015408c720500006080565acdb4002296093000620824ea100022c8138081444f00011c807e08002f900dc00800a08f948b00003c8012051228007a0828e430004c4801c080067f0e9ae4807208a2e8001408005c900787082d008003350053f08046080395b00234c8008d67b94000ac36cc0001eb1c4d4002a398d900080b474900028080163d002b208158cdc01003a2bcc72c007c10003f5005e14800c080334700819c8054,
  0x80072700d31c80468c0838003251481c038a05b9a00126026eac001808009e301d21c800631641800240801087039a3080460800d85002094804e080025138cda8801a04adac004008019b117f3dc816e08042dd0013f880140815d930000d0825c2875680006329acc002ca3f3e400520915f0004e0800fa300f96c8050a6955c001025428c0086cb2c28004808018070a9df8801e01bae400586d8e4c00180815ea70009fc80f208001610800241012879006a08003d110a4b4802607101800e208002cf01be3486800800443004cc4800408039eb05000480120cd75800f001a478008a0809ac300216c800e080023904d8a88030080015b08006a301277900540802923005cf0804e080062f07988c800a08272e10002a080260b1d3c00ac080112d52884c80020803a63000628802e08012293b667c80364d64f0001a080161b000ab48036080039700adb080060c1ad4005e,
  0x19b598040608006df00404480327302880006254c5c003c0370dc005e080fbc50005b880125c616c006e0360b800460800b5d0271bc8044081b65500010480a00806b05002a6c802c07bcbc00304f7f24004c080403f0007d4800208009ef01a9f080180800e2f002fc080c60801e7100539c801008000890582e4802408007550047dc80060800515425f4080de433a94001a0692b000fa0808fd5001e84805613eb90033002bb10002208023d500230480903125dc001ea26f9000241365a8005608000659ba80c801e08001a300d700805eae34bc008008002cf18e44c80a808010251f50a48280bee2f4004a029ba0002e0800199080020b04b30d002c81de94007c852c9c001412df0c0022028b4800a8076278014c3ec4a00010080006b03e040c056021f14001c0b6b8c000868e4440022085345b0001088032,
  0x800167010a4081d608001b1072b8c807605c4480038080029500e78880302fd38800060800097121d8c8040080085d35364c805c08152d70008bc8006086621b00002880160a2e6ef00000c810408aeca700005c82820817c950006108088080000d080011b1da9c10018048db000860813c5d0003bc802207adc0009c083c28019e01c68c00440804fff02ea54820a3a021000100800295010d70800202d3ac00940487d401041bea5c00a208000c71f03888004080002b1c0fb08044050e48002e080018d037044801408331310000ec8028080881900bb8c80546d8b6400ba08018fd25bb58807e0800b150058ec80442f944401de08000710209b8800c08211c10000c08012080144d009a7480480803f0b00048c800801f9b400660814b190003508010138330004208b6ec00ce08000ad080028d0289110160080050301e15081a601c6e4004c080b74004e080016f093930805a101b14001a,
  0x8000b308000e3035d2d007c08019ab10dea480360803a5b01285880200801b551567d8803c080d9ff000190806c046648000c5a6860005a080b21f001cac824608003470067a080e208017f500c27c814a08030fb00184880744c6220000a0801f1b000984804aa3c9e8001608003130070bc800c08007b50059ac807a0801ce100ce0080be0801feb039f9c84fe080069d0b1138801a08021d702881480040b9d6c00260800223033e00804008055f300048080aa081a64b0005ec801e0803173000cb0802e5871cc00020800ce300e0f0807e17bcdc0018b413040082021360000808053e90073f0800c08204d90009f880120909f79000014808a1f100000700812503000d20801808085ff0002708026097359300002c805802493c014ca9cc5400c40802231007d4c803c03cdbc005a0800611002748804818a3f800de080486b01850482423e66d8000a03654c00260b4e82d000008800c0803ebf021b608190,
  0x8000e5080018d01f65100261da20c001c0800f170013ec800806508400060805eaf0003508028080029503a68080060803e05005514803e030028007619dd5400500801ae30461a480dc08964b700003c81fe0800067048828806c08009e301ba208156080009501e1a4824c0836559000114801408026c900dedc80180800209010d6c804e103268003008043bd00fff8800605345c003c01c56400040203ac00a20802e030009d8801208013df02469c803ebed728004e08a4e4f0000ac80fa08065e300139882123a856c000402bfec0008bdcaf4002208061c700235881021adc6c00f6213378002c33148000660800397061de4805a08004453280008042a51f5402fa076dd801420e637c000803a0e400840801a2300ad8c808808018d7002c4c800c047c64002488f6a400b0080b599004ab4803a590238002a07d37c00240800ffd1a223c8050,
  0x127f0c004cb8257c01d6330d10007021ed90007a02291c004c0800b9b00972c818811a20c000a1d256000027c5dc4005e080010d11b560801e0e1eac0060021b1c00ce080405d04616880400801f390017b88032080d261000a5480120800bfb0184008250456ea0006e0800ceb0dcd3c8018aa180c007208001eb012490812a08000c704e96c82961f1c50009c08013eb00f5188004080017b028350824c641a1800d20d20b4000c19b3e400200a52cc00602dc6ac007c146574000e080013d00b6388022080177b001f148044081b6a30006a4803a08000f105e4588024080035504bcc0806c5ac1c800020800043080012513875500240352b4004e10c30006540800713004598817402e8100018080040901a2408028080e07b007050804e082d3850009b480063f9408000e7cc2a4003a01a0b8008408001fd0aebd082a0,
  0x80919900055c802e363b10001a1d806c003cb575ac0034082892700009c80380a91bc0016080298f00db60803e17468c003c0801c13000fec80280bdd14000c080e027000354801a0ee070006608049ab0053b4819051afec01dc2c8d5400660844b4f00032080040801d350185b8802608000950a6e5c800c70b964002e08001af01e9d8800802e26800be08007d30028bc800e6a83b0005207692c0014080035539f3ec806420739c007208016090015a8816a0802c5900382c814838a9cc011a0804031001c208036080556300bb74800e08129e5000bf8807e08006531bb8e4813208001cd0b25e8805e080130734e65481ac08019310177d4815a080110b0531308104080314301872880187c7128002a081a9d50002cc8082303de0001e039624009e080e851000448800c08005f30209f0805a6e0b2400040800151278064800641f0580024080007f03e9408086,
  0x4d89800180800a99004668803e54617c00347ff1c400d20800a630135c0800208031030056fc801e08007bb002f0081842686c8028808020ab000e88802608788e10000c48006080a9a3006730804c0804c150046c8800207ab9c000c0fdea4002808000610271d4801e0eacf000300820f0500027080482cee60023a08116510005ac809e227e9000123e61c4001e080026b08004cf01a591002201c44c006e4b0bb002920ba80402e4080097700caac801c080011506bf9480840f0c9c001a040eb0001e2f7b0c00340801eef037bcc8002080eb9d00017880483ab5c8001c08131950001208020080083f1b82a0812a5bbce402d608008f97f8a2080200800083080010d02d3210004080fb750001988054644e5000141cef68006408002570d98c0802018d300005a0803a31001b448066080017f016180802a06041c00d624498001b00ae7e002ba,
  0x8039eb00078480460805149006918811c08010f302b0a0815608077c500085c84600801021000e4c80140802c230008fc800c0802e19005d74804867d12c001cbb91f400243bc274009002b3bc000208008dd02b000801c08000f107fe48815608089d1000354810814b164011c32bf9c004c9e2f74001a0800b891d8b5880ea0c502d50000048060080cedd005504806c42e3a4004608013eb0023708012080020908002690173f5002a354708013e080050b0d8dec810e080076d04bf00802c20cd380018384bd800341ede30004a08012af0b5a14805434fffc01120bded0009e0803a5b0030ac829e080980900c738807208026150502a480c608000d3031c388026080254f0051a4826a118dc8001e0800a3d9f017c8004080012500d7ac800c0800e090093848032080c34f00567880360396ec001014802c004e0801517001440803e158f14001c080a09d00033c81b80806faf003a248052,
  0x8360610001a480029f1c48007008346ff0002888026c21bfc001e08000c70b9fe0803cb873c80010080049300658880360807f4b002b2c8122080013700ec0880c06b32e800721ba8ec001e393358007c080299b008d0080020800f950035ec8046080121f0153f0803c080035f01e01880061a8164000808003b90078d48042759898001008003ad154488804e0a9cec011a08b1493000078800e08003051e52fc83000803b2305533c80100800b8901b62480060807d1d0058e0801e0808b9300edb4806008127c00989c71a4023a0804289002380815408026c3004698807402831000c40bc29800240800067080007116d0a101100813b0b000800804608046d301f4ac802a01c860004e084530b0000fc809208003370d2c208060b8a3e00054021428005220754c0008086d50d00020c800a143b50002a6f53c4004e2490c0003608008a50020dc801e080bfe30005e8807a,
  0x36ebec0020080005910689480060810e490009b880d8080ac610010288028080065b0038e8801202cae40038d6462c0088539ba4013e08030790016388024183480006008003f500d440801a080786d0043e48034983d6c0044080013d08002230146cd001608229f3000db0800c080029500a818804208006f701c8548002033fb0004608009f50d89fc8026081719d0001b88018119438005e080156b00392481f40800d5588d8cc8060080009d35665c81c67dc808000e0800ffb4e461c803c68a23c005298862003b627debc00187f3504001008044bf01317c8030080d2830052ec8038086d5d900005c811e0803b9f000468808c65d040007e0ce4dc0048080033529780c803a080f02f0003c0803608037a300078c80420800fa7008f70803e47413400582b3cd40012080a0f3001080807e080265901beac802c3428a400a235c61801cc08000c713899082e408092bf0002a8829e,
  0x800ec312c42c800622f6b0007e08013f9011634802c0815bc034208024290030588022080006108000c12e07650044080010108003350140150040080619d00066c804e08ee5ad000030807a04708c04b00801bef0220ac803003d85c000a0800e710022c880440800c890eac4080840a6f00900000880060800b0300577c800a08006230037988006080042716e45c8006080028300f7808048080006b05e9b0800cad49a8001e0ae6cc00122f22a8008408021c70016b08042080373f021ffc80200808f4b00ec0c8042080591b01712880280800acf34bdf880540f2c700008c3e1a0000c11a1180028080044506f1c8800608046030066fc802a04daa801160f13e401d808016130060cc819a0804ab1003d18801c080010108003d7011eb100720868ee500006c815008061790002dc830e07e8b0001808001d32f2cc08030207ee000dc08001bb01018880c00c8e680030086f4930001c880020800f430022dc806c08004cf004ba4801c,
  0x80038f01e628800c1f7a20003a048b94001808000950800611047305015e26f080004e080032b47c1ec815408000c7a8078c8030080094305b92c800e080549d00184080d0078d20008468e00800800fb42800ca081389500026481e20dd6c000f408346c30002e881e0066ac802ae080425b01100c80040ab114003235b4b0000c054448001602b64400020806971000728803c08bc70000a11b8b4005408168df00015c802a0801da503f4808090080044f015960802604780400784eece4020408a715b00005c802a08004fd00b518801e6ba65c0028b7701400a20804283000648808a080d23500030c803e080195109f1a882c40800445003b60804808004b10ed0108066081fe5b0002ec800408666e50000248042080002f0800059c10b19002417e8f000320c9c5c00160801c190013e0808a080732100099c801e996150009008016eb0c6f308038080024101234080b2,
  0x810df500508480be0805bfd005598801403d660003c080009d01d1f8808e0827a2700021c839808016eb02c8948034156ccc004201b9f0000e080142f0d485480160800db754d2a880aa04d8cc010e0801d69000f58804002f898002a316e2400020b182000a80809bf90007d080ac45d1b8003008022e5014898802a080031300ce4c801203ab6000362abb5c0050084604500045482340801567000bb480060800a853c7d60807c08dc4d500004880321d2ae4006a118470001208128ff0007d4803c08000df0800125034f8d000c0821803000ffc8036080116f001350815838cba0001c080025908004cd009b2900d401a2000016080f65300039c801e0800f6b008118806e1a7e3c00280801b91006aec813a3d061801966330b400cc080377f0005048066080078d58e46881400800ec30983c881a819ed68008c080010d02578080b4361178001c031fe0002022c5200054,
  0x8046010110608168080c01900851084c092dcf0005c0800985002ff880a0083226900043880084917e8001007b018002c080b7d1008950806a05d834003008015c5041b14807a0474e8001208017e100113c8016d220e80120080011505b78882ae0ce88400100394ec000e1073000004080929900f5e8800601f524003204d25800701b87a8003c08000e33a5ed08002082455100007c8042450338002a14440c001e080079f035a98803a0801e17007a3480b0080093500e51c84cc089c94001a157af8000a0e64840096cc68280020083a463000118800a08005519b5e24800e052a78000a08002ab08002bd029eed004e080118300c43880e48902b00030080158f0051f080a40811ce3000178827408001a50099c0805008001250d58e0805408000533537888018081ed150001e880480806a670002a88066081e95500037480160af5c000746ea4d8008a,
  0x8001cf008ecc80183cd97c00460814035000b588602080011b2566248070082e61f00039c802a0800c110018f0804408042430041a880c413d46000ba524ab4008a706a880012080476f0033cc800808030710060dc807205ca40001201ed0c004e08003f50bc500800c08086990002f8801e1dd274012093671c00240808fb700b5ac803a08010690014d0802002cff0002228005c000c08093d70005dc802008011d1156e5c80ca080a427001140847a47da7403720800a1fb40dc880260807d590134fc800c030a540060147004004642a7b80038021bc8006c06bf90001208a91c00120298580018080049d010bc880301335f801c20800455005b0480161f0968000c4356f0002c59016800541277f0001c08000c1061c38800208003ad23e834803c02cf1400b20800137202f38808a080005306c39c80064704d800bc,
  0xacf6ef00000c803c081562300044480c608026b300d6388144080213500b55081b8080788300b12081d41a582800f603c5a402e6611e80001808105f10008d0800618f36c003608043ed000408809e080634f0198bc802a08006f70bc70880ba02d80c002208167f900129080120806b1101c1dc801e0852531000390802a0c714c001a0321b80004080078d3d90e0804e0800e1d7b900c80021000013d85f0080060800b032a211480940800d2b00b76c812215ffe80160080051b0056b880c2043cdc017208016131b41a0801a080eb3100350c8018080378d06698c80220801a8705af48801a02dcec001c0801c8d0226ec800c08000c50800223040bfd006055332c02eeac1b38001808d76800aa080035f35779c81968873b800cc1dc2b0002608007572437c4801208005bf0227e080121209ec000c0804c330008fc803a080fef500093080a40805c7d0008d8801008d53cb000018801a08615a700013c8018,
  0x803e2f05c3f0837e01dc84001c0803b39003c8480620805f1100ab68804003ed4800cc0801ec10124e0802c08016f9122b48802e33977400240846b650002348032039100001cbe69f8006681bd540006040dd00050080582d00041080b8a0b5a000a4080026b031798800a0802dc500711c80240806fcb000e1c800e03c52000060806251000824800a0c8400006008002f901554080e0080011b00f88082b2081fd5f000554804008405610000e4800c0800a6725cc2c80141d764400285c6ebc00360802d650119a0808a0800f294ad5ac808401afc4003c080023900c30c8032080048b63d0d88082080640100114c80f0080018d213dd483922193e00072717704001c08001c100d94480aa0848da9000230801e080150b006ff4801e080024108002e3006339001c6a6380000c0314e8000812f248001e0e155c002208010850454f880c60800329036f9c8078080012508001a31a313d00c0,
  0x803d3702814c80420800a6f0188d0835408560930000a8800c07c95000aa0805b87000a9c807c080d973000bdc800208001cd07b980802808002dd646770800808011630021a08024087c68001c080103913a820801acd0fc4001008000970b6bec8080080701f00df6c807e2b969000d203de5c0004042bac004432c4f400e808001cd7ea80c80b681f76001f21d4f1c01560804f7500359083a8080028702260080cc08010fd00540881801ce9c8000a08787d3000024801458353400048ac8040078083919700006c804e026a48001808002d70398b8801e080085d04113c802404f34400180803cb501d28c8062047ad0001c43ac880032084ef7100008c80040801e25012a7480780801d7d004a34801a080803f00075880580800265146c58802a0800ae7942ce4843a080eaf50010708052080348b0004bc80240801127001eb48026080177b0cd5f8802a4fd954002208004cf021ae08038,
  0x8003fd00ac80803c1c59a8005a89e2fc0008080091d1d55d480220802a83000600804e04905c00140801d75000ab4802a080166d0061b8807808058150033f8801c317f40005cb81828000cbffe30004e1abcfc000c037ed4004208021f102ca3881480802ce101807882d6dadaec02600a6984032208003fb2cc2c8801a080055d029c84801e080094f00e6c880660a8404000a080004f1337e8805a0cc24c00380ff6ac0034180000db88e7c805408009f70039fc80388a28ac004608006170a4da880200800b89053888800a34383c001a08003730f0530800408002e7042a0880b0080037101b5188006080acd90004648028bd740400360800a215a9fc0801404be08000408002a531947080307422f0006eb2a8cc003408743ef0000248006087cdff00006080020800c31349b94810605d4500006117c6c00e00425d4022c080328d002f4c818c,
  0x912f8000a089873b00003c804e0801d87000c78803c0800f2516dbb0803e0801f9100a0b480a808009c70b4d6c8010081f3a900186c8024080001f77973c8012080027700da58801808063e901c7e8800c8d4fb00008080019102ebe0801c0800329004c6880660c7d040002ba7ec802ca02372c01ce3d1cd8026a0c80ad900000480280800f4f08018480540800923003c54801404229c0006077698005408015910136c0800a0801b4f0c642c80060811a1d00012080ea080150b06db24801e0818bd5001fb0802a0436bc007208007cd006c7880020220c400120801faf001af0808808003730083a080782549d000a8326b200030080044f71160080360800b99001ca480d80800fb5047874803c0818f250004ec80120800269008508802a0806f7d006504805c0802b69009c1c839a0839e5100010882c0080a6ff001f4880b408eae4700002081721b0834002c080011b080036d027645002e08003ad032178803c080024b00d5f08048,
  0x1a2ff8004208187c30007a4801406a88c005408cddc004898df64000a08000e91527f08086070d24000a0800a4917c430803808300bf0000a0805e08042910350f4803607da18001a0802d890084ec8012407ce000521473e40014879e8c01c00801eef16dd3c80d8080037704208480e60a800804ce08042b50006d482aa08002a109c888801403e8000018080057700a330800a0808be1011fdc8012481128000c0ee080000617820c00624765f000280814f47000660801a0800c7300502c801c02ad7400260868d890000c88064d59c600090080035b034140800854f770001010000593042f0801e080128f0054fc801a073360002838ab700012100002935efd4801e080bce1001d70804e081a0cb0000b480fe01eba8009c08003370be0a083ba0803c11017efc814a08003b90503f880cc08018f500a30080640800a7f5139188014076990000c,
  0x821e59000250805e6d7f9400620d0750004e080cde700016c8052081ea1f0000f08090084a9e1000030802cd4fde80022080074f9c6894805c0fcd24004c04a844003019371c009601f54800240364b00078080202d028da0809008070e5002ac0803203766c003608041f30010f08058080013d0af8c0850c01cf58019c0800bc300cdb0818c10001fd0186788066080ba29002d6c802623b7c0001e08004bd0b435c800c99eca4003008000c1017e1c8018080006b0a02ec80a80800679206eac80120c3a78001c108930005a0305f4000638eb30001408064f10008a8801c080006589bf50802408b91fd000018806e08004ffbf672c8042029ac8020e0f378c02760800985009420802608b7cfb000094802e082996f00079880742d52d000dc080b65f004998835c0800209009ce0807008003d70045008014080c9050095c8804e0e3d8c0052088f9800d8,
  0x3f9f9c005a01b79800300806ccb000d98809808017bf0040a880d0490bd8032c0802f4d03a450818c0a3b58009a0a6f3c500000c803e081545d002578800a07ca94000608059f3001ba8801408014b1017d40803410621800260f887c018a3ca18801f26af2e40008353dc4000c03e164001c73a244000e6bfcc800d6080020901745480a40533d4006a0808eab008df084325489dc00120802a6d000ac88020057fb8000608107950014bc801e02d4c0002a34f544004e1be5d0005208003a11ab29c80680dc6ac00be08029e90116a081b20a682c009002339c000a081de1f001668804e08001c905ae4c80620805da3002638805206471c007a0800a85007a9081600800a930cc810801e0800d0f003294801817e23c001a080009708001390aaa11005a5a558402b805a1f400f00801f9700eefc80fa08002a544dd388044,
  0xb5582400220800337005ca0801a08001671fa7ac8190080038b00fb7c8258080078b0571d480620826fb7000a58802a2adfb40034036e4c001a09c2380004080bee500666080120800bb900756c803e674200004e08442e500017c81360800a8500a488808c038ae0001c01d2f803260821deb00013480120808cad00e9a88034c5523000300e1ed0002009d06ef00001080121352440034080180715e66480080832e6d00018480a00801327088e0c8092080359b008c90838e0801625003024804a1857800034080904f006d08803c510f60000808012bf005390801e1a4844003a02b3e00050c68cc00064080de61000168801e080079d78c77480360d9650003c08004b1041718808613b86c01ec0804adb00049c80780801fe102c1dc8082080004908001b71d538100c26f46ac01a801f35c00240801a23002d6c800608000a70800241030a99005cb2436000065f2fdc0004,
  0x8016c301364c81140ef95403ae9bf0c801480554b80020080ad5d0025a8801c08003cb007ec0803e03a5d4009a82f4d000a8084d2b7000240815c0808ec7000348809808014e7080e8880120f4f24004e081625500068880400801c2d0185e880020803a4b00199c807c080010f014fc48024748b840014080650b000f5c80400804a0301b1ec800c04c3ec01a620d7d8019605297400860800d3d01e59080c40800d2d00bb6880b008002ab03a17882d408032630006008006065c1c00123cbdf000088b36c000700831ec10002a0800c0857d27000048802c10cb50007c08004690119e88174080006795a63080c859a700001c081b1b7001f9880020db8ec00580800907007164801a155da0004c08ad3800bc01b9d0018c331c580004080025f0dd2b0803008189c100267080da093c0e100003480220800abd001cc880140713f0001c080029529a97880aa,
  0x8000a7109d0c8018024094006a339bb8001847e09800060800af11538948012081bddf0005b880060e2a4c00b01d8c4c01440800b03349fb4801c09bd6a500000c802003b53c00281682dc001e08002dd022080802c0472d80016080057729a48c8020080793f000bbc80d00813a6b000ec4806c082853d00072c80145c1a04002a06af18003402eaa00078084facf000090806e080077901004c804c15eb7402be080001f0b748083660809a4b0001a4800c080ed070004bc804806684c002c0803d7306659c8024080cc910010dc800a08000e3080023302c839009003733800b620c27c001818b554003c0ca0c8f0000048012080006b046700803c080011b731138800c08bf300054080153d259f78814e0800a6f001944801a080eae50064e8800c02ba2000b208012b32a2ff4802008001f308002810088cd000a9aeb88008c029630003c01da88004061e6180026,
  0x803d790095dc805c05fcbc00ea080267b03f220850408002cf04425880540800a6700529080520800191ab26348026026a80002408002d7005638800a080f0bb0000fc80065e3ea8017a0801f97003144806608002a500c8888042080139f0c42fc807804f77c01e00469ec00840800f5931245c8074083ee190000c48046256c980038036208003c0804e5f012a40804e080177700ff448028bc5a0400140801b650087ac8256080019133db00805449852803dab8bdfc001e2000005a502f880840800409100d2080100802acd0005408002083eb870000648004080076d75780c801801a214003c7029b40050043c0c0028062fdc001a0821f7d00008880360807cd5002e24801808010c100292480820800c91089a7880784df74800420800185042eac80360800dd5063a98805608008dd035734805e08000c5060480809216388c003608012fd007150810c08004d5008c28834a0243dc03b4,
  0x1dcc080058080071300895880fe0800b7b024484819e330910000a117a5c001808284ef0005f4807e3f8850004201a8bc003c01e60c00360d22b8005008016070a0cb881fe080eb3900014c80d2081a4fd002158800653bc24004601ebd00072080028785ad24802c080021d81a76c802808d1ec9000054800c0803d030004a48030924444002a0804cf3004f988024026d9000fe08017d5021d84800422f1c4000c080c1970007bc80c20801cb7003a30806408087c7002ad8808008c812300009880fc0ae2b00202ab4314009c14ee6c001808037750060e48054080017f047e5c805a7413d8004408016f902cce081541c5e5801b8791be800fa08000350d5804801e24d5d8002a0800e71005e8c800c21b514000e813cd0005408023f9016c58801208058df001324800c08142370000d4806a06f7c8003201d1d400421827100022,
  0x155a900018080015d08001eb00b761007e2b5da40012697380005639955c002808000b3d6c44c80140282ec000608097c30007d08090187e10001808168d1002c008016434874003c0800061080009d085aad000e028c4000580803a130033308006064b8400241cea2c002c08016190075dc80a603604801140818dcd0000f08104081ace10006b88108036ec80024072a10002211fa0c00f05bc554012c080083f234e7c83f60805afd01177880320801387000fd4805a13e2300028054fc0000e335e0c002a080042d0049f0800a090bc400143150a4001c080b3cb000f54802023110c002260c85800380807ebb012d28815c2571b0012a082068d000b7c8080080518f021ac48004048e3400080800aa9002d648036080031d0181e88040b977c8008c0800aab00b8c080d208008bf001d8c807e144b2002ac0b0e0ab0000088018,
  0x8000fb019280805a0599d4001c081c41500162c802a080085f02364080f2086c88d0000748034080705100f36c800e08005cb86441880520801181024a2c80320c035000d01893300048080067f025da0805a028cbc00860817ae90002e080c44251a80020082bde9000218804624a71c002a03a3c8004a0708d4004c4a463c0006080010107da0080081c0870007808001cf00f1008142085a72700003c81bcbf2e9c04f4080341300ba5c8048080069d9e75ec800608004273b588080ee08001eb0a5ad480060800b2301f2788056080042d8feb5c8040499524006c0801a3f17261480b00803d6f02dd6480423893900024578578001e08026c30a0c1c801c1013c40020080587b02a094805e080b819006e5880b402d330002c0c3dd8000c080166d14b220801c08001bbd806d880026e0dd4003a08b6ff500003080a20800445093e7c812608007d355c920813a7ecea4044e,
  0x8009433f8ee080ea27fec4032c0847a830000648004345a14000e081cf2b0005908052080a37300396c802a0800529007038801208005cf00594c80ae080e6b700274880c617e32c0008098e779000014800a080026bb4fd98802c0800551002cf0806c24ad68000c3941e0001e08003a9005e6480300697dc0282080208900df40817208003d743539c804a022318009a18e1e4001207323000308fe9b0002c08041f9000c2880a201b69400960b733801c008043570018a882000803be100c688805e0a31dc00de08007c90031b0804e08745d9000084807208004cf0052b0803e08025ab002b7c800a0800293031a408036080008908001f30376ed002c081651f001a44806c0800fd901ec948004081a251001314801a12f9580004080115f061e60800e080151f01e79c8010080059518d26c80440800805019594812008011271479f485160c6e5000f008001e70f187080580800bb70067208036596db4001a,
  0x8004fd95b24080400802b97001ec08156a80f0c001203cd500020080155f106990803402a6a8003011a46800020810345002e0c80b40818f590000ec80485f7b3c000608000c7728260804008000c101b660807e2c928c0096080048b007788804a2d49dc00b2203f40046a029a4400163243c000bc0828e0d000068800a05ff34002a97b7200018582510001409fe1b10000088096080499700c02c8090072a6c016e0802173022160812c3c27f800460a944c001e080113940d34080200800d810f8980803647d19400104f99bc00320f91f00016156234006c171eac00c80801a5100114480d20268b800180800427ae82e880e43f0da0004cae0b8802e408001cdb44400802e0433ec004210932000540800fd10296888018155d48002a13a9ac006c08000e908000ef0542c500321ee8b8004c,
  0x805fc50017f480f8d46a940012080b6390032508090081fc4f0000b0800ad9307400680a6094003608002ddad290080880f1bf000180252c0001e5c65bc002a022410000659def4004e080d483000d6880483a6f38015211647400cc4729cc0198080543502b96c8046080007f080032b12480100360828dd5000774805004dd1c0018080327b00a60c807208005cb07a4a0803a02f2ec0260080c7fd00487c82ac8d9e3c0010080014b08002d7017a6d0002083bfed00023080b4080001d950d088016050034000c0803509027e4c807e0800a21003c78804e058cd4000e043e100028083541300018080260a69b4005208395e30001b0807e08050b700153c80923f0bf0027a08000e30200348014a3695400040800649334b9c801e0802773019dd0800c080151100100880387633d800905403b8008a080cca7001934801096672c004a45ba2001b0,
  0x798af800181789f8000204a9d400040811be700186c802608197bf0001c0801c6824280044029a80000c524158001801ee6800d008002cf00dc98801e0806f11007f74806e080067f139880803a08015c520bee480443666940286043e48023608006c50980e4808a08025e10023d8810008000e304a1d881b814f4f80030080179f002d8880280810b2f0000d880ba05723400180808f590020dc8014661c1c00822b2d6800bc080030100c490803a080d0ff00078c800e0bc900005a02c8dc00060805125000f40801e0728cc000408169570009cc8026080007f040f10804608049b50128f480c60492a80048080619d002148807808003d700895883200803ec300543880ca0b1e1c001a6cbbd0009c36a198005e0801cf905cdcc80181235340074028a44001e13f7d8004608057ef02e9ec8018236b14028a0801f801ba,
  0x870d000520802eb700308480020809a75001bc8805a04d77c00f60800241149c08828e03d62400be08000e3223410801a206c54000401efe40084ca2d14003208002d7069ec883f616c37c016e080016108002ef0785e10022bac38400c00801e130022ec804e2b230000240ade680044025f70000c080ab73003de88010080028d504948800c0800b2309efa080060804ded002f7c80363a9038002a080069d237204801e2917f800420806d7f0057e4802c080d8ad000a0480463f1ad0006c08001190342188050022558004808305530004588006080024102a40480460807efb000e1080180800c618b08608018038cd0005037de70007c0802905008c5880606fd2d80024080006103f9f0800808020110007c0808896cc900114080010f425c2882c60822733000254803c08064a30157f48166083aeb500058880500826ad300042882680800935029778811c39dd900124,
  0x800dbd01560080080c4010006c080bb5b001298800a08000ad080010d45a68d001408005091b826c805e080955f000420801222f2e4006008001370b226c800e021da000304b08c0009601e42400340714b4005a08002230800241012769001e0870a51000024801a0c53680084b351000004080281300ee388012088362f000024801a17432001e0180da0001834fa90006408001390120d8801a08003010850f4802e088c0390000488024080363501ec3080260aa95c001e0804043000ad88004029e8001ced136c4041a1f8cf001be080030504d47c800c5f7d0c005a0803bf500701880a80807fcf00c8c8800a0800527011544802a0832def000150803c080009708000c5172ab900960802c8106e454802a0804031032bc8801a08254cf00024480120dc7e0008252d5a40024024e4c00a40845740022037d58007a08135c500016480402f93dc000e292c180024,
  0x800755003cf4800401d2d4005c20540c003c24302c003c908bb4003006d694003c20d55c00ac0801b47005ea48060080006b035fac801808022210019d4809e0801ac901d44080120808f530053fc80ac08000b36cea2482060da548014a69cbd40252206900011e080007129285481e812fba4000a08045af0013e0800e68453c000a0bcd3001220298b400e2051cd800320916eeb0000348016080006b02e9c8800c173a00006c08000d30800107070ff9006e1406cc0022084425b00013880320804639039efc803c1516cc005e0804291000570801a32033c0010080011b080022304b8ad000808044a5002a3480160803edb0041a0809608006bb0042cc8162080107b0011108050ba79f005b008016130078f080120806403014fac80020802669004628803c091eb00018081412f0005e080d002e98000384a6bd00018355720001c080027733ff188054,
  0x801d890045d4803408001fd04dd3c8036080004305340080080813b2b002db0800c0800bcf0bfb28804e0805363000f948006aac390000a080079d054444801e08000c10277208032026fec002208019c70b5728802a0802f6f000b1c802406d4ac005408154d900048c80d8023eec0398082101d00076c801c080017500a83c804a080017f00c3688010080545f0128e8801a0b17ac009c08a650d000064801c0457ec000e089a5a300009880780ee46804540801c190013b080900802b7b00075080140801b9d041ba880100aa1180014080013d0148c080400800c07022140805a2a0d2c001808036e9000ccc80021c60d8007c080006d0d0320805441a4980006c863dc003857af1c004004739400625af0e8000c080d6e1000260803608923b700007480108d8a3c00146c1a6c001e08040a9025d30806c080093500bd6880b2080317f041fdc80ae375018006c080003b08000e903f001001a,
  0x9b352f00000c80301395fc004e08011a7026538812c0eec80000c08002e3999468804408000f106dde0805245414c005c0800da3063764803c0818449001c4c804c01ae5c0042043fb001040804c4b0007e880605f250800dc0800151018330831404bf6801da482c4402dc080b713008a04800a5d5b08001a08015170efc54800497bc5400240800335063984804a080a6cd00bab08004080008308001b103b7d9007888165800840339f0005c08000290800191259779000a0803ba500149480080935e4000a080275f001a4080720800c9d00ce3480420802ce9040b788048233988001e0cce64001a0806d0f0086f880280528a8002408000f108004ff02e5c10060080004705fa008072080377f001e248060084301300003c806c0be164005a08003e508f3d080980800be98738e080702040c00030080010f19e7e083ec17e208011e218acc0012078198003c15e9d0006e,
  0x58aad800323c484c0022082307b00018080089da5d0001cc885a8002c08fd92d00002082380813cdf000c30808401c48800aa08001b108003f501d405054421456c00300565ec007246f8d8003cd41270004808011fb00dbc08030d570e0001e08012af00795c801a0800fe9000e50801e08008f50045dc803608007bb1c6298804602a8c4000812122c00720ab538001c04923000260800737d2dc3c804608002cf067db880da080032900b974808e581358001e02187c003002262c00ce0aff10002812b1600038080428501045080480800f0d008ae081f608027190019ec810a1b76a001801bffa0004052f6e00014081b59300207880220801145001c44802a085685700006080240800e3b784998800c08001b10354c0801e0c5dfc0032080036d027c2083360809cc100d32481a863f42c009808009a30037dc803691c448003a,
  0x10ac480016552a8c00980800607744d64803c293944003a090f0000121e80ac000e08611ef000040802476838800460801981055d34800e17c4500028080049d24558080680802849008470837e0800d8b04396c822e411ba80054080035505f2f0800a09183c0074028064003a080285d0008408150360a200086080035f0283dc82b803269c004c0af104004808011470ec1b480260800b3f001f90800408001390294d88012032ff40026080029508005d5005cf9000a0a7ae4004e01cc38000609651a5000024804208061870062e88012d326e40014080016101982c802a093812d00002880ea0e67a400f6031d08060c5ba48000100800b150665a0801801d250005408be30d000018802008b50800c4080543b0288c0802c7686e8012c01ee30005e0478a4002a100000508001eb8ca001003e082503300061c802803045c0006,
  0x249bb000880874407000180855201c674000c09917530000248020080021d08008050099dd00b208017bf02cfa0808c08010250d8d1880e2083feff0002f480c8080993100d754802a0809167000be0801eda580400163957a8000c080020b08004490166e100680801835001670800c0810133004d08803c0800061080014b26228100301d4e60002274dffc00600802b3d028b0c801a021dd8011e080033701ded480d20829dd9000bb8805c08006d90685f080701ff230028e08047b10021b482fa069960000c09d75804fe080033b208c44802c2e30f400127ee330002a08002510537d480180808231006b3c8006084b55d000040801c5ce308001408066730017e0806008c476500002080160804429002544800e01e5a8001e3180c4001c0841c4100018c801a0800293c1b2f080060f511c0012a148000082080116f00315c8002080b041002e5880600398c800580801b31001308800655c17c001a,
  0x82a66500034880c0080599f01654880bc080006b080007105654100521dee0c007a083b4c70005d8800a083774b00050480321c73f000100804369003930801e0812889000d5c80a2080121f00477080120d14fc0032079658001e14f5dc004e3fce90007e01ab3c00460800aa9082518806808006831a813880ac0800851040b00862a0a7e8c0036080083f026940805c2ca608001008058d500061880140801bf702abc08066043834008e0c4128001a01bb5c003404a7fc001e080229f004980801a0806e770009ac80be2e90b0001401c528000c090c84300005080c65c4ee400100ba3b4000e0808e9100153880460800cb50023c4803808000ef080026903227d0054059a04000603d8c800580800cf1003168803c07e3f0001e17a954000208018c7153cb080b408558cb000088803c080033d04195080780930e0001c025b18002611ac740066,
  0x184b9c001408009230165bc80581be544002003756400040800347008ed48006080002908000ef116f71006208000a7137b348244c50e74010e08032e90010c880200804f6d00f2a8806c09b27000247a5da800060800b290026fc80be080d0c1000d208066484b84002a06aec0000e080ff4d000584802a0811fcf0041f08048102f4002220800359bace84806a080158f0dbf7880360523a4003601c350002a0800ce33299f482547dffb400220800c5f3bfdf08018080036d0297608024021eb800427399d400680823d370002fc80e20800a7b008e808152080221b0323ec80d806b05c00120835ee7000698800a034824002a60dc200044080ae6b0001a8802e043e6c003c0800047080024b043dad003808182c900079c809408009d92ee54c80ec17152c00be08034c90374588132083815f00032480c201dff001f62910e402dc12b73c0050228214003a,
  0xbc04c007a0bb7d8001605e2e400142e8d24000608038710004e8801e080d76b0001e4805e08252cb0009c0800c8613d80012080428500048c8002039b800004080095f037c3880ae0801bf70e256c80480a0a5ab00000c8008080526d000b9c8010080017f0800223059f7d000e080b8bd0001c0808a14eaec000c08001990267a480062c79080036080028308005a7008405007e03eba00004a78608002609c07c0096080018508006b90092e1001208008ad1090cc805e0800e71038640804268e1dc001806c9240044519e740018121a5c005803282c00d4022814006c09158cb000044803cd3477c00f008e467100004c8078c413fc00ba146dc801c808002f90094d8849008035a100d758801208001cd02a1d48008364d74001808053b900544480640802c350185ac80740805d170016b480163f60d8005a08102ad00191480120800b99036ae080600211e00042,
  0x811770000228c594000408006070abd44803008093dd0043a480b00cbe20f00000480fc2068f4002a506cc8001c0800a750495c0800c084a38007a3d01fc00288e662c000e045278002e08067e5007854801a08000d3032ed880540800c770026f08076081994b00036c80300824b1b000384807208020290f9360803017148000302df9600030192b4000721bfd2c00b00a3cf400a617da50050610d1140276a00168006c0800ab50e34a080369042ec002a0800d85001460804e02b924001e083fa3f000268801c080056512fed0802604ae7c000a08003b902313080420800cc7002f34802408018370367a4802c0886477000124809c080143b01e1cc80c009a2d4000608172a9001d98803c0844e750001308040026790001e257bd400240c70bc00480813d8d003a5c805a0827c4900043882cab671bc002431f1dc05d0,
  0x9295fb000014804008017230014048144082d349000084802a080035fb8a178804808511ab000048802601c214001e080002910b6208028080036d840b70803e07a7a4002e08000d3080011b04eb29000e08005ad0bcd1480100800af3006774800e44cf2000300800049080009d0fadc102b0080031d1a83e0822238b07400440be9fc007608003710096788284152560001809334ab000010805e10e084000808000950351c4805a08000e50426d080283f85e0004a4b3964001e0801979014170800609e419f000014800c0801f39000ddc80240801db313e604802401a68c0078080d5c100157480461a7d2000a875b0d000780800bf50aa760809c08008c37e43c8802c08003290641f08634080378d00ac08800e11b93c0042081762d0003e8804e0802527011ffc80460808963006ba080141c8a8800224ed8b4001e0802947002568808a0808867000b0480f2080004f0da8008078085f2750002b080fc080394d0004488004,
  0x3c444001e028f38005a0809e2700591c801e08401210000a8800c0f0b7000140226a8004608005abd7bbcc801e8e0d4000180800d030126308038063d6000d60802cb300ae84800c0800a310fadac8032080594b01d3f8806408000c5043ad080480803b590015608002080803f0012c4802816a8bc0024081267f00012c80e408017cb000ccc81140804e530020ac805a01a2e0011407be58000e0a825c00408fca6c006e080a987001fc08048086fd8b00005080960800cf703fc14800aa87410004a080312100214480120812347001b68800a0853c0b0002c4800219d8a000420805777030d7c807208005030d41888258026fa803480e8fb8025231672c0034379e0c002a0dd41800241a5d70007a0a0eb73000014800408ef1530000248008106ec40046080b2f9006e58801e1c493400205d6d54006a08256e1001158805a05beb40050,
  0x180e08007e01e70c00180801085003b3c80301dca7c00540443d4004208000ad08002ab05a64100040e488800b49621f001a41f2ca800c8b51e2800360248cc0004081126100075c8032080422f00f26080100801039003900808c0802f4103131880fa0801fe701380c82640803cc703cc6c82280805ca7005a5480f6184b30000208008e130229480480804a0303d10c803a080024b0305e8808a079ac40036231ee8003c08f42a30000308080080ecbf00019080940f2bc8002c5d7750006008003d108cbf080540a5676b00000880a8c52768007c6de9c0002c2a29f8004808009f5055a78823408080e7001a3080280638a0001e08ac0c900009c800608004c780bc68801e08010f1001644802c0804b6d00032c816212cf80009c08199bb0000f8802e0813b2500012c803208001f7914f3880de0bd51c300000482e208014330141b8804605706c0078088299f00012c800c,
  0xaf1208000c08004077fddc080126f9ef40006082f09b00063080120821d4b0010bc80380804445007e8c801006c4a40024080139d0facbc80f0085a23b00003c80e417040c001a08082490002d882e8080377500257883ba519f7c0010cb3064001408011c5308014803c08004631862a4800c02489c00ca0800151010b7880201877c8000a19c554002408000491b240c8012054bb800540802051004fe080020bc2137000004804c0805b6700d4948054141d8c00320d5e38009a74565c005a15909000861a949400760818199001f68801406847000a008001af08fbb0802a3edb640006082d10011c13ca3800ee0a7ea40672043a580102908694002408038c5008574806e0f98900004050148000e37e6ac0024080472300502c8010088b153000024801ea9b4980038080055100d40880a80800df30077488018,
  0x3bebc0002029d8800363bbcac0054080ddc500011c8082080157f003db0800608004a916d31c80ce0cce48000a084abf90000b4803e9891380682c282e400b6080042500a34880a0478998002008021f500d1c8806c08000bf01ccf08004d0cd880012237144005c2a53d400d80800acfb3b154807617c67000148ded3800048b7dc0003e081c7ef000094806a0de990000e2197f4000a83f940004204d274006e080046900e1a080ca0804d290005ac80aa122bd803a205bebc024c08094c3001cac80184b289400760801b55138900809c340e7800380703b800462c0814003c19deec0072071af00020080020937e83080cc08006fb002e488078080065b0b121880100800335113d4880180807d3900da2880ae0802aeb01b0848020080a5290005b48040080268100063c8006297930003c01a6580030,
  0x7da3b400140800b6f0038e48024081306900249480164506f000084c9d0000100800a990528608018196d70001e080332f0005f480860800e590202a880fa08103e500087c81100803c1700244484141d94dc01bcb9caec00c0068014010e100003d0897f88022080080f006bdc805a08035c300a9e0800c0801e2f0440e88008b03468004601b9b4000672882000420887cc50000b4805a080bfd50071e88030064788001e735594007a088a6f7000028800c034b80008e0802d070186fc801a080150500181080340376c8012e0903a8900004c826a0801c990078e88184081f4990000f0801e07f83c00320b8ab000d6089a02700002481040816f39000f4c811808c7a6900002481980801541000aa480d80800b93167b44806e085a8950001f0802a0898dc00ea0837bf10007b8801e083a7ed00013480960ed4c0001c1474f800145189e0002808024b50f94b08042,
  0x809c010092fc80420fbb58000c08000710277c08046085c2f900005480423cf390006801cae000340801e2501846880e01d063804ba54864c0086084020100015880460aebc4000c271134005608001c92f8078804008008f901c00880446ac360002a08005956a81f480760800f6700a4a08146020e6c00360bcf08005208002f900e1e4801e0800119190728801a08002a100a474804008008c323370c803801ad740016082b583000c4882f608007db005fb4808414bbec001625f7b800260802f810012748006080011905d080804608041330574bc800c0304bc002c082959d000b248448020f1c00c25f0150017a3888dc000a4cdc58004209c2b8900000c802c0800df30e6f2c800c08042b5014da4806408002c517a77481080801d69121284800e022a80008494c64800243cac30001c02a5b800420892fe700002480bc08001b101b0348028,
  0x801ca3001884801a0816ebf001a90800c1b0278002a082f1410000c4801c080033705ae94803008043a9008cdc824c0802033004e54812209dced500001080480800565026b6080640804c0d00223882301f8b7803de080222500a294800a080011554283880120800f17002994801a08010c904fdf08028800580003008008ad02c5208060080019118f72080200ba2200058dcd130004a080dc49001474800a095d92b0000188020088177f000038801e25dddc002e0800a6701c2f08062035e54000a11da6800a208000a70fe84480200823e8b0000c4816e081409300125883a80806065021208801008019a30250f8801203e934000c1a499c00620802da9016c488048080008327cab880040a31d000080800b8d0987a0803a083b68f0006cc80083b3974005408f236f00001c8046085f9ed0000a881aa3e3b44007e92e638009e0834d09000194800a080357700dd88800690645c0066080ac150011d0804a,
  0x800c830b3ca080420800a1f0de9cc80360805111000450809c1abff80134034b1000d2080f01f00016c81380c49640336080050b0042108030084e0c70003708040083e41f000150800610e7440054081ce890000848012d49a7800320800377006764800611f54800060800b9302203c803a0803551000a68801a080486d00155c8052080008903c4b0803009c3f000389db8c0002e0800407004fec803c08000e5080037304016500905a7074004208003b302d528813805f23802581a74c802760813f990009fc807402a9ac0018081a0a1000584803c17fb0c00582590a4003208f58b7000028804e7db58c0286080009508000fb18417101e6205e54000e0841873000238801808018c7018238802844ffb80002080362303dff4800c03d00c00a608007ed00a1a0802c081a0ad0017a8800c1d165000180800e2f05e000802e08040210017dc80122fa18000da1bcfc40004,
  0x1264c000520805db9002424801408003cb03764c806005508401960802f11001998815c08002dd0079b080922f10c405fe061f500006087f7b100006c803e08002390ad5e8800a080002f080013d0b886d002a792240003e1a252c00040826849000534800e2684e0000a09518c500000c80060800eef004080801a0326bc003c08027c100d0f480ae031598003c376f000048ac43b0002808002e700b2208020026420004e0806d61009e0c812c3f320c03960801619009f4080520c59f4008408006d90037ec801e0800d812f1f18800c0830c770000c0805a08086d7006ec4807208179950000d8800c08008bd026610804e0800fef08ace480b08794e400240801a8707088c82dc1c049c001008044d7012e64804a08017271494e0801c882e58002a09ed9c0012a40b50000c6f0f480002042cbc004e080073702819880640522900042071de40006,
  0x7f0ec00c8080021d16120c80365f162003e40de9c801a80800751001ff8805608b304003008006bb11afa480a63d6f50004808003fd101ee08062d1a01c00160802513004bf080363a5954011402c934002a5d0a0800780803173009e28804408c61a500005080040800bcf001de880262a49040016080010701a8508018080253d04782080e00805b67002aa08016083c187000084800e1a61c800ca08038ff000dd4800c08008cb0040a480800b363c01b6145c40026208005810b019c83da083cb0300006880b4a4b9a000180806bdb00031080042edc28003202e6cc005208001e7009960809605b83c0146082347f0005c88018053128002e08cddad00003c8054080035b00a74c8018374004002074997400585807f4000208040b1054bf0802808014cb008340802a080a53500c5dc803edb2c3000940800b15099468801aa164ec002a,
  0x1c60b000120911fef000024801a081b97f000088801c0808333014d00800c0800ef920308880423541d40018080a8d70010d480360a7bc8000e08001f70cd62480a60801337000ba0802a0c0f6c0020080201b1620f4801c08000c527cf54800e2b070800125f29b400481e4f840004080380507a33480c80800a7b01a494802e0800a6f00639080126819fc00c60800251080030100db61030c080d4dd000618821c0806dcd00fc3080a20bd0540026080048b047540803c328e58008ec3ecc4000c0800fa705646c803820000054b7234c01873cb2c004ea4ccf8000c24e6c00064028ab8002c080290300bf20802a0804b4302cb3c80400801a0301250480bc080022300c1248024080654d00509c8096080016f0758e0804c6160c800c60824e95000abc801a0801241001b6880360801b9d000f34804c081813d00036c80060bcad800060d203c0086080004f07732080720830c290002148010,
  0x803c8905f70c810233ca980072080118300170480065a1518003e080222100e0448012c71348000a0800269031434805408004c10d53e480080800f67045b5480520801e3d06055880088117d8004e0801855011c748072096008005e0801e2f000d14801a2fbf8800a660050406920944c800c63cc56c003a08051b90278e8800208ff50300001480940816bdf002d9c8006080060d0034e0800808019c70fd73080700800e71001650801e081244b002e14801a08001d308006110118010076de0ec40068031c0c006a329c1000c00803b89000a50801e01a61c005409380fb000024800608018d113650080140800b7b12e198801c08000a3100920800e080215b03376c800c0800dd53c50cc805a07583800060d799c00902517ac00d61bf72000e01041a0015608143c300019c81620801de10010f0834201cbdc01f2080009708003f5025f59003a3cf3e4008c10e1940016,
  0x80128f003e8880aa0801eef008914814e070ae8000e0802ae300e42c801ebcad60000608122470001fc800c0807d390007e4801e080439300370080160800ec301a75480f02aaf8c003e024b3800ae0a2ca4019c08005fb055794800c1a9a84002a164148000e5e695400528622480054a1ea10000e025d9c027a08000b301cb00812e083cb2d00012481d2080004708000530c990100c801e910000c096ab800107616880006080636d0009cc800808068d100286c801608033a3029eb0801408084250068488190080018508003550390d9007e087190f0001a480140800617006e3c8022080375d000cc080080800923002e10802e0808c6f000b94800277d850038808002570114c080f608000890c597c80120800e1d03b910801a080084100a454802408021f10010cc80220f44d0003608001671bfd44800e0abf38000c101ab0005408011270f1f2883f6b0fe7c009c59b10c007c,
  0x60464005e08003970058e080560800d7909d6fc8018080c59b0018d480360812947002ab880220815c13000144805c080351d017bfc81f0054a7400e001d7ac0046080215b006930807e08006c500210c8008afe9c4006a089557b00003080140836857000098801c08004a98fb9b0808005a19000760cb7cc005001fa5c027a56aed000c0032bb003bc1cfa98000a0800cb564d55c8050080065b038aa4801e080017f10ec58800c08005cb005270800c4eb878004644dc9c00960838f05000060800606336c003208012310c1250806c45504800cc08016f7049d80804c08010fd00d608803c083ebbd0003308032080276b00cd848072080a8fd00099880b40ef6c0004808312c50001308088080044f450420806208003fd028bac80ca64f0c800960807b37008ebc801208005cf147d08867408004e100aa50801608072f501191c801208032150021c0804e080af4f0003248018059eec0066,
  0x2f74c003a08001252734f880322b8854004233cef000124aec54003c0800c83024b8c804e061058001e08009eb054524803608000b5121670804e3b73f400305c3104005a06a400005a1126b400ac080be79009b34802a080074fc23820804a08024d705714c8084080066501b79c805a08002a501c9d0802a25d2c4008208021f1000fd88114081a3f300117082941f9db800247829a00266080d09f003b84801027b274000e080015120c198800c080068501a2c0801c2ee198003e7a74fc0090564b1400ae080166f0034708022337014005c091bf6700004c8054093d7c00ae0a0750016608000c505b2fc80b64851b8002a27451c00240824e11000bcc807c02a2640006082a0110000788278310018000608077ad0006948064080d27f00032480361162f8016e052344001a0801e2f0c7028807c0cc90000f2,
  0x5d7ec0048080040f0112d480180868069000024802c080152901c63c809607f5200058080649300069080840800eef47abe8821c08000a768151080420800aed0109d4801e08019790171f0800e080028308002a1036b6d00487215340010080281f00a6a4801e08ccf0d000078800c08031610006f080087c5ec00004080003b0800359069f19001401a5f0003602a70400160800d0f32ad9880080398d8000411f82000080800e4b094ed0802a0934c4002a08002090723b8805404d78000840800ef90bb8c8807855d908002808002570e19d8800e08001c90173848088c9c69c00f008003d10160bc8096080010d04650083de080164f0023dc84500805a7f026244801a01b49000129a9e04000c080167500364c801c09b46c001a0808bbb002de8804605b9ec0012084a68005a08003cb004eb48032498200003008054d1005e60800c081b551000148801208006cd02db2c800c1214740030,
  0x84cd7b0003c0809e080010702be748258719a2c00ae0a93a1900000883ac6ff2a000060825541000144800c1420bc002c080438d0014ec805a091d475000010803a08024f50910a480561359d0005222c02c008a6a91e8014c0800b5166760080a808031d5082e70803408016d32e9c0880fc085a00b0000908044080004784942880183e9fc8006408041f30233d08006080055100891c801e0801105000d98800e2c8e5c0154084cee50001ec80ba02be300284081997f0017d881aa08006410eec3c80840802a25017b9480840802197000e84803618630800280a20d800060367ec00d801f374005a089f241000078806201bd6c00fa08001df05f400801e0800d0300465c800e08025cf009c08808a0811baf00105480160805d95001bd88042080055700606c801421bb6c0150080616f0186f48090080127900f094800c082e37b00008c802808ef9db00003c821601da7804703890780052,
  0x8a7c801c205c4cc02420802b7b0bd7f080340802bcd078f78808493fa2000800800841003f2080280808e91007ad0808c4b42b801ea082bad700012c80301481f400240f08c400260800649229690803c0802c41002b5880ee080099b5f3afc808609a1005000010809c0811015000118809062b20800f40800133025c508042080094d00330c8050026ef4000a1fe3d8003005a6a800240bfbb000200800b11003bb0802a01e9d400940802e33083004802009c92ad00001c812c042aac01d441de4401020826a3d0006708072080b573000e6c80520804f2d001ff88006080228700dee480a8088c74005a082027500010881dc080013310a92080be080191500c9fc80aa0871aad0000b081b6029a1c00940800c5f1856dc802618d6d0000c08002651be888800a7f9dc4002a080015d1249b080ba08038cf000fcc801808010f13ab3cc801e0afef0006206f5540046,
  0xb5db300012209edc00128d93c800180803c85001448801608136db00018c800802a3ac001c082e9c005a021ed000480800c89170ee0805a080007f080034708216500060562e0010404aff8007e0bf820f0000048046080056500bd30806c080022d08002870089290044023c300012c6e6cc0046080100f001740802c080472300044880a6089fabb00006c80207129240012035918007e03bb6c00241862e403ea0282e0043e080683b0097fc802408058f10045ac80221677a80024080ed8b000e7080121a94cc00140d95d400300811c3f000104801e02cb78001608003a932d3fc80020802831008998801008020b103d068802ca5c1400072086c76f0001b480040abeb6900000c80f6981888000608003c7484f8c8012080078b004a288066ac1844002467c79400780b052c00780cf3b40018080008908000df0c5c650026080d12d0015f88058,
  0x80062f00348c807e02aac8002a08151b500173480442d608c00ac0801ee300ce7c800c0384fc00a282024800240805a67002490802ad45e2400200808e010006bc80820800445003a6880740320f0005a01d72c00ac02523c001a0800aed01ae90801601da9c0044a09cdc004c030e0400064adcd800540800125080050900cb11021c0800c25002f88806205e84c0456080032b047f4880284eeb3800088451e800a057703801080802185002478804a08001cf60379480460814f8f000b2880540800851002b50805a3b41a4003c0810efb0007d48032080020b054d00802a0803d37004a6c809a08018b9001bd8805601bc14005808046130004d480e6b2a0f0001c46624800866dc684001c08172990004a48014253cf400e8080008308000f10ab60d0006080023300d6b0803c3de0780096080277f0150cc80620822e730004a882140297c00638,
  0x800cfb011a8480ba08000ad08002dd01db3940965d83ac0020080018508003ad021d7d0036082a47f000170803c0800943a1ff3880180800da31bfd588048177d48000c08001eb01b3e08016080019100dd34801811b2e40032080305b0322608070080025700d200801e0810a03000384810e08002ef524b08800c0872c41000030803286b59401ce08024cb00511081080808bd5010a80819623994c00e6a50778005408022e10bd32080d6080adcb0042fc825a02c98001bc08033a30051c880284477c8002a17109c003602176800440800067856490801208025930a8d0480040800599030bdc805408012cd3dcefcc006511bf0000e6280dc005e774588000c080061727ab60806041d6600086086f1404b6080bb970049e88270080035f00b648801870fbb800820801c99000c3c8006330f780012080307901425c801201d100000c08093b500079880a21a5d94001a3bd3500016,
  0x801f0100081c805005773c003a13c608001e0802ba903f534800e0897fc1000020801008003770366008008080056502227080529bffdc00aa0800071080016739b31900840808d0b0121d0803008047cb02e270803a04782c00ba02ac18000e0831ff900012481ce10d0b0004e09fea4026e080863f000708844c239ba0004008002b3080038b00c5a1008c08005cb0080a8806c020930001c0800b47201e58803608000950a4154801801a0dc00180804e3703dd7c801208001fd008fe880320a150400a2080083f01c1e0802408017f500bc38802e0801aad00177c806241af5800340803d9100f99080140332680010080008306c7c881c2180001d1ad114801808053810092dc806e0804b0d0243c88018cbf07800180f3808002a17cee4005401ec74000408030c700071487580804e2b001f34809c08213a30000948024080332f007b74800402e3d4005a080089b010548800208002e701fb948034,
  0x37197c011008006f700490c812453da8c005008008db00d7ec801008528e9000054809c08002ab0274bc801e08003132a8a6080182401b0000204c4b400120800b150f8198805208020a1001644823c05e79c031e0800c8936a01080d2ae3814000c08014e303ca0c80a60e5db80006124f8c0006044070009006d0500090082ee25000090804205130c000e08013070b08f0801e08003fd011cfc80240800fa70085e4819e072c700016198e1c002a08e29a3000030800c0fb418003006ee68001a02b1d40004a516140006057ed000420806cfd00a3ec806003159c001e0ffa5000840faff8000608011fb01f6d480020626d8000c8c2780046c1760b802d87cf1a8000c08091f3002e60800a0803d3f026fdc8062024b4800160e11ec00386456f4002808c899300003c8012080c92f0003d88036,
  0x120d8800ac080fd0f000b40805a33a20c00c8080015bb17aec80dc10000df04ac7c8002080038b0095c0805808178e70000f0800c0803805054888805a0800f670c3e64800c0623ac0008055dbc0070080808f001134804e08009ad029e20804e08001612482a48140080153d001c8480120800c8351cda0802a0926bc00726fef080042080269f011e048058080018dd4d8f480020819993000730809a0800a67001d04807e08011d7014dc080780800dfd01df10806e0803121009bb4841a0811e15000140802a01fbf4004c080215f0010ec800629b068008c0802c39002db0800a24f12c027e08001c10312a0804cd1ee78000e082665900099480341b893400420810693005a00802a08009f70b1bf48014080d2bf00050c810c85b6b400180802485001ca4813e0800ddb0093c080200820f89001480803a0838e6d0001bc800608024a1000c008018080406102a39080deab5cc400247e7aac008008018130013948028,
  0x6cd92400041cc59c000c08001d3329b8c80b413383c003c08000597e750c808408005db320c7c8012835068005a08025bd0b73548026082905d0000b8803c0801cc90167f0808808003fd047ca0815c030ee8006201bb8400280800a31001a04800e08027770055e880640b7810006803ef6000360800c2f013d0c801008001330e550c801a58bf20006a085e5ef00003c837e02d75002ae081cd6f00049c803a389040004ab96114007024f1a4006207b6c8000c0801391103bd08004080163d043e78808c08005cb003b50803408001a5080055d012a99003e080bcf300018480120809e33006838805408046250026e0802401db2800a21bfdf4006a080321d00a5c0801806be5000322626640010d7268c0068080403f048cd4803a02a28800362cf07c005055da940036a5aa900064080690100130880e007ba28037205287c0126,
  0x28e50000c053d28000608577990002e480a20800b8911c0f8802a0b162c002e025d2800f8a2485803b80802d3b0310388026080747b00113c8024080013702257c821008006bb01111c80c40322ec02960800125026e30801c080113903e6b8801a0801625063a04803a022f500080080015b00d75080180801e01001a2080040bd198006608005cf08640c800203a7f8001e032a94006c0802c0f0021ac805e080340f000af8800606aa04002a034998005a068214003006bdb400d20b72a0004808003770e5e30808a0803bd702e914803c0800593007b0c8014102bec0030080e171000544804033594c004408023950017d481c6081036d00019881b2a27bf4009a080175d0093f0803c4fc09800603cfb28005c085519b0000a082520802ba30008b4801c02b1dc001a080146f000e90800424e418005a08065390009fc810a080069d0e4dc080f6,
  0xc60e4002ac065e800685e24b8001e080151103da3c8226080f08f0009908152081c4fb00046c812c219f74028608002390f493880ae08082d50026f4806c0809d9700119480c804e32c001608003fd003bb8801a080462700356c800c0800e5d0040c48102256c480070080ea8500016880780800025071868802a07b4d4007e08024cb0010988038080052907b1488022080011900e5a4802a01b8a0000e086695f00002c80f008025d90019e4805e08007eb00f378800e866a5c000a08000a319b2b8805c08057d1015ec080d2046d2c00fa062c8800c23173d400820832f1b00006082b80dc170008a080023900f2dc813211a6d801f808000ad937d88805c08009c7003650801e4c8e740018c6636400240808a850059a4807e09376000180800bb91ab630800a0804ad5000d1480e4840e4c00140201ec00700959ed100002480060f4ec0000e08003df00f934808a,
  0x389990004c1305a8006c0800265031aa0800c08003f121a7e88030080f7f1002b08803e0c948a9000004801e081452b00031080360da6fc00a06473f4002c74d44c00a00800b65015dd480aa08004270b7d88804895f348001e08001e70138a4800a080012556008880ec08005e755ee20807c02a4f8018e09d2bc024608008210022c0802215a1dc000c3db24c002a080004f0800425089e5100628366d4006408007cf42e2bc810e04d5f800e4080004708001bb084421030807c9900012084d82b0002a4806a8dbe080014032750000672326c007201ab00000408c138700004880fc0800c73584700808c08012710015c880244092a0005208001af0629c48096080017b080035b00ad11041608141af001dbc802a076390000c08050ed031a48802a0800be153ee6480121d1a40000a2c45c4003e6066d0004e40532c0010b82f9c0024080741b0006fc8018,
  0x808a190012c0805a22cfa400080800b1b0cde8c800c1a2d54000a208b90006e08004c100337c800a08016eb0389a0800e0a132c0030084f13f0002ec802e080768501a118800e08080a500edc480d2080015d00f958801e11afdc0058081a74700021c82d803524c00100800ceb0054b480061ebb80005a08043e70004748032073078017e39ecf4001208000d39da6e8801408010931190e0802a0808a2300263c803c08003051b6ff481980801bf70056a480d032aa74000e065758005802e42800d208147dd0007bc800e081fb7f000808804c08087bb0010e080c608274c00d808153b9000534808008cc54000c089284001808003590c94fc802a080026501fa6880460800dd3001f2c809e08034f107b740800a10bda400b4080252700da0480382efe04003a08007c300e46083a208024bb01ef0c825a49e688004608022250161f4800e061f40001808006790586308060,
  0x80017f028f048118080d7bd0003cc803208000c52bd980803a21360c003808002570800329032555005a0374c8004c08002395c2cb0803008001a30d9290806c080017f0109c8804a034a8c0022081b4f10006c080380800209080022302aa71000a081f7bf0000cc80140804fff0060ec81120801aff003c30832a685d3402fc08e82ef00004c8064082d0590000fc80960800ae704b27080140815e1b000598801e0daedc002a08007c300ab98800abdac44003608001070589c880567c0544001e0e4370005e3ae96c00020800923171d30817a2e8ba400220800611078318800c397e000008080d0a30003d08052177d74002608017410a670080160807295000594803807ca7400fc4a7cc4006cd0c65401060d26a801be08c0f1100007481960963600414047898000227df6c000a6514e0001e2b0aac00aa080010138d0b0800a058a34001818d20c0006,
  0x95522000846ebbb800940281d0018c063b8800c0080a3fd005f288026029b3400a01db7340002da0cc80016080006503c87c8024a7e1f40038080280700ecbc802e0caa58012008007e1308b38820c4227b000240804c0d00f1e880183af208004c218760007808001c9142a1080200800b2d0270b0814416d1f8009008005e71d0af88270481b68000a080279d0014ac803e080149f04e1e8804c08213cb000780802a7433f4001ea71f90003e04d2b401a2080006515f2108050087bec5000070802e710874004892430c0096080128f1e1248800208010f121d1fc801c08000c105867480083bdd6c00ca0805a8500124881f80654d8000e1f159c01bc083f15500016c82580808d850001fc80e429b364004e08004c107520080042f49d80060b08578000c0800277010860802c025fb800100803119025f08804a,
  0x5e8bb805b408564fb0002f08010084853b0004b0800e080024b4c42f48054080124700bda48072d119e8003c0814a290026508042587aa400060806d2501a7e0800408001390295f8800c0800a3d04d1c0805008000533ff520808204f0ec002a0801af300088880020805ebb011c1480721049e0001608017770ab2ac805a0800c5f333d80802a315da400d8bd9eac001e14f1c000e00802659006f80804608001f306548480308593140026080031db71bb8811808352510000a88006cf9c3c00240800fad00362480624d690000ea022c3c063c080240b066d84801e9cfc2800106976c80056133d3c0034080010779a84480c6080049d045ee88014263bd00016100b24001e080645d01f66880120803109017a0c8018080055787e3c480180534b400a2081ba0004a1a7a3c0004024ef400de4ab1b8002c08003fd21ce3080821ec2340026,
  0x807fc9000fb480024e6f500006587024006a0803ffd007dd08032080015b0146b480ae606190006a0802923008cc4801808001c9080031d01a3f5001e1816b0001a0801ae3011b0480543a6d8c00341523f4000c080019101293c80ce0800107080020900f53900040519300026160274003008701a10000f4801808116fb000df4802a07e320000a080de7d000354800849afb400601fec7c001e025700069c081bda9001e2882700800757004f2880220801d3f00171c805408001f7093d2c8006535fb0000210dd1c0052080e837001878801406dea0002a0cadfc001873c334001008009772e4b8c805a0465a800442a7840008e080241907e35480ba0801a21033630801825d8800026080188f005b0c801008013c30056c480064d6f88000672720c000c6e0544000608439a50002b8807a080f2f9002c7480900800151011fcc807c353fac029a,
  0x67c3f0003606dedc00525bf860003208001b797bcc480660678b0005a1d786c005281d51800540805d170003f08006049e9c004e01ac880014080d4330002e0800a080059501a97c8060080009d08006a101baa500840801223005244801408001f301c4bc80660801c4504dd10826a08f39f700001481f80800dc900ed5c82400802e7900051481b6081895500056081140801d23000a5880060808c890006f480120817929000218800a08010fd048084800c7c54d4001e08001cd0454208008424030002a0bcc8c001c26badc005a028350000c0806689009948800e0813f0300389c802e080004724180080e00dfe40001008133c30001e0806c26abe80006081121300060c80060b35b0001e0802ecd0012fc80363092580018096378002aaeb58c00360804f75000d0880681107280022037be4002a08bd13f00003083a8080033d03be208438080063d008070801e,
  0x8054d10089a4804c86180400240800d1f004b0c80060800241095880802a080046900423c8062086570100002880700801b7f1139e8800808000e90f6ce88028039828002c080082302579080180f9c20004608041590006e4802a0bcac000840800071060d08804e51bae40014081ab130001cc80544987cc00e4080015b08001c9154b1500940b18dc013e086b2000c0080001108002832eb121041008016d3010f40803c0800bdd4be03880cc0800b573f76f0805a0805f270007b4804608077f9019dd0807e08005d10cf24c80721849b00014813dd801d20852b2b00003c804e98bb1800380800cfb002f188018030f3800660801981004a9c803c08010c90019b48012428e600018662e90002808002e31fa52080020974c5300001c80ee32ebc000305d94e000145dc0c801127ee9ac0018030cfc01be080004f0c878883280801345002928823a0801d99025a4c806e080093502e138800c,
  0x8727a3000034807e0804a890129a0802ec19e54004e01a3e80024080011b0dc4a08014080c20300030880120970a4900001c800a99fcc0003001d6a0001e080038b53cfdc811a08072e3001230805008006cd03077081c808062650004c083b850e83000861bebb4007c0805bc9026eec80369b5b60001a022a5c00040802fa50026c48008081e4f300097480700800419237c3c8014081093300199c80820800b99005f888012080050300f03c801408053f30009ec8052080050b10207880aa0805fe70006648048080a4c00281dc5d400500876bc0024080df4b0001f4803408004d501f5e48044080149f27cbbc806472c234007809c0cc001808034370008c48180025a7c000e08013d90d980886cc08066b5000a30801c1adc180008756ad80016080a553000b04800809670c0054088accb00002c80280802b4b00090c804ec7a358004808018df042eb8801202565c005c,
  0x2c1a8001408024d90010f0801c2435e800960801b83163aac81321033980284144800018c05f5e8007c08281350001508020293d7000600800a9f016f30804e087813d00002c802435c1c4001e0806e950067d0802408024410646b880a00332e8002a01f47c004e05db88010e4cb33c02c60800b29027830800408039e5007938801408161050005808024080cb870003e88054080274d034c30807c08006410078d8800c080386f003480804a0800b9966269c807215e5a801b008ba583000028801c0801c2b00993080060826ad3000fcc8012080198100594080500224e0001c25db680086beb43400280800d8d172d4c801e0800ddb016890806c09d608006208040a900ce2c84aa085e163000160800a080646700024c8050a36904002e3dce30005408000952bbc48806e254c2c0058080251300141c801201b558002a41dcfc005c08037d50010848108,
  0x98a68d00000c803208067190007a082340801bbf017a38809a0806f7900b184800cda8d3400240803db50007bc802abe9ef0003002de10008c08016c3001ec88012a30d240042043250002e0802bfd0095c480120800b47002c7080426019bc00240800a9701f5cc801e0880875000078802a38d12c00bc08024c5000884807c080ee670001d480240800a995aa53c813e080008908004930237610054216168004e0800137015a2c8002b177c8001c0230a0000c0800f253d0de8803e0818f5500013c804018acbc000c174fe4011c0ba904015008028d5016a6c816c073194001a0243b0000402a5880024080043f00d5c0803275d7e4004e080077920654080460803263003a1482345a789c00c6080017b021fc081380801181001e90802008001a5008ff0805e0800445035904803e080a03900089880183de7780030080055110e5f880960804a45001394800c038dd40046,
  0xd317c003c2a3d1400060808ab30033f0800c053c280026c89944004260ea98006008005ad027088800404008000720803d0301749c803c09207f100002480f00800e8f03038483b60a04180084080a15300b450800403d5a8000e0805db900028c802e027f9000500804de100143080a0080201b0024f080f6083221b00021c80f808006fd0028fc8088ad2e8401940801c1300173c8112c3adb8000608006d300b63480140835ac0016539d78008c080028d035d40801e0a756c002808e909500003c80120801723076b30800608003df101334806208051cb020740801ccb99b800300800dd3002ce8801408082b10015808006068cec01007f731c014008079ab0084bc80fa0800d1f00780080680de910026a08137c3000844821c08c12bb00002c80e40805d470208b4801c069b4c003ca338cc000e0806fa3007b1080ba1ed52c0004080a291008c1c8048,
  0x80a6e700bea4803c14bf14000c4e2b2c009e0808cf30009d0802e043764003c080035521bbec80440809f2f00ded4802a08006550943c080280818aa300021080120800527014484803823c37400d2080457f03ae988304034350002008019b5001e1080161761fc01080800a4900c4d4801e0802c0905fef8801e02de7c030e81d4e000460802f09025044804a08004b1142780807c08218a70006d8819e069aec006c6d5e3400083a26440006081516d0006388028117bb8000e080507700083c8006082736b000160806c09f2a8003008058f10002f88022080d3430013d4805a0abf3000a40801c1902469880be080144501c86c801a08042e300d208801003937802840800fd30051d080180227200040080017f0124e0821008000650362408044081363300218880f6080826f0002cc83de18b390001e08107d10000ec80221a94900002080a39f0018c480840eed440028,
  0x50e308003e03701c00c0080c7bb00086c80040809737000c9c87e60801f4b01024880080234080054080161b014bc080521000017d184dc801a08001b108001df0cd8e9001c080003d04c5f08006c3bf340018081023d0001d480ba080014b27a680801a085f1050001f4803027c0c400340c6ffc004410000959598c480f00800f4d00f8b480040c7884002608007d381a2b88016ae0fb4003c080028101ecb4803e0812c490007b88010082a0bb00007880020800329036a04800c05e95400360800509013700800a0800b2d025e3c802a082fd1d000078802608102fd00022c808e2631300014023a2801740800da30b5d208060080040f00b4208574506aa80024046d70000808017e105fde0805208001af08006a100be8d017074fd8c01083d447c0010b7d0ec002008002d70661fc80160800f0d01f80080120808357001e3c80360800ae5148d1080320800bb900562480d2403348006a08001b10800713011905006c,
  0x1362fc003c8080d400e008000ad08317c80d03fb934034a080259d05908080580ffe10000808a7b2d0000408016150f5400140803a13003df480660f1760013808029e9000b5080580805873004080801208013c301ea8c803c08000670283d480846469d4010208016132af82880c62e658401ec670d040020083941f0000748006aa5298000433aaa0006e18740c00343ac0440062025b880060992918005a0804bdd00cbec802808153e5001c4480780802f750584f4803e08000fb00eee881f60800f2900f71481be08c346d000080814204f074008c083ddff000244804805917c000632dc88000c08011e70022108016176acc00a8192684001e3fe50800360a028400600800fb3015c0c805403eeec006208003ad0e6a20802a080184d0b08b4803c16666c002e080051b080065b0038b90018080008b03715880180333480048,
  0x8be640016215688001e3ea60c005c0801a2d000ac4801c0908ecb00003c800e0807d03007d808004080119b34f038800c080022308f160803008017ff24060080180800c4159c7308014ae8d080024080007f0b38a0800604f1e40006080032900b158806463768000128815ec000c080110b00102c81f20f6d2002a8067ff00028259140002405884800421074e4044c080019908001eb020fbd006c080ee6300142c802a0801ecb0007d080220801d89002f7c804a08002a100a978802a080098f1909c4802a08209750001f08030552c100046c1afac003e0c9b78004c0802da90036308066080609d008b748002087e529000020803c984c3800b2080a5dd000294804808002f901eabc800208993000fa0a776b100000c8024b37e6401d61ec5a800c00801b250b62b8806a080084112cda4800e080078b3e26a8803c7294a0000a09ecf40096080188f00e16080ba,
  0xb1f30001208006790c4dac8050214f64002a080008b08004a904edb901a8066018057e04c1bc000a0802831002508802c0825b47000080801008005a7021660800c019f3800382279d8002a080842501039c8036085dbe100006880040804945004b30804a0804a5d000374800a0840bcb000048802008023510a2178800408000830800449027de1006e08032ad0015bc803c28a684006a0800dfd1cd268802c080002f0bcaa080b40e6fa8019c08000590d7a00819a097c3400a2080019104fb88800a0328740038080164f0017b4802e081a11f0000a88018b6b6f8009608004e108007bb00321d00382b68c400f60800b9312f610800a084320d00003c8030019f2c00d2081b5ef000ee880aa04f1fc00160801d7b007b48804e081e407000a448038664aec00462b1340007408369130004888004080c8a10040508212094ef5700003481e00830b403480800b6f00bfec81620e4c38002a08002ab01e88480a8,
  0x13e3f000181f94a0000c080684b000348807a08001a3027c5c80ba0e7460005a08001370147148042083f0c10000588046500934006e080059907f340805a08018b901c024800a08000ad024a38802c0805c290084a080480807a15012430817a0803ca7000c648252080037700fb98801634cbfc007824adf40018da8f1400061a60a0000e08011c5005b34800421ce1c006008030c700d4c4844c0800e711aba24827c3f038c000608017630f19a0801808006d300281080286c072000600806ebd001860801e08000650800071219b350008081016b0006c48048080261500aa14800a0809f7700375080121da7d4007408021f1000c7480240b47e4003a0800043080010715c19900d20801837129ffc801831b81c002a08001f313458080300c9060004e08001af11ba348066040d8800baa6b7bc02840800e2f50f9d4800648bdd0000a08006fd00c93c800c085557100003c801808002bd9811148042,
  0x2a9ea000320800a970047cc807cb9c994006c080a1a500017480840845aed00011481be304828004e086d9eb00003485860804ab1000300807eafb6cc000c080035b15741c800e512f5000185a9fe0001e7e739c009a6b4d5000500802fd100b6f080121230a401180800ce3051edc802a0805a2f004638802607006c00040800017080008b86846500501b9db4006c0802e2d0007b4800c03955c002225d1c0002c08008e104766880c4bd4560004a080010108002a501c66d002419621c012c221404004038d00c00c0080115f002a3c8024b558c4007a1a53f00096080194517065c806a047f10002c04767801140987ac500001082e613185c03900fec4c00c6080001d08008ef0a3bd9004808046d30068e880020fb08c009490f354003858f07c003c06ff1c001e0802719027aa8800c08008ad022d80804008000f10342008078,
  0x6c7d4000180800b65020a9080020b39d4000c044abc004c080103d31c62c803608003ad0053d0806e08011451e9104805a637be00052080161325beac81ac1222c400a008c6dc0026080d3a50088b880287bdf6800aa01a144002224f6f000360b5584002a0805e2b025ad0803e0801f0100140c808e02d97800c808073f30013288040080135702e69881140a9b600008031930005804ae20005033d100000c0224c8002a0630a4003c08079a300617c81860805efd00ca90801c085e3e10001f8808ccb13400010028f20002a080014b27e37c80aa080836f00048881da0831a7700020c8196080226305a2588036074ab40012500868036208009e3dc96ac80049135e40044080ea8900283c800a0802ec3029d60803e08036af0103b480060800d21002068801001a9e80116080051128255480643a589400060809ab70027a8800c,
  0x2518800c0056aa8001a08ec0a1000014805a08000c702981080180810ab90001c080d2081982b0024dc8006080ca7f008a70809a086116900009c814a08000c1035c5882ac080009d1cc3b0802008001cd0226f080dc0a6608020c030e6001ea081489f002e74801a08001c108001f701ae79003c08001af080038f0365610016080023b0097ec8050295fac001e0800b1b0446c880160814e7300051c801a08a4580018022f58000408006857d6ac0802415e928006e0802af1000b3c801e34b1a00012080013900fa7c800a2d0d3800569aa8fc00360228700028080279509534080380464f004aa08000df940dd480ac0ba90c008a10e9300078080033b064020802a0808b570007ec8012341f88001201d2a4002608271e7000ea8800a094bb4001403ff8c001e01dfc000cc08005bf08eec881201aace801fc080023b170b508074081f1450003b8800a582a44005a,
  0x278f4001885865b0015408029a70142f880da0802405001c4c816208004d5004850802e08000712c20d4800e041698002e04fadc02c642d9f000060bc77400640801ca50426cc8074086559d0001f4802804b21c000c08571c00d22c5b18007e08031ff0069fc8006040320000601c7dc009e1c8938001601d1b400487d4f5401dc080069d16b2d480a608019810349388018366d38005c0800e3b0050f0819c0800c5b1748e880320803d370006ac808a080303b04b140810e080365902bf0c8232a1a3c0003008008692a8be0800877dd700078c3b1200078080285103ef5081320807c49015454806008a91a10000dc802808010b116487480620804283000ce8807c0798c0002a8bd39400ba080321d01b82880980437f8003c0b86d001ae0806faf000594802a7d4ae00068022c700052080cd6300012c800c0307d4001e,
  0xfe1a4004e0802803008a1080060800c91011edc83ba82405002281982e00006bf8394000a0809575003840801408cafd300002880164ca1cc0066081df45000360803208002930f03a4800a08020b9114ca8803808000c7015608802822b528003008001850c8418803c080085303d710803c080296500e2f8802a09012df00003c805a083143b0004b0807a153194001c080028381261c803c080052700837c80b60b350004cc0803ff1000618801808111eb0045488054039e100054362958001a02102c0046082012b0000a880500800c070015f880e801f15802a208005d1003364807ccbe59c002409a6ec0014080c6cb00013c8040093399700000c80145a005c004024e394000808011a70fe81c805a080013d102b60809408008cb022788802a026d54000e78a2c800063b365c006408037a903186c804a080098f00926080360805c2f00216480182aae8c00e2,
  0x403a30005e107cc4000e080393d005b78807c08020e3002100817401bb8800aa08022e5000bfc81fe08323230001e882400800bc3008458800408032770006c0806c080002f08001250773b9008c08020c500a33080e4180d5800340263a000666ae60c008630873800400545b8001abe01d4000a080003508000e507c081001e11ba7c000c080031d02ccf4805a82fcf8002608002650d23ec801002cb44002608004a9007c40800a080cf0700045c80b0b1532c00f406300c046218762000064dd74400142b654c00ea0cd5e8004008015cd0c98288018080095501e5b8806c080042d1990b0800c095d1390000188032080096b05605c803a08000f11c5a20806c08012af053478808c2506d00004d63638001410000a31c6f00802a02244400d8080392506cfd480ca0816cdf000978822804fc0800262214940030080269b0008fc803687c200005a,
  0x8022630d835080180832d0d000200800a0dd90400120bdee8003c08000c508001a51b8191001408007c3011a588018119008002e0800d012c5fec800c0800ce303e8d480060818abb0006d880142489f0001808040a900fa6080ca01ade4000633b580003208029e90037dc800a080177b018678800c0802add002730808a080023902a51c802a0806f7d0002e88002b8c4ec00281e34a4007e0801b9d0026e880127ffb9c00020800191064cd0803a03b3ac001e2c47e000502311c00064093865f00001881ce080a72d003f0c82a0080a153000e948182085de810000588084907130002a06fa24000a08017bf017d48808c083e15300007080ba39e32c011e08004c100a4a0805609147d30000148052022410002a080625f0013d4802c3a91b400480800065d57bf4801208013870010f08016080366d0029f480120c85e0007a080187f020bfc80ca0eef6800420800b4778aa048002,
  0x80f0a900648480480800b47132e8c80c07feed40006080004f08001cd5f198100105504a0001a5668dc00de478e50000c694868001c0802c4102e6e0803c0805539011fb881a6070ce4002e0800c2f002d0080120802ba30014ac801a6dc228002403ff2000d617858400120802267000930824e031e4c009c2c468c011808017d5003ccc81d005a4fc019001e69c002608002ab00f28080761b9b64000c0277a40018087d14003219496800d00801459006438800808000e90800233027629003c0800bf54b0640800c0804df90059f8801c879150001e08034010004ec8096080034714ad98803c21a890001e080081507146c801e08009710117d880022b579c001c01dde400981c6214003408030cb0a1bec80602cc964003c08001190ebf8c801e04dc1000260809a4f00032c80d2c887600060050660057616751c0402,
  0x2345400240800095b1d41c801a0800f5900115080a8082762b00056081320537f402800801c7301509c8194080fa430036ac826409bd2c00b40eb2a4003008000950458b4800a0801475001710808a3c4b3c0062199aa8006408044090143d0803608011a1010e848006a86eb800ba084ad05000054805a0800337565050809e77f62c000608a89070000688034080050384288080846be2a8000208000a3074d14802e08169e7001428804e08371c50000cc80843273b4005008013ff01c7148004c6e334003008018a7028fa4801e0885f000300836d0000e02165c00040800ceb0369cc80180472140092025628000a082eb4100017480060f757800a4079b50004624feac0018496d04009c080df67007d9482a02211cc01161b15d0006ab5236c00ea080187f002fe8800e1f5d54001e03a27000e209f3f8700000c8398,
  0x8370b50001988228080f7a50002b883023068fc003a080782b0121508026519154001e08012cd084148803c082feb7000050807009493c9000030807e0805701002acc8018080601100041480027559c000420943cc000c0803b2d00070480240486a4002a1855880028059088004408003df0125b0800c15830800dc080078dcc2220801475f7d80048b45188004c08005cf493dd080200801b91001c70859849c4a00182080669b001994800c0436840018080007f023fec80041ac70c001ec218d000061bad1c00140803edb001934801e04a02001020240d400ee080006b080009d574a4100b68be8840016129108002408001910749a0800e0810189005c248054080228500194c80a008007ed0e3424804a0801afb003698800a29d294004e08025cd0071e8808c08007134ad8008040080001d0800175089281001808007737f54b0805402b00800020800de50b49bc801c,
  0x179f7c00020800607005c088030184e380028b909e8001402707000240806d3f00245880948d69c00006254ae40024080067f00a89c8062298c8800240800b470fa5e08024081f72d000148804e02252c009c0802fdb005c5c8016080004910bbe8802a080044301848c82b40800be10021bc800a08023b101e6d8800eaa662c002808000534f6fa48032080a5dd00017883de080aee500200c80101cc52400440d7b1c008a080004f0e9c008112080735b01d01c80085c17ac001c07cfec000c08deda9000024801ea4004000300807c670001e0801208012bf0047ac804a108f28003a080e0d7001c5c80020802ac5015dd08016080645d003b7c80d204a16000c602841c0114cf3f24002005c4040004080010d084324802c082ca91000734806a08082df002fe880060801c3310efb48018080015d08001c9022e6d0032080395b0032a8801e081170d00211c80fa0815aeb00010880a8,
  0x8f6d80028080a1c500a2a88002b86afc007608031b1043b48803e2e609c00128a0368009a0c43d40036025de8001e4572cc000208012bf000d48802a08031ff0019fc803407f32c0012080031303fbb88198080206901231880ea0c64a400ae5f932803fc080f8e7000180823a062604000c080285b055f14803c082154700102c8116080ab5b001f10801e06a69c00600a2784000a1196400068913e10001846eac0002a0800287080035f014b350024259a54004e0800af30199b8800c0a8430007c0818749000a388032167084005a080321d0018e08040544e60000225687c008206df380002080051b649a2c800c08030a3035684806c0c238ab000004812408056f3002c04811408006a1005a3c804a90bf20001808029e303c830807211945c0066031480004002ca0001f8082220b00015083848c4108007e,
  0xe8974000804228c006688f4b000c4aed3c8003c08001850168f0801491b15800040800a3912bd0080180bd57000660800fa100cf6c8002080115902ea0080586a01d000cc080712101750880140d5ad0048c1f5f0802fa2aea0400161728d80024726bd0002408009351292b8802606f814001208068b1000b68800a080644f00e22c8026068be800ca4008e40014080d261000424801c0800c5b2cfa6c817c16933c002223c08800560802e5b07a14c800c080089b009ca4800a0802027006f90807210000670c165c8038081b343000154800a0801c19000e888048309f180006080975100147c80c008009e300317482100c2db400140904e4004008009f5013f2c801a02299001128c26ec05a210006fd0040b8809c0804633022b5080049eaaf8000e47f29c0010817a64005ad725d800800803e330003f88030,
  0x80083300b418802402c8e000061bf3b40020087f88300001c807e1185e8002a0df4bc0034463ac4009208008db3739d8803cdc68800070019e6000140824d800160800293bb74b481a03df51c0168080041b02d364854c0a473400060801e6d0aa52880e84d76d8001e080028108002e301df7d001e080472f006a5080126a638c00722d2388006c080b0cb00a65080080805035000aa0801c0803ad50414a8803c0814363001110801a08b92550000348030025d0c0016080025f01827080aa08197830000c480faa44be8009c1b25b000440800be1512a28801e54f5fc0010080062f6045e480ba1ce19802a60803b5f00132c83e009d0c23000014816801f66c000c0800ed103759480460804c610086b88002023e9400600802a8902dba480224a0370004e080a2470001748096b03dd8002628000053d4d64806c06b5b400420249e0000a,
  0x80403f001020800e1be21c00480804d2f0053fc80345fc9340038080be07007a848004080546b0265a48026080561502253880d69eafb4035008008050041bc84365edfd000682ea8c0001c0809faf000468802a0800ceb1ebf34800e0805a29000478803405613000c6022c1400020805579006c20812ccc8f08004608071ef0021fc805a080027711b54880080800a2101229880060801c1903038c803608000ef00f080800a08009770b78c480ae092cd550000308006080a3a500015c80180800577688f8c8038080479901644480067ff4f8015c0462e006d2083b1590000a480040806647014544809c08007e12d91ec800e08003d7004760801c86bb180012029f340002080018d07e2c0802208000430800971038545003008076b70025a4807e0800c074db26080245e14a8008c08f9d8100004080220800b93003f3c800208005776ee0d880222a7adc008002672c0016080064737f998804e083c4210000fc8042,
  0x40729c00709cf7440276080035b0ba76885c408236230000f08066080025129f1cc80082be8b4001e806998000c080378d011b4080a0034500004448e018000a0807f150020948012083988f00054080b411dee8001a01a494004c08090af00021c80260800abd034dc08006044194006008043a901480c80182d748c001e694c580018267e680082080102b001ddc809c101e1400380804e670081748078233f0c00120819a89001688800c080052f8b5880800c1dbf4800165770bc000e081a81b0003a080780ad5d00028aeab60002086236000760853821000084838431b71401a40801faf0e96ac83bc0968fbf00001c802808004b10058bc804426431c00240800095080010f024db5005a48206800160800db753b68c8014afb11c002a0802303008b70803408008210886988060085c5b1000078801808000431f95a88038a36d080004,
  0x8002e7310a80800c16f418001208018f50964ac802e080224b00b8c88150159ca800086cb528000c08135610029e0822608703c000c3473dc000c0811041002de4800e0b6848001e080003b080a8c800405f46c005a085b7e1000030803008018770fa23080080801ec701ce2080640803ee1000a68803e080377f0006f48094080085d08aa2c806008000e5241584805402e56c00b0188324046608000bfb22d20809e08001c100be34802a7486f0006c0801079001558809a07fd0400f20c596000c4152fe8007208003fb021c9c809c081c1750000b480080800551051314802408ea19d000034804e08003770213c8804c080022d0133b08024080099b7770a8800e0801d8900112c80102b286400325eabe8007e0803ec3008e9481127846380008080326b00b8b8802441d050000a081eac7001254800e08003050051208034024648002408003130d02f080206fd6100096,
  0x4936e000420801aab077a0c802407c17c003622c548004808002ef159258808c080335f002bc0801c8ad488003e43ef7c00282c919c00300940ec0024080006d0d2f9c801e0738d800120800191027ef480f008024af000aec803c080022318b01c80de08005bf19d46084aa0800eb9002754821c08008dbc578ac800e99ef7800160997e0100000c80140802a1d0018048006308c98000c09cf80006408263470006a8800c16e1e00042080025f456ec4803c080008309e124802006d124001208012530026c0806605cd3400c61a16980094080003d1b714080021bbc8c001e02cd80000408228bb0001388092387fd400300801ead198e8c803406066c00300801b2302ca84805008172e50000c4805a082becd0002388016080006508000e352b445003e080edc50003b0802a0828bd30005fc80220802c7704e888801a01c184011427255401622f6e88057c,
  0x811abf0000d88270091beef00001880020c03f4007e08002dd06d08881842cc5b0046208e098300003c803202af580030b0eb58000c0800e7d4c031080160587f4001e3eef38003c058e90000208086990007848006080001f080006b14762100160801f0f016c4480020279100018a11e00000a08005cb011ed480e0084a8400c40f4fa4001a0800b1b002050805455f768005403b3e0000a08001670417b4801e0801df901ef9080248261e8000608da14000e080222501dfe08060408aa0005808013f9008910802608033eb0024a4801c080238f03a824804208002592b7148804a0800c61001ef4808e08004090b812880d20800de71e84e4807a080004905126084c2cc211c025208007d3214d9881a40801e07008f50800608009432cf59c80484e584c002408001a30ea43c800a080011b21a428800e08060730004fc80520800185097e18804a0801f91000a048016080157d06f978800c,
  0xcbece000262c4404001e08001610800269024e39000a8f4c54000c43287c00180806c59001b9c8090db3e94005a08032f90066788024026460005009cec000a21740bc0186080422f011cb0803a179d0c00ba080e22b0022f8806e2874bc0040080076100e634803808007c900a5348022080050b7e8988801a08003fd0050d4812a085dccb000090803008013af084f3080020808939004ad4800c080961f000274801c1190c4005c0d3d84018408051970030e48044171f4c001c792d7400240802875029fc4801a080004306b6c0840838f2d0002a080095900b29c800a080232f01d388802408029ed015900803234612401360800737075b70800c3f63780056080033795b66c80040828dab0002dc80020337a000180a9550005e2326bc00988fbdb4000a08053fb00183080ba06dca4010e080080f00df20803e082e9c9000854807847baa4002e,
  0x9b3a00001e0441840024108b9400427512d800120800b8d035b14803e080017b00bfc8800449c350007208ccac005a0800dc72e2168803c082090f000540805008012bf1848a0806408044fb0014e881460803cd100488c8090524da40094080016f08001a500e0c5015e03a2c8001c01d9d0004808020b90b1a80801208bc44001408082df002f14805402a05c0016055860006008005e701c7a0804e080016702b11c810e0803c1f033f48822a239234010e020a9801720ddc7c000c0801b41007df4802c08002b304e0dc804c08003a1011bec80800800f9512b80c81fe51a370002a080147502485c80beb0ebc00042080170f25461c801e08002c5072600802c080963b00018880100836f7d000438801806f1980032082af770000a4802e0805a0d003b88804a443d7c00120803ea101a420800c0801aab043e98800a1751ac003201ae300060080184302d0508658,
  0x94d4370000108192089ccc70000dc81a2080092f0ef2f8800211e16c00040c09b4003853238400180805135003b0c80286a947c004e08005d5138630806639822c02f42822c4019e08008bd0030608014081668002e080052900e22c800e0260800060044fc000b4022fd800ac027000007408423190004a880820800047080007f1a4a2d004a267980000c080035b024de88018081c70300074880100800151078768804a2f8bc400520800905032be0805c0870b8000a049b840024887f04000c08002954d10fc8014081f2cb0015f4802a1468b8027652b29c024601a840009c924b18048c08009d916feb080a609117c00441252cc0004080008303201c803808009c702584c8004079bfc002608004ff0045b080400cb490000e0393c400109c9dbc0006073cf80026160eec004c08044a50128c48012,
  0x8065a10045a88030080010d83b008800208007e10270f48010080127305d744803c0800241015a4480a408067910169b48106024438023a0800853027a2c814608007452ae10880461202dc006c0802ed300249c80c208007cd00e2608190669c00008c9fee480012a47a7c000a08001a50c783080660800e5900759c8060080060d004fbc8092080003d10780082a60512540030080128f004ccc80fc1eaa74000c1ed66c00241001511000ba4800a0cfa0800de08000ad02e2b480423e425800b46fa740000c05269800541a7d80004a08005ab1141fc80f005c794007007821c00660806f850098a081f2254784032a080118d00205880660649d4005c06d8ec00180801e3d000f94802e070248002c0800a6f00c14080221000029935ebc8006080aa5d002f10807e08005e73f72b4806209a7c17000010804e232f1c008ab0b100002a1d0e34004e,
  0x8016970f01cc800a27abf00086083619300070c80420800de70b77a080300803b2d00c74081d808000fb018150824e08006552164fc80ea24faa000183ddbd0004c8d0e5800500800e71060938803ac10e8400020801b370b65c0801c08521630001c8808008726d30000c8800c0807cd5005ab0807029be300056080aa59000154800a08002f904899080f80800b3f00baa08018cd2550000a080decd0016d4802a0800101041e68802c08001af1b5c90805a08018b906bb54800a086868013a04387c000c850484004208008a56e6ba880220801445001b84803808002ab04507480720245000060084945700014080220800e1705331c80540800373572bec809208026590073908348082e59d00016082160832a790000f480102b8d5c009608009ef6dd4a8804a0808e7f000284800a02fb8000f20801a0309347c82344e1a6c007208003371e99d080160800b9b002f9480360658f800120f897c001e,
  0x2b3a803be08006bb80a534805003ad2c0004080109300744c800646d1d800180802987000d688008080102b006008800a08034550188f4806208001a301d8d0801691a27400240805c0900a6bc8002080016f00e49880540804ab10049f0803a0341640048080019117de34801a08072fd010a188016029124003008002dd4b57e48048080144d00257480420800067a4ed28803e08007cd014c6c8012ccc2c80054248890010e08003b900476c802a037580006009754000e80977d0023627a00c01540669e4023a08001c901d95881b010e43801ce06a794000606b160001ac8c0cc00120800e3b00131880069a3c0400c0080465d001b44800a0801051001248804a0803d1b044404806c5575fc001208005990066f880340ba9300050080061f0e0ef0801c2596f8001e2a92ac000c269d540024099b94000e0827113000260804e,
  0xc7af8c001c0806e450049bc811a080028036608c22c00440c42bc000c080363501aee48036040460008e08342770000b480148ecccc00a0080010f03aaac80320800f5b0053988022084a569000114807277d750001a7efeec002406cd7c001c08011d700a14c816e35bd4002480801d53016c3080480800b110078a0801c08017e9019e788038080031d0051f88072082467700012480a212b470001c528018003c08008cb0d5ba0824e03880400f63a794800f404f5f0001a08000f108003ad02af2d005a08204eb0000f8802e080224b008b74802608bcd610000208046080834100054c8020080564d0010f4807608006110156d8807818f3480018080576d001008806c08000111806f080181ecb40006e01df2c000408002a502787c800c0804b43002ea4800c0801b9108c16c80121786f8002c0801bd700095081e420125801a0080903700092880ea0800a9f00a15c80ae,
  0xb7e4f4025208005bf0b97b080124a06fc007e9eb27000280800407040f20805408089c3003468819803e7d800180808353000978809c08007d36ff36080c0080b8af00222080380803a51002c3080640800841276a0880b013d2b800300803653002d388010a32b2800686d7938006408000d326b350809c084dd790000a8836004069801d40804705000a508002286b2c0048080023b64c5c4805e0838e6f000480800c0805fbd0003488020027ec8004e35d7ac003c0801a87002ddc80de080006708001eb156bd9002e080481300408c8282080692900142880442fef700006421cdc0096172b58006a0800d3d61388480e408001d3085a64807a04f088001c14a6f0002c0812080024080c8dd000c1080247f1b480006930ea40028081f2df00021c803608119890006c0809609dec8500000c80e008305cb00007c83a80800e957164c4805e0338580018098c28007a,
  0x8025b1001e14801e02e7980036027f14004c08004fd02b14c8050205ea4001602d1f8007a0803c010606dc8006b019b8001e0802bfd04200480221fcf3800748a6970001e08020290008fc800ca61d440076336210000e03bc740024332fd4001e3c86b0006608392930004f480dc081a5df0002dc81460801a93074bc080b408103bb001d1880d80801f75000d28803c08001fd0084b080040664080014a87400003c080100300cab881060802a2f0a952482585dca14009808554c3000034803c0801a510a0c54801c0b56bc00440807bfd00023c808408189f500044c802a08013d50b0e8880c0a0cd68000408001a513098080840825d3f000078800c1e6c600056053704007c052d4c00c0388c74026c0e104c00d80807ebb008e1c800c080574d00416c804c080049d07c14c80742cad04005e08b7b1d000060805c080467f001478805a,
  0x7d67b4005a11a768004e08056ff000564813e10b8100138080071f02472080080802969004ed0800408006cd025518808ad76a54008c08001cf922bec822e08007511e4000817e0defe4007808003b303fbc4804a08001670486808018080062f005650804250579c003c0800a7f008a04804009466a500000c802c07591400460800d010260d0804e08005ab0c70748036080a9130016388060341688005408002bd816d8080a4022e5801ce081db6100170c802a080040f063778822e08000ad07781c801608020e70a164080020800907072c4c8004080015b0142ec800208633f5000050800a080018d137d9c80661cb8700024309888007a0800fd3044d2c825608018370016c881b00809b930004388008080045501776880040801bd9006d5080244b95e8000e080095904758481c074697c01200800b3f004c4480240800095295584804454eabc00ba8e27e800dc04cb90029408277e1000a088002,
  0x8009552f55b480060a215000080801fe1184460801c0800607350a488018080001d194b388014182b1000fa8ec9a403da080254b00584880f4095b80003218f17c001ca645440026080425b005ed88016080010d0aa5bc80140864e0d0000a4801c1f91f4000c19b65400380804faf00068c8018080033d00d60c802a27d000001e836f14007c0be20c000608002a1344dc081f408053e90006f8808a0800c830d2c5c8088592674012813a65c025e45698804680814b01000958800a64cfd400180801a7d006bc480020803109020510801008001f70800355009e710078080003d0800053072d81005a08002e723d0fc803208003350cf0f88004080103d057a2080140809a130090588006880f5400400803ed700294c801224400800480800ac1006a38801819f0f800140800199009b6080fa080538700093c802a080038b2a0fa8807a08821ab0000bc818c0800e27027064808e04c3b0002a,
  0x2b0480078080010f0b65a880161d994c007807e42c01200813c0f002904848c0384540012080022d12a08080241e6bb801ce1abe5400c008063b3000e64801491ccdc000c08002692c1994801e01f6a0003c1ebd98004c0800a97016170800808021d7003080800408029c30032b8805c062ec000247228d800a21d38cc0030080a02100067c8012061570006008003a90058d0809056c9f0000a01c1dc006608003cb019f508110125a10004e030b74004008100b10000e4817c141b8401bc0810fa3000bd481e406d35c000ca1db94001a31b0500064080008307f008802c1636d000762779bc002a08004250800665005c71009e0811b6f000de480600837b2b00011c80720800a7503a6f08208b99fa001340832fc50000c880e403a4b0002e01da0c002408005b3774ad4804e08004430068d0805408b950d0000488006,
  0x800f47002c6c801208003cb0048e0800608021f104a97480646206ac001e08057770125d0800e080079d00799c800c080b38100537480900ce3037000004805e02bf80004808016e1028a10802c4ca2880036082a577000bbc802e080883d011eb08060080026908006a1006e11004208023e3000834805070ab3400f008031b10049fc830608021b5034a00851008006550074e080160862477000084804208001e7116d30801e08002510233f4800c08005d1005064800c037d640012080abdd0054608002080b46b00662c801c0908fa700003c803002ac84000e22e1580058080004f0c6b888036080060d148bcc80080292e400461017900014146e58001c08016d916f350801208049370009b4806602fee0002a08009e3017e1480300fcc9c005c11096c002a08000c10adc60802e080035f07380c8018081700b00053480d208199030002108012080166909b01c801208007e100ef88802c030470000414e9f80020,
  0x800259abbb84801208039dd037c48802808025d90bf3b880060257640024080164500de6c8012021f30000e08067c1000494800c08006550091cc801c080050b240b34806e080247d0006e88010a09ea8002001cc2800360803d0303348480baab3308024602f17c01fe0800427008000821008004a9482060800c581e28006408011a50549008020039f4002761896d40060142c4c000a08018ad06f90080720f29dc009608008db002d9080360b4ccc009692b0680006080340101a8a480060800eb10021c0800c080a5fb007518802a932094008abe554000f8b891b00090131750007623a594005a080298f00acb080780b9ca000c80801981002bf08058080052f012de0806e08013d51833dc80460800647833da881e208091d90006bc8042030190024a08016cf007b3c807208006f71dfc28802a03c6540192d00ec000200801a4d00d900801e,
  0x8908e000de08008e106d164801e080158f0f2d788008cc22b8002a080003d073154801e0d6858006c0806ae1000670802a08003732414cc80f4c5f4fc01221433b0056241457c000c039834002408006f71a26ec8032080017b305638800c06f4100084080024b00cce8816c129450007e080028700816c808608009770ceb188006080065394afcc801808196e1000cec800c080017504874c80469ff678001408000a30186a08030081237f003880803408000130e170880122d590401140fe4cc003cc0b3c400569a2ab8003a08030a901625480424ab770003c081d36b0011888594022110026408039830004c8804208000e505a83480680803a1f002b4c802808086a500105c800e08219f1000b48803c0800d13075af080660811e3d000514803c17fdf4002a1ebf48002e08005bf0050f4802a080249b000ca8806808004c100e828801e08c870b00002c80540800f6700c43c800c,
  0x9fe020004808000a702491080340a4a78002c0416f0009c10c8280012080a04f002bb48442032b5000623f6d94001e08009f7003890805e07eda400ba1e3480012c080008b01fe7880140800dcd10a900801e0db0c400ca080045d3c90308014080af7f000cc8800a2def04003e080013700b8e8802869388800564d128c000c87f07c00420802dd3004fa080720e099c01504b016401140801849001e3480b83c22a40054080289f025eb480260807b4f00091080120530cc002208000711d17688006065304001a0801343419d88801e1c0324000608058ab0083e08034083c7f70000a88398080139d007c4881c0ce0478006c080025114e350801a40b74c00060800bc30039d08012080d7fb000fa480b808005f334cd34801e031020008c080772d0003588028080085100eb688012029e14007806c2dc002a08007139a395080d8,
  0x221938000c082e895000b20804c080016707135880728bb5c400320e2a000046080008301bd4480120804325009e708180031050007201f794003608004a903d500804e0800cb900639c801e0233e80020ca463800b28e7b8c0068080247906274c810c080132d054054850a08002512fb39880f00d0158001a7c3fdc00240800a93003364803c0f5bb4003c0800c5f00568c805e2d138000022525240018080557900452c800608000c5080021d02c2410048080b6a50067f0801601dcc40056170278005808006a30d8f488024080114701eae0801490a05800220802d61000b34802a071160000e05a70400241ce79c001808015cd00f8e4804e398c9001380800161013780800606b684003002a73c004c087684001e0807baf00dbc080140800a6300524880061d135c001e080016f080055d015131001204e25c001e0914f00048,
  0x8080f5008328801e08005ab01389c8134080028d0164bc80a60800cf1044508809008003b300d7e8807e0d22f4010a0800df30127888004080373f001380800c16db68006c08005811291b080240800199032f58801408000c502aa6081da6b387c008408002511cc60480340e0994003009476400d208007373fa098803e08051a100577481200811e4b00035c802a0801d21011888804c0808e1500d41083bcc81c68003608006d9022d848024080120d07b47c8042a6aae0000a0800151024fcc803c080015b08002e70321cd00720800185afb690803208023c500167c80100819a1b0001a480180801bd700c54c80380a096e3000014809006caf4005e0801e13006e10810e08001c103aeb4800261fb70004608132f100012c807208002c52c046080a808002b30311d0813e08009e318d56c817c3ec984000c436364000a7cd1f00074928708011a037eec014a080002b08001190d9d01032412e03800540819de10001d0800c,
  0x8215ad0000c080140801147031988804ec771bc001208002e708006fb00563900480b7818006c3bc4b000f4080041b003d3883ea080017f0800377014fad002c963724006608020690045b0808422b26800240800cc70013c080240803533068698800608002e302af44800a0804c570064c880780800c3103a9f88102cffedc0230c8d784000c085035f0002bc805808009a3951b6480420803ae506b568801a08000f1080020b01363d001e0802cb30007a88018080c09b00107881960800f590014dc804eb5e33000421a9c340026163480000610d15c0034080060744c6f480360807ebb0154e0804a080098500a9dc802e08000c102a8708056080f2a70058348046080008b05ee4881da054f0c00860800d850acb88802a0528640228269744024c083271f00006480ae03bea001aa0276dc000c08011a101e9ac8058615594002a09f27000300800133080029501527100264d58ac001602e2480018,
  0x8004d500f1a88010086c25d0000a8801e08008db0024248024080094302786480380927ac003408016a900180c818c08009591d4e7c80d4081231900076c801e08010910038e0806618c77c00880800a5702298c80b40801727007ee48002041488001c080004f054d20805a4aa7440006180c6000080800f59008bf080344eaed8015c01e99000140337b80012137a7c005e0a3608004e01cbb4007a080a7230033e880c60800d2d1905f4802a0805671015fe8801008001390800185016c39000241cd7c002a0785c0007c1b5448008c0800869001ab080480f00a00052080022386f34c801a67edb8002408035dd000b808024080775900359881f808083d700026880b802aca801c4068e70016c27dc68002605c48c00240a06c40040080c83f0043d482c4080163d009dbc800c081e9110004bc803e3403a800a819e42800526ccb94008a,
  0x4d65dc068a573e6800c0080197901c77880400838d730001f8801eba540c00120897f93000018804e080015b1052ac801208319f1000048803e08001150800293042375001e5369200004216228001808005cb240b28800203c884000a0863d000120812ea7000594801491fafc00520801549297660800808008cb0068f0802e08011c5011964807e08005a7065b0880ea4f793400080800f4f016a9c810e0836cad0000e88076071c64001e081a0e10004b0804805058000061000011d9bdec8054d4031c00120800581ac8ac8804a27470c04de080064d0b8218809608005fb30744c832a080259d012a98801402d5f00036044314001e080033b00c368803608359ed00005c801e0801ab903262080600876ae70000208022080026b00717c8014351af400460802a970008288038080928300e288800a14d8ac00d20706800056059ca4002808010e700963c80aa1035b0000c,
  0x8000a7021a3c80fa0815c95000300809c0800107040d8880ba465b7c0036cefe68002c255d9000be080341900048c802a0803571048e408048080290503c75086a2081bddf001b6c8078080025708002a500a4c500300800a1f00539480380c9c6d3000004804208004cf034058801808005f303ef388058087a5e70000a8801a4398140006080188f201f388036080bb9d0004f4801e8342e0000c529f18006408001cd0a5f00804404362800040800edb0015f0800c08003fb01ca88801a1a741c001e08006ad003e0880ae080222b02d23c804e0c50900084080069d002cc880420804ed7014744801208005ad36f940803c0800175012f6880d80809c4d0077f8800a081776100156c80780803541012b04815e0344c80004c67590003e04de7c0046080148d00ddb8804a0800161012e9c800a08000470593a0801a08006170da1ec806c0546ac0042050810003008191b9000ad08034919fc800bcadf6300282,
  0xa4d0d0039608007ed5b7d748066080616f000398817408001cd0381b08010080025f323010800c080009508008270270d9000c080056526388080260b87cc0018277b34001c066ad4004808095750002dc80182aa854004803c7440002cc3808001c0800a31039e40800c1274b80012106bfc0008,
]

theorem S0 : RSFrame.seg 52999718000000 52999718998364 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000404414414500014504510410514510514514104114110404414514414514104114504114110114410414114500504414114014510410414414555551555555155551555515515515455555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999717991808 0x0 D0 7613 = true := by decide +kernel

theorem F : RSFrame.finOK 52999718000000 52999719000000 52999718998364 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414514000404414414500014504510410514510514514104114110404414514414514104114504114110114410414114500504414114014510410414414555551555555155551555515515515455555555555555555551555555455555555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999718 * 1000000 ≤ n → n < 52999719 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999718000000 52999717991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999718 <= b) (hhi : b < 52999719) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999718 52999719 RSData.cov b hb hlo hhi
