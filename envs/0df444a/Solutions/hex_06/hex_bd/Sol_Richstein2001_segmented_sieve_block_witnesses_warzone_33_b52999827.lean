-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999827
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:05:39.378677+00:00
-- url     : https://prove2.me/submissions/889b95f6-2f0a-4086-b9bd-b566960b3455

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999827. Every even n in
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
  0x307ec00600809fa300152480180938037000024805aaec4b000740861b6d00009883100a0f6800d40800067073a00804e080051700313c80169936a80018032448007e08020890c932480b609060e5000020805819a55000082a79a0008808053ff00033080620804f1900e92c800608005990a6c0080280806c5500459080060804f630077ac801a080d40f001e50803430a308004208000b308000c102fff501dc0806fcb000634817a0967e8033c7bb560020808050830096f08014080047f08d9c88058054318000208387fb00067c800c05a7640016093696300003080180738000002085408f0002e4803c0814fab0001cc80160808c810057488066056634000e3c6fd000401d937000200800757026210803c08007cfd3c168801caa9d00000615e31c001a0800cc7006c4080040806c910005e8802a08001990b7da4811a1b195000120801df9002ae48026049c401624,
  0x9123f4002e08005110410d0801201f40400140231ec0076080229d014f28803c080051b028500800e02feb40028080089b038ba4800ea60cb8000608004a914de2c802e0800061027c9080666361bc008008026810a9cf480940800815653904807e0229e0000e080013d0189a4805a0803b710011b08078080005332a6a0819c0802e7f015978818e01d4ec01e4080112742492c814a080001d08000e9b57a910002080085903614c800a1d23c8001a080eed500017c80a208008830063e0802a094f7c027c1c898c00840809c9d00af248012555ed800040800c890eb620803c080183b0656e880420865ec0084084bbd500009c800ca8f7bc001ea8a9c80036080006d0f392480421b08e801140801f0f00087080f20803a1502750c80c60800823224d40800408000491301b8803601e204006802089c003008022090128cc8030080655f0051c4803408010fd0dd61c82f60806e89013018800a,
  0x81a459000a988078906a98008c08000a715c0508024080038b00c308806a46674c003c08a018d000024802c080022d080064d0072ad0028080316d00048c800623fb380024080010101cd4080120372fc00380800b470076e482100805e27000cd4848008325df0006ac80222d6be8000617c91c004e0800757059820804e0f2ea4004a0801df9041630809423a468016a0bc3e40010080cc19005f648014a49ffc003412533400020803e87017b40801813f390006a509bbc001408019b50c2d5c80f431bd14000208002ab8f9558800a73404c005008022db00643c8012048e50002808001b1080040f01b9010018279ab00014299ae800663d438c000406e88c004208011a70228f08006081267f0017ac81620801655149e80801e01f254022e080035b6bf26884220800167032adc80340808c5d000cb4802a3029e80014080958100034080be10005c011c,
  0x8016db0013808234065598048009d9980030740238002608000b503d9b48030080275f00845c800608001bb01390080420888c40052080116301102880200b0bf9f0000088036080fc6d003bd48088080365300114c811434aae4008c0802bfd01b01c80221aa52800060800d1f038e1480621a16c800ae2b0a9c000a0801b9d0095e8805008c7ae9000088802a08016bd07c01c8036080205f000968805e08042b500096c80020b0fc800240800b2904f970800c370ad8002a041d440028080026908002cf01641d006e08008bf1ad56880b408005e70ae2f08172330bdc000608034a5003c00806c092437f000018877c08003733ac97080dc0827d790005e8806202500c001ea3bd28000a087a20d0000e48032d1b700000c06c5a8001c08014d5001d70801e35c0f4001408aa8c700002c80120802f05002008800c08000ef06fc10801c835d88006808003fd19a6c880220802635000d8c8036,
  0x2a048003208011390049dc800a021ba000248a1248001209e0f1d00000c80840803ed705c934804a080116f00e96881c6080235305baac812e779c3001a4270ed8003a0800aa9049a7c801e027dc80030080ed3d0001688018080121f13624880081007f8003c08005ad005420801c19cf08002a08060f5005e5c8042080ca39000e70807e0230c400260800b5d003178807e08000b313a88480540947e6900002c801608108950036a8800e0bef04000c0825fa50004c4814408e807900004480c60c4d5000b20802a8b022524803c023dfc003c38f7fc028ad9e608003408036f7013aa08084c9a4e800a48925d000ac0829f1b0007f8800e080bf5f00022c804e031300007808094010020908118021420010e098fdc009c080062f25eabc800208018710014c8801c623f7000065f658c006e0274b80006b66674000408008e900aee480ea,
  0x80e68f0042f080380809fe50016c0805e08014a100249c801e08000c5024678800c082308d0004b080120800035080008324c2f50002702bc800040801387176580810808000a73684f0802a08001df0168b48002083e347000478806c083e5070001408040ca344001aa0804e1d0033cc8026782aa000460800823001efc80b0080232f032f6c80220576f0002cb3f488040208022030a8e24811889f7cc00780800f53572f1c800e077e5800483b7b6800220801253002484803208036070006208010608a0000260800dc90014d480480515e401fc0367ec001e080047f00acb0800c06c8e800561f4f3c004ed862f000fa080187705772c80365ffa30006c152598003e2d6a9c019c04c23c0008080028d013f8480601be8cc0084080fd6f000e7481420800287015d988116080018d1c9274801808015b50c3a9c8046080290302766080720800469040ecc80680808b0d000db4824a,
  0x8052930002e8808a08004a901296c804a08018b30058d080c4080013308001392c6989002062b5f8025835fa28005808013eb12a09881080575b8019801acb801b80a168dd00000880fc021d00005808003a9004cb0802450f38801dc068750001008000530fa7d0800e080351d0043cc801c641544002031198c002808000a3209bd4803608edb5900006080560802add02f1ec803008bca5f00007c805214187000420800d0100189c802608007e10212e080720806415003a04803c0bd9dc00700914f35000024806008124b10001a480d408021c7018604829e0800af3091080815e08039cd001c548304080285b0be4dc819a08503470000588024080006102d640800a26befc0008412e1c005e26226000062ed5d400b4080221b00516c8018086c42d00005480260800bfb128b30803c080fe6900408880dc0800455015cc0805c057f880148080019900a8488012080085100453c80362c2ea8009c,
  0xf944c002808006c506ff3c800c4927a400069d38c0000c01cf08004406e320007c08021b3004e78801a92714c019e368ca801a2157f8c003802c87c00160801a230282a88012080008b0e29748018085b6c0030084ec1f00021c801208008c314d900800c08d9213000078805a08055970010a4800e0800061036c08803c080181d0818e0802208021a100c9b480600e4e4c00d208d6a8700001880607ddd68009610539c011a08000c7285228830c080157d08c0408042b78fac0014731494002a080002f1480c080460c8514003e08024bb0095a880b2ba9a1400680ba364003c46be5c0046103c8000260803995000a548094080041b04ac04803e08030fb0074f0813c08000df662ec881800826dd7000c4880da080408701becc800a08003c7014370803208dd61b000064806c3c47d400961c6c5800240898615000020807e0daffc0016,
  0x81348d00040c80120a609b30000108016080076137bda4808c08014a1040ad4802808055b100411c802608029a7000a7080840b771290000088394080003d08006f7069b4100aa040aec00dc08008ad182f04814c080ce7b00031480760805c0b020850802c0800bdd00135880a00808d0b000588806e0d6e7400220800241033c188036083175f000054823002bc1c008883724c0018097d3400123cafc800143ea3a0003c1078b800220801f0f02757c819e0802221001188815e54e92c0018080014b0222648066088f423000110803008013d50d3d908028c00cc0000807e8b002b0080066599bbb0808c0804ee902241880520a3b240068090d7c000408008bf013224806008019a303b42480445d6a64004c08000df02228480fc0806227000f3c802602883800160800241080043f010af500261bc4a000040800883027c78803e3370b40090663a9c029a0b3f4b7000008835a26759c00f0,
  0x240cc000480800151012030800608bdd7500006c809804298c003444aa74000208001d30096b88018082cda10004e8802e1298c4009c020d3c0044080eabb006ecc8036080048b07d6b0800c5fcc78051c09820000dc0814fad0001c8808446c8c000bc0357b8000a0800481044d0c800808008bd013ed4801e0fb888008a08005c9077ad480340801127018024805c08008bf005e3c80965d7ef8001c0220b0001808508d5000060804a36f964001008052e5003a8c80ce0800049080010d5d47b1000408168430001088012029a9c02b80800e87010d0483fe080017b07bc28810c080010f043f2080020803db5000d848012080226301eea8801608001a5015c0c80483da904004e2945a000620805261010e44800c08000a708001cd0fed95004804957c004208c2f0003c0808f59001e68803408282050000f080544299a800ba099b4c003c0802a89083bbc803e081dd770002c08066,
  0x8000e308003ad01a90101ae08076db00155480b608000df0213c880100801ce10046f8807e080452b000684807e080c8930001e080500834c1b0002808016080040f003dbc802a0800ec3005d008032080044f16c054823a190c280072038924002204d1000002074a74004608001370eca3080080800469003560826408053ef00131880120800af1030c2c800a08103cd0022e0801208001b11c3464806c08075b90050948006080080f202f9880a801bc7800ba11f33401e2048a3003c0081703500037080043738a8007804786800500332c800100800c25078348804834df5800261b1804001808084cd008a64801c0801d75001a1c802408025e10c1e84801a06d7780012b141ec000a0806899002fa0800c0bc238006c08002ab007c50801416a578008808010c901f00880e0336818021a09926401040822b1f000424825009d19400121c38d8003608011ef01c0ec8006,
  0x9035dc00440846a3f0000bc801e033718000c0802ba5000e5080180803bc3002e608022080c18b002604804208029870006788086088a96d00004c8012080010d0246f8800434fce000cc01abc8002ca0fcf0020a03491c0064080510d03174c804a08000f1012a0080340853dfb000168800c08018fd0ab780801a080db550011a4806408fd84008c0807b77000af480e8080d7b10024cc80de0800a6780a7208008080013908001fd026931004e090fac006604a67800b40801f1b050f00810c09967801c408a02470000a08292080017b1875fc820a14ce68000808016f915b9c8801e253f94000c09a8bc004e05a44800540800c9d1c288080120802d43037a8c807c0800959002514805408001a320e74c80427b94c80006570c24000c080ced700024c80206da14400280800f7f0260f4800e080119b0650d8805208000d30aaba48044071f7403ba08007c9001ca880d0080065b0313088014,
  0x80b0cb0011008024ca32f8000cd7642000a203b864026a129488001c080bf8d00177080544f38d8000e080a603008984806608010c90076c080b80801633005f10801e0807d1b001c74807e124e18002a080050b01ffbc809808402c0094a46fc4004804c05c007208597670000d880500813a5700017880060ebd9c002208011f506214880c801fd780330080da3f0006e8800a08021c100767480540806251001164802a08000c702659880260802911000a84801001fbfc01443ea324003608124bd001218801a0807f63000cac8034080010746bcfc803208421910005788232aa35ec00a8036c5400267c5f98000c02f170001e1c1eac00289c9fb4000808019ab000a04804c04fc8c001e08006ad0021608068077270001e0800e8f566e9c809a08000e5080038b024f6100e421b62802ca08218e30000cc817008d42cd00001c80fa044df000a2,
  0x80038f023b90801ea061e400300b8cac0006080860f00927884780803d9d00efe880020832137000604844a01be600004083f88003e0809a910022fc801826fb9400041e01740026048508003c080e73d000e6080282dc210000c0800557004938801a0dba64005e03b9580020081d3050002188006080041b00f06480160819c5b00027080200640d0001c080158328a0e880140800b511babb0806ac35934004a08000a72659d8804613ad9c000c080c34900020480180802f2702aa7480840800fa1039d1480540801c8d000a448006614298001e03440400de0800bcb0156c080740805689000f8880520803daf00198c80f0080018d09bc1c81ce08037a900e3b8810a0cfd540322080101f0079e081268c160c00260801e49188188805a533d94002e0804a870014b8800608275ef000bac804208065e3001158803209fef1d0000148118080296f003084802a3b07c00020,
  0xccb380150a1d4a800048844f0001e0797dc0066043fc800e0022f4802c8080646700160880029259540322931830010a2f6fd4001c08873c10000cc80720800d03075d8080121372d4001e080e1ad0001e0803e977194004c080235100c7a48002080001712af488036209584006008000f135fd2c804635dbd0012c031b78007a8203b4004e2a3c08004e080986f0002248010080082931332c80e0080ff85001204841e08061390007b0805014eb1000520800329005ff4830c08012370baf8480120800751310050803008011810e16908068088cff9000100806008020ed11abc0801c088fdaf0000a88060078f180008317b88006a4502940002080048b003520800a0800fe90085d4800e0344b0001e2577340150ac1c140028080050908008830031ed010e08017b9067458800e080022d053b048036080259f06652080062ed5f40042,
  0x991a1f000018802a08042890007bc81b208016eb012b50814a01d20c0022090b5800360ababdf00000c81560800071086ac084c2080327501794c804808001af028044803c0a165d500000c800e03c9c800602fd9580010080008308000950278590018022b18016408008f5490340800a08029a10bfa54800209384800700800d0f004818801a08021d700094c801c088b9c00c8080016102d6d480280800821016194800c07119c003e080269f067bf88028214098003019c2d800860971d400240a0fdc008e080006508001010538c9003e0800a7f07d49480ae5bc310000c02b9a8011241ad8c02540328ac01740f62cc008802eca4006eb183c8000c0801549018ce080cc025988001808000c7018a48801e0800779005f74802208047b1027318801224eba400440992a4007c10d18400243596f4000c08010af07a184809e48d2c80090,
  0x927d80003c100000b741258806050ffe80024455a00062a09bff4006c0808eb10061bc80080806811007a8c8006080269b02de08802408059e3000eb080401d5770000e127c54001e080096bc965988004027d5000b40800a610091f8802a0808e750004bc804418e24c00de04b1d000220800167080019101f885002aa0c9680008080031d039ed8801e0802ab9001ad480dc0742ec00d40800f4f003dcc800c080023b01fa3c8012668ff000040800989002b388026b367a405a008007b502125c817808003cb0fa92c800c01e38400966b9bf800500817819001888801807f568002808004b10582d880144000002dc6142c02e0800c77033504805a08036d10011d08048080005908000c50310e10056082cb1300007c809a0800cc7615180801a08056b10086a4804c0823cf90000cc8036062448003e4ad29c001c115554000e08068590241888030089378004e0800955047524800a,
  0x8079f700261c805a080052f01c518803e08021c10172b4800a037488000808026350744b8802828d11800920c63f6f000004804c080606500756c800808008330f199c80100afecc00120800f4f001a58805c08002d70067d0801208d676b00001c8060a48f64004002ace4003816f55c00241fd534003005fffc03a8080946700115c831808316a90009748246886a78006008002ab02cca880063c979400220829927000798806606f48c00300800511009684803e08023a70090b0800a0dcf8c000c852954001e0802a65005748803008007cf005c58801408caa000460811d310003fc802a08130690000c0801208000bf080010777b26d001e08000fb10d6a080b4080038b20e9c880122b9cd40042d43c7000444b6aa8000c08c290021c0802a25001118810808001c90281088010080064d00b9e88014080871f001e20803a6714cc006608001d3028b608024d7b068000c,
  0xb6a58008a07e484005420a40c001008015970014f4800e08a39b10000408024028748001809bc48002a5d5d74009a0806be101d64080d408001c927620880a80e47b8013c13b570043e080004303986481680855a0900021c805087eeac00660ac0b8001e08121d900081480240bb8a57000004800615fe08002e40c3ec006c098cf0b00000c806ec4efe800220800d5567395c8026228b4800300b6644f00000880520821a0900038480321fd600001c080217d000918803c080137b00abf08042113ae4002608001f72f5e8080880800c8300c9f08036080008b025974838608001cf08006530117f90352087ed550000cc816208002e701e9f08014081c3b5000088801e0801c8d0301e48070080131900189c801408054f700175c80403eca84002c04bcf4000c086f3af00008c804808017d516936c8034367fbc009208009a313e868809a12d95c0030080058f002b2c8024,
  0x80084116f78880320800517045c2c800a0800301080063d004fb1002c08008f55513c880040800151014b50802408004a3004f08800602baac004a080279b054b18803601c22c01501942fc01300827be70000fc8018080116f01a85c805602f900002832cd30002a267294008c0808d0b00a0b4802a0804165005770811e08019fd0033b485b874463c0038030f94008808006411b830480320800cb5163f608006086442300015480460808281000258801408001d31a0c208004080143300dba88072080c18d0003e4802a0801741004ce0800e08046d30099dc801008000a711b05c80b60b5218f00000880162f4834024003cd5c0026297c400006a1a4240010080125f001194805c080283d0821bc813886a19401c608079250038a08228083e7610000f0803c080033708003cb00a84900780800c890f3d6880300802fdd000c18810e080091d03f02480142e74ec002403169c001207c0b8001c0754e00014,
  0x800e270010dc807e03d1f80084084ef370000b082da080042523d75c813258594800021d540c002a080015b8498c0802abd58b4002e08012b300d4d0801e08001a521e27480a40bc55400b408018490120dc80180802ff903c4fc81fe0801c2d0384e880240802ce1000d1080460a4ee3f00000c80140801fb505908c81320804aef00cc88813e080991f000aac804608021c1000f90804a3918c40010087f9d30000e4802a01e07800660651b4002403171c0020080029308005c9009de5000a0804025000d2080180802b4b09ea90801e10d904006e09b31800a809cbc11000008806a9b766c01b80c124c000a08006d30065d0801a08004c7023b8480960814bf3002c30803a080326b014f1c80fc080031309675c804e0fb328006613af040050080676f00344c849008e7dc0032310d98006c083097d0002808094dacf8800aa080bc1d0011cc8042080006b077980804c0800b9901bfa880f0,
  0x807187000240801a0806023018c2c8046d0e300003c08001bb04fc68802a080dde90051b4801208026cb00fa5080021763fc00a0063dec0062039508001c083e6810001b080380898e5500002081aa08006550080fc80b208001e700d7e8802ad21f2c000e08003fd01e098804cbe9ce00020084860003a082d0bf0000b480120804133004c38808c0800509008090805409cbdcf000008802ed7ceec0086080663b0009a080b275ed9c015208070870004e8820801da7800183294d8009e200bac00ae0dcfc00102081235b0016848076080048b005eb0800c0800a85293f58801e08082d5008d0c80c00801b2500194483780806ff5010fd4803e0803c9701a7d0801c08004cf028d58801a080bb910064c4800a0800a311713f0800e256aec00de0801e71000f38804e080727f0002fc801e08012bf00e0e0805a08011590c09448016080642b004980801a08038c901681480160803d2100a0e0807e060abc0038,
  0x800445009cec800a400800000808049df001c7080040802da9001de8805a587afc00240d578c000831dffc0070080033703689481d048a55c01d20800b6f013d58802a0800b0302b134806e06d118001e0806c670041fc8420080187d00098c80ea0cf368002e2b5bac007a15b828003408040bd018a80800c08000ef016ae8806008064f70008e8801e0800223080052900a8fd003c0dcadc004e13a598002008016d901cb388048084da110000e8805217e014001e0810a830000d8808a080280d09ef94807815c2ac002608005d100dc288012080035f0066f480400801a05000f9c800608035dd0019f8802c080097765b610801c5b5c48000c080004f166e00805c0809c7f000838806a6e5dac0212080042706f4f0805a080232f01c46c84eaa9f0c8002c0802a2f039d30803a1c302c00180415bc0044080a74d005c0c80a8ae793c00462b5d6800200b1ba80034,
  0x8005ab013df48054039f9c00120a6d8800361c6f5c009c2cfcf4002a0800be905b2f0803008010f301f5908050136ff00028081068d001680802c059a28016809edabd00000884420bdec4006210a3f000580493e000269b15ec00480dbb8c006c08022e513d0fc805483cd4c002e0801d530499c8800c08120d3000690806608123410003cc801e019f380026aee6ec00120800c91099ff8800450b8900006086c6df0001ec801e0800049080011ba9d479007208511c00740805f7b000b2480220ab61800a834b228005c0deeb0018c081dc21000508805e04866c017c0c8ffc01c887f4e40022080022d62583084740801e2f005ad8803004ec78000e08000fb080032b04696d004c08034c9001d4c808608bbba300008880460c83940018080010fb01d748018049a1c00746fed44003408327310000b4803208003fb0a84a8802a,
  0x80005308000b39350d1002a0d1ebc00380803e5700230c8066b390200018068050000a080059303cfcc8392080efb3000278819c0800377096b4080080814155000f7080ca08093430005dc801e08007c9040560801e08002a10a41b4800e055868010e05f0cc025e73d3900046dcb23400200800b1b0018a4800a0801999008730801e8ca60c00600df59c003e0fd2c80004052b90004e0801ead0049bc80300805cbf0012fc80a808005cf05211c8024080072700cbf480260803c8901b890807001f6b0006808086d100a24082a40805cc3000288827e41d374004807c62400f40874099000024801a08045d9001ed080c6cec95c0010949e6c0050d86824003c0801a3f00b3b4800603400000b208016c30011f4800c082905d0000fc800e080384b020cc8800408000c705c52080561bf6c400a00802e85000504803e0504380034080033d1b35708026a6f25c0058,
  0x8007c915a6b8821608001df0d1174807608002950523508186080079d10cb9c803e04c2080064080071f03d740802408071c30003a8801408011e7007ed080f00800095023e708006080065b00d48c8076020bc8000c0ee6e0003003ff00002408002c5d6105880420800737038b5c816801a22c002637202800480c4dc80072087c4170000ac8016080026b3d2a9880484f8888002008004c15cfc08814e0804be90179ac804a0800665b553588016099199300000c809e1017d000a60803bff01058483b00803ff103fc44800c08808eb00004c801c17fe74002a0267c00044082affb00014880282b08780074080281300bb00845008058ff001de0802e01d8ec00243c8904009c0800f9518386480180626dc001a080062fd23160801e6d2874001c08f79c00381226b4001c08008f500d68c801a08001cd0e2b1080180dbbe000300801acf001540801608006b92e5e048012,
  0x69a8600002080597b01b0bc8012138cf800540800ce50912508012029aa400d208010bb001b588064080535d026ac08078276a50005c1a75f8012c08505790000408102052e0401de0800095356d008006080052f12ab54806c080ae61000edc8006033ff00066080401b0003fc800c08030fb042b64803e0806751001c9080060800d130d64848046038dd80002080013902e11480520462f0000e08005b3006614801e9d2c3800ba8d2a4c001c134784007a17f198034c2b00e00182080095f9745048058ceb4c400120801d1b04a178802a0803f5900fb34806e0800f95005b88804808007eb0040b8800a84f744008a08142270002a0801408021a1001808802e084d00f000174805008741dd00002c80cc080106925e22c800a08008f9007d10804808000a71445408146080055d004b6481e0082413100080c8004080121f2a69248050483cac0076080035b08046080f204316c00ea,
  0x960130004e0800515269b0c84620805b1900dc1080820826029000504801423973400302d85ac003c0800aab013d4480180855b4d0000348064080a129000174801e4739b80006081165900012c80364e4ce000300800083175800805c0822cdf0004b88058080107b009f7880fc080041b026e20802c073cd8008e089bd4003608b8c0002c0800f4f0806c88034080003b09060080840825abf000318809e08017f5005e4c805e1b870001461bf10c01ba038100008a08002694b92f48032080ec6f004768808208002cf08008db006ded000e08002651c6e08804c20b1100044080018d523a3880dc080ddcf000e7080ec08018c1006b788286080064791826480c6319da0005608d9d4001c84189c0026080007f080011938ddd1003a0851c29000144802c042c2c004c245274005a3275e8000c60b1c0002609a8ec003c08006df0608b48196080134539d65083d208135c50001bc8006,
  0xce6f7c0092080690b002038802214d1a400920424c0006016f000001e0800679004c84807208001011bd8e080e8081b7bb000690806208024d9001f9c8046080003d08003971245c101e0080064723e80080f02b2f60003602beb40096080016f050c28847a08018b30017c4816223919000202745b000060c709c00120828cbb000220802a108de4000c0805a9d001244807008003fb0776ac800e08025f70062388006080494500310480540806929000344802e080052708006530032b90006089791f00003c80320800a6f5177c880044d475000184c08c000200dcf0000c008967a90000808016080016f053b8c803808006cd0027c4807208046c700220080221d898c0060158afc002608105850002b08006212fd4001e7f17580054080064d037e4081cc500478024e08015370039dc801eced110001208003371ec8b4800408000f108001d305e32d002c03980c00040800af101176c80aa,
  0x9cf480104225620002401cc1800be264654001a01db88001808000ad1f3f78800c080063d019d20802a548914004c080708d00315c803e080006d0800455080459003408000b501e150810a1b54bc0082034fc802fa085854100003c801e39e65800020800d3d6d89c4803c01ae1c004e0800e09001bd0805e073a4c0006ab9bb8004a080022d081ae483f60800f6b17b25880e818000052f60e8c1020843b3100009c800c080006508001751f16ad008a1cfab8000e08015cd057eec8012080026b035728801e080307d049fac8054427f6c0078725bcc001c83feec001202b5480020080038f080039700c36900520803c5300062481200802a890182c481fa2ba4e00052080546d00210c80680800293015a94807e06c07004ba080016f26e0bc804a08002cf08006110068c900040301e0000c08013370c25388086080057702752c802e069d20001441d098000c08257db0007a0800a,
  0x807be90002908004a6129800740809caf00a0c0839c01d788003c08035dd013550806408069b300178881ca0802eb703b86c802804419c00fc3790bc0014064e2c0012898460005201a604007a035558004208f5a53000014805a69d250002a08bd9c000a9aa928003008002cf3e08c8801e080006d08433c807874322c0026042d300088080030501e18080243ff22800a4519bb0027a0ff96c00f2a720d800a24c252c002a080010d19c7808058080004921d5f0800207adf4001e080a937002db08036080141b01f9948016024a68002a024444005c081cf850002a4800a085eff70000488128080857b0006b880a8080510b0397288270082ed9b000098801609b913300000c806c0a04b8700000c8026080016708003710581390022c734c400e602c3d800be080214f02f85c801e0800eb902874080b00806ff5000460812462a1680258,
  0x80b16500030480f60801b25001de080540805e9f006218829a108454033c08053830017b4805208123bf001ae8801208013570035f48044042ff4003a021018001806f07800306a4d480050080112d012f988016080021d659c64805008002f5021c2c80ee08015c50015908020080233300083080881945e00024080161b019b78806e080dc0d0001e4812608009f72c4130800c30a3b80058080060d01af288018080ca7f00451881ec048420003238cdac000603d6d0004008004fd0212d080ea0825cfd0001ec819a080022308003a901afc900240ca82000100ab900017a57e8a402d60800191080037700afe100420805c1d00dee4805a0805cd100acf8800e992a44005402fe4c00648f601c000271cbb800360803e1100aa2c80ae64ccf000540a316801540800089c74b8080203c854000060800815009a9c802208005c9375c90800808007cd02c620801c0800581984e2880bc,
  0x398f24001279b87800b40a6cc0003495a2e80002020434004c08009eb01d4fc800c081d61d0004bc8020080a0570094e481262352880034080064104e1b0806c10dbf8000c0803a4b00b04080020860e5700023c801008a3aab000054802008010c903a19c805a080125307514880e808b5d3f00004880e66af1d400ca5603e800560821631000424801c080024110382480420803b53000bd080365d9aec002a0803347000a5080680821823000100800a082c531000054806895d574005e08004cf0038a08528980370001a0806037003e148028080032901d4548024beba5c00d802ca9c002682a068000c43a71000180800527653c0080180800a13003770800c8ad79800e40800655023470814208b8db300003c80cc1879bc0072080002b734f70807a0800d4f681604801c080358d011e448038080f2bf002e84806c041984005a0800b47006c88803a080a2950001a48044,
  0x80059f2eeac88066080290300063c806ea219f00046073a940066080229f000eb8822e0557f4001a08004cd1453788040091f680014080005981e92080461305e40006080055100f40880920800823008e648024033be401c2080085d008138805411add001aa05ff3c009007a12c0010082e3ed000654813e7025a000c8082eff30003d0802209fba0f00000c805c99d15400881f30ec01a602301800c04a9648001012c708003c08796000540807a9f00aff8801808ad1fd0000a88018080146b00e0b8803c07fce00006080422900156c800608477e90000d8802408001a306cfc0801401e57801482fcd4800f008045550030d880146389800024100002f868568800a0249cc007e08dc0490000788044081d8cf0000e081d808001070f609082482d39a001182ea61000740c8bb8009025c25801180800a81288e888116,
  0x221dc00322f5df0000cda63d801322d837403ee08212ab0001f8826012113800760801a0500198c80720802309000888815c3e83b0000c2d50580032bec34c0030080e4710001848030028ec4000c3a51cc006408c8d2b00002480322894f0006c0803bd70038688034080062b1c6cb0804e06dbb4000e046558004c08001759b208080020819a4d001d4480101a0ed4006808004cf08005cb00419d000c082cb6f00005c8102080336b00095080c408037f30004f8801a02d314003a27e640001a02295402dc08011a7004f2482e84a7c940004100001f51e5a4802a2a514800020afb8c001c0800017be36ec800e0801b41000bb080580800b930077a0805008017410041808178082c70d0009908050024ad0002e081ec730002ac8008080d981000d64800a080010d0346b0802008000c508001750172110010080eb310004b08012092244002008000d3028294800a,
  0x8000c10386a8808a080112d0037c480400801f99020d6c80480815fcb0000e4800e080059f041918800a08000c501e23480c808034bb011bf4800c08010a3002864803a0802d1f01d7a8804a06da5401ba01ebd0006c086e680006080598900795c805a0802897001488805606fe24006008017e90015048094046344000e0c980800420447040024c9ef6c0058100003b198e7c80120801df902140880aa0809e170011e48418080a09d000c5482760833e8002c1cd7e0000c0781e80018b2a10800c0081de4b0002f8805808465c70000a880020594ac000c145dcc001c0800481bee204802c0800b8d003284803c08015410bd5d4816608004690ce448810a080161326208480a608a0e85000018805a206ed4002c080028701e8ec802a0800599071048801608014a105217c800c08002ef47a624801402689c004c080033bdabe0c80020bacd0002a08162c700013c806006c7b40064,
  0x731340002080245f006da8804208001cf033824800455d2d4001808002390075cc805408000e503cb9480b60c69c8012a0800ae70045cc83fe082429b0001a8803a03a5cc0042082009f0004208002320c44004008020110048b48024080082306e58c806208011810020b0800c8e3e88008a53e4b4007e06c6c80078080d8cd00687880040802263005fd0800c336af8001405221000407858b0008a0ac3afb00000c80c0779ed40078a32dec0014080012508002a1013695404026e44c007e0e6a1800600800c83025b48803c6e91f0008c080475d0004d880400804dfb00baa88006036f9c00366144c00090081b97d000ea0801a080181d00a24c806a01f5180050083da1b0000c8830a987774006608013c311afa8802c0800a1f0239c0803c54ce680030080035f0224a880248fd620002401ff580006c8e36c005e7ebf100164,
  0x2760c0038a47a64005e080f2ed000b888024080009508003550e82c1001801b690000c11338800060803d91000564804a0801cf30436a880042a98d0003607995c000c0803d1f035ab4803c08007c900249c80e6080684b000ba880300801cb505bef8801208008210059ec80348b4484002008003a9012e2480360800b470055d0802a1e9ac4001c6cd38c002a08000c50138308078080c3170001e082ee1505f4018001a90405ae0602a80006097d14000408000d34d49cc80141b7b340022024af8005c0b9ed0001001ec30001e080098905283c80120800c7718825080180800101028380801e0803ca70017dc80020802f830048408024b48a9800900abbafd000008801e09f14c00420f6518001c850560002032212000360b43f4003008061b50032cc807e028ad8016e03430c037e05ae00001659e674000c,
  0x80028d08003fb00d98100de055944013408520190002bc80360820fb100011080640800313080035900ac99001e215844000e08064270003b0809c74a818007c08273b9000060807a42703400be0c7dd00134157d3800ac08006830053708138080001312b400838008002cf7031008028336570001a08287400184d8d54002201ec18008408009c7015f00801e0616bc001208047cb01caa0803203c28c00060800a3d003b5080240928b8000a08004ff0176648054080015b115884802c087acbd000044801e080089f05bcb8801c730e6000680808a0b00d090804ccb6bc800980800f25001a7880420809d9f00ae1c80660800709011b488028043b480260023d88009c2b03f0019e08018d1000fa481b006a61c02d00560a4004e082d4df000a88808e0800e8f003cb4800c10893c000c09d205100000c80120800a75011448802a080009d1f0adc801424fa94001c,
  0x807b1d004d7c80060b7b4000020bf0cc00a2080dd17000248801c06fcc0000e0879511000034800a08195e900033080240b89980008080035901413880780826b9d00077880220878f1d00009c802408375d90000e48002088166b00011880540806b270003108234039ce8019c08005a7013a108320080003510955080300d1810000c25b8180034080021d080041b00acb10012080013700d23c8032080340f01b878816c080276b000cf0800e03ae8c00785ea65c00fcda4e2c0046080015d0122a0804e20de7c005a080061f013530801a4b5194006a01c908002c08001af08001c101a6f100040801ab1002118801e86dd5c006005603401283c319c018a02833802ba082badb0000d481f0080060d0f8d6c80389a2d8400640810079000264807e08015d72f6ac0801408010b10023c8801c0820cd10011a0801a08e686f0000748036080397d00b0c0806089b280009c088ba930001188064,
  0x6c89001d408024f709899880ea0389e400a6412218005a0e8df4000c266b8c0018080102b04d3c48018bb8c540018082a5db00015c806208949ff00002880183fcb78003008000b3057ce880ee080416b000654803227f8a8014470777001140275380378062d880004086e09f00003080064c595400980811a3b000884814a0800aab022e20819e01f4240010609fb400ea081f7d5000330801814d6c00006086df3900015c807208059b10011108018b53c20004e08005d525209c80480801f7502cf648074150e2c002e0806439011cd0804a08002f50259b4800c20a1fc0012a1212000060806d99001774804008011452cd444807e1c9398008a080e40100606c80060ccfa8002c0249e0001008092870039c0813a080249b00a964821c080a9430007fc804608002e303dcf880e405b2c005341578d8015e0c2adc0028,
  0x8027c5022e1c8120080007f080008901f07d000a41460000780805aef0037508018080024100a1a08006080006d10f734808a0b3f40009c080401b002118804e0806965002a84801281fa38001e07c59c000203cb780012080577700a21c808e323e38003209a4b4003402eadc00323eccc8005e08010250f15b4809008006fb002d2482300bab1150000048052728958002c1c62a0006a9636e4003cd497e400080804c2100244484bc0989740042085fb610001188090082f9cf0006e880ea080006d11f4ec800408552f50002648006125880007808023c90041d0800c080065b56d85880080809f6d003f5880040804be50374a080120c1a34001e1194000054080023b00b5988026092434500002c808a08001cd080050b0095d900340805197005c70805008044c9003f108078080013700e00083f47f98480006080057700e04c8014081a02d000e7480820800e5703d4a080200800ae702542080a8,
  0x8084af00939480900f043c00060262a000660801bef00e5648166a76598002c080281f003650801c0801b470041b8800208016e510fbc4800a08001a30121208014164498009c080202d015f40809a080153d2537dc803808025cd000e74803a05de8800d80803173010d588258080007f068bf882a62d603c00563ae4d00016080259302655c800e0809635001348803a080103900e9f4800215a6f0005406935800782c3a9800540800cb90017508078082cd1100026081200b19e00046080026507e7d480480800c2f001d34803021c21c008408049b501f6ec801e0800083080023b03f7e10006395664000c081cc750011948044080017f00b61480180804bf70014fc806608002cf05b358802408024410e0330801603621c0008080788300448480481f1e1c0006080068500a8c880060805beb00e4a4814a266a9801f8081cd9b000148815608030fb06aff481da08182350012f8812c0800dab001fd0813e,
  0x800133168ff08012080006708d864804a0802e57003a2880160804a4100504c814a0802e03000d08804e3bcf4c012c0804613003bac818823e544016608115ff0001f882ba43d7bc000439078c00428b62a8004a07ba54000a01ec600012042c6c00080800805001d74801801b20c006ac373c800020816723001a8c80ac080143305f2ec80380800d3f2b69ac802adc9b9800600802065001a9880be44d30c0054098787d00000c825e0812889000fd88138061e18000c61c7a000260800ce342f7fc80a008003970059c480360803f0b00fb88804408054a9015aa0800c0378c8008808037d50512e8821c04074002760811a4f0035348030051fe40032080028302ddd080180800ddb07f5e080480801ce112f0b0801224cb3c000c08043a50291f48030080420500b6b4806c08bfc40012080042508307880241e257000a86afca0003478b0e80056,
  0x80305902a07c8006080036d0a5e0880100821f19000078810e39d4c4002a090d4c1000018803008001cf04bbb8804a080ae5900416c8040080026501f50c81e63cc9d803140354b0036608043b500176c800ab7105000060801db700957c801408002b3100f348034b62d9400cc084f89500039c8042080094945e958801e26c58c00200801b7f000c4c8012209c4800e40829759000790800a070df4001a162238000a4844ac006819867c00228975a0006008002e300a620801402ec180016088a5c30000b4800e0804e91000430801008000710e4cf0803002c2b000141098f8005a0801af3000dc48046051138003c03669000f20a64b4001c08048cd01128c8054af3a0401a0080fd85002a34804608000d30800409010f81000c081ac0b000438802c2199700040080c137000bd0806e0800233957b1480100800511016f2c801e220248000e0800b3f0015748016,
  0x2f198000a01b594000201e1100048080085d04f300800608009e3017e6c805e9ac72800800800a570228e8840c9b4ea0003808006fb6b6150805a02efdc006c0804091000db4803c055f34004603d7a0003c081ed6300145880f8080075712a31880640800c91065130817c086768008408211190000d0805808000fb08002230300c1000805c3900018080065301960080d23d7464000c080384700929c802e0800c9d00151880960869d3f00012c805a1ad94800cc080160f048f908116060574005808077b300fb048048080267b000774803c0801543002004803008002b309ad1c806601e660013408002590a9948817a080121d0257bc80040800b51490c748098080028d141de481c202a308016c080271703f8d080b00802a6d01ac5080b208003b90800727005ff5012e372970000606976c001e0803a7900435880a00514c800021913cc0028080016108002dd0271d5007e07fcc80032,
  0x4c5c0000c210f78003c080037311385080240802773031d58800c08001af010710805608037ab0336d4802a16c5b0004808013ed0f4940806c2c58f804e408006550aa2e08030080006d0459c0808008063c1000bc0804008121c100174080269025cc0082080157f1158f08054080076d00dc98803208137fb002f5c8058080052f2caf3c806208002cf005230804808022210015a0802e0a7b18500000c827207a360004e9e8a8c008e912d0800081206c800300813b8b00273880460802e85000f3c801208003770cd008800e081b9c50003bc800c0806a87002dac803a08113ad000120810208011fb001284808a3f916800140736a0003c04d668002a08062db00466480cc08470e30001dc821a080010f0782e88258da344800266be964000a08048070004388002080188f003104800608098c30084b8800604e88400240ae754002a1e0e80001008002d701dbe0805a24864c0002,
  0x20e568000c08138b30006b0801e085800d00023c80ac0ab87c001e08001bb49ec0080068a18e4003008574cf00015c8042d5e5b000080800d8b051d00802a6106f400220808189013728801a08000f108002f907013d006008004e104126c801c080dd6f000e3480180800125080035900f6e50084139e0c00560803761046c5880400800d6902f9e8806c0809fc7003600802408022390037f8815803d86801421253ac01324a1d2000fe080563f00508481d2080a3e500438080022796ac006c100000dc5cefc801211188000be0801e17000a5c802c081618300040c8042030ad8004008002ef005598808a082d3400020800137022c708064cc9d98009608351af000894818c1d1c24006e06d20800780801319021808801006598800621ae0e4002ead9c580128206d2800821658f401d005a7dc00040f7614000c080039717f79c800e0810a710001888004,
  0x29ca00032b3deec001608018c700f2d080021d9f2c0066889fc0004e32fcb400de02c398001e0a8b0c000408018710107dc80ea080010f06bb50800208197c90000bc802433d75400160802a8303bbf8805a90b78403f20801d35001e408030755c60005a080944b00358480900866d570001dc80225d1db8000c0846dc90000f08002797614002846faac00080800a5703724480f00d0f0c0216058cc000ba080037702635480e408071d101c6b48078034da40016080d199000438800808713fb000058807e2ccc2400040800e2150d93c807208017b91640708012080079f07425c800c0810a410021cc801208008e100e1f0800c0802ccb022cc8802a138414003c1182b400420800527535278801e08001c9080021d01692d003e0800fb50031308474080e2fd0071d880e20834e8f0005f483c00804f870113c480380801b5901c274807208002b35b66d0807c08e9f80008,
  0x7d8380086090d4a100002c80121cf0e8034c08000bf1359608018027270001e080188510b09c801e09c8e800480800443373cc880020539cc008a080010d0a57d0803c080493d0131c88022062154002c18bf54005208003770800655009df90048088e1350000a883b6593d340006080059f2525508040047910005c081ed670000888118080067f06073880bc0814a2b0018508118080010d09900080b0d257a0001601f11c0080bc63140004b527a400da08015c500359880129397e4000a054a80003e0802eb10091b480769ca7b800142f5b1001600393f0006c052c08003c039060002a0440ac00143e03b400540800b152f77648054080518f00446c81780800af14b14ac825e02c808021608003fd00b0c480ba080010d038388805008017091a6558800c221dd000de08a00130000a48012163250007e0801093004544800a,
  0x80049d15189c80607f30bc00240800649024f54807a080624b000b4880280802807079b1880420993b40006421608001808009230266b8803c08001cf147db0802a081d30500119481529732580114157310017808047fb0005a081100800d790da540804208009e300a34c81ce0c526000d03bbb00001402f858000c080386f0026c080400818b350000c0801287bebc00560851bc30000b0808802a5a00030cb940000080813fbd001630818005af1001201834f000be0846ea9000114800c0805b2b0007d48042080003d08000e505e219006203fde4016030be5c004a080020b08002b3009c8100760801aff0d05e48156080074f008bf88062d030ac00300e9494003408002510f086480260712f003ae0802d71002564803408087f7011d9c801e08004b10095d0800808008f53b3b0080a04599c000ce08016690d1fe480ca080e449006bd0815820000072728a0c00a08008ef00f1148072,
  0x7195bc00fe2746a00022080074f0021e4800c16083c004e08001fd00d5788002081a2af0017848058c74c040056d5e188006a29232c00661f969805dc0319500074039cb80004080025900c24080800803379018c40802a05ad4c00420800c5f00c778801e01c6ac00480fc544004808051df00034c804e0803533001270805a080060d0d8e3c806450166c00780800a49018b64805a0800757ad4d50811c6d7c68001e08008db0181048006af00f00034081d7bb0000a8800201aa94004e1fe9e8000a01d1cc002008020fb00848c800a080004308001375e51210006080012575d1f4803202a710000408001151569d880680801e3d0074088016080032b019e24817c270a4c027625e42801ce021e84000670c9a000ea08024bb0136f4803c080024b724a2c82bc09d61400b0092c8c00060800773259570802208030a90049bc803c,
  0x5b068003c080177b1fea5080440804897042cb8801e08beacb00001c800608005170202c0807808088190019d0805a0843487000094800608002b3007d50802a0bc9d19000004802e080683f0004e0802008023c9007c608096081cde90001048016019e480032080276d005aec8006080395b01aa2880ac080012500d200808a0800b89013c5c8200159c9400940bbb54015e165268001e0800a7b010574807c082e82b0000fc81f4080224b03e71c8244080029530bcac80240800a7f081a5c8072080028300d2d88066080364d00509480f00801d71001134804e0b1570004e03618c004a0836c2f000340802e08012d10d913480023ceda000580b2e30000e31a80c0042053930000a01a61c002c0800f4d00889c81320670c0016608017e10070a4807408452830000bc802e0800bdd9fe2508168080003d20d960800208318c500004c807608003ad009330804428a998002a08015c100222480702fc25c006c,
  0x27b7000500803fdd000970803c10000255b73a880040817e45002070802408000d343df88803609785400320815dff0000f880060856840006080008b080013d2c47610022074724005c0819d290000dc806c04b2cc005e08003f1004e9080740802e1f05c4c880b8399c7801c208002a508004e10146ad012208097b1003790804c090ac8000c1e1a40006e08065e3000244807208001850671008024086b267000028803a01dcc400724643a000261439e4018a080001d2d480080a4981c0800ae0816ec500217c82d608008bd03655080061ff5ac000608047710005c88052cb1a2c00560803c8900150880820810c670003548042080b40d0002408014080321d090e788040081e6fd0001088060113ad800800279380024080119b1511b0807c080159b00244881aa080258d1144ec8180056ab4011408b622100009c816e0800fb5023c408050080036d0a9120802eae386402ac05640c0132,
  0x9eb3800800802f51000fb88006a71acc001c0852f3100009c80085fdd7c00280800925464b14817004bcdc000a051000002005924000120baabc1000004809a10b5e8012267ed24021a0573f00032035c3c00120688b8005e197acc017008005510044fc803408002d70585e48014818534002a08000a7839468801c0806a87000b10807e3f0b94016a7d2760001c080152b00166881bc080fff10003f081140d876800f287e1140004080017509de9c800e08594b5000100806009cd400036080949f000364800618f0e800ba080ae9b0011bc800a08001c9080026b04c2c100140802ea5001888805417d85000460800061080013d1492450072031e0000c002b980000e3b1f74001e082040d000128801c08457330001b080208c47d0004e080f0e300010c84ba08002e7071a6082dc08000b31af6b881508ead78005c10de900010,
  0x8002776095d0801208000e503defc801a0ba9b800280e0c8800c8dd04b800fc0800281087be0850408018d1000ef8802861ac2800800817edb001e88801c03fcf00048080187d01e840801e094e240038085915b00018480183203ec00160803373014ce8800e21959c00400b640c00300800f5b07fc74800808000e36a000c80220800647620808806e080635f0029fc8016045ae0005a0800dc915ceac803601df40003208171df0000ac800406d7340060080e23d000e04803610fae8004223046c000c0800e1700a35c80c046f5fc001a050ff800663698a400fa08002ef0bd49882ca0805d1902519482a2080700f00274080160845f0500003c80181be55c01160ec6480034081c24f000150800e18000079d996c80180807b3b007dec82ce08000351e70f88018052ed800740800859259f90802a0b90e4008a080023300ff28800c0800dff003970801c,
  0x81bfb9001ea8800c08af94b000030800609801c001e0800eef0038b8801808005170b18e8801a03b7a40052080002b09dc80816404fe580142080035f03ca8c800c080363503daac808c0992b0b00001c8082d0d700002412d668000c050820009019f6800044989c68004808002b305ffd880a0160c0800180814731000828800e6edbcc000c7dd53c000a08012b30796508086083f9590000ec8208100009702f604829a080055d0aa76081f40807f19000f68801c0802c2300c0c0800802e090002a41274400160806b59007dd080060800419003a5c80140801bef00355c801608007b5004b90802408006230160c8802008000f1026098807808003df0800409004859004e7c048c008408003fb008df48084685684001273e218007008e6c1b000048806e13ac84022c08060d900732c802a2194e0009602e11c0020080433900406c8030080994900058c8012080ba7d0020b08010,
  0x46a6dc0006080099b3c9b28801e08000290800139155f7d00668cdab000080803c3505e60080222ef0740008baa2f40010036d14000e416bf0003c7989b800a8080ae9d0046788070080ae6b0033a881c8080051b72c9488020081ae8d000cf8806c08008ad01d32080280802e97082530810405cea800600618880028090d38006e139e5c026a08268b50003b881240264c000e40801a23006918801a08082f9001084804808001150ba34c80480806d6101102c80240800b8d0b945c802408022ed002a14804e08009850071f8800a082053900171c800603a9680048d6daa800c008038c5020088808408013690018c08122080045d2836f480b41ecf5c009a080586d019c20807a0d370c01b60800a4912fa00805e08001850e3c948092842ae00048080228709097081a4080017f0e3e1882e808161650016e88022036474004809d65c002c081d7a3000a0c80100708b400a2,
  0x9ce0e00060080021d028d208034085e1d5000288800c08097a5000ae08014d19ac8006a7be79c0168080032b005a3c80304765ec00326d0c700022080076d007a3480120800029080006b3f08b901920883fab0000e4813808004a3024ce48030080759d000f8480321ac270004e3b216c001e0807967006478800c08000c7063460803a2c930400501240e40034080c6a1000a5c811039fbec012c080a6510049548058080eb630008dc80e60800955660230828808001e7007b20817401b9c8000a01c5cc003cbcde940030080061701f6bc803e976550003a10c674009602d870002c3f4b380082038d5400920cd870001c0805a95013848803252186c005e0808e7f000fa8801e08008bf006abc80440888ec00b208505e700003080cc5d091801c408044d7004570818a081477900165c829a08016cf1bcac880ae90d77c0002188ff80022,
  0x86256c026646cd800174d6206800c0274648002a080275f012694802808001b100cd448006090d0800500800a633df658805806a8a80084044f7000080800137155500802408003719878788028025fc80042080118d013e0c803208002cf218180808208142b5000294802c08013f90147c48058080046301277480080462440016081627d0006d880960800859013bfc8056081156f003ee080960802a550064ac80460919ad700004887cab28ecc0048092f1400ea01b7300004080fb0f0003a8802aa8ca5c00300c5fdc0030080b4b5000c6c80720800c0710abb0800808000ad040b20800a32ac840096180960000608010f10148448002080068304c270807205d58c001e0809463003670800a0a7fac0060080a111006c0c804a153d18008a08005b3139e2c802e0800773002f88811a0800b932a939c820608013df0133e882625210dc000608006a10278b88014,
  0x1a79c00800800833005f3c80b20800b9b7b2400800c0e2c980026080da8d00109c80462e6d70003e080089fc68dc48028080006108000c103f69d008447abdc00080800cfb0cfc4c8046080b2fd0014a080202e6d200028080d78300081080242f4468001406c92000600a86a000c66134bc07e408000df0112d481220807c730002788012080012571668c801c24c30c0036080311901998080140800bcb6dda28803408000ef040950801a177ab4003608061b5022db0801c35f748001404f0700006b3e1fc00340802807050244809006231c0006082fc090000f08008080136d010dc0804603738c002408007cd028f2c80369fae0000180801f0f0023108080080007f080023303719100040802e6f08cb38805402aea000360802a1300bc1c80ce05d008001608ad25b0000b48050080157d037dd480e80801597016cbc81ac08096d3000b548028080028d00828c809eb775e800a6,
  0x80d247001df080e80824b6b0001e080864b4e1c001c0811a2500024c80140800239012ae480063b83a8000c08171e5001e508016080313904367480a2080213500b0a080300800713509580804e08000e90192e4803208042e300488080542f1b18003c08001393ae0a082da0f669c01d455f0d4000201f600000a1135a400cc01f4ac003e08001990c0968804e4faa5c000a080009d06fa98808c0801a230010d082c20803a63002f7c815c08001f701608c802603518800180800727079bc8803c03b9e0005a0dd4d4004c08038dd048a4480260800e4b2f9e48801824b048000a0800841301a648008076b4c000408004fd2169b4806c0819b8f000f6c803e080538102f48880b40801c45001bb0801e0800cb3018284806c0800f530034f481a26ac8180068081683b000128821c0807c6900085081da16f43c01600801d1b00ea9c806208058d50057b880103465a800240753f00066,
  0x21e4a400220834171000198801e6fa434000e0808b57004220801030780000060688bc00540800445014184801e08018b9004d708006080119b00c3b480c008002650c2a84801205a1e0006e09a36c028e01aeb8000408004630044a080840800b110468488048080363700121880ba3af89c02a808011f50ad3b480060805777002a2880283574c8006c0802c8100051080740efae80070ce524802880800209d25808803e03ebac005e03ec4000082f821000120803daf03d61c801c0f7cd400aa022400002a08094b5006e8c8030080465d00199c80be0800c2501ce90801a080105103be9c802813c92c003c12f9cc006004851c014c080230b10490c81ec15634c001c026664002a3ab348003c12342000740aa398005e19c02c0176356c5000460800d0100548481be16b008008808001510877f88224,
  0x809f05001080820c01b89800b207326c0048289b0c00200800851348904800608000e318a6288016cea6b400440800035080009d5784c500400c48b4004428b28c008807fe0c002a100001f9490088264080ca8d0069c0801e08001330215c48056025d3800180818aa30004a8807e0807439000a2481ce08003ad00f410808e5af6e4008c553474001c285a1400301ecb7c0020080013728558c801e182888004003d6c8001815c9d8007408006531035508076b34a4401520806e33005e60802a1ae9f4004c08006b94ade348074080a9b1000bb48004080bd1700027c815603a27805e4027eb0006008017b9001a50801844de60000408005290062588044080a9850081b0800c02fe48001227cff4002a080103d00a240800a1633740084086d0c100006c80120b178000200801c550e3d4080361ef19c00062b00b80006,
  0x80eadf0002e4800a0800883ad10d880a2080205104aab4802a48b490003008002d705f9d0806021f7b0000e03d544002a081aec1000160800a08004bd2c47bc80120a7358002403efa0001e0800b03235df4803c5473a4001a0801ef70736d8803a08070c300702c8006083daad0001c88066082bd4d0001a48072098e38004a9b34740016080023b080039702bae900200344d8004e48f29c00760801b830d074081aa05f7cc04e8084dd110001f48040080010f03b54480300805c2f000b4c809e0802c87010400806c01e7480016080009d966144802c080abd700ac4c8024176ccc00340ac16400120802185004fb0807249fb3c008036922401a20800359770178803c02a210005c0805093037948800a5ab1fc006215fd60001808006a10593f08088080083318e160803e080ddf5000344802478b71c00de080083f00a5a080580800407360db081fa0802ba500301c805e,
  0x2e390000604ac9c007c5789f4001e27fdb0016e08006c50087e4802c04a6cc000608008bf2113f0803a13eeac00260c98b0006408039cd005118801e06848400120803e11009ca880de0ee8cc00ea01e4680362080302300f80c83220800dc9003330801a08009fd00a7fc808e08001c102b7a0800e577bf400540837c1f00040c801808026c90015dc801e08011a11b7a508028081556f000c60801408001510368d880520800b47009d2c800e08002930571a8804c080262703c7e080600808d79001c2080a808a8ab5000030802c026ca80016080026b08006f100791500380801da50e5ed480122d7f8800182938b800b401c1e0001c080d8ad000168803208004ff11c9fc803001ac9c006408468a30000fc800e08002a5204e808160080052700d44080123617f400bc080095554833c80a80805125039ac4818608002dd1e38c881f80803b2d015a7880ba2b81fc0234080007f19253c8030,
  0x1dc56400063ee3a000120800c0b00d0cc805208009a302a7988006080044f8ddbb48248080018d00b3b480180802a1302e0c4800a09314350000188038080161b13a04880400802b6d087798800c20409000084e47e0003608001d30095fc800a08003710167a080260805cbd006464803a08000e50245a0811c30af1801d20806bef007194858e0a85e800020b1b3c001e0800757033da8801008002e73fc8b8808408005a700ac808068080061f073670800614ffb4001808007cd0037848046086f36b00004880360c3bdc02780803463000514806c893f0c00400800a570059ac80024fa9f0004608127150028748006080344500bdd8800e0ed0dc000608038c504033080c00a6ba6b000010805821e9400210080139300dda082483a03700070115890001a680614008e08001b70296a08026a0dd040324089aea30000d4801008034a50021fc805408000ef08002c50571ed000e7f8e48003c,
  0x83e4dd000040806a082c347000054802604436000580e5470015c082faa900037882e808000830b4c18811401c140002008032750460008066080bab5009ab4800a080012508001fd00d9e100562471fc000408007ed13367480ec81940c000a080015d13cf80801e13740c00cc080132701b0fc808058429c024c08009590cc1e4802e6e4cd8003203a51c003c08002a103f60480300834e9b00007480280855b6700009c805a0801d410009a880dac381ec0208100002bc8c544804a08017f5003e60801c57a6f80002059ef400d816844c014411df5c00b24fc8a800420819d1700009c801e080009d04a5c88006080023302be3c8032059d68001c080a2430007e0802a3af80c001441441c0040174c54000c47825400da3c3b1800540a15299000010804218859c039a080169f0086888264147ab0016808033fd020be0801408070bb0066388006,
  0x81a73700081c808008003b9005c6c829e080404501e43881200801e8f0197e8806608003f500d764800e999d30001e6ade6c003a0a1ee000480cfab0001a3af64c001808240730000ec802202ec3800380805f99003388801c08008f9002c408008071a700058080752500e700804278c14400c8083b89f00047c8088087e01f0000b480aa032cf801421f949403fe08005d50029f8810201f984005a2d199000e408000d302b68880460802a6d0d668c803c2277fc00b6080094f45bc48800604841c00ae0802e9301a030801c08009eb07fb4880180785580012081eb390001ec80f8080150500139c802208000d308397080300801567013e3080240813a81002868801e093024005c08003fd009664802808000e513688480202fcb240118d4253c002614057801a2084ecdd0002dc800e080bcf30018f88010080a18d000288804808006b9011d78806c233fa00050,
  0x80f805000654813e08315cb0003788024080006718f00080563fd1440028080048b023c94803e0825efb0005d880600255b800be1cb53400060f84c000180800527006cf0803808007f7033e6080120844c890000d48034080013900ce64802cdda514006403bc34009c7aca6c006e221c2001902889c00240080114736a74084fa2340a4005e080017b4a7ed0801425c1d800100801ff300172880440695c0002a0803659015494805e08024c5003d50803607babc000802ff6c0018169ce4003008001cf14bb74802a3bce70001208016e101a4ec80962be10000163a9e24000601e618010843e408002c084c09d0001a08004080ee6700376880ba34bf54008cac1a1c002a080061100cc88804821a148054c08076b700077080a60eb4ac0006080028d080031d007f090002024bec000a08010730bfbe08008d3ab30008e,
  0x80289000446405e8002e080bbc9004284802a0407b8013808043b50011e880a208018ad1c0dac80387f268c003424182400120800989013e48803e0801499006e84801299c938013e4a122400ae6a20d0004c0800049080015d140bc901b290acfc007008008ef0268ec80504a2fc40292080004f06efd0801409cab390000088030080062b00890880b8104fb8000e02aa6400dc0800455006a74805608002a1080033b016479014e08000c502a21c81920801237005a78804a0854ccd0000ac800608244d30002a8803a1d8d04002402a9b40086081daeb0006b080060800f250a25b4801e0800f312936f880600811cc500093880222d6ef400262345c8010208019cf0ee5ac8012aab550002498c39800b82b3488007e08005a70071f480604908cc003e106fc0004eb064a400220464a001dc080094d19f4d8814a082be1900049c80f0080025901000482f8,
  0x8039b3005c8083600801a89001c40801e0356a4002801f7f400a80800f590608f48032080175d014f80805808007372d663081340802831071d8880d8170c480028415458000e0801e71192dc4800a0a48380002d1b30c00123519b000e80807aa100ec40806c08020c500244880d264f0bc0042033fc00018d79cd0000c0800f2501c81880305d68280036998d54000c1565dc002408001a5080025704214500180c6e34001808004810a4ea480ce149090009c08000b508001b1016e6901cc08001fd5f4600806201ffb4000c47db8c000a0de7b0003c0b95c800180d7c28001a08fd319000014804e080035900ed6880be080ae9d005a9c800edd260000fadab8240188088cbed00007c8432bc100800040802987002010801e08073030022d4800c08000fb0745ec80500800053080015104d67500125ab2280010080709100bf28800c1cb9c00018,
  0x800f47062608800602fcec001208001a5028378816e0bee99f00000481120947880048091668002a080044f4925c4800c0800fa13a874480540802345006114809c08008410086dc81080801139006e7c801a0c4fd800c4080cf61001680803205b70c009a1cd86800fe08033eb026c54809a08002f588f4588330087a08001808145cf0031f88032b3e4740028080036dd8086480080816ac3000f14800a1961d000080800515080ec08022080061f00ad1c804408035bf04b4c48292063810018608031db0214d480561e8978001208001cd03c7c480c009121c900001c801001d13c0054080169f01a184800e0802275000bf0801e0a71f4005234daf0017637d9cc0030080756b007394807e08012730ce768805e0bbaac024208016cf10a7e8804808be7bf000088802a0800fe90139dc804c0800425007cec800c07c44c00303422f4002a084ed67000120808c04964800e4,
  0x8004fd0901e0810a0811ddd0009d4801686dc60004e82005c01b83d319c020a08008ad00f50080961c393c019e080017b0153f884381d84f8001208775d9000034802a08287c90006d0801c080161b00a8d88012080083338ac0c805a3e706000541a9ef80054080116f0034b0803c1cf8d8001e5978f400020801837001298800a0800a1f0042548054080388f000f9c804e2604c0015c0abb58004a080524300187c8042082ea03000050813004d1f0010208f94c000c02a9fc00380801b5902ca74803a080283d001470800e0271ac00f002fadc02ecb95974017c876af40136133c3800080800ab55837a8803c0800071022190802830d200000635cafc000e030968004208008f500c4fc801c311d6c001208001191ba2d8801808006fb051a98802605ba6c005a4d787800165ee45c000e080125f0a31808114,
  0x6a794000e38d5c800480254c8001c08005c9005df08032080116f401be48052690558007808008a5001a2881dc08010fd4b3d408018295870002e08ececf00003c82de086914b000068801e45e9fc00280800cb513017c801e0e1930000e02cbf4000c0800c11002f448004172d7c005673a438005802278800ae73ade40002b84a08001e0514e401660530d00242080074b008a5c81060812b3b000120803c08007bb00c438801e7b1a7c042632c9a000b408012af00d218802c0829ec70006208048b7f4d0002a196ab4004e4cf720001272bbe4002ac5ded800489d80e8006c08000e9350200804008003d1a0ae808018026850000c080335f01cea880360803cd10005c48060086b72500003c809004e47400565bb1c000120802ccf00731c8018812b7c000c08005ab42005c800a146dc00030,
  0x80187f083d0c809c080f67900030c806c055fd40074d8d60c003a020f10003c58f968005c08062a5000f2080405c18a0003c0811e1b001a8880c8db77c80036089f2690000a4800c5b1dbc004253b790001e06557c010c0202bc003c080007f0800097178a1d0086080041946902881180bf2c80222080457700381c82f408001d3080023b01a64d00ce08071e101838080123220dc0028b38c5c002a08000e5010428803e080267b00145c800619e85000060800bcf8b967c80240800293006694804821790c00120802cef00089880181d2d480058080c27d000978807e0801b9d00200482dc11b23c004a085bff3000100803c080296f0251788006a7b8040016080014b8c90d0801e07a25c0002774e900072100002b15f6c480340800aa9029cac808c080035501627480dc08506ab0000b480c2dc4cb00046080207d003fe4816208063f5018c60834a0802b4f086ca4801c,
  0x80279d02d180803c08066e30153788024037d40004e0469d400480802753003f54810804529402780800bfb02eedc8372085fd5f000070801e2f48d4002a0d6ee00004042708000c0801da50384008002080094d001c94800c3bf7ec00284c4f3400181b7854002409c4a8900000c807e080078b018ba0805a08000e902ad14802c09c9ac01d408212db00126480ca338d180006080095fd805f480d201a1a80032080150b001d2480280811ccb000384805a01a040007a08018850012f481f20840f450002f88094618e40005a0801c2d0118bc805004c4e4008e08006fb0121b0800c06d668004e0800ae50cb28c8014ab177400340800a3946ef0c80c6080000d080005926c281000c510c78007e0801b550edb64805c080017f64722480ac0a94c4003008002e3007f44803c08096c1000474831408001c1226444803c0800d1300576480420800ed55bd32081480f0f90002a,
  0x4244c0040094f38300000c8048080b1a900099c803c34fd64005a0800cb32d7080801208001af010b0c80740829daf0005bc804e0809a7500729880100898fa5000018818c455ee004a0082332100026082aa0bf3c4004811229c004e08008dd00672080080802ff905b8d0801e08011a137c37c80220804e17005c70801402d1e8000cc272f0002408008a5015158803c14fa50005231da0c002a080422f0139688038031ad8002a5878e4005a611960008808003e5048ed0800c03e32800a806d84800ec080009508000b32be9b1401004cef0002a0caee4018e080015b08001cf00b901054008080bd006980809c01a8d800460802dc5000564807a08000b34a22c880240c598000160802f410024cc800c080501d00069c803c080312d00746480780800fd1156804805001e8a400660800c9d3b33a88012080052912cfa4801e5dbb8800580807e47000ac88030036fa8003c,
  0x80094f01ec8c810c21a6ec013408003a90042d48052080023308004bd00a93900a208000e501a6ac80140832c8100005c802a0804855002368801e04981c001208016b5001948800608027d1035f8c805e701eb000ba33849c014c08003732ce19c814e080029303f07881bc815670000e08013d509799c803c080955d002e9480ee0822b9d000f00812208000ef0893b480b46c037c008e110388019a08001b719c574802806726c008008002a191b784803003d4bc00720802bcd0120b0801609d8d8300000c8012080073720262080260803e23003f5c802a5ab480004cad04d8003c1de59000543168d802c4082939f0003c0805a080107b0617c4811c0815f9b00211c8022080108500993080680800f4f20a8c082140802a6d03043882d608082f100065480500a5974001c080018d15236480020c91d0000c082afb3000d18806a07a9ac000e0b3488002405f0c0002a5e013c0018,
  0x80a4ef00076c80704ff194001402705c0024b29e8c0016080b2810008e88032080f79d000104814e08010f3001b78805008008e124b72881e608066c5002224805806975c0032080028700ce48802e0ff72c0032258808000408018550094e0803c1a9ad8002070e74800e40804717000ee080f0505c400070ae47a0013e049ca402cc08046b10167148148080085f03a014802a0801f391718e8804a080bedb000394802208002f507e7b08002080132700af848076896220007e0805003003f9c80020801d210425e080120a3fc40046324ff0004208045f500801c804e080016701ecf082dc0800c3101d838805a11409c0038100004745cbe480b4370fb4003a0ff5880002191374003008001af00bef4803c08231d30001dc808408000e30c6a848034080baa1000edc805c0912eb3000034801e01aed8007e4376b400fc0b9a9400704c6d340134,
  0x88e60d000118814e02b5e404282cf23c00280fd26c000e03b050004e080703300e54c80d09d75a401741a29bc000e08002393b161080100856b0000276b7b40012090319f000028805a08024d901efdc806cbdad84000a05416800aa088e92d000124805a080a8d70009e08022081039100060c801e080008311d2a0805008006bb08b3c0802e080044f1016648042080028165b560819a08003e5073f8483c60804453004060808e08017951b4a94801417e04c020a066d18003a4b3a2c002608001e701772880f4054ae0007e0802f7d025b0c80120801b6b044b8080900802db3001ce08048087f33d00003080a808000e3010080801a01cb7c0096d008a0004239980c004c16fbfc000208005a7057100801c382728004404cdc000a2080020b05800c800a02410800540802f4b0027c08072080403105a9848180080b31100084c81b6080041908004c100483102c6,
  0x34be80012bf4ebc000a92a3c000a402ba38000c1f58e000241466f800cc080007f080010f9914010012080011b67092480420832a770000588016080beb100120c8012080075500f0a88096021c6c0018898a94005a0285a8008a08007276b9bbc80bc5a86cc002e080ea6d0005108026080a7b10001b480a2049b80001818e95000060801ff300307c806407ff74006e316ae00046841bb4047a080000b25aee0826403d39800740801567004210800604f67c000a080062f00bf70800e080b08d000a0c801e080049d080a6880361bda6c0016080068306d3208050ca1440000a4396ec0038046a8c001c082fa9d0007ec8104080f84700023c800a08260cb0004f880143a3940000602b0e40006036cb8003c08002f500cfd0803c0f0c08001e08029a1006ff480cc0beebc000611852800760293f40002,
  0x8277cd00011c800614aef0003408047b10294788008080006b08002f915cdd900360887bc00163d42200042315bdc003608001918cff1080060800a6711efa4803208026cb0c5f80803a08002a10306e48054199c5c0008080037199ed8c800408090250017f4803005469c00380800cf7005a94812408003c77826ac814a0822db30005a0800e080aced000fd4814a0803d7b00791084ec0801297023e28818c21250000840e88580010081ea01000c4880186bf89800300805e13001ba88054189ae00006024234001225e030009808a5c0003c080013308005cf019bb9001632b674003808c3d8500005c8022b0fbc8000c08000a308001f304b331006e020bcc00104130ac025808000670a599c802a086e47300015080200802947009310801c04b9a8003e252cac004c0800047080009711eb6d002008001f3089c6c817408129e50000c48028080144d0020f4835a71deb8029c01b3a000b4,
  0x902b800180330d8005408e46590000308054080021d03dae880f20800d697a783c81c2084feaf00004080460801a4d0089dc8072085bf00038080003b74a6a080060803b5301c124805a08002e30348a08040080041925bf60802c050ea8054c3774d0002e03c99c003c1e5d8400d40802975017b1c8058080268300065480c008004cf00794480265614b8000a0808e730008ac80a2080078d01a0a0803c08037c9015078824c082012b000c3080200d0630001201d114001647b2c00060080d27900060080146fe24800340801025053f70802a56e98c0014081ca470002d4800c080812f00025480040800e27000fe4802026a7dc001e08414800580b389800c0080417b0460c8837a1c2884000a056d6000080800fad0092f0803c0800f7f002488800c2e8380015c15aa08030608343bd0001348076080006b07995080cc037698007e08001b7025a1c8020,
  0x80683f000b30805a5b4b840010d519bc001e05cc4000b00803079017f60803a08151550000e4803003753c03d469eb6400780800dbd1be4dc82ac0801b65004e44818a0800d3d00ad8880381280f80004080f67f0004508002b0692c004e080008b901fd080400825f45000b10802640840400580800445357984800c186e4c003e08073e7002f20808223f97c002a080092f915b5880540809a0f00cf608038081824d0027d080e202e11c000836e1f400540800f1700412c8276068e28006c4db570007c0802231003348800808047a500468880100de04800c2080718700046c80be0801d7d0a7658800608087770092c4800e16112000760801b9107173c83b00ae454010e0379a8002208511f100006c8042080139301c9b0800e08bf84001008025cd042a44804e025428004408035a100109080b808018130bc460801a06412c006408002771663a4801e,
  0x43f080012080028d19dcc4801a08002c50170b0801008115f9000a5080c0080a8370005108296148dbc03840800e09002efc80cc08076db0001e4805a01da5000702000005d02570802c0832def000238802803bbf8003c08008dd01887080062739cc003e08009c71db35880163cc32400083c9c44008e02b290004e080535d00273c809608011633f35588066036d5c002c0ae94c00520800a6f7bdc2080ea0800cc704c164801a0312b80016081177f0000cc8038239d7c000608006a3963a10801c08004fd0600a8806c0547e001800b7ba0063c053a48006808003e515eaf88028099846d000018801e08000ef01ef9c801408008290122a48076080051747ee4880142fe1f0000c0220e8000628e13c004e0801c4b11e510800a080ddbf00069c8072080badd005568803c08000710800301035e210008085c1f1000050801208020690084ac8036082d2ef00034080662ba3bc0012,
  0x800871001b3081d016859000ee09d998100000c80aa032fc0002e080348100068480429c1920003c756d3800540801aa7004a408192084702d000474831a01ac68007e3c178400660800905015fa0818c0b6ee8001008010f1005a48800e08028df015094802e08009e3c5e8908018692ac00024207c78000608064c1007ddc80140800b8900e09c801e0800623061fa88004731a00012c080db3b00019880a408725c5000020817808001b7aa17508120080215b0023d080ec08044bf003488800a4866fc003808089d1001bec80580804511001d0480d208000b508aa808044080307d013c1880ee08000a3080044303b9dd004a08016d3006908803a0c806404e6684a38000e0801d21001084803c0801ef70024ac80068523f8000408008410a632080020801fbb001fcc80120631a800460804ec10005ac80541583f40032080fa25002060800c0d4708001201f3cc00c008040250011ec802e,
  0x800f4d001dfc82e0083d01900003c803008002ab007ac480240385d400260961d8002a083744d0007cc801007dab4000c033174001a029938004808003d103bee8805408553ab0001f0802e020e2c0014080248503afac804608000f108001c90d3e010054107bc8002c080004308000e90e93010046081607300063c805408001cd03f984802603cc80003c08035170007a8843808004e100a4d88040ab36a800060313bc00200313ac002a0800b7b001858800410c2300084080139f008c28802628a89c00060801369010f70800a045bf40068a2b014000a029868000c080c49d006900800c19fd88000209158cb00001c804c081230d00012c8018d828740012080305b000fd880260800fd300337c80de080acbd0005b0819206ac4c000402802c003c080001f0e40cc800ecb8eb000760823eeb000f3c801e08001bb008b38802a082d205000114800608020510c13f8800c,
  0x8005270805b080e0080183b017ff08028080dc31000e4081be080130702adf480e40cbc1b50000048246080044320137081262ed284018c0802bcd001c4c80c404fb3c0014080d1810037dc8016061110001a0634240016599bb0005413b3d800b008339470001b88028036b2800320466cc001c08010bb02d6b480067ff1d00012306fe400bc080006d044444801232e0300016c8b28400a439dad400760d20900410081370500053080340803ebf04efa881440800b23066de0802a0da4e401bc08005cb0fa5fc809e08006fb850b98800c080011905e28080f6080057703f1c48084080095f00766c805208010a50478f8803203862c000608013d901506880122395f4001808002c516e13c801c08053db02d21c80080db0f400221eca680006080142104f2fc801a080db67001e6880280809df10032b880549f7b60000c080016f1b1728818e07a3fc02b8,
  0x8018ad003ac4803a02524801e20802af1000eb4800a081ceb50002a081d408009ef0c08588258080fc790002e8833c08002a14aec5080200800277080074b00ba1100480d0b40003674f90c005a08000971284e080dc09a4269000018800610000ef0830dc80083313fc005808054a900e7cc801e3c94200032093de79000014803604bfb000062b6eac0036083ba730001888054084cc37000070800c08021a10854f88048088ddcf000038802e31107c010a082db05000098816885ea4800b43270a00306080024103a39c80400b8c44005a24af2000660808bff00107480c808091401f0038cac009808000e902260c804207c8100018080040f00cc40801c080049300ab188026100004fb55bcc80426279c800103ee518003608023ad02481c8086082f47f0001a0802e0801619017d6c80180800083080045d045e05005a08001e70098a0805a08a5c4002c0803383000734811808003df03a074802a,
  0x180bb8007e080075700e994804808003df09dcec801ed2c990000c0800bdd0a7a1880480800065080035b0af9090056299924002a083012b0000688010085db5d0001088024080004703774080741681b800400d1148001a02425c001c11d60c002a0808a410008e8802c0801349018ac0800403b7a800ea084c7c9000084808a153c900176080c1790009a482b827eb24005208006490822f080660ca464004e08000a31027388048081890100256881b20819a401ec080a7d70034e480fc2f3284001e0800239073c78801619c35c00440f28cc00581fe5640012032220000c0802f57029748801e0800edb03e8148018250d1c0026063350001edbb95c0030080119b00562c80280800527039d8c8012080289f002700802a8ed514004a080018d080039701451900400398e800361017fc003227e6c8006402c40000ba093651300002480b0,
  0x3bbf58004e434974008a0804b49005f78801c080560f0029a080022001ac004608006419161d080305b3b30003c0427f800020800dd504cc0c81f801ab9c005e08000a308002390276a900023febfc058e3c239800100802ccf063f18803e24cebc000c33d804001c25d2bc002a0749e80044080469d0004608028080016f02ad508054c8b5d800062398bc006807e1b4000a081177d0014b88018370db800380802b5500b9f8801c082a8db0000608012084166f00003c80085db55400640800137080013d022c5d00320800305080035b02ac810034081dd3d000e88801808176f50002b8809c080010708001bb04da31003e2c687c00300cf83c000aa4a9c0001408006850abbf88040081a1e30005b881d60800f6b1c7bac80d8080041bcdb69486060f3d30002a06454c0030080052f00aa9c8082051498008406e4900008082da09000760801608019990013a4804e,
  0x268c802a2562ba4006621aac80012449fb4008a08eb03f0000508016080076106e0c480260805243004a38802817b30800200344c8002401e5c0002410ba18003c2328800010080038b0131a0804e0412140054023fc40078084e8ad0000fc803e080259300871080047d4378005408000ef252c00801e0ff78c001a0801e8f008b308016080356f00279c8072080088300e580817606a33400820877347000090806608000c7080010f0d5f0d027009822c02300bbcfd500000482ec08000fb08001af095cad016e030ab0001408262c10000888024093560001c0801bc502b038806201c73c001e17bdf8001c6e8d7000380805b250003808042080016f0800251017ee5002208013bb003438808c08247550003a08082080013d09f06c80b0080ca9f0003d4801e0203000004cf2d480030080e657004d28801a03c0f4006a3f2fd000a4080022308002b30285890060,
  0x1603d400020800337023b4882e0080bde300016881b6c10824003c081e0b300032481860548e8002408000e3080035f08268100620800dc70067dc802a02ca68000608029ab001dec80280801a7b22e084802668a140005a081735f0001e480360927015000020800c26a418002e1b849c002665f7e000ac0e9ef800680c9d2801020b1a9c004850ec34004c0816f9d00021c80660621c003d491b81800100801eef02ddc880420a59e4002495ce140192457de800020801073019c8480fa08179b900105080080800c83013d00817e0657e4006e082e83b0000f880720800083080041b039acd0052080008bb2a16080ae08153e3001f44803808031730029a4800a080299b0189c08068308ed000903b3dd001380622a0007c08000e908000ef0446e9003601fe9c0038050fcc00180203e4000608050fb01e250805808003b900af20821e02b3dc01c6,
  0x1b4fb4007208000df044c388010082952b0000a8802c083904d0001a08060d28ea0003a080472f012b048032509648006c062c50002a08021af000814801c08000ad0a09ec806208037a3034a60807008010f1001e0081bc08099af00a1e8810a08758c00040d01f400265d8c6000c008006c5a3f0a0807208051f500b8f480720800089c0d62880a208003cb035aa484b40802d07003b04800e0800c11006850803408018d1003858800e12b01400660830ed70001408058a35990002a08003131497548018080468d01f38c804e080161900231080140de4e8001e08457d90000f4803069ea4c00940809a550005f48086ab4958000a08043c00c808663fb000034813208003731968d0800c773be8002a04bd6c002802706c00420800851022ef0805c08074b100098880400432a800b008008ad0113c8812a080102b00200480f60801f9d0cc6a881520808f15002b3c8006043ad800d6,
  0x1154a800b8185fe8002a21879c002c0800d2d00c73480061a3620003a080d5350010bc80440800043214544808e0808803002fe8800608f574001808031db04c17c80b07a33bc00060803c5b0084a08096b0667400580237cc001ed74378005a08018850e9f1c803c081d377000d74809e3e67a00108090bc530000108010080003d08000979b8891001807ea8000125ab3640002082aa9d0009f8827c08011fb01ac20801212446c00040804f9101c7348060218304001a08072d70004c080280800a9f00c8d0809608001cd0ff714804abf73d0004c113ce8001208021b300090c80260804c210199d8801c0808c27000270800c4a48b800ae6dacdc00902eb1ec002a0800a6758f098801e080aaab006edc81b00897d59000054845c08005090af3bc803e2e1198000c0801d63002ae0804c080276b002cb880246650400050080394100fa6080c408015833023e8800e,
  0x800d21500f10807e139cd40002080019108003d1008e31400c0804d59001a48801008006fd0ed708801e220ee4005008125a10005a48052029ec8002a0457bc002a080085996ae3080260801087040f3c8076085ab75000078808a08007cf003c5480785c1c54005c08005db11b03480221f2c1800781d2b18001a08002a52cac7c80a218ee9001600ac6b004e2a54a1400ea076a380070080ba79000708805a813954000e027fe8000408001911f2ba080240803ad5005f5880380808153002e18803408022b70a6380803008003c73c2b20804a080e2d900031c805e080149f00129080e61bcd64007208eb58b000020801203dd9c010c38e92c0086080018d4b81088030081a6a10006b880720802d1f002dd48064080078b026ff48060080017f11d5dc817a0817b31001c3882900802359000688827c140000001603318c00120813b110004b0804408032ed01389880de0800ec320c3bc8012,
  0x32a494001801d48c0004080249b002c1c800c0869a670000fc800608018b900c738803008011f5009d38802402d99005780804e37000e80800a0392940044a22264004808002f506823c807208000fbd23fd081b0080006108006d9050ff10012082fc9f0000ac802e08000df051e108008195e8000c628ef4c0022037c50008a0802b6d076b6c802408008152ae274809208004496328f0800a080114500552c805408003c7021b648038c8615c00042d3cfc004202116800540801b3718267080381949e00006264e54002a0a5e00004c2672e8000208054df00049c801c080694f00081c80b405010c0042080024b054fc080f8080187f001670801c08023dd121218803006928800a2080076d018f9c8252080028705367080a496d448001ec6096400040800445016d9480321f26200028059df0000806ab80001e14959c005e0800f472831b8806c,
  0x801c4b007e9881360d2aa40080080033b07510c8436080096b011b80801808670d300003080380877c5100002080161cdc3400540802ff500081c801a2aa238004e08ad98900002c802e08587bf0002a0809e191dbc00f6080080501fe38800608024d9001aec801e0233900028089d5f500006080a450bd78003404af1000080800cf7006a608010080085d0485408090080335f003120803e08003cb69c47c80be1ff8d8002a4d6fc4002609a6780004080d32b0001808024279d6800de08017f306c99c802a07921800562281fc00160802a6d0041d080309a137001ca3dcf64049e05672000b2020d6c00d476267c000a0800065227400800c09e8f8008c7da770002a080269f000fbc804c080205f000d5c801e080003b080007f03fa990030039168003cbc8410007a21d52c00be080107b3cd7a0804a08002b301cc6c80d6554d600056,
  0x80eaf8000c08067e50083b080e40800a97417f5880221516bc004e081b38300058880020809deb00d34c800a08000e901b63080500801aad00247080460800e8f4b90e48014080188500474480600809133001c3481ecbc7f34000a08020330028b08114109ba80024080fb2d005d60817a0492240084081b9dd0002348032ac72c000060800d8500a3fc80041ac7840044abfb140028149a0c0026080008908000d33301590076080135d00741c853408002570077c480262f03a8003414a00000089033d0001e08940eb000074804077c334005c082d55100087481b40b8c2c002608017330083c8804802ded8009608008f93def8c819c0800c7700204c802610ac980072082570900041c801e08ed1a30000688030080083f020d888016384ef400180807a110091d4801a034bb8002e0802e79001734805a08638c300016880500e2ce800040801fa50b72408018080fbe3005070811c,
  0x802089103cf8800603396c00ce0800871b8d9e0800464c068004a08002f955868c8070064794000e03c6e800120d99dc001c04fc2c00aa0800b1b1718f8803605c69c0004080b303005cdc800c086342d00003c8020d3ca440012080249b05a118802833f1f800980824f2b00006880b4080002911464082bebd9694010808065390080bc81d208003ad218b5080440829eed0001d88142024ad4009c08002ef040efc803018645c00c008017cb008a8480900800a579d1ed4806ca6db44024265ce30001214702c002204a0e80066082035700054c800e2032a00024453b78001c10c1a00014080f035000158801c08001e75175c080080221b0007c0b536800204fba5800f43a57b0032002bc70016c080285d00295881980d55e8018608075e50032dc80180801273019c8c801808004cf0077ac8020080020b008a34805a,
  0x5299dc0048080005920ff24812c0320fc00120804d9500131082fa08045f5003b148294080708700389c8016080fe8f000138801e08047fb002a548012084fce100004880d808011451c36c880ce3c3f7400040b2d1c00540f3504003c026004003c080079d11757c800608024d90a0ef08024080004f0dc098801e08001d307011c80244fceb4001208008bf00306080600800c830098a0803608084050169ec802a080023b8039a08050316a000040080015b00c48080380800049080059909fb5100c002f630000c084566b000088803637b10c00041d1e040020080012504be54809a25ac70002abbf4f4004408025070077b4800a105960002a01e4ec000e4515b0002e0462e4001832d0b400142c707400304421140076055d7001da19c25401e6080b32700087081b208077a7006574821c083567d0000bc811808000594795bc8072872400003c,
  0x8004eb6a1c88803c08000c70f1950804808020510345c0802608004fdb644b4806601e248000a0800b65076014806010aa6c020c0d34fc024c080038f26cb0480544606fc0088dd679c00e62c38a0010808007bb00c7d080be73ce24005408463c9000174805c0800b3f1fdf24803a080623b0192c0800c020508002608a0b1700001c805e452a60004e08001cf00d2b48036401148002408005d56dbff0802608006790084dc80960a2c8e90000088088080045570b34880063dec6c013403308c0516080006506489880a07762080020178048002808003b90059b8800608004ff00ab0c80a208002830fe268800e08001df014bdc82040806a3d00512c807808020ff0098bc800c08320b7000184801e080081500b9e080460800c9101008c80b408017c90037ec8048025944001e1338600006080006108001bb0285b50048080060d00ebec8002080164f00cdc0800408059210132d8802a1c8c840014,
  0x4ba6d000e4081a953000088800a0aaafc0074d3df8402320800f0b0048a8838c08029bf00701080b4080038b04b3f8804008eadf900001880a80801b83008fe8800238e19c00280800713c28914801e6635e80044304d00005e097d62f00000c804e054888002a08000e3301e24801a0800029901460803a080076176503c801a68d3e8008a080a4c30011ec80300800259006374803608087f700cdd880180800337006668800408003e5013da080441b2c68003a0800bfb00ab9c800e08001df01db58803a080017b01287c804a090ac0003cc8e058012608d2d09000044804009d71c002a074aa800ce08015c100f244831e0803b9f00a4f084000806fcd000f90800808000a308001990193c100480a829000060800d010013dc801884d264001017de7c000c090114001e080061f0acf80801e080018505337c80b436bab400540800883005394807408078d9003cdc80520272880030,
  0x8015c1004a7080e608003e502c71c8082080101f022140812008002f57edb00847c08005cf07a0d880d692e56c0030030a5c0012024318002008093b3000e3880180243c8002e0260ac000e080137b008b90802e080051b100824801408039e501c4e480ea14bd18014a080127916762c8090080b2690061b4801008000c70800119017ae50036080c1cd0015d8800e0801ce102488c80ca08018b30700c882060597c400640b58cc008404f05c00240ba324000c080020b01dd9c8080657e44000c0800115043b4c8088080251301403481040647b403d608032ed00c210810808012bf098e80806c080154130f2e8802449c860006e0801a210702348036054188000a7d8fbc0006080326b00247880380800d1f02cc988072118a5400a2081f7cb000e608016db7044007a0fdb4000240917a80084021d700100ab4cb00066089d80b00003c8032043e400018,
  0x80d397003320802208088f300351c809c302f34006e08023d5085588802862f0b800a454f43000060e788400e2080006b089fa08038032ff000d60e5c44000e15a8f8009c2bb2b000f40b1d3801aa0803e1d000774813e08000c5043638816e080014b00ae8480ea078888018608029050019a480080800de50059748046082277b0005a0800e03dc1c001e067b080006d04fe4005a346598005a158ccc001806a274006007f814002a08a705f0000d0810c0800e174e847880e6080094380a37c80be080134f1428f080a40fa8f8006402d4200176080063d003a4c8060080055706793c808a080065300a76080640800fbb101e388030080106902fd78806eb6f0e4009a080037702c0e880740db88000160802141094b3c802aa1850000a4d81b3800ca11196c00480f0804000281e45000540801c27007bb8816c,
  0x804be500f3f48010085334100029480a20800cc7004c9881560803ee100c4d4801a0801a1702163880cc0a4da000a811d5b001aa080314500cc7c805e01b180009608007f70fc024800808028bd0035fc809a080092303bbb080120810fa3000ccc800c080127d1024a4809208047bf0005f083fa080017506978c80380800da302776c8150081add70002bc807008101bf00039c801e0801b6b111210806c080082718b118803c08018fd002940804a0801e2b0015dc8112081d6470000a8813a07f07c005208a058300003080502676d0001e1ffc3c000a2c32800008081390d000170800608005293d605480105473d400aa0806db7000650803c0800aa90018f880220800d2d6c6a5c802c081c07900055c805808000b589349c81ec58b39c003e187e68007c3978600146080093503116c8288083a19900005c80160804e9101f69880ec0ccc40000aa9b5dc00860800b1b0237e080580604b000a84c1ee00080,
  0x30e20012a0892d4013208040db04db08809003ffa80026381904007208009a907b8d880181aa3b8002a043cc4004e812d5802940800fa32f519082ac05f288007628adfc000e135a7000462f883c001208027b901ae80805002eca0001643eb7c00b0081454300067c8016080552b000858802408002dd00a02080380803c71007070805a31e04400460803dc9038d3080380803607000640800c0813eef00257880100800a570070c88036080103d00e3ac80d402decc02f808000a302ab4c81700fd24400700802719000a2c81be08019a30010b8831608529ff00003c80084e1214001608000e508e620800e095a2c000695daa8008a087182b000094800604fc88007c08000710800517032b2100480803dbb0586b080a208000bf78696c806614d6000038080028d12c5f0805802e3e0003e21f82c002a08115d9004a3080100326d0001a,
  0x8019c700122480d2085d33500013880e60811da70001c481380b0dec003003e01400062d30e000940800dfd010ff8808a02f5bc015e0e4ae8027608204a10000dc803061a374002808000130800151122545007e080002f0ab8708006080f2bf004ac4803608001bb02c838807e081643900030c802c08b0dc0268080101f3c06cc802608003010178a8802e084403f00008480300800db700156c8032080b6e3001fe88016080a52b000984801a086ace1000028808e080758b000a2c8074080b31100034c80162589d800a80858a330001088054226740003e0800493003bcc82080f827400080802c0f0005cc81a2080004709222082b40b5e3800341000500054162d38000c01d5b00012c3e8a4000e084e73d0000d080580801eef00636080680801e07003910801208005fb394b5c803a08c36fd000078804e2f7ce40078091434003e080013343cb50803c0559d8005e0800b8d25d31c806e,
  0x22be40014080d567001fb4802a0b015801740879d590001008264080260f0073d880580802ff50614288026080236b000f14803401bec4004808736850000248018081ba0f001014800c0805045007404800801b8bc00826780a8002c7a2450016e08029110c62e484ce03baf80078080064900249880044364a00084080048b230cb88008080063d1d51d8803a11801400140e5aec00168178c000ba08002d70103d4802a080363b000618802021525800300f2eb800760800971024cb4812e08002f5a4c630806608c49c100005c803a0800a1fb91270803008058a9003450808467a2c8003c08015b5003750809008068990047d08012080062f09677481d4627f3c0020080860f000e3c800a0803577000f30806e084884000a0818bd5000540807e2bef240038083094100032c821a0801a03005760800c082db2d0003d880060835cd500012c802008001f7010f24801e064600006a,
  0x8f998003408187570003f0812808005f311792080284b159000f8061060001e08096e5000184801e08308b1000a488036080082704cdfc800c09fbe4014408038210008b4802a0801813009ad8803c080103f3610f0804e07c874000a080003b0d09e0800e0a8a4c02dc0805281000a7c83960c29e0002408019310016b880280fcc480048154cf8001e0691a4001256fd78003608012972a0414803cd3c4ac004e056bf80108080067f002e08810e2779d400360804e79000540815e08000a7046e8c80281715ac00202db4dc003a0822a1b000180802c3771580012080175d00f53c801c527b5c00020800e7500197880ae08e390500002c80421b1e0800124d25dc001e0805f3b00c29880040867adb00018080120812c490001a4819a1f2ea8013008349cf0000a8822e080032906daac817408d99c00325ef4600030524e40002e,
  0x704e2c001e0800d8d005a9080202daa50001608353dd0001d4808a0800a21021cf080fc146b38003008006850a7aa88044086e30002a08f50c011808002bd0084e480480c897c0614935a2c000601c23800c60800b9302e1cc8016080032b1d0070800e08023c9076e3480062d61b80046080121f06ddf48074080279501327c805e3ecf28003814b5b800fa9a27d400e4080014b028d4c802c4806940012b2bfb000160237fc009c0802b13002f34807403be94008a3fc97000a20469540108082daf90008cc804040659c013408038d700062c800a080010f19a28080e0081ac0b0001c080b8036b1003900839f430002d0803281e084001c55a094001a105fa0004e36548c0052080384100a4a0806c131cb8001ad1afbc00163a50480030951a680006056e2c00fe044d800054,
  0x8d9d84005e080d0ab0002888006080ecd70013ec800c080971500018c800808046b101fb94800c13dd34001c21e90400120801c9901d85083b0057af000ac0411a8029a0485940050080139100355c802819b39c00080c4b2bf00000480484b0c44000c6094cc000c082bd3f0006bc80720885b370000208078080025908003df01c0d1004c4cda18005a0802b3d0013bc80141faf440004080220300098480600805705018174801251b91000262ce1ec0048031f6c00121c3130000a496fec0062029d2800340801223001950800eb5ddf403be09dba802f008012cd00407881620800d3f1702048048080071305d994800a080078b09ebb080b6080020b0c2f448042080155f001780804c082188001a082955b00008c80344caa6c0050b5d7ac010e1e1c1000120800a97034bd480760800fb50eaa80800c127398001e0b59140030,
  0x80759d001c2c8012149868003008aa281000078800c08001150795308042097fe0100000c805c6e0bcc004e0805cdd001358800ca32fa00064409f9800209770f800b20327e4001408000e94d78e48016a763a0002008063410015208118265e900024d10cb8001408003f5003e80818608007ed00215c8412d81230001a0800a312f02f480403265bc00065c36d0000c08caa590000788032081129900049c805810b90c00060c9e88000e0802089001984805e0805435007c8080ec07941802be080050900a5dc819e082b20100043080184fcb40001808013ff003650803a22dbd4001e080194908f160808a04098c002c11987c003c070394003c01afb4001c05256c007208085a9003af8807e07cbb4002c0803ebf00083c801e545a9800285915b8002c70a650014e080396b0069e481e20800ae708cd50807e,
  0x80003d0484a4800e081171d0005b08046025c14005a081b4a3000390804a02f16400241ee7c400a62b6c68002a30510c000c08006ad047cc4801408014b700181c8046080041b00a0988014c00be000600262a0003008013af29f6c080de08087a100060481863ad7e8052c0923a001820390bc000402141400064f06c8002a0802add00bed480800801ecb01660c803a08012790708c080360814c6300027c803208002871d98f080ee08000e50210fc805c08000f10121f480ac050acc00087957f400240807a4b002bb48022142518003208002c5007d6c804c0801db701047c8032080184d00a0b8801602ea7c002c201bbc003a080063d75c7b0822269eea401581a8454042a0817c75000498802c01bc50002e45965400200801777006554801608000c743daa8801a08773cf00007480f6080074b646b88819e025b6400061f8bc0000a,
  0x821547000420813808058df0035708068080289f062560806008001c900b4a08046080012504e4448014393334000c2beba4000a0812bad0000c08056bd8284003605fb28004c08e9b93000030807e0803b2d000eac82183b491c019e01ba180252080ef93003164800463986400260800c25003a70803008012d101273080100803e0f005a90801e13c29c0008080edfb0017a48006080cdc100024880a6175eb40042484f68004804ad1800084742f8003c0815197000910804807b32000f60805597004f1c8004344f94004e08021730ad6108014080060d0027388016464094021c080005302b614804e08013f300c91880a825972800422348c400360277f8035405424002420830a5d0001fc81600d0b2400542105c4001a0b1260000c01e1e8001e08066c00243c3e0c001e08016cf0299d8807e352f940010,
  0xa6e4d0007e039fbc00043f3624004403f44c003a860b50000e0800b2997a7a4803c19e4dc00460819939001170805409863a300001880060800ed5194fdc803001cbcc003c080115900a1dc80063747480048080be9f001068808c080017f4587b0800a0800be9028f1481d05127c4001c0909bd700002481a605de980036080092500fe5c805208000c1048828810e0801f9d0d35548138058cec041c1bf464001801c1e40010080026b00ce4c806c08003fd782ab4801208000e93bf538800207ac140012170930002223d5f4001eabed90008c2a14180006080010108004cf0149ed005a080024b875758806c02b7600004c2dac8002009f3b80046b117040032dbdec80006080048b00c634809a080010701c9c8809608009d901c4c4804a0800de701d638804c21e130009c06169800f201e5cc011e087c609000048812c,
  0x44d88001007b52800240803215078870806e0800293aa9894801c41268c00503de64c010e2cc3c000d863faf001a81c07400068557230007803658001143c8528014e0800c6d0123b48006080064720c550813a7fe1fc0048080038b22c5ec81a813a03401941d7d3c000c080149f000b4480108860bc00080824de100011c801004c47c003c04babc004e189528001e01e5c400300803571000654803e128f600012080268f00132480041dfb44006203b750001c0817cb700142880544dd99000b003c55000480800a7f03f9a0842c182d38019e02492c01800813b490025ac808404a86c0076080031300acc8804208153d1000174805a0801db30b976080aea4ddec001831686c000c2de3f4004207ef18001263564c005c08017a5000f1480220800c0b001cc88014,
  0x2b934004c93b67c04be0800445019018800aab8c34005a0828f630001b0801a080078d765e3c805a3e3198000408f4cdf00006082760869b23000084803e30bfa8007c0801357000fc0808c08075bb0175d8802e08002391c332c8014082536700038c804e08257b90002188010152fb80006080b69f00107480c8080571f00209c8024080018d07cf4c80a002fc4c0032106ee0001816c73000ae09090400543b3564007e08015c1000b508004080001d0800233235e190050080035b08ab98803a2a4dc40072080052f08005db002f110242a8e414018404c0a401d00314e402e01d999401b60857e71000198800c02c4c0000c0804bd9005328800208207fd0000c480060804e8b0002f8800408063eb0021f0800e080634f0014bc8072074170001c080ff2f002328802008008f9129ae8802e080741b00051c80cc02a1a400020a99a0003a0293ac00068ef0200014,
  0x959e000660800a7f132cac80660369380042a74c64000408ed9402ea1f206800c481846000380800065080032b1669d10022080978700042c80360801d4b000c00800c0800119080092300f8e900080e0ae8002e03c5ac000e080050356bea080720804efb000d7c801e08103db001e40802803d8f00032a07dc4001006a674005a080043f05605880780800e5d0b31488020036da8011a081719d00013c81ba035d60022a642cac00f406f26401b8b93a140042080025f009530804208012fd12151c800a08ed69b000048803298bb7c0022027ed0006e129304001058e93c004a0800257144be0800a72660c0066080011b080017f0d5c01004801ff50001408083a70002488028221e9800605709a80036080085f03b72480de080004308fc108042080173302bb24802a860dd8000c0800e592c27a080440800a810e3ee88012083b7bf00035c8084,
  0x8043eb00052c800408005a7005b8c804a0800dff1ab5a080161ee2bc000e0d2c280006874d3c002427338c00d23b4b6000c60318a401d80801f9700099c81d0080b3a500019480300800161080060701b935024c6909ec00220cef880068081ade3000cb882500800aed07ed388120080033d068388803643c35c001a037e680046084068b00015c80381e12a400240810523000974800a08066c5024ea0803e0802bbd0762ac802a0833413000530800a08010bb00507c80360a089000d46bde3801840386a00150036840000608015c1002e2c81340802e3900110c802a08003b302e928805a08008f9026354801207bfa0000675db1c000408013f30809f4803e888bf000702c0850012203c31400289dcf5c003e08024670d33a083061361bc008208001c907a55080f00813d150007b0804808000350ca9e080200800b8d0023608052020e5c000e,
  0x3bff18003408062d500027080c808001b701fc6080a8080d48d0012d0842c2dbba8002808004c7312d38804ad8392c000a080002f660840808c080075706caa880640800511080079f003d2100240806dcf00ba18800cb96a00001208056f300227480a410ef040012189730011408060cd002f1880401648980128081dc9b0001488054366790005808000531453208018080064d0b9fd0802405ef3800b4422ac0000e46a594003c1f4cd400d608015110072008032756cbc0022080013907f098803c0708600008080020b4640b080a0b12f100684080099b41218880380b591df000008800631f45c00280800e35006fcc80020809c11000db8800c0804d2f0012e0804226aa84003008001bb0bdbbc801824e1940064080e1d10005c4806008008230023c481e09e682c00360ba078002a09fdfcb00000c804a49a830000608007c3013fcc804c1ff6440068,
  0x80986f0004a880120802867001bf48124073d940042083ad8d000078804e0800bb700fc24801e08000c108000ef066f6100d808012470019b0807e0800b230096b4806e36deb800dc081715f001c2080261211bc06820802b330056d080086a9900000608035a10216048036080098f00bfd88006024cf400183aec5c006a0800977018978803808004bd4030888004953700004a07fc7c001608036cd01c2c0802c05ebb8002e024f3c001a0800101437b2880120f7f9c002a02f260002a080e7670040ac801c0807af900198c80304b4e6c001408022bd0331f480465e23c00014598a68002e8128d4006e080b41300106080040bf4480038692b2800180358480028080135d002658804208b974011c0505f4006608005291bc560827408023b1000768801e078bac004a0805675002818800608006c5014f44803409200400e41973ac004a,
  0x800dc900fe88801e08022750a1cac800e080b4c10001d08076080351d01fd7c802a090a50004a126bd4000420cea4007a080055d002de0802e08010a500b784828817403c003ed0fe0800542c7dd0001c086e0930001388050059b1800fc08412f10000808294082a3b5000428801c0800709db1860805a0800869014cc480080800b51005c6c801e0800c0706d0608064080025f37c5a8802a08222bf00027c80625503c0000c0800139060d78800a08216400247742ac005c08002d7117b148022b7801000a807ba80013e08017d5012ad4802001ff9c002809626290000248060084c567000174800c08008cb0036248098081c1b30003ec8346320820016808009ef026d9082660aae1c001ec5af880012108b440006056048002a080178d09ce14808e08deb9f000018805605c0cc0024023b0c00ba0808c1d000500804e922324007053c334000e,
  0x82cac50000bc806405a024008c08003770bc21c800a02e7d000120800a7b0101948186080007f0529e081700804511000800854c08012d10064d8805a080b6b1003c0480783d607c00180b356c006a08007cd96594080420805a13001554800c0870e65000024805a0253b00006028d04007a08013df00c49080220800a3d02e2b4807408065b900067c80a20fe200002a080085f00333480240800be143513480400800f67011e5c805a4002f00116027f8c003a9ae570000808000b30a5580802e0800241050cc48054080009d03ff248020b74b5c0028080abb9002454805c14c984001c0e34cc0084080538f02a41480f80804d8100f8d4823201ff20015208000df21ddec805eab2dc003da080003b06980c80cc037e5c00300864639000164804c0831a390001ec8032585a280028056358009608000e3032634800c080b3770004748152080067f22ebe08070bc7780003c,
  0x670a4c02f6080022d1eb10880281dd378001808003132017f8803008033eb000588801a185b24001808002a102801c803c08011d70453a4805805175c000e0805b1f00b800804203695c005808017f500129c802408dd5c0204080480b0023648014080289f0025e4807c08000b5047634801a08001bb0989688012cfc7ac00523179a000543b4d0800c221c13c00480800abd00b7348046b18f28007a625a2c04ae08000d3080019101885900c03703c8007408b875300002080340800c25003138801201cd1c0038080013702b9fc808ad48c90002e09120c005a122340002c0ea5980066080112d0a937c801e08007db0030a0814a0bfe0c00068ea44000b4079298011a3a195400a00802441003e6480620826ccf000820801c091d4ed00001880600ec6e8001e5012dc001208001eb08e6c88008a08ef800040985500116,
  0x8001a5065eb080240800ceb02605880b608001190217648012022048005404aef005500985b0024203f0d401380801bf700ec5c813805d544001008000b320709c80083442dc0022a4fec8000608004cd142f14802c080249b006d7c800608018070b9db8807c08000e308000e5051331006c3148680048089652900001880380524d80010638a48001e0806d9900339c803620a090004252b984000e0806ebd0005b080042e6f38005a085d5ff00011480240a665c01be0800cbb013090801008002ab01563080b40b0748007208007cf00711c801abc7d70003c08027800b2080817f01742480b00252f4004004d1e4004808005a70067d4802a01f2f000922e198c014208005290052f8802a080025901143c816a08006df00796080be081586900077480ec080016f08003d70374ed000c08282610004b48066078e18005a6e6e9c02ec083867700053480b4,
  0x805df1000370800a04bfb40048c4059c001e0856a5f000030800825e400000c0802a73000ec8801c0800b5101ea5080500dbbf0016c06ffd80042cae504003c08008510916a4806e1d966000643405a8012eac601c011a058a1800106781f8001e080004708003df06d7f5000808005cb14240c801e094be0009a082122700087c80020318b800dc2ddef001f40e7c5805408d9ce800ba080ce47005f4480049be7dc00360800a31003360804212f2c4002c0f90dc003a0800fef19f05080a808013d514da8080025d526400461c5ed000300800c0700213080b60804a8f02e52c803c7dd034001e08000fb0a3bb080b208002c5080061700a9bd00540801ce1004fa48008080094304efac800a0800269033cc080360801ae3028374801808000172eda54802008002bd020d8c80040801e6d01176c804e080448300504080082648500018080ff070041808058,
  0x811225004b04815613032801f2062ca4000c08138230013ac809a031f9800020bd31c0030024adc0022081836d000210806c080010100e8f8803001a2f8003c08001a503ef40805c08181670001b8800a3b982c00fc0800059100006b039da500ba082ceeb0002e880186632b8000635af9c003608004c7b459a0803008009595a9d80816808032290046508036bceac4006e08010210b26a8804e0a82fc0034080071f059b2c80540805273000534805a080014b08bcc8801e080004908000a731442500180800c77032f7c807a08003a9011408819e0803055006254825c025aac00020803a51000430806a06bf1c0014080095f0db394800c027154000a080032b3d3f08801208009a3007314801e08002bd074838805a6037a40012080013d080025101afd1002a0587dc0030ac2324015e03fc20009008001bb1af8c0805a368c14006a2cf9b8034e080890b005ff48044080052f06bdd48012,
  0x30f200005a080018d03b68c800a080055d63922880180823f1b000558803c0800eed005f7080120800b65382c44801a0801597000c38806408108950006f0804208007c970833c803c0607bc001208005c908005db00741100080801a3f005b40800a08151db00155480120ba378008408002570771008002080bdef00a21480760805cf9006090802609c58401ae080404500046880a20c374400360708a8002c0801979007a20800a080083f180e94801a0802a5500563882680b84e8027001d9b800062d38f4000808010c1302b1c802a037528003408036ad00153080260c8e24004e08028c10e04b880221ec12c00f62595a801761239f400520800e57002d48800608247090003fc80844a6964016e080008bb59ff8802c0826de900016080126098d4000c0c99fa9000004800608001b10655e880ac080091d34e900804a01a51c00a61dd8a00018adb1d00038050c800246,
  0x8013670c4300800608008db02201c802e3537a80006ad3e14000814089c002a08047ed018628800403aaa0000e08f0e53000044807042e7e4006c09d0b7f00000c800c10d8bc026408018a70097ec85be08011ab002b508026080b61b0001cc802202a660001810da90005603c6c4000a082ec3f000b10806cadcc880062048db4000c04fbf40006080a7d70045508018080045d005d80804231e904002a0d5688001227691c00065520b8001e0383d4000608068d10068b0803c1c3c4800ee080009d080010714192500020802b9707ffa880ac08003370580808008080ce99002b70800408011e719cbd880301c53d800120836de100012c804e09ef2bf000018801408017b901d9e08046086904003c2fc0f400924f9528044208054a9007dc481d00877c290001b4802a111e80012c03cd4801ec08009050333708082025fa40026,
  0x1bc060005408000c508001a31277e9004408631c70000d0800a0816ef100165c804e0801343005dc0805408006cd0d85e880302b444800243b3f1000320808d9100a42c8028b01444001e08003ada56a80806808000b30b1ef08436080d5310007bc80e608000a301ae78803c08005db0a780080286c903001b206916c005808034ff01293c8164256fe4008e0800db70063d880080e74e8002e481c44001e08003a9064e90807816d760003c0815ce5000138801204f5840002025b8000280800e35004ad0801e080089fb71404801a0802429002bc0805258aae400e60802273051bf0801e1dda64006c325fb400163dd4900674026308001c02ae1000480801795005ca08072080007f01f8fc802c0802af10005bc82800911dc0002080018d060be0804608006fb063da48014080026900f0ac80886eb824003c08004090038f48032081c1bd001180806c0498c80054,
  0x8224bd00010080b809165000120802a55000564806c044dfc001408006fd1ccbac80060802e0704cbe0839c0804b130007e8842619cf6c01da080491903e7e880302e82780034080735700342080440802a5f01cb2880120e6ce4000a08006491195e0801e080052902bdf4801e0800b654937e880320810ab700260c8040080017f030f9c80381aa96400521787d0006c0c3078001236918c001e0800f7f031908801808303910000d8802408000a7024d8080184225b0003e509af4009a0800f53003f60801e0ab384009c5083bc0008080398b00a13c806408029d70299ac825a080011507cea083c0080006d08000831312a10024daecd8005273aea40060095a54700000c8002080038b080041900c53100f008001f70c9a90803608003c7076a9c813208001250139c080220807807003bdc80363797700018767d6000480bd870007e0801d9f015aa4800c08007092b43048026082cd8b0000508028,
  0x985e8b00001c80060f536800602d6298005e08007cd10e7a4806208004631184988172044154061802276400743c07fc0004a449cc00300800aed128ff4801201cc8000662bdd9c00980800eb9008294805a49e950002e572ebc00203672d4003a6ee8c000e002380000127b96340004b98c5c002c08132a1000374801e120ec00040080004fccfb40800608006cdd13124800208001755b49b0805a082752f00017c802825775400b608006c500b8c085020c647403006e9dcc000c0800137688f74800e027cc80018466a78003408070ed00303080d8d20b400098195950003a0843d350003fc802c0801d39026e3c802808054fd00744c8012080047f12f030804408001c1111188800a080317f00585c80120264f0000ea0534c002a48f32000362444e4001e29cc98002a08069830030ac8012,
  0x8000d3bb3e208052080335f00099c821e4b1b40007008011d10532e0831e080077300e9f480c00801fff052b6c80143c992c00a6080004928c8f0809e08055b7000b3c802a0443e0001e06feb400160802ee7024618800608001f701142480660a1220000ebadf3c003a08100330033f0806e08f7ecd00005c80660b40b8000608003a900404c801208364c3000058806a080069d0a568480320812bd10010c0803c4bc778002408007cd01220080be18000050800035642e3500f81352ec002a0808ad70008c0802a08000ef080011906286d002eb6d63002d20b6d6406c61226600030075e000012081e67f00125c800a61c128000c08144350001508012081d6db00030c801e0801c3d0ae8d0801201b53400060801a350011a08038080069d017890807c06c3d800120800d1f001a1c803803fcd4000a021b70002a033c84003c12da7c002c080a309002ffc80be0eab10000e,
  0x8fc980046080076d0c972c82120818643000278801e0802fed01498c804207a888003a0719c4000c08008510139ec800608012310466e08018cb9550003c08103a3000fa880560800be900b9b4801e0841fdb000370801c143f88017408003f10213908072084aec002c25bc2c002808256f9000774801804c0bc0098081b3e900028c8006948518000c080007f08001cf03df6100de080b87500988481a222d8e001560802681091134802608016970054c8801c480990005c0452c804020ef4bc00ba684f40007245e89400a20802d8901c8b880fc2830a000469d1e2c001208004bd0255308002080a765000c8c801642ce40001208008bd001a94801217d2e80048089f8800c008f953b000018801a0812e0b001784805ab0cc00004608008833bd15c81b6080018d00e5f880d805f3b8002c6052000078080095f4f4f3080460800397003ef48032,
  0x8000ef08001eb0233ed00d608107db000570830e083aadb00008c813e10fcb800900801693000ff88052080016f08002dd00da1d00920d5bb0000aa738d40018080043f015d2c800608003d700d7a0804a089773f0000a48022080585d0278e8800c0800dab260610803c084ec43000348801e0800af10993cc8026080503f0003b080160803ee102ddd480140806251000a3c804e080074501700081a80800be90a26f0829408012d1004f9880060802069004f44800e0800c91029260801e0200140016080f5c90001f880e4080988700543084620801fa502924480320900a1500003881780807b3500ecb880321bda1400360800e1d0692988028099fa8002c080195b0053e08016080247d0340bc802a08008ef591ae08002927c34001e423aa0004e08621c001c08e844700003c80504f027c003002cb8400280f67a40122089f38007e0801159046aa4800446425c013808001a3080055d01f7ad0026080121f00366880821059e404a6,
  0x801343029ad08006d5942400102d77ac0006080f445003b88802c08000c702f1e08006363f940054056ee400400804aed02de948048080021d009bdc800e0806e17006c808004080121d006f78803e080187f007f94802ad2fb7800120802527004e3480480800e8700185c801008001af0f0a2c804808014cb001fa480363996d80144037cb000361ef2640044080538700044c80dc08002e38be9e4804a0803865000610808a081f30300016c8010080069d02d86481326c9df8008008111e50033c8807e828a24009004b57403e88113bc006297d8a80064080001d0a4100806e08013c300f4c48072704440001052eea0000808dfe610000108016c30ce4001e08112ed00070880780a651800020801df9002a748010080b0b1003d1480de0800841019938800c080df8500054080b6080025153d6c4803a0826491000120800808034d3003bb0838270a4e4002033efb40018,
  0x2d50800123412e4001c0800059080035903e5bd00cc080059f0040bc80f608000b30e46d880aa038a2c057c094db6900002c810201a91800245e13600034c88db8005a08002230453e480780800373080043f0160bd001e080f755001ab8800c08001a302bf80803e024574001c08018b903435c802a08001910203888026080164f003224801208011a7000cf88040083440f0000a8809610e4a402180800059235a3c80301cb8a4021408004271405148012080000d169f808096061854000e03381803be05ca6c008a1f8288001408021f50008808028081e205000e708006080046316a76c80c80c80f110000048054ba251c003c07517c000ad83660000e1d6534003a0800aa9030750803008016f9020f10806022dd90003808000e5277040800a080031321bc7c80d40532540006080017b010c1880340800515002fd080ea0800ae5009bf4828a08000830632d8850e0bdd5c000e,
  0x808e79001a1c80380802b4b05852c8082080062f5bf110816e080020b00945c852825dab4000e08003371a68888046042b3400ae080006d08001f320c941002a49ee04002a04cc08000208034ff006b14807e06330800040e31f000440a1c180048052f180022081ada3000204800208047b1021d9080cc09b04800060808bd5001b4480580800b1500234c801a08004a90130b8801803bf18001e080443b001b5c80400800517031fbc801a0636680072945b540058117bdc008c33ef3c003a080025700fd38801441c2400042dc013c003c080560f00ee6484540804c2d007a4c8170834c1c000416c674000e0800649011758800a096b99d00000c800e08004810a799880842691e0003626966c00601091bc00580803fdd0057fc80a2081c5bf000cc0808008006df0023c080160834ab900018c801408002e708004bd00631500f40b7eac001808009fd01fee4803e,
  0x73476c0174080155f28c2b480120800eb702bf38801a0800409aa22ac804060852c003cd6170c003e0a0c900078080009d0800101791b01005e0801b55026eec80ae083387b0000488048c02b6800246f0f900054055db8001a2eda4c006608097250003b883824a444400120818905001140805c080010f358e2880041ef4800024080154300ead880200803db5001598809c596240001e08011c504d59c8006056828005870e378001ad8d06c000c0f40c400cc081abff000ac480be080174100d00882f408006bb00348080aa080f583000d0c8004080e917002e8c815c0643bc003008002cf0099fc802608529d50000408042a717c40004084938500006c80780800df301230c8050034574006a08010bb0039f0801808008e100bfa08066112e0c000209c47001e00829b8700049080ac15cac8000e0803ab7001394801e0801cf904e0e080240810d89003a88809a,
  0x8005c9002a3c81920806ddb00a0c88014064e100022d5f99c00360626a001761c336c002408004cd003cec80060802a2f0090a0801208025e11073748010080276b0fb994808408063eb00729c81266cded800080800061107bb8810c300a20000ed104c400420800151022d8080662a561404a40fa49c0030080425300037c801601fc20007231f20c00145d35d4000602e6580078080550700fe388028081df81000e888014021020003a7aee6c003e08001c90cfdf0803a26b73400361aea7000800802dd303c5f080be6b2f7400545c379c0006080184d019aa0808c4ef908005e080dc3100041480c682380000140800ddb0180b8809c0b6ea000b8998430006c0b8d58008408005e7007890808060d510008e02663400ce0a49533000008801008002d7007cc8805402a510000e6f1c340208,
  0x803acd000bac80360804c6100d4108098069e00007e0be12c00660800265019b28801c08004b1182400800e080546b0015ec80365a99b800780b4ad800ba08021af03240484d4da12cc00220806ef3010038801401af0000a614382c000e04a398005808001a3106908804e080e375002184808623254000d8080160f2c46b080b4080a207005d98803a833c4c007248d9500038085281d0000e080340291a8001e05f51400781ea44c008c3362740018022004003a099bd000480800d6900318080860800d3d0396dc811a08007eb297ac0802808006fb002df0806e08071c3000514803a0800f07048ae0801e0807ced0036548024250fec01d08f83540250080036d1222bc834a3da6c8000608038cf001e4480063b2750007c08001330800269089089003648fa8c005c8dbe4c001c0640bc00200c256bf000004802202ad38001e,
  0x80023321fa5c8044080024b08006cd00d67d00ca08000b308f43080f87435c0000c0edd28003408029f304adc0803008085fd00492080185a657005f0080050b003550801cd250580008080026b08002a500f3e900040803127029a008014080006717cee8802449b97000360800a1f0025c480400c61bc002ca1d9ec00120819cd300165880b20800c9d99cb3480b40268ec000208d217f000028810e38057c016001a19c007a09fb38002e0801f0102c844800e55f570006a402324001e08000118aa20080140805b2b000898801209b7c4000a080116320c9a0804ab13ea4003c08cad4034608000490433c8813408003ad006520816c02afd80008080050900b1f8800a080061100b16c80860800185011bd880460804e53000aa4808608009f50112008124a8fb8800360800f5300d254803c08314b30009e4812808000711376bc8040080088301d8d481bc0801bd7023994803e0803577086470803a,
  0x8000d3018d1c8016080013d01a2f886b408001a303114081aa08021c7003bac802607142000100805abb000300801a0800301017974800ad38198002608000c1104144801608cc4000740c302800280801bc5001e78800c08004fd0392d080200941d7b0000108042080affd0027ec8018032e7c00ae080860003c0800c310013b88018254a88005801c72800780bba5800620969b6500001c804201c5d0004c08020b90022388002035414008402bc4c0022080bce100040883567b2374001c0803b1100981c83e008037d50614148042020e0000421ced2400420801b0502a328800401d130005a0807e4300072c80620830e89000418813c080064913a70080980c19d0001c08003b90104b88006055074000e042a10000406cd0800200801bd901496880600794c80012080101f136c7c800c08079d500d73c8046080ef630005a08248080016f04225080e2,
  0x80049d4ee524803a8739d800a80244c800c008da135000018801ec6630c005608d500000cdcbce8000c0802417001b1080a0c88cb00120593490007808036e903192080f8080013701a390803c08009a3001fa8800c082a385000be0804808007ed01dcf080485ec4c000a810ce100016080025738d4bc8014083523d00007c8042080020b1501a880400820aa90005b88014029290002408001c908001eb013ad903060801b4f01682c80b40996f400124641700048080038f817d80809c080029300e1c880d20800175c8512c8004c8307c00420a7418001208199450016ec8050082554d0007dc80a004eb340006ce329800620800acf002854803a08010c90087f0809e0800b2d0013fc800407ce9c00600802777000b94804808009a9070b0c80504def7c001c08018b31caae480180352a4002670bdb8000a5e9e6c005c18701c00063d529000de,
  0x8a9a8700004c802e080426100fd2082c008022bd03ba2080c40829f4b0007088030080063d0142c8800202c43400640e577c004a08027350572988004080031d00a3508006080062b8ca5c4807871cacc006c08a4a40122082e877000058809cb04440004008000bf08003f1048b4100da080849100544c800a7dd6d802e42d05f00034086799700022880240800f9503ff0080b0080021d2484a082cadc532c00726fc6e8001c14d7500090a74e70001a035b9c000a0817a1f000168800808010930e32a880220dc34400203c692c006a040560001208015110d745480c20801edd098528802e29c4840018080114507c26c80de080121d000cf080e008007bb001e7080cc082f92d0000e880c608012b3003d5483100817ae5001d94838a4337580048188358003808017ff003928800c3ba1000054453f9800044042b0000c7c378800260800eb10da27c8060,
  0x8002cf01481c8034081210f000e4c80269533300064080022d013f98803603c78c002a080817d000b58801a0268f4000a584580005408043eb0003d880ae080c8290002ac800c03fd2c0012030e40001408000f101499880ac08004c1010a4081380800ffd07785080420801efd0026948050080259f01aa64800c080059901a824802a763ac0007e09ecec000c10ea64001e0800c8900271080fa08007450b778c802c0801021003ca4806403978c00d842c2dc00a80499d402a202c6480228080030500bd58818c0844c35000190801c0808209003a38803802a718002e0804423046dac8036080019908002e700c0c1003241dadc006a080149903c1688096080170f24a554802008002f9035a7c80100800ec360c48c801a08008f50b5e08801008000bf014e3880440801e8902426080540b267800460800a6700f324802a0815b1d0000a8800e06b3fc002208011e7174fd880124a0b8c002c,
  0xf5420013cc5179800d408003d70db4c08298080067900c870801410001071a5cd88046080007f3d54d4806e08712a3000080800408001dfc8b7b8802a2800003bfef1480549d1de4000608224b90002d0804a077414005808068c50206c4803c0801a7d00f4bc802405f8ec0006080325d00b8e0806e02c91400c40ab93c007a025348001c08007130310b0805cd515f80102a03ad400160802be7001ff881a04b5738005203d02c016a024850007e08024f5003914800c0386bc005a080315d001c488046c059f4004429f56403c6020cc80114080010f04696080160805047027d7480320923c8500001080be228da4000608cbdaf000018801e08005cf007674800ca936d400120803cc7003c30802a08001b700acbc80a20d9548046a887f240006080008b020818802eaf3ca400600628a400260800af30062f08048080060700bfe0804e,
  0x4ce29400bc0810cb700030480166a9050000e0801b65002d2c80bac472000070131ca00050080002b252580801c1f1b98004a0bbec4004c08000b508000d301f02d000808008ad00b354808408053ef00080c80821833000050080006d0263e0806c3be498000c0802b33000550808a593144002a03ffe800040800dab004e00802423e6c800a8030d98011c248c300168292d2003a202708c0066082e7b3000b50803c1c607800040802ba9000b7080b408024cd00c9d8812e0602fc014a02942800720629d4000a545580007208d1740018080045d00a9a4806c05aa14001e04dc88002a08091d90128c4803e080033548d978809c299a500070a130d0003c9617880012080006705184c8014ce04dc000c385f94003a11346000660802593000d2c803e9a4cd8015a0811c71000ce481e2,
  0x80d3a50003b88004080006714cb50816808001077a2a40814408032cb01f3f880080800125080035f0634490004080e455004c208006b0f4b400086ef5ac00460800d4f095418802c02aa60002408070ed001948803c480520001e2b864c000405c70c018e0800cb916df008004999438006008000bf080052902adc90020080037107b5d880ee02b41c024866c8740088080003b0882848048063b4c0002080080f06eeb8816e099fd4018608000fbb6a8008048052f9000c4100002f718968801e174ce4005a3d61b800380803e87005a98810e9e923400ea0934580018080fc29000148801615decc00260e2c90000a19f05c000c08001cf06f594800808018c100a7ec80520800edb33cf30809c0803607001338800e2aa1bc0004084f8d90002dc801e0da0b8005c0807d75004c4082140bd43801aa19e15c03e0029374000402094c0024,
  0x8000e912ea6c802cc1448c00460e7e70007e01d04c01b201ce7000b80810dc50028e0822a061e4c010e03c67000c608556d900010480160800d0f1765088038080055d0106d8800604c9ac005808001190542c4800c04cefc001a080e521000140800408001370ce0e88012081ca150000cc800807d1f400a8080041b017efc802208004eb080051b005f1100260802f4100562c80468e258800ea0f005400fe08011c30320388024080153d001f0080b8080172700459081a6081a5010008d480041bc8ac014a08005f302b84880140804faf000880800a08024dd01c77c80240800199215034803208008c30823c0804808012d100b6b0803408058a9000408805008099fb006638805a21277400a80bdad7f00000480a8a0355c002a0d498001c0080000d08000171ef001401e0800b9b02e20c802a10000834d109080780804be9000a8080c67ce8f4019a18ac4001d867a7900122080386500b6b4811a,
  0x105ac8000c08044510219c08054024738005608203350003948018080144d000de4801e0800761016e808034028a280054080175d02d3f080540800b1500aa588002595394001c03d8b4001a082344d000808802e08012bf039a4480660800745018ed0810e3ef7b400123fc0f0003010001a3017eb0803208079b1000e54810e080240b007f7080700d02f00026539ec4002a0c4310005805b7a000422642dc001a53784800040f29a0002c6d589805be080581500286c800a04117800ea0817843000b64803cbd93fc00200dbbd4001c082c971000a5c8044024c5c000a035b38000c2de94000260f8fd40004215bbc00780800aab008bd480780803ea1005394805608001af08006df0087a100a0081dc1b0005a08032082a3bb00008c8036c7b7100036bc3c9c003c0808ef70008a483d068979c00322fd358006a,
  0x29db8000c01ff6000420941a2500001480282245d40012036eb800383ba6b8001249d15c001601e1380104080051178d3a080060e284c0040080013d080017b068695003c080050b0de5c480421145b8004e0910609000054800c08001cf08001fd07ca4d002a080ce6500045080ba3f2c04001804aeec0084b4522c00260803d190225b8801c08001f700aaa080ae0ace3c0140090896500003481e4080b6b1002c1c8458080016f67ad04802837c6d4002c3f30c4002208003fd80fe20808601c6fc001c0801843000d5c80cc02499c001208108d9001b608042412374001aa130a8001c08006fd0de6f080028deb3c00280808321001c7480060818c7f001d108026567d340004080244d09663c801e037bc0003886981000de0871f4000c65d5a400600800c251358a4846e22c12001c208001150139cc8006544ab0007c,
  0x8000b307f1588032cf239c004c0777e4002c082915900088c809608020c5008618800c080106937b5b0804e617cd4008402319400ae08006490330b0805e02a2f4008002acc400400335c40122081b1b7000bf082c436935804fe4617ac00280800e870017348002,
]

theorem S0 : RSFrame.seg 52999827000000 52999827998392 0x410400000110504114000154140045414455054414515104505144555045010555544511505105145104555441505505155151155141145154555545155555155544545115155154555555545555145545145555545545555545155155545555545555545155555155555515545555155554555155555545555555144155555545555555555554155555545155555555555555555545555545555155555555555155555545555555555551555555555555555555555555555545155145555145555545555555555555155555155555555555545545155555545555555555555545555555155555545555555145555555555555155551555555155555555545545555555155545555555555545555555155545555555555555555555555555155555555555545555555555555555555545555545555555155155555555545555545555155155555545555555555555555555155555545555545155555145555545545555555555555555555555555555555555545555545555555555555555555555145555555555555555555155555555155555545545555555555545555555555155555555155555155555155555555555555555555555555555555555555555555555555155555555555555555555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999826991808 0x0 D0 7563 = true := by decide +kernel

theorem F : RSFrame.finOK 52999827000000 52999828000000 52999827998392 0x410400000110504114000154140045414455054414515104505144555045010555544511505105145104555441505505155151155141145154555545155555155544545115155154555555545555145545145555545545555545155155545555545555545155555155555515545555155554555155555545555555144155555545555555555554155555545155555555555555555545555545555155555555555155555545555555555551555555555555555555555555555545155145555145555545555555555555155555155555555555545545155555545555555555555545555555155555545555555145555555555555155551555555155555555545545555555155545555555555545555555155545555555555555555555555555155555555555545555555555555555555545555545555555155155555555545555545555155155555545555555555555555555155555545555545155555145555545545555555555555555555555555555555555545555545555555555555555555555145555555555555555555155555555155555545545555555555545555555555155555555155555155555155555555555555555555555555555555555555555555555555155555555555555555555555555555545155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999827 * 1000000 ≤ n → n < 52999828 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999827000000 52999826991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999827 <= b) (hhi : b < 52999828) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999827 52999828 RSData.cov b hb hlo hhi
