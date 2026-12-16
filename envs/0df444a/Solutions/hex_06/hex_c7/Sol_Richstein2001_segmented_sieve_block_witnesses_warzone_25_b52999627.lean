-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999627
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:30:16.636469+00:00
-- url     : https://prove2.me/submissions/18b52bcf-3bb7-42f8-9178-31f351e92189

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999627. Every even n in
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
  0x1f0bc4003a02a69000200511f0008a080016f00ee4c8034038634004408010fd0024ac80ac080b50d000ad4803c08004270065c48050049e7400ea0800e09074098808208006fb003c0c802c080ea8500130c80b441921c065e08002810076f8800c080b45b000330810847f1c0001e08045c7008b148014082272d000d9480240f592c000a0800101061c8080720801a230cc00c80420801a351c384880300b5d580024137b50000e080029500743c8024080348b000d6480780801d7b00091480361c9db00030088e50002a0ba39400342d672c0006080813b000f78801406a36000e40804db1001628802408012b9004550803001dd70000c032d880010080411500124880484c54f8005c24ac100012084062b0002a4802408025d9002d5c8040495b0400020802ec3050f808024100003541c8788012080ad810014ec808424d664002a080858700ddc89620,
  0xfbd2000d619a30400a408120790002b480dc0803ebf01388480f2579cd0049005df90004438b238003c0800095072fb0808e03bc6400500b7932d000004806a7ed620001409a928006008000e5080017f0736490058080085d21ddb880a8080882100bb08800e082e6e50008a4803a877278008c06ba50005208011470b2e3c806008012bf0130ec803208000d303a5e880a22f1fbc001c100010d3046d4801e3327f0000808020e702c0008016080115f001c5c8086080c72d0013a880a60f0c6c03ea057a3803c20801c3300bb24801c3e0a3c002a08000355e46e880300d54c800e6029a8c00100800dfd03a77c802c4fca740012080988100eab080e88cd900000605fb44008408039a700f1a48008080031d00a5348024080002f064d2c809008133d3000634800c08048ef00d3cc8028d7a56400120800b930e4f18808608001072cf884800c772fb400f0,
  0x21f934070e0803d21001b688090083806f00006880341000017acac1080cc080136d001f0880062f691c00360b44e00012080015b02f55c802408005650b0fac80660851125000078804e04962c004a0800617006938805a59c3fc003c08008ef30fca4801208022850beca8800c0801ca3007b10801c0342d8000c080a38700048080961b48540066080b3ed001758804a080004f080062b05011d00064ca198016c08010035470b0804a0c7710900000480424e1118004616ffec02640800f290198fc841c27ae4c01f02ee36c0032082bab90000e8804008e1e7b000018801e080c93d00078c800608001e710b5a0805a52db5c006e08002570896f08004051948003c38efb0000832e2400090ac8620001c08959d7000018802a083632f0001bc8032096b26f000010806c042a78003003a13800460802f8300486c8008080025100cc5c8016031a10005a026214000e,
  0x8035ef001218804860d7280090250098000c250bc0006637d9f400080800083080044502a6ad00c0040624011456074c01740803623032474803403e8a4002606662000b404e908003a080016700c30c802a080007f0e8530805008015c5002210802a19171c000a02ef98001a080675b002d7480100d9c8c000608004d5128658804808019970248e880843399f001ac087d84f0000b881a20801727045894825a080243d01cb2083820800773079af4802003b02c0016080aa950005108036088936300006c802a01e870004e12ec9400187eddc4000608355150001088056080017500f74c801e094970004014cf10005a0c5bbc001e0803145036b408024288af800380f3e08001c08034550224108014d367a8000a088588300005480500806a8700145c801e0802605000b388072035734002e201738005615e8b401bc,
  0x29fc400aa094490002a095ed1d00001c802815645c007802535c0068055ae4000c2f722c004e0702b800106a29d800061ebf040068348a1c002208e469d000018807208001371406ac8056081d50f000188800c0800f4d0018b0801e080399100bedc80123b05d0001e080011b05785c800c08001919cfcac8036080be250010d0804e0805aa100070c8016080170f0099a88026b6189c000a10ca88002a08008594b3a448014080108701f97c805408011c506a9248016a6e1680048080305b00856880386c6b4800600800c950026d880180801fa5000f0880520800059056cac80e00b5304007808020e3030574807e06a568004808009350e241880d00801d3907bc7881346c928002e8080319f02f0f082820800355008dd4802808002ef37a40c8074080116f0b6594813008053ef001d9480180436ec000c0812a51000dd48026165380002a292ad40052,
  0x57d578003604b2dc00b00ab20c008e2356b0010a1bd7b400340a67ac00787e0504002a080047f007b908020dc5bb000040802335007248800c56c430003603ec64003608070bb008058800208416ed00008c800a74df6000180800e950014108024080f7bd00241880800a0ed27000008801603b13c003e2c390000340801613001bd882b239656403bc1c8e8c000c080010d1a52bc800a080b6290028b0800c051b28007eb4f8ac007208016550aeaf881ee0c8b3d5000004802a0800347080048b0141b9007236524c00302fa574003c47ca44000c04115c001e0db7d800a808085cd004b98806a0b6004002a08000b30256208030080077302b380800e09901c0070080122930d0bc8036038508007e32f2a40080d853b40012956a28001c080032b029c40808408005e710d1788300a9afe803ba,
  0x800fad003964801c0807b5f003e648048080010f278f4c805008027ef093524801c080313900680480aa0ce76800600805ca701a588823e10de740188cca68400180816aff00046481001d46b4010a080a8c1000c088144b8bc4000460811bfd0002ac8012227910000808001cf0264808028080033d00b4f080300212d000d401e20800220be14c00721d5e000020ba554000d20b1bd400760800af30023d08158080205f011380810c0802e7f084288808c0819a27000370824c083be2b00006880229669fc001e080041b29adf8800c04eae0005a0800abd00cc0c801408242690002b481000804e1900155480443e626c003c08014b705bf4c847a08000bf031690800479c0c800149706a0000a6981b4001a08040670085d880600800f170609c880be01ad240026080871f010010810842e540002808004c1023b50802a10326c0018080004f080049305bbfd002a,
  0x80c3bf001dc4803208000430800139260319000c08001675670b0802a08004eb081adc80a85859a4046004ac4c01f208091db0008e8804e2d11dc001e844a10004a0820fb1000644802408002510185b4800408018d7000b1c80480801d6902b29c807816c32c009e3a2ef000be0802543000774801a0418600004031c08004408484c90004108012080222b000694804608006f70dc0e0805c081e3050011a8805808063050046388060080dc6f0001388014027a70005a01d80400061576100034080173300271880243811e0000e080035b012934801c03b844003208000c7c3647880220809fc100965484fa04dfb0039a08155f3000654805c686ac4010c080005905bfa480125c632800320800c0714671480de24b558001e080f5cf002c248012080373f000478800ab8eaa4001a08009776c2300800a5c29bc001a08024d7013b28800a03d02c002a0600f00002,
  0x80015d014514842e08016932427c8802a25e56c00100801ec70bd7ec800e0800581010538800c0819bbf002390801208026350031dc80160801e01019980803c08000e5064158805a06432c00ba0f1fe000a41404c8001208000c708000e5054bed002808000d302afcc80300800115a5c15c806208000b5024800802a0d249c002208023d500826880740806023014c80837c6281e800f62424fc006e084116b000040800419bb880050547048000cb68c00001802497000c008011a50016d081182932e002a0707b2001740801f39003d08800e08004e1004c3c801e01d1e0002e08d785b00006c80680800a6301058c804808016eb0392ec8036080078b40d5d880760807c07008fc4804208004c1485bf8803e0802363004c7c80821812a8003c02b110007a0800f4f144c34802a080800b010078804e08003ad00872c80f608006bb1b1b40804c04be58010a0804b0b00062c805e0801fb50091088006,
  0x5a430c001e080cd09000f38800605b564000a1b5ad8001e7a04b4000e0804787043420802e0800301006d8c804269ac80012218430400b8080386f035f4c8090080018d08006f101289500f06a3b24000608009fd0051c0800819c910002a080739f004bbc818403042c00ce0801b47004198847e0800a8b01413c81280841a1700011c801201d398000c0802a2f025d9080185ec6000070080013326e9e080721e32ac00320312e80012046ccc00280c7914001408012c10040cc805208028db01cfc8804a08533bf00003480520800bcf003a20805c0800eb70026d880060849b9b0001b4803408006f700fb048002080574d017690802a080191b040bec80dc8a55440008080028d1c4b548030093af5d000014801c124a7c00ae4427a0003e02ebec004c086a12700003c804e7e3f9000480819c390010e080540801c4f008b08804e01a8d4006c096f3c0078,
  0x1285d0000604ad44000c0384ec002e0ccdb0007209edf7300000c821c0808c6f00039c80140802d4d0074bc800c8749c4006a2657a000120801c0900e904801e0437400014080022309656880160b589c018e096cb4f00001080643830e800020800a935e496c80641a17740008080015d01d82483a2023858000c522470001e0800c3100314c800a08012cd0bce8080480438300012057594006808307f700082480100effc400ae84c18000085b5970005808032cf000b40800e0327d4003c080728f01aeac801c0806b27008bd4813208004cd0209d08042080025108003cb025ac5008c080518900b88483a61ece880056080557900101c804c084bf7100021c8086094f1800c4080052f127050810808002bd0222c0807801d0d0001a080010d029144821c08003ad353324800a08013670195f080440800509ae97588040254c280008080037300b1588012,
  0x80769f000234804a81b7700118271a40003c080031322c368809202fa2c00062e85380004080055708006a30030f1006c0800329004b188348bf95080152080028db7299c80300812289001804800a0e2c500036157524000208582490001a0802e0803be102ca9c80689c556400240350fc0424081a7590012fc8050387d7c0022080122b03a500808008002658f6c0080d03089a00018237930000e01dcfc001e17f8480042086fbbd00002c802403a08400124c7be8000a0a9d4c00a408030a301f084803c01a594002808008150028d4806e14a728006a0631ec00cc0805e1b001d64802a0808f2d006eb8805a082f831000084806c02c0340006216cf0011a080002f08000c18da02d06a408001af00a56480161000025bf644880a8467508001409e1b00016abc3b4001a080058f0088d08010080446f022b30804a080003b281c448006,
  0x58908c003c0f69fc004808003fd2dda3480120be2f00020080064d3f98f0800a381e04000c2032d400380805b9701e6648084080652f00597480be08002bd080037300555100260ca313500000480220800779019260807e08009350c4b84802408006f701328480240792fc00fc02b43400421e2b68002c10cc40001c08001b70174a880c031e378000c3475500024080a6bb0045d88002497b1c003408010850142d4801e0848487000480802408038b7002b98800208020ab04ce5c8028923cac00780817ce70005348014057c2c001e080007102ec9080a808003cb26ee408048045550003a08000fb0161348252545b6801c808005db008fe88440dddb9800ea241c1c0012227630001c0807741017178804a08033c1002a1480106dea2c005c5c76640082080009d0800119497899003276dc8400160803dc900b9588008272a680018080081516a8e8800a,
  0x5afaa800120805b4b00e4ac803c24ec44007608002f508a450818608000c11af6c4802c08001f300fed480240801169004f04801808003b303876480580634d4000e08002411d81d880be080033d2bd03480600817aeb0000b482e808019ab0008f4802608008ef00ff1080060572540070d0f3a400861a5bc80042080089b00db74819c08020c512dc1482820805035000f18802c9df900007c080004f08001a50a3c69000249feac009c3ca244000a0800d0f1c7118802005451800c0d48dd801bc0808105000580807e023e04004011d75c00780800c611e3b1c801e04f33800500ba8780010029088001202c87400446321bc002a0804ed703be58800c083a321000100800608b957f000014800a74d7e0002ad55b5c001e8bf1d000783914a000740800e2700cba880de0800049163d5c82160f7c300330080baf1001a90801c08000b5038358801e,
  0xb586cc004a080836f006440800c0838681000578800408003cb125fa0801aa1f284002a0e5d18001608018b9002ff4805a080006d080008320fec900f819715800240c3400000602c1d400d60802e37038a78817c38a5500106080016708b254809605fb68014c8d7880008a080084100af6480be53ab100048081345d002ca081f4642cc801e03214b8001c02aa80000c3984a8000c080011b145ef0805408002e352d9b880141ae18000520332ac0050080486b005564801e024400005205edc400140dfb1c00420805213002db0800c0b5478001208143d7001084828208040b10513b08334080290300e35880440d088000400800abd3bd60080b4424d280030080015d211c68802c0243e000946c871800de0801da7007d3480381fa374003a080571f031e7880380663e801481cbc780114080748d005fd0802c,
  0x8c993d000034802e0501300006080010708001b101c5fd00b408072070059c4805a7595b8000808006d30032488024045fd0008808002ab17e440802c2bc5980058bff688008cafefa000e80980100044082f03b000088802e0825fc90004a4844c02c294004808008ef0784c480642b67f40050024fa4006608074410082d0833c080836500039880a80806791000238801608049030303cc801408062ff0281cc803407d19c002459f3640038b98d6c00401fdf7c000608021af001de8805a023484001e0837d090001f88042253d34002a1d20800020080baa30001c080a0080819b003000802408002a1080042501033900624fec0400a6026da8003808001b700a89880660800c2f09bdec804801fb04013013d664012608003d721fc90806e34bb8401000d604400f008020ff035d0c846e2074680042080300d00c72c803808001b7052a3c8028,
  0x183c9800406159a800440800d8b03962080ac048d3803ea8c0364001a08005db09b8c0814e02499c016202f160004a0804c67000af48048b85cec00060811407002030800c08083e70015c8804253a98c002a0277400016175ac400201811fc00d2d48b500046080024b0cb0dc816e7ff1e8002a32e5b40008c6be84006c088f41100004c80180864dd500003480660803fcd0015b0809008538df000070813221499400720800cf71b8318802a0800f7f3ee8ec805a080bfad004ba080340801625004c98802a080189b00f5ac807e080195b14d8b8801e0801169003804808a72c198000e08011f51a254c8052099d98004a080006d08002330537d500b88c41ec04940835b0d00034480181e756400280801a51000d44803e08017a50306b0803c08026b3000848814e080102b144d14802c0911c6b000034805208019970c1b60808a0801b911dd6cc810e0966300122,
  0x8001b1ba1bc0836e03d3fc0010080108700312c80302ec4dc0024082ad3300009c803c13fc44001a81b09000280802a6b035b20804e086ca490000e4802419bd14001808058c101c464802008045a300190c804c04c3ec000e080f6df0005d8805808003134bd128806608157c100024c800e1af6000084c799a8000c528e2000300800b1117f4808078082f9e9000050801c2202a8012e0830c3b00062c80f0080007112f58481cc0800cf709908481ec08114eb0000fc800c148a04002c0804e95000674802208005151d6b988038597908010808001eb01977880a20bb2025000004804608006d90085c881c208001f70123b48026089a62100005880821b423c002a0801f01000a80800e0fce8c0022033d20006608004ff05f07c809e0801c99158c3880ee080521900083480c0277f740006086794b0000308050080102500403080360a6eac00061347e8006008190c10002d88018,
  0x80e37700249080e40801e4902b2488036143784001a0a91180136080288104758c807e0800191080025f0492c10062085d1e50002148012ac94c8000a220fec008c0807bfd0003d4800a48cb28000206dbd4003010ab940052080017b1dedd0802a08000a30ddc7c801a0800a574531488090080011b01dea880f014105805580a786e10000088034080008308000b5057ed10012080016101682480260803dcf000a0080040801499001398802408003cb080094d003cf100660801ac90055a4813e0802e6f00976880fe3e08e4002801a604000e08007e1006800800a3ef3ac00ae080477100639080560d57ac000608029ed000e08806a0af08c00180800125080021d022b6d00860758d8001008013df00559880140800313035a80800608cb04000a080004308000fb0a6861003e14af1c00d80405dc00820db6300098043d00001c08001cd0198d88054036a200048080206901b2d08026100008b09d5648382,
  0x803bd700172480241f648c0060094e9400780808dc5000a3c8012023f480082080016f02efbc800603e3e8001208005a700dca480da080019900d16080ae08019a9001a3c803c080e2c100086c812c43c51c000a1a95e00074080d3750015b88034081851b001f50800c08002c548fac882e4080103900905080e208074e10004ec828e0800c07020eb0817a080095929e1348014bac4b4001c080120d2fcf4c8026080417b0019708060080ff8f000130804e206b94015a08856000061e0894008c1778740022035d78000e0800b7b001aec80a809815c005a069c58005216e594006008040b10006e4801a08002ab099800801205039c00240805c7500244c816c2c0dcc051e0801bef044680801c0801b4f0225d8800e05cd44005e08002090072308048080043f01bc60800e081afcf00038c802405981c003008168ad00220c80cc0800373010d6c80240800b2302bed48016,
  0x800043080040f038f0500800800ae703989c800a080235907a5e0801e080008301ed74803e080139d0052a8804808003e50c6788806c08001012bb88080400c9f0000da14f8f400760800653dce060826408008dd002a488014094ebe900001084b6b33884001e0802513014ff8802a026f0c005e08003010457c88060081aef10007f8805a08075eb0008ac80c003789c00567e62a8001e080355106af1c800419ee04003c08002a50081848032080dc3100140880c00807fc90002d880360511fc00040804a89044c948002073c00001c532908007e080335b07f0d48014080e143001624801e0800f170013b880040800c0b7417e0801e080220f04e204801402f9bc003a08003b312892880d403146002e608000ad06dc748054080219500db84801a080254f010558802422b0500058c4e9c0002a08005fb10172480906794c4006c0800aab23ef5c83200233cc0076092ce8013e08014d500fbac8014,
  0x64fc2801000803bf503ca6881e60816055001d9480560802f57006040800408004630141a8801404751000240800c892a9dd88034128760001408005bf01d278807e7ce164000c08005650037b480348276dc006608002ef0104d080142dc3e80006062f5c006608013ed0030b081f6080179f001c748122080028700914082440a56d80012080338301191c805a08000c70c38a08024065e68000e08371c003c09a71df00001c801e0ad5d8000c1105f0012c3b9f08015008d2abb000028801208061c9020fd4801608006a32c887880848834a000f808000ad079c708028204ae00096587244002acc49e0001408010fd00f35880be080422f003f5480920ad3a801aa29142400782803b4001208005e70178f080640804e2b0018a8800602b0a4000e080044f348e80801c0800b570c88988036084a7eb0001148072080c1c3003ee8802408008f5717570807e,
  0xac32c4000c097d7df00001c808816218c004e03b46000601c3da001280dce1002e83efb40013211ddac00c00806c0500d52c803a8d0f1800368fc6c40018080824300777c802c3a504c006401f26c001408011390099148076105d380194080025f0c9650816e08001a5149aec805841889c00f60304c800060800b23098904805c080917b00c37c801e07fdd80016049cbc0008095b6c000a08000fb0903d88006080485b00192c80f260af1800e80801ead015738807a082510900007480400809da5000a7481f41427fc000405af6c0026080047f00fa788022080118d2c6ff4820ccf3004016c18bbec021c03255c00440800b6501462c800a0ca3500050082c5310003708058b3742000020d2c1c00f0080085903ee54800a08002690dd478802c080002f08004bd09b15100124fa1c400426831c80018,
  0x1cda8001c57df5002a208044ad017c6c84f0080246b00629480740cb6e400120ac240001c08012710201488018080143b00f4c88062074884001e13dd080052080061f0082ec8006080036d58414880080801253003758801042bd480078668478006c080202d0023d08170063dd0004608001df012354800203ab40000c080ae49000748802e0802b3f06183c800e0b6bd0002208411c10001bc805c08005a701d7f48082080002534cfb0802a080558502123480601a894401220800fa300222883e204d3ac00c608044510044e8804a0800a9f0019f480060802077014b1880460802965012444802604bcb000fc08005cf01ede88034066bd0005c080016111058881f808017cb000dd880ac0800685003b1080020802531000e44802e0e9a3000180800841081de0800c0800c3171ec68800605a654008c5b1a1c000a08087c50044708078080017508002510b18a1001209e8bc002c,
  0x80127902fce08024080006b08000710777f9001810e568002885693800500802ab9004dd880787388c8005a0801b6b000a2480d8081c13500012480160525a8002a08006ad0034ec80c0080003b1371b48012080004304b600802007e8c000188521100066080109d00a49c800a080132d014af08012754524000208001b141a89880a20800b6f03d4bc805a3543d001780813df90002a087a01167a000120fac040054074e04003c08409850001dc80061755500052081001b000564801e081be99000c30801209d884007494444c0028080006b196a94803c20676c000806059c004e1a7a70001808001150d4d80801ca53e88000c080023b0085b0803612b634002a080018d6315f0805a0800265080027705b465001e080429d0007808068080021d00ddf0801208000df01a294803a01e16800180804207000a688060080008b16a6e880a20a50cc300000c80b00802173128d7c80ae,
  0x2bc2400065f4ab80058080a5fb006288805a0801607002acc802a36d380008008097f7000380808802fbb001920802ec104860c83d208073c9016518807857529801820800df32b4e3481e43c72b40006080038b0e1de0801a080022302470c800c08026290011fc80340d7a0c000e08005fb057830802e0801421000f54802c9ee61c000c0809527007f1c8004837b1c0008d4737c000c08002590954c4806a080c3d10012c08026080501b0014a480f6040958001208029bf009a54800a094e2430000308012c7752c00360806869011ac08006080075700281480cc2ff5a4010a080016f03455880ee02940c01f808037ab0425ac81c80816ceb0017dc806643cce00014107318041e24b4b4006216716800346b39d0001808008e100b3a0800201cad400127b06b80018053008004808091990008c8802408125db000370803c01ddf8000c,
  0x88e5e300005482ae080139f017878807c08008530028e082125fafa400c40836ceb0001d4806808003fd10c43c802a01c870001e70e5740010080017f00b70c803e080276b01235880de088601d00011c804c034a1c0012080029504ef008050080041b4abb20809c04bd78000a0800f9546ad248026080015d08001eb02d569001c035f70001408000e50157e8800c12e570002815840000060802a1d009f8480362ad7880044050f0000360d00f40076081279f0019688684080ac930001e080141a42080318150098001221c514001ca77a2c005008027ef0070348034080008b08001fd0ff3fd00189b343c0032021410002401a2e8001c0801c55141a5080064c6d340024080018d010b6c800e0809e2d000620801e03fcd4001811311c0006030cf80006080872b00a7bc8012046508008e0918a8d00003c8054930c3c009608001330471d880c2,
  0x800cf10ce64081322a94740024080020b09e8d4813e0810033000408809c08001b145b3a0802a086aa0300003c800208000e3d94df8802428844000520811ea3004164802c0800727004424801208002414619208148080007f08e1708014080009d080020b06b3c9000a0800d030038048008028cb4007e0804d9b00d168804008006651e4c38802c5a9c700120080d96d00041083360e6ad402e203ae800162081564f000b6c802e2bce600012080358104a76c804aced5a8001c080a88f000c30806c0f0b880006509214001436187c0046080a26b0079f880bc5a4d200010080007f1218c0800608046c900260480740445fc000a2cfcb8001225a22c000c0842a150004ec8036080b58d000750801e08023dd000c2480125ec5f000781f254000080800f6b00f5f0804608c6e9500003c804a082a95f000490801c2c6fe80012080a931001be48014abeb54001c08024a106ebbc8270,
  0x1800007897768803c217230007a100000d08000e37f5fdd00a60c9a50003612099c0014080013d08001cf0216350048084006d0004ac804e0800049080006b0b231100160833d4900018c8018040d04002c02c884002a8c31e8003a60528c001208002ab08859080e61434bc00a208ad3e700008082b28b497400de02f7e00040100004f06dda0805a68a1bc001e4a07300054083fb39000498801282f8fc000c08018df002c64803c080139f03d74c8050081270100064c81500c9814043e06c65800d808004e11e147880042df4e00014080028d040e2880069e18bc003a08002e31c5e288018075d08004208000c1080017f0224950020ba8d9400160890d8b000048805a0801da7020994800806c41c009609daf802100807295000298814a18e4ec000408000351e5e448012080018d06916880ae080722f00635480063ffa200018080c73100099080c61c63a400d2,
  0x80094900f87080080803001044380802201c77c006e080043f013160801e08016db049f94807e1b4b980028080013d1ab188803c080430f001aa0802a0824e7500012c80840804459023c3480200809b8d000914845402f2d400383a189c007205811800101aff8800ce0800a7f00159480281e7e6c00181e912c002008c7f7500008c805408005db03cea4800a09040f900003080320801813011c54800608014e70078a0805e0800f670d37dc80ae4d6718006008024d904249881ca082c51300023c806a0802a6d09f4e08056082ca950001648060080001f58082c802808065a500047480540af5fc00140804de1018c9480d20803dbb03a510806a44307c00804e69ec004c0800eb701595480240594fc0062521948001e50146c002e0f25e0004e080161900767480a83e879400b408000a354f6b480e607aa800216080102b001d5481480808cad0012cc83fe080c0110004e88010,
  0x8000bfab13dc803c064d84001208002d71cd4b0800a0a926d900000c80aa080056526a98883c082adb800d8081dff50006f880882cc5680012083f93d000114805c08078d90098bc80160800419118f8080a2486eac00060844df70000f080180804f67000300801a0800737030fac8022080141b01e1388014838d60004602b9a400561238d80052122e5c0008080d1d5001fcc809a7377c0029c5157c8000c01a71000060792d40036080281b015b18805e030fe4000286cb5800160240fc00120209b8001e1d022c006c0800551003ccc800672dc680042265e6c003c08000894b1c5c806c08005f31763f482b438782c014e085029700009080aa0709e4000a5d3cd8002402ae40005408007bb00286881700800db7001f4881500801163025e28807008009a3041d48802008015f7000d188222082527d00094480480800ac10904ac800a,
  0x80022d00fb7c800808174b500070c8042132d70002e08c5d7900003c80141f57fc008a4fcc8800664de4b40028825294006208033f1060c3880480815767000118800c4b3af000784d8a6000341cfe18001a01ab1c00304072b40078080041b02cd64800c0800b9b0037648136788f700014166ef8000c0bb73000460800a212425448056d1b2b800043c1c50009212b93c003418144c006e080599f02bef88084124b40002aced3d4008a0207f802fa0806a7b00c08c830c080025934188480b4084e0c100028480285a7c140054080011536ce04801e2d60f0002008004bd39d4b0804608028c000c080d02100801c80e408013f315615c806c094ba9b00000c80600778a400428d3b28005c08001750800337009c5100fa0304a40066085e44500003080420796bc000e7683d00004080055d004f08803e,
  0x80034761b94480fc0801eef0022648060080468b00155c802e0ca2f000322e8b6c0042856498009604b24400280800c6d8feb0c804e0801a7b05f25080cc0849d800440802aeb0090b0812401b01801c8083e38039c0800ae70074a0801e9119f40008082e3cd000154801608000b512d038800c043ef000086dca0000ee080cd6700021c803c0952a4014c0864cbb00002c800a080a2d7000300805c6ecdb80064080003b080009d795781005656fe6400280800b7b00a974800808efc4700005c802206cff000080803f3d000be0800408004690c7518802c08ffa39000040801e621784000a0899fa100003080320802af100da5480103017c400440800dc7510934812022309400e4188fd4002e06d800015008001c1b0fd608108100000d916dd0c3c6080008303f00c833c080032b14f7fc8024029d0c00140e1d4c001c080992900045c8024080062300303c800c,
  0x9449b900001c801e0800d13011b90803a0bd1ec00620800dc903f59880300624b800060804ed102c94480a617124000a408467ab000088818c0438a0001c08001510bafd8802c0a817000dc0601680002150a6402a6359338001208000ad16966c80164d09e8000c0816f51000120801208001df00a89c8084624f24000e110e88011e11193c004e0b994000b4089d3bd00001880086d4638022e08028c1000cdc80960cb4400052080252700b874805a0800dd5007008805c0e987000160800a9700165c80180801c990805bc807e100004371e9c8806008010e701beb8803c02166000720551c4002408013670086c4803e08026cb000ae8803a081626b000bf480264c8cc8002401b770047e154d0400ae254e08003608f424004e08037c902cd308008081831100058080ea08016af01b79480600815a1f00065c8016080012508002650648c1006e,
  0x54c90001e080095527fccc803208001fd03d310801c3387a8001e08016bd09b97c801a0800fa102426880400800067080024b040249003610b294028a04eb08000a033bc40030380bbc00080806c77000734802e0800ffd00169880da0806e3b004aa48024490514007c0801ea107feb48042081a08d0001b0838a359cf4004a08001b123990880840800097136d208228150dd0016e02647c002e44bb1800301a6358004474c890000a4b8afc00860801369021290801008058ff000a50802ad0c14c00380c8f88f0000048006a4ada0009003f100021408022090015188008080170f0029f8801608001c1008124802c08041f3000d64804608000ef03e748809e01c5bc0160a7757c017008010c1001dd480dc03974400060808fb70002b88050080c1e7002728804c081505f00036080420805e070003fc82e80800d81001ecc8030823a040012d12ab8000e,
  0xa2f04800421a81dc0014082ebd10001f4803073433c0042ae368800d645d17c0024080037700af748072080006708001671076710020086bf0005408007370033288024080016107544080300800c774e4e20805e080011500e55c803008390c5000474823a1824f002a2081afed00023c80ee08003051c6e30805c08001af020978809a080082751a7f480060800359157128804436215000121fe4c40070080048b027234803c081bddf00008480e6037fe8001c080029314523080aa0801079006d9c80160800595007950802a15968400122abf580080080006b039788816811df280012080e4530004f48078aa054c01a8080134f0c614480980aff6c00462de0e8001e26ec4400fe7b7bb001aa0800ac100306482b20801fa500cb38809c0804aed005aa080046027d8008a0800e6b009f6c802404d334001e5bd580000c05a9d8001e080047f3704c4801e,
  0x8001a315b0c4802c03bee401d417deb400a20869a9f000070808a081183d000dfc82c808007c900e4cc801e66a6b00030080033b005370801e0809ba7000924802602d518002e03b964003602b6e000cc08001d33769f880b4080020917a120809608016f70017048110856c1c02160b4dd800ac09c810002c433eb8000408192a7000570800e080bfd5000a7c800a258840001a0ee50400460a6c80000c0800f5b06fa68805408000ef080013d1f41c1001208b25cd000084802a080c1450001988008093fd870000388058ba097800080829f4b0001e88060080040f012f88806c08001af08001e70363e1006a080bdeb0079bc80aa080661d000d1880a21000f406d0099efcb000024800e080336701cec8803408119890006908018080047f042060806808002f908003a900cf5100641050a8000618b1b40024055974001e08000291a2db8800e08485ab00007c8022088f6110000d88020080062f0037788040,
  0x71ccc801cc932c100018081a9ab0000c080a402f1580024080101f0028908010080223906681080b00804db10070308004079668001e0807aa10049a48072080074b00b5c8801418d460000c0296f8002808002093b16188008052d38002e08006cd163f44800608001f70a5f00804e0df1ac001a0a805000409894300042080042d0611c4809e036cb0007e080079f01316c809a080008b08007f701f741002a096f79900000c8042080037314b7e8811c08023d50010108028197220000e2729e4007c050454009c080055d0362c480500800565832ae480347d88540566080091d0290c08060396b8000220809cfd000b64803c08b016d00005480300800869013e84804e23050800380a43d800040801f1b0009f08048080025f5ce2c0802003248000240aae5800fc08028130006408078082487d000b90807c0821e2d000ee880380800ceb00fde8801e8ebe6c001c,
  0xb81680046080095f001ecc80201e0f14009aa486c8001a08005d10062848012080015bb993e0800c08063ef002878801e02191c00b4080022d08004eb00d17500128a7fc000a00802f4102eb008042080052f011874801a0801223182c48800c03b5700096081f79b00079c81560803067000958835808b2ecd00007880128a8b1400020c7d800052080f769000174801e08010912d1320803894f15000041e03d800c67ef144018010c61400920905835000028803408030a90006f080b00805f3501a170803cda9a3800d208018770010b4803c08cd0400d20f37b8002a05ae24000c0c5f96500000480820804d59006be8806008011d701d29880e08c6008001c19eab0000e0800d1f1607448028080025110e2ac803002d00c01d65041d803ca7b8b14000c08058f9004b248096080085d80e500804e08083a70090fc800c4623e40042080049d0a3ae880e0,
  0x806629005b688030064698001a08015bb002f5c805e081dc21001578816818d0c8012e0dffac015c615adc0142da9760000e08cd14001005e70400200803ca7005704801e080039701e6c880660818df7000a6c819e02812003602457e000c0080094d12d5a0801c029088000628bfe4002409a2e1d00000c80aa13aa800006080a5fb0004248028ad550c000c08001014cc65c80060804d8d005d0080189b6a3000122bf41c0066080201d001b6080140830eab00083881140800923005570831c0328c8001408042430004f0801c0b01d8006e50e2c400a00816ac30002ac801211cad80054085c1cb00021080140a139800040801c7300be20801801f2900080080010d0cd2d0807808173b1001cc08076072ad40204dbf5940132a1e578006208018fd01513480180800c774abf9c8016080af4f00b3e8801e096714004a,
  0x8002f9008fa0802a0c5184002c15bce400286bc58c00740800233008854800c08004fd0038fc80dc080918500f954801ea28850005602030c01140b71040006080c2930016308034ae6b88000208002b301abfc805e29d738004a080874700388c801202bf700018242ec000ae0800acf19695480063c7b68001c08013691f81e080440a45880154dc7c1001883d3660003a08000df017dcc8086360520017a08003b321b4dc801c5c538c008004cd8c0016a3234802c6085f6330000dc808a1b774800b80800eef004c088024080082301d2b0801e080189b00171c80b087d9ac0022080398304ce30807e08bae3900002480860842703000058813c080035b07d430817001bbb00010237b1000ea0619bc007e0800eb7082b00802033be40003008c6049000020809001f240001e081652900145480100740940066,
  0x177390002c080460100099880061e80cc000404575c002041d19c000a0804e1d000690802a0805c05011d24801208071c30006188048080105100b4188030175bd8001408003d10d1d80805a0865a19000064806401cc8c00020801645073100806c23c0a800589b041804ac0802f09000b20802e080026511108482d0080061f31563c806e08001eb009c68801208630c500007c801e08010210019e88016080038f02e73480c808004436ce7748040053d9c00780ed99c00080801c730016dc806c08001371f2afc80161d53680008080620900bc9880a20700ac001c0803c970099fc800808a77b30000c4806049063c00100801aab001554802a174768004408003b30086b0804894acc0001c3b3aa800c00801c8b000ee8803e0800ffd0015ac8072020ea801b00805df1014ed880a20820c7700014c80701c3bfc0006080013303e32883fc1874a002e2080092f915b34801e,
  0x3e257c025208036230491c080d830f050014838000039532008008080dc6f000eb080040801e0b0c4188801a08000f108002810651950016080030508003d700649900a802d2580054baa65000060803b71002364808c0801d3501e6f4801c080069d09a02c80aa0800d6920c9e080460808dc500e6ac811c26c9e4000a02a49800620800ce535a034847e17626800a8080285d030a6880240803139089790801407a7e80004080001d080026b16038100b017362000a601c7dc0002024650005a080061f00478c808a080015d00cd2880a80404d800425ee1e400100236f4007808082f9000384807208016330087c0804408007c3669c0880061ab87c0048087dc470000dc801e0800f1701e6e0802222d4e4001a0a034800584bdc68032408008ef03bdf0818608027b90007ec835c21b2b40190021aec0032085e22b0001a8801208be09d0000148018080149f17d67c80060800419008098807c,
  0x8513a7000040801208003a90096648034084d3b70001148050dde16c004c0801c19009564801a01dc98015a082f1c10000b4803eae195800462db04c001408110e300068c800a0800277005a9080060801ad5006bc4803208007bb087220802a080285b0b6f6c826e080a29b007110805c38f5a805bc0800f4709e400800c224268002603ace40024080259300326c800a4ef3c0008ca99288003c08001d3090050803403dc980002080368b00059c803008024dd0513c4801e081ad710000c880040800d1f28e120801e086e87b0000e4803608159110003d8805408008bf06fb1080506663d000a20d7fec000605abe000300a6d00002204d58c001a0800db70104a8801808012310129c8808408004ff004490800a1d754c005408000bf256c4480ba080132d017460842e1031fc002e0800443798c18803e903e5c000c0800fbb01015480302cd674001e081bc430002c8802a,
  0x8039dd0007e08038082be430005b0800408000e500fa38806e086759b00014c801205949800180212f80004377cd0003203155c0006080025702a3408042af45c400369077300090c9a370027c081140b000148816c087344b000060803e0802e0d09a5c4811205a6c000240805077007a5880440adc30002ebfe83c007e036b2800980802f57000ad8833a65d4bc001405d9c4005a080022d015848807008001eb04e7c8800e240154001008053ef0121ec80c608048b9000390800c086a285000078801808539750000a88012080004907c104801a080f66700053080783b10200018082a235000dd081840806f9b0034f881040800841027ce081180800139032eb0832008001b7222130808e080003d03db54806e08013670074f8806a0800517011c34800e0ae64710000088070459cd8000e080009d0800281021f4d01740800d3f5121c480580805363032c0480ae08000c1080038f01d7a9006c080003d0800133c864010020,
  0x56d6000325b4104003c0274fc001c08009ef21fd1480981ab9f4003a080483d00310880ce0802eb7000c1480d8080da0f00085c81ea080062f2ec90881f202373c01580b7e9c006608045550012688040080092b6b5398806008157c7000468806003a098000208049e101ac2c800c8c804c001e9cfcd0001c142758002a71f70c0054100dac00721fab98006008004d5005ef8803c30780000360809fc700a6d480141b316c001e099386b00001080640800bcb0083e88168021df80008082a1e50001b8807204d2640324080a2d7000314807208002e70320d880340800e6b01389080380800c9d0019a080900804831002d80801c080266f0b9d7880120803a030013ec805008004a308005e7004c05001c0804ccd013d4c803808006bb560ce4802202674801329788c40150080143300c2c483ea08a54670000c080380804453008db080160f4614008c08003d701502c8016,
  0x8000e30f917080a807dd2000040277f80060043b48004808008530ef298800c0823b1b00063080f6080028108003a900693d001292d720003205753c0040081596700053480d8080e20300018c802408000fb06f594803208028f70267e080600818f55000e6080761ecec400920800b892f8430807e60bc9c02160fd4d8006a08004eb1d298c802a0800b5d06828080120ece1400c608027c1075c90827c08002c500a6c88092472e1c0048080204d006d84804c5673e400b608000a708004d5015d6100e413808800600800c25003488803a0825e49000594809c0256bc0032080132d4162d880f608058c1005fa48030081065100056c800a5568a80060080bef3000138802408002e3007320804e4b85bc002a08000b308000c7a0725100388805400022080042502c454804edd616001321bc054000c1cec9c00500806647006e8c801208006852447e0804808007cd02f3f080fc0802e3f016f28801c,
  0x800f6b008c04827e0803d1f00122080c008009230026e08010080f697003000800e0801e130281fc804e080067f09792880ac0800c890d0dd0803808e78000be08005cf00adc480c0086fe4500003c81b808028d9012cdc800411eb9c00260800151263440800608013570d594c801e05d1a800180800469b1e5e8808e0a95cc00180802f83000d74803e01bf8002e608056e70092dc81ca03a52000b23fc3cc003c247d4c002403714c03ec080e5a500084480ba056ff00012088077700001c800a08007cd00604880a808000c725159880080db838000c082cfd1000a00800a0800d0108d2348014045fc4000a82c350008408ba6e300001880423045cc00200808d5f0017fc8004107d840074080018504306c801208030e500a99081081699c0002e01b45c003808585ef000034801c08021b300c204803c08298f300006c809232fda00450080013308004eb021081015c0804e5300f7a8800c,
  0x8026c90042f880600815409000b38804c081a561000b40803e08001d3bad18481380802ce900932c83a608492850002e8803608147b3001164802608000c504fd308012483efc000427b28c00300867c0100012c808608006f700ee7880105e20180020311e18004c0800be900264080020d4ef400400801229018d14801e020280001a0803bd7008df48028dd56bc000208001f308002cf00a749009c06ecc00154080095903b74883e408077d5003d508024080007108a6d8852815fc4800080801849011798800c5914100066685e04004208006fb002fc080220828c130000e4804e08000a31004a0802a0800b930022a480201b1f04003008010f101bdfc800c691b2c00100846d710004748032080094d0398f08036080684d00563c801208023f3000940801c080010d080021d03f7c90008a3728800642d7950002009df30002a0803f6500b16480b417e22c0030080015b08004bd015a05009423e08c0108,
  0x8006bb0403588004080044900ba60800e0801979028ae48046c4f308003e080008908000d30504c501b001f1a400f60284f000280d96e000020911a4003c27fe84000408080e1001c2c806e08127fd00020080b20800b2d63e664800608009a9015870804208011693421ec82541e931c01e002b714010c081155700435c80381706bc001c01a4cc000c4fabec00c60803bd10009c08048080576d0095d080422b0c14001808019cf1428fc80242cec14006211c3f00088041220010815f510024e08005990f914c803c42bdac000a080d74d002028802a080001108004071121654068646f94001862d01400400800a575bbbdc805019b344002a094ae0f000020807eab2aac000a0800be1033810804a01fbf40028093d57900000c819808006a100575483aa0e23d800300802a010083a8804c3b7150001a0801763000d34800a080079f00d9f88008,
  0x2e3ecc003c080078b004c7480061396e00066097a0400140800265370a1482ac11b694012c0801acf000ea482707941d4024008000c1138bec801095f39400321426e800160a89cb100000c80320800be901a6d88058930198007ac6b08400100802573013cd4800c32eac4001e080052700e79080360803c710029ac80184d17d40048125a84004e080119b0fd7e8801a0804207028544800608509d7000208801619c68c001a08134ff0003f8806a0755ac003c0830a0d00005480120800955044e6880300842edb000078802a0804a7d001e54803c0800047a38684801e01aa300048120d2000f003b7c0010a180c04009a085774f000138827c6bb98003ea0887af700009c802008068b100088c804e0801fa5001fd0809c080b657000ec880040802ba9009db08002080c4a5001a74807808016f9003fa48022ac35180036066dbc005608012df001940800c,
  0x8030c7014bd4805c0800c41187bbc808a5e6660004003ea60002673d05c004e0d157800660800a9746dd7c807208002950ac29880124560c4000a161fd000086bbfc0003408017e1003108806008be9ff000018844c0d33000252060e44000a3e6328004809235800120800191643e24805c080011501b05c80100800b5100495c805c080141b00156480f6080015d08001b701b8a90064080b2010005d0807806c720000c0c1f980014080028d1a86a0801e10aaf400b25b848000020675ac001e73d0c000540800f0b3528688078081141f001d18822e3afb1401020801b25002788800a0800097142e54802a03c8a0003e1af674000a05aab0001814b7a00020080642b000820803c11ba48000408022f70aeea0809c08000ef03cac88072083ccb900063c808a021450008009e750005201cecc003e08010b13518908076,
  0x292c80012080050904d0c48006080010f0716e880060304ec005467cfbc037eb39b6803e442ee50002408569db00004880180800167133458802010f6a8001806c8f800100850b7f00025880140800ffd059920804e2ca994008834c734006808012bf0d796c80d81bb09c001c0800e57058e548002080170900eea8800a4d16b400fe080201b0191f880220802b270673d4801444a77c005add4e98000c871d3000584d31c000443e35280052193bcc01ca080411501130080d602037c002c08134c3000434804208002a101a3f880760803a79021894841c0741ec003608196f30001a88040036b58000c08a7507000090801808008c303cea0802a080e79100738c806671c1000026b231e40058081763b000204813a05ba300010080081501083080aa080079d01063480060805d31000e30807c36c16800380800287009b98805e,
  0x8008bf43e6548098080015106352c8504080044305f5fc804c080060703d04482ae39bf98004e51424c001608000437733a0800c0304c80008080a1c30002f8800499cf30003236477400300885c4001008188a500015c807e21cdb0005a080c76300372c80f8080010d01797480300827e9b00006480160538200030200000308001677d8e810036080033500b6ac80440806c67001bec805208189ef0000a8803008005fb003b58808a08009250c7c2c8044083ab5900007c807c0796d40002392390003c13ee6800cc32482000220d16ac000c0ab477700000c80180800373013bfc801402356c000a08001250b7678801808000650b1588800602bfec003803a2bc007608005d100318080261bf74c000a080067f08009a30023a1007808016f7005af080c0334a70004e08184e70001a4804403022c004002bcd4005a081986700010880440800a3d021e3080ae02e39400be,
  0x1b2ac0001a2d8ca4000608000650840808048080968f000ef080340800751013a58807252b1d40036080061f0048d881a41ddff000300800c11005cd08012caff8c0002080288104ac68801e08003b3339d0c80360880afb000040804e0b8150b000004802e0801a93005688804a08180af0001dc808439dbec0090087ca7d00007c80420800d4f00339880360e3f14000a08019330194e88048d48848023c080011b080051100cb01001c063df8002c0803605000dd0801e080411104ba0c80106c58a4013ad80ee001a80800ed5002d3080483b0c4000f808004690dfeb0819208062fb0009ec812a7596d800140691700018080c461000200803a242cdc00da080fc6d0017a8801e099b4c700001c80a001b6240006080029500cb108090024990000e0803e87005ccc800a0dfb000078080025900c450804e0801877118a64802a0808ecf0002a0808c082338300096880ee08002e3009204800c,
  0x6258a4013e0802add01b44881ba0805b25000834811c03200c001802c9e400227b4b7800120805c890040ec801408008e106ba94810815d4bc035a0801f9900dfa8804c18ab900054ba37980012022254000c0d4a3c00600800c314ca6ac803208016cf00312880ea0800137080013906ed150030c5b37c004019368c0030044694000c080024b08004490076ed00300800a750120b480269a44d000220d06a4001e10d4f00060080040f01059080360847bc70003cc8012080346d000fc080ba080bf4d00252c80ce080010d05cff0802e08039bb0021fc804408019ed005404804683484000c00800e351dfc408012080247d04ad9c800e080063d60d58080281b579000440871d070000288078080a65100291880f4a139d000383b7fe006c0cf8ea000220357e4002a2f18e8000e01a9fc0010023634004a0801345163288800408003130053d080d8,
  0x8003a108004c700d68100a208039a7000954806803799407fc3dd52c001a0829d1d0001c0804c08009c701e5e88068620d38001e6a56ac001e080395b027fe080180821cd10000d0802a293cec009c0800c91022b14800c0fbdac00101a00ac000c080004708004d504194d0002caf430002a049eac002e0800e270023a0800e02fcd40010080292100065480320800dfd00230080220392ac0024083e8130001a4802a0800d5503996080300acbc0001408001150f80488028a57008001e0ccf24000ecd38d0002e0831e1f0000b4808a08015cd01c380804ac4cc4c004e241b70000401c9c800720800049080025103bba50068080385304ec34805a08eda6d00002080f61f26bc00660800623005438801e0800d13004b64800c08001f308c39c808201f23000385977a000346a3128000e080b0050065d4802e0bfb80004e12cc540054080179f040a7c8044,
  0x8101bf0026ac802a085daeb000030800c0803a6d0372d880560805a3b00391c802806561c005407c1ac01ac080220300113c828c08003df041e2c804a078d3000460e7384026c82ca2c01d8080029376758c805408008dd0028ec80180806341002214800208000ad939680800413b6a800080800823071708801215e6cc002805d00c000c0cecc400303c308400324526a8002808003d104c24880860c3fec00b294f4b8015e08d5deb00001c802e0600c000380801e0101fab0839606afe401967c318800cc04eae000089aabf000220802b9900f1148042080036d8cc05880260801df5007cb4801e0800089605f8080909d876000a008002415b5120801e16442400a8087a14008603e368001805baf8000c080018d9c07c0805ed978d400b00824cd7000884800c080006708003010a277d00160ae4e0000e0807d39018ea48022,
  0x9000c000803295c000a0805705000ae080240802dc70015d8807ec5d54c00960800aed002af0801803b34000240808bd50003a880bc080006daf900080160800943017604816208002653222f0800265804c004008057af0004a4806208005150a4b58800a08003ad04443c800c0e5d64004208000e38a847880480822a2f00064880de08025bd00584480060ee5c000180295b00044187d98003a080044f00803480c0081916b000f0c80b6080360700bd088094085e12900018080bc08003cb04d0f881c245ff7402803f3144031a3290300054a07858000c0801dd701225080281d7cc000120307440006054990000e05dd6c001e080179f167b88801e0805b4b017234807808055ed0079b48010877524003c04200c001e085fd79000048801a604dd4002a048190004614f0f400b6080083f006ef880180590680118080014b041d18802a,
  0x1c128c00600801aad094ca480065d2b9800360800641003abc8072723fd8003804a8180054080080f005f30807e025a14027006118c01600800da3002fc4804e080028d6cbef8808a01d9ac006e0aa708002a08023090d97bc81ec083337d00010c806a08001c903bcb88030080c8dd000798800c080006513dc10802a083ad9b00006c80ce0801525007480818c0a941930000088024c4856000580800515004590809008197750005d080e6080beb5000b3c808e08013af0c91388006081dfe100198c804e385740014a08018fd0030cc811408040bd000aa48036036ac800020802fb3044ad4800c0800503007ec4803008011ef001aa4802a080585d009ce8800a0801ff3005214808a1753e0001201cc2c0078080064901704c807e08032ad001830801e08003b358223480620800371031930813208344230007cc81b03cc8b40216080181328aea081fe08001df11050c80cc0800737091b6480a208060850010188022,
  0x2c56b8000429d180002403bb68025208050fb00033c80020892d0000a080033d0126cc800e08080e10005e0804085e36000bc120868000c080026b099970803c08069b500d0a881cc080078b45f8408044030e08003c0804e0503e4408022166b0c00080812afd003fec800c08078bf000544802401d074000a096d980008080004908000e333f209002e08009a300501c8044221c54003a75021003383f45e0010808002590cf050840c08031610007388030080089f006be8800c045c00001408005274e63b8801041fa78000c24d32000d20800bcb58826481f45adfe40024027dc4000608b326f0000408006082141f00026c80580801d990c45e480420800151080022309ac810008028570005a08006d90bbb74802416f07c00340800acf00774c8012339a680050080014b00b468802e02c67c0050059d64003c02fe6c013c08000fb00fb04800c,
  0x13fb3000083b4a00000a08008e100c45c8030d2576c0030080062300c05480020ffed80040061e780012080792b000b4c82240800337a640b480400d08b40096084469f00039080680800fa31caec0800a080028d11409c80d808626c50001448006100001f21057080300d8870000c8707f8000e455d5c005a0278c8002402e360028008069c10005a081f8080006dc452d0806c0484c800200800c410af328803c08008336eb2a0802e0800841009d448078080036d8ab2a480120800097045e10803608004eb00993c8066137b68005a445dc400320995c1f0000208018080035900d6d080602f42b0008a08097150029bc8006082097b00061080180fd3a000fc0800a630a1d98803c08285350000b08036080704f00032c803636aa48001048e1d8006eb2b784040c0803d430014c48006a61b98003eaedec4006a97a598000e08003730800407009bed0042,
  0x4aa774044c104a2c004208004a91f94d88016489d44001e080025f069030801228a2bc000808003b9012c74c00a080c773000798802a081518d00137480200806539008164804c08096350031bc801a080848b00528880a0080294708ea88801e08125650000e4800608005a71579808014080017f08002e700f0c9000a050d84004a0442300010080011908002090103b101d408000ef026ce8813a08065a50119ec80340632c4009208d518019848b618027c0801af300d24080ea01b71c0004080253d000dec80ba08008ad4099b0802a080089b011a6c804a08763bb0000388010077bc80050123518010220cfbc001602974800020844ce900047c800a08003e5033a80804e080570101764c800c0420fc006c0800bc31f8c54801e0800067023118801808003fd01bd08808038e088050a080acf1000b44811a0803ed7001ac0804e081f9010010c4804c080045d16cb24804808179fb0008ac802a08017ff010128800c,
  0x8021b300284480d2080163d156a2080241f0e18001a0823eeb0003ac800a08000b5285ff0800e080068527a5ac805a0d4180022225957c001285cf880024081a0c5000590803047cd10006408000297864f8800615e73c00180801567026544803c0800b9b0373ec80420800047036630800627482400060802443052698802c0820f4d000e0080460690540062080031d1862b083ac08000b50c232883b60824697000bec801c0800ceb01a25c806e34dfc80016082686100015c81dc0d7fcc00220801d890059d08002080341900affc807c080a3e10031d480246fb934000e0801a3f0030b0805a99eaf4006408008c30cee74800c0a797c002012565c003c0800fd901d03c807808007b5002f2480764bab1800360812253000a44802403bb8c005408029c303a89c80780818307000114803810adec00360f580000f60807f6d000e74810815f36401f808034d300079c81f0,
  0x8049df019af4802411b20c0078080013301f14c803893a52c004608000a706ad40801412b608003604fd8400700800a5700b25c80660801cc91171808032061d0c0012080254300089880a8035e28015a11eadc023624d498038e08002ab0d1b8c80ae08039b30453f0805603997c00b2080089f041d00801e600fe400f2080899b000320803a081b331000c54800c08000490800083dacd0d00a2081446700225080080800eed3cb900800c0801c13000e088010080298f005f588068a655d8001c0804613005dc080320801a6901b134800c42134c001e08276e3000d888034080023300e9a08036080ca010002dc800c11a2c4004a085db7d000038804208bc73b000064800a899c7000180857c9d0000c0801209f0c9900000c815e0204a00028256d700030082924b000870824e0a15040354ce5abc00a201aa98001c11adb000240c61c800c808006fd00d208800a,
  0x80f5d100024080d2056f1c011c0800e3b03565481020800287ce7b60800ad2d0d4005c080311901f97c83220805f0901ccb082d60804955000fb4800e0800c910022e8807c0800101080010702211101760800be9003c4c800608002d7007c18800608c89c00960800c2f0540e0805408000c703723880340803701004a1080120fb3dc003c0801b4f11e0bc80180803a1f000ccc8012080da050005a080a4449278004c08023a700960080626e2d4400a608001a308002f5017851001a08030d1001f548004052b9c0026a3ad38001e08009490123648010c2b56c007808055790075248020080152917a0ac806c080620900047c80d6757fc8014c0812505000c4080062a4f54000a08000979191a0802c054e7803c00800125080043f00c8f902f2080041b0538d48018080087100eeec801a082f441000080805e080580f01c08c8006350b98006e1f188400523fd6f800080ea338003c080033590e3b080220801655012aa4803c,
  0x800269008bfc80100810c81000564802608018070096708034080014b2887c8808ac3e784002c298924001607329000141a8748001001ef7800aa080d2650028b4803409b73c002a173fe8000e47920c004c0803d030004d4801a115df0000a2b52dc006808021410007dc80060802e93017480802a080f42b0026548006080f5cf0009e080601f846001a203d0bc0456152af0038c0887b33000118802a08052c3001f9c80100a12a4001a08000f155c93080100800347043e90802041ce100034218ad80026680cfc00120803347003728801212c5bc00a00800d5506c2ac806008162a300015c803080cc7c00260805921008e58800c3368b0001602352c000608a1471000078805c13406000100801e71066480801407adb800101709b8001209997e100000c80309a0d940050080060d06d98480180332bc0112,
  0x20799c000811c2e400060800821006fa08016080599f000a8c802c081841300104c805a2b14c8000408005770052e0811449294800240801ab104ffb08152085a13d00003480364263200058082fe3f0000f081020bc9ac00020377f8000c024d300034080ffc70005b88026080062f0070dc83366967f001f2080248503b4a48114216ae400644eaeb40050087ff1900001c809609cc60f0000108016080238f00a6a480de08008590330a880e40983a0004a25611400108831dc002c0255140072271f7000280803d91028da0801808030fb0023d080020808fef003c1c8024080014b08001eb0c1f3540040817cf30000e480260271d000e8245700006c082957b000198804e080015b06005481040800a6100512c800408d0b403d806f8340036083c67100006082ae0806ca100034c800c02e2ac00185c0b24001208068d700fce88052719964026c,
  0x804bf7033f9c80083b09cc00281737cc000812f5fc003608007c30430108006550564001e4dbd18009602a01c01360801ef70872d0803c0801f3900d36881043bfe70003a080017501c10480aa08002f508007b50082190214ab46e0020c0d5508015a03ba9c006c02ce14006634f1700008080026900f26080820801fa500159c801e2872e00060111ea0001a0800aed080aac80d60f5d00000e08a340f00002c802ac318b00030b674900006895ce4004e0811b8100438880120751fc00e40e113c005207a5080072080004708006490788f5005a080008b08001a508a961000601a87401b80807fed006c3480f408006a30b33dc85d8080425301dc54800c08015170cdbec80120803e63007490800420e008004413a780003a353bbc00080c662c00700800b8d015d748002080772d000538802e5e37f4003c080109d0087248024,
  0x8002510273588070079f980080080263f01f388803408000492a3480805008f9c7d000020800a08001af194a84802a0801cf90b6e0880a808104390003d8807a2129d40564442c84006c0800b9947e5d4801608095b100dd2880500802285000bc8801808006df79ffe880465d6c3c0020080041b00d8a4809a27ef88003c08004eb2a2220801808018b30b1c90804a08000c507112c80ca0318780116029bb4007e94dda0000c080362300188880640800257030840800c080056532e248806c0800e8f001b308098080078d009520800a08016d3140c7c80140807b1d0002ec803a0800295080033d0089d101940800b51863db8800607132c00340801a89000d74810208005090800515006db10066027384005012f67c0142023ca001ee02950c016c0801a6b06801c80669467a000960c8f04009c08119a5000744800217b8b8002a0802c9300197c80060800a57002698802a086cfc100002c8006082d8e90001e88196,
  0x800151362a2080ca080005904446c804e02ae7000c80841e7b000160861c03b838000c06fc9000120823d1f00093c80f205d148004c86ae700054198e8800bc4dd710007608000a756eb548156080035503fbb8802001ae58001c08014a10096c08008080811d000f50801e02e3c40018022e8c009012895400100804efb025494806e02c1b8000a080675b011ebc800897c39c008a080380b01ab308040251190009c08001d3039a08801408069bb0214d080cc08016751dcff880ea081643f0002b480f608003a101d4f8853a01a084002808027d101353c80241135ec00020ab6f8006c2b73b000107ee970009c0342d8000c0800653002820807a0803fbf008474802808007ed002f34804e1a730000a80804465048f30805a24408c00680800f0b0115c4805408030df000bbc8010234d140012080667d024e4080300800a3d03b6a0808c,
  0x15bd500112080b66f000f54802401efb401080801f510041048080057b3c002a08110150014c081200805723003400803c08151b50009c8832a0372c40142080df1300015080b47d7138001e08006fb027ce48068362aec001606897000c610d9640020997474000a08002e313f290800c08002330183d88098080991f00362880040ae1e0001e17d63c002c0eacd4006a0f21d80018019ff8003e08000b308000fb801cad0058080629500372c803e080187d0051a082d6080059999eb84803a10de800048080366b07f8f080366e4edc005a052890008c0258f803f608004d519000c81ce02f530005eb01fcc000608005ad6d774880080812491000b3880048994900014056128001608006fd00696c8026c0b5f0009421f4080014080035500bea08040080016f12d620800608008f504c28480300b0cdc002008023350008fc808a,
  0x800175059d1c805e0896aab0000a8802c1830400090080a6ff0016a0835e08002bd01842c817c1727fc01c8080217300080c804e08266570004c080880807e2f006a50807e0800de700f12c809608009ef024f18802aab324c0006080061f02db88800e080462701d1f4802a080b5ed000958807833da180054237aa0004c080115918dae8801a0800d8500ad5c800408000df06528c8036b13ba00036080281b005ae4803c080009519e0cc80ce08003f1041920802a080123727671c8064080013902f3dc800c080334100dc2c8066080cc9b0076e082540800ce3019ca882081a22780102035a9c01f40804c550148c4808208040f900e6b881100808eeb002ff8814249fbe4000208053db002290803008000170f41b0805abb8d04001208018491b230880160820b5b000a5c80383b37ac002204ca28001208006d9a5524480320806631000af0805e29c1b40006894d380036042624002c9e0f3c002a,
  0x43ef90002a242c9400061b8a9000180803f6504638081dc0803cdf006548827a26e8240236793a68002e0a7b14007401ba94000a0800f5b4bf4b0800e222bb4009c080166900efec800a08001a5080023307fff9003601e8c40024080b7290027248018080195100414c80600813427001fa480e6080f4a900093880c64e499c00f608039fb001dc0801e0804f07008c0c804208005b3002800804608011ef0124bc802a4a1f60008cd61018004c0806ee3006ff0805608004d50800943003785006a05d1b000120801d3f00276c800c080035b01629c808a080014b08001af0895210014081cbc70001e8807c08028f703ac8083c8080023b0524908040080017b3e2cb08038080006708000c706b301000a080006505f94c8068080032900d58c803c5ce06400a008e5cf300006c808a08008f5008850810e080848b001b3c8020942f94001e054b68002806b8380036085e9c0020080546b0144ec8058080103d01c974805c,
  0x812a5b00038c800608006d9080cc8803613b844006a082132900007880121cfddc00020801073162e20816608000ef017a9c80060ba7c8008c08005bf007390803a03c4d4005c0801a8702334480100800dff002c4c800c080ff2f003dec800208037a3026d08800406a980001e06deb4003e1a2408008e08002ab0333fc80260801c4b0712a0804002d06000301f1280007808118610018308006083058100048c80422154000074080098f09de6884d8083f457000078801e080014b080051b00d6750020038fd40016067ec0002408002ef9a3e18800c1f84e000ba0806d3101f8fc81282114ec00f6080399102477080180806593001e80803008019ed016ae0809408ab8800ae1c968c00144c0e3401c808076db0001f4811a08039ef00f490800a01b744002aa67ce800180210d8000c080021d0800283019501002c08000ad08000b30995d9000a0801723003aa4802408030a300b07c801e,
  0x801d5309f96c80420800527a9a100801808005110221d0806c0801ec700e29880e4080ae8f0040b080120d49dc007e10000430c6630802608a9e5b00004c80160800259010fc8804e080109d00e5bc80020db3c800420801675000a3c803408074e70001ec8006058b00013a0801bc506f424803a291378022e019f5c047408163250004d4800e08000710376d8800c8349a000287a5290004e0c6d8c0062082db51000050803004a390000c032d98005e0800371006ec480240808dad0001a480de080045d005d188024080047f048ab0800c0800af30057a8802608026ad001b74803608003fb0042a08030b21240004008001eb08004c70158410044856a98004e02024c00484509dc00240800eef03a3c4803408006b9003bc480683ac4fc0270080b25b00bca480ac01d394025a0802d4305692081d80ef55000bc0808e8d00041880660d390400f60cbfc0003409648df0000188002,
  0x80166d02c4008006055bcc004e0243480002080009508003fd038af500d6cdd388001808013931782a88098020a0800b40801ead053de0812a08006f1a4ae9481100214e400b4058d2c051c05d65c023408b40d900004c80160a015800120800337013cd48002020fb0005a06deec003a0800b510b0e688012080139d0f2544800c72120c002404d2d4002a080010d0584d080120802683027654800edc8cb0002a17c77c000a08007c90144488006084edbb00003c8002080035b05379880880801525004cc8800209688f9000014804804d49400761e9b28004805ab28023c11df400054080038f006d78802208001f7181e6c808a100000d81b640856c1be038016808081b300b8b880049d659000440802479000e38806404d94000440809cbf0001888006080b8070004cc800408000bf0baffc8078080b98900150c80380d5dac008808009a900a26c8018,
  0x8000ad080037105573d004e08006556b121881180803a63014fe8811408001c108eb3080de08094690077c480020803835000dd0802ea30be4000c08fa8b500003c802a080465d005da880b608243d700115c80400cf624061411297c002808028810079748056080008b089be8800a080143b00cd8c806608039230004988048080394d0044b88008030488000628ed7c003c065e84003408004b1308f7c80080850c69000044805a080069d0459b8809c0800a490239f0800606674c003a08280fd00009080540801675011688800801f748004008002a50562c88030029f880246085e841000054800ed42cf006ae08002770a867c80240802d650657c4804e0800481076a90801c0806c8f00f438800c0985e0006008121730002a0802c974698001e0801acf146804801608000d30194a0806e9ac73c00f608000ef050348808a0801fff0013b4800a0809ac70033f080240800de50202c880a4124fa0000a081c49300159c8006,
  0x88547700007880120b49e4000261d2d0000408001850258d8801abe6cfc007c0800c5f0186848266024250000610a26c0010080024b006b1c80c608059b1012f1880180332880032080b629000b84826e0902d7f000048801a080094904b3ac80040a668c001a08272b90006b8802808076630172c8803c0801319010ef080c0080007f02bb90801208060df002364805a080016f380dd8805008016e500872880a002de880084080134300639080080807057003520801e08003e50405c4800408003d1015c3c8006558930011a12f84c000608018a70019b0801a081aa070005bc80c60800af111a650808a1b94dc044e02946000ba0bcc94001a385d68002e3fa23c000e3ef2c000060801727081e5c802a0800a99009da0801617cbbc00a4085392f00032c809c37133c01202c9044000608005570388e8800c0c3eb0000a0808c47000474801269f0d8001a,
  0x800c9d0033d88060081d3b900085880388a333800460537b400c80803b5f0217dc804e0806f9d00bf20842a106dc400e00801693002e9c80fa08002410f5a1880060800133096d44807208085e1002b68803202d874002e08002f92629f8803608004bd005844802a080d2b3001d8880d40802033001a008064080081502a318802402aab0000e080384b038b9c800c0a6204010202bbe800b4080077312b71080c6080641500814c800408222d700105c8038080017b0de5bc801c0dfbe4008c0811e4b00061c831c03897c001e0877cc900010880cc08000c5080044902d09100d20800da3056e44805a01ea08019402497000844f37f800180800cf7245eb88018081bc9b000458800a14c4240056a844780034085434d0001e0803c080968f00106880720805a77021cfc809c08000bf0240cc800c0818f550014c4804e10d718008c22d0800120080009d078c4081267c7e5401ae0806aa3011ec88030,
  0x8003fd0158e8833808020e70c084880280c35b800180806ef3000288800808014e306e078800a10d2a4002a0800827062850803008001910856b080666d49640032023e40002a08320390003ec80f60819e23001b8080460864bfb00012c80360231d80332082ec3100050c802a0802a4f0289d081fc4ced080012abf414000808018df1314dc80ae1e7568000a08074dd010ddc80380806011013bd4804008000351933ec807a08005000cc08002c506a9e8812608001bb289ad4821a2801b80030082a335000d08803c080615501c56080660803d1902010c801e08014a103e418800e01f45400283f2bd4004a1ffb280082413ab400480802fc3014fdc81e205f800001e07e01c0214127f2c001a08014e700c5a88082252eac005c0800d2d00316c8010ccb4fc001e080021d01bcf080060508bc000e35fd08002e1df454008616e74000dc,
  0x80030501dcc8803018d558002208040b101488c803c080be6f0002f480063f5520000c08eee4f0000488002839b6c00220800b5100af80800208000fb03140c800408592510000cc801a07b340002a08027c50024648016080006508001370d0bc100960f17dc007408000e508007c3012215001c080d0a3005acc82222de730004e08001b70b7eac80a26a6b30049808083b9001fe08072080027701d19c802607caf0003408116590004c8800edc802c000a0800abd0035888024080063d219450803802d0a0001cac9038005c080ee21000190802a2c970400a6035850004a5a5d14001c08007ed7426ec803e082f5bb0000b8800c11be70004208012530a085c806c33790c0036570cb80046080398b0010bc80d408012370ad6a4803c038f5c00180806dc1013f1c800c080c349001acc80a8080156b1362ac80e208015050424e0810a0801f39012df4808255cc38005c162ad000ac,
  0x80023b0bc5d4815c33e04c015e0800e5d068f30804659274c001e2dbd7800720b9e5c007e0270a8000208001e7024f0480ca105030025ace7a7c006a4bd18800080800449045c28801e0738c4002e0802c81001ec0800e0819c8d001354802a081fb0001c1345f80084083a4630000f080300800de74d6f10802a584ea40002080357b028f48801e01bd9c01e01eeabc04da0805da9002518808208000ad06ee448018080b5bb0001ec801487f0bc0004072d5c004208006a34fbcc080320800b57002294800608005a7014bf0804c080142f025d28804e03275400024291b8004608000711f16ac801e0800517114f9080800807fc90005908070080078b4f443080680e97e0000a4cc25400360805d31001da080680800dc700241081fe3d5e6c0486499418019808147e300026880a0229ed8002a067a34003c08007f71bb0348002,
  0x819110001e080476f003fac80721da9d0001c08616e7000228803008002c5006a68807808000e908001670217c900780800427016d2882fa4664ac00a2249ea0009c02d528002c496190001c08007c95b963880803ae7d8010603e28c01c408214e500056c818a152fd0000c080187702df788008080079f0556a880ca2427b4002a080220905aa208008080266501a590801212e98c009608001518a100080160800a61002814807a08831a700002080340d4cb80056080289f00b3ec83780822951000a7c81c808082fd00ca3c8004080296500be2c801808001df08002b3069ccd0014080606b006a9c8076080052900960080122641bc00660397b000080805e2b00070080280800cb9006e708068080408701bfa0804e0801a110010cc802a0808b13000c50808210b72c00743d889c003408018fd00f5dc8008117284000a05eea8002a041b2c00d205d48000200800abd68a2c082ce,
  0x8021f5020b50804408001e7a979788046093015700003c804808132a10003b480601172dc00180aac7c0044080219700312480c009f5a400ac08024dd082b3c823602b75001fe08189850007e482100c9ad0d000004821c05b244000c0817185000244800a08001af01aa90803615e79c001e163f9800060804577000564805a08001910d86a880200800d0f004bb8807882fbe8008208046a90010bc806e044bb8002e080a43b006114803c080273700806480660804393008c288192cb70e40074080033d080040f01ca45001612660000a8079ad0002a08003fb00549c80020801e13000c6880e8090a980126080b041000c24840a0c4f5800483c2f38003c0804b43001520806c410be8002e40efb4001e080076d1ba9b080060802c77007b548044083423100031480823e50c80038080afb7000ab8801e02369c001008034a502a1ec808a3c05e8000202c6fc0042,
  0x88e59d00010c80600800fd9001234801e0823b7b0013108018b33de00004028e78000c080011b041280803c080c4610028c8803208000e331270c801c0801a7d000d74805a0809f430044b8802a0bfacc009e0801d23098a888046027c84000209538dd000028803cc9a220000408001e794e2b880182c239800381b7378004013ea3800240412500068080141b150ca0806a13982400360802e6f01eea0800e3af86400342326ec001e080009d731460806e080092300227c805a15c1f00118916f20019408000b508001010151b901bc080004708001c903a18102400800265023e0081b008006830046a080040800d210b026880083d4878016808039eb007408801c1df880002a0810c0300066c8026c734e000166e34b4000808189ef0000dc800a08009894ae11080500804a570192d0804e0801d35009d2480100802b6900642c804208022f7062430804e09f8ac0006bb8b28006c,
  0x17f518010c10c200007808001cd252ab08026080068308e4748006d2e168001c130080007e07268400b00801a0303d13c802402768c00f48909c400181d562c001a0800d4f1a2a9080040d0428000c22a97000481cc0e0002408030e50030a8802465bc50006c080ef9b00457881b001cab8009c08008f90db7e0802008003b92029a0800c840428001c080e6c500033080f80800a8b0159a0805235b35c038c080044501ec94801c080391d00c93c805c8a5b9c00b2325770000e08017cb0045ac806c08021130010548018c863cc0004081c495000204807a6305b00012058ed4001003dc2c0044035e3c03220809ebf0002a0802c0810f510001d8802a08002a11797ec805401aa640028330f84003c0801d09002994800e08304330004b8807c08056710080d080420fcd2c000e091583b00001081de4ff6140464,
  0x800d1f2ca16880060836d430006b4801a0803e23019c588046080037700ac44803c65d81c01b2080024b01e8308018a17460000a08012c10aec6c802c08011473ef914800602bf58002206798c00060831d450001c8807809fcd8003e0800b9b037eec8048080217d0bfddc814a08005090d2bd8801ea4530c005234de9800b00be4d803f647c4740064a575fc003c0839ddb00072c800e0d3c400010b2e96000420899ab500003c80440214c4008808084f7001d94822405c3e400283bc2a40012022a8800180800b51003c488038112c18000a080e7df0035348032080006517c7d080121378ac000a1ef19800ae08004ffada30c803c026ba4003813ea040064080142f06b8a480aa2194a8006008119e10011d880220800409037a4c800c1c8c0c002a0804bdd0032e8804208026d500fe048164080908501006482ac08cd11b0000448036,
  0x800a310c6e4c8014080fc4100070c808a07e9680088500088001e08049b5041ea4800e021cd0002a080ddfb001f848022032d78000c080144d0367e0800e080136d03da44804608000a308002cf0d4869003c080035b426b40806e0a66dc070e08006d3bcd428808a8a985c0034080023b080050b00c86500362078a00030039d80002a080e9b9000264804a1a771800167f8384011030f1dc00242f003c003421e3640032541d980052081ec91000bdc802608008e9077f38803a08001b7019e6c8018082e34900009c802408012df00a56c80560469900046089ac4b00002480c809d69c003a0806557002160800208002bd01a8b4801c08056d501c5cc802002e3cc0022080080f4fbba0801808001f309f4b0808a31a1b4004434fb8c04d202d75001a4080c23f006fd88014089451d000080802408009710019a88006080233500507480040800b2d002664808c08005290c7004800a,
  0x812e690004148048080057712a14c8110080074b008a648082091a47900003082060241e400040852e4700024c801808005150156cc802408016072fb7948068080546d011d04809008009a30064f480060bda58000a080a6250007a480ec0800d87001a5c80f408000df39a8fc81ee147a2800a002e9f800a80801ac9180fd880aa08007512adba480c00c8c3c017e08054130184f880cc11fd60004a08000c703b94480240803f0d00a054800609c341b00000880120342d4006c0ad3cc00be080004708007e104ac41003c0804efb003e58808408009c7005340813e08002090f7134800c0c3aa40026221aa000ae06c614007e08006df00363880580867933000048835c08003a930d3a0802409d061100000880220800d3d036324809c080018d152d9c82480805bf3014efc816028314c00f20802947000aa8805208132d90038c4800e028b3800225c742c003e080099b003d2880f00802e93006a8880060805a170019dc8004,
  0x49df74013808001610e25a480ca081f5e3000b5881040802fed06e120800a08005811d355c800c08001c901392c809608009770362e88018088689d000138805a04c92c002405f6940024c2874c0044b8c2c400180801459001f3c8010080012504cecc800619c230000e02242c00ca0801723001680800801e2f0005433f39800dc080038b008010826c288d2801b0080801d001b888018086b22b00003880520800481037d348008b34e3c003408006170125348072321b28002c044590007893c16001ec08ba3802ac252c10000aca29b40054080026514fc4c80240cb244001a036268001c0806989007740801802bbf0001a05dc2c004c0815fa1002934803826ad7c000c0d81040064081d41300015c8038a4ddcc002eb124780012084ca5d00006c80420806f83000300803254c1b401a82498940024,
  0x98fff4000608007792a81908030b0ca90001e03d8b40072088afa10000308050080071f00211081180802ecd0049e08012b70714004a08000c1080015b01878900961820d400b2084c3a50000488476080050bad4ed481bc237434016e053b28000a0800f470012b4801a08005ab003c50801230660400460801d89067c20800212a91c000c080d597006d0480160937c800904ca7d800e60803835003fdc801808028bd049c9c8058052fbc00122d892800242068200038080009d050ff080b8081b101000c00800e08045af00070c802e0800425008ce880083c446800340d01d00044630b68001c08bfb000843ac8d8007808015050072a880d80800bcb00d1b881040805cbd002b60819c080009508001bb04882904940595c000300802cdb0055a0805e081cce7000f0c80420868bd90001e0801e08002951ee22c80120800b47004bc0805c091d871000028803c0928100012,
  0x8003f50f0b688018080049d055ec8801209e224003415404400380943e93000014807c0841b01000054802c080079f001e34800a0800f67002988807e080090703221481b60800a2104ca10824c0805fcf002f5880968985b401261dd000000808006df012a30800616faec0006082920f00024880247e9d700004024078001a080010108003d1033195003608045f7000d788022045654001a0a2263b0000108078080023b394e808004416448002c080033500ede0801c08000c7dcf0c8802c0cdf90014844a60000e65a20cc007e082664b000278801808003d70067a8803c08003ad02d3d0816e4529d404fc0800d4f0021b4809604a550008608063eb0004848016080319f00142880180800161080041901c42900ba0809bf900021c80020820267000130808408003b9100678801008069df000348801e092e8c0032080007f0f39f88004081acef0007e080146679d8000602dc9400a2080130701cec88016,
  0x8089450018fc8012a7dc90006e0800ce304ce7c812a0800427093120804e04b2ac015808013ed000ddc8042089c9000fa04cdf400ae080357d00144080421b35c4002c08041ef00079c8012087f9b100014081ea08005ab01692c80140816d3f0019648048080078b01feac80640803a8700408c806e03a990006408005d5630d68806208002771db47481ae0a363800daa087fc043e080e3c50056d880120815625000314800c0532040018082bd7b00011c8006080233313be8080460335340078083b6a700011480360803ca7007de88002a3370c0028081e5cf0002948020700a2c000a0417f0003002dff0006c087216100010880cc0bc3a000600a0260007a0803c6b00a03c806401bef4002cb20244022c61eb1c019a0aba40008e6ef84401f264cbc000e408003ad01d8c8822a08203090001b4801e080c767000ea8801e08006d90136948012,
  0x1facc000fa7b258c00684c71bc006a0414d800540800be90018008014924458002e4b7044000e08353fb0001a080240800119487fd880121b6f640006080229d0023d8801208086b700f5fc804626e548009e0808ba900049c804608002590078f080480802ddf0a8f60803e9534bc016692cbf8001224534c0018080465d0011ac8060364d7c002c844d5c02683c6dec01e2082040d000698811808001eb13789880560803c1f0079848018024c44033a08027770007988032ab3e8c005a0801511280c0080161237d4002c080230b00842c804008031db04127480d808458d10003cc8006080ef1b00294080140800a210034a8806c08021130032c081380803f6500f410801e080039701fc84807608053f3005a48803603eba40030030714004e082590f000240801408005ab00d50882be085a0c00a00801ad704be4c803008361930006848020080286700d55c8004,
  0x81ab81000da480ce20fd700154037ba801640bb2a000c62c047c002819e4bc000208c779b00004080181243900082846b7c00361e972000443924e8001c08000ef07dd60803e08020ef1129fc80163384a8003e08021d70009448108086da930000ac82aa08000250b7f488050080009d44a958806c0ec66000a60810d110001748078080b0e100bdcc800e080012511418880f4080032901ff2080aa021ea400a2184ad800060802a13047b6c80340800b3f007aac816a080efb300524081cc02e6c80038089ddad000028807c08002cf06e1c0800643ae2c001203e7f0000e0807f4b00e8848094080138715b814808a080020b009558811c08000ef024c8081b40800745113c88803e0966a400129cbdf80060080082708b4c8803a04107c00e62b386801900800a130a9ed881a0089f9c1000058815a0800b5707046480186dbd440056080082102c9788024,
  0x54b67c063608011a7000e8880500805d31002f0880302e4df8002a08b768500001480709b47bc0024088eb3d0000fc80740801bbf0586dc80a8080d98b00136c8010038ab400145753fc003c080044f026ccc802e080112d0031688050530ff800b40841995000070807c0800713006588802c3451a000280800137080014b046ad1002042e6f0002e0212dc00ae083dbcd0003d8822404003001d4265a480040517998009608097870005c48068081ee89000304807829b61c0174082dfad00006481de0d1b38003c0db4e0004a08017d50016dc801008003e5047bec80364db44000561d440c011408261eb0000a4801e0802e37011bf080180800581144700801008016f9000a2080080c98f0002808001c1080028700b581001e0d2b4c01b0128d6c02d608000616f484880b408000b303def0806c01af5800b60935131000014804808206030005a48010080151f005cdc8018,
  0xad07b800241ef3d000460825efb00084c80540800be102694c800c153024006e0801e0701fa68802a0d26ac001c10fd4c006208003550aed28800c080025f73bf40807810f9f001540800e5926e5a880e6083405700062c80a8826eac002e150ab003de2f091c026a0803d3f031020801a6016f4003408012791b6bc4805a08005650276f080440625280078080148d133fe8803c08009350a6f6080a60805c290016748008081b0c002e0800511003ca8805c0802eeb00a910804e0801169046c3c806ad05300000e0b8835b000004802a19d57000040802ce300a5a8808c0f8fb00030080018502039080780bb8200070122040002408001370a0de8800c0802441014760807441f0a80034080074b03edf080960802c1701b7ec800208019cf001420801c080016700d548803e08053c000c142afc0072086ad230000b0800698b864003c080d933005464813c,
  0x80247d0493388002365bdc0078080262900d2dc80040e394c004e0801aab000d5080c010e21000421a9f64002608005ad0724008028573b1000560800b8d00196c838e08003b31add3881204f0788015208cad45000014812408340d300005480c602cf1000f010e870005008140110018108058080044f2628008014147ed8002e081bd6f000ad4803636d4100014048308002a08026cb083a7c801821c78400120800f290054408030080071f0092e080180800869a36b70804201a82400543a819c007c08001eb0ce0ac80140c58c71000004802a59849000780807e29000460803003b5c00024db8f98001c08141a3000540803c0c211800140802e2508f4e0804846f210025808145cf000c2082261560cc001a080004f382520828c0278e8004e081567f00083480120800b3f0599b8805428e2a0000608018b900588c80e00ab13c007e,
  0x800eb76cc864803c07dae40008085fbaf00004481fe081d2ff00011080e49ea54800be03d6bc0122080038f960a78801c080cbd5000750800208034f100067c809a252378001a08003370e188484d880c49c0014cc694c0082082b0c1000348802a08001f30338948006b50818003208c560b00001c801008090c1000e64807e5e8198004e035e7400660a4100003e0801565009004801608026ef0b5a8880308b2fd8010408010af00a5d080cab52c5400080aae0c007e16825000341821a8005c080020b08003590193f1009c082bec5000058800406f690002609e6f49000014804e69e96804440801f51001180819208021850006bc810e0b9d400034021b58000e76472c001608000e90130b0804e08013490266dc8002271c3000280800119035ca0800e084648f0000bc808a08008dd001970800a0802f1102e974807e083fa0002a08003fd00846c8012,
  0x3216c0008071654001008436330000e4801eb24790000e08001f7d7214481980cfd3c00c662a4d8016c08086410048c0800c08004b1aa73488050080560f00104880040804bbf01200084f80bf8b00084084962d00004880420801e1700d01480ba087b21d000090813212096c00080dfe340010051aec004a7c91780006084483f000074800608005b396ce90803a17ba34001a08002d708acb8801e40aa14003001e13c001e660430002e05d924002c08107290002fc815c500a8c00b408000e30261c4839c080048b1e57ec823401c45c00060800dcd0378508088048e4000a21bda7c006017949c0060035b8c00248486040048202494003208019a9016340802e0800ffd058a4c800e080006b080063d02a449000a15ff9c0066080249b0017b880240804e190122a0806201d9740052030b8800180827a270003a8805a,
  0x69eb48004e08081df001ccc8046080033b008c4080c04242c0003c0b527800a808000c71084688014794830003a051f54004a080071f00e2888042d12234001e0800f431089e880de069ca400be35457000440800dc702ea1880f432e0e0007e08001cd01098c806c0805e1b0113ac8032080008908002bd050e5900040800cf7027120805608066b5008f24807097d4fc00da0801de101e2208018225c50020801c9e003da08011c011224fe8800802012c800120eef24004c0a11fc001e080022d0080d0807e25542c004a08001d302df408018080214f001b5080780c61a000be0801025014874801e2783e8002a65a66c003c08013692b79c4800e06b78000ee0800737cc2c7c8026080009708001370287090048086dc1b000068803a08000df08001b713b12d00865a31b800720823a8f000fd4801e210d8800520c0d8c00200806a4b0015ac8034,
  0x80c577001fbc824e08196d50000f884903efaa80002d38cbc00100805a170026648006021dc80054080271903f240801a06904c005a080013d2a0bd8800a08001070800293031c15000e4e147800a024cbb8001e0801cb7018c0c802a08005a70fc738802072f11800160516b4001a20c0d8000a0800b2306cf84802608009490020688024080526d0003b0800608127250001f481060e4c480020042e080460abd428039e08499bd00017c807c08cb69b000024804a238fd0004604ce9c000c1e3a5c00680801d2100169c807e3c08c0009008204d90000e08012105c940028080220f02eddc806e060fd000580493e000020800cb900121c80b23e0f58000c08000951ab0e08042047fdc007448fe9c001206c29000e202e77c0042080051b005508802408008bf19e6008104084a2f3000208813608860e900003c832c05249c0066,
  0x820659000140803c055d48025646167c003602cc10025a08c6c7700002c809c080246700125c804806400c0034ad4f0c004e09cff00044185a8800180808f650005988094044af00006023ebc00200314d4000a08001cd009c90802c0805029001d188036137a1c001e0ea9500036082cbf900013c805a0871cdb000130801c080010d3c5d488002037a9c000613c2c8005202efa4002c08012d133baa4833c04918c001c08009ad00362480c00809acf00017480381188c403d6080003dd3eb408002080035500556c802802829c0012080730300b1a880720903c1900002480860800c6d01005881540668100020255fd00004083c4030001088006080b11d0086c48002cfe0a8002a037c84006052bc8c00580800fd303eb44801806a2cc0032085600001c0ff7f800c0080263b00f6788074081a07b00106081c6,
  0x8e98c900006080324a9144000a0804531006048803802823801060800da302699481e8c6b1f4000408008f502856c807e08004fd195c48806e08001250b947c807e317440003cbf38480010080359b06a428802619b4fc006007335400d8080f7bd002224849e08001a300e7b0800a89b1f40026372670000408002dd006bb8804209335d700003c8018080e98f000d148012080043f556e908012081c2dd0000b4807a0799b8002808000e90800259014cb9002a080071fd2b184802c01f67c007c1edcec013859b11c0224080c4f10038bc80b2080105104675880805d0d88013c33765000cc08051f500c3d88018040ba800020d9c64003012259c00a008004bd01d3f480fc08000a708002f90288e502040adcdc00440801b41001d5c806608008533859f080122d2c0c0040080003d10000670a5edd001a0a6e6c7000008805a080115908d844800c08001fd0c2e0c80520801aff08ec688044,
  0xb68d34004a10c24000361db82c009a7031a000260800a2100cf1c80780804b3b002684800c080013d8778c4816608002953db300802c08cd58000a0800bfb00717c80080bba485000004800c029c44005e0800be9110730803e31a0ec005a080753b015680816c0800b15171a68802408000610497a0808a6d5c84024e080ade700355082c8040560000e0ad64400040baabc006003cf6c00542adb2400060805cbd028ea8804a0803fc00820800bb950e9b08006059ebc01fa0896b3900005080de03f3c4003a080dc0d002940800e01d8dc0006080014b0932388016cf63b40038227e0c007e95090000280801bd71521f080140808423004e58802e080035964c224803c0741e400c67c74a8001a0ffc04027c0800e090e07f4834c0fc84c00321bf20000220815fa30006b4807808005176d0c8c800c080555100459c802a,
  0x8002d7009d38801208001a50b10e48008021ae400520803a1f03cd20804853907000420473f400060234c0002408067ab00bdd8802008000f1033b1880124ce7e40022080179f0021f0803c0801d71008fb880300971d73000018800808000651d3eb88084094549b00002080160800bc300786c803c08030ef0055ec80060874de90000f0804e0dd2bc00024f08d0016c0800f430124c88012050184001e0e578800060801949083ea4800c080dbad0010a4803208021e9111c50801c08000c5076f38800208012bf01f93c80220800d010064b0800e48fd0400221b393000240800a9900487881589b35d8002e080018d01a94c801808c96406c84ffef4000c0801aff001cac8034080127908b764803001cfd4002a0802e1901843880c82afb08001c0800cb5006ea08066953c04006e080149f01f0d8801c080018d056b8080360800f310035f4801a48ec20003c269ff8000a,
  0x804ab1007d5c80240813129000c44802801cc14008c080991f002954802a0812f490004788010080521b00064880860809caf000754800a72fa68002671eae4005e0800bcb0bd0c0800e0801b47002a5c807201e040005a08038d500272c806c09215d90000148084bd2564013c080136707baa4839849984c00c0c64c240136080a24d004b7880720800a6740863c816804f7ac00320fb080007e069cbc0034080481300c05480120324d8001408005bf0153b0805a08007130515cc80220803c5b04513880cc080127d00e7c0803205e8dc001e0860ba50000e0801008025cf001080802c0801ba7000cb8801006fc1800440801999003680815001d3e00040080038b9eaae080080800aed004b5080360802773000c748076080233502413880120800dc7007e5480b60731a8065a9e14f400ba08005db002740802897edb00060653790006603eafc004208249d10006608054,
  0x80025703c9b8800608136330005ec8012021d48002e0b7e4c003801b10401b608040f7022b40834e06253c02b608030a3045d68805a0800b1b002a9c8050185cb400660800133179f9880d8479ac80018129638006a080398b06633c804e08000a308000c7d9be890018036a680024150d500002080090502a4f4801208047170006f88006084b78b0003dc802e427d4000900803acd036c60801e0b7b64020408091d900182480120800593253968803e1af66c003c08012c116934c8058080105100b814842008006ad002acc81fe949ea800300802b7b00127880380a01233000008802a27714400ca0800305088620805008001f708002e701f601000c08003a91cf8c8805408008330178c0804208000e50aefac801e08b9e85000080801e080153702636c804c979adc001408002b3005654803c0e7cd400302995c40066080357b02e220801c163818009c081fb7f00021080180832aa3000540801a,
  0x80022d04d1848018080050300dfbc804208000fb027c18801e27e46c00a804e6fc00ae0803d0301215080560809c2b00031480cc0276740264080227f002c8c812a08002511f0a70822e18b06401da08014a102eda0802c0b0a619000008800c0817551000550805408155830000f8806005f168000c0800a750a50b0801227264400b457b85400b4812fcc008e20b320002090dca0001c2883d8004e08018c710faf48036251e200018080b52d000cf080b608003d74dcccc8058080433700339c856008054fd00db14807207b65000d608015c100255c80b4083a53100023481b008a384001e025980000808001cfd4a8b0800c080015d877768802e0800c070049d4806e080045d9228e0806408007eb022a88802c08007130061008046080022d027ffc80ea0818ed5000120802c08009ad010e98801c080002b1374f080200bb270000a0801763003384807e08001cd08e140803e01bbd4004e,
  0x8010f336f8c4803c080243d03597c804208001610135608018080078b154dd080ec08003e575b818803004c4a8006a080721100342c80120804e9b004c808042036fb4001813efb4000801d54c00520802d4302b66880242a2670003c2f2f98003e0804cf1001fcc801808007b500de7480286e478c003808065a50003d480280801bef05fc94803c080051b347a9c802a080024110d850805664afcc00f403aa4c00bc080035b005e24802808054c5002f9480720808baf003a508032081ba401a801a64c01c2089b57b00004881140811fdd00021083c8188d20003008078e500104080043eeed8005008009a300753880429c6c4c001e08004271d04e8800a0876d0b0001a4815204f82000640800083cb31d8800208002bd00814c804e0801e0b0141c8801838e808001006cf180068152ed8003404eff0000e0804409025dd480180808335000a248012094340000a,
  0x80273500a1ec805e08041350005d0800e146fb4001c122ab4006e3c7b20017219611c000c0800f5300153c807803b61c005c080f74f0000f4800a28c938015008018d90125e88026086f5ad00004c80480706ac006c454f7c00402f10cc0008b4472c0036089878500006880ba085317300008c80c608008dd0035a8802a080103f00f17c8334081fddb00012c82c00800a610497e48064080006d0e5f2c8036383988006e08045d90083bc800c080b33f002314803a23b140002a5a3e1c003e11f3b0000a0878aed00005480060812d2d0012f0801408004a90104d88006082e3df00089c80100227f4009866ab14000a07da18009803c6880006235c94003601cfd00054c74d28014210b5940002a90fa0002a4d986c00d208870dd0001288618bd54f80114296e90006c080018d00dca88028080fa210007388006,
  0xb0148c0032080075701d0c0801608000830350348048041994001208d72001b2080010f08001f302640500064247300072845a4c00220801ef70008288024080024172ed008042044ebc00480933cc003c080037395334c8042c920d0002a080013d00e1b4802c080093500223c8064526af400383534dc008a080ed1100042883a80342c801f801dac80010080011b1ac3e880180805683002838802a083377900012c80f2d4147000d0080283d006bd0814a08000a70251ac8014072d1c005402836c002204c5d8012808019a90756088094080076d0033308006080f01d006a44805c0800c6d018fc4806608000592fdee08046080011b1517dcc002080015101b01080220800dcd0063b480560804db1003e2081aa13c84c0166082440000c031a8800201ba3b8006a0803d3f02baf480500259fc0154cb8524016e0931b69000030801e08091c90006e48014,
  0x802ba5000a8c81d608018ad07d410807c0809aff00079880440803f410011f08052ba210c01860805d17013d40800e28a90c0004080070900f90c80020800b4700a2b880b416fcd000040a8648000e082b44001e0800161157d5080c40800685207be8808c080034708ae50804008021c7000bd080e410939801b2080201d006aac8558081d8550000c4801c0c0abc002a08018a7003678802a08016a900cdbc800e481dd8000c080040900c1c0800c0800d69001988801e255ff400280801a2d000a448006080004308001a5047eb100185cdf600084080074f00577881a00f4ee800ea0836dc70000a48018097094000a863a00006601d2a40012021f9000060ca704007408102370006f4807808010f1001cfc868e080ae2b0055b0804a0805cbd008d4c8042080377f0037188036083213700007c801ca7c04c003c08003f501a25c801408080d7000ab480342eb18c00c8080116f504d84804c,
  0x80055d03aeb8800a083e2eb000114808c530edc003a186f78000ed270ac00300275bc0010080118d24189c80780810777000234814c0800b510e47b480361bf778008a08901ab00005c803c1298cc0048080f94f00183481a408013450131d4800a0800161013ef0808a0aa82c0002080958f00ad08800608bccc001608042b50557a08038c21670009009756bd000010827c0b904802680cfb880008080281f00b5788042089e02100001c804c0801c5500af44804e0801093001500806c08006a102f23880f208036b900119c801c080022300a5b480480d3a3400023109a8002801e768002408001fd0140a0810e12663c00120865f2d000120816411aab8017287cdec00600800af330ca14800e1ae138001ec055fc00049a449c0050635e0400b8032754003204456000100429c0004a08bd29b00007c80b4068cb40094,
  0x8005fb00319c8316052620003e3a3564003c67c4e400a6080022d28ce60803e03dd9c005208005950f6e4080026e8f3c005e081497b002a00802c0801e8f0056c880280801951003288800201c65400040803dc90163bc8018ce2824001208002930e4f48802a172efc0060080534b000b9480f609b9fb500001880c8086e21f0000888040080038f328a58801e08002f9b1930c815e55c810005a080def1000e44809a081e99b00010880a2081604b002f0480140812839004714801e0800a85a953a0805a08581750002d4802408018a7000f14800a08007bb02b6b0809877f26000880e6610030c07966804444c03b0001428f9d8001c081e257001a10800c089b9e10000788002083bf57000314805808061b5000c6c801e02ed8800680e393800d8051158005e32ada40014033e5c00060803feb003db8801863ec08004e08024cd0006748006080019908004b100cc410054,
  0x10ebec000c1842dc003666358000ba08044bd0036ec80181f259c009c0800e17271744809608060df0199d8803c2fda0001a218594c00240b745c00426f24300002090f7c00521d0ec800c808001c901b848804c514e6001741764a800ce0800373099044800c080025108003b30182a50012080010d08002ab0adae1001008000b3080031301df410008080597b000d90801c2869c8007a0808e7900050c80e408002f902650c835a08046810014d881420800b57915b7c80624ceac0000a215394000e8288b000462113ec00300800097855d2c804a48e390003008179ed00049080d208006bb41e144803c0802a650298dc80ca0801163001c8080920b1f4400fc8e513c008a024e50003a080e3690002048006030630007e080048b7257548012083fba7000150801e437afc00540962b27000024804808000c7092394805008de24d00001c80d65edc7002d2,
  0x72c73801aa08024b5056c348008080061125442c8034080035f08003fd00ea9d002023eb2c000a0800815059b38803808070f9000a48806002f18800400800e57065328801805f628000823dc28005408024a104a090806a08000712b5b4c80320575080058080006b4569a8811a2138c400c0a93df403860821d15000368829a08075070003d481020800511553eb0800c08005d52329b8805a631dd400900801f7b000754802e08003fb020c8880180d81c8001808001a308007b500d0c9000eb705e4003c08006f103044c801c08001b101da248002080ea710065c8800a9cf384003e06656800ee080baf100027c801e080ed79000f90802401f4b80060080089b01a4d8800853e83802a4093b2ff00003080780800301b6f10081582127500016080017b080017f01479d002608008a5002d38801c080041902616080364f3dac00b40df11c01b62c4ba0020a08234b9001134807e0800239080025900c5d10026,
  0x8001330800407029f35000208051df00037080180800751067dc08004081790f0010c8805c01c7000012080c0d900329c80f0506594007c025df4000c080922f000204805008ed6c03c008adf7d000044805e081b70006005a510001808012cd0352e08024055ea8001e02843400428e3758006c085d01d0000c080240803551007d88808609133c00b40802f0506751480c429c814013a0800a3106cd58802a54eaac0028a6ef3c000c0a5e34007e080bce10057f08042037704000808eb9310000348016438bd000060a76ac0050080399b02f9cc801c080026504c2548002019e3800660285c4004e0c56c00160039600001a48c2e4053201a5f800420818a9100219c809c084d91500012c803e682fd000300f5410002208046a9001ca48032080a6490078e8800601cbc4003c920c5c00660823a830000f880e8,
  0x80035908004cd00da4900a0d2b1a8004e0296c400560800e8f0286a080460803ae1003f5481ee368df8016e03ec44000a0805bf1001f388038080017b1c07c880182a6178009a0800de5008f94802401c80c0050153064007c080baa3002eec808c04e35c01c6080b2b700021080300800fbb09cf90817a08005514196c4811cce46c4003a080006d1df5b080681638a0002e0a602c0036080746b002088807444ed50003c080db43001a68802208003c711ec74801e01c968000e0800025080003d46636d018a0863c8900019881dc0800b2949c81080600434b00006027c2c005a080c9790011308048080015b047c008498080017b0a3c30818c082e19b000088803a06ae24001208001150292208018080109d01071080d20803d73003504801808214870000e480360b87d0007a080141b005c2c805e27030000ec16a6c8000aa9803c00180801253002c64801e069df8005a,
  0x53afc004a168fe8005807a4d8002608c8afb000014835a01a91800242f407000221990d40108080015d2267648006080281f0111f08014080136d0094b880360802d890164e4803c0802a1d04f79c80640801fe10418a481920803cdd006138806c0802dc5000de0800608a628b00009c801e040f08001451e990008412a778003a081cdad00033c80200803a27001bbc801608007c906dab8815608030b90024b48030081ddfb00075c8060c59a0c011c0c6998b00000482c8036c240096080f821000198812008001f3080020b0668b90006080a38700045c801a0804be5000b488030489ea80042080109d014d64800c0803659028744801208036370010d8801807191800822108c400444f84f400acba959401f4343e9400e426122c0018080040900f1848072089819b000070802e30930c00061dc29800660be89c012808022e50055f4809a080026b0184f880f8,
  0x2565fc002036181c002e081985f001500804a0905a4001e0805a2f01d4108058080035f00e8808014080059500d138803a08411b90000cc801e5a2748008c0805e390020f080fa01c8e400240800bcb0179dc800e02a0c8006a1fdb5c0054058adc004208b6e5d00004880440834993000070802a0801eef0ea0ac800a08050770003d88054080031d1451a083d808005a7100ad082240808acd0010b88028081402f0016f881e208012b51e929c802e41a978002443be70000edb787c004c8d23c4009e080015d064300800608008410a42e4800408044d7003a74805c08f18eb00002c801e08350f5000328809009c2bd7000008800a2a7fd4000e08027b900e5488052a3ee9400620807e9b0037c080700800851008460805402f47800560a02d400960883c5f000020803601fbd40228080264011216b900001e6e028c001202da2000e47fab98001e,
  0x80244100d2cc8090080036d04953c80d20fad4000860e8664001e08745800160d1fac005403e28c006008001eb289194801a0800cf18854f08054080260f069e08802e2692ec002604aea003e408061b500bc78802208021c1000a448096080024b4956a8805408047b1003f00801213068c002c080155f001184805a08074b9000fd0802802088004a6080160f0d4ec480122718b0005a080047f003904802808010c001e04f8900012cd33a4005008021b3006374803402c25c00240800a310452948014033c8c017e23cd7800bc021a4000040e81580150127518005008342e9000088801e0819033001c1c800612ce90008a0823e9900038c804606f1500014643c58001204fbdc00820210c0004e038eec0090096e66d00000c80440800c9500166c825230f448009408001070800347014c11011008279d1000430833a,
  0x84872d00034080be0e4bdc003805891c001601e198001a04099401f60800a7b0144d881b627795c01da08077ad005e08805c0803a15002c50801208009fd001d6c805812cdd40008a121440004080233309c12c801ac17e30000c0801499000c58804e0b18a4018008024b503451480240801d6301708c807c16884c00481af45400260800a39003f40820801c83000626164e4001e3d13f00036080763300b8fc8040080d20d000fcc805c19387c009a063528009e14539400120507580004080227f13dcd08018080011b988ec0803c9b0388017608010690016dc808a0894bd1000028824c4922b000520800ec3002364801e0649b00048258240002a080007128e7748054080d67b00231c803808e5a9300001c818408aba9700006c80da0d2fc800a008004eb0047b880a80481c8001e0806c5f00ba9c800e1abc700016,
  0x664dc400da080041b00385080100800c6d7762b0801a024004001608001f300a890800c2e57f8000808002396d9ca8806008017b90f515880160806e0300f3fc8020072eb4000608022db0097708006044e3400a6080024b8d8358805a08090b9000294800806e15c002a0da3e0005a04aa74012a136c380086080032b00c1b4803a022c6800d2977d54003202bf7002880ab100027a080102b3653c482060800d4f062c00803008baee900002080100ee680002c026218007c0812faf0001b080440801147002828822808025930935c880700364f8001201a7cc002002c71c003c9299bc00100800fb50016bc80023a0ec80016d7664c006008059f30298ec8030080050384d38c80b008121b100167c80640801f9d0008c4831228c260000c0852180030116fe8000e08d01630000348126ab8f00002224f534003e,
  0x80229100198c802c08022ed04f3c4800a1c28a000120800bf50169ec802052e1f4005e543f00001e08000350703ec80424dc340003c0801a3507cff8807408007db05aaa0802808006d370c8308030083742100021082be08c76c0048080046307e78c855208001fd58e48080080ecf50001ca69488002c080031d041060806008403ab0000a0801e080008908001010950ed0046080008b1c8b5881100294580030088e92d00002880368c1b9c003c080e0950028cc806c06a9fc0064080191b149514801208005bf39d7d080020803cdd000a04801026321400f20a21e80012080199901aaac8028304b3c000c1149b4002c045f2c000616eab8001657af7400080801a51004f24805a20faf8002a080107302428c805a0c44c000fa080f7ff003d7483aa08000c120000881c0080686b0002888344423a30004606777c000610105800500825741000118800a,
  0x810133000798804208025cd005ebc80320801b050017f080427ad3d400160812d6f0002a080e6024afc039604f3a8015c01c0d001960801ec712e3f481340800617013d2c8024090d0c000608002e30150f8800402b680014401e8280032c88cac00c615600800fa3dc854000c08287570009b4804e9cb760008a035064001810b2f400080808d01001964800408001bb0fd6148008080254301b8d480100801eef04128c806010dab4001e08194db001a58804a0804c67016ffc80462491c8003c10a1c00072100001f11febc81460a15f23000010800a02a9b400203431a40022080065b29a1988008081181b00014880821104fc00663fdfc801ca0844ff900004c8100080026b059cdc807435860c0468081435d0013548060080121d003194803c0801b910066ec801e0610880010917118000627b244009e0804dd70047508052,
  0x379c14002a983cd00044080b435000bc8804c082f4530000908194268b28026422a06000c008013490c7ae083d208001af1b097c805a080521500a5c8800a10000133238a4804a08002b344612080f60802e03000884805e0fbe08001226acfc001e0800e3b0019f880382c59d800402331a8002a0803853003d5c8014087d42300005c800a15acf8004408018e5009df0800a08022db0012e48006dccd10001808006f7014340804e08003e51f485c804e0800ceb022548801808019fd001b78801e04335c00480806ae700a65c80c208008f91a9cd8827c080cf190002f0823e09431400e03e61ac00ee149e98005a0801c8d000ce4812e0ac1c89000008803008004d51b3668800a0800a312157b480360801ce10009188080083fb5f0000b880164049c400600803b9f0534e4803c01ffa4006e080cbb900359880822df564005c08005e701c42c804608002cf018c00802064f0400004,
  0x8504800307574f8008401eaf0001e08018c10038a4807c081160300060c81d06e8e04014a080030119c2b88406a295ac00560802c350082908058030720001a130174000c047b94001e02edd80096080001f080025f15e08d012608000ef080033503fee100100800d2102454080c0080003d08006ad076441001208015b5014b2c801208016b50421c88006082824f000aa48032084a5e1000058802845afc800380876da50000288022080366d000cb4801843d5bc006608020510e48b880028b1504001e087d9390001888084db4e400348743450034808032b7004c60812a9b47140012080019901795880120929e9b00000c803603e268008c08029e90591808012082036b00175c806c07aa3400280821b5700039c8054080071f0b9004804208038d70010388048493ba800020a3dd4001c0803eff01881c803c10064400140800511025fe48022020178008c081286b0002c0805e,
  0x1641c804d406d2e0003a02409c000e0801de100b470801608062ad000594800608157b70002588018080037303d308800820b5c8001c08002c5388920805c087d6c30000e880347c374000b40800199065718801a0800be13207bc8022d532a00008080332500ed5080a008000f104b27080782095200050089c4f9000080802802dab0000616545c0056a10d28000403fa5000ea02820c000c064ecc0030187bb40026121ad800849a8a10004e0804fdb00193c800402ea64001e4ff2f0052208002a533996c830c01dab400720801cf3004ad08002080031d00c55c80420257380048685a68003a0c1aac001202400000847a398800020800119013f7c80a60901333000018800c2e88d0000e08006ad3be934809608013c30726f8803c08001e707c4f08018080594500076080067db264002e1cd5680050,
  0x4d598c005408008f902166c80480804d0500549c809808008efc8845c80700800851d08a148258080291100488480fe098889700001080a647922c01a008000d301354c80483193e4003c08254b100043c806408002650229a48006082d47b0001c8800e035c5c004e08006ad1e1310803601a0b4003608000e908001f300fd19025e08004d507c234800a0800565c8fe988072080064701d3dc801e080061f078cd8802c0813d810001d080d208065710013b4813208001af6673b88304524d6000a4080092b07acf880040453900006959d3c0044080083f014b648010080078b08d24c806e080011b012680801617affc00540800dd323a594805a774a6800260b9dacb000004804e080006b080015d2396f10052093d2c003c08002d70562bc804e080025709265880e408000c50f4b30803808000a303b020801cb49048001a083247d00005c8010035ff4001208b950001a070d44003408000530800067030e1d000e0c8c680438,
  0xc17e88034c0801a2d11c070800edc2c14002838000039a0b0c80740800757011d7c80420800da3428038807008007ed00a9f8807a0803bf502cf3c80a8020174013624430800d2080981500645c800208008f901c460806009be600016080089f006eac80440805e21018434803408044db0014048098080c6b9001bf4805a5b5ce000c404b258006c0f51c0004215597c00ba568e48002630920c03d6184e30003e0803a2b0006148028080023344c6c480020a130000c40800c25039198806c0809e27001ce0808c08f845f00003880103353b800322b05a400126200e0004c080283d000b8883bc08038ff000c5080180800241076fa0803c080038b080051700aaa90042080037300df4c804208746000280800e710582f080020ba1dc000c05956c000a0ff660003008005090572408056080df2b001a6c80780bb2a65000004808e08001750279488030023e680042,
  0x8003fd30ec1c805a08006530071288006087119100003c800e266660004c080004908000710faa29000203df4c000a0801945077310808a03c6cc003c0800de511f1fc80aa080254b02e270804e08096ef00070c8046c0e088002408003c71c9f208018a8d2f0001a0800107080010f011f550004090c840054080d8d7000174806c080219500c684802a08001cd035a6080b40800ad9079cc880060802a010374dc8158081981700076480ee139b60003e084e84001c0835419000564805408017bf00108c803016d9dc009c59681401fa080019106ed68803c0800c5f007180807c080057700ac68803c567bd001f408009710050a880fa0d4eec003c34cd7c00b601c7500064081ad3b0012488008053e780070080009d080030507fc39001408015cd00203080900802b33002930804c0417a8001809b35800860bd70c00420b331800dc6a47c000ba0805441006fcc802c08013672ae5b480f6,
  0x80122340982080a60800683004fec8030082b6f3000b4c80020805afd0087508022507b7c006c080a2a900024c800c0811bdf0002ac8044404384000a323a600140780da000d2538bc404b008249a1000284800c14262400100809bc50004ec800c04506c00020800e95089248809a0e13240020080686901299480b801c70401ca0e947000a808009490024408078075e90008208002950e97b4801e0800283281a908012080ee4f0001748038052874004008026690569ac80b612fa700130080e94b000330802c1390780016080042d051414800c301d6400500821f650009f4805227c21000120805c0b002fc4805c6b8664005808560a500005480069c8c28002008085cd0002a8855208003cb0e49d4800a16bcc0001e6aec54003208011a7010be08052080116900ca5c803241e2e8019e080013d033304819e08001af0b3de080340c7a58001e,
  0x67d7c80190080087119f9f8804208001074a17a4800cadc58c00300d878c00540800f314984d4805c4416c4009c0efe0c00a80805f1100b3a480e80802dc703c56480c66896b80104022fd00060817930002408001fd03b2b88004080006709804080541e7038000e0800377008e6480ee08001370100e0800e080317f08c60c809a5dc2700054080035b0ac158806e08925b700001c803c1eba6401200801231151c9c80e40804855002c3c81e408005c903c3cc80480811f890027fc801a08000df080010d03124100040bdf18008c08002234a0260804c08086a7000bb880a408016eb0095c080103139e0001e080138b003e94800e080006515b6188028d3da480212080087100f584800a2855400092081688900044c805e08593950002a080a8080015b00ae9081e608008ad18e1848146080036d066f68803635ad34002a548be8000c8c2a20003a08190f30000b4806208052eb0072c88024,
  0x80025108003a900e6c900040257a000060b985c00023b9a5000280800c0b006f008006080080f00aa948018081bf3d000b94803241eb20000c0801d4110b65880ae95479c004c082367d00009c801219e45000240800a218ad4888018103d2800800800c5b0216888016080745d0178ec803e0230b0002e0800371095d6c808652a6d8001e080a44d0021bc8010080014b061ecc803c0853c8900003c800e040aa800c4080561700eb5082de0405d4040c74b65c001828250402fc8008840010321aec00180a23e4001a0805ddd008e70801208007d3002bdc800a080da5d003dc880140800049b91eb0801c080092f00688880328faee4003a080019908002c5008c41000e5aee7c001030e25c00ea080079d338df080060800d0f157e24800e08015f7000db880100803a8701a8f8805a0930c5100002480320801ab900be70801e0809cc100079c800c20707400700801ff30025a48032,
  0x13a6c8002a0c3acc001c08000611c99a480b42796240002085324f0001a0800cd46fa8004c08013eb042f9080c0080139d0144f0802001ff10002e0838bab00021c80180801af30e49248042080003b0b94608036080116301616480960802c77001e48813408df451000020801c0800fd1001248803c082d0e900069080d408535c300009880de0807d1b009824833a080061f0065b8800e08024c50c5b048018080335f002af4801e0f28900022d16d24005a05f26800f8567778016608475bb00005480de080004908000650448e1008608073610017248018117c1c00486ddf4400be0800b8d004e48807818de1800660806e750011f4809608005810188108042080d45f000b94801804e75c000214ce58001212478c00423d05d0001008005fbc3acb08056080045502c95c813608001eb00e448806c08001c1025500810a61838c0012080122b00195885760a58fc01c0080029301e234807a,
  0x85a301000238806abe4fc4000c7426d4004e08002d701c1108048080008908000b30dc2c1000203b884001e080006108000fb050c0100220800175068a3c80ba0800469029e0880380800b93095a38809a081052500039c803c0848c1d000174806208006839aeb488006a1c46400060c70f0003a080036d00a92c802463f5f400740cb27d700000480f6080024b007e4081bc0f2fc8005a080300d00155c804e080015d080022300fec9004c0362a0003c0f0c780020080009703c9888004080062f150a20804e08c3a09000024803e03d958006a728724002a02082000320d810c00ca082c77d000198801808008230054a8801a21c7c4009a08002a10939f0800c08028070259688066082b10500063c803008ae2470000b4803608009f765fbe080b403a2a80044080010108001f30172910186025834006408005090b54f4836e080017f00cf8080ee0800a670ad27481a608005e709afd881a808000c1c3a038800e084969300005c802a,
  0x8001f308008270089b9000c08215470003f0801e096c06100000c802608021850dbc3880160801f0d00393c8032080f925000658806c08108cd0001a080480803cf7004ff080101bb610000c080352d0007688044052d50003a07c74c0090080094900183c81e808000130bcd7c801c08034370086dc800667f2d80032078d6c00b8080569b00432c806608006412926388062080552700cdc480603b566c02da2600d0015c05d97801e608002093654e480b40817a1d0004d4801a063c500042050e2400300230bc0016080048101cf20800808b7d0f000070803491cb48000203fb84002e037788003208008f90043dc806a08d4b090000308032082be2500056c800609a420000a0c669c00a4080036d067f64806a081fccd0008708018080001d08000e3683dc100a40801fe7011ab8818027aa68001e31332400280800c910e1f24821208002bd080038b0243e9045c065e70009a01d49c0002,
  0x1dee8000160800649021c6c80b608000b5016b58803679b4840016a342b0000c080011b06ecb8804208009f72718cc802a080001d2bd5e080fc08008690050b8806c080009d044bb08096080417b01ef3c804e02a5e800ce080017f18e2e48102080161300588882c408894b50000a08016230394001e2dd158002409e670012208003b30800623007ba5004008014b1198bac80020801bef00dfd88012ccdbbc008e0801d7d008b9880600804c1b00688880200802e5b04c318800a08006f102b2e4801e08036af07f2a8802a036da4001a070030001c08004cf014c2880840801bc514361080189b6fa00012084f23700009c8024031ecc0054080258d000cb4809e080014b027830804808018d926be408312080fd67000224832a03fe680004101c40008a0e8bfc008a08058ab002928802408006a31d11b080740844933000118802808003290212288012080008b01d4b480ea0800a7b019620801e567114001e,
  0x802149000ab4804e20d7d8002408074e1003860803c0ae1e0300000880420e7374006c1c71940052084fc07000348814c08010250015d0819c08db08b000018824894b0c8006608030cb008764800a08023350242e88098bda198001c0803d37005280800e0802065001124802208017b30015608056173b9c00060800469202178816808012b30146688174080004304e65081360802983000c84808a08000d30168f080122965d400141bc8a400040804325005b8c80420803cb504e948801e08009ad00302480024def1800e408010854f2af0807c0800dd302386880de0849c5d0000548026254ed000243dcaf80060363e48002e0800b650014dc815c036e040038081207900211c824c0818ed700088c807e080109d0454d0824a080150b29a02480a40bf23870000048078080c6cd0002d4800408191ff0007748032082ba4500006880c007dc480132080207704dddc80d0137b8c004809bc940032,
  0x9f0b8011a08019ed0012d4800c0803071000c5c820408089db00078480be0800ae51e622880420833ba700006c801e080a129002358802608069010003648064047ae4002a0807277000330803211616400180a06fc001808012372839ac82c404147401bc01f654004c1000011bb9914800c100007f15e18480260842055000050807c0800a390229c88042080116911b1c4805a080008308002a50aabe1000c080044f004548804408003290e0b008184d28ce8025208151e500186c81143d248c00aa069fe8001e080345700b134804008002870219fc803e08024cd086620802236a92c001806bfac0014082a6fb0000ac803a08001c100f2d080444d43b800720d756c000a03cd50002611d7e400702b964404561028880008085cd83000208800c03a5100012080006d08007130315750004080010d08001d30204b500080f23cc00280216b40042080038f941d008020080004939fbc0801e,
  0x1496c800a00881a49000078812e1e880c038a080312d0017c8803c08026ef008ce0800c0bbcd8001c5a5c100048080009d0800107032dc100120938c8500000c80185d2f040006080ccd1007aa0803855efd0000a08082bd0003548056080098f008cf0803a08005db05117485004cd1940006060670005a08022a3005854806a0807b19008b38817a0f64bc00060800119080013702bab9003008001a3008e98800808001eb009218803c06f040006c0801a03007768800408025d90adbe0800201ef04006435c6dc0006080172707825880021d147c001208037490060e080340800f59002208805c08cbadd000040803c56412800460536dc00720813ae3000d0882ee13fd4c004a9f0fe800069168dc0024080534b010b14802e0800d8706db78812603be740042051c4800020248bc0006080d5970020188088080121d0212e8801e08016070259bc80b0080092301b56c8012,
  0x8210e0002a080481903589c80060800043080042708e70100a60801a690755648018572ba4003e13f6280022080015b00d0bc80305c912402220800cb9004aa084ca080006d04cd5c809a0800e35001758803626e6a4000c201b34003004bbdc006c095394000c0800449017cf4804832709c000e0802333008a68806608004fd028514801208002e3009cc88024555c20005e201dd400141da0ac0016080353b0289b0805001fbd000780d7f0000ae01abcc001c70628400560800647091c4080360800409125aec801208006a3006b308028019e600044081c4bd00008880240800119080040f03bc51007e080003d080013d06d025000a080026903480081220c0364034c03d41c0038080002b1e21ac80840805471000a94803c0892ac000a0800089057420801a0801297000cac80540681d4001008008bd38004c80680370fc002e0800b1b0732d880720339fc0026,
  0x80033500a0ac802e01d6d000800814719000f1080a802fc6001ba0e02140188080025f06986c812a02df180002134864010008183bb00029480080800737002dac8034081a7e50004ec802049c9f4007052044c0026236120011e08002510800409020c65005c08011ef0019b4808a0800b5113d528822622599c015e047f3000660db8440004080ba29001794800622f830002c1342e80046080606b00054c807e01fb30005408010b10129d880aa081a9f9000844803c08009ef00a1e481b40801cb501118480fca6dc1c027807430c00042a64a4000c10fb6c00669df560003273fd3c006c10960400c6462308005a0dfd3c0022c31b600008080035903a57080480802c77000f4080c008dec0014401ca78000a08004d5009c8480687f551400300800a81008ad4807c039dec00aa03b6a80024,
  0x180000db773d8800437083000320c6fabd000004804c080085f00ac7480380810fb500090480900800df300461c83b81476840030b411dc0036081b03b0000d8800c29b89000600800d4f183990800204d4740028a7acfc00f20315f8005e080230301e15c815e080371b00070083040803457065388800801c52800240803feb0202a0804e0803d970047d4801c085f5c004e08001af08002ef037cb1000e49eff400de0801fff030bf88024080254f027290804808000fb15038080120912e55000014803a081fbb30001388032080044308f5b48084a2a18400a211e3180034157530001268916c005a493458003c03cd80003e0831d8d0000f481c0385dac025e04e0a802f40f3ae00132080018d080022303db6d0008082ce8700082480240805eb700091c8012330a000048080079d01e670801008000955dbf10801e74b134000e1d33180028311928000e,
  0x37f44021c0805623011a548038d502cc001208003d70b41a8803a0853dc10000b4800e085eed7000128806408177350002a08018086fe8900003082fc0394e800480805c510095f8800a080d483003ef480085332f400460839b6f000048807408005a70b80d0807008000290d82708126059e2c001226a9c000144e79480024028f30034226172400d808011a129051c8190080b2c7001e9c801a0803379000838801c08008532dd050803e0c12a400102f4b1c006808001c10bca64803a080017b01cb90836c1d9a18000c8a3cc0000c0800469466368800208010bb1b248c80180a144400421e29b0004203037c005208000b30da8988048094a2800a408013670a26d080160800641492b7c81ce070b78022486e660008a0800fd90b7e5480060803d0d00f94081260803a6d00164c800a026b200038068570009c081178b0001188004080033705a930802c,
  0x8027c101adb081183557a00228080425b008790800209c79400425118280094859b6000180800755d390b080080805135001ea0803c08000a704d918804608003ad00b1e4801e080094f06ac20800c4b9a68003208033ad00b4c48048199f1c008a10588000100800a3d0031e080fc08509210003488432080013d056de4804a08000ef168e90801e22708c001608003a90fd818800858a758007809a648002a3adb9400360803119002668803a08c55f900002481560800409006bb880560ba19400305c1bbc003cdac60c0060024ebc0006080089b00f2f8801608003d12a1b3c80800804165000c1c8004023f04004434601c00240800e4b0015d4800418a1c4006e08004e1021010810e0806d990016048048080e07b001c64801c124e84005ca5c1e4003619cec80060080038f004bf88328080692f0013f8813e2affe40002085da8006a,
  0x1df0ac000e080026500e5408058064410047408010a3053d188090d99f0801020ad85c01d608040610008f880c495cb50003802266000180808fb700a990802463de08003008006171896b880063ebdec007087576c0050084b6c5000154804e0800581042da080240282e8000a12ef34002608011c302dff880340800ce50ba93080c808149050007c0802201b5c4001a29dc3800180800e2710d888800c08cc80014a5c056c0070080b0bf005874820608038d502e40080046f0138003208018350024748040091d0400c2080ff6500035080100bffd0008c751af8052c08000c7033600800c0805633027d98800608003970075e4802a42a5a8008a08001392be15c802c022454003c08013eb079a748046091a39d0000488006080e80700012c80020803c11030698803a08012b3005e74800848ca6c00a008038c5000414807422976c0006,
  0x8076b700a0e88006080262703940c8010220df400560800a9376930080ee080477d013ee480422521e00038080069d03abb0809a41cebc00c258b878018a09cc87700000c80060592c8001a046d24005e080006b091218801e0801ef70a5a448068020584002e03b400004a08099e50064f4800c370a24011e50962800800803bff028138807c062e20000c080083f003498803c0800ffd003030805a72cc24001a0800397010a68855208002a5052a7480d81d6edc006617e828008e0809bcb00b66480066f9a20000c7fb5e8004e237aa400320840f7f0001a8802813bfd8007a53f2b400460800025915258804808016bd0021788020084c6c7000068800a0800dbd03f24c8006084fb4f000078803003193800200320c8006c0800985669890804c0bc268003611edf4001e06f0f000f6087c08500017480b409cb37300000c8090,
  0x12fb400008033310013e0800409036df4805a082d251000100802e080c0b500018c82fc0f5cd4001e2c19500018937040000c0801625005f98803008235cf0001a88012094204b000014804636382800a238f18400382077340028d802f405f4080363703a77c80980889f7700005c801e0822b6d0001c0801c0800061080006b91c6f900800800239c67d4880040b8f80000608003058b0074802008c344001208005f30e687080040802665026cb880920889b40046080085300aa288120084b17f000288800e08000710800223028215003c1326f4000c08001b70e206c803008070270178ac80480837a210000a480601d068c00b808119e7000144807e13da30004a08a154002e01cb6001940a5db7500000880e208000c108003cb019f150044047114001e08004930da2d0803496688801920ebc5c03c208006bb08006d30028610024080758b000668803a080112d13542c80140800061356fb4c072,
  0x5336f0007864ae00003408012af03a81880200926abd0000388010024678001a0809b5100d95480220522c0002a080238f03fd2c80a41498cc007c080be9300024c805a0802f41001b788090055038003c080015d0417608002463e2c001e06bf600006080051500e90c805e08032c9037308802406207000360802b4b048cfc801208001e7070200801208000f10e4e1c80e00a453c008a04bce8002808004450ff3a8806c08004930045608036080352d00129c80e402b5540012080166d16069880781124e800780821c07000258809608001331111ec8230082206100026c80ac08051d300204c80a202028000b4072018001408065b900d45080360800e5900864480720802a9701d660803a0800115021ffc80de02bef004a4080150513cf68803c0801337065c70801406ffb80016100004f3fe13c80085888240054030bbc00101dd0e4007a0d27900028,
  0x6edb6002200806bbd01b7e080440aa5d8002a080aabf00016c81c00812af90002f480d408009ad00a6b481de083ca0000603bae4002a6156c000022a44a4001c080410b010af4809007fe9c00320801871017c80800a03ab84003c0801445149d24809e0800f6b004168801e3a86ec018408005b30f6a2c8098cd5544030a080ddc5002a3080301f47f00066080004f080006106e3ad0044c5f1bc002e0801079008d60801a054de4000a677b680084080811d000510805608054b3005abc80cc0811ff9001984808a08309f100039882a6025d8400a2080011900d2288018642de80076080101f111bdc8002080293f01c0a8809a080002f4f1f7c803c0207cc000601c5300018080a061000c6080182fff100012129594000c080022306fb34805009c0e9b00001c802e08125c90000d880780801c3300343880201ca188001802c578007e953d640396,
  0x704940006080017f00c7b0807292ee6c000697c02000f0080002f0800035352c8100de9b94e4000c10d6040008080025f0f12c48084080507700bffc80240814ad90009ec801208031c7009418800408160690001208026080085303b70480520802849007b90801a0835ec900016482400803055025934801e08002b30112c0800a085deb90000e4803808011d117fd04800a08075b90028c8800c1665f0004edd6a6c05a20805579000ad080100736b0004202fe1400921b8ca800b233d5fc002a022fb0000c080ecc9000198800257fadc003c0c07f402220808963002c38803c2667e001900801ac9004ec0802023098000160807721004a1c801e0800c0b3befc88014080426100817080045190d800680800cf70a7db8808208111bf002a0c800c21795c000e16c8200106032c1c000208012d12ba8708010080a30001a080730d00653c800405a0e4016a,
  0x800e1700195c805a08005cf11b878800810dea8005a081246d0001648030080015d01618480040f2004000e032660001618d8b401020800b29017850810408000c101f6e880fa08000b30b219481ce0804417000438803e08075910086cc806c08009f509b9ec8004080bc8300027c803008029d700de8480620c735800c00a2cedf000008805a081c3b500049480826b2e60033e2a3fa40060025d5c00100800b5101ade4814608424d3000208802a36c0ac001608009232583a8801868d40800ec2b21f0002808107f90004e08050080349d006500801c3645d800f6080121f3f6174802a08000b308000d3285ca9006205344c025c081842b00291c80020806193009278801c20d330005a0800083082164804e0807c19000780801e0c63cc0008080b65f007c9480461c8f48007208108ad00015c8002080074f03c740801e17ac74001208046df000e2083361b08fc019e01a128002e,
  0x80022d058700801c0801feb00c9d8801408146a50004a08064080010d016db88006080016108001b703ecdd00321a17b8009a080577d0015848086080029300a558820a1ed33c00040802ba5003eac80061e2100000608ef98100003c8072080060d006cf0801e34260c00c60800595002c58805a2a03e400300801145034c74827ead1c380034080adc3001b30805a57d08c006e080bb610001408018029410005a0805e2d005ddc801e084412b0000e080120812c6b00029c80065076b0002e080341b000a2c801205bbf0000c838ed800080252280088080021d045738804a0803437003d848046085ae5700004882428543b402520800c9120e39080120801727004a14816063f6fc0068c6656c002201f308004e1e49d4000c9378fc00600804067001d34800c08005513b3bd4808601d360004c080003d081a388120484968026c090d26f000010801e0835df700014c804c,
  0x278ac0020065e64005e08022a300811880320800b5d04244c801008009d9c76f14802c08005a72d3194807e08006d906e3208072ba848c0054053324001e346948000c1f3600003a109d64000e0819d050000d08034d0951800260801b410041ec802a08009a313d858803008032ed000788820408000c7277c0080fc27bac80108080045506587882740526500008,
]

theorem S0 : RSFrame.seg 52999627000000 52999627998046 0x410400004114500115105115140001555410014554514144511445555115555515545515545144515555555455545504155155155145151055555544555555155545555155455555554555545551145555555555545545555545155555555555555555555555555555555555545555555555555155545545555555145555555545555555555555155555555555555555555555555555555555155555555545555545555555555555555555545155555555555555555555555555555555555155555545555555555555545155555555555555545555555555555555555545555555555555155555555555555555555555155555145555545155555555155555545555555555555555555555555555155555555555555555555555555555155555555555555545545555555555555155555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999626991808 0x0 D0 7666 = true := by decide +kernel

theorem F : RSFrame.finOK 52999627000000 52999628000000 52999627998046 0x410400004114500115105115140001555410014554514144511445555115555515545515545144515555555455545504155155155145151055555544555555155545555155455555554555545551145555555555545545555545155555555555555555555555555555555555545555555555555155545545555555145555555545555555555555155555555555555555555555555555555555155555555545555545555555555555555555545155555555555555555555555555555555555155555545555555555555545155555555555555545555555555555555555545555555555555155555555555555555555555155555145555545155555555155555545555555555555555555555555555155555555555555555555555555555155555555555555545545555555555555155555555555555555155555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999627 * 1000000 ≤ n → n < 52999628 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999627000000 52999626991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999627 <= b) (hhi : b < 52999628) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999627 52999628 RSData.cov b hb hlo hhi
