-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065003
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:13:40.419476+00:00
-- url     : https://prove2.me/submissions/534b67ea-15d3-4eef-b5e8-9bd0fbe7a4e0

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065003. Every even n in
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
  0xa6e9e400cc081534d000e1c807e08004930188708036080110500518480200811eff00017c8018073364000408027b30805a48036080035f36bc4080420817fa500009c802a080002508002f52c026900a808116450000d881dc14792001c60800c6d003bdc80ba080080f05c52080185242b00042089bfd5000024801a05e628012a71dc54001a08002092e2650802e0d2fb400260cddf8000c080b9b7005690805808022e101110081860800617020b74827c0800755029d5480060817beb0002d080080821d3f0011e080481d47f0003601cd6c009c08004492088d480040800175758a54801209cd80000c0b7d0800087118d8002408052ff00031080f402e2d800244d1ea0007e021a74000640864800440861a290001f08052080565d0003fc807a24ed8800a2080254300385c803008250630004fc806609d1f97000008807812017800122445d400c6089c5dd0000289618,
  0x8004691575b08028080673f00c0608006080021d00cfcc801e0276d8001408006650035f0803c0806f79000e18807e07ca6c00b20805d5500aae881be080a2130045a480240786c4007c72f15c001e080123100192080ae0f7e2404d40885da70000fc8006080103d045870800e0802f0b0966dc80180b5a2400b40864dd5000134800608000b508004d501f2b10028022bc000540800d8d001548801a117854002e080ba65000138802408000670800083738fc1002c06f3680042080399b0725ec803008061570058dc80462b9488004208003d7016d3480148468d400280800119119574805608000ad0a9d30c00a08022850010a480021781d801480883039000168802c08086d701553082c40e294802468e2db400061cd950000a0801d7d0d8b1c8026be56d0008e01ac3400620ef3b0030c565538001004afe8002408047870130b08026080016700aafc80400801a870049ec80c0,
  0x80e4d30004a081fc080017b018678801403430000be8cf58c00140c496400c001d73400281919ac00480800ed50245948018422814002a0804937000438805c08010e715ae40804e2a66ec01360da2c800180801ca304c7b8801204791c0026115fa8000c33020000160800511008c7c8068080055d06ebe4802a0803bd10271f0800aa3f5fc001808218e30001d4806208023530043488100094d799000018815ea977f4000a08fa3ab000018800e080298303409c806405844c00980808491000fc48262080082703000083320807d1d007bdc81ea08088d3000288802408000e903eb80800208002dd01bf44801c0871db500009c806608960a3000078801808007130060d8800e01dc1400061377a0000a01b75c0054123aec0098080ae0500760c803c0800b656a886c80b80800f170a50848104228d5400a60345a80126158c4c00140805ced00128c808a,
  0x29da8006608001f7010194803e1839d00046080158f000f9c80a210fb00001408000b5031fb8802e080544900542480302d294c003c4be5a4006e09c9cc7000008801632141400360800c832e035080080800e1d19d1a080780804a41007db0803c09c7b8008208054fd002c7c800608007c95affa880840d6560000c080d2f100067880600807b17000b28800c084f16f0002d0805a080101f03c83481a608249fb00067083520804955000954800208005e701e69881a291af4c00c608000df08001c902fb9901e80800083080009702fee90016084363300029480e4080062b029a6c80920809271001d908004bbb258003206b614004208003556f99a080220800133080035f0619d50018080025716f8cc809e0800c2f0075d080042b2f1800089c450800160800b1500260480720800a9f009798802a05a564007a17dac0000a0802753060bac80440800071080008b17429d001882fe7c01e0080402500742482d0080033d00f1dc817a,
  0x613d8800900813c2100010880d439052000600800eb11d4ca080520805a6702df6c80020807a1b00464880b220b17c00260969a0f000028809a08018b906ca4481a40abc18d00000c86862d0200001204edc400600800bb70021ec8024080babf0013dc80100800329008f34800208006531e88d08030029db0005211609400240818be30007148020080274d00080c800a08000430b0a908014080015100ed08800c0810b89000350804608000bf2aa62c806c080157f00128480e4a4a1ec004208002d700cba0800e080565f0051dc807c02cc6400300800133156e04800808423b900011c8054214a8c003a0800049554880808c0732080144080013308002f901fe21001c08000f1080052f023509074642b234001208001f308002650082d9004e080682d002ecc803a099ee8000c08001152964908008080003d0efb4080280b4930001a080e37d000184805e080611b016380801a0808e1f0078ac80185d034c005e08056330111608024,
  0x8006b9105214803a03d1a0001a080026500c8cc807c080217303b73c800c1c530c001e0800d130470a080380243b000048559d800060b5824007a0b2a8bd00000880b2080368b013e84801ec9fb5800082e3fe800f688e46c0132611f48002208003b30155348006080008b0f4998801e080052f33ed0c801e0800167009f608020081fb0b0002e0801269a03c020a08007b56ab518816e08004a900b85480c003b11402e208023330095f8801617c3ac000803cfbc002803d1c4001e0800a9901164080962615f4005408003472c994c8062141568003a03615c003c1c179c00360881f53000150800c08090c1009e8880780800607002cb88024113a00000c02d858003008034130035e880082666f800ac0a302000200809af70005e0807643bf84001e0fe80800360802417000e04803808009a3007f1c800433e1fc0036,
  0x468f48009e080018508007c9009e150010082809300027c8042a3333800c2c8e12c008a01f0a000fa080d4ab00132c80660803a130031e0806208043c701333c8052080009508000fb02710900540804e91022c50807808005fb00282080060808351000dec804a019cc002e02e3200026a21155400080c029c00820800cb3043c3880620802527008c0c8048080597b0158ec801e19895800720804e1d00d634807c0275ac00d40804c0d00c9a4800a0809a0f003930800208001f3069bec801e0800da304cbb0801004bc90008c0802753000c98817408000f100f230804608001df048ef4800808002f508003f1019955000a0802bf9008be0806608003fb15a91480120806c550009f080564cdf2c003a42aa7000060804efb0019d4808c08003a902aacc80607758d4014e3448500294098fb8001a080dd15000d94804009dbcc0086807e7800d83422d8043208006a100c73c80a659cd48001a,
  0x800a1314ef50805a2ac444003208838c7000068800a080032b212d3c800e081d8390005f8801c0800097026d908036080077900dcec807e0514c8000c095bda3000030801230cec4001808001b10ab804801e01d8200078856530002402fd7800265d8d2c008e08062a5000780806c0800c310033d8801413c780008802ac9002307b8ff0001203e90c002e080136d1bca50801804b72000120800dd3003bc4804893e1cc009e08037d50144b080709f21f00240080005302ba1082a8080b647000440808e2f088c006e08003d702573880720af16c00282102f4001e03de4800301e99d8002055328800220e5c74002a08015c51f78e0803c63ba78006204b6440036080dccf005c488078d03208022804c8e8032480a1d0004c15e808001a08948cb00008c801e08035d50174088016080187d0120b48012,
  0x80003539e4d0805e0805cf900c48c811031aa04000a0816baf000480801e05301c0006080057703f048807280a03c05220800653009b10824610f98c001408008290036ec8048083ab5900031c8052080048b005328800e080b04700398c80220800b658ad9388038a07b18009c08005272670e08030080152b00dc408066038a6400d20a52f0003a080c91f000dec80560800209752a7080280801337001320801a02fbc400360809f6d00074080362de7dc000a08000592994c0c0621027dc0018094049d000034800a0807f43002fb880240800a9f62a93080680802eb1041020806a3000003592b4480141045b400a24e45a00042080ad5d00079c803c0d8cdc000601c79801a4080b069000970843e0800bdd0963d4808a08825a100008082be0803c01008cb4805a8ce79000042395f8000e067414006a080392f02ef08802c1190000010080017b060f6080060b403c0012,
  0x800b118285a8808228695c007e0332b8003e08131150001cc80dc0804ffd0006cc80020807f6d0155b080ac049938000602b14c001e080013700c03080120846e5f000174829408020a10bf42480d2433620007a08012cd0010f4801209c495f00000880b408008dd051ce0802408001372ac838816606a6ec0002080aca9000e78805a148c34003008052a500dea480dc0800e094420d481980800be137a33480f008001a51bac7480020277e8002e04dcf4007a0800cfb1e62488018080b569000158803c71ba300012c4454c001c080164f001a04801e088428003e67bc7400960803d3f0005b0856e08028db00105c8044271e4c005e0802881012e7080380582a0001e01dc5400d607c068006c055ce0003e6360340024080089b004574801e080015d3990e080160f63b400080809095005bf4805401aec4005e08098cf003f0080b40801ee31555988014,
  0x834ed70002348008160f6c012c080006d0800097136d850052043458001a08000c50265b4800cad0f0c00400539ac00060801981001ef0805a081593b00065480a21f3c38048e080e14300172480721b3188000a6f4c14008a0802da90231908048045120008407bac801c8690348000e0e3eac000608019510042e0804e01b5d40088080006b15027c802608008e93ed4188024081b1b500062080340800dab0142088026027f1c006ac2488801ca03245c007008020890dfa048050081c40f0007b4808a08003c7080047f00b531001c0802cef01759880f883b9d800de080112d00858480cc0801169001d0c80d804f81c004e0879f800163edce400182b788c002c5da81c0016892d5800540800239007aa0803c4eab4800ba3660b4000c87345c0020353354008208003b30e3fb88218080136700cb48808201bc9c003e,
  0x1f9e74013003e484015e0801d39000818841e0801fa50007a4802408000e901155c803004dcac00140800d2d00c884800601ae9000040965580006082023900057c809c08005c909ae548044080146f07aaac801e08004cd041d80804c0801813000a3880320800dc709b0bc80280809311000aa480380801ba70041fc801c030a140008b692fc0028080037100b16c803e080405d005a108024082a4510000688022cf5d84003c080038f0111548048080010f01be6480360801877110970833808f54b300004081d4080016108003a1031589032808000a707aec88060080091d0018a8804e08000e308002e308dc3d00140800c0b00868c805a08158350000b0802a080ee630004dc801c0804021004464801a080bdbb0002b08018080089b00aca08058080205f0031b080900cddd0004208020ff117e34805c08008bd00c284800a1a8500003809203000d205aee400160812b81001a40800c08207df0006a88012357834000827eaf40040,
  0x8007558afa20805038284000580800c9d001f50800c0800a130055c880020803b1100ac4c8010080024b08b824803c0808d29007734804a02e94801ea08005f30f0354801408074dd00164c80464917c000080804efb003250800c031ac8002e2638bc007a51cef8009a0802afb0005ac800e080493d00a478802808002bd016548804801ba080014080006b0654508094080351d003888871c08057b500bab080065f2fdc001c06dd640030552d1400020e9a08002e0858b07000084801e223a10001465ac38008e08b4340078080159703b4fc8026081568300011080161b374400301383cc00503ac78400a20800a99006fe080400af0e0006c092c88009e0ce234018a080020b03ad8880423b5e0c0030d9f074002a080015102b9808014080003d1a18c880120805fd500ca04804201a330001e0800257c05e9c80406386dc0098,
  0x27cd30004c01ada8002408112270000f080840801f4900ce588032095777500002c801c08001fd42defc801808df3fd000054801e0805b25016ec0802408184a9000438802a08000c51ae92c80120800aed12de00803ed34aec006c88552c007808010b100193c804e08001bb00c0a0803408001d301dbc8800c7e08a0002a096a5c001e024ff0006c0204d8014a1ae28401aa12ee50030c032088002010ffb800120816bcb000134801e0802831000a18800a01f8840006080e61b0012d88006023c1c000e1ece50000608001250fd4bc803a023c70011a0800a31047004803c080c88d0013ec80320808909000640807608004071034dc802c081cc9d0000a4801c080020959039480026bac40004208061b50004f4808e74ee600080080058100c160815008000430436008538080e7670004b0802a01bb64005023bd5c01b601fc70000c0801391004598801c,
  0x196c5c001436b17c006cd5546400460c405000c808001a501876081a8c75d500026083226900006480362537d8001c08006530217e0800c080164f01aad8801a01ba6c009a871da0005601ee9c019008038e30440348008080025f00ac34800a080006d08001c90f6ab10090080872f000330818208013eb2e40e48456055660001809593c100001080280800e21029460805001bec000280217b0004e0801a3f002814809062c8bc008c081a85700012480a80800edb04e02c80100800c41005e5c8072080a44d00085880240803023008880806008000ad08000c72415c1003826cff0000c020f3800c0731ca800406c643800f00866b45000048802c3b18000096048664000a412ec000660590640006080006738a888802a080297502499c808a07c38000447b6d4803720800cf102641c80e408016cf0022dc8138080cc9b0038cc81f8606304019e,
  0x806485003310801831de00001c081d1fb00016880300808ac700fa38803e096a3c001c08000c7156b94802c51710c00160360f00014080036d027a18801c080103f00b5b080061cd2ec003c0804b0d042e7c803c27fd5c0084087eeed00003c804e086ec69000030837a08003b305436481569f943001bc044678032a10649c001802896c0004082808500063c801208002a51d0f888096a21ee4000c0801c3d0985d480120800049080075106180100120801f4b028ecc80184336d40056080ef27002f008034082d455000348806803f1e800223214ec01d658dbe80028080045d1db09880381e9748000a3c0cfc001a0801b8309f290802210392c0056080846500cb20808402b448003a5aa35c003c08954400de083f8a700039080c808094130002208168080438d02ea508364080ed0700025880fe02263400060806109000500806408004eb0053e8801e,
  0x88558800088f9f3800780800d8b0405f88084d8044000f4080036d03859880f00800c2f0168d880680a765f900000880100b42e8000e02570c002a142a480028ceff28008c0803d0d001070801c1b5e08061e65e1c4018c0800ec30234b4801408285df0000bc800608030d7000d70801604f83c000c080081527d89c801a0891b8f000028802abeeb0c00246a7bf400220800551007cf880020305b400363636880112081aec90004bc807e08003371ac088806608023c501640480720806ee9001938806e0800bc30f4a6c80ae08b460000c0802c35002918808e08025ab0018e4806208042f1002558805e0800c251cda3c801e08018d100153080081def6000240806ebd0092788258c9e3380282a41adc029e08000df0309a8802c328d5000ba080017505fdac801c08000610eaedc802a080003b045ab0803208008830190dc802808167cf0008ac80120805c510062588104,
  0x8642250000a0801c045f1800480801543005e388032021bec008a0849a0000617902c001008013670258b48002082550100007080e4076a98000a080006b0666fc802c080127d00fd54801822b9340016080177b003de080961ea6a403d2333690000e02864c02e20803e3302d370805e080fd6700027c8008080040900a5ec80481908a4004e03d9b8008e084e34000808004cd002e9c80340828b7d00042c801e01c1e800385aaf280034080015d014430802a616bcc00147799ec000a080033d01548080cc628278004219a69400323e3c00013008060ad008820809ca81de800080b68b8000a0e9b2c008c3a74bc002a0800e17002e788004169710000c08028070cfcd880183a4928004a0a465400cc02836c00580801297051aa48008085864b00002c80180800b233dd5948028080827b001aac802a,
  0xd48dc01ce080079f01244880c008016bd051778805a0276d400a817dd34002881c624004208014e3026580801a130a6c001c085617d0001748030080003d08000439139bd0090080263f00084c800608005e70242e8807208000951a217c801265118000320807f4b000ed4811e4a226001c208804dd00017481b808051cb00e60c811e07407000ce0819fc9000dac80280802527113dfc806805dc2c00760bf6e8001407b9a0016e08029d5005f74809c08010f306a0c480180801feb02096c800a0802275000cd880062f6bbc001a40c2980036080010f019d8c80040ccfb4001a349d20001008005fb14d480805a3643a4019218cfa800781e17b8008a0800d3f5ba43c805c0800eef001444803c85dddc056208000a36dc59080485a5520004e080a8e5000a8c805401fb0c00c804d504001e0c11f000220802beb038844809036129c0026,
  0x83cd7b0004e48016080157d01cd4080500811083000460800c2b3f580070ca8d080024080026502c2e080660803c6500069c80488a420c0012080096b01ede080240801b23173ef8800e15ff140012080025f02b8b880300804831003848803c073a8000340802149099f48804e08000650ea96c823008010850031fc8052080371b0011588068081a0c500009880a8080611b00a58884e408116a5001bf0818c2bbee800500803469001b08803a080b75500474c8006080004f08000a70bff2900060800653009d44800eb2cf70003a797c94001aa74398001e0e407c007015822c005c05612c0066174cc8000401a1600002543724003c050f3c00788dbc9c002a2886e000d808002e7041ad0802808039ef0713a0802a080042d00c86480aa080159b0259b8830c31dda0000a19a2bc005a080c0470043f880320800281080035f00f1cd0004080abb90007a4806e08007db01f790816e,
  0x27acc003408008516aa964805a08012711f02c0802c08005270963c8802eaa2bfc000e27c650000a080006d04a10c803201a82800880814aad0008e8801e080002508002b33d97950048080597b000ad4804208054e90017b880b0080657d0135b8804c1e2ee0000802a290001608000b308001670371f500e008163070003f480c40902ea700003c8300080e4010002c4836654fc30000c08166690007f880180d5eb800320c38e4003c6094640030080325d000a548030082cf7b00035c806c02087c001008045f7000ad48132447ff0008603b9bc00d88036440016060678000808004450367b8800c93a880002405a478000a1f26e40036080a8c10075788092080040fa6b67c82dc0802681001f04804e52e440004c451f98003c0800f4d01d4908038024a4001e008077e1000a0083e201e084001e3546000006cb34b4002c5a59a40018,
  0x90ae0002aa6856400a40a996c0036081348100086880c61562ec001c0d2fcc000608013691a9f58803602520c002c043de401501f98f403ac082a02f00072c80ba021a38004e1d86a40026056d1000765fabdc002a08002330ece5080080811da100062080900800dc713fa8080340425280006080429101f374802008063410071ec8064025c2c001219ef60006e06ae14002208001d30d26c0802408004ff005208804abd06a4003a01a790010a024c04005403d6b400121800005aac150c0960800d697628d480f4497c7c007e0bce80004a08002e703182c82ce060570014625c55c006a08004fd322c5081ca05b8a4013208bda61000058800408020b1057150801208001150e4a5c805a940bd80008080035589d8a88034080009d0857a0801e08000e3013a4c800e085fb8001e0e302c0018,
  0x7692c0024cf19bc019e019fb0000e08000e30176cc801e085ec800063af27400248df07c004e05576804b608011390a6ec481900d1ebc000e080def1001d208018080269f0028d080dc3b0688000c081ca710002a0808c03cb0800ae7a2d3c00fa11d49800680d1b88001208016f7005b5480284d27f400480800d8b628944806c08031a90029f4813ac5ffc8007e07621400360ceb1000100d8630002a2c2ddc012e097a0d1000020805808000473b52f080ec0807e2b0022e880460873ceb00006c836c0fb5ec003208891bf00007080120f1a0c004e2891f0002208174190000cc802c13076c00705f61e401384a61b400fc0343a4002c2a4274002a08009fd001b8080280800b1b2e23908086080bcb9006c8c804e0956f8003c08007eb026bd080c41c44a8003208081a7001abc8022,
  0x5a30000920819ee50006d480060801c990acc10804804e2c0005a023434003008030c700184c800408002cf006b4c803819e4ac008e0830deb0005588140301c4800668f038c04962962e000aa0487640040cab3b4000208000bf045008802808044170016c880060984cc002c1d7e740030027e44001e15e428001c080003d0800329164041003c08001cd992d48802c08a445f0000b080a00894ca3000030803603df1400f20801b9d04042080480c9a70000a08049ab00068480e605bc10001e8c984c01740811ef300365c809a08000f1019f68833813e718005a080e0b7000fbc800a080006d320760803c364f38003e0801db700102480060800a8b41c4e0800a06edfc004e0c6a500318080001d08001b7386581005a3429fc000c022fd4005c0d111c005a08003c7010b38808808046c903b44880020818895001d8c80520880eff000150801e,
  0x819f270009308014080074f0052d8804208010af051d84805e0800101402df88036080e94b000174805608118a3000ad080360814b85000cf4806c080138106f8ec800a081056b001e78802a02d33c00384c21040108082b35d00036480420802a5f04f1208034084648000c080018d4d50208002080049331be848022234fa8005c047fe00028071d900078080002f08000c707b6610804456a380074080032b008b708042039e8c000a1088e8003801d498001605b4f4001e08015830011408006087b71300002481ce080006b080017b0226c9000e08008f517d884801e080095f004dc0808a08026dd00099480240800371944da4801e081d1770002d8800a0800cb5011a3c80020800f311678d080640800527004b7880120801471053e74803ec6860800180ac75bf000008804293987400360ffb480058087c895000048800c02bec00026052d440082126ff000d2081262b00015c81ca059b78001c,
  0x800035080028119d3410014080046302622880340800097080010f1fe7b1010abcd22c0048080018515c23c801e04213000b23cdb0c005608009d905b34080a808207af0004708042080150501529c802207c8d8005008029bf001a08802801ff08002408004190111f0800c461dd8008c080023900bcc080162b1d9c000c080077902e74c808608023bf0015b0807e2d193401c203161005bc080152b000d0880f8080629f00287880b81c3ff80042080125f1d3f9480a85f8d34003e08000ef0a2d7880280801de1005e38800c08006830e976080140560c8006608000a703706c80040557f4002a08006fd1bc3308018220c20000e083b00f00004c80220800463007980804408087590007a880fc080224b090d008070080005302dc608006190f14003c724d7c005cbc56e4006038248c00820c0f60002a08002dd01ca34800e02eab0002e0800f0b00ee5c83f2080289f02869082b0,
  0x812e7700012c800c080337900fd4480240800cfb02469c8002080015b080040f02198100185e7a1000400800a57008d308002065eb4002a080067f00f788802808001cd046cc8815e021a4c010010443c00de08022b700ad7080c808000591139608016080109119d52c801408042830090a4802eb3c0d0007e08079f300633c804224a770000e08033f101ea0c80ba08223250000a080401800011080003d1b78610186c17fc403aa602f8000ca1683cc002c0bedd2700000480060e29d800280801fbb004ba88068080026b006cf8802408154f1000ce08004081babd0005e88092036d0c01da08002773f484080f40800e09001878806602076c00441d4d9c002e10000832e5d0880200828aa7000208801808051f700825880120c52340046cbc7180024081ec4f000fc0800e0800e9b368edc802e08019a900da28801a08002ab01aac481e4154ecc056608006233d5e008090289ca0000a0901d40006,
  0x1b3bc00063b9a1000780800fd3016b80800a0a9bca300000c801a0f41d8003045e488003c180000782222086820800c9d004734803c080392300fabc800e01d428006c08001610800223055ff1000408003b306073880b401cf80001e080027714a35480ae0801bef007b18825a08b1a73000014801e26a6880052081c38500134480080815c790002e480180800265218c3c80100800b8d01fbe4800e14c5e8004208023b1002b0c801608b334100001880120809f530005dc803c08493730001a4803e080011508001670895f1001c10000670a4358802611d2140028080035500a464807221ea1800025fa70c005a087ae87000020803c44f7f80064080648d000ba080080819a4d000b3081d8104ca001ee08004e10c0d0c8306034138039048ca18002e05922c000c08007b50abbc480020658a00046080d721000174801a08963410000a0806464c4b80036080004f063e64800608000a3045060801e,
  0x80359b0259448018094146700000c80260806fbb00037080040802ce903ddb88054080009d34f2c0840801d5b0005a080028108e9a483c0087578100003c80121aea88001e691b9c005608001eb011b3080240815155000118803c057490001627e4cc00b408038cf00156c806223e858007204b31c00302996bc004208000df054230803c1396e8000611d74c001e0a0f555000010803602f08c00160812bad001248803e080402b016b8c804209a3d8000a0829cab0001bc80240a904e900000c8090aa67e402b449eb0c005a84e0e003b8080089f08008e1001a7100200708d0001e0803899011434801e080e7170024e880283a46b8007808001df066768808a0809e27000d448030088101d00003c80a202358000503d5ee001fc0801675024d38801401c8400028d0b1500018080ace7000840800e0802813002c6c80100800e95371cdc802c0800727423f5c8018,
  0x8002f50a461c800e08001012459a88028082863d0001f8800c080022d18da40804e080e2bb000144805c08000fb08001150748f5001c179874006e08000e3014648803c020420002808000613a2270807a5eef2c0012080da8d006628800c1f1420009c080007f08001512ce4090070080158f1ed218801e023db4003c4b51fc001a23e4e00018080062f9151f081aabeaeb401c8120554019808000c1080069d024db504920805ca7004028802e4496f4002a080c853007ff8801808060bb0002b8805a0a9379700000c804e08009ef0057d88048152b98001a0350d4003a0800097194a3080140802681011158800c933d700034083cb15000048801e08352750005948006149fa0002a08032f3005604808608006070541c0801c080215f007ea880264d45cc0016c45ff000380808f45000f2081d8080015b08005cb021391001490e54800160801d21011b2c80380800b7b0062548018041c0c007e0801949208d00800a,
  0x8014cb06e66080a8080127d401a50808208034e103e36480484ac2bc001e08033ad00108080500eda60007ea7607400183b118400780805071004fe4808824e8140656088aca1000118800408000e5098a00812cbe5e58000808009d911f7088010080055d009e88804a01bc04000604f0480028080002b1b6948802008053ab000ed8806416b480000c08091bb000228803003cbb8002008001190280b8802817b63800b0080033508003730098d90132cef774000602d1b80022080286100278480180804c33013e24803c0a980c000208f2a73000028800a08001f3080070900cd150012080a0b5000180800c081ae030001688116080dbeb0001dc81c60800a3901e930838c080178d2a4f18807c088d3170001208128080512300041081480ef940000608029a7019ddc801a08004cf05cf8080040a58580080030c88002408092c50011f0802eba52a40054081365b000144802cbb004c0088,
  0x3f960c003208006cd009560800a0800d6922c3ec80440decdc002808438070004bc801e080446f035c5880020802c6901043c804e0aa8a800a208001670265fc85a40a4ebb700000c80121ab488005c4251100018080501d018b808096080b4f70019fc80ca08118130012c0805c08017a500263880103a861800f0cc43f80014030a60005208009853202bc804e080042502dea0802a087521b00003c803e17fa5000343518e8001208051cb000954802a3e44b00014081e5b1000db8805a1b9424006008121c1000dac804808f43400c608000bf124af88460026b3804b00800fd1002aa88044331a50001608dac8f00003c8014080b7470017d480043473640050081a5c3000b74803a01c620003808565550000708022340fd4003c31e2c4000808079010001f4800c168bbc001c1bd71c002a0800ac100cb40801a080008301e46c800a02fe08002c,
  0x805c0f002c0c8036080461301cf00800a6000e4001e707910002a0803b7101faac8018080244300108c801e1631d0002c2946580034080f689000f908024a9a44800320800c730c22cc801c080163d0ea0e480200803a790104b4802ad7bc18021051a478042408003df0c23d08020080141b0705b0800a08072a3002dcc806208021c702e1f88016155ebc0026458e40001c033f78002c080074b011770800c09b8b801a808009eb1221d881100800f255057a88022080006b080011b27b8a5003608103db002e98803c06d08000ea76335c011040307c005a0806d31000fb8805a084148900022c80540830ef50004ac802294738802780800f170a3948812a4ed92c003ca8633c006208012cd0013d8807c053c40029008073c101c52080b80800c5f00c81080320800d81005eac8010180000735a084800201c298003408006d90069c080680cc6b000100803a310014108006,
  0x8010c90018108084080065b00ef98801c0800335585390804e144e7c00142200e40016177b4000020805441001774801c08001a34ca34c8012080317301cc2080981897f00030205370004604e75c005a080545502103080c295b9b4002e08008db002e50848c080115f0031c8806c0d0d400080080010f05d1c0804c08009d900b118836608116f50002348024033504001404243c001208010a30063e8802808000df01c6c8806005a4f8001e2bec84002c1d99140034080364d00201c800e0804f070002e0807814fcb0001804288000661a24e400220800b2d042c90804a080767300020c801808016f70c51f4801e0801a5107ef5080fc65b1a8007e08004fd3a267c81602b21d4020007697c0022077b6800fc080006b080017f02f581000c08000e9060eb880c844e6a8012001fd38006605cd9400466c33c0027808028d90e78f08072,
  0x80028300981c80980809a4f00455c806404988400621e5078001208b305d000044807008002810623f4802c08926cf0000a48006080b71d00041080a828724000ea0cec2c0124084c0c02e808008e19fda0481aab5f08000120a8dec0002970c7800420e30e4003c080081503bca480360801d1b0029508010080022308003a9009e7100500800095038bd080120800e5901901c80060800f2965de00802e78e9ac00c6080010f0800301034279007a080e681001fcc80520be0800038080170f000d30809625ad2c0034040c2c00320800841014488801808403bd00006880060884b400047e2acc0042b489d0008004b47000841ceb48002876612800da5e34b400240818c710004dc843e36358001b00806ee9013d60803a080004f1ad54c8002080041bc2feb880120800305070d8c803408001df034bb4803c08012710730bc8006080285b01861880a2c8e3440032,
  0x99160005808035c30042f0800c080164f0061f8802050a45800340800095023c70805a0800f5b001b0c80da1d03d800fa0219fc00320800eef00a7b08256087539d0001a4801e7d61a8007806c6d8035a0809b9500078c82b80815db7000c84800e082090300015880425b93b400ae08013df0776988022132ec4001a08030c7002780802a080065b4759dc8046080035900b220800c08000432811d880203cc9c8001e076924000a105eb800440802f81013390803408001f7334b48805a080bfdd00327c80120801777022e90807a0ab9bc00be0ffe40002c029578004c0800e1d00bb50803834f12000ca0bfc7c02fa62425801fa21758c004605bf6800140862c03000050802a02576c000a1b96d800840808d0d00024081d008262c90000e0806408259550005b8800c080020900ec40810808084230005d0800e01bbe40028080c0190020648048,
  0x8023f904b870800e03c8e4001e08009434db71880d612210c000608001c1022f80801215675c009e081718b000aa0801eba7e94003401caf4003808020690149448018a1b7b4000603d030004604461c002a0ca710028a0801877089d1483b811070c0002078778003011b6280010073c380024080004908001914972e1005a08004d53e820c803c628fbc001e02a9a80024080052f004dd08066115ac400ba3bac30002008003d1003c50804e11188c008e0803e5703793880a40803ba700107080120372c4003a8cf6b80050080235307064880480810399000268849e080de19000704800601f5e0035e08189290001d4804e080059331d2388014080010102b8e08030778780002808c2c2f000030803224dc3c0010193b54003608004cf1152c0806e0800f25171314805e1eed480038080074b188f7880060804a7d02ec1c8006,
  0x682f9000960854f7100008c801e21f598000a2c7d7400aa022ba000188950100114206bd803100802bcd009c7881ac08018490137f0807e080164f00f0f4800608000bf6b16f880120817e7f001064802e08024cd0015a8801e0843def00036c80a2081a4e3001338801e08000531132bc803c08020b9001284800e0801cb7027f288010077bc8006e08068390009c4810c08003c706b22c82220bc9a00050070fc000547f0e98000c0806ca90055008022082996b0000cc802422635c001208014cb00e670803c03af68010a0373f4005e97ce18000c0804e9500069080980800e092df94080940800097080013302d16901ac080524500f3408018081736f0000b080a8080c7bd000140804e0e57fc0016080018502122880121b450c00a4074744002a0a62ee500000881080805e850004b885883307d8001c18a320001208000fb787b84800c08041090010bc800c0807f1900066c807e,
  0x214ec002c1f5d540084080011b08001af02b8a50154080cf65007224800e0805d0b0002788072080f69b0012a480060a4e18000a08004fd11e8e480c60e3358000c080cdfd0003f0800e330a0c004207efb0018a113a0c003e08003df0800647007301002a08005db03acac80a823281400460801aab1003b0801815d4a000c83bb3d000400801dc5031d7081800809ea100a35084d008003e5003ad08018176d4000fc086308000a7bad040012d0d370004808009492355008008046b700004080074b192e5880480250380008081593b00023880060251ec00360800757002d10807008009854ed8f080300803d1b00621081400805d79003eb0803a3c68c4004a08019c7004508804c080009508000e53635d100368df4d400267ba05800acd1eda000a41a03f800460a32f9d00000c805607fd2000460b931c000e9d7e18006603f91c001e,
  0x80b94001008001af00a434801a9bbfb8001e0867c7b00010480840fd5a4004c08019a303054c80200804cf303de6480460c8fa0001e27be74015808012711879ac81360885d8004e0801b3b00330c808c080357d008a1c802808090c100126c82300802d43069b8c82400398ec00a20800089090a608052054b1c0012780078000c02ba40003c08056d5002a4881740800f59115920803804c81001264208d4004c088965d0000b4802c08024fb06695c808808006850eb80c8026b3c0f8000608079f700d16c801e5c0bf00004810a08003ed775e4004008004bd3945e4801808009050031d4800e08008cb7fd9c0808808002e300a4d08018100002b47fa00804e0813a99003ad4800808000d393071c80960776a802aa0e766c04d00800989a5ec9c809408006b90053ac800e0215500012d0f88c000a03b058009c18a98000360800eb12ae2bc800c,
  0x80393d0123e080ea080470500a9dc803a0800529819918805008066f500063880100801d71051be8800c08000170b9a0080320a30840028080015d0b7d2c823c4b70b400100f24b400c20800cb30d3c108052025b6c057e0fca30002a0800833012b2c80160800be1064fb080120802ff90008c48008040c7c00220952f8008608021c7000e4480820835e25000198800c08000596d137080a808005c908006cd0031e100380800fa7037cf0800608307f70001cc8034053544000c021d14008a6af47000380800455249ca0800608073030112b4809c08007b50879ec81a20801387005bc8802a100001165edac801e8911380044618b0000280804eaf0050d0801808341e900048080a8080032b080042701b211001201cb3c007e0873d81000030806220b9c401de08003712b7af0803e087293700007c83220800b6f120d5080e408003293e530880622fe6e401120804c07009960800e03583c005aa4d970005a,
  0x800241010c80804403261800120801a210379ac8016080065308006fd003d6900e012e908005805ef0800620801b59025a44804802628400107d8ca4000e039658007e0b6c140046047ee0004208003378491ec8018099144000c08009fd0fba5480080247dc00600813dcf0001ac8018d6abe4001e081e757000818800a08007b5d9d4b4805475fd7400660806fd7001110815e3541b4001e0808dcb0005d8805e49fa940002080a88f0007a880d00918cc7000018807408015670021108040034b900032081c463000094805208017090575588018080143b028968803208005db0614fc808ac82ea001c808232630000d0853e0285b400901366d40018080079f00372c804208080e100084080146a51b8002201d91c00060800dd5008da880500858bc7000068802408002b30150e08046080038b03dd4c80720803dab00135080080775a00030080425300190080f0,
  0x801597001314801817829c01020d0b6000c215884c00ee08004a9182a0080500902d5b0000208024b1c9f8000a03e70c000e085bad5000068800c080fd85000cb08018080cf37000520812c08083e90004b881740800ad903e4e0808451701805140ac830003c2a9ac8000605c9940014048b14007c038214001abada18002a0804d9b00114480047cd484007e930300001e08027350069b480aa0865011000050800a08002390a31c480320802417062638800a02a6fc00904d796c0050897734014808090850008c4804808006bb010d6481287c6064000c26fec4010001ecb40014080358f009c5c802402fe340064080023b007614800e0800841086078800419824000080804ce702cbf0811a0605e4033402577c008c07b92c03fc080003507075c801c05a0b4000ec08590002219767c0036,
  0x33950001c080068530fd38803602df9c0038084740d0001fc801608010511cc7d0808c02ea6801360804efb006b1c804a085e14700009880180800a9354777880060bb223700000480400803b0303303c8036081f8a90005d084040800bb9016328800a08068e1009eac800e66eb480046050214022e9c61b000149b76f8000c08000670295f0802208001cd009e94806e081da4d00029080641e634800a2163b54019a0800167d78cf08016080352d00264c807e08000e9bd9eb8808604718c0082080229d0037f88008292d68001c08001fd106a70801e2104ec001a08008dd05716080720746ec0052080035904012880e608000f1025c9c82982210f403b4082ddeb00015c800208000530800089358ed1001e09e6cc00a807a36c0016084cb8300010880180835ecf0004c88066080003d07ac4c8020080430702c69c8006080ae4d002c90802408001df01dae8809a080011505589c806808073f301199c8088,
  0xf2df000da9b4ab400180ad0cc000a09bb3a500001881b601e384002a0808c27000ee8802608001910274fc80480c910c001e39f2e000240804c0f015e1880105b612800bc1ce74000280800653002e5080021c742c00309d74a4005a0801a05011068800c0800bdd00214080a80808fd50019d080d80802ac50140c080160801f510ac5e4800c020e5c005c080186700557c80820800049055bc081f4080048b4138d884b0083adb70000588036192c4400640800dd5068a3c80540865cb30001d4804802fc04001808002ab00839480020b754800166bd15c002617fb60000a080b3f900bf04800e081159d0000d0804601e27c016208086e90067e0815608042b500eed48032080b2bd000730804e080c6350070fc804808011050018ec803408002ef1977fc801e0814d41000a8080c008003ad258c008396080057700aa0480140801fbb002e6480101040ac000e0805beb000f108030,
  0x19e4880072083db4100004480460804cf3015fd880de07e294000e0800b0307e0a0805a0e85a4003c1ae7140078081846f000674802e0810a2d00490882c40343e0008cb5b75800100e4e88002a0800047080009533bcc5002c08c05c300004c8054043a54000a024a80002c0851f80030080094300be78813812f508036408073e70004b080500800925002e90805a080062b08008dd002b85004002c6c40038100c0c00829be4e8004e080562f007b54800c08004cd13761c80085704ac0042935f00003c0846039000478802408020290161c0805a0811dc0192254fc80024080134f01c9a0801008008711d7000804e037ca4000832f30c00b2d49c10004817cbe000262de30c015408554ef00006c804216eca80162086a6c00fc1df1b402e408090e9001e148034094e10900000c8050080008304f49c804c0800ae703d404802a,
  0x80812f0006788038081ecdd000b18805808090af000af88060081ef6b0001088014184000001008003cb00d7a0802c482708004c06c750003208006a1008fd4800a0801795006798801e0841dc10000b480bc481c8400220b5080001e08018850024b4803c0806cc7004854801e080013701deb084e008000e508003470566d10032704a7c001e2163d000640801093004c68800e0802afb0493fc80180808af500c764808e563100032a06c624000e08002f500b7508036060f5c0060080662900268c801e0803e41001fd88030096248006a6109bc001a0a69c0004c080187711e518808a6f2364007a0820741000e60801e1826e40022080058f0040e080440800dc90245d88052b1b97c001e0316f80120080183b00d308834821da28026a0802fb308091c800eda58280012080f7310002fc808208009f700d290802a080232f0030248008051bcc002a080015d00c3588018,
  0x802bbd003b10800208052bb0260cc800a08048790033a880060808b91000e3480421761a800120806bff0013bc806c05c6340020080047f040b44803a041898006801f76800580805083002ad8805008150730003588016080013702c37c8030080f0a90001bc803c080edfb002fac81380805d4f000c9c835c01e304038e5ebed0001a2a650c00120800e7110fb38808e08004435fd1ec80260272500006085cfc500004c805415ed1c002a080004f080006b386e1900160809e1700561c8030019c4400680d6d0c006a0848a81000168806808b17eb0000b8804293371c0046957e28003c1f4820005008000c1013c40802808009a30087f0806e08004690800851003e6d00040887eb300008480ea0598c8002401d55000420b985c000ccdefe40002082e00f0001d0802e0806265000294802008008db0139cc803c08f118300003480a60617d000fe0833ae10000a481a21a40f00054,
  0x8002ab34d9e88012311a3c00080801931139a248046080002bcff7c88084335a9000e00813e7d000610842a4438ec002608003f1010b70800a0806845003684801a0804fb701d8188012da21bc000a08003370790508080080067f10c9d080160805a130013d48014080acab004924806426780400ba08009ad0543c081ec080b01b0038b88062a5e6840004183f5400080c95cc00b40885f8d00006480520800bb7001f80815ca2280800e40b5b00007205ecbc0008081bc9100024480289bf58c000825ecdc0006036b20003a0800a990cbc1c808c08001f3053f44800608023030f4a9880061b310c00120800511018d788738080161311f96880360802c3500172c80403a916400180800bcb18195c803808206f300041c800c0801f3908276c801876b94c001c0802ab90056ac803e0800751002a2080409d42e0007e08003cb19656c807208086390031808036080028d05e6748012,
  0x81c175000ccc80200800551867bb4803008000e30118ac80961d49680078080e68300279880ee0844aa10001a48176166f9002f4085d58f0000c88004477060001208002dd00c444807a08057c5013198801c0805d67001b908056080461300064c809a062490002008007bb003c108028767a6000da07b17c006a70f3f8002a46800c030203fd4000c008006d904bd40800c2a1298005408010930d1900800608051230026b4801c0803cc7016adc800608153e5001ad0800605f75400540880c570000e4809808005c901363c805e2147d0010a49e4cc007c08018e500be4484700800abd04a434800c08bb55b0000a4800a0800fa301ec4880300804ee9022e4880300dce18000e0ad62c000c2aa80400820804f09000c008044080a40f000928800a4e405c0012080049306c84081404d9cc000540860c0b000098805824730800200c993800540227800004,
  0x80025729a5d0802a08141f5002b8c801a086cf7d000028808e100048101392c814c02a7040046080d5df000108803c0805125000450800e02f6e4000601c898001c080009d0800199098cd1001a080032b0acec48096414d900016080303b0459fc801408035a10008d480300800c73003f1480160800089063e708174080002f3e392880de0810777004cd4802c08004e10033bc801e04aa580024041c900078d97140006c0c9c8800060d582400223d3638015e32a3c4008a08066890033b8850e03d47c00740801f4b000a3c80460817015001f68804a73fc9c0004ac3734001808058c10241ec801e080a3db008c108020082b3eb0001308028139860001a08039010384dc80044134cc0008080059f14fb24801ed64698010e0804be90004ac80ee08000970800683020b2101da08011390b6de480c608092710004e080a80810f510000f08026080051b9de6c48048080044f00aa148054080029510b7f4801c,
  0xffa9c02222610d000041104d8003608008ad001bfc801202c8f80020067808004608028030050ac800c5fb49400080815d37000afc800608081bb000238807c080b58d0084c080080b99b000720a5a1c006ab0f568012c08003371d3b2080304841400068735fb0000a080e8eb00023481220800f0d1086b883fc080110b0284e083e8080935500e250802018cdf000040d1778001e08026c300090c8020030034004e080022d0154d0809674e274000a0e2890002008015d70178908054080623b0042588004080018d30aa40801463489800bea244f4000c080064101764c801e080160f00bb088050038e780064237120003e08004d5002f148172080052704c380804e081e2410002948036033af800ce081acef00017c8022d69a58006c0802fd1000540809e080a9b100328c804608078790083b880d406cd1001788e7be002e8,
  0x435b4002001e31400041ce8c4002408013df3ad544804a080006d3a63488006236d5c002222852800240800d3f032220804e0352440032080153d0012a0807808005f322de10803008075a70082f08072080715d003b2c825215d258004613893c01949ec62400b403a8c400f604d2c00384100003d12f808807e08056e70009bc80060800b9900a730804608002c51587cc801818837c003608093b3000888800c0645f0000c08000e304db38804e07830c00d204b07800146bcdd00016bcf3c40006100007146bdc88054082a38500009080121c6f740002084d497000148800c019750000a08007e10ae33c805a09d368d000018804e08047870036e482244400fc00ae222a58020408001b1012340802808006fb87af5080481b2160006608001af00e6f48026080786d0026f8803a08000a310dc0480b408a557700003c803c08eddc0170,
  0x67a5c003a080065302f3588098651e6800220479c4005a53a4e000140887de10000988004080013705a750802a02e91400660306900066080018d038d3c80a85ee75c0026108c6800160803437002e74808a092298004e0800aab6cba3c803c0806cf500024c80f008006fb00ca5c800c080187d00468c81104802cc00de19b140026801b0300198080240b0006c081640b63680012a4b634002e080023b31ce18803c4e7e00000669a5fc004e01a058001408006df141fb080de0b40d4004608002810b2de8804a08132d9002f7480420821f7d000070801808003b96bd62080780805aef014c908028080002f288d208002107ffc00162439f0002439dc98046487c6a0003aa5b0f4050a7357f800181cdb38002c623150004c08efee7000018801a08008c31ff7d480042ba754001804584c0018,
  0x80033ba17e24802214b998049208156d70020dc802008005ab0213a480960800d3f03464880287c5d0800320cfcec009a080c6850006308176081ce7f0001348010041fc4002c66205c004208002ab0d8fc8803008215c90000f8802e080187f00960c802018194c003a0809ba1000828802a080410b0021848012071ee000fcd657680068080035b00e28883824d50d4005008ca60d00003480660804dcf011528822c15bdf000d208038dd00c51c802a0495a800740801051002d10805a080dee300010c80280800cb5001314806801c8c40016a71030005608008e1001ff48012080b39b0063a080b8080025900b430800808000711608a0802a2decb400b207591800180801bef050dd88044080076d01cdb080100bfc10001414ae180046b37a7400aa0ae568047a08169b100076480a808008f50856f4801e08057b5000478806c08002b3220ab081381262c00102,
  0x8b0c050000b4802a083a1cf0001c8800c0801a7d0091b0803008002d703d17081040804db3005828804c080202d06705081920802cb300666c814aa1a5b80072081cb9b000714801a034ee000160803dab003edc802a080020b01c4a0807ea1589c005c141bfc054cb448ec000a087e1450000c0808c0908980024083addd0000e0801c08003f1074da88062080d01f001324800c05584c0030026d04005a08102370003e880b81c687800380802627001888805a408ecc00221b6c6000f808016eb21e1d0802808071fb0011a0806c7871e8002a24612c004204b6f0002c0804643001e38801008018f51c0c08802c51e1a0005208002a108002d703b3f5003c08009ef00f41480b4131b74003c0800f2547af84801208005d5464e80801237a2440234056c1c0030126f54002434b5c4003808212d5000254800a63e56800306c3768001a081027d0044748024,
  0x81cd150000cc80300939d3500003c8072103608000847e418001e08012b311bcc4800a05fcb80024080d82500189080d208033cb0285e4803201d378000a080061f0172ec803c0814d730019ec803e0800577348dc0800c68f968004612ec04000808152a10000dc801208001f700f8f88046c6f90c002a0809fb30035e8802a02a5c4002002f8f4000a08151bd000360805608004a90ac0e4805e28ebb8001808122f9000b588072080026b15f9e480200804633034e8c8094084f9e700009c801e08009c71b1bc080c6a36a4c00200801bef0f112480be4ba368008c0576a004020ebabc0342799648002402ba9000520802923024fcc801e08002efc1f1108050080074f093850801808008cb003d6080b2080b5e700867c802a15cfa80030081757300166880440a0640003c080e84b00192880280800a750390a88020037978008a932e0c00346c1c140030,
  0x80b9dd0092d081341d01c80094080004908000bf0b63410158207a70012c08000e90800581017ac9010c49aca000027cdd1c04ec1a3d64001004eeac00722f0ac0003e08003d101c8d4805808014d512824480028fd37000240233980064080004755b900803c08011ab1b415880182779980056029284014223c11800200c2468000a080595d014c4c80260803199002578802406ebc00052080267b0008ac800c098cab500000c80600a40ac00180876759000024805a08000490316e0808a110a6c002a06a308003c0800617097200806008029ab000cc0800c195078001865ee48008602608c00480823c6b000104801c08085090005ac803e080052f003098801679ca04000c080685700fd44807e08112eb000168800c099150001e044acc00960801d4b000888801401f24000dc080328d00082880260e720c069c0447440064,
  0x51d380026080c9c002a0807f390100b8801603bc34003e0805fa1000530805e01a85c002008004cfada64c803ac7b4e00074d590e800280801567013908801a06728c001e080022d00f848807c02ac0000440802c35002ac880580802501067908800e08bdb4006c0e560c001c08005c90034bc80300c026400361c563000560802807001fc480360801ab1001688803c0800e59473b4080880800577ac941080684c09600148081d6b70000f083d208034d3010a6481c808019fd006dd4826a05bde80044234c40002a0cef14002a0350080006080349702d1f480402c454c0044080551b00130480a60800fa70055f880504629e8009a083b98d000504800806a3c4001e080033d008728800c5d590000062a973c000410c2e4001a13a0f800101bde180092039b5c002a080eb85001060801c05b068000c,
  0x80349d001644800e0800fd9015ce08040d94160002c08d5d7500005880a2045d7c001e14963800c608121e100020c813608a801f00009080661a28e4004208017ff07b480800c0801069001bd880500802d4d061e08804c080068500ff3080180801051001200801208000a317b77c80320269f8007088ce1800b60ac264003a08027e300bb68807a080059504b0c4812605d66800900405e8018408021c7000e1081ec08052c300b5c881b6472c8c01205f2c5c00920887275000098807604b75c000208025f7001948804610b93c00560800aa9077380801cc262c800680243b800120b8c040004080222b005c34801e0809f6d0002708026080128f126064807e0c8588005a08002393440b4809a0823b930003608110080033b9ff5c0801c080259d000d0880e63fdeac04a8080139f04f2b4808a9a16e801e008a258001401a3500048080003b0733a080c4,
  0x80001d080004314c3a1000c09ee8190000188056080329f018a8480700800371039bac804aa7f5d8006c08016f701dff08012083064d000154801870bdc4002e08013d5002b20800c20323800080806ae1000898800a080033509ff24803208000652f6840803008017f5002fe08006113a2c04600801ee3006fb4857c0530dc004a060bd800122ebddc00040800053080033b02c905001805d59400564676800010080127d0090608026080016128e5bc80188c038c00600448ac00be0805ae50004c8804a0267c400280800eed075fb48012260160000201d95400300dcd0c0030080dd5f001c4c8028546b1c0018083f45b00015c800229ae680046020d540072a53af8004a08037f100be9c803008027d10008d48048205aa4004608cf8800420387cc00726594300008080013d08002c50231e10018080cbd700013081cc080040902143881ee0803af30011148340,
  0x6cea440174080008b08001bb04f90500103885b4004a0802195024800801208914c30000dc801c02013c002a080fd99002670802c447aa8001008004eb0031388098080006b09c45880a005afd80048085e2550002b88042b07b4c00a408019b10008bc800608000c104f60080e80801f6701605080300ab630000c050a4801dc08001158c6c0084aa0800e5d001d3c81900803623000f6c8014081f8a30002b4806a08025cd018b1080061989cc00360800293130548800608004450322748024080f3af00111c800e0809f950003288030211d18001c080738d00ad7080120803199047b7480389255ec003c2303cc001808008c3005bfc80420264b0002208048970003e4820a072768004a080bb1f007acc80940800fa100926483360800b1141ae70800e036d4c000c0800025080044307f90500120aec88037609fce4004ac838880034086f1870000f0800e08066310003148046080082100e0288024,
  0xb31fcc00120c5418000808067850008c8807219a1bc003a0800053a0e9c0800c080a63d00d7e88066020cf4003608034c9002250802a08b4ac004e080a00d0085808006080132d3739748044951f7c00420800449080051100a74906a8081980b0007b88132089ccb90000ec80c006c3f4005a08131dd00028080360da2e400060df5e8007601ef840018cf690c00242f78ac00180806fe300081c801e087cecb000048803e0ac3ac009a04cc3800060832e090000e48050cee784004002f2d400060802f7500f09080067770cc00f808001cd08002a50096d5000406489c006c04e71400360572b803f26cf91400300977e40046080c031003558806069f9a8001a4488d4003a1bf8700008968d40007609b37e500000c801808001a300cbc4820636783801540e0970002c09a078002208043ed01f3a4805c,
  0x800c070c1f3880c8499c780078080077312afd8807e051814025e090dec300002080103800003b97a80827608a4a2b0000b48012080159b0092d08056080018d02b10c810e07c238013c0811a23000ff081621ee184009e1831f00042080061705011c8052192468003008014590b3148805608012cd00169c802408230a700008c805208048070014d08006080794b017db48036080155f0109688008c9b5580030082fe970000b8810042e5f80096080b14100690c802c4af06c000a08000670dcbf0806e0341cc00040801c130016d4805608009d9021a008108080346d00709086d8082e6e50002c0802801b0f0002c08003a9065a88802a0818d57000f64800a080010d02be30803c08020ab14db88804408016e100db5080c00800a4913ca908036081a0b90006c4800a080d631006ed080600814243003390801808001156d884080180800d2d3fecd0805426986800560614e400040abf26d00000c801e0808b210111788096,
  0x801591000c2c806a08006c5058878803802f94801020815db1002e4c82ec081990700056483000800f4304a76c802a040308002c02f950001008015490a6770804e0806d4f00320480360821aff0006d881140800443015660807408003adc877288012283fe4002a080094d016dc080fa080153d0050ac803875ef2c0070080b047006bc4807e040980003c091bd8000c080001d2d663080500801105000eb080485e0cc0001008000d3080025f1084e100202ec520005a65410400540807121000b8482a60a7b77f00000884a8081c303000108806e08042f100178c802e185010014c0722a8012401fe9000060800a970781a4802ab7bd90000608009711bad04805c01f61c002808004259ef55c800c5867ac002608018a7052918803c08020e3021200808e08010f34a2c2c8024080017b012774807e080010d080015b01b361000657ceac0050080006508000e9024be5001243a890006408001d32f14388018,
  0x79308000641184c037e0b8620010a08015050b011c803a081165d00010881ec055500002a0810a03001e84803e080051501de9080cc01f7c8000a0809a6100042c80140804087006b748004846c6c001a08000b583b420809608012b3002dd4801e1b90e800c408000bf023430806e02b6dc005e080006b080009d06ae19000e08006c538227c801672291000080866095000040807e0826b75000374814ac4c810049e5c4c3401c2331fd0000c0803aeb018e78800608002d7007d6c804008095e900a914807e080ac4f008b508006da2434001e245b38004203267c008a0800d3d303d50801e0816169001f44804a08e282f00002080c40800f31008cb8800e01d24c001c08002f901eb04802a080007108004a903b19100300803001002850805a0848b5100003c800e08008510a43c0801c1228c800060801b9d14ee24804a05ee580042080093501af3c800a0803571010710800608001610236dc8044,
  0x420d400480800cc700131c8010026cdc000c09c3b400080673f4000c05d89c001204295000546a2f680010050a78000e290aec006c0801387006df4803008023dd0009c48016080006d29d52880ba022af400200802e85000884800c0810e8900052c82b008002ef0068c4800e080395b001a6083be997a34033e08022a30a2b088034080483d00f9c08008149050004e36c20c0022080260f00b2b0800608094e1000d5c806e14e9480048413af800100803e4100295880203b44a80028275088000e08e054004008001335af0fc8014048844005e02be18006608004a9103a94801808086870001ec801a0480c8005e095276100000c80542857ec006203845000a0057d5000320db934001c09d1dc02fc2c3e1c003a0e9c2800121c8ccc000e01e59800583c30480018,
  0x6738e40072080025900b790806657c204003c0cfc24014c3c38e4022c0834e67000144807a08004810d68f8802211480400420806ebf012de0800e08059d10177ec808202604000320d08c40046168630003808003b90795e0801c0802209001938807e08000a3020e44801408018d700385c80f445921c001e05eda00036d93df40056080a099004e3880600803eb9000d78801c0fcc30005a080979300027c802a080164501e918801808010510021188002d02b5400180801d6308347c807208e180005408000a70d6388809c01d26000ac816708002a0824bf500051c802a08021490a326085820801127012a4480300ebee4001401f19c001208118810013108048080044501012080d80800b8d264a708286c37c44007e594138000c04d55000200800061210170801cc5c508007a0c356c001e0af1761000008800678e524000c,
  0x32014003408137a1000234801e08002ef7a584880f6083c5ef00015c80208da16c003a08000c7080026b09b869002408034e1000450801a07dcbc00aea49120007209764c005208002331288388096840d8c003c43c7f40020080269f00091480600802ce10042dc801e08859db000038809a080003b08001256217bd02940809bcf0059ac82e40cc74c006606b9a80046249dec000e883d60001e01e724002a04b050002a0800fe90b4214803076e404009a99dfc801040801741126f20804c08df18005c01b050020e5ba5440020a80e440076117a9800240800c95009c00801a3522440016080044f1ebee08008cb0b10001c3bd3a8001a04b3bc0064a94f7c00360802077016c50801804404002cc370eb80252085710d000074802a180bb0002265d66c002a080008b02a468802025bbf80052,
  0x80756b004b40804c08003d1010428805a082808b000bf4800c08016f7002a848020083d78d00055c805a08453bb000418807c08011ef04a610802c0837f4f000058811e07944c005c0b85c4001601f9f8007e08031a9005994804806345c00a4025b94007c080049d89b83c8104cbb9b400520800a634db200815e0801a0307914484a808002cf0800509009f6d0026131398000a032ba400ae0d7fb800800802b55007dd8801c08000a70800119031b01001e3d4244004e3f6af80066080d31500012c80f8122cec005a30809800be2311d4001808015bb0052d48030080bfcf004c2c8012080283f00a698803808008e14da95880300813ddd000d1880480802363001a088022049dc400ec4fe4f40018080078b542044800c080001d0b06448046080096b004998804a083e34700019c8186091fa310000388442280b0c0006080a31f00016880020d0b2c01a2080580d0012c080de08016970122348044,
  0x86cf10004405bce8003c06f59000360ea1240012080078b031160819c1902180102080067f3d2bf4803e086e6b70001e880420803b230106e4801c08194bd0004a481ce12921000da0809ebf00032c82be080025f0800515005d21001e080683f00062c80aed42d480022b828f4000208001510170c0802a05eb9400ee080fe9b0011d0802a0368dc003e2a3740001c5f7e88002a08027c50098c48080021fbc006608005b300f4e8832a08000a708001010b03cd000442a764003e08006f157355080120fec84000a1cae3800541fe930001e0dd40c000ca917fc00180b6d54002a28a7a801620b5fd4057e0802c39009cb8800405b1700008047f80000c9e3e580036080222b001dd4805e8673c0001a0800a671d041c800608001a311ff00803c9a68c8001c080163d171e10813e1fb33c00483a356c0002,
  0x805ffb009294801e08008f505cfb8806608293a500060c80aa0808003001c1881800803d2d0015288046080b0ed00081c80ba07c428001a08cbd9100008c8046080006508000bf02d529009e0804eaf0006948046290670017ccbe5c80066969c7c001c7b0a8c004808003971f514480126a3260000e0806bbf00025480a604b978004201a9ac00c818000131496e4800a08010a5000ed0800873e980006008005cb0db64080460196ec001808005ad1bddf480060800577002c2880360458c4002428d1b40018206f6401aa080100f001d408092a0cdfc005e0800c2576ef6080b4062838040208004d504029c801252cb3000da08031c301723c806608050470004f080100d7e50006803352000460802c9300152480080de9040052081396f000de080140ca258007e0803fbf0003dc8016463c5000f8080062f9d7f20807c1636c8001205652c002a,
  0x1afcfc004e0802597002600800a08000c1123da480f207aaf800ca1147140042068d90005c0805a950003988016022644001408050ef010ccc80a8080083f7f13a480160675180050021298006608019b5002fcc802e6af86000540802f0b02bf68800e085820d000044805e0817cf30007e0802a110484007e08000b502067080369fa02c007862247c00420800dcd23235080c20804555027ab484660803ee10005a0804e0800c9103522c8002080789700320080160806c97003e34803e080011b4a49c88054cdf7500036079d2c00ee080187f24e028801209246c002c02a13c00760805171002d00812e290834010208006a3008020802207c40401860804fa500741080fe069ddc00ea024f80004617bddc000c080191b008bbc800ebfd5c00028063f90002c08028610235b8801c29cca000c807ec70040e0808e1f001c048040,
  0x353e8001a1e4d24001c5851d400120800043080007f0730c9001e080079f009c54802008005cf1c3394801608000b303bb80804a0801051050ecc80480800c6d3ca3fc803409fa8c009860391c004608000ad05bea8805a084294010e0800b65124458812827c748001c08003351f46a0806608006d37c6f8c82940801e4d008a0c83728721d800bc080a32b00b3b0801e0801b3700aeec801e08018d715c2788018080aeb9005d588040080026500dba88024080035b4ae560803603212400020800a8b001e50802a080050900e03c80a2032b48006008047dd02c1c880180319d8002e0802719026d548008086bb8d0000448006207610004c0804e8b0056b880f001fe780152088897b0000c48052080047f130290800e08024430593248024117e0c005a08013ff001388800c080003d27f8c0806a31959c00360ed7800114204d08052404c790002408005a71cef088034c187e00062,
  0x8063e90014ac80060996a800062a1a1c000eb22a60001e0edd7c0018021cec00064fcc78007c3cda10005608002a504e284869a1e64b000b608002f95be8d4805a080077300c490806408000590306d8800e26c2cc00120807507000218802408004ff0c2ea0801008976550000c080301bd620003c0800101aa11688024080b40b004e6080a208008a51b6a5c80a8b68674005408056f30076a4801e080022d047f88803008000f103c618804e082ddc001aa11ab8001e0932fc00240808a0b00f35c801c08011c301c7c480680372ac011854f8f4007a01a3f8001c03ecd00044092c4800700f469803622c63e4049808290330009d4806008010690018ec800408020ff01472480260803af3000fe080ac03ac68001e080022d0117b4801e0addf000548ab208000208019b100148c802abd5950000a19cfa40042,
  0x80002908000b324f6e5009e0800a3936395080040800f430010f88002080008908001190355f5001e08a07c3000038803c08007cf00277080a68b8864003608000e9080031d055309008046cd380016080123105358c804e0800cb5002a908008080109d03f5c0801c08007095f0ec88084080079d001e008048022050000c09ef043000018800e0bfa2bf00000480181ca81c0006111d0000182b2bf000160816793000eac804208000a308000a702d5a1001213302c008408000e5112efc811686159800464f7ab400480806511000fb4836601de2003de0820c45000ec481266fc288005608356710000dc805808013f32ae5448006241d70002c8564d8002a245914000c15f604006608009ef0060a0801c08031c300a638805016fb68000c0800a971fa510800403b1a8006848aec8000c259600006008008214009c08144069f580010029658000e080d5c003608359c3000470805e,
  0x4032a000dc08000b535ea2880b008008510ae44885a408003f5065c408012130bcc001a07a3d8003c08000b308000c10297d1003408000252dd278801808013ed00be98802606a8f40024080017f023e54800401f43400960800fad3a8b708074080189b0016e8801e080161b02593480422f97c8008811a468024e08002c531112c812408000d30599dc804803efac007489489c01440802fb30060bc812a0806ffd0011a081dc082e96d0002c88138039e68008e103944000c080006b080030503576d005a1053f0003851a9a000a208025ab015214802801d9640012081417d00025880082f6558003c029ba0004210e5bc000a0804207001c08802401a4000098070a5000163e65bc008a01ecf000080746800028025e90001202451c017612d8e002d0042380056e0803b5f011514802608010f100dfe8803c082e88f0000a0800a,
  0x8036bb000708805a05b7340078054d44011a0800751028590836e0a675c023a04eca00138273d10002a10c84c00fa040ed8004a09aeec001e0805a2f00a978806a080125f0b13fc801402b30c010e0805dfd0002c080040801c73000888803605109c001208738cd0000788012080ae2b000714801408007450181f48006080046901f190800a0802e5707b06c80420b6058004e095ca0100000c800628b51000bc1b07e8006c080025138af40804808000434c2cb0827c221378044e62d2ac000e0800377061600803c0586b80058083dac3000408800808003e500cf08804624813c000208af2d9000098806c0800c07a1ebe08094084a680018080cd5b000df881020ea5c400aa0807b3b000230801808016eb003280803a01f47c003e34b8f0000a053db400620804c7300ef1881b008000e3b0456880a6080061f00812480f008078e500021c8086,
  0x4fc840316492ee802300656c800be03b54400140809b2f006704802803b51400063461580014080375d0704c080040801567001038802a080637d0007bc80540805ed9001b0c804e0800a3900e460803c080195101a418805c0499f0002e2abebc002c0803e290017a4801e081234700010080040800bcb059bf88048038ec800b4080030144d900805008016091522a0802a06439400060800815093a0080ac113898008004caa800ae1ce43c02aa1650d8030810000110800071b389190396080070934d4d48018580a54000a0800ceb030e88805a080243d00b6dc8024088c711000084801a585668003c046850000408028d90049c8800c080f0bf001d10804408002e303ebd8800cb86550000401a6b8001a0809145001324805e080a795000228803208080cb000a84808801b60c001208000e5294a80801a7ef134007c08000f1545ae4801801fb0c004e,
  0x80060d0090e4803008032ed02ce7480620800b9b01cfe8803408001b101de808024231348001a080058116495c801808088fd0116cc80040801f9d000e64806c08007c90132cc80500810e47002a4480300358c400820774f0008c8f933800240416f0001c0809a0f0040f880aa0ba36af0000048024080037709db94800a10000432f56c880861bcb9c001c0e2194003617e608003008fa57f0000188056080167502d4dc80840812689000104804e08034ff040918800c1b84b00148080316d017b20809208cc9c004e07876001d8088847500003081aa07c07401109704a400240428cc0070084d14004408001a502c314802208002410329e8814a083f7a900009c8030080015102e7ac80a276cfb000200804955024490806c0805a4d002848819c0806785000240803c08025cd00b508806008dd3800140849d3f00032080120801619002bdc801e0801ead092f80801877c230016e,
  0x8005d121b5388072081f8b9000b64800e080504500104880ae0811237000994808e574800005041fb60002e080085f01f464802a0803c430218d0801e02fcf40042080020b9035708144328c98008a0800043080020931f705000e0806139007618801ed695ec002807b4a4013208031d5044e0883eac0078c002641e2b8003601d4140012020a88001204f1b4001c080048100827480680800c5b01cc04809c21b78c02be0802051009f38809008034570032a880120800cb56303d480420bdc500082361f5c005a1f10e8001a082e3ed000b4480c4080ca5b001554807a0bf138001c0806e95017d9080300802cdb017d30802c08002874307c88016177444001a0815ccd001798801c0f27000114ba067800a406d390002e0d2aec009e073f58019c08054a9013a408080080ebc1000440800a082c3470000548188080a10b00baec8004081a4970000e485c4,
  0x56c280036082234f00011480025c9af802f80ae378001a080b5bb0002bc803a080118301fbc0807808002832eadf08138080007f6455a080200724a00046052d04003208003470077f080d028000053f6bd0c008080085d078100800c0812ab70002f8801e51124c007205afb8004c0800b11175e308186080a3c700b52c80c60211f8001412c6b0000a0803d1b034a4c823c080a111002b8481ead13a3000f2070b2c00881e7b9c0020080ff7100058c8004080f2b9004464801a0f92e0001808047cb03bb10801c08038350700388038508658005228c134002a0800e2103333081ac3df4c8005adaf23c00281a55cc003008024cd01e75c8020080dca900035c801205425000720800fa70ba6ec80fc081e185000944833408001c9008b1481ac081881b0006748046082c999000738802608015c10176ec806c0800e1d00810480dc0802c690025d480e008007cf017b7c803a,
  0x8001af012928812a08014e300f75c80e6080aaab003d2881d2083a505000324806e08000bf075ba8800408001fd034980802a02d51c001a0801d7d006ce8805208000b508000fb01f1c5001e080023901b0d880440809c67001c70803a056364009c080236300bd3c80180819bb50000fc802c88f574004e08005bf5c684080be0800abd0c2a9c800e08013f9001048804208002e3547054806c1beee40016080219505d2a082b40c575800c605797c011812096c00de0464400146080eacb0002148214080002508001151070350168084e3af0000b480960800557021cf080441ef8c8000a085458f000054801808135fd0007748002080dbeb007640803604d3bc001e021c98000c0801edd025a8080660800167114a4c802a8e5ca0000406d698000e0e1094000a3d2198001401c600002403ae9803240800e9534a1d080460800f071136dc81ca94c0f00108082a199000c40800a05178c0072,
  0x3c2100194080095903177880a08e75f800020800a21035174804e64143800ba0bf0d4000a080159b292380871004fb20000a19013400800800823003b9c801e08003710082f0801808d6ed1000020800408040670003d8801808ffc770000488074080110b099dc080040214980012081a5eb001a7c80a8080db4000208004b1064640800c08008bd14cfc880fc036130001004cef0007808000e908003550749a100a21843bc005a3ece68004204431c001e080155f0f6438802a0802285001a048054021ec400300800dfd00255c804808161a10011c48006082e6250004b080440801ddb0009f88010080bb5b0010f88026080c93d000524802a08172750013e8804c08001f310725080360800d1301389c800808036350298dc80520800d8b0c75f080ba917f1c00720813267000d68801a08001df08004cd0078dd001c0800b570040a4802a1043e8006c0804f07000d8081e20804e6700067c800a1e93a802c0,
  0x2b9dc004c0800af1011cc481740805dfd012b348066084364b000408801408f4799000040800a5d0b3400860c99e000048bab3800088496f800ee780cfc000c080360701cc8c804409077bb00001c815408018f5089fc48002082b0850000a080760b454c00022947d0001c080003b06da2880680800ab5076a7880343fdb000056080cef5008534801e0801979215638806608603b900002c806608001677c4380803a04bfcc009e02f8f0000c03eed8000a080049300708c81ca1b82d00136080e22b00074483ea081b4cd0001b08272081b4d300020c80242a9c64000608001a502dd48800c08000610512808058081ecbf0000f0801e0800e4b4ac784801409d2ed3000014801c03b79c00540a7034009808025d90008cc800609209000a8081a5cd000b00802e1bb5ec00140803a5b006c7480041704b4000c080f38f0001a4809801f804002e08031270056708060,
  0x800107080015b019a61009c080917b00b96880368ad1cc004c3fc06c012208007dbaf12a080460e3a3c007e273678004a08079070074248018080031d00727c801c0800943360114801e0803c1f0010e0804808013ed036cf0806e08009ad0b061481502c1e6c005e01bee8000c08001cd0105c080800c064000660800175080059500c58d01aa71f7a0014a080004f080017f037a3d040e080690d0006b080240800dc900153880724c1d740046651e5800600806a2b01b1c8803c26568000080804e8b0273108028080042d4f6da080060800e35003edc800e0800223218ea8800a0964c6500000c801e0f6f4800a8080de970003488054080001f28971080180a698000422f60c401700804eb5003cc4817e051de0004208016bd0103ec802a0800089080010701bd09002a0264240014085d1e50001c4801c081c891000114802608009a316a5a880640800017a51680802002e640015c0800e8f001d3880d03cc70803da,
  0x800239008778801455b4f0005810aee0003e08010e7110044803c08b728f00001480dc0800edb6337748018080011503c1748008babcfc0012a8c5500022080dac3000bdc801a080201d007fa880cc080010d0a498080ae0801d4b01613c80482a817c026408020c504625c804608001bb4f1ac0828808089810004b08026027aac000a055ef0003e2159bc0016c2d2e8004e08005db0bf00482e40b2fac003a0dfad0000c75efb80180d69428001401a11000460800eef01f8cc8008080048b2d28cc80a2149590001c095fb800140812469000e308006269eb4002408a945900004c801298576801b01a89d80060080008b1c03188018085406b000098800a1b156c00380807be900026c803a0201f0002a18a3bc007ad34468013601d5440062021c28027a081736b0000e48326080c685001298805e080b1e5001ee4809e,
  0xa7cc40078080684b00666c802a624e280008208988050e08008510218c48036080f02b001320802a297d2c000e2ea530003a080037310314c800c13cecc00242bea44000e1382c0000608020e703613c800408071f50022a48012035e3800240806217001ec0805608adfcb000034803602ccc80024283460003c082de71000088809c058f70019e080261500115c80100800b1b013614804a0ce8c0002208097b1001ecc803e0803109000c80803a0f141c022a0dd1280046036a5c001e08004a378e8b0806c08000f10d84c8803c0801cb7000d2080140805beb01475880120800d13006bb4801831ec2c0034c5d57c006e08eca000640b6f28033c080d3930052e08038b908d000160845b0b00030c80680526e4033a08004690137408030140b20000e0cbbcc3000004804e11a69800c60802ea3000f4c80240a8fdc002e,
  0xd6058002a0831b2b0002ec801c68625c00d808025b1000d2c80ce08000b303d4e0801e08c00b50000a48028a21af400a819d60400c005802c03a201f500018608000e5080041b0341c5013e08000fb3d8318803808006800be12aa64007a08004814dba98801c3f9060000e08001e7087eb4805a080a97f00b8d0800a054a5c00020834580006080824300bfa4807008447bb0000e4808c1f66cc003c080195107c79c801c154f1400e608000e9016fa88036080446502e5c4801c1b84b4001a08011d700986080ac088dc67000078807808001df3620b8804408014d500a01081e4080c5fb00028881e801bd78039c0a5880005a638474003a0801b370c82c8804803bd780006080326f002ae4800e025160004c0823d9b000438801408006d9006c208016c66e7c003808344a10000a48010039324005a0802b4b00ab308014a47bc8009c0805135001810800a,
  0x8002d7059c0481021391e80240080abfb000288829a0801697006e64806e0808a6d00368880280804337000528800208012bf01e45480ee7f13b800300f6828004a958a7400a84d533c000c0278a40070080bdeb002874800e0801e3d001cd080402b605000080800ab5116a2080840806cc7006968812c0800bdd0bab00803c080051bd7208880acd063500014410af80004080010d14610080180800b6501f530801a0809985007e74805e022da0001a05581400de0802d9d00e8d080b2080201d001d948006080056500a9808374835598043e0b402c000a09716850000188042070ecc0044b736ac00069df430001e08000f128502c8004081e517000084801e77bb300038080204d0ca700804c7f6ea800020c5aa400be080894500175880320807a150046c4807608000e3042c4880301b55c8003e063b14005a080149f0010188018080bff30007288030,
  0x8001250156e48012080e969000270806e1d88940042539ab00022046dc4001eaf46100020936d90005e5ceadc006c0800e4b00e9048074080283d004c4c8112025d1000982f8a2002880800a6105647080160829f990000cc80a408019fd00145480400801db303ed0c8002080e2ab004af8802e080668900029480120803c6b032c2880ba080127d011e74801a08000e908001b701211101560801ec1073f0c800a253cb0001a0800133080021d104c2d0028080080f1153d480660800035080009d48daa10126080654b0054fc82180742fc013603e6e8003601989c000e0800dab06665080700c43b00054299c88003661c97403ae0b8ce0009e0815e0300018480100d383c00140800fb300bad4805e0806f790002a080381a35f0000408000f118097880720251c40032081213f0000e080421a111c001e08003133c2ea0800687b5b4006c080051101849c8042153d180016,
  0x807a0f002d6c80380800757aa0a34802408ef7250000348162080013705c570802a08031ff02420c804608008cb021390801812f96000725c891401282906840240080f7d3003ebc80280802c930025bc8012a5e83800483a64e8004a0e34bc0024080295d03d61c804615ae00000c0321d8007e08001d30db084803618bb8001980805a2f0004b0808a080368f004b24810e0892575000060820c090568001c0667b0009e0803143001b74802a09e0c0001c08586a30000a8804a0800ae50034dc800c05c0d4009a083d00f0000d8803604e12c002608247f1000910801c0810efb001278805c0800e571c4a808028081b54d0002d080aa0801ab9079054818a080c27b001a5880d80ef6280188023db800b4080025700ad608048ca6030006008008a5001a9080ac01a35802820800fb52833d48116c1f7480024080bcff000b80801e07a744006a080066500c390807e,
  0x802681004a14807621e8b0000608014210021b4801889301c0006094f380018781f38002a081b18100207c8018082f69b000114802a0800241014a00802604258c00607277e40072080c45500449080ca04dae4003c080077908a78c80de0841ac10000a880ce1024cc01c2052708021408009a90285008020a9f540007008031b1001f2080620441a400160800c41038eb0808c1690580136a02cfc005629cd40004801b230003408041b7007458801e08214c004208165ef000168803eda1dac000c0800295ce3584802808f2d4001a080111534085080040f53b80096080329f015d1480b00800bdd002d8c82567b44700018080045502da8080120800469047e14801e08000c108001251fad61404808002cf080032900813100320819dd700065c805a09dc58002802d408002001b39803d2080b0410049c480a22f2d00006a084b92500029480c0,
  0xda2e000502dd58000be080aac500806480b0080091d072f94801e160da8002e0804f490014648066080169f002dc080060800a97005004800c080006b0800095051edd003608004b10e2ad0801462b0e800280801669132af88042b066ac006608037df000468801e080364f0005c480020801d4b003c6880220800aed0019bc8066083a180192db738c0116080524b00d5e8823a082b063000154800cc8581c00d0049d7c015c0805c3300039c801e090b82700001880382d5cd80028030ee800ce1d86ac00be0801e9518b910800c08017ff022488803c047ac000200801b830d828080104540200062080035b011dac80e208000c74d7c78807e080075104a57480021874f80132044e6400220800de70044d0802008007db5be79082a6083b3150000a480ac0804d6b02f514801a042298001c08030d10053a08060467ca000b00801693077ec080d23f3acc00e40800989002c84818c,
  0xaa0dc00a47375f400dc0800dcd0296c4833808009590094dc806408004b102cf64804208f1381000048806e081b97f0001648096080316d009b90803007dab00048080010102108080d80818d31000190800c0801d39070708806425a61000069ce5ec002401a67c0006080a74d0073508002080006d080018511bc0d00120800a810508e8800cc65c90000c02c728012a0800a610021e4834a08018d100ba50800408038ff04e468805c789bf0011a08002dd1473f4806a02827800480800b5d0a6d88811c08099ad001640828008057a90069c0811408000dfd9357880020800a1fab3f5c801213f970000a08000610b2b9c80840bb5cc0024080e2d300174c8038080130d07855480062daff00034080018d77f9b8802a2a6f2400080806e03001dd480a81cf69c00480800bcb295064844a0808df70052d082c40800b8d00308880220816cf300165c8042080018500a800802c080011b00cb188082a6d4240042,
  0x966c570000148046d41fc00066080303b0010448062080004766eef0801628a8bc00020800e3b3fd48080d6080035b2c8d04805c09bde0700001480340e4d8c0030095484000802e7a4000a080c39d0001b08020080963500325080a82139e000660803c65000b2c801608003b904bfd8809c6d2b1004b008001330800463017eb1041c080082923ae38802a0e615c00520861de7000060800e0880fa10000bc8064083e7e300006c8002082a12b000578800c080016f2511e0807606b1fc001e9a8fa80032082f68300008c800a082b1210003c08020adef00005a0368a40006075ac00072079c4c001e08001c111caa08024088761f00006880e203fe34001e0802ba30a8498806e26aff4000420ee9c001816b384000c08002d703444c80060500a0001e6502d40096080028dd84488801e08247a900038480fc080044501511481ca0805507001270818a08008bd005c348114,
  0x85422300014c800a08003cb482f40801a1d9c8c0058080448f00039c803619419000140a5b9800480800a57002d98801c080004708000b5090481003c0244680032631a44001049d664003e086d54f0000288354080015d0800611017c61004c0803fad00067882e401dc00007e037dec00e20804ded0003c0801208006ad0026c4808c3e04ac000c08019b50024f480340800dd5001a94800208001b101f78080400800593004500802a08002873bd42c804e3da91000180301200048b50ad0001209191400b008015430022e4802e08018ad016f5080061697ac002a3a509000c0080c71b002730800675051c00440c08bc0042080045d01275881000800d3f05755881f40802b3304aa10806c0810e8b00152880ac081aa7300096081e808037c9000710832e080011b080018d1f7f4d00b002ffb400040811c5d000c84800608007c954a44080320800295007a14800c353a2c0028033fcc0014,
  0x347700018050ca00024072fa8000e080305502746c8040088f56d000054802608004cf030c50804008007bb4b2070804408000c1080020905c93901ea918204026c0800751006f1c802403220c0466080e521000558800e046354002e0804a41001ad080122f535c00560800269080038f009da1009c0800175061fb8805e08005db0f7824800e080e8ed00157080520edcfc000e0800b6f08a31080241837a8002e0801a3500c60c801803549c006e08004e1021a60804c3f41e803ec08008cb1365d0802808005fb08826080608fe26000de03cd8c001a13eeb000240802291002128804208006bb005014801208c34f9000040809608086e900b5b4809a08000a7453a2080b415c978002a0317c4002c08029690358fc8096a824e00006b945e400460ccdc80104082c6cf000880808a08000c1020c44808802acb4006e08003fb00448080fa08096a700069c811c08023330240ac80c0,
  0x1f41c40042060fb8003a01c0a400901daaa400241594d4003e027b00002808011ab0d26908002a04d7c0042080023b03887880480822f91000118800a347c7c004e080006b09d158800e1e5f9c001e0559f00076082f27300029480661ddbb8004e080051b01c1c4809e08000b534b100802e0649bc009208002e704628081740f969801b00ef7e805b00e58a800440f8410000a080234504c86c8002080102100ef3880460aa49c000c979764003e09010c9000058801c080137b029a6080c002eaa0003604d4e4001e0800445003648800c616f2000081479d0000a8a32c4003808002bd0fa9cc800604150000301d1ca0011e0361a40032478a00001cba4b48007825df58003c080d1810001208042082ecdb000114803e0801d41005e60800c52ad5801903d41a8000c,
  0x80080f08bb308060084e85300039080081abe20006a0800d8100381c807208000ef034a88806c39f21000120800509036dd4803c0801dd70c81b4805c088e7cf00008c800cc14804001601ce780074083b465000550802208000830800107081d750036094260003608324cb0002ac871401c884004e559a700140ae247000160fb184000e068b180018080189b040228806601e04c001c102aec00c008020b90006e4801a965f00001e1ea83400181dc5e40022085770f000030805c08000350800185043aa9003c412120002239048c003c08004550036fc800e0801ebb0051c8807008000e5029bf880200802bfd03be58806c0846c6100005080700804ec10010508020086d649000070803caebfd8021c0808c5d00058085140800335081048814440791000d4080c1ff0021e8800a6f642c002c18f76c002e080a6c10014a0806e0815cb9000604803a5c4750001a,
  0x80491f01ec14803608005d1adb5588072b9798c000c0800bfb00128c804e043ab0002a0807eeb012fc480d80800e1d04ef5c811a08173b1000ab881b4080179f0208b081f401ece8036c2b6630000a08003ad021e048096111d50001a180001714b9b4802285c008008a0801d41002e44802a02e2f0001a04126c00d004fcec001e080017b07ce00800c08003776dacb8800808000bf08000f1019ce9000a080a3010037748054080036d01f5b480029fe34800280aa95800269e8e4c001e03db400028019710018e130de401bc08011ab00799c825e080008929e5a0807008003d1098f40801e080abb9004c148006080483d0003d88006080981500105c8054080004311dfe480420a9bc000721028ac00a4085ca3100009480c00801093003dc4804693790800180807dad000eb880180675d800120cdc44000e4937c8003a08003fd01158c80260805d17012cc8801c,
  0x8009f7043184801208a713d0000b0802852d2e0004a055c3c002e0f5a900056080013d080045d01458500c608003fd08004bd0091e900109b5a88001a080015b036e2c80060806251007aa8800a080008322dc4c806e02c3a801a203789c0776080b4c700b128800a080c96b00063c804208008835682608056506dc40040103f5c003288fe70001c08016d900217880260369ac0004115bcc00062192880030c53e6800020a1284000401d88c00440804d4101863480ac080004708002f5116ba5006201ee180028066f18001481b8d000700800f6b045ed0801e03594c000e08045e30074f880241676b0004e08005c903cea48012081252100073080400804307012270802c0491a8003c0f62e0004808012b505fb908018052a6001181db4700008080006702c6208006080fe27000164800c080044309e264801c0800edb0345b48020080349d00a58c8018,
  0x805aa300771c80e60800eb7010010864008001eb0800557008131002a080ce9900021c800e08012fd01daa08006166bc4000a0800d3d01d4c080a2080032b019c8c80240800dbd0c0cb4801a0817c6b000400802270aff4000210000650ff1b88004080167504dd30805617e97c001c0a09d4001e1663b000660801df50a9efc809608006070451c8801408005cf0142d0801201af9c00042503ec00025326c0002403b5880016756eac00f009047400b62a448000a67630a4000e08018c7006208800a10000130bdec4800608025cf003d68802a0e5734006ca55514001e38f310001e08057b500567c808a0606c0027c08005510172f883c608f6acd00003c8348a4a5c40026716fe0000c08003050800599005a2901060818ded000594800608009a90a4910803e0801a5118eda4805406f9ac001e082feb7000070801022b87000201583f0000a24cb340044,
  0x914c5b000020800a15cf9c0006222780002008001190d3040805408006fb01f8c88042080bf930051f4805802496c000e080326300dbf880d006fc48000e1784fc001c194f7c00840859807000144807808005150593ac805048bd8c000408003d70068ac80503f664c007208032cf001010828608245dd0006e4800c0803b390016bc801427f934007208024c5001d00806a080c7fd002c4c8036100009d1e81c080120a7afc0038080098f001904804014807402540a5b8c003608000df0800335023b49026219c19400300800c3100774c8168080137b07e8c4803008063eb00327c8014080103d08eff4800a36caf800660800425019104804a08ff2cf000038800407296000020800f4303dd24803c78cbd400aea15c78003c0812491001af081020d4254000c086e64012c082a90b0000ec8096080eea30002f080640804787030af8808c080092b1ab690800a080020903042c8090,
  0x80025fcde6c0804e5999ac0014bd2e040006c73f70007c08004c100ece880268ec8bc005808003a9128cf4800c08002c501dcf4801208003c708004c7007141002a05afb40072080017f4c3b18805a08007f70089ac809e08001bb0d2428800a84c87c006289e540003ad67e44007216891801c2bf382c01ce083a31b0000488078080336707c8d8809603ae9c00120f9cd8037a080686b007b74800608385cd000088803c080387d0011f080061d2b4c000627cbf800220876db7000084802c0778cc002810002e300678c80b67db9a002022cf454000e135f8000040801a23000c18800c087e30d000060801ac5b1740004b1543c00500815edd0009bc8042080120d00be00807008047cb040aa0804e2a5274000808063c5000854807208351190004d0803a3df5cc00c88455e4061c077cdc001e08015050077b88086087a4c0036,
  0x8004eb002d30802c080076101eef88060027508000a08006b9c2535c80201acdf4009619aa2800de0804d83015ae48030bc4094001608077210010b08048080004308001af1404010018191550008c0238580040075318001a178b14029e8fe7e8065a080100f00512480080800ce5090d648012080032b00b360801e0a11bc000a084c7830000f08012080009d053acc800c019f14003c573c6c000243ea580030080019908003c700d6d9003611368c00460801db7012180801e08009eb27f57c80600800a392c3e2c806c1f95e40086080066500a720802e08005a70052ec801a22e6700060b1be300012ac4efc0786080220900c0a0816e0800493028fb48030080009d8b3a7480360b18380016080280d008814800e080548f000e50800408298e500019880480a41d80014080091d1ca5f080540ef0a8001001d20800240b9fa000660815349001d94802a,
  0x800ad98eef04801602a78000260769e400e805439c0038080d2b30018d48064083a93d000624800c08009250032dc80ea17ed40022a1160b40280143244021208009236073888172340d04000c0815f9700012c802c084191d0000a480a8201ecc0006080017b00a538806a0800c2f06fda48038080134903a82c80720f9df00028083d4ed0003608014976408000608f58b700001480165b05c000802209c00016080007f080034705c035001a035f60007002c100004e06890400e0080715d00052c800c08199ff0001e4803c0856a890000c480060800dc7034198814808001cf080046302725900060800dff41dce481220800be19c4b58805a0bb87f300000487360800fd1001ab880080b363e500000880100854e7b0000a8801eb33afc0044155df4002e08556df000108806895c908001c074a90006608004431122b4802608050e303176880843f1c10000c080bea90009688004,
  0x50c9400142ae9b4001e201ea800041154a00024080854f000528801424af9000b20800fbb00341480240800851d7829c802c080010f080015b0322f500180800bb900a64c803a080008908000b52abef90014026660001201d6ec003c2b547c0072080068359012080160803eef00152480120804229000930809e8842e400dc080037310d934834a0808d410075288010080655700f46886000805441000b2880061c82340012080e995000fa8800208012df017e6c8030077884002808365c3000084801e0805cd101651880363907bc00020808e79000d78801008038c903aea8801203bebc000e0802dc5002908804e0800083145514801e08006fb1711a080b40810a110015b8801806eba800180641f80018080c1150005f8800a082065100081c804208008bf00e430801a0bdfd710000048022080f0ad002bc8801a08005111af9d480180ab6640040080125304b54c800808073c900896c80360806647001a488006,
  0x2023ec0044028ae4003a071b38005008002650bd218800401f710001a655b94008e033b400002080356f080bb480300805d47006c4c800a0a5c78003008006a300958880120b14bc001a3628d0005430e58800824022f4001808062fb00357c807a08001cd00ac40805803957001aa066dd402a8082c041000214800a54bbf8004a0804e3700032c801ca2d01400442aece4019028b12c02fc022564002a080045502f97880540803b390026f0801008003052b77f080720800d690025ec80065ccb20000608065ff008214804a0822f9d0009408012746dd4001e08006a1004a20801602e77c00380831b8900044c805808000830d6eb4803c0809fa300acec80020803ec90003e8801811763801b40800fd3009d80804808003cb216d5082b2124e6c06244882d4003208036cd02a6e08010082e2d30003c0800e080051512e95c804c,
  0x8001610186c4807608007130028c88474080058f0763e0802619bbb400640800eed26496c805a57aed800140a6af8b000010803c0803c350082e88024033cd0018a06927c030608da1a700003080208d1c9000120bba107000004802a4f11880058182148000c0804fbb00bb50801a0801b6b0083a48012085f3c300003880720800e590188b48012547130000408004c12cbe7880380459e80096080650b0035d4800a0801e4d1948f8800808011c3035698803c0802c09003e90801008051d30236d0800808e370d000040803408005bf6c5f5880386ca688006608041350003dc80160815cad0018308032730e44001e3ca750002e08000e524c8f480323b1b900030081d9b300043080060805e690007cc8018080586d00317c807e08618f10000e8822c080b893005fa08104606788003c08023e30487608030676dc001f008084410019e083aa08021af00083c802aa681580028080614b0009a8805a,
  0xd3f71c007a080599f000e38803c080a67300974080700802089002160806ea9271c0034080033501bc6c822216aaa8017006fff800400835f5d0004088038074138004288654c009408037f301bb4c803e0800373009320801208012c1001d8c816808003b30208ac83460800035459a20801408004930079b8805e3a04ac003208c8d6700003880100800a570153d8803607fb3c00540801511094e84800e080279d0217488196074424015e9b3320000a0802e0d001fbc803802fcfc000608005bf004150800408026ad0238c8807401996000a810000a3049990802a01a5f401fe02c74001ce287f2400121605800016322dc4002ab69a00002608007bb7fb464802e08002938ed83880380801609013d68801e0806113000c4c8046080033b58e720811408003cb009768802a0800d2b004aac803004c20c0050dbe494007c3b439c005a01e7680062,
  0x40af9c0048c23fec0006d9ea8800ac0ab720002a08005f30569048006080135d082bc0800627cf9c005408014cb000aec800c080139303915c800805787400181aa1ac00522d55b0007e034b84007808011e705913c8018081832f000234801e087d527000048805402f6100032080059f0fe8f48082bed26800360801ec7022ecc801236db480018c78f1800c80801733020038806c0800047045c80803a08000c19d344c804e08060cd0003908018156fc000380806ae1000df080be080634f0009848060080972500033c86720800097cedcf080300e72100024560b680048a64c580030cafed8005608004cf19167480280806073000f9c8014019a6c00184729cc000601be38001008000d308001eb0ab3d9008008024170025e880482e254800302cd5c80006d75094003608300e500007080280835cf3000120804a1881f40010,
  0x80181300229c80220800137028b60807208053f500042c800c0bd45c001812af7400083ec8ac003c080f2b3000d24801c08013ff0013ec803e03a208003c23c18000301d6d2000b8080032b02ddb0813a08007d301431481da0bba7801680ace880258080015101c9b8819c06507000180bdd2000fe0809de7001e74801238ba800054021338002e080008b02727c8054031adc002c0bd4040046029610003e094124003a08000e5035400804204698c0042089058003603f72c0006080004f08001519d7881002a04e6e400f21733c8002e080253d0c70ec8158080078b0e2c04804e444820002e080146f000bc4802a172b90001208003371c917c8006072b40004a084ab1b00007c808819059c012808004a916e70c80ac080c1090009b483c20f78b0000a0240b4007e08005cb0394e0802608053ef0006bc80c0,
  0x3edd0400d602886000d40e8588003a1e07140014498a1c000608014bd034c708060047ab001480402c0002a08180af0026dc82ba0bf93800b43aca9000461000013a2d3bcc032084958b0002e080100809bc500480080561d929c00548dfa4c0018104644003c03cd1c00100802c93005bd48032081d0f900008080400800071338d008006164a3c00240295740092080160719a1b88012080ca6900016c805408034a5001bac804c29c874000c2ef0a400a41c4c3c0076030e2800a80550c800360800a75005fac801808000df010044826c021f94000a93930005fc08012970186c88022195c5400300800f2500e88c800608046d502bc688042080004f1376dc801a0800abd0b13a0803aa1ff940054141744001a080468d000d3080a25070bc00820801d4b00499880021df1f4000a0802b3d0072308026,
  0x538d4c00c80802f8102de74800c08005bf851284801e3652d00028080006108001a302a661000632a7ec006803ccec00340808f71000dec800e08018c7000a4080365bbc64004e08053b90006b8805808435e500004880900e93e80014080127100aac08024247f880024080035543a9f080a860bd200028094307b000030802a15885c001e08001b70888008030025aa00038b89ff001a80338a000f8084901500005080702cfc100032081434b000524801c080056503e09480ded031e805960ac11400280805d3100348c800608003b30460b0801a3075bc0010080036d008d548014854cec000ab144a000320800d2103028c8046080048107f8f080269deafc001e080010147aa4880160842b77000294803c08181a9000b048068132a3400b80801543000aec8216020358006c080274d02bd40805c081b2c500182880060839e5f0004cc801e080035b056fc0805a,
  0x27ca3c0024080025101c7fc803c0805e9f00089c815a080385704fa70804a4f0fcc006408236570000cc804208001a5080056500ce710012023f94001208000df0f6888802008029ed000b988066085844022e0804ce7005a8083fc3d7fa8002e096c4f500000c805c815a74005a08059bd004240805202235c005608009255d03b080640800ceb21b6e8804a031eec00100842a6700048c803808c0ca700002c801c0800ffb09d49480a808000c101f20c803c01c6ec00360ed9a800903b1e5800180803d3301d3e88006080014b18d9448036171a50002a1c75ec008a3bd6780008080109d003548801c0cc4e0002c196cb800240800209029800800c08068570011f88064080013db342a080300800d2102b74080540803a31002a4880f00773b800ba08023c90013a48434080b4e50008ec82e03ef18400680c1b82b00000480a68e1e80004808080ab0038d0803c0800dab787ba88012,
  0x8051170092f4802a04c0c800020802a6d0040cc800401e4d400909ec82c0006080008b03498080240800089153228809e06204400300c3fdc00ea085f39b000088807e01e08c019e08003d13352f0829a08363790002bc802208007458852888012080051b00b67c80ba0800b6f0631808038082f5c9000070800ac17db40080080759d00584c807e0800241991400802a08009c7d032d480760d4040000e588a94000a08008691ee13080a80800d4f004ec08048053490003c8fd288004e08007370025bc803e08007db001d20855808000fb180790816024d050003208089ef01189c806a1764d800240800cbb8fc670802c0467980010198f180054043dd0002c03c548001c080026b01ba80800c080022d015fd8800601e41400020800d130041c880ca08886ed000084803e22941800c6085b8910000448028080490d0007ec8006080179b04eba081226ccfa400cc,
  0x801ecb0227e880e0080538f00050882206b7eb800c60c9b1c0002081cedd0003f8800a080d8fb005874803e09d17ab00000880420845fe900008c8048091bd40058080df990007bc801404705400a23c2cc80076080024103b0c4808470e7a401fe080041926c26882ea0804e350007548006375178004008013eb01eb88802a08008e9360b6480621ea9a00084add518007c0803ff1000de0804e080085d0205a48020326b6400a608028d90009d8800e080009d08003e502546d00b80800a9f0027cc80200818c5b000d0c8076618240005c0801993002e18801c05ead000780800463006ba0800e2ee2b4004616795800263ff8540076080007f0c3c00804a923dc400e41599c401ae085c831000078803c080099b00a5f0822a87874c004e0822481000ce0806a023c3400c20b387803180817d0d000ad8801cd4baa0002440fbd800060800f950d1b448060,
  0xa684b40016300a380044619910000c080184900401880820710c40036660f78000c08001f70db6f080c0080a1c30076b0806c06f2e8000e992b6c002e85f3e000f8083be490000b080180801a6b09c7008028080ae9d00015080d20800527246c548092081aa550013588016080042d080071300396d00b408042050003fc81ec08000c7b3e7f4821e763fc0005808000491184d0801e0800e5d0013bc804408062d500238c801c080013d0445a480720451b000c61accdc00322bdcc0003605f00c00120c5b90000608005ad0391dc80880a3dac0026082c5cf0000f880702d3198038069534800720803f3d00b68c8010090a74700003c801208002830dbb40805008061870067a0801001ec00005a0811d4d00081c8032058298003008002091c3c78828876ea58016c0310e000c2080610f009a64804608005bf013cb0804ab0a1dc00100740ac0042,
  0x841e9d000084804808283e700015c807802d7d4004a3234c8002a08037f300157c8048150c7c00100469bc002a0deb70001e058aac006e070508002808277cf000168808c47c890012c0236680118ce7048033c1eaad002c686005400420800e7d0015a08010080095f049d40807a1d2a14002e08306730001508038080163d00d9008010080ea850001e0807808095f90040b0800208023bf020efc800602eba0008e08007570193d4803e52c438000c08003fd00b0b080942cf9b800780800fbb017b08802433d1d000183047a0002a0eda14000889abbc00240817d73000f448036088237b000158801e059a5c00c60b9140005e08006d3014ebc802c0800bb9028db485560f9900011655fe140246080435700de88805e08001c9011dcc800608033d3000480804434c7980042410d1c000a08086c3010aa0800e,
  0x1bd71000180811bfd00018080062e848c00240802fcf00254480540906cc004e01eb5800f80800a7b04440880b41272d00048080041900ce00803a236acc0030576fcc002410ca04001e3cc888003c073dd00018100000d894000801407376801da5016d4002408149b1000164855e3618e0004208006bb0077bc8034c8841c00200af694018c0802f7d0672bc801603def0001827af8000180feeb000180801d5300d560800c081ec0b0015a8803c074370001e028fbc0038080136d1a0dec8138080afcf00135480a808002ef114d9c8012080018d0800199026f01000408006532f3fb8806c08001910113a0802021ad2000be08006a30083ac8012021fc0001209b1ccf00000c805c080032922c69480b8080e25700441c80d208067cd019bf080801f20d0011808148d3000360832c875b4800060835ea9000154805a0812e9f0001b88016,
  0x824c3d00030c802a0800cb303f8d0801a080684b0003bc800a0871e93000138801a0800dfd00578c802442b4f400220802e0d07813880060803a5b00ef4c809004b1440042080002508000b31f10590018bc1228001209cf24d00000c8074080026b021c34801803cb8c001c0803c71002094801255e1b0001a02366c003a0800e3b2c5b18800608002f5397674808403cdd4005a08011c5021c00800207d8c400760800095041af0802a11a1a4000c080ae13000234804206f360003c2f794800ae0800fa7045a8c8062080cdc10007788120277e28075c2a4190014407c3d8001604af4c00540844437000054803001e6fc005c1919e40010080079d024dec8018973af40006bd7a40002a750c84001a043d08000c0415a0000408066970043688014080002f080006b2a07f1404e08019151d8a24800a0801ae3040a40800209274400040808eab0002348042,
  0x8000bf08000e95fb80d00140803fdd005dc4817408000430378ac802a3e17400046082de750000fc8012966450008610646c0030080737f009ea4803408004077285a4806008004ff1d90ac800e54f820001c31813800242630a000c004c0e0002a6ec87400321ae19800b20c1b9c01345f469403d00817a3700051c8152081627d0003c8800a080057700ed3c80484ebebc0032080351d01c510800408007f7048f7880060be32c007409fbcc100001480160807fed0159a88048d4bb4800080888a83000038800a080137b003fb480080843d350001f4803a1a0610013ad9f744004e3053e000520f1d0400060825bf500033080063590dc00567b48c800a8057b180112080029308002ab02325d005a08b9b00030057d50003e0800709002c2c822e080009508001156735b9023a097e1404fe283d980010080346d001938800808001bb00d738803a,
  0xa5800003c08008dd0feb18803008002ef02e0b8801c54b0100024088025d0000a88194021280033003772000240558e8001c38000037ccf60c05c081c5e90004888048054388003401f890020618dafc0016080e537000948811c0810651000380800401cb480008a25cd8001e0803dc1022d4480047e051c00aa08346030000d0800608022b701589c801608f898002a08015912af29480b006e924000a0801bd108ab108048d4e5c000f6081d3690002c48038d1104c004208017f3164720800a02a3b400980806ef30002a4811e0829b930004e081620800e6b241adc80e608017e1003850806408001af080085f00a9f902182a1c88033a0800755068bd4801e2ddff80042ba9ec400541b26f4004460352c003a080001f080011b16698100180d5ab0003c439b18008c92a9400018080008b2afef080060801a3f00124c8042080730300230080ee,
  0xc4fdcd000004806a2a8dc000023d74a40064080094900d11c803e08ab1e1000098800408000e308001f3017b51001808010f300f540800808001b1026930804e1a2cc4001e078688005e080058f08008db002b1501ca0803571004b2880224e917400622210800078084f7fb0002b080240f7568002804cff8006808001913758688084d641e00126038bc400a2327cb0000c0807b4f004ec880700258d8003c08000e508442080a8964d10007a0c47bf3000004819817037403d00482ac0060080034705be24800608070ff003fc0805a080017f2de6dc801808028df00474c808a0802d070159488024a2e700000c08002dd009498803c03345000980401c0008e080a3a90008dc807e6e02f8000e080543b00040c80420811b0d0003e8806c080bc3b0001f080d625f19400e40f48e4012c080da7100558c801405ecf4001e08003e509e980800c080285b000d1880b4,
  0x8007270638ac807808011d10132fc8008080346d0008148012080033790c1a880a80800b15005188801e08997400466cb340005608299830009448018080025708002650317d50018080d597000a1c80282cd7a4000803acb401360803e4100061880140800db7290a4080fa0801b310071ac812c08001190f7c7481520993f8700001080e208018710013bc8422081c62d00026880300800bf537bfb8803c080dd570009b080f4080008b39ae7880500801139061978802402f9e0000a149cf40026082a0410004c0800c08101f5000898803a1a154c001e0f079800540800373748d1080500803941004a50807808014e70056c0801c1000011080003dcd4e9900ea585414002cdb913401300800cbb1456bc8236080118d0014b0801e0b529400340801aff1be9648018253ca40030081695b00015c8024085d62b00008486240800283b4c774804a7474e800241bf350006c08114c5000c38802a575ddc001608005150046688002,
  0x81b9050010c880601ed428003e190d0c00123225b8002484b290018a080132d0ecea48020081314d00017c801208007e1033638801608005512b96d480a80800db7004a94800e02720000c00bbe80007e080512300bb94821a08011a5069b7080180802735000720808a09180c000e0800e4b022cf080b20816fc7000e94804e01f7700008ab92e00090084339d0000408264082d6f700005882620787a4000808002bd01330480520800293006d80801a0808ab3001aa4809a16e288000657b12400181223040032bd74480022a6c974003c0800bf53b3fac803608000131a29b08050033dd0006a026e14008c05488c0048082961500006480ea051460002e0800b3f008e44801408104e70009c4804e08004e10068c080782c12b000dc5c4ca80492080052900435c81e2080074f0d5e308016039d74006e08467110000b8801208001cd03e24c8004,
  0xec5b0016408015c121d948816c08004c7018b7080327d447c00780805e730021148016238110000c8f3688001204194c00c8028d5c02520841387000520807e08107530001f48064080003b04b5dc80c808581c5000064819e0944500004b62f98002a08045ad04214480783730d40062087fc2100004080640805ced00f6488014b56cf000220806d9900c444807812cc0c00080804a870084bc814836657c01080619d4003c0810c8d0003248014075de4007008028d50205ec802cdbff4400b89c0f9c00a2080040700fc6080f80810ab70001d0825808021f504544081b408a6f7b00004881400b7c58009a080a0fd000e048008ad51ec00221168500008089e1cb000040801c084eb8000c0802875001c508026087a3c0012058000003c08009e303a10880040809023000d80801a4c5ba40048080019102e43c80f40805a1100033c840e,
  0x8145f3002728812a080addb0003fc8044080086900babc817414d3a400a2082751d0000d081aa0808da70001e482fa0818c710000c880c010500800de080696500f7fc80540800709005ac48022080119b096ba0806008001af0b0b20809808055670185b0803a0820f930009848060256a640012080010d080026b0372d9000c080015b0270c0800e0926eab00001c80100842ec90001ec801e0808d0b000288800e02c8dc003404815c008a8e815000060e148c007e0803b5900b0b880fc0f75900378d94f40001462a4a8003639b59c00a8054e8c024c03140c005204e7e0001e08006d9002d9c802aa1cd30002c112fa8005ed3b7a40014080010d080035f0292f5012007d014002803000c004a0886f0300007080460803cdd0293dc800656f928006c0800cbb4dd840803635fd9c00020348b0000a05ef140062080101f017438808411edf00040,
  0x8018c1000a1880242ab6600090080124700194080d8024770001203cf2c00400fc2f4005a088c1a70000d88020080962f001678802e08004490211ec800c1bfeac003c08013430078fc8038370e34001005e2240014081dcb10002a4801e0802f1100fd28800449b7b0003610e8f400f8359864005410692400a00800a970038dc80da0801d9500779882220250cc02e003471c0060080d91b0005dc800c0802e330043ec801224da88005c3af9a000fc08039fb00bca8805801ae980290080074f182ca8800a0cb5a40054081cd1100015c800808021350258dc806408000c708002a106bea50030462ad40014080046939d3dc8022080a9430041e8805004feb80088215358007a081f1410001cc80ac080430f026e2c807e080092f3d0bc080380d8af000100800a7b06ecd0801ec924e40084dbab9c0056c2534000281b6510002c,
  0x496bc0032080411100175080880c2b2000060e3244008c0c9724003c080259f00632c800a0816ef100051080e62cf42c000602951800780c6ae800300800a7b037588851003d118004e03853c002809f954007e8e110000060800a7f001e9c804208265790002d080020cc97c006401dd9c00f0bbc2e4003087d9bc004a2bb5f0016202b16c00362100a0000a080195b191bd48024080427d00c8ac80541c9f2c00240800503025c1480c20800337080038b012e91003a0463d4001e080015d016620800c858f48000612819c001875f38400260800b7b03638080ca622aac001a1fe568003c0434c0003608004a3066d6c808e0800335004668838a03ff0c031e08004e108007db002da900020805a29001bbc80220813caf000720806208047a50015bc803033e12c006c081a975000ed4801e088cca50000388060,
  0x803b53000404804810003d1011fbc80dc08033250008348020021a9c013603cc78005c0806d6100a100802808006fb003ff08078082270b0000c082b230d8fc026c080223902a55c80041478040014028f34006a080e4190001808120446ac0003202085400160813f61000150800e080074b305cec801e2ea5e8002408004bd061370804c080050301e528800808059ed00cc58801808001a300e978808408002a10cf8b0804e1ecaac0016080025900c048818e78d7240094080f8ff000ec480540800d3d0598ec81d40db71400085d765400120feda0001e0c404c002a0866e5f000050800a0865b0100003c8002080155f007c58806a081089d002bec82a208038dd00292080d0080035902094081800a02c000920a53340082080df6700034880440800edb454c70800408006650574c8808020325800ea0814e490018d482220285500022a7a00c002408000e50556a48048,
  0x8041cb000a70805a080f65b000b5c808ed1ad8000080ba6b00004080467f00e778801204455c00140800dcd00d21480c6548110000604b7dc008208005ab39b2808032080144d36155c809a080017b018d688326080049d0093f480360a27d000e808046b100d7a0807808b83000020800013175274800a0800599005268812e0800b650084a48046082570f0008d0800ebf323c03160203b800ba08001755856b480420cbf7000180800ad9507c00801408088a50007b88012083f1f7000094808e08056ff00721880060800305004e0c80140807bfd0065cc80960e1c580198080bb910001888250b0452800980c8a8800de06b69c0010080047f04ceb48044065ee4001027ec940012912ff00050080043f059690802454a2380004080149f18456080061a856c007e0801b310047e88054080004f080016f5888d100de3f0a5c0002080139f0072708016080006b0fdf2c802c,
  0x800b290093fc80300801aab00d494801867842c00620afdd1f000008800c080472f021400804230850400460766b00020080063d00c1d08042082f9d50002fc804601a4600048080087108acf0804e0808ac1002784811006020c028c072bc4020005a1ac009c080033b0d2424807c08005ad04190480f013881c0008080f079004e4c800a08001e705cfe8805c080026b15c1d081540802b3d00724880420387fc000201dc20001041bb0000d4045ad800180800fa302db9880f61000029a581c480be080384b0560408030086d22b00006080a40801e3d009ae882a0182558030008009f72b7c78800a028aac000208062a50072408046080080530f4a4806021726c005a1c76400012081b593001a34815e28be200130080a10500378080120d23fc0008080c64f0009ac80fc08ee5f100001480228df2100080222b50001031aa300036098c331000024801a,
  0x8063430009f0801e90ecc400443491ec00e81995e400cc080091d4832f480f208016a9003160801e42a9b4000c080457f000494800a0800b8d607c98801a9a1bc400040803d2d019df48026093a30006663d44400ee0800cc73b63e8802a847494012008000bf02ad14824208017410031708018181e40001003bfa0001e08018df013e9c80f208009ad3e710080520801cf300a68c83c24dc8b8002272a37400027e9190000c0441c80088b2fc08002c08001677775f080664b90ac00300e97bc001e063d88003c148ab0000a6838d4007e079e6000140827f31000458808235d204001808008e9001ca480241babe4005a1018f80098927bd800400811f510010f88006084913500003c80e60a7bc002340a4608010c3c72c002ae06e0ec005228b54000260dda340004,
  0x80e1430039308072a3cecc006c0808d0d0008dc841608054c5003c08802e08333bb00039c800e047d5000a6080265302a0b48006cbf4a8008c0800e6b00ed80800a08001df0125ac805a7fa6e8003c52c74000140801ea1034be880180d7f38001047ca4800120805989003b348024080003b79c35c8014080d5df0006dc802408002d707c81c809a0800c310285d88014080038f195bf08036081c0c90002d4802405fd04005a08030df002b5880640818b53000660805008000bf0c80c080720804c0f005a4480fc0a77ec000a0817a1d0000f0800e080199300808c80720800095028010800a080e8370005f4802a08c3e8002008004a93cb668800a60870c00420914835000030802a0801619217d348090085066500006c802c08137fb000e5c807e1b6a18009a0800209c81954859608026ad08ed4880dc0814227003270802427c7680032082ff6500037c80ba0801e4907f21080660d297c002a0820cff00013080a0,
  0x8013f3082350801208071fb005b2c803008020ff00e1cc8074080067f0c4bf480f602c21800760838fbf00006c802c0bebaad000004800a5a8820006608002a101143c801e08007e100760880122caf840006081a99300178880500a1f067000008804c0800f7f0023d08054080121f2d6228804808013ff002058803e0817b5d000c4c805a7fbc5800a8080ce6500345882a61b4114009008031b1003694853e080152b000cf08104028b58002e01c2b40030081be5300009c800c0807a27009204800e0a35680060145c58004003f828006808012370038c880160688bc000c080795700867c803e8127080004044400005a0800b650794f480680800d8d00b3cc805207b768004208fa0c003c082043d0003fc8018080022d20334c800608009f5074d60801401c868000a120da40050080006105f17c806c0856363000034837651c000008c0a14c6d000008800a0884e110000248042,
  0x4dbc84001c05ab04000e01fee80064080092f103c50800e2525bc000c67ee2c00540808c8f0008b480a8080122b1fc52c82ec0800d1f0023dc802a08080ad00373880120806c6500cbac801441ebdc004808024af0009f480d0080016700d23c80cc08029a1018594801808006c53faa64805cd84d84008438bfcc00240838f1700007c80b817d3b403f2b21ea800340801feb0ac1d08032080357700758c8024be60cc00163ffdc80026080727101223c80341d7bf400660802f2909fcd88050035d880004ad32b0001e081a80d00027c8038080027702014480540802f810016f4800c080552b00b57c807c089152f000054803008000ef06ce4c81160800ffd002e4081201eb600027c08184a90000e880100805d6d0004388018080008902a048805408000a7019a10802401a23800a408007090f1d8080180810799003830800a0b619c0048083572b0006e4830208e0471000038810c,
  0xc94060041408002bd02f4c880661547440036080167500bec0813208018df000e2480360801ec701aa10800602f4f4003611f8880018057f98001608016af02169c800c08053ef01248c802a0809b27002d30807808031190831c080240802a730008e8800c0800af30ed72080780800241469110802408008cb14a648808670364c006a0800d2b0ad7188066091a6400180812907000264800608000df1fbe4080300800c0706d9e080840800fa3001e788020b417f8003a0a4f4c00120a7b80003802c710002811f6400056080008911a79c81ea0800059745a40816a1131c401f01b987c00cc8efbe4000c770ae400b02ae46400ae0802b33000b2083100800469004200806e082465f00086c80520800107403f80801e07b264001e080059900700880260839e2300014c80360805aa9000e90805a0800a6f001fc4802a0809991000fe8802408009f7003200801603cfcc0014,
  0x20784005655f8e80036080baaf0001fc800408001d30dc7c4808c08001af08004ff00b405000450a24c009e2799f8005206f42c001408495d10002d4800c14ae3c060c3c617c00b2107778004a02ca04006c0800c5b0f3c5c806a080344500e7a880180801a6b01b0488008bb2538000a01c9bc008a080011b026280802a02d924006e08045d9044e30807666d38c00180805e69002d24809208017000184026e0008208028f700249c81be08113ef0003e081f80802ba9000ad0803a089cc400e0173e24005e02fe8002b414af2800308cf1f80084043a3000a008003a908006790069f100da05e724000c08003470087dc809a080010d080025f0a96b100ba02a42c00860828ca5000070803c12c058002209eb44001e0805cc3002da8802a31c11c002c09668f100001c805837b954004808001f3630ffc80f6080026b00c4e082c0,
  0x1d2b10000a08007097aecbc801a08127c9001a68805e0cb94c001a3d2db8003c080023b007b2082140801a89000918804802bc68003008001bb010ae880240834bfd00048080020628f40016135810006201a14400040836a4f0005c4803608079390013f8802c080015101a9c0802a1ede4c00dc08012fd058a7c81260e806801e204dc74059831d8ec00120800b57318030804408064c700aaa880100800025072258802c0809a8b00b0b080340806521000e88803e080681100064c80100800f4d01326c80369cc8a000b008013452a9980800c0810817001568801e080058103640c8016080052f803d008050080bae30001a0800c3448a8001e08035dd005aa4802e1d3850005a03366c002050e12c00240800e7500667480640801f9d00084c803e08d4f0016c544f0800ae54fffc0014080307903eeb48016826ba8006c24de90015e0d076c0088,
  0x9ef8c0078415934015003de4c007e57e9f000580800167014b808024080130701b52881760990f2100001c815408001eb08a74480180840c3700039c800208002c508002ef005b11001c8804b8001208001af00864c803e121a1800e47542700028080002f079680844608002f50df4a4801c0800dcd3f1a34804ed52820000e080657d0115ac803a080044529673080200805dc10175d081320b3d1c018403345c005c02e7fc000a06e208001808005db04dc5880740800017080067f150e0100482b32d0001e5e9054000a0801ee302dc6080d40fb128015a080b3ed0015cc80360fb868003c0800565106fe08036904d9400140502b4000a08000bf028f9880ec080378d005920809408051e3000588808c080004308000fb038c6103ca02a4d402cc0802ba3003254803c0801499094f94801608031db0917d08030084fc19000090802a080085f007314800e0802267000680801e02f1a4005a,
  0x806b3900717c80ba08024b5003660800e10b94c00125d2b60002e1b9c6c004808a751900003c80f2031e50001c0800eb9005988802a0807169000d148026020b48001c080a1b7000600800228e2a4002a0801145019fd8801c080061f019050802c4780e800400800aab00fd38805a0659ac00b608013eb020eb8801c085622d0000c0800c08001670d1cb880020803aa904d16480100809bcf002a0c803e080ac7f0034a8819e0bd4b870000048040080440b044634800602c7c0003008193bd0001208084080021d0800239037c390096080030101a97c80360800be17e8ac0837401b9e8001208004ff823bc4800422457400f608004551746c0833e0800a930029a4805a08012c100b1d0800408005d10483a88014051b60003c057dd80054080189d00fbc080220800fa30059dc801208001f73dfd88800801e9c8000cb666b00070608eb0001408008db062218801c022a10000c087a4af00010880ce,
  0x14f1e400020e7b68001e080f79100140c803a080780700136880a81bba4801260810259005814818c080452b000a1480680faf8406845530dc00160324c0004e0803aa500075c800c31b0e400140805bfd0020fc805a087c651000170805e08066b9003bdc803c08002c5005a24c002080064717f63880180386c800040800bcf041c40803609faa4001a080005902dfe0800a0f98dc00184355ac0008080fc7900215c801e359b70001808018d9025e2080ae080fdc90003ec800c0800095048454805e08264e3000630800e080161503010c800c459a34002a104a58005a080264b05eff480280800119080016f05088d007448a9b400100845a6300008480060800059080024b0dc7d100d20800a75019dac805c0939f0300002c802a0800c91002020802208004bd07a61c80d4023dac03cc02b9cc01e008003730434ec81b6080017b01991080ac02c598006008039eb0034388020080063d0297988022,
  0x202a400180216840006033e580024102cf0004804b6c0001204a04c00084269940006043e8000580800d03087090801208001bb0104dc80aa061288003a080555101eb4c80541f950c000608000890800223043b310048080756b006ea0800e0b0044004008002f9006204803e08005cf1c1c68801e080030105026c802808061f100030c80021a14e8000a087c1bd000144801e080058f01e2b880e40809ef50023a081940800bb9a28f38803a08149ef000e34850608003372fd8788048089c8b3000028801608190250000cc8120cace84001e0800fd10078008012080a3ff000234800e0800b8d0511c0806a080642701dc94806e083c7390000d0803608007c32e10b480100fa20c0090029ea4000c08005cf07d04c808601f340001008031990056a0800e0800f95016d6c8034027ccc002608133c700227080b4082fb630000b8800a080041b010c148002086357b000050800aa5a8fc0048,
  0x800ed50f75d08022028b0c00c60801ddb000de080b4080562300fd0880200800a6f0c20488006049b4c053a2c2e08000463c510000c0ca5780012080fd0d00018c80920821097000350802e0805aa90004d4801a0800eb10411408036088e8b30000a4803a0800233013da0803c0211f8001a161c8400520a7c10000c0801bd900961880120817d29000ce4805c024124001001dea4001a0801369056c3880129a01a400601135cc001008001a5105e7c801e08e8f6d00001880120800989004014802401f9a4001e08076b7001f2080420810bbb00045c80540801feb003e64802406675c000608000893dcf2080b408007f7108fd8818823808802d00347f800100fad5803860daffc005e45066000188d2a900024298458004213ade40044081ec590002fc800a08214870000a8800c080acab002fd0800c0801981002c5880121e5eec0090,
  0xa0e12700000c803220005000b20800e875eab1483e008b0525000074809c08ec3c00400800db70ade2c801e57577800b610000531f328c805808287150001bc80080d343c00a808017950062548010083e5c0038022f4c004e080166f008ad080d60829a3700039c80f2080d2000be08052eb0011f4806e080663b0123c8801808891350000f880180801a23006c588024891e2000040802fab074718809211f4d4002e080128f0c0b58800608001c900a2e480540800dc9006e1c8036bec6c8003601a214036808022090034c4806a1e90d8021c3c285001ce08003737e888c80140edefc003c3e8c640052117f3000ba08000e904c0a480260e1cb0000c034b980076080644f0004bc805c14107c001205e4f00006520c84002e080010d01b19880022019c40010080305b0068ac803e3f2de8009632530c033c02ec6c002a,
  0x802acd016488803c27a500004e08021d703cb4c80420800265007c208098030070001806b680003a08c7343000084805c08022e1015944801c08008150060fc80da080038f00863880780811db50000c881480802c0f01960885965591e40006081e5000280804327004320802481fdf8000c0800061080007104a401001213e78c004a08040910055b88030080201b043fe8802a0cc29c001808034af002ee480663814b80016cecbbc00a8026bec000e38300001fc8cc35801526a2ebc012a0802a8b001a7080a408091bd011248802a91e76c0090024254001608001510800371031039005a08043c700b43c801208054d1014bb080424db20c004a08004cf0534e880640800de70012908092080023b07378c8064080d9250001bc80140db6ec03761c5b10003c080448f00214880980806d3f002578806a21d794001a0800e5700c3408006040894000c1022fc0064,
  0x8008f502356880860c986c0036026d1001c8080064923cd20813008000b3070380802a085f599000054800e0830b3b0000708034098aa8001408002e306298080700805a11000660800c080e14f0001f880a80803ec9003a68804208666e500006c80381b8e5400e4080156b2d9d34805206eaa8019a080016100d84c807c089680b0000fc838405c73c00480805273002ae4800c100025100669c8026080020900acd0801808022b7039980800608020b1058a5c805801b78c000e081bbd5001a48802e01af1c00020800ae700b7988046860de403060800ab500411081a0223990016c062aa8001408024df0fa790801807a9c0000c0801f9100197880909e885800540729a00004b35ff8001a46a324001e0806e3b001fa881b0080b0e1006fb88174242d200028cb37f00030084f300018080013701d640801a0800161080016f00e4d5003008020fb030164805e08009ef017c1080fc,
  0x257e5c00480443ac002a08018c100093080a8080002508001150a2c0100061d352c00500b64ac001e7cdbd8011808c958003e06b1ac004e0a5530004c081c6130009a88062080468b027b2c801e08106bd0054688030080025100dd68805e08090df00357c82ae080125f0071c080fa08042f1000474801e080334102a3f080300800e2f1c4d90800eb1bd1400060807c490003288006516e0c000602d7d000c043bfb00046080438d03ddac8026d74718016003ad58010208008410026348248034e5c004c0802479007ddc8002030a8800340801591005340801e0804ed10031bc80321864a0011208001910dc9a4812807a1f403348ba16c0042074f400008889f10003c0800a39017e48800c08005cb009ce0803a0804c7f018f3c802408258a30004a4800803b00c0024b67284006008002f5009b8480f4080254f00c0fc80680804429010da48016,
  0x801df5006b6c8016080546b000318800674f1fc00244fa5d400060805d650045d8800e01dd74013c2622e40486351a0803601723c800440800fb50056e08058080704f002370800e0801a6b000c5c80700800c3178e5bc801208003130bc8b080443f4a08000c0804ac5001ff0801c09e1d800201a84d80024081af0007256611c000608000351be44080a6047afc006208004eb013850802a01ed04002208675dd0001c880320a2fec00181df854005a08006f721ae108006081eaf300007c80063845f800064a23c40012082edff00096880180814065002e7880122c3594003607937800540803571018320800c08005510061a8803c020f3000dc248f8801ac080042709818082e004df4002ae20b03400120e264000420801e8f0528948012ce661800520b53a40030020de400240265ec000c,
  0x5702dc001208000538d4fc8804a080124725faec80cc5170b400240810975000404801c03fe7c003e081cf010009d080040847995000108801a080259d002f5c805e1f6a28021e0831a3b00017c85527683b802220803805039c9480ba0807133011d408004080d88f0049f8804808002a1a24608802001c0d8000602a514000406f87c00080800089077efc804604db9800960800359080090500459d002c042604003a08008cb72e7c080500804d81002d20806a0801a11062acc8018080125300270c803c08011c53dda6c802a080110511f790805a08008ad01407c80384fa434003a082f543000198841a339dbc00480800013080031323687500e00800c6d0012ec80300578a40256026ef8023008009350eabc880340800463400aa08078b0e71000209bab5000240800e750012e880840801837001760801603198c002c080065b1e5aa480422d7b2800240800557019730800408001fd00cc18801a,
  0x80033707f42c800402460c00c2080151108ca08800a0800e2708a33c80205839dc002a0827b03000260800c08149cf0002388012080955d0006ec8076080018d08001a50997c90066080080f00324c80660806d73005b20800617e0bc012e0800df3001a3880a80800841c79e5882d0080332500606881360a7724000c46c284001a043c70004c080a2c5000288801e034e9c000e0800b7b09b4e0801008003f500a380800e318194001606b4180084580ef00014081234d0042c88060c475b804e632948c000a080079f2d9f48802a06a6a400148daf9c02440800611003f24824208033d301b6e0802808002f5028c50801a68c684000403a11c002401ef6c001e086190000c08005ab0f0708808c03d720001c759be8002a24acd40048080100f00327c80080811b2d002684800a1577a0001208016b5001df4803e0828e0d0006408048080040715f8f0800a,
  0x21856c00060a2c8e50000088016080047f2d4e84803208020270db808801882ff48003c02e520002e2a80640002080178d2a6400804680292c004403203c00725b1488000608005ad0d127c80541566a4004c0e534400480810523000174810e8ba0d002cc0851e5d00012881da08001b169af8481aa08001670108d0803c0802ab90058b8800c086f1370000a0801e08302950003ac8016082040d000498802a0226ec0026080348b01e7d880580800251043e1880a808000ef7d4108800208040f9000ba4811a082149100016081860af7d4001c03e5bc001e08005f300726080182cb6500090080164f03a650801e03a71c006604927800728baeec009e08084830031b8808e0552fc0114c19314005a08003970112b0803c022b78031e11b6d4012e08038c90047e0802204bc5400680800259080027701df0d00242e4d2c005401c5bc0084,
  0x8016930119e88014081fc99001430801e0800d3d1210fc80520804b85002490806608029470023c4800207f900006410c51800241198b000320810a710001f480e82d54cc03f2081880b000338803a08002a1025ddc80143af0340012155438007e0800851005614824cb899c400060803a4b00563880223a6dc4001e0805399002d488084080107b002af0804e08003f19b214c809607cd28006c080065b222db0807a08000e50518d4806c063a9c00580800a3188a3f4802409d254000608004436f2e80802608b476300007c8072094ab0007066225006b602fbb40084080095500b4bc8058080254b01c0ec800808002bd0179e48028038784002c03a5f40036081cd6f00009880069fbbfc001c0aeec4006c5cf88c00500800853081fec80f40801319025a348036080a60d002fe8801e0818f7300033c80720b19480042080079d06f2c4803610f9980032,
  0x80078d00ede0802e0da70c05ac080063d002f1c80320c50a80034118da00060080103f003720800208ff6bf000014809a04ca58003c0800b650014d0801a019c940046ca035000d2020d3c0008021a4c00647f7afc000202341000160803d9d00798c8030080008b5dbfc4806e080002f08001a508c9d900a8080008b045008805e1bfd2c003008017c902196c803204ba78001e0800b2301c7b4800c01ccac000a14d630000808001910eb280809a0850bfd0002f4805008038cf0078f481c6080025f01d3a0811c1c54e8023a0802479002f84846c08006bb0180e4807e08001370800419024ea100120809ff5000774803e0800aab006e00800a081708d0000b4800e0800e873aa99080040319f80050080eee10003f88028,
]

theorem S0 : RSFrame.seg 52065003000000 52065003998132 0x410400000111541114000555500450414450414411155144051040510414010004544010544014410005510010400415450111005110040450410500104441051500511014054510410054550451144511501450415404501440010010405400504550011011511444414040500111154010414514410441050450101010441540400155411404014451144110450014414445100054010414414010041010454140500505014415415510450050450415400105500051010511505041455400451515554004551551555151155155151454455455550555555455455554415554514555551555555455555555551555454551555555555455515555554555551451551551555555554551455555555555551555555555555551555555454555455555555455555551555555555555555555555555555555555555555555551555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065002991808 0x0 D0 7635 = true := by decide +kernel

theorem F : RSFrame.finOK 52065003000000 52065004000000 52065003998132 0x410400000111541114000555500450414450414411155144051040510414010004544010544014410005510010400415450111005110040450410500104441051500511014054510410054550451144511501450415404501440010010405400504550011011511444414040500111154010414514410441050450101010441540400155411404014451144110450014414445100054010414414010041010454140500505014415415510450050450415400105500051010511505041455400451515554004551551555151155155151454455455550555555455455554415554514555551555555455555555551555454551555555555455515555554555551451551551555555554551455555555555551555555555555551555555454555455555555455555551555555555555555555555555555555555555555555551555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065003 * 1000000 ≤ n → n < 52065004 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065003000000 52065002991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065003 <= b) (hhi : b < 52065004) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065003 52065004 RSData.cov b hb hlo hhi
