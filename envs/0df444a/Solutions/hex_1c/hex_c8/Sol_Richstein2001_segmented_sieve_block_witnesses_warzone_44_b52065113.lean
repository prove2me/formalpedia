-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065113
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:43.148674+00:00
-- url     : https://prove2.me/submissions/6840ab24-9c03-4ecb-981e-8730260260c3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065113. Every even n in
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
  0x1a430013a02dfec00307b9ae400840de9d400160899f3d000018803c0800b51ba9db0801a77ea5c003c0b2214000a064230002c0800025080028108f219000a0802d0700123c80d2510b40000e0800e9b004a1480a2080044369d1608018019bb0050810ce6000020e0a440028080575f0151a4802c081dd3d0001fc8004080050b00894c8042093ce890000188048105f18033c47e9e0019e08007c90af7c480021825a000360a013c00700804be902394c80261762a800708bf5d8000208042d3001c3c802a08038c5008ad080300928f0000a4da8c40026081b811001630801212337c00040801d530bfa9c80aa1000115034e708034080013300f3a880087ee69800580808ba3000348804a08354790000a480065c6f9800a00800db72053c880200801e490045b8800a02981400784a9d84001e08000830800107029f89001a9467e4162e,
  0x800b11005f34804e080002b1ca340815e38845c0208224fac000e08018d1035c18805408003f101fd50808808004451eb1608032a97f6c00880862a400320801115002cd8808e08005f3014b4480de713fd0038408002dd0345d881bc0800239006510800208001df44562480120ad44b900000880040800d790069c08026127bf4001c1be9c4004a65301800100582d800560f2e34001c0802c2f0006e480020820cd1000fe0800a08001911b039c80380800bb700161c80ac04e8dc03126986a00036080138700d11c80262f6f980030073958000608090fd000b14801e08001fd017e408072982454002808007eb080080f00249d002406915c00320339200108026690000c08005ad00444880c008005775b6fe88006033f4400a208010fd00282880121ed7cc009a08029ed000ab08008dbad800036a7346401bc079a0c0016080075101ee108030,
  0x80022300b4188014080042d9416208052080121f2dac8c803608005e7004ad0800230c4c400040800989004bfc80360800b8d1b9468805c080010d080013336812100280802be70028508080038a500270080074f001e70808a0808e2500916480160800cb309eeb0800808002957275e080340803fcd002388802a097b0c007e49702801860800443697b0c80e008013df002204837e080fe050003a080f42363b800060800e8700104480900801fe70a488c8012170fe8000e07575400060ac5800034059d18000c0803bad01e900805a080f563001cbc8008080c42d00030480e80885fc0030080201b0b42dc80080805f3b001f7c800c08010f1001124807844989c004c070d94006608000f1026250806208020ed0008a482025ea8c8004e0ba9b400620830e410004488034080275302df00801808008db27435080260804e0b003ecc806a068190001a7ab604003c0801147016dd4804e0218a80046,
  0xb209140044083385f00008c802ab09788005834c3f8001e080570b0094d4801208003e50070688014a26c20004808000892ae270802a0f21a4005a0800c5f056b78801008026ef00af68801e080dff1000d74815e9b5bd005e80800101080018d02a62100183d8cd00004080490300631880840800ad92c2c2080ae58ab140006080010f08008e100f7f90068080268f04e03880120826fc0010036a5c00960640f80048080008905d4f8801e6df4ac003208ada77000028809a08008270a6c74801208018e5083fd08092083021100074c800408005b306252c8030080025108003290071ad00665373a8000c08002e3b3e0808018081039900093080fc08346c90003488036092dcc000e08006fd08d3d0800408001b103d3688062095dff30000148066083eeb50000b88106080051b0986dc81ca085ab230000588340068b9802480554c800660800233766a748076087ed5500003081040df98800160800c0735ae94802a,
  0xe3434000408008c30e988c80f0080014b00ab0c808608005d551a828800c058ff000360529c4002a080683b0162b080183779800072326a94002a08004eb1da7b8803a080033d0800761006ead024035eb540248ac8f9400181d72b400a0080105100bcf48038080154309ca24813c09c0dc300000c800e6da3b0000408000470484f8802614385400ea13d1c80030084382f000058811e025cd400f008001b1008bd480748de86c0010c18c0c006e03b1c8006408000e5011d0080ae0803c97008964808a05ca9000ce0800329007eac8036080035514b1688024497ec000520809b9f000f3c81ac3d5d54036a4c1c70006c6d4c28000202e8bc00521f57b0003c080009702c238801a08001af0de79c803c080bcb700085c81986bad54013c03c5ac00300f32c4000c08003590e621480ce0266b00064080043f0a66f8802a,
  0x862b5500005880169251940014342d1c008208000290cb700813e08004c101899c805c0801ae30050148148080052f18a1ac8524c7ae64002e031d58000208184c90002fc800a080474d002b808020091fc0009c08cb9dd000028810808045050188d880d6080fadf0046ec810403b8c40048080800b00051480640802597001af4802a9ba738003003eb98001e07245c004430fbcc001819adbc001608072b3001ae880260802287014d4c809406d1dc017603069801fc7af7c0008c080d727007598807e080040f06ba5c804c080ac1500a5cc837a1aeea000460affec004e2091780006080428500069c8014080131902417c80460396d8022885117800080867580024080160900139080240803599002288801e3b89f4005e08001cd0e8fb0813e02f43c01e0114fe4011a0838cfb000360801a032a140016d687800002,
  0x80294700c00c803043227c0152083c1010006208004080305b071c88801a08447b30004548588080092f054f5c81785b7afc001e08000ef0ca2d8804e08000d30275948006036540001a8cd37c00fa0824e09000348801826fb08002c4898f0003c1aedf8003403d3b00020020a5000e80be020001808003df018210800e08086e90001c4801c11db04003e1a876000280804e4f015ff080380811239003e60802a082e46b000104804820ab2c004ecd0960004e08008cb01150c800a97b870006805d82001ce080408700118c832a020830016c0b404800e001f288005204026c00da045a0000fa0a9884013e25cfb000aac713fc00160515d000081db000004e08068e1005024807e080063d1324d88010076bd8000e1bb5f4003a020ad8001203ee2c005c0800ed50057d48042,
  0x9441c005a080006d03fde080260888e4f0000d4804601990800500cb64800340800a8b02d3c080861468fc006c411e0c001008001df194604801e0803037014e80800c039af800840800503045de080b041d400001808078d9002fb080880803ca7009e40803c08000a708000e902bc3900020cdbf4000c036bfc002ecfebb0000c34ef1800aa080048102501c800a0782d000681d2580029e0d39a404a00809e8700294480a2080cd3d004c4080b208003ad063c0c80020da63800780805ddd001a18803c080227301e910804e0263ec0046026358003ec3ad84008e080319f000ab08038085637d0000408040122040000c080cf4d0087a880120c5d6c00660803173000af8801a04603c001c01fb8400180800be100ed0c805608269b100007080420807a69003ae4803a0802011051dc8806006d3c800c0085e6a300016880083d8c580022,
  0x800089034fb0804801cd4000e00802f0b009700807c0804031000378803807d19800040801b2f018750800e4fabac00280800305026484801408054df000ac480d208067c101a5a88094080044f007530804e080029300806480560b93d801fe08001c919b344815a08015c50142f880800809e530002c8803408006f70168f0801e810aec00366c6978012c0864733000030806208024b506f29c8288080291100c01c82640806e93004534808a0942a0000c176f78002808006070026b88042071964004220a1b00012080002513377c809604b7e0004e08080e700120c802c080035b4e2b3c803a03ed1800c6100004350f0dc80320a90d800640801381007440800e15ec2c00280800dab00231c807401d59c011a080044f0b99a88052084384006247acd0003a4e6dbc00f808000df01d48c80660800be10186a081cc01d9e8004e0255fc037403f3640058,
  0x8009ef0028a8802a0a1e3c00042dbf64000e085bb4f000040804c0300a8000e11acd40010032ebc009283de4800040800f6b021e40801802ca90000c20bea80048080187d0c9be88006080cc9100015c80840800065294b0480540807e6700ae0c80fe55a170019602610c063c080163d000b04803e08149db001210800c22e118000a46257c00060811f8d000bb8806208014a10303d480220801517001830815008152a5000450803808002a50a33c08006080020b015dc4801e080e00300039880580803ee7007cf88024080008308000b5572401003258dbac003608000ad080038f032ef1001608008f900191480020c6500007031faa002180800607003e308274080005902c418814c08004a901b8f080a294150402b808164030000c48004045f840030029e8c006802aa840004219624004203eef8003c080051b003780800602e464000208007cd0083b08010,
  0x801ab105966481560800a7b00289880020809cf100462480060802fcf03cd48801808016f900e2d8801e08001510b4b14804e08002ab0378e0804e94b4ac011a0803b5f047cf0811408fdc801e008003b93d81b88046443994044c6badac003c605f24008e0800757021cf080360be98c00180d1fac000c02718c00020804ad500be18800a0800125015bdc8042080dd9b0003608006172ac4007e0845299000078802a4f46f400200807c6900b014807808022db0038d48082080246703249080140815bef000dd88022095bd6100000c8024080598901cdc4800e0800b47a5d2808004022608007e085071100032480780800e7115753c80b4047a8400600809ef500492c8014095a5c00420805aa1000f2880160821f6500054c80bc08092e7000e248162080052f03077082c20808b91002e2c81ee0965b5d000010823a0801c81025084801e0801567277340803a08000e3405cfc80a80800185009ccc802673ec70003c,
  0x80065b087bc0802e0857dc0026088738b0000388028041bc800c26fa60401183444e400060801d3f019d58802c0803d430048b0810c270ee80122040eac004e08013eb003b1882e0084ad1f00028882a8080637700488880460abb6e300000c8006da16f00068032fc000241533f8001c1821c0001a02bc9c006408039eb001c148042080f827004ec08062c17bac018601bcd0000409d826700001880c008e5057000048804408000c70329e0800a0828fed00048c800808009350792ac8090516664000608004bd019af08048080082700340080063ede44002a08729370000a080280800fd3133cb0808008001750800199045fd100be084280f0000e481560800c5f05cf5885640f9060000e799864003a086f7f90001508002dba724002874120400ae0800a99022fe0801401f208005a255ed400189e27740012085752300005080224f41b40024,
  0x7c836000bc08002a501b2188196086d87300015c8014a4dcd400040800c5b5bb7d48008078e9c010c03135c018002f124024c08002b38e004483a208093110016088072bb689c001208002650072c08020873a0000060942dc000c08bedc002a8203b80006080b40b000d84804807fc84000a080008b080024b0bae8900500800b6501c898802410005bf026450800c2d2cd80012080052900b4f480280a7bec00320800b2300170080ba082bde90003dc826a0aa5a800b202e3ec002008003d107f9c48030409124005837fb84001e080076d01cf08810408000bf01774081bc080476f000e188288086f9e500002880ac080004f02f16080aa080078d008114802e08003019dbc90800c2885e800440801acf0169f0800a080872b011e8c80201cb0ec00520800481006ee8806c083a7170003c08014178a6800280ecdd800a80805a77000b28800201e88401da,
  0x103f38000e0804bb500f92c801c3ee97400300800aed02ac9c808a080003b18f720804802f4900068252e8003d209fc7401f6080136d010fb0801a09a055d00001480ac080095506666c826424960c007e0d4b20001e5137a4002008016d9067904804e5a2828003c08008c300d610802a01a1d4002e0800223013c20802408006cd82ce78803008007bb16b4388030080514902aaf8803c080040708d720800e6711ec001c08005ab0183b4801a0803cdf0003b880642f3670002c6db41800784b51e80028021a3800c079fff8017008001198fcb88825e080549d000524807e0bdb60013e08aab3d00004c8034bc7504001208007270032b88024080283d016230812205ce4c0034080092b0178a4800809dbbc00347a0724001254a72800361f649400260800581008cf0801208001190b6ffc802a08001fd05ca58c03a2a0c540042,
  0x80b49d000594800e01c310000a0902ac00480801163027c9c80300d00a400500803541016d6c806c080521500c544805404534c004608fbe0007808566e100003080a808031c70008a0803008006d92e7700802c080158303a718806008002c501182880be5bb24c0026080090732252080c408012cd04714880140797b00012080370100065c801009465e100000c803823728c0036087c80b0000d080040438d8001e199a7c001e08000d3155eb0801e080028100d70485d2cdf5b001c806fda00046080009d050724803608008db002cb880505a18c8002a055864009a04b24000b40808891000978800c080006103bc4080320803ba700cc4c805e08000830800511035a610072127ecc000272d50800160800923001fbc80560800833002ae0802a0706ac00363938e0001c080136900265880380800b3f0f0ea8800c4f6d200016529b8400bc585a84000a,
  0x8f54c700001c805e0806113009f4880080a70f8009608006110031c480480800355159c2c800c081bc3700036480b812ac44002465d3cc00540807e430017948066080067f0999a88020073e28001608002d7007164804e08008e1006000806c08002f500f438802c05705000e21dbc440174080014b01e00c800608013070114a887dc267aa0002a17255c001e939dd000300fa1900004080004f042fa88012c5ab940002dab640000a7b6ffc003608021e9000fc080069aa4cc00129d8f9000140801609000f6880520801b2f0014ac801e0a28e8004201f5cc000208000bf08002dd027d01001e080139f06ebb4801e6337e8001e25acbc001208c610d0000288040080156b003018806e083604d00020c800a08000c1013cc8812008008ef001968809249f99c00a20802dd308903085e0080023301a5b080060814d710024cc802c030c44002808003f101b48c8018,
  0x5d5b0003c5574e800282ad038001e1c2e3400060803023035f40806e021c94002208003fb0040e08042080020b0be854803c0803a670018b480ec15ff2c05da01dfb80048059f8800320abb6c002a10037000101caeb00074156a48001e0802e01000ac4804c03f96c001e2afdc8007208374cf0002f480301218fc001208003e500cf30805008124070001908058b4f3000048080011b4b5af0803003e61000060e1a4400320817e7f001160813208004b10072c48012081dd8b0001a8801808457ab0000f8803c080338300661080420813b4900022480280800751007bb4805a33af08016290014400b609ed53100000881361ceb4c002c5a69d4000a080bd9d003120808c02ab68019209b266f00001480160800a9958c00882ea080051500cebc809c147f14003c080bf87001814803a08002a1017280803009c7200026,
  0x800a8b01dc708014076bb80028122748005602588c0016080010f08002230a9f81006208005776c8c5c801e0857461000280800a0362f40036080001708000e51b0001002603523400762c37d8015c68d570001802ade0007801e4500092aac764000a01a80800b04a4008006a080554f01e6cc80147f26dc00180800ac1009fa480460ce6a000ce080151f22dcec80a2080008b0800511026ec1005816fe9001260b3cac02f408012730c38ac813e081eab1000a2080480801b7f00bc70806e080183505ccec801201f87000b40213280048080003588e938800c09cc40003c04f82800240464000054080233300c6f880420800f4f0036f4800c453d3c0046080247f002fd0803e1cf54c00482176fc02b6082c797000798803808059d101e508807e08002f5043fe48022aa9e68001e70fb3c005a053ce8009e080031d05ab448006,
  0x8032cb09138c8024535df4004e0800ed500451880060cad9400c811a77c0010048864014a08003fb0101588054086542b000180803c0801f7b000dc880365e4364000c080024b02925c80d40880a530000d480a8080051101fcac803608069490029608210185c00029244f8a400088ea524005e9ba75000060f3abc000c0407f4001e080012508002a10294f1005454ed4800860803fbf013d74830402a95400020817eaf000cb080ca076fbc0044080064d00972480160800e570038e88006085ee400781da5c4006e080e8690037f0805e01b12c0038080044900bdec804008a2293000054801a0aa0f000223c94bc0018081ad23001e84805a18d2480054080031d0f28e08008324970001e080f8d1000ab4801e084a0c300020880223738240062db9590003a0ff8ac03fe05e12004563b8cb4002408174a90000bc802e,
  0x9888680202080349d004aac817c080092f0023248036080386f02c1e08012105194006403b4fc00aa081c8050000a0804e08009555a415483060800d1f00140881f608004cf025ac480960828a1d0004e0801408138cd00041880040801297136e30800cc4c188000c0803acd001080809c03b028005603e0ec00822baad800180e8bd80096082ec310004bc801e080044301fb00800608002816df7c48104080026904c49c801831c1ec002a070b980036080154932d3bc80221f2468010407f13000160801b5502583c8032100001f887f20807008098fb000540806ea4032400244626c4068a088ec91000038801c0800011285ff0803e0421dc004e0801c130d97388046022f7400140da50c00289b29a4005008007cf08d554801e5d4418001c0800107038fa080983c7d50005a080052f0062d4800a7b8b0800fc78b5b0001a08003ad031c248010,
  0x801d39058f7880306573b8000c0812713000620800a080157d022eb4803808023c5124e348016702510005c23b5080012040a7400662af8f800120799b4003c08000b302650c800c369d6c002a271e4000940800d2d00c7c8802a08018a7065cdc807e08005170cc2b8802a0802aeb010704803203d010002e080026b0b1264800e08001eb0b72a880d00802ddf0025f880084bf458004869b7980412080a511000b4c86c80805b97004d2c801e111b680006080371b0048ec8004080055d0087fc801e466a58000c080065b0a9b0080080804fcf0052f080160739ec000201fe40000c0833e6300008880222a7c8c000e223b28001008007270bb608802c08002a102473080280801619046080803804b3d0002e0f1104003208112cf0000d0807808006c5006ee0800a0844ce90004448102080bcd1000948805c08de5b300007080183740e000e808004c71d4b1080a4,
  0x39907c00281fef3c003c0800e2100666c806e07cda8007c387540004a3d01d400340800455008b74802a07d6d000420804229030e34802408006cd06cd74803608006a1098a48800e08004e108b0ac80a808050ed034a448036083ffbf0000e0800a0800f5b00b9c4801e0803dab01e03080240803d430007f8803ca2c8d000180800d3d008460801a080b4c003a084a0ed0000d880680800fbb0132888246083eb0300010c86160802a55002190802608ce3090000148030399ecc0072024b200058cbcaf0006e048e2c000408325b700006c80742f1994001206c2c00064080c775007938804a080d7830001c480460800be14cea9880260850a8f000154800402d24c002407cfec003008015430129fc803c1b8cac007808000df03dcbc800e080065b0a7948800a0802a0103c6fc80b60801b4f012088805e050a6c01c22a55c806423af674002a07e2400014,
  0x8000958a0b488010092152f00001880ec08008f904e65080360802e0300598482e608033eb001158808608001a3080030504ad350060756ee400460800167080017b00e2e1004448e998002a23ba54007002019c0008080082301fcfc803c2d2ef4006632be70003408058ab0005e88014427b4000040855b470002e88018854cb8000c36bf100036080e4310003b480a455396401b60d237001d8080009502a660809e08d0127000014801c0800d130a023c80861a64a000e2327e3401e208043a50005c88028080025101c278801832380800240805b01000c3080363518040006080ddbf005028800e01c2c4008870d2bc003614f9400032080c8ef00853c804c4aa2f40032080096b572920800cc55cb8003a080082901aacc8072280e9001320a5b040086776080010054d080010e08001510184d4802c080eb9d00383c804e0800833003050844a,
  0xc5bb0000e0800e7506de74807c1a580c001e0801a1103d1a080123e7ccc001e050a0002600f5e40040808010a500163082ca4afa34003608003fd01c0d0807c081b4b70010388012754eb4005008032c90553ac801808260f3000d1c8022081b347001b0080321da28c0006334fd000100833cf10002d080c0319b30003c09d4e8005a08083a700045c802408005e73eca6c80060895309000030801e02577c003ca46bec005008008290024dc80463d87500006046cbc0096235b1800daac8374016e083b45b00014882d0080c499000128800a08025970011648012122670003208008413570d480700825ab30000848006085d2e90001e0801e086716900003c803c0800869040ac4803e0800d8b0068f0807e04beb4000a47f2e0003ed703fc003a08082430024f0826402a8280020080a5cb00a2b880760802a83007a1c815608006b985aaf081f4,
  0xb7540002a0803bd7058ee480200800bc3021e74802e0800125020730800c08078dd003318805401b390002408002f9006a688066080c7bb002a0c8296ce303003b2080018d0c5634802608002f51109208024031c480028035838003808008bf06beb8804608104bf00137480080c9ec3b0000048024365734002208013ff04f8f0807e02f9c4003c08053ab000a2c80384f0aec00362866a000040800e4b25b2b88054036690005c0800175080018d151499006408092cb000510805a08006fb05d03c80260ca190003c084598f00032880a808000c51ddc8880de02adcc003c0c3e2a10000048372c37f70020e081159d000b7c8018080dbad000774801e081dd97000138800630d20c00540833395000114801a0800c95036a60807008030a303f9c08026080064107b994811a08000ad563fc080b409f878007e7cdb9c001005516400aa11dab8009c032870002208005f30f8c1c801e,
  0x8011ab0471c080b41cb5b8007e072edc001a0acda800060800ed107e6bc8058080880300069c802c763dfc0028081534001e08008a5005b08804e0c671400a40be31c01087e1c1c002e080024b080042500a999001a17578c0070080247f0018fc80265d7078009a58aba401b2080bdeb001ac080ac08030bf000f78805006b828001c5b047000140804045006c28805e080363503036c803e01c6f000f40801fa500feb8834a0800c896469dcc162034c300018080a49b0001c0803408109e700016880180818587000a38803008039eb003be88002080263b001cc4801c081b26b00078c803c0802773013adc820608a3e5b000028817a0800fd308171c800a080001f08001af0c43810036159bac0008bd5eac009a0395100014081e925000088801008000b508002cf03c7f9000e0eeec4000408001f718605480fe2450d80204081202b0001a0813001b9000012083466f0000b4804e,
  0x5195b4037c09192c01e208169d3000dd880180802a2f0774388064b0b0b0001a081d8bd0002a4811e08000b5029220819e081000300018c814637e5d800126df4b40016080002f08000978acca900547666e0004212d374001e08018e514e920805a2c2374005403930c000e1f7dc800160816b9b000924803e09315df00004080dc330948005a20fa3c005c08051cb000914803608065570019908046624ffc015e16dba800160800bdd023eec8014b33b840028080013d6fd59c801e0800a9f003b8880140808023016c6081660a3051f00000c819402a44c003c08006bb252bbc804211c570010004e81000060801a7d019c448012258fc0000e064d54003a0a5e100008080db11004a2083ea08058f9000c94803c100006d0cc95c808e2812c8018c1fe7e0012808004c70264708064080141b037698807414d8e00022152244004e,
  0x800dfd01c7d0800808035650014e0800c2d5af80018080127918617882980807f87000e2880c61a1e7c013a0800f5b19d438801e080384b000754801c58e474002a0802897001ce0801a08005cb034c9c80300230bc002805af5400665b7f70000e08007ed001f0c812c28be0c00220800b0304e198805c075d00008e080022d0069548062080079f010ae081d408002dd0073d8820a06c67400402a936c00080800d5521f43c80a20814d85000470804006e010009c0ca75800440807de9004210824c0800083070dc8807008062650004988012080510d00030c8008080153d07c07c8010082fb55000984804206bd00001202b89c002008002bd01e71c80465bd01000181a86e000061af07c002a0800cb5206580805a930504002408001b72161ec802008010bb056d74801616dec8002408008330076b0801a080394d07462480220800dc92c9bf88074807f7000f6,
  0x690a30000a08000f10193a4809208008ad1757788016080b17f0005348024878e2c001e02329800420800515d1049c80f04079ac002c08297c004808000e3080038f010cad0022081259f0020e8805605701c0066533060001208fcbb3000014803c08f4549000014801220b4e00180088753f000020850208003e5222ccc8026bb417000700355b0007e162a7400620806bbf0002f080100812e6900075080440823bf70004a8806c10ef50003c094b787000028801c0800a81020ac0800208008830a6d74805215ad28007e1d4d7400320eed780006345b6c002208f771d0000188066103ac4008a02692800560805c5100034c80e40702340034080060d15300c80387fc3e40012a6932800cc08000e9018680800a080169300a464806e0800a1300d990801c02e608016a080009d080033d03a6dd02b808314c010003d07400740800bfb0262dc805e,
  0xb49a8002408020ef0f3960804e09dd00700000c800808004ff363f1c80040500c4003c08004cd040fbc803208499b500007080289db30000e008024f70022c08570246620005208001c9047f94801208005577e376880300800ffb239a48802ccae6a0003c08014b7002f3880300803067001f18809417aba0001808046d30009308026c6f6ec00460f34f8008401c3b00008034e40001208034af06e614806408000ef6d983c803810affc001008094e100459c808a0800e9b00981080780804b0d002c408056080079f00cdc480940800de575a50c808a26a228002608041bd000c5c802a080139d0021e8800a027c5400300a4eec00f6080b0e9006c18819e01f2e406c60252f0002630a46c0084080127300470c803a0801a2f0008e88026052b2c001eb450c00006080af33003e5c800a08022030487e0805a081675d0029c4800e01cc10002e0380940032,
  0x8c9d2d000054806e080472f03d5a0801c19c5d80020082661b00054880602f3078005808518c500004883ea02358c000c080d559000edc801e27cb70006e03a184000685bdd800540800be1017380801c0816a4100061880080800eb117741880040803eb9001e30800c061e480056080004f02f68480540991b3300001c802e0352c801100387c800ba5aebfc019249bdd0006c0e9ba8002a130f2401da06bab00010319110000c5da0f8007a0669d4002e081caf900115880c20802965006634837e80eb0800f008218990002c8800a047afc004802f454002a08043b50003f0800608008ef0019d48038052054002203e730000c084ec47000168803c080001f080007f2fefe1001808051230029d080d80693c0002008bb8000940800259310d5880b60802bbd000bb4803408008290af41c805608133f7000758800408086cf0005d08054,
  0x199b0005c08002b323f7e880120800bb900238c80580618fc0002308ae0002a434774008a080020908003e5006dd9005e0801af3000ccc813408000b501a41c807e1de56800ba1d639c036a0800233658d108018554ca00008080501b009b50800408007d30135a8804208010691641e480140811f3300017c807801976c01a8081631b000c8480620314a800b2080003508003010afdad001208154ed000f908002081727900240480161344600056080f10700046480781f4494022c63e04c00061acca000d4080038f00693882320817bbd0002dc826608001c94064c88010045798006e1d2c04000608009a901ff40805808cc18b000030802c19c088003c08d836b000040802a11cdf4001e08276530006d080227ce20400180858dbf0000848020288f040088080276b0023dc800c01a6640024081819700009c8006bd8700000e080df99004b2c822ccbe32c0348,
  0x804513000bf0836c08818e30000688048080746b001928800a6255fc0030080069d02118c80babf4900004e0801d3f005304802a4022100018c467a00018080010f04e510804408016f9001b08818a03e0f4023a032ca000a808002930adeb081140535c800240802f7d006de0800808000950800259103bd1002a080630d01c6ac8006084f7fb00005080b208004e128b45c800e0807993000e90806001d810001e0800f0d0b9804812614aa58004e289c0400e408049ab0039dc801e2a0098003c0800a2107291080282d684000500800083117d60804608000250c25a4800c01d5ec001455eb1400d20801e9506581080780831313000640803a0800dd30269dc802a08167410010688018080010f0164e8802602a3bc004e414ce00028026070034212c6fc01aa1314d8009e01b284001002400c01f2cbcb08008a0df50c004a08053410007708010,
  0x805c0f0093ec803008e7aab000014801208052ab01753080d8080125f0253c0804e08003fd005144800c4feb6c002e080003d06c1b081440800fd302a588853a1f754400560971d800660729340048080b07d0089248076a242c0000865c69000340800727006e28805c38c5d0003c08082df000b98812a3bbe24000208000c70225408096338fcc003a0802c59001860802a08092e7000354805c0f73ac00465f6d4800140805dfd0078208042080065500a6cc802808016bd00c7748020080215900675480a607ea8000423008c4028a08019cf0205788196080563902781c8062019bf80004198f300062041d5c007ca9344c019808131c50025a4826008006475d9184800c4c5434002e05d6f0009c091b861000018805008079cd0003c8807202f09c00180800a31101b4c80be0800cf76d066880320bb2d4000c08028f7002554802e08003136e82f08020,
  0x802a25000bac80420cdb4800c8082c93b000088804203daec001e0800655002d9880e24d8104036006a86c00c21822d0005a08042f1001a84804026dd14003c024f3c004e0804937029748802a081422700219c8080080582b0030ac803038213c01aa08003df080044f007c0100d60800f9503d0bc801e0800c610365e880860e5dfc008ac3a2f800401752d8001a869bc4000c080015b00af54801e08003a10852d0802808000fb0800277034561004202328c003c081764500024c80362f8e48003056d588000208002573adddc80fa0ee9e0007a080040929a2b480d80801459005b04807009e529100000c863ccef7b400660804d330142f88066080049344f184811a08000fb2e79b880120800dab22fa0480080801d21002d64806609b8a8000c08003f500fe0080120c1bf4000c0310cc000a0832da30003f0805468281800181f750800200800a635fee688012,
  0x541d34001e021138003208000c708002950e65b50004080199700e8a4805a024ac800b006d088003a0818c71001f44803c1ce74400060809b2f001c50803808212f9000500802a0c7c7b50000048258080335b0008bc806c01cf8400520a8180002a156f0c00182b9494003c0a470c00060800c31001bd8803c08000d30db300801808023530041108072088fec003e60f7d000280801e2b001aa080620800a9f00730480280800175089574811a4b32b801145e74f0019ea985ac008c1fd324004e080001708004c10ac0c100b208002f9080062f00558d0014401654001e01be1800220800e1701137c80e60821acd00009881660814e7b00179480080802e9d000b2c8016354960001e08000b3080055d02d96d00ba1ac37002b408082b5001568817a081e0530017448004080312100752480207aaf4c01f84b99a400280804369004314801a08003fb4f1d68805e081773b0002048018,
  0xa2fcec007c1aca9c001a11168801ba0850abf000084813e080003d5fcf5880a8080101f014a188276080065b00d644803808016e5020f14800a3d0398000e0c98bc0018084a13d00007480a83c89bc003c02c4ac004608007133b84b88018153018001825321800b0664f8800c40800119080045d03d6810026080c3d300019480240822ac30005248004ae6bc40042b209e0001e08000a701ce8480b008018e5012a34801e080b4b50003e8805a0801a87008f0c80222385900014080230b0045988018080138700dd08825c5dcd8001b64c1e2c0026031738001e05195c00360802a9d02a46080067c66fc000608003a1159b3880062f34c4000c26dab40012035d40002a87d6f4000a11aac800480800593cc9108801acebc240144081ed97001174804e080252702327084b6080061103610c801e72c8f800400803e33005f588012,
  0x3708c000208062dd00c4d880580812a99001c9880de080ea7100599480200df7bc004c0831c610000b4819245c9600008080048b003f70806c080737f006418801808aed370000688024080120d0a0040803c414f28013c0800509010470833207cfac004c028efc004aa4ffc00066086cb57000034800a080175d00e460800e08024050017bc80d208002a1afe9a08130080683f015e4081c43009e8000608001eb01122480040807eb900219c805a0800e09003c30803c0800493023e6880362479d400960800745110d60802c3fc6e8006a335f1c01460802615008a088006080017b0800191028475003603d9d00028080a5850008a080b40803119001ae8817c087419d00008081c0080129725c800801a080144d061aa48064026e5c008c03d484004202ca58000608002830b00548172081482b001ab88020090f6800420800ec33f2414807e4dfa28000a080015108001df020b8d007e08011a70147a88032,
  0x800329005214801e08002230e5a58802008006a302a0f88034092ac0006070fb00000208009eb04559c808e049920015e08083690006bc833608aa3ab000058819605f5140014526cb40022093de0004e0802a890120cc80080813405002fe48012044030000403091800120800acf00210c801e088f68001e0800277010b6c82f608004811f2c4080cc2e2748017e045564000e08018fd0017308022a86ad400121968d80020082cbcf000188802808023e300319880064225a400aa0f0f8800220801ad7001e0c82d8080250701b454801e086c251000118801e0801e2500134c80163415e0002a124f8c000e0aa930008e3a34dc003208971000be080410b00120c81940856fd700013c80820800b2d001a5881044f8680017208012bf2d2694806c01c5b400560934939000038807c0800223006d20801e0815bef000f6c803808001bb00b4948034,
  0x816fff00016880540d7070002c082d5bd0003388004bcfb50063c052c68001a2b8d940042159640004e5ec8940024080081500ad6c807214409800280566e8005a08080d700612c801a0800241010340801e0803a6d00113c8010905a24002608fc38003405ca3001100800b6505ce70806096c430000c080268f00de08807c80e8c0002408000fb0c631881e80ad74350000088016120174004e0800c0700e3a0812c08001010139f881040800449363680812408055b700124881da0830e89000084803235f420012c07f388003c0800d21001e1080880b69400048457a70012e0800e4b0099dc801e08003e51acca88006080006d050adc807808111d300143c801c480aec003609b2b93000018800c088c03900006080300800455735900806e13c63400644c20e40080080064d0027c4802abebf280336079bdc005e23dae0001e,
  0xbab48003008007e1b58d58801ec5d08c003c513844000abc4e40005408037f7008b68801e13e4d4005a080f21d00022880120645e400380801d09001594801e0804c2d010768801608025ab02c8bc801808007d3197d54807806e6340026080181d003c4080460811bfd00402c8008080404500411484ba080005908001b10d04d100c80802cef095ce08034190218043e083b3bd00024c803c08079d9002fc4801a09ee100018082d5a70001a080ac08064930004388020080df73000158800a046734001208055fd00af5080620800a9905ba8c800c080062f03fdcc80281c66140044091fe7300001c80180801af300a2c480240802e19001a6c807e045c38000a083dd9f000054805a2b3020005a6013d4009e3c7f90001c0800313005c58800e0801583023c0c807ea51360004608002a10ba6e48078080132700335481bc0801de105e44c80381c8734005204b558001e0804ad502391c8012,
  0x81a131000ae080080a5590005201a58c001e080c97d0052b08044080013d08004c70296c9006401abe0006c60574800c6042714000639a950002c083e4cd000058802407f1f0005e8ff634002008008e106b6d480840800b23070f54802415a6cc004c08017bf002c7c8024394cd400a801fee401b008003c708006650080ad00ae03e688015e206b3c000a080009d043b78801242213c01320b5380009c40dad800561221a4004e080098f00620080180240d000960a1d44013e0b7818026408015f70034a0802418390800040813b490001b080da080362300152c8034536424003808013450b536c809a08003d100eaf08114051af8002008001f73404688076080157d001b9c80c222761801180801471000d0880300801e4f0018d8806c16881000b0081aaf1000d90803008196b7000110808a0827fe300026c80220c3d380008,
  0x800043084f20c0603e2e200028080b087000ff080140806f79000208801602715c004801bec40012080041b0222788032080116f4c8bd4812a080009559f3d080b407c4e802520800e5d1a445c818208091db00b540800c080f60d0022288034abc9c000062131bc00b62170180066080722f010454800a0801b3104048880b00806e03000de880160e7c2401100813b0b00013c80300c2e2400d20800cc759a398815c08000c708000e3014f010004a669c800d8037a280030080157f0051a8800c071250002c0eb738004608006d91693148092086093d00002881240a3f80002008071e10050c0805808110c30005d080ce047df40096740bd800340800557053ca0801e0800cf73bc61c802003324404c0b63874021819aaac000a08000c70800377079561003c0822b4d000e58808a0220d4007a08017b9081fe0800a0d3c1400320a7446f000008802852f068003c,
  0xcf12c004a0802597000ce8803008196ed0016a880120801acf000f1c803c0802303074a4480460cea3000183d3aa00080080b213000320801e035f84002209fde000380846427000050809626000c00d25b2b6001ce08191cb000094861e8cef1800420817d110005748064040d4c00240801565083acc8014030b7400289bebb40018080118103720c8032083acdb000188801004b7f800780808065000e88805408043f1000570807e08076db0003fc80860801c3d002fc8803a217164000c0800ed5005a0c8006080042da663508008080055d013e4080780867700040080197915d4d083080807e01014a40807208175130001dc803a08447a7000078802a049c7400740800f43069db4806a080031d8e10b885cc0326c000060800dcd001c048018080283100246480640804c010027e48002080074b0bb6e8805e08000c1020f7c803206eab8001e0841945000494801c0801ba7002b2c8002,
  0x4c1f1001045424080040080164f00ea1880140801727056560801e080009508000f10619c500220805eb700036080200805d0b00db20807e04270c00dc02441400181437cc00f817545c0508080349d00074481b2085baa10000f8812a01c9ec000273e1c000300800f5309a120801008000470d8240800c080181d00caf880300801115008b088032217f6c0010081684d0003cc81343601f4003008031f701499c80ae1102a0001025d280004401ec88002e243e6400180741cc00180a212ab00000c80325cbee8000a0801d410406748056080094300a5f88046080421901a8bc80f608004ff874fe083600800ad902a1e085a008e3e0000607dcac000814fdec0010080022d00af74800e105088008e03bcdc001e08002e308805080120802c5900e5a48056080024101c820800c092925f00002880720801cb70010248006288fe80018061628005e,
  0x13d5f8002c080317301339080ae080025f0e480c804c08129c7003dec805a08032b700058881040801ec500c380860a407694000e08059890007f08030080db43001910800a08000ef080012501a815001a0803d1f005d58800a08002bd00b76c802a08000b3080010f02c4c1002c8e9c5800120ee2d4003403a3bc00f008062dd00633c80680c27dc004639d0e00020080020b080033b00bc210004027a08000e01a0fc00285f502c00aa080836f005e28813008004b11846088026adc26c001806f124004c0800049080006d0cb19d018e080071307b0c880e2080ff2b00045c80ea0800e170025b0803808001c102ac80801208028db000cd4806a08001b70800287060589053c09b530002208742670000cc803207a618000a0e59ec000c102edc0042077f88006e02c3bc004803f5cc00b283aa68004a08000e304e43c8006080199906dbc880180307a8002408002dd01b0d08034452cb8000c,
  0x801639055c4480181dc6f400c809d5a4005e0816b1f00048080368ef9bc00a80806871003f8480c20845c43000040809c4dcd0800ca140cac01ce08045ad00733880185540b800200800e3b00a168817202736c003c8e65fc01da0801f9d001bd880b403dfb000560806f4d00035c80340651fc00122c5218000226524400282ecbfc00020827e2300022080423d5eb4000a869e08002009bce15000008806c17f2f000be0418d4006cb0d9e4006e080606b006c8081ec0220d80354080004f03aa0080480528b0000408013af003a08803c9a0b30000208047dd002f44802a08121eb001a9880e24a5ecc013a0faee0006608027c100604480720476f00022080de9700159c804e2269b0004a0af964009c397934000a08051d302b110800c080157d001818801e08003b300804c80421317480048,
  0x37791c005c084a5af00010480360801381065a08803a080101f085a04803c0889da30000248026080cca7006e50813618000130f945c809808256c1000cc4809c08014b10a0b1487c015bd0c0014080240b02cb54800c085f5990000c4802e080023b38298080361aa03c00b0af1eb4004e080028d05a29880063a60b400105d4b84002a1bb1a800060800ae707be64800c0819c1f00012c8032021e3000220ee4f4005430513c002a080496d017d9080180510600044080013d0800167034ac9022c0801ebb0312c081dc10512800cc045350002208091c90032c480120800199123888800801fc18005e7f428c0012080329f002d7880360800a7f053244806e080073700a5d0809a02a78c00f20807d3f001a18805408001bb08004bd01e31102e206e02c01aa08058f900c6c88034074310004e08067cd000234801e083119300004880200803277005fc8803408001df0100b0803e0c9314004c,
  0x2c06d0005008004c10053f0801009132ed000030800808004434b0f2080060848a0900003480460800655006bb88054082641f000720801a081f31300014c8016080a6ab000780809e080032905519c808e08116db00016880a804a748007208017b30081b480020802b6d002750804e10f33c000613d8480042080ecd700023c80be100e48006208019b51dbea4808801fb0c000e0b0908000660bc8c0016080035f191d608032080ee1900143c80040800083080023301e81d0038080075501d3e4802a080033b030130802463b81800b80800eed005b3880de2b538405e2080b96300949880a408003e5454810804e08005811b87d4801c163e2400020800989002158807808004cd009e68801c081f9f7000e1080ea08008a502f394806cb0c3940020160b4c00422cdd00001c080453100349880e0cdb088002e07f80c000208001cf08005cb00dc79006c08003fb008ab080180800ffd1e8920804202011c0028,
  0x3f43fc005208004090beb90804808007b5012240800c05d108003c597e1000560800257029a7c82109dd50c01620520600238030cf00018080026b14a480802406eb680008080493d002f4880102a8d1800180982f8002408b6209000030801a08006f1002134805808013810a0af480603f972c04b0080cf7d0030e48006074b80005038a5e00016022b24001413a71c000a08005c90112088038b8536800280803bb7001218804a080043f00365c802a08001df0dea9080180800e1d002c20802e0802c17000ccc803c08000a3132cb480380812c1d00035c80520390180396080857b00567c80080707b4001047d96c000801e46c0006080015108003df02f8c1006a17c46c001a0b9e8800f008018b9002cd8805a080624b00026c80901ea96c003c0804625001b048006077600049008002bd9af620800206971c005417879c0022,
  0x80293f0496dc80e808002dd080063d00b5a500a808003ad00edcc8006961098000808002a502cdc8801c057a800002285a24000c05971c000608040a303a4a880460840b2500012c807a0802467027638801e0801aff00336480125abba80018081260d000698803c5f7e50001c082068006c02f1c00020068f80002e09bd67500000c803208020ef029bc0807e08016390016b4801c08bfb4500009c80960813bbf0007e0806ea063e4061002937c00180ec4e400540801655006924808c0a91ec0030080006d021a0c8234080038b0047fc80180803a13004c64800408f97c002608080bd004178801e035e6c00220501d8003008011830112c8802007008800dc08043330077d0802c080095f34ff88809a180954001a0800c9100851080220a169c700000c800c6e2254001a080199700f50080040803a2b0005b8801810e94800020801c3d15467c80363d74b80072,
  0x2728000b20805d13021ccc80120804645002aa880ea0800dd3028ddc8008055f0c00a608001a500ec88802c080fdeb001d308030088d3e900005080040800bc302c9588018080405d052c9880180ad83800844f7ee000d805d390005410b58800620800cfb4bc3d4806c2928a4005408006ad0042d480ea08056ff000a90815408089ff0001f8823001b2a804fc78cff000080800c730011e08006080077305b3f4807c10c77c001e0801d2309bd608080adcaa0007c164f8800a86af968001e07053c0026080003d063f10800a01e5dc006202589800241ff490003a229c2c002008212b30005fc80180804d2901ec7c80520801b230205f88014080636d0024408040080052f047940800604c3740030080091d01326c805c021034006c08010c900ae7c8046080962f0004c8805c0800dd50057808072080159b031afc8168082fcc0310080330700084c835c,
  0x80017f9a4600807ccf6078003e1c8fa400460dd400003022f7a00006081e287000174802c02414c00460812121000f908032025384001008060730054fc801808053fb01ae5c800201d21801c2085599900008c802a080045507b6e08480080580f01616080364209040028085145700024c800c63b154002c043654009a08020110285c0801808005bf0c7e3080060801aa7133c1480660850095000258803e08094a50008cc80481d7cbc022c08083dd000744809608010850106f880140800d2b054b0080484197b00010082b05d000090802a0808c1700a014806608009a900183080140fa73800281d4be800f00895f95000018802a08001c91fa814801a0c7d30005e031f44004a080f0a9000100804605390400ea0800c6d00246084b00681c00074036db8002414bb50001e1607540040081e10700033c803e1b258800960816b410000dc8216,
  0xb2824000608000c70d70288036259224001e549ea00056080064d1713448012080bb3d0020f0803c3950380010b1b9e800ec080199301c2a08622080a6b500029480f20800a630094d880060801ea1004bac801608011fb2401808026082327f00070c80280864f930000fc805a08026290417f0802a0802c570006cc806691ad30002a6385d400260483d00028080236b000660801a20c9e400e808009550042cc804e0801609050580811a07c3bc005c080254302bf64800c08047870070b4801e06e240003c62c8b8003a081f759000144804e080103f00241880180810b610005b8820c0800e7d004d90829a0585f404921e4bb8004c08034c9015180804a08006a3003f1c800a0808563006b888006080b59900a3d4800c0835a3b0000548030082b2890005dc80540222e40032083537b000508802213fbe4003608589c70002b880380492380088080dae7002bf88038080044f14a1b88054,
  0xacbfb400569b9ed8009c0711b00040080f21b003ab0804419d308006a08015c50098ac8390080085d02a51c809601f6f800c246e4b4001e3c70b800beb4ff6c017a85f96800da46990c00486ab5240190080188f051f8480f208080410028708018048e600060080227f012ee08006025c24005a05db600022080085f23130c8008080092f0019f48012d36e680004080009d01c1a0805008001190c6bc08058cd64d000063049d4005a0385500078080029570f1a0825a0801a4d0629e484c80802fab001a448010023d84003001a72400480800167cd94348032080160700ffc880400800f4d0122b88018080a59d000be880c80800c61054ab88034080319f00780080a407de180040a97418000e71b95400280800b110cecf4808a0800d8105cb988012048a8c002a080002f5c2ec0800208105d9000bfc801608108f5000ed0801e,
  0x82b87d0008fc801602cd48001a03250c0052624d50000e035614005834b57c0026cfc998008408000b504f9f08058080017510ffe0849e0801e2f00195c802a08033730072f0803017eb300008444260000408016d3000a6880c6121c8c0032087ab8004e081dc410001f4801208000ad6a16a8801808065c5001e58802422fa5000ba07e90401bc080041900fd6c8052080004703b6a080020808dd9000c5c8064734e8c001ecc88f800480807ebb00208880ce080075126cd34814a0802ba30017988532083008f0000b4800e5326e8002e080056500747c8002082e1510004788048080033514ca98804610341c006014baf4001206da5800903ed318004e08163f100038480020800139049588802e58b42c00480800e210182f4802c08005b302f76480ee889068007e04800c01100800137080040f0350d50052080007f07b3d88032dafe340010,
  0x89f7d900002880406b61a800680806ef300df88803c081a4dd000fb080d20801edd00d7e481ec1d976400ee9ba79800ba5b9bfc00e09b740c002447599400580800b510014ac80300803e6500099c80120215b8003e2b4e540078080a0b500017c801603393000aa0804963006524824a0e4b5800b4080c81100306080020803b5900bfa48028080066500263480440805cc30086a4809a0803761000930803c8403d80062080332b030a8480f408024f5000b1c81ac02550401a203f750000c091a58001a85a98400a6868848001208010c901c47c8042080031d05c5b0802008020ed000f508054155d680118080018591186880ae080016f00ae6c8032082fd43000188802a080006d02b82c800c0800be90518fc800c7c06f4007208570c50001f080ae080a52900632c80ee08001af021e58838c084ee0f0000408016094ee40008d96d6c002808001c10464f48020,
  0x804229001a6880400a3a88001e5220e4001229851800140648a0001c080485b000708801208005779843b4806e08d675300005880b80ea2e8007423ef3000ca080023301755c821e080009710d1808562075b3400263635f0002a080bc45008944803408000970723248038080780700183480160804ad50007f8800e08a19400100800f0b01b8dc8030080892d007ee480660a41f000020800557274b04802a0802ed30004b881680806ca1000ce8800408151550004808018080008b0418b0802a08002cf02e494803c080064103042c802c21263c0046080009708004fd0425a1003805797000d29ebbf4012603614000465e9af400320814521001ab084600d62f000480803235000f00800c0800ac10050b880423c207c002008002c518b6cc800a0800139035f70808c0800295057c8880040800a67ac18b080800f56b00016080067f21c63c80782597f402c408001b711330480da,
  0x80026901c50481d4082919b0000a4808471b384000a08012cd011d90801e080c2030092ac803c0802a5f0a893c8078085d17500006c80380801ff3000b2c801c8db4fc0084080014b21000c805c17b69c015c15304c011212709802ae08002f99b56cc804608015830c9360801808002c5849930802c334598001612e274004e0a33b000a4700f880028127c6801b60db45c00020349d8005208001370369e480320804f0903128080880cb9d000300807fc301197081f80e05200066080139f221364806034b624000e0854ff5000038803cb09300000603d84c0012080009702989080040803661037878801462432001fe05a70401cc08320b70000fc81b608262510001e0800c766f080056080091d005804802a02eb580018081174f000d5880ae080211300109c804608005cb0066f080140803cb5001268805408013910763a0808408013bb0da10880d8,
  0x56f9d0013808018df1cb0008242080022d006ca4812402b5cc0026adfe8800487e7b0800100800dff560ec880a40811489003cd081cc08004fd01726880360800623280f5c800208082bd000398807c48f270002c08005650467c88078080566b0118b88066080016f080079d00a94d000a083aa51000078807808003770293888014081239d0028f0804e08054f700b114801e0503c800e808006a300232880f0aefb2802a00801d7d007de882180499e80004b52210007a032c84006a09eb38003022fb48000e080605f0275fc80100bfd3c000e807ef000060c418400c4101964005687389002c808004a3006d2080424b999c0068137bfc00300800b3f013f4c80c05088dc002a0832ec10003b8800408020330688b0804208000c708142c804a917768013008000e301e648803065899800140803d0d014c30801e77331400640801bd102619c802c,
  0x800cbb196a548016053da80480081dc6b0002e8800e0800eb701c3dc802a08016eb016648801e7465e4004e7f9cd000540807af9006998802408001074301808046100002558035c80380dd264001c08314bf00078c80140800d2101187c801c083b25500003c800c1cc7c4003e0aeb18b000008806c080028d03ba80803c09ccb8001008000fb017cb881080800ddb012eb8801470cc10001c0804bcb0017e880081fd69800660807f5b002d64801c08006a100510c80026b81e0002a10e074004e0806ca9000b90801c08003f505ec38814403069005b2877c7400120800e1d0e6928802c222ad0006c0801ec5004bc880360801cc900c61480060801b7f023c80800c08044d7004378804814c588002202520c0164a0a68c00fa08005c90d02d88012053c4c00b036184c0070baaa7c00de021d980014746630002a241504001e0365000148,
  0x8035a1002220801e8db034004808017ff010464806e0800a57591988804008003293210d88030462138000c13d4c000067a29d401f40801381206f8480e80847da900015c802a080277f033e58801808005f35c16a880540800b9939fff0805c21098801980f41a8005808006bb80d0188032103ccc00340820b6f0009b4800602cfa0005008008bf8cd4c08024085f8a90000f8802208178490003248024089260900009c81040800eb11e991c846e07b0f800060812cbf0001fc801c0800f07164754806208019fd015400800403163800380800827063a88804008016af000a38812601fe84005463bafc006c0800209012f84800c08043f9017094809e427b3802ca13fe04006c1da9a4006a71c538007a0800c2500161c8028118a640036080138b069ee8801e08054a90008dc803c08889d900008480440898bff000074801008ae42b0000248014020a14002e08000470c9d68801a,
  0x8000b304b5dc802a080fb3f00015080b60fcf340006080240501b1e8800c080157d000ce0800c0bf288003a0dfd34005007f6dc003008028ed0bd95c801808016151feddc802e0d135800c802dfc8008403da500010080033b01d610800c2132e80008074198002a4eb95c018486da14041adb9e2800600800b1500310880502fc45800d808042850181288022080030101b3e4800e0849f37000178800c08095e900109080fc08046cf000868801609e280d00000c804202e248000e172aa400e44accec000608003970eff78801808328e7000158807608b5bd700003c801e3458a0007269e7b40080713ef4025608001b708008f90089d1001e0efb1400a2090690003882c6a0001e0fabbc003c021bbc0036a11dc0002a0443e4006009cdf1b000014804e0826ab90000b0834206d06c0132080199702df688064,
  0x2364b0005e14d6540042080335b08505080900800679007f5080540818e4b0000a8806e0811939001ccc813201ed180162072e440012026c0000280800853004a10800c08005170373f8801e09d5cc002a08063f50008b880420800607080064d002d3d000c080a79500588c8024082459b000714801ecaa178005468f94000122e70ac003c080018508002bd00b61d014008008510034e482be0800bf500233880fc080790100c1d0800408027af002cb8804801d1780044080089b016cd08040081d4b9000450803008005150ca530801e080298f05c4cc80f2080009d359770808409f70db00000880be0422c4029c04edfc002403ef74001e06b89000100e0190002c080fbe9001c188022080067f021ef4805608e98ab000038802809a00801ce0802add0013ec80e409d734900000c820a352320002a08001cd08001f702ccdd0038080103d0024bc8042042008004e01abac019608026d500a5908066,
  0x449568002672ed64008207093800e60878d5500003480c6083113300046080340820a3b0002b8806c08025cf0088e08032080082178085c820aa36028003a0805a17000f3c803602209800060800bf5164964801e058d4000c80807907013ab0808a9646cc000a08001f73efbf880423b34e40024080017501da24800e08003290e6f20800a0dc41c000608001b1020580800201f78c003408099cd000ccc801e100003b15250880360800305008f648048080013901fcd4800201cf2800b212384c000c0802d07000aa4806e1eda8000a2907a8c047a3e5aa8003401b360001e08c35dd000054801e18ec58001a080311902bcc480481b79340016b64f780074a9a9b000a008028210016b0802003b6500004081dcb70000a88042680de400122a7b600048080025f30bf1080180800293005e20805ac41d54007853fa9c00e6,
  0xc6516001d60801645049b74800a5c6520005087b2c0001c0802f270024d880860985fc002a0802027003028804e110dac000a080074f02cbf8805608001c102d83c807c047244012811e46c00700800d137b357c80260cf7a80040376ff800da0800dff051ff4805861fb5400b409c1d4001a0807b190002d8803c080e8a500592080403a3020004a080118100cc7c80702fe17c013e0799b003f8415d00000c08001a50160a880f4080003d0800133049501001e0800dd537b864803208008f9046ae0801c0800a937c46e88024037f20001e587f34002a07fad0004e080c29f0003cc80142f2bec007808008ef03efec8006080008b03f530803c08067e5002278804e08016c312b02c802a08030790977f881086758c800e2352d940044080fe630001e480a85178a4038208044ad031818806e3b6af400480809397000a6480180fae1c000a,
  0x80184d00097880304716d800240245a000060801c4f0032f4801a0800167080031301dce1001c4398a8007e5a5a840006080738d0050a0800c699048003e21b2ac00100803aeb000b0480080800e57036bec80ca028a28003c080222b0022b0800211f2cc00a001d01c003e4e8fb0006a083381700021c803e321d0000f00801f990d0820849004ce00047c0800d2d0528f8801602664c0018080012512af14800e08002b34d7f5080600a9130000608030a30077ec800c16d704000a0802267001e4880060800161164b8c802a0802a730006188008080017b08001af0234c900526048fc000e1fa0f8002e08006f70b9e7480540f501c00300203f4004208005d502e0808098308f9000361ed1a4019841a524003416ff2c001e080668b005d90801a08db6c006408009c797f98c805a133da0000c0804337001098811a080029502cab4847a,
  0x88d48100005c817408001c904525c800a0801b6b003be88042025e54001208000a70d7ac08024081341d0002b88018020ad80018b33448000c02178000360919381000024806e08005117304a8852e890464001208008c301c58880c6308e3c004008002871caea4800608002d7b73ea080120800b6500bd0c802a08002571710d880020d421c00162df5b800120257ac00503d5544002808008cb1689b480121800005a62cc0800c373158000c02e6b0001e019efc007e08007270c68b880623b7c74007808795c007c09f9e4008a09dff8000c0800b4760ac80805a08052bb0002dc80620800107080035f020a0900220835f8f0007d48032080183b0054208058076d7000201faed0009662d1540198080109115d58c807e12d08806f6080bfcf002fe48036128140004204ca2c00120802ae3001f488034043cb00018216180003c,
  0x82436400aa111a10005e1c75d4002002324c001c0800c910047dc800c08226430000e4807208008bd079920808c1b81c8006608007e14e00d480300840a570000448174064474005a6697c00208059f10004a118afc005e08005c900a7a0802a59c69400200801105005cb4806008235f3000bb4807227d1a801540801709006d808032082f0b9000134800a069858003801b90801060800233536cf4814c0804b770023ec824a08024bb020a608042b8773c004a0f9cc8001e0b77a5b000004809a08010a5001038802a085d9400080800593503ccc801c258564002608003cb00a510802e343554014a08004e1034500803808012fd004e70805a08465070001f48288080109d15e86c806408003ad006e4c80780822c430006848014ae689c00d26d034800720ce38c006a02f8b000560801e710d7f0c80a608013c3004c68800202642c0258,
  0x30ff800010081420002008027af0339e0802e08248e30000fc804acddc9000280800611017820804410ec5800280605b8001e0a17fc003c0802ea500909c800802706400283d232400660800025118c088014020800000a02f4cc007208082fd004c08806e08004fd24346481d2080e48f00598884e208008690647bc805e0804cf30073388024080002916a940806cda3ef8001408005d10059c082582fbe70001061cf50004e0801b2500c93c802ab67300001e085986900018c80620800b57004000800640727c007e122ba8001e01d2c4004e01c7e0001008001995b1a0080561877a40046763938001808092bf000b28800e1e241400dc040c14006c0800c771670c4807a0800fb5004898824c08003a9c86ae08064082238700007880360808eeb0055d4841a0351a8001208003f13f94ec803c0a1567b00000c80200804b1300ffd4807c,
  0x8eed9300002081665a1a7c003008007cd3a16c482542057a40022080017b1168c8857808ce89f000068800c0800125018100803402959800120800167142e5480120254100050080215f08aef0800cb858f8004601b0e400020cfb78004c0802e930180308020080a23100055080160778140038c8b4cc007208010bb0c5c5083a80800a610060a08024080263b00815880100801d690b2368801e08014cb003354800e80a7600028080028700a95080307e7710005c5839b8006c081ff390002608030080011b01220080040802da902527880146534b0002e13a664001e080c277000ca88086082466b0001248010080096b042f54801eb80dd000b4027fd8000c03777000140800be9003268806a03ed8400aa031000016e6af72c058809f088f000014804008007b500a2cc8014044654003a2e43b800300350e80188080055173f7d88084,
  0x8024b507659c805408af9b10000548020082a121000244801c0800239064374807a08002dd058bb080c60803941014df48108080294700086c80de0801c13001948865a081e7eb00060480660bd868001008030b900fc78800604a1fc0012080f547000d0880086e6e78003a08066cd01788c8036212fe8003e03bf44002408001cf29e30c801c08002a59a6a94808408003d72c35448072140bb0001e09a0fc900000c801803d2540042188ac0001e08000c504a6c4808a77bfb000a20485c401ac06c65c002a08008db037900805e062cac034209e640005c020e4802d008000e3014a9880ae08c59c000a0800373296268800e0516740052602da8007e080ada100099c8014080004708000a70393150046076278007a1238fc000a08176890001808038321eb0005402cd38001224d894000a080352d01e0f080fc080183b0823c8802608005bf02f47c8066,
  0x801d9500cc2c801e2e205800540fe30000b2b5962c035609eab0007230234400f0099231300001c82048a7874001c0801c810dfeb4800608001af0184e08006187d940042d051b0001208019150028bc804a0811d310009688118080006108001a3219d6900d2074ea40026080015d080023300b3390012276bb4000609d3ec3000008804c08003c76afb3080326d9ebc000c0713e4004e080038b0046288040080026503ffd880360789e4000208003971d3af880460330cc00320800fef03d2e885e62d6f5402dc08002770151ec8032081147f000890801c82cff8004a08002e7005f0c80420808dcb001b8080341cbaf800242c7f30001408008dd5ae87880060802e6f00916c804c080c5d7001af4804e1085b800c895ff78002a0804f2d01c6248052bf4ea00020080045d088420801e16d60c002408001853f8554805e0804e53005a6080aa02d7cc0064,
  0x6c93002c6082201b00008c80462714880020271cb800100801849123e58800c08004931782c0803601b7bc00aa05d0800166080028d3de0cc821209d7dfd000010801c08000e50c9f1880d4080006527bdd081ce0800f290319b480a00804bb50070d4802401ae8c001e2c1e1000182e056000120f04a4001a0a3f13d0000088010058398000e08006ad628f9c8088080fc43005d54800608043eb0031b0805c0806d7300c92880f6034e44001008017770009e48090d4c94c003e187bd000fa0800cc700747c81ca080031d378968818a080009d17d474c0da080089f00cbc0800c04ead80030bfebb800ac050790003c055ea80030080028d13873880480802287000a6880780989d7b000018807e14d6cc00ba0ffc78010e031c5c0042b4601800c80800617003368800c01bc20000601ce040042080e7890026f0801e08025070010348018,
  0x80221b008214801208008f9654af8801a63d03400540cfcbc00a00820f7500006c805a0806a67000318804203f324009c428de40324080288100096c815c0d63a4047004c30c0018678c2c0070445e9c001ed76e200036c36894001a0816bdf001880801008001390ae06080020805aa102b0cc803008040310067848016064710008c18e2180028080071f007308807a08010bb147fdc801e08bf05d00003880180802f83018278802483ad40006c08007bb00b948803001e1b8001c08008e12a0ff0804a09d8a4004e08006fb0416e0802a95d8bc009608016e501af60806408002f5042a088024083c3b9000330803c080336b0040f880d4080010101f8b082ac0800ae5033b18800408010792a7e30800c080a4ff0048a8801e0a689c008408080f50004d4800808000a74d5ef4801608006830031088014846470004ebc96fc009a3a428000720802b1300acec8066,
  0xde50800401599a800305bb13802d208009f7004dcc8004080095f24feac80e003a70c003c17d574001c080008908000df1c677d0002080673f002438819c080055100fcc0803602c8a4004a08087b30016c0801003e22000200803a63001220802a08103a300052c8028087c57100009c800c01c2e400c6080341900aa5880480802e9d0895988162080663b0075b4814ab7e3d0000607f3bc001227e8800050080f8650003e080769b4a740050080103912898c801208011a103673080182b6300000c080f0d900032880720800517003454807e651ad8004c0800f0b50e290812e01a45c01ce0800a6100324883fc69ec80002e08017630dd964802a158730008c090aa0b00003880120803335000dfc8018080025f00cb54800a090ce6d000030800e081943b0001b4801608000e3016d28800c0c6bd0004e56a1bc00620311b0000408058f90029588030100000b0800067946a890096,
  0x81428b00021c807a0814441001420801e160ff4001c08059f50003848012091ad81000048801a9c860c0028cc198c002c1ba70c00c00800cb9194fec801ec6a9d000e4080be75001a3880fa080254300ce9482f4086a1fb000024800e026e7000480384a0002a1b6fdc000a0801b230041e883149a4b1001185276a000300a4dc000d42137e8007008000b5028908802a08022310012b480c8080125301dc248054c8d89c00100800e270145748008da7904000c080011508001cd01ab0d003c08000e302d1b4808208003b92c2098804e0801edd017ba480f00997bc007e3cf33000b0080291104af50801817b52000362944cc0030080014b0295f48004080015b44651480ce074f90000a08006cd08e83c8032033bf8013608003e50f08348066019d4000300803df300e2e080207deb200060043de003300800e1d102b8081320e287400d2,
  0x82f07d000adc8076080c8f9000948802c080007fd933a0801e0805f3300bec481fc082de6b00099c80e0040dd4008a0800b3f01472881e6080042705ac2c800408073bd0102cc811a082af5b0002108012019e3c0030080076116bffc805c0814ae9002fd480240817edb00236c8042a77f980030080354102c528831808010a3279988807202c32c0040080d1d7001d7c8024080092f3ad3348072253a8800200801f7511e498804002146800604fdcb8004408016690b4860805203e6f40038080011919713480460800301ccc18080368a1a9400d80800d2153918480a20804bdd013aa08008080009d1aa3b080281046400012080722500036c800c43a274009839142402e00801a2100248480200851cf100008c808e0801b8306d1b88032043a8c000a08009070048c0802a0d01f4007e0924f001ce08008dd031884806608be7c9000048824e0847cd700014c801c7f5b4c002a0959a00006,
  0x8006fd1ea5e881b6080c1330010c4801608322e10000c0801421c188007601e0cc006c08013af056cac801805e0bc001208165c7000180800c08ebb5b000048800e03860c000a0427c8000e083054b0000c4800a28f608011a03900c000e07c838009a080ad65000d2c810e08008e10041b880260805029006a548028080d60f000384803e084bb0001c08083d5009c1880440bf7d0004c01e76800540804135001fb080f2705bd4030a0800119535578808423019004be0805c7d0002a480ae08016db00107880280800fa30016c8802006051800820acd6400260802a8b002db8802e080bd5f0058148006080009705fcd08012080085f005b8c802a25c5d8001e0802b3d069c6c800e08010b10099e0801c0801f7b050f8880120800083080018504976500f20800a63004c608010030000005a0d50cc00060800337018e4080560624bc001cd8858c002402bbfc0038,
  0x843cc0001e94ba5c001ebdcb2800202492680042c46f1c000c15203c0006080044901be2080cc01a09800a802b958000c0802683002ba0801208051a10006f4802a081394f0001d880a20803161000e8c800657c358001802ef8800241d43e00058080266f0597f080d408030fd003ae880340808ac70115e080780805e8b000450803008045ad001d10800e080098f18ec5c801012dc5c000e027ef800901a9df800240800923002a1083ba0cb39c0432080246b0b40088006040804002a0801a21000b18800a087db1900003c801210d0a0006e028bc40010024aec00a808033250024b480120800065080023b1d4751001252e1a400ae06d350004e031434002a0800043080004921ab01006c4c9de80014080003584f8008016080ce2f00075c80740802263066214802408005bf006a64801c0804a230025ec807a5f7298026a02513c0426,
  0x80037301e2e8805a089933700006c8006d804f8003845047800820c261c004a168860004008045310217e0818608025131138bc827e0813e770004d8802a04a954003c0fe8cc006608123710003408022d09464007408000c71ffad480104368cc00182f411400560825b370001188090b9f78804a40c29f00028080085d0ee620800c96b088007802653800860801dc501d554801e05315000040804d510104b88014076c6000067c201c00520805723002a308008080232f01bbe0808e08007cf014ba4801e08000b3057fa880a80a3f08006808044a501ccd88076080a07500585c82c4080013309ba9c8018080b80700417c801e0804b31004c38802608007d301ba6c8030081c4a700043480403e6ea404f20801ce10035588036178e0c00c008062210034d480140d252c001208032d104340080107754a00002080e5450002bc80848d185c000a,
  0x8b79dd00005480180801867019af4816e1d0f5802a2080038b99c34c824a95acf0001408804e50000b8801c3044d0009c08043330024a8806802c458008a01b18400a01afa5400a41f6dd4000409c5dc005c080d5c100319c80223ea0180018294c48000288147c009a3576c0009c08018fd00511880cc0800ce50015f080622b0f1c00c6323020000c0800d1f0029a880e80800d0122612880180802807000738805433672000800393a0001e0800503180bb4813008000ef0985a48218026d04004808fa6cd00004c805203bd60001a031c7c0016080014b671a00804e55adfc007a080058f087530825e5c4a1c011808f1cc01f808044ad000774804e1425a8002a081ca3b000d8c80140800abd43b044808a0800fbb004178801253d67c00541e592c002e08006f73bb740804a7ed67c005a7bf9380028,
  0x806c2b006fc0800292f5fc001e47f480003c08085db000e68804c08022ed03e0d0804e0804c6100723c80140828bb90006ec83ae0800b654b947080188e32e004560c85ac000601c2280004d07ca000182b437000060801945034e6c80240803d7501307480660f76b0002a080012513125c801e29d480009c6a588800180800233011bf88024080321d0004b0802a080184318129c803808009e38762548016825960003008021dd00d38080981e0cd00094484128000e1d6d64004c509e2c00aa0802923000760806412ec5800241e43b0003008126190009f08044080a6f1003098801608001bbc1b264803e0802c0f01208080400800089237600815802d0b0007e11abe400060800b890016d8802e09c84c000c080009521321c806c7f63a4003e08042f10150808138abccd000220800c0702e044802a080006508001fd1d1349002a082a4510002c48048,
  0x770cf8004e08018d70b4d34801208000f101c1f8802e083c9730001ec8056080019903737081ba080017509195c81b80576bc033a031de800200800623033dd8801c0800c89004080802408009050479b880420801345003624802678ca780066082e8fd00094c80a80b82740048076c3c00180f316c00606672a401c0080055d02dcfc802a1fd808005402ff7000180800a6f0058e0803e080107b0dd374800c053e540030080052901c35480580c5bbc003e080569b000a00801e0800b5d0079f480acd939d400a226a1f801a4082f7ef000060801202aedc00200801fd306371c8054080115900304c81780800dff0183fc801a08001b1080070900f9b1010c0268f8016808000c5055d88811c071d70004e0a873c00b40803307071b24800a1416a8006c08000c70176a0800e0385dc0066099038002e0800971043a1c813e080c91700066080545fa1c8003c,
  0xe941800980239c8001c0800107487da0803208083ed0002fc800a6add4800264c250c001e2bcd2000280f3930027008003a10905d0803c091308004a66564401360807dbd011e08820a082a211000384805c2fb0c4001e062ab0003c08022db000fe8806c488d2000161138a40002080016f01fb7081d4359258011a0802ccf000e148042080155f002ad08106a0776c0006080013902cb088036080a0c900ae5480320815a0d0008a880060819d8f00011c800a747be80056028144002e080004705334080ea500b1400d28974c800e40800185080033b04c80102d8d09670016608023630362c4833008009e34d91fc8008081480f002344801e05f038003008003df5b1d28800a67f494002c0688340012130298000c0b89d0004009b61000240804e3703e718801201d16c0014080986f003f7c80c002c03c0012,
  0x8aff67000040801208000c5145eac804c31f56c004a3c3290001208004a301165c82aa080064701a6b880b008053fb00605882ac91acc002c408007ed0025a880fc174d4000d2080ff2b0057c4800a083b5430002b880080c74480004080038f01e7b0801a08012710065a480ac183da4001208000670d0d40800808000b30192508022080135d000e0480061798e0000c0800c411564688002080222b00089c801c08001a301ea14800c08f067f00005480e4080011501424480480c3c3c0132080041b0053b8809c8a8880006808001cd010750802a0800ae74ae0ac8040324e7c04fa1e2ea8003c0802ff50087b0804649d214001e09bc88003c0803ae1000d50800c3062b80014166610009a08014bd0089f480420800199179148800c082218d0002a08030080062b7ec840807808019a319f7d0811608004b10286c481aa0840bcb000470811e08027550074f48002080193100277080280804e19035dc0803c,
  0x800f0d0067ec81e23dbec8019e08003a100b86c8054080618700025480a80626ec000458c7f400240801a93002f1c805c01a9d4003aa3e558006c0806c7700210080180801d87169350803c08007bb133d8880420a7262f00000c80140801c8b000af480f403ac44008a080003b08003050db331002a5d9054005008031ff00098c801c13e9e4001e0813e910009d8809814d9e800240d3a3000280815aed001380802408be60f000018809c1e5a00002a0802cef04aea4801408001af03c4fc81d473173400ac20e1c40060087761500005480480800949007d6481ce0800a63335e08833602c334006208008ad1eb078816608003c700acbc8018080b107002874801a08036af02b2288028080167500a5788014037dc0000a08000d307abd48026080057700e660803c0800611080878801044ab28001a26974c001c52abbc000e052cc00060080230b084380805208017e902cde4800e,
  0x2b4618005e265bcc006687a6e000cc197da8001a2f617400040aac4c00541b0b1c00186b9364003e0823a0d000628801808020b1004b6880540800f310156a0804c080072700577880aa56002400540830abd00068c80160421e000122e9b3c01fa2ea25800ca080325900a2e4806e100568000410000250ab870801e3ef8ec00440844aa1000524842a08002a50954d880200a6ec80004080011929bb3080f00801d890092d0807206978c00501aa38c00048200bc003e0801a6b04cbb880420805bfd00ea748040023bd4000607f008004a07f894005a063a7001860805bc9002c44807e08004c108d47880ee0805eaf01214480060807027000300800e0805179025ebc8034081036d00092480c608004930edf90802a08000c108004270164050044115b64003c66631c0016080089f008610809608005cb0ca74c80a2080001d499500805a,
  0x117880010603117c0026083dcb5000398803c3f52f0001808012df039380801c080909500181881040802f1105c9c0803008033fd032e608028080018d1a88308012080103d002b2c812c097120b00000c80a4080191501b02c8264080005308000c10d921d00e402cda400d802359c00280320c4002a08000e92361a881c408001991b6c20813e1a41f4000408002090145d480300aaf1e100000c802a310bd800b0080f107001fb881d408008db0098608082064bb4001408196f3001304806403e7840018058c7400300800b2d141c0c803001c8fc008408003012c4ad4821008089110008dc802c0801b2f0c2594800c0804d0503d5dc8046080001d08006070a3c69009e4ec1fc0016084e209000090800608054b300549c80305c256c003807fcf4004608127070002888152081338100188c812a01a4f000020802db304a2c4801642d0e000740800dc900af2880de071be401b64585d00054,
  0x892ee700006c80060804be9002850800808008a5005060803c0801ea102bad8800603281c00100a33a400140d1a4c000a0808995002d00816a080025f0a5afc800c19bb2c0018080154900194c801603f4080098080042509098883fa0ec5a400840808df7001494801a080067905db98800c08199cf000140805e0813f5500153c80b0080008308000e319498500cc066494001216b538004601a0ac004250fb98001808030d701324880025635e40082080099b094c20806e3f04b4017aa6255000520544bc00e0080132d00e23480461dbda000e00800557005660804e08000a301fa2c80040807d450118bc81f4306bd4019e0800a491523388004080134f146f10801e3b0ba4006208133bb003110801c9b47980096262a1c008c080016f016654800c27b92401ea08003290fa668803e08a90550000ac800a08004e138965881700803d190031d880346918900008,
  0x8000d308005b30298f900320f3f94001c9f342c001472b3d40012080091d003c408004043a88005008002810bea188030080043f0656f8800c843e2000420a54e4005228e58800480887379000048800c08027730317d08008080094d1d6cc080f6029204000402ad4400320b9bd8006408005c900fc60826c0232b8000a081abff0000e480120800d7911c1f08008080283107ac00800c2e65f8007808001f327896880ac080d8250022208074080025701e3c8804208004cd76939c81e61a3998037c0809fc700027080060807685003a8c80480c948c002a3ee080001a0c80d4001e0801e951183f08028080018500a740801408004490227a8802808007130a98d8801e257f040078198fb4002c1b5b9c002e080006108001d3038ef9001e0802d3b0206948096080002b1bd800801e34e12c000c08080ff0013ec802608003b92efa20804cadf6b8031e080027789f4248048,
  0x804e5f009d2c8018080e6ad000aa4805a1dcf10006c456f780036080042d008f1c804a080385300fc38810002f568009c02e4a0000e0801c3300f934801c080edd9002d6c8024080f1af0008dc803e0805d670015b880d002a228014c515b3003902df4300012ac637c002a04d408001c02ae400066c2e0a401200800d8d2fa5948188080146b001a1480a8103f4c007008019a300153c805c080a3f1009d54807801d04400be080161307317080360813c1500068480740c71a87000004801203a918001608002a12c880c8018080060d213abc803c08030a903b73c8002569000007819a9b000c007cd90006c048c88000409217ff0000308012082085d000e648024080024101b7148054030e4c006208024af00507882b60336cc00cc08044510006b484561f06c80006547b84008c0817a8f00099480a6082c9fb000348802608001b797dd148022,
  0x2a15cc000608087c700022880ce08c297d00007c803c080aec50014548004080fe2f00101482dc0800133018f2480b40a5d5c0032080d04f001e28805840d29800060874bc00320c7d7800d602c21400a426c73402a40800fad307af4816e11a720004e0d614c00ce080007f16bf08808e0bf16c002c481e2c0006081b9370000c8800c0806113004b70801e14414c000a1b5dc00078080055d004f50802002af5000c408040db001068800e05ebd40036c83a8000600809f05000340809c182108009a08124450037448080336c7c008a0801d7d0922c082e608034bb00d4c4808a080d20d0018608242080257303d99480f008044ad00185c8028080022301842c800608016b50ed42080140801aad026ab8807e0800779a2e414815608004cf0070f080346d34e8001408007c319c34081eacbdffc0090d11a2c002a08001d3027ee8800e03f7f40004,
  0x8006df25aad080642a271800440800e3b0021a080240801511002bb880060815997000104807202891800100802159002aa8813406ea20001e06218c002a16d2300126a2b864008a4b709001421357bc002608038470008e082222c780c00d204cd680444080085fb3227080840623080028080b4b50001f8801208009e3001734802a0800293080047f00bca10048080033700783080062bf32c007208001b10f49e0800608004cd010fa4802a080281f050e80806608003b306bf7c80b008000d308000e5021d55001c080125f1e3e4c801a0801e4d1059f8801cd30410009808000a71748808072155704004206d8980118080159132dfa8801e0803055000f6c807e080026b6fcb10810e08006790b034c80f82f225c0156083bb490000c881da085bcc30000348006080132706ec08801e24b51c00c60800db70027d0801065be30004208004091fc674800e0801b2504a9b0802e08016d90e031c8048,
  0x805b190007bc81260801bef032940835a080077300aa04819a08009f5856478801c0800dd50023a0823a0273e400320800a211947b8810e0bd3440022080787900181880240800115020760805c080147500852880520802065005ebc80ae0807159001c6880021e3d7c001e2ef018000c0800dc92b87f0801e088dacf00003480240800da300f554802a0f9b78001263281c000608188c30000f8801cd1c9700002081549300045480060800e7d0017c08096080933d0010f4803a080391d001aa0804a0800a93007d6c804e08026f5017ed080c608011630178fc81ea08046d5000630800e118354051a441840001a15b7940036080055d00a2a08048084d0ef00005080b80fbca0000808010b1001570800a0a5c9c003008007450035ac802008021f5000a0c800a0800b47007ae88026be95ec002836a9d4005a0810f3f002d78800e08027c5092ca480780e0da4004203f908001c1507b00020,
  0x1047c401b6346fc00004080001d08001e707d779000e228e24005a175eb8004c899d30000610a61c002631e5080004081ffc1000ab0806e0809acf0016fc802ea8d03800cc54a020003e080035b00ac6480280800d810018cc8006080047f0ed0a88086080166f157724800a08002230d8ee88018032dd800ce0884c2b000094801c080045507f9d48012030c000002080ef4d0031cc8058165bac000c080236b04203c801408049b50017ec803c022714008208000ef0477308066080279d0159fc83c80922b401687e43e401c20660e00192080b6e3004c3c8010a3212c006e080006d0a1540801e0aa08c00040ae5ac004a0803637038218802a7259d4003456a0840006260220000208a240700008c80b80200f400420801499015018800c12b610001e08262930008f4803ecd33e80024789fb0003a087beef0000fc8048,
  0x804e350025bc802c09922c00d612102003980dd410004605b6d400fc35028c012e054730012a04c98c006608077b3003ab081742a0d980008080b9cb002b788024080004304f0d0800a080a0bd006984805c842894002a080070900281080428374640072081095b000aa8803a080591b027dbc801803e1e4003671ddc8009808001076d6bb880220802ddf00c2dc800e026ca8001e1587ac000608344001c837ded002aa08033410073d48242171ad8001e0652fc003001aa4400669e01b000a2080305900256480ee0800d1f004bf080080802987083ec0804c142cf8005608011c30037dc805208004eb0075d8804808000710280688054080df1f001b6080740b9728001e080954b001a3c8010080f769003264804e100ec000480807beb009ab080080807bb3002d20801094ef00003c080102b13327880c608003350044dc8668,
  0x56eae0005a6d8e840046080109300486080320800f59007244803408bfec00260800239072b488016080058f0194c4801208023f90044888072080015b010254800808225d90011e480221f32c000140e0318001874f8e8006037ca180004197ca0000c45ca68001408009eb01dba08016084a99b000444801a0813301003400803c0e90c8008208000b308002c502cf1d005c0800a67003ee4803c7e41a40016080008b08000a30b2ed900440801f4b0bffe08058080006b08000e3593eb1009808001cd1e1540812a05388c011a06817800b48b65f001c41aca88037c085590002c3e039800340c963000200802f83006050802410cbe8002e080114703e34c808008000c508000df03c195001e0800923005f90804c080618b0002e8801a05420c000a0805197002550800e084b6c000449c7f4005608082b500ae40801e01d51c001008000e50d0fa4802c0ba2c0b0000048034,
  0x1c098002608e70c005e0800d810644a080061d5fd4001a0804c73002060801c0805c33000498807a19fccc00dc08044ab01941c8060080094d001b6c808c08010e742c0ac80be0835dc500007881ee16c0e400e2080650b00412880080807bc7000c288048080002b272608803a13acc400360e9aa8005a031b8401160802aeb02e10880160817a1d00015c810a08014cb115d9881ea080175d05efa481580cd42c010e1397d800124bba2c00040800301080035b02b95d00500805da901555c805a080f2ed00015880be080006b02b7f4800e085134f000070802a08578c001208011a705d5c8800a08006070029ac80560a0b67500000880405d37c80054027810001208bc2c00c008036ad00d92c8062080b98d0004888018080024b007b68801c08155b10000c080600cf90006f034b5a001ac35948800a01b9228000801de48003c0801d7106d600801822a7500018,
  0x80027710a9a08062080c775000214807e080154113a9e080063cb89c000a049980008c080078d0577d8803c0800139032d70800cbfd4a8006003e03800ea85808c0460d8abb400d4080a91b001f9c80c442ab6c013498d664002a08008690195c880643c7350006608a8ca30000cc804e08003e5080040701105900140800503b6a1c0804e02cdd4000a085b39d000030801808584b10001208014074a58004c6a6860000e29c30c0030960a64005a080033d413890804008ae6cb000030809e5cfd94003a0800e8f0012c0806e08004490047a4809aa896f001280365600040b50ce000300800c3111460080480800af11652d080da08001e7048ee480060800191080029301cc7100840b70e8018408012370728a0809216801c025808032cb00065c829a0800025080020b2bd6a9003068bd380064080002b0c38d08002067bc4003abd15180032080038b04a00c8016,
  0x9ba7ec0066081ae0001a019dfc005e396690013e0801871047a84801a0811b31001100800c082410f00039880b80801d870017b880b067c6b8011808f1d8000e0810f330012c4815406cfb402e40b57cc004c08025cd023424805a17007000300800b2301ffb080060f2dcc0026088572700009880fc852c200030085c321000100801208023f901933480480800ab501a26c80b4084ff9f00004c810e080302303c0e880d004ea98006201f87c00100802d49096c9c808a123570006e19b29c002e08004cf0800557002ec90092081604b00091c802e08004d5006018801e0804bbf0238d4801408001fd009ca4801208420d70003108178335d000384080055d024828822208020ef12a94480cc0801c810a8c9c8014082d95300089c8004080fc410001448020978254007208000b30800233032c49000608015492a736c802808365d700030c806608009591ba86080c0080010f23a2a0803c0800be191d3588024,
  0x150d5000b00800035080015d05de3100c087f7f0001c08000c702f5f8802609136c0022725b98006608002f502085c80260a2b7f1000010800c082be8005408002830293508006638344000ac1cbf000da087e49300010c81aa0be80803e4081bb09001b40806420971801a001ae2800be081782100012c8068d7be4400180800b89006eec8022097d51b000018804808005f300baa8801808014b70139f88038021d880004137c4000320800647009b6c8018088de4002e0800f290028b0801e08054a9004c8c801e034668004201ad84008c08019ab016d6c80a8080084102c4a4802808000c75c453480d4100006790fc1484c2080be210005b0800c8bd10801c608000a70178ec806e080016f984490802e080008b21747c8006022998000209846cf00001c801c0800371c71604807a0b4ce8003a080940100021c803e08002a10416d8806408001190f47a08042084da2300009c8018,
  0x20604004208093ef0025f8802608004fd6eb534801e080023903920080100308a001041b9038000a08015671cfac48006080032b01c90880500802bcd00075880120b89033000004805208000677f1f70802c0a6170f00000880460800251021024800805f3cc003c01aaac00a608016b500e1a882cc0b6e000010080042d0d3fe0805c544fa8001c0800a2119aaf083c2165ee401d801d16c00180801efd01026c80aa08009c70031a8801804fe08006c0802a890009b0804e080348b0380fc800a08090df006a808018020370003e0e8754001e34b6e8000408023a704fb30800c08a537100007880180d264800bc08050350003b0802409ed8800100300780050080b4bf00591880227e798c00aa094b2d7000010803472166801b008015cd001f38807e51053401c206de1801080c3b58022e0801c7304052480c60591900002050a14005e,
  0x8021d7029a308030080224f001a108080080db310025d080763ede6401da2d8eb0053c08024cb0025b880a64ccbcc0002091f2af000028800a1c230c0012338e50003608021e90007ec801403175c00168f39700050080006d043c90800608552d90000dc800a08003d7892dd080320803d37005794801ebc363000480801a350025a080ee0803b590004ec802608008f90325e8800658f48c003c0710ec00126a03f001840801b8302a648800e08002390ad84c80240801613038a2c8076121f9800fc0800853043f80835471aca8000c0a1ac004ca131d34001e08136850016d0801c0803c4f0012d8802c502ea0000c0794480024b6f800000a56d7a400080803cd10048ac802ec3ee800044080023b08002830226e9000c08806000580808eeb007a10806008075fb0051f0802408017cb11545880861cbf14002a0809caf00f1b8803635e5dc0028,
  0x80033d080f28829c71cfb0002e080615500cf2480240803cdf00138c80d20a4fe8005608007c3239d448058080143300171c80e66a7a4000047bc978001a0811eed00031480100e10cc0012080122916f1408038028df0017215aa94016e081542b00141080185639a001da08042970011f480560ba28000721ef964000c08038410139cc8072021b20001e089a8a10000348096085b9f30000388036069b8c000c6cc86c00186093a4005e04ed98003cd73df000440476a8000c0e4a30013e080df2b0003ac819c24cce4010208663cb0000788170080417b04c85880d60818ded0001ec80020792f8008808000ad017e0880361c827c013a08159c1000f588084589df0000c1ebaf8003c080035f0896e0802802d210001205f58c013408049970051dc80f0029344000a4b3510000eb873440052,
  0x8005fb0165cc802c263bac00520800f17008da880301370e80012304a9400bc3e78cc010e62e840037c023b680014080c7bd000320801c08000ef1c50a88036081e60b001074800801fd74005808000e9080014b0e016d0018995c4c002a0800119032c8880326be5c401202391a400942197ec008601d7a0001008002a11e2940807a02949402ec0285b400a215d950009c0800191080021d038269004808001cf080022d0246a90008c0bfc80022024e04000808044db0021d48018082736b0005e481080815f23000bbc802a086d5c700005080160803b030007148038086a4cb0001ac84a808001b71cf944803608000830fe4d8809008028ed03c228801a7e365c000a020610002c0800a85318b1880280800c0b00628880a4427cc0001267672c001608058a90169b0800608011d704fb24801e80e488000e4738540006080022d008300801e032f24002e,
  0x805261038a4084a40800bb90021f8801005ab2800686fee18000a033d44005a08155e30006c0800c01b738003220434c001e1d4fe80082080005308000c5354e0500801521640234080bf87001514808233c0d8003c080975d0007208024530c5800020800083080013d38da4d002a01aa80000610ee840084081f7db0000dc802a08007eb05cb78801008058ab00b808803c7d5080019e5b97f4003008259cd00047480a4960f9400285ceecc00720800115044478802aa9ddb4015e02f468019001c81800a80b6a48000e155fb4008a080258d006748801c08002a5027480801e02a2f4007e20afd8009206b29c013e45eaf800369c58940066209930001e05320c002823654400181bc03c000e08096d300a28880280802db3000c18801208144910000b480c008002f502fb14827808006d30064848130,
  0x50e5000060800fb523bcd4800c42981c003e0800e170035308088080001d08000c1bf6d0100080800337007a508042066bbc002808009fd004b2480c6080534500039080fc0733f800604f60c800de0800cb30032c480303333e40462080074b02b9c880fc0802513000900808a2cdc84014a0535680048080007f1cf068806c0813a3f002c70803e15b32c003a080625100030080d40806e9f004f288024b211500030360370009608014a1002084800c0858cd300008c80300885bb90000a4800608001f70e8100800608000430800059127ec500543299b400a008b1c6d00006c8008091094001e080038f014cc0800608026cb003c5c806408d51c000e4d8490000c08005570ecb18802403665000121005d400460801ff3004d408002887f84000c08d915900005c80ac0624b400260800a93085d00806c212938003c0815a210009b08004a43808004208001f7133d648032,
  0x8034910054d4801808001b7039ca48024d8382c00600d75c400be08001a303b7d8804408013c3003fb08334044028000608061c90032ac8006084750004ad166fc000c0801e8f02851480640800e7501188c800c09f176b00000c8002937540000a0a57ec300000c806c0815c310001ec803807856c0034080009719323c80e00b73fb50000048046c6ad7000c6082e3c001a0803a5b005fb0802e0817131001c2c8014038d14002811ee6c005a028338003203421c002408063c501302480180801e2f00a42c816c0800c6d00897c805408003ad091a04800cb65af4003022d3f4001404554402880f82dc00ca0800be9002b3880441dd440052008001610800427035d01001a159acc002208b39f3000018803001b648000e01c22c0018361fac006607b9d00094a1d2880006080049300552c8026080df85003050806c2004b80004,
  0x1c7c48001c082ce970000f0800c0f42a8008a08066eb010d4c801409ed7c003a0800b5d0cd5a8802408030fb0070e080260816f390012a480ee94c75800623089d4001809ee04005a034390017e0a7934004a042dc00004089372b0000d8801208003131048d4801e080021d49edc880080801c4f0046d88034080388f0010e080125da04400c00805437035e4480e6080042d00f23080fa02e82400e408113590008dc830801e9d4006aa0a730022e080172700219c805c080151102e6e4802211cd1800060802a6d0013ec801e080040703f1b08008081068d0009a0805a0c1a7270000048054083f86f0001c480a207e700002228f7ac00ae15db600002083e9c00420804fd90384c8805a08034bb013394800c020aec01240801ef706027c8006080006b08000b5225769002c0800ffd05d6a08006031d44000408103cd002b1480fe083b7530000b080e221de6c02c0,
  0x6d36c000404a49c00300801d9503ed248078081875700077480c8081f415000134805aca63300016041f94007e05b42800a42fae800118081e1430006308164082f0ff0003e880c0053b58029a080ea5f002ccc82aa78f78000b60dd1a40016080034730feb88014082d48b000440801008005fb03d4a0801e0802c8101a16c804e95326800680ae9c8000a0a3e84009e08e8dad000028801803be88001c080015d05bbc0801e0802807004a04800208026350047008058703830006c0828a470008e8805c080d6e10001c0800a09826a7000024807a5312f8002e092503f00003c80c008037f300057c8014080620901988c8012080d195002f308048080008b06af0081ba123cb400ec0802eb101264c83a2080035509f0b081f20800edb00187c8066161d4000480289d0001c0804111004308808a08177890000fc809608000e501ec488048c45018000e031c4c0012,
  0x406f0000408401990000a8806008026c9000ac88270080e1bf00691880cc453810000e0826c0b00040c80480802b8d01d50c84d8080008b08000f14f2f2500ba0a19a0003616e45c0068080025110235c801e080b2ff0041988078080229d05943880a601effc003298bc4800180800925028da8802a99f7dc000c080010d1ed6cc802a0802f110190188018333518000409c06000060a443c0020080401b024d24801e0ac148001c882f60003c359b6800560b3e24001e9b278000421495c4004674c250016a0fb83c01920210280118080392f00091881040479c002680800a13001d108108080022308003ad008ee100541ae7b8005402421000480806d9301cc80800e080be5b0001fc8024088a0dd00010c802808000c10f282c800e080035b00f770804c0ea108007201b00c002c9e17fc004e080001108000a76764c1003c0800f173ec948801e,
  0x80f2ff000134802e075ed00048104a0000505c8460042676319c015c52626402dc034e94001208002d702c380800a3e574c008003b104004c08eb9c00300d69bc00440800265a944bc80360803dc1001a80806a104154003c088017d00003c8026477a18000c2fd9b0001e0802db502e5f48034080688700153c80480b11bc001e821b20003008000710fba008060082d4000840800359007d28804a0802f4d001bc480880800f29003f8482f03c3acc0406080b0fb0002e881b80aee18009c5f0c000046080188500e01c8018179d9c00620345800022b9facc0012080dd0f003dc880841071f0003808105cd000820804e01dec4003608016af1c1cc8802408095f90003d0801008000596a14f0800604e624009604ee58002c08029c3026ba0809a4dace40018080017f00cbc48020080f4030001c48006,
  0x80015108001a30b727d01b008053230021e480064a84400050080006108000951900a100fc0460a8000a0819a6f0012e4800808000a3080015b01fb4500706af7c4007a088a6e300007080180fb48000480ca5d0002a024c7c000c1ab9fc00420d070000220808a5b000e9480c20800f290012088040139d2800ce080358101ac6c800a0852fe7000288809208089fb0056d48040080356f001cec807a05b8b0010608001af4ee6f480564cb06800be09413bb00000c836c080143b015a1482e204bba0006013d22000420803ebf003edc801408000970476748060080253d000a64805408016ed000a9c80302b15fc005229c118000601babc00200806d31007b7c803a04be880032327f44000a0809bb700087080de0807f1900036c80021d7c500012080e4d3002834808408000f1082e0480360800c41099008802e08013bb24341480500800313004ff4801808019cf02863c80240804b4900edd4806c,
  0x8006cd0267b8801008070ed000918807808000df02989880060805e2b00300c80304d03c400020800239080033b008409000408003d7025ec0800808008a50047308042119164004c080061102121c800608001c90147a88020068488000a096bf3100000c802a81e6a0003014aa80002604fbdc000a08004b10800683006ae10018048f90003c3a87c8021801eb1801b60808ab301391c84ec0803e8100e7dc809a1d9fd0001e0d563c000c02343c0006080ebdf002490802a08001c906c39c80420edf4800d209c319500000c80241a6afc002682ac6000761da81c00204d978c000a080dc9f000660806e0e3a4c003008002a510142c802a60547000580832683000960802c086b94d000068801210d53400420305600028080541902aed0802c740ea80136080b11d0064bc8014083260f0003f4814808003f117361c80360803623058a58845c071bb000a2,
  0x3b4ffc00024764b000644ab2d8000208d4abf00002c80120808fd500472080305f03c00004cbcbc8009e0953b4004e467c600022026b8c004a080539500065880820c665400061a27e8000803065800520801c7301b204802cc4822400161a0f4000680245b000400800293015b7080f20800a9700260c808e02a870015608059ed0049ec806209cd0003a20800a6300383c80accb1aa402360802f450050c880ae08002ef4c3d3c804ea08a00004c0800c1100ed1880184eded80060080b269000768802a08037a9035214803c0805551001c5c801208002ab0e7ca880067d967c0006080035b0d20f0800e0801f7509da9c801808029e9002f5c806440ce0c00de0800b5d073aa0800e08efe9f00001c818010157c016208021b51091c084603cf600001e107fdc000c080f0e300296480680414040082080244101ee5880c8,
  0x1f070004c08006cd00caf8816a136114015608000ef013c78802e3f96fc002a08013870046f8803cd77bd00002080235300229480120366b800460800d3f007cbc800c08032f90023c4803cc612fc0030091d9401fa4221f8019c0801e6d0592e0805408215800780d4ec801700801459001058816e1457a40006080044f08f4408040080401b016740802408082df003618801e080413f026fc48026080bdb3005270803002495001ec08189d7000128800a080011b0ef244801a080122301255080100bceb00072080120d02b26c802c72f184001008001a5080058f01b385002408042d300f51c80bc0a01b4000608095b100d028800c0806c050082f0800401f8a8003008010c9002538802a1e8754003208000890c19f0801801c9c000e808005d50ece508102051b64002c08227c01b404a96403f20c68a80118080205f07513881f4307f30008e,
  0x4e40a400720824de100111082de0f8b94004e067d680066080082702e36480300e9264004e0801f1b04d090800608110bd000f948046028008003c080003b139080804208011fb03762c80f2171c8800b256daec00e4034af4006808003f539c974810e02ce0001b435d7f80162034df4002608000a302b7c8800408798070001808044020408000a08a942300006c839e03d3e8000608b0b4f00002c801c08001b132ba6480381d8cf4000c0801ba700319c805e0807735000de080240801ec1019de8806208010af002b6480360800851006a5880520802eeb00cda480540800a7f030e04826c16b224020a08005cb22d3f08004080083f001ae88006046f8c000877e6ac002808000ad080010d096c85001a08003cb08006df006869008208000a701fb9c808c08448400060814c59002260803644581c006a021de0003c08000c508cd48802a1968e4008a0d54800068,
  0x47e7c0082080002f0800139077281011448451800a80873bf50000d8807208062d501757480560421b800c45f8d7000320800f5b0d7b1c802e080188f1b3e1080300dc89000b606000400780682f400dc20342404046c469c000a05a420000c080619d001068802602000c002203a3f8000202716c004005f634002c042704005ac26318006c1cfed00052083b1fd0000fc80ba0941823000018814c080de5b00046080ac0802fab00e0e880c64b1194012e07682000120804bf1000adc80368a38500060080006597bfd0801c01c2d80054374610000c0842d850004f8847c08091ed0022a0801208025d900b20c80120fdbb8002e06eafc0030080046300b67c80241d5d4c00180e4e6400145bb17c002a080281b0011d8811e085b9c000c01a8a4007a08002d7007a60803a082b69f00063c800c,
  0x186cc0009c08009ef0093d88048217a28001e07f29c00261ae63000240c1e2800c408043c7004ce0808612347c004208005fb3b123080220bb974004462f48c0076080280704f6c8801208700c003608008cba49358800c0800161201d508068080008331cba0816282d74401d4083a7c013614cd780144040680001208020c3006abc81dc0808e7f000af4800c35f084002802f88c0012128c2800a208001a508001c1009205004408038ff00796c816e08005d10248f0801e081eeef00181c811242c7b000680805c0500694080160803ba50015e4801e0629880032155b240046080092f002b688036080652f008154800628d2b0021008001eb00b7908066080019908005db00f48d004a0801f970d3730804808552000960800ddb0b98ac800c08017d500196c804804eea400b808009715f1f24803808037010387c4807c64e8dc003e0801633268c4881da,
  0x18e234000a0808ddf000f30806e0ab4cc00300807f4b0001cc804e0270e800060c7d5990000048004080a597004c74808c0bfac4011e0291f0005408016d3244f988054080079d18afe080120802ea30022ec808402c214002408004eb08006df0044c50048080023303b04c803e080741b00dea080780800b89055b508030121f10001e050884009601e2f80018756d88007605d1d403960801ac9047220822411054800041000043bfa33080801a8d30008a0886e2d00004c8036082033b0014b080d0101fd000140803bff000b18802209a3c2f00000c803008024f70046ec8026284b28002808000c10195788104080518f003340803008002f907ee208060080154321c86080220871ebb00006c80240d3a1c00727dbb90006805ff6002c8019ef00060080085f394b30846201cdc4006203c7580012080028107b36480d80801279006e54803008032c9002ffc800a,
  0x819afb00034c8042080370301b50880400bd738000608076690017348086080614b000c4080fa080055700912c80060831b8b0003c080683dba90007e08018a7002fbc8154080b39b002904802c03b7340010080207700099c80c01dde4c001a1873a0001e080037300f404861c088584d000114802001f624002e82f050006e080d92500472c8016d6a928004294e2f4000c08027170878ac812c0835a730000b480ae09bcedb00001880126a98cc00061b7548003244c14c00a01ddd2c000e15aa38007e1699f4006402d18c0072083aeb90004e0801e129c3c003814020c00ae0ab1b8017408058b5000350806002ef9000b40ad908001816e718003c08024cb0183a080a8080489b002a70801e029efc00c40a0b32b00000c83d40803cf7007a14808e0424c800182aff48015c0800209007fe0805608016eb01f0ac8018,
  0x136504004c080fb3f003bdc8024024ce4006001c6ec000e080850d0005c0802e10000351a2c8c8044080011b08001a5197fcd0016082313d0000f08080080c1cd00077080281e3960000e08136b1000494800cb161f40046084ae00018166770000c08009ad00b838800e0803e1d03e11480361ec430005e75bd24000c08089950004bc801e0809fe5000840807e256c8c001e08004ff11cda88030080100300fd38805a080c7d500240c80680f036400ee0800d790788e880a408003ad0042808058080310001e080092300e3048030080b0ed006e648090080280d00e0dc80ec25ea7c001c08030df00824482720dc5e000a01b4aa0030621fef4013208a42d900003080384d0800000a159744003eb7c170001c0a49e8004e43eda4003e0800829403ee0802a1262b4000c478b34000a08008f90167a0800eac51e40082166c800092,
  0x800161253a64801408000a701df74807c034e0c00f0080470500273c8038080003d08001990bb9f501a20800713002fb88048080078d22e7c8802008003fd348608804e82666c00762589c000180e7ab00012bb6b9c00020355a800de0809c670004f480460800ac10086a0800e4b451c03840827e510009bc804208b98802b6080002b1d2e54c098081b82f000dfc805208000490800259046ea94050444808000a0ea4740014269bf4001e105ca000582656b000a208003a908006470044dd000c031314005a080016f0262e0802408000fb177078800208059e3003484803a0806d5d01cb60803001f5c0001a0800bb702d47c802832664c001a080038b08469880c62c1fc40054080247900095c801e04bd7800160949bcf00000c8126080af9f006f608060080bab50026a080900801f7b14a6c0802c08276610005f880424234cc016006dd1c033e985288007208010512bb02c84a4,
  0x816589000a8c800e08029e90492d081320374ec01fc023de4002c08003a108004bd00a31d00fc0c3b3df00000481ae2369b8026a01c86c00660badc8001408007451165408088080c461000870801269aa7c00540202a40024bdf7d4007202f3b800c89dd4280016080e71700020480680869cf70000f480181f5ddc000a770bf8003c100007f26bd1080440800fb301ea28821c29e19001cc0801e4906277880320de4cc0084080102113d85480c01731d4046e080692f0002f0809a08007ed007764801208000c7175f9880080850b80046ac60a4002414f9dc001e0803bc3051948801849c42800960802531010d34800c2bf3a400143be08400043e03ac00060801f970025f8800e0acbdc0004125fc4001405741c008208006ad0034388020080008901f5b8803008000a308002b3016bb900340800f43271b90809e5d7dec0124,
  0x18fae4001605b4a0006c0852dd50000a8803c1addb000e0084545d0000d082380800565005fa0805c08014330347a8802414bca0000c084fd510003988076025dc400c00803fd30004ec80261a2db0002e08006ad0097ec8006021a98004ac531640030907afc0060c0b9a4007c09cb7c005a0837d6900004880b003c5a800d805d06804b0080005902d05880462c8d4c009005a0e4003206c7a800400804ce1041508802a6fed9c001208012970c73b0802654d24c00040801e0100c2648078080085300374481282a96bc003c06d39400300663a4000c080016706b4a480640803067005fdc800c08048a100d44c800608020290013e0803c08002650800329008ce90048199d5800300800c070544688084080010760d83080cc08003fd1f3758800617774400681427cc0012656228002406e39000040379c8004e,
  0x8000c70201fc80a80cd1dc0032080062f08006bb0049f1012608053230094dc80c605c878001e5198840016b0ea10004e086736100003c801803b9940038082e87f000b2c842601ef0801f608011814dbe3c8038b9b7d4005208004430034c88020a9c11800044f00e0008457cc18006c083a95b00024080142d61180024080959b003df0803601d314003401a25c001e031740003c87f0780054080055101296082c008001d30c6aa0806a080094904c9a480445c843c0046080357b001e488026025c24002842534c00620b68d1100000880100bce98000608016d30841d480020800b99565bc88006aac5dc0070080017b04077c801455f0b4004eb92cb8000614cfd400c409135c00026fa82003d00c30c002a80800d8b6b40d0802217d1740024080006b0a104c8006359b080080080f305000cb88006,
  0x802e790073f880960a3bb0500000c806e080112702de30823a08067450064f4811a08376030004b8819e67939c004032874c001e0326700032080120d009ba4811e083bf87000090807a080314b04a95c810808a715b00001c8028157164001e08000bf08001a5027b410006080669b00288c8066080094d011718802608097b70046dc800a080152506a9c880a20801d4b02dc3c8056163bc80054080468d00985082ce047874011a0f8d60001a0809469004ffc802808000fb60b94c80060800bb9005850804e6ca4dc023a08032cb004800800808009a30136f0801c080060d106638802c080011b0132a0802a02df7c00ae080aa35000b50811e080478300557480ea080006108000e30f8e210054080147502a348801a094fe4000c0c71b4006c03a7cc00522d86100008083f2f300016080544ecef8003a0802c930866dc8062680cc0001802045000300fe510006c0809f430013a88132080fc730002ec8088,
  0x800335059c10828805fc40003e08002330533848010080090574b134801e0800f3101b288800e0806ebd010a44801c03156c0006088db800249fedc0008634633c00700801e2b11d92480260805b97003e48809c0a6cce1000010805857f060006008001cf00afe0806808001e75224908228144d4001780830e270000f0803cc24c7800686e7728004c080004f04029080325a1b9400161171200038046e700252118b14014a0803f5905ed78815a080314500723c8018080013302369480440883111000154819208018eb000ce8804202eed40010c92ff40012080010f00d1a08024023958002008480a7000118801c066de0000e3ebf24002832e47c00300800151080033501f02d0054080031d18756c803648cb400020080100f001400801608001fd01620c805a0800ffb00eca08116d03c34001e094ed390000288142080534b02b46480ec0809d2d0071148022,
  0x4249c002a3722d80066080dd35006124801c8ea184000ea925380144d3efd001ae0800a1f02661c801808008db005214802aa796100150510f90002a080cf9b0085a481b608000c508000c778447100c0080015d0355b081a620269400460802eb700d2a880506c350800220805a6701d67c800e7bb608001e0871df7000044803a9a05d800e00800b2900de38804e8f97bc00706272f40128080d2fb00017c807008018b909db6c8044080dd0f00350c812a080008b110400807e08000a70b4894802c084d2810000ac802e0800175041250802c5330a800ae865e04010c084e1e50000b480a208000890285c080120802047019b548002080458f001d08810e1487fc02d00825bc02da080080f003a088002334a84001c080036d0074c48024081470700024c802a080ceb7000690800208036050412548012080642b000d4880180a47189000008806408e854700003080b4027c48003c,
  0x80283d00707c806008005b3002d648018bdefec000a08211090005d0834e7d2ddc025a0803899049d8080ee080094954179481381bdac400a2080249b00969080125a7e9c0006080017f13cbc08060080a27900090080264af62c001203ef300048082e8c10002008024019948000a080036d03264c802a0800a930b6a30806608016bd03d6148080082f1f100006480720800c612ba9e0814411a638010891ac180246080fd7b001c648544019d94002401af94001e0376b0005a0800bb91b0b7c800c08035ef022a4c80080800a63165f048034080139d09351c8066081684d0004e080480489f00006518a2400087ec2d40010080021d11b8fc80120809bdd0053d08038c69100001808a423700007080480814155000a40803c08388ed000778804c082d2ed000870802a087037f000174802408002a1006ec48038083b0ff0001e4801808088ed000dc48070080b91d000654802c08005a700db1c8018,
  0x4cf6340006026998004e86a07c00120801b2500f1b8801808059170089c8809a0800185014c34812818c7e400a008bc5c00b0aa9074001608004550953888008301858001808093a7006f98804c08004490486c0802aa87be4004208005db00ce2880904fba9800440652c000040804be5000c1880269188840028080044301209c808c30c37400120800935002620807c4c4418004202fcc40072080187704800080240214f8000c28452000b60811bc7001c9c81480801e9500f5f480f6098878b00001880180800a6109f198807ab7b30c039c10998401ae08001373d3e00803666930c0044080036d0150a4800a08017e106187880320800115059f24817208014b708e17080120a2b93700000c802c03fd3400108c2df4005a0803acd001320801e10b084001a0a2167100001080220800be15104ec800c2d4e84005c0244240084,
  0x800107011370801e080119b00dc2c80060806d2700160880180f34c8004408318890008508006080fd5500235c8006080648d001b2880404beb3800b0036ba8003005e8e801563bb63c003a3de91800d80f9b88014605a70c013c118d34003008000df4a6db480480c7344008ac453000402da0664005408004eb21c7148066080010702fb9880080f6868001e0842b1d0000c4800608000e30800139031551001c2745d800740800e5d042c10805a08af4c001672f51000260ed754007e0808369013738803604295c000c080123700224c802a3ac9d000c650fbf4002a08002a5803e30812004a6f00166080319900072c8042080158f086fa0802408006df2f9838805016d938000a152fac00960800577ac9428814a0807c4900182480840bced40074080040904691c862e080078b002058802a066414006607e168004a,
  0x124e54005a147a800008080091d03a81080421539a4000a521658000608001670a0b5480f02248a400ae070650003c0800883003288809e43edac00460800ac10092d0806005bc50000e0a172c001e3fa028004ea5c134000c57593c00120c49a001fc025638001a0801f670506148346080014b0248b8808a080a4c500030c802a0800d1f00264080140815b15000178826a080a17500085c81660800b2d3f72d88084080602f000c30809e111c3400460800269096fd8808408004fd024720802028bda00030c2ba0000160280bc00120801357003930800e01e8ec00e237eab0002a080235900c984804430bf74000a08000c705ad20805c02517801000800e9b00481883b613025c001608811b50000f0805c0801f0d026ff88042080a0b500067484a808010bb03cbf480b40411cc001408007ed33feb4801289b4500010,
  0xce2bc00002063c7c002a080109d1316d8800c0817035000110801e0814bb700109c8004080047f01293c800e0800d2d001b708010082b6b100009080360291fc007e1601b800740800827002f00802e8b7964004a080014b02de9081d4088ca80204080013704bfe0816c154e4800600374b80032d3b9ec0154080042507e2f4805a242f88000e0808ac700994c807608004d500780082822fc7fc01740a4334000e080048100a56880100823efd000588801a01eadc002802ad8c004a0800a810d654080060805cbd0008d4809008061e101e5fc80b208035e7016a70803e01d29c003068c09c009c0800e6b0180d48052077628017c05b18001900806f9b0005a08120aa0520001e0bb1f40002189f20003004648000c034c100028202689c014208ebb8f00001881520763840030080263b0236548084081e22f00178c801c,
  0x80139d0c8944804608002f9b72a90803e08039a100d27480120800529004bb0800611ac4400822ebfc0000202a4540078080091d00b4dc807c080465d000d4480d808000b317b59c8026472a0800060840cff00007c8060080042503a0348072080510d000458853a3d7f740034080010d67c434801276a50800241c54e0000670e72c001208073df0059d0802663121c00960801ef70020088174080b819000250801008023450a55d0803c0304c8008c080fd190001a08100042a200026613b64009ca7801c000a06e9e8000c8cac3000485836e00020083a0030003a08088100003d080006505c491002020f6300238157f20024e08514f900008c8124083aff300048c80aa08002d708002f500ce49002e0e7ffc002a035a48000c58cb600056086b4350000d4806a08002654c2960822a12d9cc00a68400c001020801693000f84807a0800ad90018088004,
  0x810efb000264802008019cf0dd6e480ae0837c9d000080810e1f603c00be468258001e08d924000e55877000280803e2f000e40802c4ed0e8001c522150003c08007136576d88020064e0801b6329e0c0214080055d6d0a6481d6305d58008e04c65c00304670f4006208004c701349880cc7515e00204080114701a33880fc2d2b6000c008009d90092208012032eb400060800e210070908034080794b00ba18804ac8e15c000a08006470043e08012035904001208247f900034880120800d1f62c61c801808017e1016be4800c0800e9b008bd4800eaa917000100809b1d003330803c08005956cc3a88024034cb006181b06c0012c085bd800720801b3701164c806e08086cf0113f8806c050150006c08153fd0031d8802aa6891c002808018c1002ba48044025db40040080078d08f13c808a0800e872d2118802a02bb0c0134,
  0x8002cf2d10c4800a0bb608012c0800f430013e0804203e964001a029348000a0800bf50028ec80cc0801c8d0eb49481b8090140100002c8006080059f020200815c0816a33000b48812c2b5ef0013e09453401f603ab7800a2080044500e6f4801408021850010b4804e4e5180001c0801f7b006e28811008168c50000f8806a0800e5d01e1d480aa08000a7115c0080161658dc00260800a13001e38804c04d250001808005090060c08068081a5430000b08094af01b8008c080ca07001db0842c87f0580004088b7a700003080120d6a4c001e080042512f930800e08010b1002f148004053dfc001a044ba80036080011500e8fc81fe0373f0016e091a83f00004480c4127e2400900801981017c1c800e69949000340839c61000258800c073cb000d8081bda9001f20813a080f8dd000acc80481586ec002808009430b585481be08009f56a6d50803412e3b80006,
  0x8000b315cc40c01e8b2dac002e080609d005f88801e08062dd0009e4801a03c238001052ae680026052b04009c01f6c40006080086900d228803abbe06c0024176e14002608000ad2da40080100800ed100cba0808408008bd001f68801e0800b7b033e64803008155f30001ec809808000b521ea94807c0805a9d01b02480561d80a801fc0827a7300009080380805aa1001100806a0800101080048102e7350300b2ec6c005a083007700022880563cf6ac001203c2d8003008a07930000c8807c0a4250006208018850037ac81060800a570ffa8080300800e17006060818206504400d2081d8bd0000888048080041b00507880166749940008080002f0800043749c45002a3d89b8008402bc9000827fc0a4040408f9ef300005c804e25e518000a0800dbd002b5c8012a00e9000960990ac900000c800e080031d029828800c1511b0008808000b3080010d11a301016201f40400f8,
  0x80014b26070080020805cc900cb44802a52007800b80800ab50a81c88074080704f012fd0804e080755f003524808a0800ad9002120801e07a6fc001c08001fd08002cf0081cd001a0805afd0005488036080103d179c2c80040800edb00966c803e0801bd7066ae8809408008270047a0802a082ed5d0000e480801d98dc0066a30dc00054043f88005408080ad0022d08012080026b0433b4801204245800100486d80024080050b08b74080c27ed9f4016c08003f102ee9c806e08f6680016080665b0015cc8018ae087c0014019a540024080289f0229fc823a03fbd8001c13ca10000e080275f0044a4800a1585200030080c28f0061808032081de5500017c8040080058f8aa79480500803a1f000964803c080017f08007e10096d50042ba2c00000a2772fc00680299cc0172161508013407b55001cc0801051392d18806c080052f05c760802a037d4c00b603ea2003f0,
  0x3928300034029f28000208005f302e1fc803a0800053080035f104c71003c0802fa5001368807805dc48003c080092bab8550801e1d90c400aa080201b0023c0811e2cda74016ed95588004a0800c5f049ae480188a5b3c003002c9d4000c08089ef0015748006080608500d1e0801602556c0048cd812c0104027034055802a27400780805c050182cc803402913c0006205d580020082cea3000398800a08007db19bedc804a0d3a200072080844f000f4480700206340036052a7000e0096025900001080182fc300020e080048b176dcc803c084b17f0000cc800c06f93c002c080b9cb00b174801c49932c00061b733800b0a0b21800066513dc00820800b8913fb7880b608123df0000c48148093864010e08bbf0016201d82c02a20800259010918803601aca40088085dc400fe0e9e100058,
  0x8031db00a168802207a84400240841a13000564803205601800b80801e130c274880180801edd007338807a0802861000d84805805bcec014678b00800ee08004270461dc801e08017950113408062abdccc0054080ca010006c48010034d64005a08003df0a848080e0080105100c0408090080090501f3a080fa08049b50007ec802a08af480084080c3d1001470801a0822027000df480821e21d801da252a1400f057c6cc00fc0801d71027c8480143d6d0c0030081a639000f7c80c42a978c0014080052702080c801e0800049035848801608000a7048abc80320801db70014c880840805e0700128081ba080004707067480440488440060054c1c0042100004955f340803605e16c00400800943005b14802a080013d39090080c608005d104e864829008058ab00a144829e0801cb7031c98814a3bef140002080406102008080120c304e9000004800a0800de74759f8801808048ef0079988044,
  0x80086900e12080f056750000940800fef039b58808a10e03c000e08111470001a8802403fca00058089330700003082520800b65001d0484620aff3800143327e000040806d730015a880200800f0d03c988800c080007176fdc080a208035770058f480ba08006df01821880280801369012e58800202a28400060805da30005d88070033d38005002ea18018a080077906681c80a843c4dc000808051cb00823c803699f1b8005811dc1800500807b8b002ea8801e0800acf00db04802807761c003e08011ef08e570806c2ba4b8003c08e316d000020801618627c000e353678000408015c500333080200802e030009d080240832a0b0000c8803c22a15000be08000ef026bec800e0800aed003f88804e080c02900061c800c22d3e4002408000b502b2148030088934d0000d480c0080854f0006f481363a5ed0020c67f3e8003008025cf0017088024080009708001bb039431000c,
  0x1f1e2c0018092bec00301860e4000214b7a8003c044c90000608017a501c87c800a08001c9165d50800801fd00007e08000718ccf2c804c046c4400660824709000120800c080d4a5002e98807402c7e0009402728800740801e2f012b90819e06475c0010094495b00000c80080801bd905f0d480782344cc002808006070b301c80300828097000564800802a1e401ec2a763c022e2dcc40031608007bb002a84802a020940002609a834002e2f7108005a08201670003b480180a3f2c00240800a6700ec94801208009051174f8807a0802e2d0028cc800a225b400054081260d0005b8805c6063a001660811a1f00035480840473c4003208000b50a02588030057658007c0814aa90002108032080051103219480846c2aa40010080011b080015d0d7c1d01020800fd10015c0806608095ad0001a480022f0bd0000ca08d28003c,
  0x1e62000d80563f0002831f4a0010a11626400180800b99011b04801206c2d800c4080af5d00021080fc07b048037a0812e05000adc80180859f400041aea940018cf6834007a0856b1b000098802e08022910008348014080d43300088480180800e3500398c801208001cf01c91080700800fa301c95084c234206c0006080015b08001670e71e100200b3060000a13509c002a08038c90006a88014080024b01fb70802401ef9800f013ca78002208c184100002482d008002ab0196d4818c9903840042124ae8000e08181f90002d4801008010210d36a48038080018d03df7c800c08000df1868cc8010c991ec00500807e7900a444802a080146b007fd08046080d8bf00012c806c0890ac015e08233d50002b080065fbbd4009c080061f02164c801e08000ef08001331535b1000c08036610010d8823a080033b03095c82aa080027703ff30812008009590336f0809c459a6801ce,
  0x806857011e748018170bbc0002080090502ef18807c0215a0004a08000a758b02c81381520fc02200abe3401a0080aac500049c80540597ec00280800ef900474c801402f884003a080005946a50880f6028f2c014440380c00aa140840029a080107901e98c801008026d50d2414805408c101300002480380ad21c000403b8a4002015070c000a080006d84db18803208070ab00b7ac80540805803003b848010080236b03d914803cb648c4002c6e8b0400247dd8a4009a8c0d00001e080049d0e9d9c80600800ae703ff848020080529300b69c80a80800b9b00305c8090080206501418c802e08007c901b28884920800059033a2c800201c0f00016080083300449480e0081700b000284800408009fd234ef48008080458f002314801659922001640b06967000008800c04dbc0000408152650000a880c801a228005e0b02ec00c20cdd680024,
  0x1bf358002a027c2c00520801a11001230805a080416b00042c801e0810df500156083da2b880c005a65fcc8007c080001f08000bf098401002a1650540036085fe91000240800e0872540012144100004808023590edd3081980800a930107c081260370540024028c6c00760800ad92910c0801a054824007e083a21d000050801c3955c8000e23cbcc004c0467040024838c8c000e08007c94007c0801006c12000609e4120008a95e704039e8ff590010c080b6090074888014080a5430004308060021d70002e32e194015c0a1fc40074080393d0082e480cc68656c02f80801f0f038754800c0b8e3c001a0800043067fc08004080162510bdf8803cad01c0006008018d10780008008551ed0003c0802ed308dae88066080010f08001990b7a35003a48aae8006096cac8001402ea300078019720000a,
  0xa974d8001e094b0c00140801d5d162c4480100805f5d000c9c80368af8e8007e0b529c00eab685d80230084e731000128800608002e706391c80d60801ae3000ab0801e03288c00060c58f800380801163001748801e89c9d40028577434000e08000b308000c5c1627100462d6744008621a6b8003408001af023af0800c08009ef00e298800c080089b07b5a0800e080a5e9006dac80a0080c8d5004c14807819956c000608d7cdd000048800ec472c4007824d37c003c08000c706a1d4816805260401ba080082902e2c08078024090007208001fd080023306c0e5005a08013ff005ce8808a16a7cc002a03d170006e02e79c00d2080ba170020f081e008032170008b0802208d1a400660800e1d073c80800805e570001002c85000380800d2d008660803c08007f700a7a880544622c000400800049069cc0803266bb3400e20803bf50010c88068,
  0x82e97b000b108018045120000c0801b3b003d68803216141c0012080bc03000d40800a08064f700a29c803808007b51517548450082ca2500081481c8089a4c01da08525800220f1bfc00b4081559300039c8014d035140028080026b008d0c800608031b100cb28800e2e181c009608006d90070a0806a02ebcc00ae1a1570004209ccd5100000c802a08001b109148880320800151080023900afb5003a08008cb025200800201a7d4001c0810b5b00024c800c08005290b65bc80544e597c0038083273b000244803a0800359004c2083089616f000be080011908003fd01a4550038080c325005b54801e0805171015c9880043fb0a0001a0812521001f5480960f3e80035401aae802fa2ce47400360819871000bc880041ec690007409ba680010080014b06a03880065fa03c004e0c0b40000604173c0006128838002007b9b8000681d2f4000a,
  0x800b650200e485d61a3e0001f80806647000fb0801608028bb0017ac801e080e1fd00025880320800301005d5c80340800089666024801a324fc8004c032c10005a08036ad035b8c802c08000351f9d6c8028080d1b100011480660dfdb80078447d98005a0802ee708d5048020322304004e08037f10295b880f40801529231d8080cc027a98000e080023901f81c802e0802e7900183080027ef3740004080080f03ed84802408001b710f824808608000ef00f3d080040fbc58002039b6d80094080003d080006d146521003611affc02d8168ab40082081b9bb000780840808090370077d0801a0801f4b006e2c80060803acd0012b08058080094d00fa8080240b1b880020080012508001610509d9004001f18802ba0ad42c0058080003b3daf04800209069a30000108010a6d670000e08010f310f1d4807e01ca68004008a7b7900004880141e6890002a080346d0048a4804206e6680004,
  0xf4044001208000df05e1a08234080dfb70001f883b6100006b058ec48024080e83d00229c802808042f104563c8008080040906b7948010081dd3d000a2c808a0f8f10003c0bc058003c11f7c000240800e2f00b9b880027363c40034cabd8c00140383bc006a0814ad900027080fe067ed4003a080011917b560804a08008590faaa4804e14ff9001ea0800653002afc80bc076bec004e081e1ed000508806008635a70001488022083018b0001bc80021b2b00001c296e08007a09435190000148246074a0802fe08000a703f024800c68d8dc000e080004909c5f880540828c6900095080c408004cf0051d8800e24b4ec00160804159003de0804a0800d8502086c802408001f708002f9007ae5003008001150800133013fcd0004394b0c002405e11c001a080b3e3001ca0806a0817d2f000294805a08001c101ba08803c45bbe00018827f70009e335aec001007688400d4,
  0x815ae7001488800e08001a508005fb013365001608024dd000d8080ec0fe6c8011208036590020dc80300e5b8400120812a0f002d00800808069710090d080041001e800a808004eb00610880140b47d0003023755001120294cc00f2080286704e6f88018130d68000401bcf000027f4f8c000a08067130021d880c20b95a13000004817208015d702a81084e80800823009080802808004a30684f0804e08020690020f4802a10adc0008c0527a8001e0802c57000d9c806a050988004412ee70000c0848adb0003e880b808c9efb00001880121d7c3c001227bdc0005c080003d10a0a8802a72a94c00d208007bb08a9b0808211d9e400560804465000be080121b0e6c000608064930002f080a6080f067001f2c802a02f5500020080013d029390804608007510092dc80320b402000068a8cfc022e8a75880154084d70d00033080ce02012c0058,
  0x802c23016e84801811490c00181ee5a4004201e13800860ca2bc000608000951aafa0801682eeac003008002a5020e8c801a3eb760001e08028d50010dc806c05630c028c0801a890067a482ea0d1060009008027730d21c080d00801bbf181ce0814a3069e400060800b473a2c00806e268bc4002e12802801260801d53026e7481081cf88400200817185000164801c080150500f78c80020800b2d02d2f0804c1ca8680078081e4f3000078800e0609ac002808053ef0013bc801a08003f10b53888048070598001e080591700fd0481b00c3f5c002408014cb0011bc80dc08006d904590c8032109d980066080887b00135486d821bfbc00040a1e2c003e348cf8005e08003df2045c4801a12ae0800042562c00072080024b0b1dec801a27f95800420800b1b05c06c803408009070441cc801208bdac3000078806668efec0042,
  0x80011b01a5dc80ba7c3e58024c08acd000a209b2840004085deef0000848024070b9c00420810631000168800c20b380002408e32bb0000188002087be1d00008c8030021874001604e8b8000c0801efd0041108008080b52d001b80800a080037327b76c80360800065078c00804410fd78001c0288c0001e0800059a3f764800c5cbf8c0012a7320801084acf5800ba34fbfc002c0801cf9161c2c801c0950dc003c08002f900fc9c801e0803d1b01560080240669a800ea0a1e74006008012d140f854808c0b281c01d80841ff900003c85166a9c500026080041b003cdc809a0807dd500c6f08036a538dc00380ca721500000480300800883094c348024080390100115c8006652f600082,
]

theorem S0 : RSFrame.seg 52065113000000 52065113997026 0x410400000110500114000114100000414410014410104114410000114414014504104504504014510404510404504504010114404100400114510514104500010114500014014110414404504410104510514414114004504404000510504410514514010414514004514404504104114510414514555554114551554515511555515555455555555451555555551554555455555555555455555555555554555555555555555555555515555555455555555555555551555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065112991808 0x0 D0 7538 = true := by decide +kernel

theorem F : RSFrame.finOK 52065113000000 52065114000000 52065113997026 0x410400000110500114000114100000414410014410104114410000114414014504104504504014510404510404504504010114404100400114510514104500010114500014014110414404504410104510514414114004504404000510504410514514010414514004514404504104114510414514555554114551554515511555515555455555555451555555551554555455555555555455555555555554555555555555555555555515555555455555555555555551555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065113 * 1000000 ≤ n → n < 52065114 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065113000000 52065112991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065113 <= b) (hhi : b < 52065114) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065113 52065114 RSData.cov b hb hlo hhi
