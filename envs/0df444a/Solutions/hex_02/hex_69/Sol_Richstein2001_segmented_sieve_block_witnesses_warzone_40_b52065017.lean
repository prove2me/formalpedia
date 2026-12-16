-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065017
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:55.097166+00:00
-- url     : https://prove2.me/submissions/9565763f-cf38-4705-8a8e-138af19da8ff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065017. Every even n in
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
  0x800137080018501dc71002a0800d8102a59480620800907429d88805219dc64000c2424fc003e080023308003e5022d01002808095e90077708096080062b005a6c801263c2a0003e0800755120fdc806c086a77b00003480a81c9f6c00461068f0004808000bf076260801e08027d100095480320800ad926bf008006846f1c004c4accdc016e080001f08005091e2581006c033618075c0830ad30003308024080008308000f10dc12900c2109a9c001e054c380006358474003608002410143f0801c15aba8004808002ab11cf588014336c800010241c200006080c6cb00035480380b8c04002808029830008ac800c1fb384005628ebb0001808003d7027b60803a080195113a7cc803608028ed0225c08056082ef5700008c80120ef770002a080092b00742c805208003350054788020027518001208004810f938c802a0208c0000431e1f8000608002cf01940480266a6ae01634,
  0x800dcd2c39c480480801d69002904801e726f7800360806409002ba480360ccc30003e0befdc003a080986b0057c080ae033da4003e0821ab50001e8804e1e07fc0006080253d00afc0809a08049b501d7fc80780801dc5026d6c80060801aab00c4b083020807195015f4c807c08017d50130bc80320a107750000108030124df0001e0bd13c0028088b38d00003c80a2080004f4e91808002080475d005d74813608001fd4421d0810209aa94000842e8ac003a1e7de8036c0808c53003030801808000a7049080800e081544f0011cc8030042e8c008a081c9d90006b0807e02f794001e0800df3006988801c08044ad003a8080560804705000e5480660cb63800dc0801db700be50806c08007cf02a52880f0080033d009af880ec085f3d1000040801e5226ec004c128694002608002950203608034cb1948002008028f7000658806c080296f03f020812c08003a11eb338855808017f50010788064,
  0x31708000a08072b300045c8030080142f000c5480080800c770089e48012230720007008034a500744080020469fc000c0800b1100929c803a0c591002464cf1f4026c69b61400f0080c81d0099a4801808001fd08002dd013685009c0d96cc00fa0800097040e308132acf56c000c080013308001cd13a9650084081b6a900009c80260656c0001e281f840042b3c600005a083ac430000748070080480701020c8020080586d02e804806c080119b057b848028471e0400e63166b8001c080cabb00030080201bbd400034034548002a063d8c00120824bfb00006080080802665028eb080c008000d3080024b01b5f101ce02d31402940807133002704809404215c003c0abcb40006081bacd0011a08060080427d004b6080ce154ce400a8080118103e02481fe080076104d51880d208125c900122c8016080122b3b7c488036b424b400120200b8000c0800607cf11408036,
  0x843c0002a08001af080065b0149c50002080009708000e57b3099001c080024b00ad70800e08c74c001e5225a8004e08052a500088c813c1108a400060800283080057700d399009c0801357062700800e08030ef000d3c8082084eaa500036080269a6f04011e2b54c800f6aad18c00ae08001b708002ef00ad11004a0847e810002b480160747f0002c0800095c64f78800cbf9e60001c0801c8101dc588014b1608000e8540510001e080bb690050dc80e608006a300d40880a00800685097d88800eb34af40072080258d03db68834e5604ac007e81439000b499725800640dec60008017a620000402ba8800260875c1300008c8030b18ac4007e08159c100013080220802aeb006e34806e02c950040609ca91b00000c80240805e9f020bec802408012cd0033cc800c080017b046ee4804208002815914088054080636d00093080300800f7f0924f0806213fc9c002a0800f9528ecb88018,
  0x70d16c005a080b1070001b0813e05910c003c08018a709b1e4817c081f547000f5c8060080007169452c800c5ced740046080027700e6a080360806737005f7c802c0cba82b0000048028080285d00e2bc82c0b2723401de023eb0013e6c084c000c03465c00bc08005032fbe64800cb5c5ac000c228aac002a10f9c0003c0800e1d04d1388004080086910b240803e080022d080048100a21d003c02c7f400229ab3a800fe081cc4900047c802e08003cb0315f0801802d480001a2684bc00220807d0900046880180800eed003bb8801a0800eb901960c804013f65c043a58193004fe054a640028080067f00737480240803a63001224801408001a504db3c802203d11000320806be10134b4801208003c7af3a9880360800d8b43211c801c08054df002eec80600802a6b018ce480de753258001e0805e21000b04802a3375780020032128004e50eea4002e,
  0x8060f5001aac80603423cc0048080e84b000564805c9f2c74000a4c7640004e03d02c00260807aa50056c8800a0c34a40024080090702a1a48056080078d050050800c08005990068c8807e0827a6d000c5c805e080017f0460808042034944008608010e70082d0805808007eb2bd04080aa0801807021e448142084ac8023c0804e3700c730832808001610895208042080908500023480140801a2d001f24801e0803001001828800c08000e904c9a080284f3cb0003e02ed44020e0800233026058810a451aa4003a081a64b0001b0805c190318002e0801c13057e048002ad10b8001c0439e0003c083a357000078806203c90400228cd4e0001e0801855000984816a0802ec302363080a8080157d018200824c08a09800840dc160022808019930061f0801808000e3080022d03436100040801183000eb8805a035ed400244e0fb4001808257db0002348062ab82b80022,
  0x80011908002dd02b339000608001851b1fd480c60357c0004a4fc48401664bd7a0000c08072070002e88012080327500af8c800c1f1394000624ba0000540c4db8005603e0ec00283da4cc000208002ef080052900e3a900f408000c135b6b0838005d110026e07c6d401320930f00002080727f000e9c801608010b102100080203746c0003608008e100816480520820a4d0000f080780800e8f153240803c08019a916d7a88020083336b00018880d81d2288006a0801271027a4480147fc8d4011e08001752b5de08048080ba07000150801a08cf33b00004c801e08001c90891a080d80a1941b0000108024081410d0001188034080de7d000cc080240803f37005328800ccd6c20005c81ebb8048ad38ce403da08001074056a0803cc06cc8000a081012f0024548036080123100b9b880261940fc00160aa25000420228e4000c038ed40032080a11b003b30800a,
  0x8002e704243880061b8ba4003c32715c00545b851c003c02741401024f9290009602811c064a05c7d00066196cb40022080006d080018d0b154101760826f530000a4806008003731ab8d480160800c0b01c9f880020801fd3005cd480780803c8500334c801c116304001e023a00001e2a74340002bdfbc000a2078cc400901ccfcc00280805b67000ef48050080022d1255cc80160800059041640803e080049d004ef4804608007f704645880300800d551073b88030084d8a90001088024071010001a23c2c401da0ba32806c044b1d800702955a80024080238f000d20802047fce000602846e000460de3840072080040f0061508014083a1950000e8801c08045bb000a50801e0803b5900a9ec800c0c4d94005cacc064004e2d7ac8004e0803631002954805402fd0400120801d9f014240801e0802ba300278c8016,
  0x22c0800720800727002c64801a084ca3500010085cec6429c01f21954800060032ac000322c7e5c004e067e40002808000a31fe5708006193efc006e11c40800180801fa50011d8803ca8f0a000060828da10002248016080071f0bd49880e408012293acb608084080778100e448803c080028d0196e0806808003970140908030252170001e198b6c0006145148003408000c708002c5034081000803c6d0008802022000261d89e4009408007cd0032648032860df80064080013d32e7408590047aa000e405d30800a80802a8301cfe88156c284b40082081437b0020e880380818e6f000298802e0800a1f01baec801a0802531003d18803ab76ffc00064d8bd800440800427b6c090803a0e2284002c080019905615c802e01bfa8007a92b204003c060fbc0052080062b002e38808a06e304001a06b050004c,
  0x800ad900c93c80320d3fa8005e080112d0029348012080090501885880a4080544100dcc082380806f8f000e7080260802aeb0009c48064080013304167c809895a3dc02e20d563800a208009714a4a04808a02869001cc0800653002328804a08082b50005cc80540ae9c400540810ba9001ebc800a080210d0193e080660c7af4005a896d6000780801d3500e3108012080004903957c800208001cf0768988076041fac0006080227f00e7f0800609d32bd00000c8006100000b62ed28808007e9f80054b01830069a156564001e054a200024470868002c08740000a208062e900ccd4804c1af25c001e0800e35023e388044184ba0004008020270137a08074060f8800160218040054167e140018081213f00174c803e080095f007af880461c6ca40036080032b01e180802c080362305fd58800c080bdbb000910800c08030d70027c8804e3b6e240022,
  0x52890000260688c00460800529119040806c0806b2701a5f8808c0801cb503b1708070080b30300a410803c084690f000078801e0812d6f0008ac803e0b15c0004c0810d27003be8801434d200000423aa68000c08037030015608012158a5400ba106158005c080a65100023080120abae400480800b150325dc802803087c00183e12c400600807115002a6c80e607c7900136ba2afc00320800bcb078500800408002870229f8809608012b90709148050080599f02107c80060813e37000820808208013c31c569c804a4b97780144080241900350085be0314e40016076ae8000c723cc0007a1b8d7c003a081afbf000f48801a01c1a4000408e1c9b000024806c08014590053ac80b62b0568002e08003ad0d4ff4800601c5f0003c080150b0194e880aea84a04008479863c001208028bb0290d080b003121000120802f110010848010,
  0x8b17e10000b080960a676c000a0c21900740022e10001c0212580012080019940914c803602d648001241985c00200803983000ac480300821deb00029c803a83c9d0003c220f3800842f0f100092080161b26c3cc8052a95b2800c2080655f0006bc8004095a2a300000c807e88d28000241642980002080009708000b5021efd00660802e9d03d8f8807e03587c000a0800ed551d7b88002360ee400345df414000872c6f4008403a144004217c4b0000c83a90800060805147000d9c80540e219c006424492c00800803aa906b15c806608108950001f0860a08179290008f4802a081e0a9000618829608002c515866c8048084bc2900019c80280804f2d00decc801208bf8570000188042080045d07c80c802a080016f10338080480808231014d30800c08040bd04b588805608010f30020e4801809b05400820802a010069d88018100000d9c76c8803c,
  0x4ae70001c01ccf800140800f7f01aa508048080517900c260802a148f4c00461adf0000240800f17013cc8803cb3c640009c080010d0800463012739001aab5af4000a08028bd0030c080620801ec70013e4804076f2fc004421201400d05c32d40042080166f05e11080360800e35236f34807a06b53002bc08016c304ce7880b4080004f080005908b651006208007bb007c0c800c0566e4002a080a5f7000920802a08123bf002e6c84cc0800e1d0021548012080619100e97080320800e8f06cfac8034084e73300005480560808911000908802404fc7000820afb0c006e081fef7000490801c0800a3d1ebef8800c03c6600024081a02300205880300801697005688802a080002f08000f18f93dd003e087063d00006880100a6e18000278bedc009a080071f099870802602591c001c080006103fa5c8020346ec4009608000c708000f1023f21004e0826e69000424808e9a4f8800080815391000b6880e4,
  0xc8cbc4004e05adc0001c0827cbb000af8807e080085d00261c800e0ce4d0006a080040f9bc6c481820801381155c98803003c388001608000c50a9ac48002080005908000ef096ec9008a080028d2113e480be0b56f800260ffed4000408033ad08559c803008000e5080010732a30d008a0805e13008d30805a080038fda34e4867e019c80003237a5b4001608017270240308056081a02f00009480520800115b25de0803c080048131f5d88026080062f3d5944800a080005308001f719df59002a08000ad098cc48020204ed400480800d2b5288548054d7266c003608b2700030080016f015130803c630ad8000a08035dd00821480080806ef30164e48082080b3e3000270801e082bc5100075c804a0827b5900034080480e9e70007e68e9e400d20831e1f00019081560610dc03941a86ec00c809c57f100001c81680800dcd002bc480160807a930011d080088b3a2000be080697100023480c008001330bdf9c80aa,
  0x2d0c4009a08002ef47b77080064f2e4c004a6f4630004c08d9d8000208008050347748012090370001e08016e505093c813216a330000a08001511961dc803808296b900008c806408000b302790c806e07a28800120c9e54000a58ae50015e0801bbf00a88c82b80801ea102893c8472080b1f1001ce08056bf779c00289b42c40056aa7778007c0802cff000540803c0ff4c800066be5b4001e329e8000ec08008f505fca880160c9354007e8da9800018081c92d0018f080260809cfd00f7e480180468040076080045d0bbb18800c081d587000090801808009fd248760800e0806053000cd4800c08028130018dc8030080565f010db48102282698004e0e5d5c001024c6b4001e08004c766f450800608005170ee50c803c0800e59001eb4806242f628009a0927bfd00000c8092080577d02345080c40801b91181a8881700804e350017188096,
  0xd6cf1000880800265212a00806c080e183002ce882e414fc600010080002f2721c08080958240001e5093b4008e60a45800f89a899800c40800b93029970802a080048b3f3f54804404bfd400240802d9d0008ec80600801fe700f9748034085920d000054801e080075114bff8802a4a2344027e08013431e01588246080813b0019cc816c96c3fc001a0800d79001a00801c1b22c8003cd95510003065d33000d4085f35d00003880841d30c000040806065001d288014080022d009950805e0805a1100057c801e08006dfa3ab98800c07b9000024a338d80030106638026c1ffe8000180802afb095c5080300800329025a3080480804831041720800a080098f0fd53c80480375840042036588033e92f46403d6a0557000061f63ec001e080040924064880484fd5f800180fe508000e0e71fc0048080078d0031c4806c,
  0x65478001e080eaf500030c802c080042d183be4801c08031b1000eac807408001fd0077bc800a08f74b7000030800e02063c004640e88800b0186dd800ba0809e27001b3480ea0b38a0002208f42b900002480600800e571aef74806e0800269555340802e081997b0015848026146a88004697beac0032081fe3b00033880101870980006098e34b0000248014080094381987480c602457807684145780010080eea30013c880060800f170189fc808a0800fbb0072a88020080064900f84880ca1965fc003810ce1400f60c00c800283530e8001e1cb26400900805297002a0c806e0829485000800800c064258001e0803235000f648034080018d0091ec80080b34d400820df6b00018080d3c900660080060800137125a0c80362c60e800f82f3d0800120a21575000014800a08002094d68e0805006a040019018c720017c05435800cc,
  0x4f850000a08019310084fc8002428a3800942e413000722be204002614c4e00040081b05900036080428baa24002a0813a03003528801408004a9009ee0817a08064f10004c480840a3ec4002e08047bf008f28802a91ee34001e08025f9000ca88036080b5bb000d14802c0804f0900fdb4802207b63000801a0bd0040e348b4400060334d80046080052f00ce3480060801c2d001b308036ae7fd4002414bdc4006e01efa0005e60ff24007201ddc0009808007cf00d7f0818012a0d000280869dc70000c0804a080a59d0024c4803c094d84000408170770012b4805a080844100028880120800d2162b704801e0a1838000c08000c5080010d01ec01004e08001151dde04804e05c208000c080035902c3d080140913480478027f78002c080052f8d6a40807c0803373011dd8800c3a38300042080079d047c3481940800ceb73b0ec80a6,
  0x8491d7000078806c08000430567f0812e0813115000104801608002a104eca8802a08003b90b7e4c804a030e6000360800503680b04802a0809f91006ce0801c08005cb0d8948808a080049324f57c808a1b4d4000782a8a900018099f600032056d4400482a3d5400d2288668007c32af9000a20815e1b00030c815e0801511174e908072080139d004a5c8226080e609002be081ee23a7040006174fe800120800eb900102480060803e230017c880040878c4f0000c080260846b070001cc801608003970b1e58802408000fb080010701728100720803f0d01de4480260822c150005f0804808c1d8f0000408060084f1f900010080180951d59000010826e01b294004e092fb7d000018806007c93800385bba7800b2025bb400a207c0800170080008908000b3850b2100242a6a7800ca0f50dc005a822990003c0800047080006104f5d900a82d60480218215d98012c1856c00018,
  0x80e1fd0006b4802a200910003c03f1f8003854b168003a0800be900912c800208a197700005080707d1030000601bf540020080004308000fb083d4d00ae080017f0093b880360f391400484184bc007c08004c7062f7c80c2096a70001608066f501764c812208005cb0346c08054272ea8008207a6640026081b4ff000088806a21e0ac001e080011b08001eb033b29000c08002d700f960806808079d9005ad081f0080de59002fd080e087f6b002c40802ee70011d8822e08022b7036754809a0843ea1000408809c08000ef080010d0184210012080b63300177c80380c6d32f00000480540200fc004c0802363003474803608008050037208020080135d26eee0804e5349bc00b8080f5fb001ddc80060801885008d48807408021e900a6a080580dbc300056720f44002808000df13ec0c804a08035bd05efa080282819d000da080026b354d6482bc0807bc7000dd4803e08005fb07c70881b008002ab0164c88010,
  0x5ab00003a01c6ec007861c074005a026fe800120a6d05b00000c819a254b90037e135674006a08040870006c08038080521302ecf080900802011000bb0806a03fa8c011609022cf000010818c031bb800160801537089ea4800c0802a6d0169748024130c14007a738b38000408006d3033e7080a816fa40005a08305fb0002048006be3f80001e08004690363b4804208010f3073ec0801e131f040006231978002a51b7fc0026034198009a0c85a4001806b934004808000ef0ca134800e02ae7800420816f6f0006048036080002b080031d0edd5900be2dc09c0018052344000c0800089181dac807a01cc60019808000c105c2108216080018d01a29480121a1f200094080275f001248803c1af400001e08001c92a4e3c80480870fc0012080259d00087080bc08000c5080055103ec09009a777f24039e08007e1473ea88022,
  0x812e05000264806c08002a103135c80080826891000d84802a0803611001460800c080138b0d5ed88270024088027c02f6b0009c08007ed4ae31880d622a36400322032880022541f44001415808c006a080037115c1f8804e0802221002394801e12e9100006c0c8340072060a200050080018508004250244c10048080f2f9000130802e0803b2d0293c482a8080109d005a64800a8da9500062082c43500010c8028080f69b000f2480840800f7f00272480120822dc5000150800e0801feb02a914805819071c0002022fa0001665d684006c14718c0048080018d87e2ec86080800a754af37480340f030c000803cf940006031d38004e08043af00250c80421adae8020208057d101eda4800c080073702922c808c8f188c00181e708400180803aa5001034802808010bb23499c802a110d60003808001910908308028325e60010e080039730d6bc8002,
  0x801a7b028374803c08121c001404bd640016080009d08001df03d1e905a008018b30032588012086de7100006c809211e3a00064080058f01438880542bd49000200800dcd10d450801c0af5a804740212700008080010d080020901a901000c08068c5000f38802e12558c001408022310632bc801665281800180804d0f00e298800e0ad90c00180800b8d02d2cc800c69bb64003c95aa6400220802cef051cd88014648f400078080a9c1004d90820408005d5002e58801813b3b800287270c801d008734d100003880c4080115f460b6080500483800010081cb230004e080baa05c6c001808a41df00002482700812271000aa4809608212db0001b081320800ed5384c3c80060800b032844c080184748d00032034da4001008032f90022ec802c0980d400180805945005074801603d06800680800925009748806a4f20540278080127d000d54802a0806a2b000530800a,
  0x800e272862fc80aa0e067800b427d21001626555ec002e08017e90078f0813a08786c00041cc98c0150d462ec00ea620100028e19ce3c0182176f200004080248500eb3880625d12f4000a08001151d1000800c16f038003020d078004aab545c00ba080fa21002f80804e0804f2d00122c8010080500300231c804a10b6d0001801dc000028a422300056080326f03f0c480420800107208e808024033ce80016244914002a087ceeb0000d881b202428c00de0806ddb0002f8810e04e2b401364049d00306080197904acc480440805261000ac480ca0802db50141d8800ed085d400045df9cc0030084367b00003c802692c8580066b7d93c00961febe000289a4bb0002c08101a500021880040806b5f001f508024115a2800380b3fd8008e0803e65001fbc805c138b3c0058,
  0x80aac5008920800a08019a90052ec805a7d1198000c080065300a140804e6c2d9c0054080963d0003b4802408014a1047ab4800e05a1a8003a0800d877fb2dc805c080050b00951480120800a57039d2880160680ac000214cde8003c0800e570050e0804c080004308001070705a9006808036f706a358802e0804465002454806e08002230bae008144c090c8024403411000680859a9d000160801840f5d0003a08000df02097c800e0812a850002e080241595c8003c08005997103e0805e08005292674d4804a1f8af000824115ac0068080249b0015d4830c5d60a4011e0a62a8017c0800665112ff0800a0806e7700321c802084649400040af4f40006080002908002333ac8490014972b600004080063d1c86d880300800083080013903280900080800a21002828800c09b572f00001080240801b3b0d7728800c057fd0001c0807e010007c88006100001d41c6c4801809919bd000024801e080002b088800811a,
  0x1cb1000340804409042318801402086000280800bfb01c350806001ccb0001808000e508003a10425a1002412934800180800bb7001c3880740693400046080085d001ecc803e084c1a10000c880400800089041b0880300fbda800200217b8002219ae44005a080002b08000611e49e100781e7dd000e008015910fd210835208029bf038b5c82e2040038003206e6cc000c4844cc002408053e9002854807e11b628005a0802afb042944803a0800959003120800808001154e17908066d359ac009c2078a400220800e2f03b65881ec0800a9900387080aa0806341023774800a08019931096f88008130a48003c0842d9d000080801208049b5003854801c080767300318c80680a2e3c005208006859c9b1080141059f8005408033730036a080100812cbf001ec0801e0800c2f0171cc809c0ba8c401cad2351803aca95d2001b0029400015c08014590048488014,
  0x2800003c8cd0080300804bbb0082e0801e0800ef9001f8c800c131e7400620801faf0c8e78800a02b404001a032ec0004008005810045c08098c8069000220414cc005408000ad02249481140dfe0c0134086d1e700002c83ae082d86500006880b2087d7400a20800641004d70801a0d442c001c087c6510000e4813a1e2ed00048088660000a08054a9000c9c8078080112d36723c802c9b3864002808001ebbe8054805064d38c002e080004308001f7210a0900080803d3f001a38809c01d45000de032794003a3316800006080250704359c803008ae3400da7adaa000220800cf7003c8480300800c414fb9fc8084083ffe9000084808608003ad07b1188006080229105d1f4802808002ab008d6c809e0806b0f019b5080ee08000ad29007c81caaf17a0045608000bf0800209059dc50028080380500e004804a4218b0000684e884004c86a9b4018e080f21b0013308030,
  0x1d04100078097ee000241c21880046081db7f00033c805407674c001263f24000aa08005c9005d3480040fcc0c00541228a4001a0800a63164938801e1e88fc00b20804625001e18801a08088cf00034c802e08002830dd5c880a40809f0009a080da8d00020481ce080b6ed000cc0806c08006f1050f58805c08185f90003108036080f75100082c800408101870000e480020804243033cc88024035cf00004080574d0003a8802c080008301cdb0802a0802911003d7c80706efd24005a0800f530395288030083e06500007880320809c9d0008d480a8080128f116f1482a40800e2103a38c80c6080123700114081d649ce7c00062c3e7800285a56e800508dc1a8006608001c992497480aed5b3f000780800049080007109fe810090590a2001860808369001e5c802e09585df000018809206e21c00e408085a90004e480de0fae10000a0803b11000474800e20b0600010,
  0x800fd9042acc805a1ce760039617e28c004009c187300000c8048080067f08538c80060800c6d003f48806e080cedd000bcc8076080062b04d370801e574a34001e2ce5d800180839971000588801201f2fc00260808a5b0019a880245aac100046320a9c00266c7bf800120801c2d0037b48048080035f004a6c804c69d95c0204027e64031e08025190769688048045528007e080014b30eea48002090e7800300816abf000b68800408001a501d67080440801f49024a78801c0800f4f00d89080481f79400044080dcdf001fb880541541300012081473d00023c800608000a701942080420804d41002eac802208021c7016f3880fc024ae000c2450e3c00c601d350006408001c92020c880440802f450006408066271a6c002a08004fd0087e0807e0800647005bf481360800c2f003d68806801f9d80574ac9e00002608eb040016318738005c,
  0x8004c102010c805c0e380400248bdec400420a22c6700000881da04330c006408006f7010c448002ce8678001e05684c007c080052f0da664805408037f1004d64801a042c0802ee5079ac02ce0800c5f0067b08122080833f0028fc805a4e5fa8002e08037c9000a74805469d22400388663ec00360293480010080044f20e72880360800515009414804e080015108002330285f1002c080035f021a58819601a5a400180a32d3900000c808008004fd0b443c800670e41000184cc9c0006408015b5011e08814a1c0e0c003208017331619008042080033b0084048052179e68004408000c50c5b30802e56ccf40038080016100dc64819249c3a00078c59b90003a0800dff173bbc803608016a90996308024080011b34d3e88044087084700004080dc084aee1000048812208001bb0ddd3481e4058ac4004e08005d505a96080725bbcb4001401a0740060,
  0x8245000b8081516d000120800e0352ac004e08019fd1a736880d22fce8400ae08002870a2ad880fa080351700ae54812608060730002e8801e6d35fc005005645c0066031600000a1098fc001208012b5001bd8801408745d9000020802e5e3d94001e080018d080020b01b889003808162a3000208801c0815bbd000120803e08001cd0169cc803c080026b033b6c802a071b58003c08129e300286080fc025448028028000036984c8827c08003b90b88308126083052d00020480180800de501dcdc805086acac00283b484c00020ee34000360800359005c84804001b74400501fc3b400fa077340028280b344005a0802a2f0d37e8802a080e1ef000e94805028fabc001008220f70000fc802c08dd1e500005c804202e6180048126038001c080006d080017f06ea91001a02f7ac004e0801867009f80806c03fd1800ee08025cf0035f4800e0802513026f30803a,
  0x80082393a0bc8002080773500b938802e12d10400362799c000749cf368001008021b5003b28804e907404000c080074510a10c80b4106f2c0090080024b0a0f748042023cb80026b5e73c00302ee67c027498c124002a0800463004fb0801e0806b5700092480321e9650000a0267b4000c080d2e9003234803e085b7ad000128800408002330e42408024080043f005e0880ea02bf2c017c1546e40072047db8003a0de5940050080154901627481f2020c50031212bd6400d0026244004e0483f0003608004250c08f4808c39512c004208016e500b2e88058080098f00625880240801ec50014108008448ca0000a0501fc000c266e44001e08002c503eb68801808004c1006348802a080032b00a79480800800d2d0819ec82140d4364005a080313901d718822408004091caf308034082b0bd000258801e1160ac000e,
  0x88616500012080240807c37012318800eacbe84003c08114070009dc81fc0800f4715b964800c34e69c03d20a5b700006c22d7c001a080004703521080180801505020ae080240fc33800300805c2900c0c880100810999000948813a1cab0c00240813d57000484802a06bc3800e408b4eb30000408096084715f0003448048080a7c9000dac8012080018d01232080420802acd017e0c8028030e640008aa17c4000a584688003208004ff04e104801e08133cd002c18801645873c001809fa8c00560803ae102624080600804ad502198080044239780036080009d32045480320804061032728801008018d1005748804208a6a0f00003c80c008062650024b4810a0813483001610807c08007eb4b2988804230a4ac0056246668072c02f030000a2757cc00c00f0c9c0032100017b0144c8801c0803f7900e4c080140804751001ec880122e62bc000c6c988c0028,
  0x80121d03badc8006080c4570042088010080029329c6e8803ccd55400008082e8490009d0801e07aeac00640818895001d04803c08017b30442748024080da5f00492c803818602c004c08001e7023334800c4ef5c4027c080474b000b6481ce08026c9001f68817c080006783b6c08064147198004a0805dfd0068bc805e080b629000498800c0800443005af080a808006490999c0804a08012d100306480100806e3b0003b4807a1c80680034080010f080022d0ad731003202120c00300a85fc004e0800bc3014e9080420801d39000d048036080aa7100056084420e69ac002a0800737011f5880301a8f98002c13d230001e0800871374b94802a0804291000740802e0801025013b3c80f2080044901148080a66fcd8c00860819c37000c38802a05039c0018080603700149c80c408003970811ec8116080040f55f4f080460800067080033b02b35d015617c9b80096084a4f500008480363313200038080013300cef08028,
  0x80027702ab4c801a08035dd022fd880661f4674008208044a50004088026080ab0d001b4480700e3eec00e403f4bc00543ab7d400141f3384007c9bb44c000e08000fb08002e303a4c1003a0801a2d02ba34800c08041090058ec8002029710008a08acf910000c4801086e614006685c7d0005a0231cc004a08007d3005af8816c929b500036080430f003774803c8cc3f40062080dcb5001bf8826408040a900062080ca5be0240050080486b000a6c82860800185080040f02bb6101400808077014aa080520ebd1c000208002b35139c8805805a4c800660ba86400a8090abe70000248012046c0800140800713004ba0803c08000ad032398800a0800347198a5c805c4fa9bc0064080035f01a8148002d2c250001e08015bb07c5ac80240800d55041cbc803a080114704e888816a080044f116534849e0801ba704cfe880580800871003048800e552764000a27afc80062,
  0x83444b000118801c080065b00dc80801a020744002e0c1e3000081ccca00004088218000c08195bb000e408006080094f364f5c802608659ef000038805e0881fd700002480a2136e7802f4074b8003fc0800de7002508801808010e700244880920a0a8c000c3e094400483f68a4000a0d0a58006e08106af00226c80040802d1d00ed0c802c0801625064b44806cd70d5c002a080ac9d000310804c1b5ce8006e082753f00010c802817d54c003810000e50683b4801208008690ad168801ca7aa80004a29d314001e27d0f00030083abef0000b0806a08002f501e81c8002080010d080015b0a04d900840d6430007e021394006a080610f007b60806e0800d0f00b25480102e575c007a08043eb00757080f6080029501171482280800a3102c86c823a08099bf00a00081800805c4d00dd00802247295c001e08015c5000d80800c084f085000078801808001fd05fda8810e,
  0x8003730325c0804c1bbad800240538e0000e0824971000bfc800408006831fc884800c0801a9300927c80680800f95002be4806c08498c0042023e2800240800e9b0100108022253044001e0805efd000c90803205059c0042019e68001208003770052b480420dad200024082421d0000b8801c028b600012080123105bfa480260800f07029390803c071a08000a33bd5400200800a21135d6c80340800b290015e4802610a63000300802c090b19d080f60800d8b001a448036b2b3e801da01aa3406a2340a80003c0800dc709f0388022080003d09594c80260280e8001008084a90087d8800c080b1b30003c08072019c74001e08332a10006608018086a9a9000090800c0813ccd003a98801e080763f00030c8078080009d08000c501782d004e0800edb2afab08072086571d00009c802096322c00040802897001764802c0801d3f000af4808408bb74001035af0c01d6,
  0x873d150000ac8006082b837000088804c080119b4507e0808008005c90081a0843e07996c022e0800f43006aa880840801ca3005900804c206ef800540862213000240803c08070bb0021a8800608009853e169c801e02df00002a080003d0709bc8026080063d01fea0803c39f4b801d4080ca37000a4080165cad140012037e90002a080035b12f4bc8014142c4c002a8b28e0000a0a6ed3f00000c80126783d8001404f240008e24a944001e0803bc302afd8801208010bb00684c806c08028f7008ff4803c081b1c3001a1c80480800821005d0c80660ad538003208051d30005bc80120801ec1031150800c08ea9d7000058802e5edd9c00320804e17014a9881a836a938007e080195b22562486d8081227b0007bc8008080281b001664803c01ae9c0048d9d8fc006c08bcc4008270a0e80002080009508000e501951500180978bc00540800d03164c9c808e08255a1000e108008,
  0x254f58001e08001f70415ec803c08042190003b4802c0813f6900196c80e2071bc8003602e74c00020bb828001c0d23f000064ef4ec001a142670018a0871d4004e0800dc70318c0802a94c524002c080044f00394c802a0800de5605540800c01e7280088023f58058e080006b04f86c8026141c1000480801b31000820805207a34c0014080433700971c804e080045d03d2e880340800fd91011f0806206d0240012080041b2941e8808408dfe000280800f2514cdf08048080288100108080060800d8700fa748002152a70005e933ad4002c2898d4000608017d505b43080720800c8900a4bc803c12f7f40004868c44001e080043f40929080260800fbb00673480543c4b7400e408005bf72a73c8082035a90003e0800cf16bd8cc80ee100001d17bcf88002080296905042c8012080e449000c10805a02a3c40088080233500e88c8014,
  0x8befe700002c801e0802965005428801c4048e000a409cb41f00000880188954c8002a08090c500026c80220801f0f01e510804e080033d080060d004d65004408002510ba34c804e08071db00143081126f638400120800a3112031882a2083fe5100007480b20ed660004208053950003cc8038080629f0138f480420800bcb0168c8802208004490608648006072b2800321fe3ac003c081d00f00017c8264090f13b00002c829ed96cf8004e0800b65004fec80140800097080016702d795001cd8ef0400020803dc9002828801e08000e300f8d48048039a54000a0d9b78002a08007c302bb0c801e080624b003a6880740800ceb01b7608118080052f0114908278163a8001c8080a4d5006c108004081a0a7001cc8801408006a37f41408070080038f012f60801408004cd004d98807e01a234001c08020e7007e3c80420800047080015159dc01001a080156b000f6480162719e000c608026cb003da48012080021d007d108020086030d0002308004,
  0x80319908d0848060080009d08005a702be6d003e022a7800062418a4007813312c005a4b9d180084080a907008fc0806408000df014118806296751400ae080240b11273882e610fd04004a08010c1507b6880040800eed00b370803e1b39dc00220802027003810805622afa40042050f0000300800af300916080d615185400800800e9b0018ec83480457f4011a080031d54cd30801c08004b10037c880540812ccb0003f080140809e47001e98802e080281300e394801408006fb08d8748016515808002408362c30001b0803608009c727bf34801a080f2690003108004381438007e1a040c00960ddfa0003e080220300088480120800a570f304080160804f07000474802c026dbc00a00800295c1b66c840a0805551000dd880ac08000a7041370c06c56b51803c081ab4800de08003b30080348026ca2190000612da24004e08019a90032a88048080087106bf788012,
  0x88044100002c804020f0ac02ae080067907e5488006080259300085c802a08006d3066ea8802a02219c003056f71400342c6964001e046380016812513001b20829c1500005c80d608024f50128a08080080098500ad20830008001330ad8608006080152b0043ac800a081673f0001808012080443b00237c80200286ac00040ddd54002a0800a850c33c0802a08002a108002b301380d00201f2b140030806a2c003a43b7c8003e0c262c00b40809557002114800a08b16fb00006080200981813000020800aac1b140092dbe9f80036081bf13000cac8012080089f02a3f88066080114500397c80120806c6500806880762bfaac01f804199401621730e804440808d0b00c6c0811aceae1c0006318600002c36d528000c0ecc30005a0802bcd00d144802e08000f1052080806204c8ac00180c844400346201540068233e7c0010,
  0x1368b40012033978002c0800511070370805e3eeca400aa08016e5014ce080109b4b400006080005308002b302dce5001408013c3005cbc81540800a1f03de3c806608000ef025bd8803008001af01a83880120541d4004a0800e21017a808024ce57a8035208000f1039474804a08002a108005cb0097010094080502900601880360800d1f0f78548014087e46100005c80360802f7d009f08805408008bf6719f08042081950100025482340820575000214812a080022d1a739081442051b80026080080f003bcc802e087a9a50000c0803e0800191463034801c0761f400020800029514208805808028c10715f882b808002a502da6880900a9a58002c078310000a20b26c00020818ba7000148806c0305800060128240008408008a51d02b8802808004e116fd2880320801c330010cc80463ff1380102080049d1055348050cb248400043d14fc00083a852c00181e66140018080926b0009448024,
  0x80aa590007888042080021d125d2c8084080a6d5000ca4802a080a229003008800608006a30a7ef4804e0800fd3432c508066845b0c002a08217e70011b085d40811bc300010880a884ab78001e081c477000084811a080236b002bf88042080c3a7000654801402bfac001608d9b77000030806616c08c004208002a5009f60800e5273cc005402be5c00220801a7d01fa888080080018503a3b8807208405c5000044801c050b140084080591b027c24801a45a60000040800f950015a8800e0804c7f01937c810e08021d700304081e605122c047abf27000052087f54001e08004ff00b6a08030b31b40000e13e47c0042033220005e087a30300006c811c0a10fc00840811471000154805808145e7000a448002080156503e8f08046080028d7cd9f48054065d0c002c0801139024b3c80227865a0000c16c0c8001e0800095018d748018665154000c28c0bc000c,
  0x800295caa0d8803641d5240052080e8eb0011888026080a76b000a6c80e40802383000f8c82320804a0300060080080800c110bd470804008001e74fdcd0801e080010d01b14480780e730c00ba2039100282144b7c027e08007bb42a270800c2ec74800a608003a9004944803c01a0c400900801a3f00dc4480060801db7002a48801e080059301c55480560eb06000360801e3d00638c800608006a1090de8803c0227b00148080022d6586e0801a0811ed900228481da0800c2f004b88809c1b31c000361f8fd4000a052d40000808008295306b08040080f0790003f080ce2040040004080298f000e1c839c06068400186ae4d4001208010e700d200806c0800af10099a880143c1700000a080254b035de480560807fed006ac0804c051798003032b7880212080ecd7000814800a08080d700033080ba155574006c08055b7000b1c80b408062170174cc813e01e5a000a4,
  0x8002b3015f18806608a4d7d0000e4803801da04006a08005150265088006020db4000207e99800c469ee8000201124c002c40939f80208080e9630001088032082253b000524804c080c9bf0027548006058f20001453afe800300c6c88001e54ae44029e572be000060800cfb00b10c801a01ee6000640800029080005917c7a900a25e110c0024080178d1d808c8056080aa000a61e452400cc08056b100036c80ec08000590d63e4802a0ab230001e08033a30007848024516afc0066080030103d90080820800029080002b40d2ed0224080121f082a9c82803ac13401a608000fbca82a880dc080002f05ae1080080b16e0005208003fb02a3b4804aa3a9c80094080032900594080140de5d800240802773001ff08004039a98006e0810321000484800a08000f10800209158ec90056080047f0353448036080112d00bfc0801c08000df017868804808014591146788038,
  0x801241058470803613125c00065fc118002c0802ba501df0080100800089080014b28e2a1003c08003cb00e898801e02019c0048080644901c32c8002080032b6d52c8806c08073e5000dc080040800b5d3394f88036081ee230006e4800c0fd8cc00120800a6390b8b0801e9b49cc0096080052f33d6088018076ab800c6034f44004e2984d0014a082e72900044481c22ad188002a080009503170486480800151020964806001b5ac002c01b91c000c08006c500242c800c06b494002a07509800129abff400300353cc004e08023030359488004886bf00056080159b000a94804208002412486e0801008092410029408032b01d3c0030caac84001019fb3c000e08003e5dc07c0800c095c1f9000028809627f664002211fb68003808007c329af68809097cca8003a08014bd001cec802a0800175025560800e08087a900367c8066080817f0009888028,
  0x290c00006094bec001c0197c4011408060bb0003b480900a329c002a080015b010860809e084b185000034811e0cbe98001a08000b3884dd480040800b2900318c83620f7e68038212fa8c01be5df00800460d75bc000e05af40000c080e0b7000cf880160800161363324800802da3c001203ec68001e2765e40022699af8000608009ebac106480503580dc00040800c771524fc800c080063d00449480aa029a0800400807d1d000fa8803c01ca100014244958000c142210001c0f073800243da73000380e2900074408ab6b900002881981e56f80060aee3f800420801159476d6480220806a07001d40801e080017b0315cc80180233c4003251f050001001bff0008c08002ef00c36880180800b290031e88028080bb910015a880142eb11000520804b3b005fdc800e1117900040,
  0x80bdb3000794802805c634002008789c009608006531e18288060ceec7801f60805ebb01244483ce25cc6000540801bbf032cd8800c088fd970000a080340800257080030503832900ec185b600034080033700b8388050178388003a0c6294001e10e1080054080eec10002408006390924003c0800101080010d0149dd00540800e21247554802a3acd40002608001e728449480101264ec009c03386400d2028698000802bbb8001e0800841001fc480b42d64ac00640811ccf001e5480600800779008d0c800e08002ef047f60801c1f1148004a0801ee300cdf481481ab19402ae37f2e800162ed0c4002c8ade9400880801ac900918c8066080f751000d6880960800853402924803e13ada001120806e8100d6d480ae0802ae3004e608044083054b0002088012081ea1f001994800603cfb8002e0878b470000b4803608028db020fa08006080292104d814804a,
  0x80008908001cf026701002608004190050d4801808007cf0d237c815a52da90003c019d58011c056e600426082299700064c82621893f0004ada25d4003c1032bc00460801fe7000c7880020829aad000424803c0c91940012080010f0e1fe880340802e93001950800801ada0001e12d4a4000404ac34003e99a760003a094f2c00303a76f4005a0804dd7019758800808002cf0d98e880400584e8000c108db0001248762c007e08000c111f610811c0891880154a358d000663c60fc06a803bdb4006608006c500bb08802a0803e570415bc803e1a3248000607196c0016080c24d001980803208029a7000de4807679e870002a0800329a238f4801a0818a3f000158800c98ae900004082db290005b8800808002a10063f88042082808d00007c80180380ec000c08000ad0800313036035004c8d55a401b20808ce30016108006,
  0x26180006a080119b3e6dfc820c0fe3ec01bc1f8e14002e080004f0800481038941004208026d500068480b06e378c00ae08008ad116a8080287d8dd0006c08006cd184488817c081dc6f000860802402c468005211088c00260803bf500455881363ee7f400f2080518f00999881021482f40040a0be34003801ad44000408020c5001ca4804e08000c508002810e48410018617550008c4b41f8003c080069d00928082ec080a53b000558800808025ab0013d880d208002c5b48a3480b48e7eac00ee0772b001940800977009bf880580800a13026868800c9039c0009605865c0030062fac003e9c03f8005806a06800ea03720c003c08000ad1b9ccc80c808002dd362c8c802250bd58003e08003295178a4801e7aebd00016081466b0003b480140800a7b01235c801c08072fd000a8c801408b2b5f000014801e08039a702c2408036dbfebc006a,
  0x81d424001012dcbc004a3ca838001e2eb5d4001e0341b000601201d0006006a97000540bf458002e02d5c400b02686e400ae0800e95054670802e08145cf00021c83c0a4103c027808350a50001648066195f6800120803103004264802a312bc00004522528005c0800f0708ed008066081d6f900022480280803e2f00098480260800da309288880a010a478005c100001d13ece0812a577254013e0804d2f03849080140800e8f001028802a129724000a05ab40002a3cf054001e080013900c0f080600920d000140a862800f608040a30009dc80d608001a500b7f085160326f4011a0800c83069390801a080d03d0019f48004090744001a08005d1080060d004ea10016080363104ddb480087ed3ac002a08001bb008b1080580804109004b60800e080071f0bb424801238b8a0000c082eb8001e08004631678248006,
  0x1b172800080802f4b058af8801608008ef02dbf4801808002952a9b7c808a02197800060a841400066cb58000c20809feb00097c811a66bdb8001c085fa49000030802456d198004408137c9001940802a081104d0006dc808808110c300120c8012114c18003e2d0b54000402c5bc006e3c8438005a08006a116522c80400800b890104ac8036080a1b7002b6880840800b1b3596d0807e080002f080020b089c4d00c03c219c001e08031f70013088038071c3800060ffa5400040801cc902610c800603ba1800500817f9f0022b880f41b52e0011a3358ec0372139d28014a080dbad00039c821008210b3000294800e0807d770008688012147ca400301344bc000c46064c007e01b860005e08058df01f704803801aaac00060809d55000478803c39d9900022058ecc00a2080307900214880200894f97000038807e08025810031fc8018,
  0x2e60f800d408019ab1852f0805876ec6000623748dc0052154fc8006e3d520c00286ac1c40012ba26b8002c08000e50800119153b310016043d94004e080926b00109880300800089080013d031f39002a080f41300482480020c6d10001e2c0354005e080285d001e1883e003252800be08000e31d54348360080017f0605dc80601237d400080d185400823a1028001402aaa000461d89ec004a08234170005c080c008000710800083032841003a080187d0011c48002080b903002858805408001f752b2e0810808742730000b0801c01bbe8002608566690001348042078e48004c1fd1f000480800df3001620807a04f9e4000a0802777000678803204475c001e08013430226888120027ef8015c0b0cc00174029b78049208003b91616cc818c08008ad35665c80160815faf001770803c08017cb0071e8804e0800ceb005214809c0239ac0006,
  0x44d924001208000430ed12080f80807f5b013ed08022082b0c7000084805c08004bd08531c800a718620007e080299b000bf48050080538300044c8016040a58002415c6900068af5c40007008b549f0000608294116838011c0382000028080d493000150800e080288103178c80d208036bb000a10808a080010708003e5052185005408027730005fc834c08008c300f7a480180eb6d400321d15680006025934000c03064c00ee08000b30674b8804a08043e1026e3c80c40802ec307eb7c8066080085f2149e0802a0808d2300489c801a0800c770033c8800a05a1bc002a2f049000140800fe900c8788070bd81a8006202e69400340801e6d001944802a3e4648002608000e9101674848610a95001bc08074e1004288816e086e3400166b7b10005a0802b3d00518480480806ee30022d4800e08005d5191830800407bdc8001e088ecaf000024811a0cd3380060,
  0x81323c0036080071f00e36080240800f0b01b8988126081a3f5000ca480a608005cf90108080ae0c621c00020800059077f6082a61045e4047a08fb28b0000208108783ef000100805dc1001dd0801804b480002481b0e8000e0f18bc002a081cdc50005c8802208004437e9b94806067686c0026080038f0174688028cc9348003e02272c001c0800175012bf4806608470150003488020047408000a029a6c0096183d98000619c9bc009c31bc84001e08001b108001f7067f090006080b7a900047480ae067a4000782a7e9000321946a4013253bad8000a0bdccc001e0804de10281b8804812b47800080e792800840803d1f022bd080a60801655000e9481be080337f0258e883ac080b9e70056d082900800e3b0b1df0800a080032910aa54801808003cb0366e48026661c4000522e3c74002609cc7a7000010804208060cd0003bc8004,
  0x800409007ac48018038de4005405c19c029041573c01440806fcb00040c80fa080032b01177882421f85ec00d008000ad04203c802008af5c00d00a7a84000c08011f5027aec80180fb9040042314d1800ae0a1fac004405e6340034080312700066c807431af74000a8561a000260801efd00088c80822c20500054019e78005c08003a9642dd0815c081ca210000b880240802ddf0011b080880853e610000608044a52528027c0445600282080c8030001cc81ce0800c9101988080c608052eb0362a4800a080151f009f60806cb77c38002408413590000c080420802c4109f7a4801e08003372472008018024ab000140800a7f04e508804c0800cbb47e5f0800e0717040046080179507fc688024080074f15bb2080120800c2501e66c80480801867010a7c800cc9a68c002a08011d103f90080301ab560007a5d1f0400d6080004708001675ca001001a,
  0x324d800014080065500c9b8800a081745f0004ec805008009d900a8d480761bb7a800d20801b7f0bc784805008012c1004e1482c8094196b00003c810e02032801260801feb00342c80a8056e440050080036d022dfc800608000b508000c129038100780ca73000cc02f6f8021c080090710034081384c6870004008003350439b08020160df000040800ed11ad738803205d614001e0801b41001148807c080046300bf108054113538000c02ef50000608340d90000b480a46374cc003c03c0ec00f608004cd4beb7881ec0802fab0007a08334060cd8007801d928001208007edb7de3c800287c860000a192ce4004e08060d90087f0804a08008bf00200c803a0804a45007f68803828b66800421019e40030084152500023c800a0802fed04ad0080209323c0001008015f70358e080d208009ef0024cc805001d77c003605d53000585fe440002a,
  0x8b728000c08026ad0005d0818c0800f47205d28855e08633eb000024821808005990c7a9c802844c2bc00080805c89000f5c800c9ac3c4003408010691ff68c800c040fbc002601a908003a08002390438b4801208012790b745080380801183008120803603712400a6081d7bb000978800e070ba4001e913150000c081297f0020f880b4080015b07b2f0800a08000df08073c803008047050005ac801a08011692006f8800408003e50158a080560823a8900018485640813967000134801017fe44001808010911d0004806008004190800859004e850002112f280010080d3eb00073880960805c390019a4802a59b848005c0801079001d80809c13ee4802b80386180004154ef000246a7aa800060800bfb16a544806808032630007ac802408002e3017e1c804ec370b80034080058f1582e0801808af6330000308086080127d02c044802830a8fc0002160990001c04f728000c,
  0x800923001efc80b0244abc00fc1353bc047808357b300024c808a13a220000862bd300142047ae40012064668002a08032b3009414803808044ab0009d480220800047080006d03f5a1003c4aaa6800669419c40026023f30002a349094007801b9c4003608016390106608010080002907a100807e08000251bdbcc80306af4c4004208abffb000060802608000b5cf062c8028080991f00678c8050036f1404803ee804011e0804ecd0055c8804e08016d9018744802c231ed4005a08028510287008088080089f03e970801a332ef40076030b70015c04f998004a019dec011e0fa8480036083e8bd00036c800e08002ab00fac08022019bfc00267a8870001e0802f6f00094c8054135634002808015910024fc804408e81a100004c805aa65c40004804d570004604cf44001e0800821006768800803df280028,
  0x168c80005a02524c00660807859001d00804608a0895000084802091be5c04a209a650002a080040908526c805ab491080354080099b6522c0800808025f9007630800a080f79f0000fc801a3540e8001e08000b3467d0480100800265200de4800e15ab50000c0ef998003c08001f70123e0803408003371e74e8809608018b905cfac80a20276d800324943a4000608080e1012e08800a08001b1016ddc80ea0800bf502bef0800808079b700a2e08024080509300afb8809a02c73c003e8319c8004008020ef00559884a0080fa9d0018f884061f95fc008c5cf704000a338cd00038080844f0023c0803c216db8001808001df080024101923900160800db7002034800e796c30002a080071300260c802808003fd05c9048036083940008a135a140048080010f069444805a160368003c040d70010a0317cc001c23d144003e080138b0db2188016,
  0x961c8000020801bd10fa834808207cb78001e0d7dfc000c08001eb0800259041ea500620800fad3a8fe08028080050b026250803008152d70002708290081a42b00161080b4080028119f148805e0b2d64000608009590070208078080047f007bf080ec080fdeb003908805409eef9f000010801c080442902e3c8817428f65000d8149e200002083a4d10003f4801c0800fb300335480da42a670004c080ecad000228800e080024b00a26480280800d8d00ecdc803c084add3000054800e15bd38006c0800d3f0b37408094080026900aa8881a03e9738004208003cb00b554801c019d9404020348a80068421258022016750800a2d1bb0c003c080d45f005a9c800e08002412dca1080185ec780001c0801f85000ca8800ec2ca14003a841d28000c080150b1b3120805a17c72400f008000c70f6ffc80260802d1d002ec0805208001eb02b35c801466dbac006a3f6ba00050,
  0x8007510026f8807808004073a5338801205d64c003a02aae0001a08030b90009dc801e2ce810001c08a348001a0ec35404f208028130a1320800608000fb34f79c800a0821df30003c0800c08017b31384f88006080cbd500066c803201ecc8000a08008f509aa1c80900933faf00000c80240800d3f00822c801a08758fb00012880100814167000f78801e15ec1c003c0800071080037107e9b500140264bc001208000ef011c0880227def8c00780877140032033a7002d00800b89001a30802408049e7001df8830cbbc21002160802b69000a1c825e08000c70bc1688024080091d478820800a0800529046af48006080202d01ab80803008009231e56a080540800c7768ce38804408f01df000050801c080033b01ed68801a4312e4001008000b3041b2c800c04f0440006025d40003e0c880c00280807f87005b2c80540800c6d0abd44804270a8c8003e0b9d32100000480820800f2900c0788024,
  0x4f08a800260868f400840800e8724424480c0339e5c002e5b4928000202e4b4002865007c001e080d5f50002588014895030002816a3a00012082edff000054805448d8540026080002508001c12ffd2900480800fa3001988801608073f30004bc809e080015d0242f0805a0801f85001bec80ee08fe8001a6bf43bc009401d13c033204f4a8013c08001eb0197708006080183b01316480d48f16c40028021024009815592c00c4080013701728c809008004ff04f05c800e0801693000e988052a53804003008027ef000c8480148a8d3400243a8f34002408003c75bbf9480760803ab7003150803c10ed38002a08043a9007e54801208358af0004e08018080018d0131d0804207cd7c0038108ff400dc680afc006c08001d30ecea4806008005570143dc8020289c0400180d6b94002e3b3ee0007808000fb014cd083a4,
  0x800a310bac048006080032b0eb508802414af1000103bae7000900807b5f015a5080600805ddd005cd080026332bc004e0800eb9134930801808047e100056080400610e00024ae04c800124ae62c00a8080007108004c1062cdd06381259cc00460319f801460800f4f001984800c080006508004cf04694d001c08cd3c3000054803e080238f085390802a080c88f002ffc801607d9700006067b9c0032b88da0005201ebc4003e0800115cec9c08030ae82a00006080166d1b5f5c802e02f718005a27d4940044068fb40016080060d0771308056081565b0003ac8022431ee0003606a3a40002059dd00004080035900e0b8803602f4fc0054274fec001491ab0c002a01e90800221a14bc0794082942f0003148052bfffb800020802db5003484805a0800eb705e6d08028080958f00ae0080d8080227500a2f080ce11baec002e,
  0x1250c800940800097021840c20a083550d0000cc800207e088003a01d9040014ca377400523cac6800140800c731807c080600801727002300805e08002bd3d39a4802c080ceb700028c802246dd4801a075315800c40af0e0025276691401aa0da7a80006080d4ab0008ac8050bd31fc00c008004cd006224802a0f8be80078055aa8001c907bc0006e019e5c00c608000ef1021888078086d3190000288028080650b0174a8802602e7cc00a6080041b009c0080f60800623003bc4800e098c68003a080179b016b3c8002063280007e082b0af00006480b801a244005491d1e4000e0800be9002150801008025f702f4f080500e98d0000c6f76d8024c0491e0011a08062ad00049c802a0362c800161694c40032084a73500006880e20803dcf000a8c800e0800d8151557880400873b7d0000a8809c0800edb018ed08116,
  0x25f44002626fba00084303c980094080004f05d150830208004cf05346480540802c9f0014cc8006655d780010080087111e5d8803608003590cc054801e080150500bdf08036337614009c0800139028ddc803e47d5b0012045aeb000ac0801fd30c7a88819a0c9c34003429d59400240802a83001d1c800e4d16e800e2046aac00860800fd300ba9880e2080023306672c801e08002f91ae6f8800e0800d8700336480843f5314003a0ef310003c08009490122e8800808036ad059fd8804e0805e27003fec80a20f4fd802740800f47005b8080920806629000c04810093948c00e603025000640bba5800480835335000558807a080139d0011a4803a0f5d9001f4080236b01014881de0800107087a148008129a3c00184a596c003407fa040030080033502a62480240801c8d00c36c8020035b4c008e01a5800026d006240066,
  0x800293012ebc80040800ad902d8c4807406dd440036058f400040080195b03a440801e6e2884001e08162350000a880020820a3b000514803608017cb001148810c084155b0000c0800c080035f03c01880ba0800fd34cebf48048082af5b0004bc806008054a900072c80ae2350f80008090b29b0000288160c8932800260804fd90360c48310080bb2d00611481863f6e40004244730c003252122800480800eb1002368806ab4eb2c000c0800d8534b9e4800e01dbc000764f997400080805bb1011b84802203510000381d0a100072080164f05efe4802e7d2e900294ac6db8003008002cf0589c8800ebf1e5c00480da9cc00360808ef700193080460804bb3005f9481a00801c2b000de4803a080002b0a761080420a65c7500000c802c080074f00bbcc801e0f7928007e131a2c015a0802ecd03d81880c80803ba50008a8813e08000fb055f2480100461dc0048,
  0x8070ab002d1880a208000a7772f2c802c08075bb00083c8184025f74003c0806fcd01c2fc80f8021d04003a045f180002080006d02c9fc80400800b57001fd4815e0801bd10179c8833008003599143f880285854080044081c3430004d080460800dcd00135c8042048900014608056d5000604801e5ab158003c03a34000820801e4d001c5c819a2f5e68000a0800d13665544801e080003b080017b0897d900120800a39003054800e080041900c308800a8db3940038034d840006030788003ac42f9c00d2084d7b3000090803e0801bbf001a4480822d801000500803577009a30805a080103d003284824a0f7ff8033e0801607001dec808a0800455005a98814e04ca64014608114b900065080360800445d4df44802808007570387b4803221a87000820b67540006080108703780080069ab57c004e084e721000108803008018eb0406c8803208d11c00283aa3040014,
  0x78c1740012080016f047748809ed2a9e4000408003b3bb070480020803a51000940809408002cf004fc8801e080b0e1000264801402693c004c080202d002064805a08023c50006a88020cc5b780184081d200024080102100988885fa08003f51194e4800607b4f8000e0b9354002e0c7ce00012020dfc00200800cc703f03480ee0800eb90011a080600801ad5024660801a0800ac1029644800a08601ff000078801e0813a2d003264803e080010703ee60804c0800067031608802001b8c8000c080c473000650801e08024790015c48076019b18006c0804ac5020af081080810d3f004c2080481fb6f0000e0820c450001948036080325d000ab8803c20a7700096d3046c00fc07e71c01f820dd3c01860d6730047a35011c00060807bc70039d0800c1180a800280dc158001208000df020f1c80120ef28000060829983000084801e080410b00b1d88018,
  0x802d710005948090080083300573c801e08002f900c9f0802a01cc74002416df64004a0845cfd0002c080060dd23400580dba8c000c080064123526c8054100008908f7fc80900801999025df480320803b7b00fbc08034953148002ac12c9c001a08014e3079510804c019908005071a80800400800cc70033d8808c080149f01a080802e8ba46c0008080b4430039ac8016dab4580006090894001249db980002080094309851c8016586db8008c08003a9080042d005bd100ac080079d010cc880562c4494041a08004b10201988156080d973001774834e0ee0300010087243d000030801410cf28003a064a4c003001a70c00267bfd480004080030501c680801a080741500424c800a10daa800240801df9002010805a166cbc007e7a364000140811bfd0018388028080886100a84880540c1fe00036080058f0531e48098080141b018fec80ac,
  0x80b9b70007b0801a0802e03000cac80287460ac002c0c6cd75000004805408085ff0005a4804e0803f3d001310803c080010f08fd68801ecb75140018034a1400580400a4007a938ae800100800a9911b548800c08008dd564570804411b318002845a5d8002c08013070034c0801208000e9040454801e092a283000020808a0807277008bc48018080c665000164802e02094000080de97000180800c95021a00806092f9c000340805e9f02659880360804fdb00048c8024080006b0a6eb483c20809e001b4080821f000d08824e0bfd3e50000048006080085d35f21080100c4770006c08009050b2968802c0800853206140801001a6a000142edde80084348410008a08be4c004008000a7080013d01adb500b6034690000a12fbdc0012080777100eec8801e102f9c00120801cb508d01880e0045c08049208139870000bc81c017f67c00f8080a21300071c801c,
  0xf85e0002009ac32f00002080becbd27c002408363a100021c800c4aafe4006e0c3f58005a302164002ecc1128000e08002ef31371480128e88980046033fcc003e25a470000a0ace3c00249467ac011c080064101dddc80ee124da0002606c434002e08004fd02f3588030080e4b500550881c84db78805ea0805e73004804802a0876a47000020804698b8fc002c1d46bc00420334180004197a90006031a19000260802ea30507a4801608000d38dd7e8800e076064000a073c38002008001cd100bf8800a83007c00481dafe4007807cb84001ab3cf00002408016db036098807208019c702f99c8004080227508e3ec80c8598f84004208008710029a880e8080f03500016880b40800b8d00ca80806c02dd38003c3d8390002c1c6fa8004208008bd02a524823e080722f001ae885c4,
  0x3a95dc00240800f0b27ca84809a7ff1880054da96d0008a0802c9f07b3cc808c06b6fc0016080149f3348a880262c4fac00363b69c000a0080092500a08081aa080135722923c8098080fed7004d54816025481400740800a7f09f2a4804608282f70002588044080357d04a2c08024133108007808097b100a4088024061e4000ea6e527403660800fd154a0a081a462f578000608003d741846c80340809f7300318c8026a957b8001ec87f1c0022080789500b268801a027844003a34e9900024d864f800243b6fa0004e08b5e49000054800208008210e36c080a80a52b0006008e4f3d00007080a60808bfd001a7c802a080b04b00327080120e4534007205e3c805aea5ccbc020a080e3c90001b880160800af100207c80442815540052187d40002a0800b030036848006080065b852d2080360801a2d02ed1c8060189804002a,
  0x80004908003710314e9014a08001754e4cec80140806b4101403c80360803001058d008042081b69700049c80f408003d1018744801a02aee0011a06f23c037603b340004204271400b0080093514959c80466fe730004a17ddcc00180800d8147f05c80480810e6500042480c608002a52748d0802e0aa43c00fe7c2448000c080039700f2808016125e74000c0804393003f24801e0800a9f006f00807e080f8050017ac801208003371412a080367608b40128637dbc00100800b8900153c80f6085cc801c4747190038e1a234400449c737c000c08361db0001c4804c08000ef04cc1480140800da30052ac80820800257ad3970806008000b5056f708044172d080070080023b412f38801e08242e100036c803208022a3006a78805e01be6402a8080b46b0001c48010080018d080078b00c78d000813659400585edcc400200802027005f44801c08008ef01b95480b40800c4109fc548044,
  0x80033b03f180803c08006a300e778800608005a703cfe4841a0800dfd001b18801808018372625d8800c055980004a08011c300104c805a0fb8a8007869d4d8003608038350007b480063fe390006004f9f000248fe828005e8ecdac01340301cc002a080312d00b8d080244abf28005408001f7014ba080ae01f6b401d232a360013e0c8a24007a080483d006f50801008052b1001b30800c080fcc5000c1880480800d0306ee68804415f3a0002e1146fc06ce080092503630880300801bef00d358801608003b360b2ec802c080029500d2c4806c03574c001208002f52a32f8803a09f414002ab72a00000e02cdf4009c08004bd23e9fc80c602a2e0013008001251fc2c0805005e8200012097a50500001480340a09d4008408000a308223c8024080465d00f294800208000bf08000e549fc41002e1cffec000c087769900003c807809afec005a,
  0x25b034003608413b3000088801c88e720003c196f9800300800071080015b2334a90002080268f0028948042080065b010340802a0900c8d000014801e13e2f0004808971e30000e0803a080120d03483c807219f6f8003208012df09f784803a02c370001408005fb0941988046096ef8900000c80921c1978008e080020b08006ad00ede50014096f207000014801803ae5c001c08886c0066080015107c620804e0836b2900059481a440097400e624c01001f2080049d0054c4830c04b33400a8313a74000602052800106835f8004e6549cc000608002f909f7b080140995a8004e081a0b900154c801608efe000440810a0f00012880820802b8d036294803e08000c7047b188004722670003e08000830653ec80820809ce3000c308018170ee0005408004b1a0b1388056080050900e3cc80e2078d980300141dc800c2080300d0006ec807008043250050348012,
  0x2af0f800129367fc0006073bc800180806e3b00128880040800301008fa0806207d12c0118022bb4003c487c2c06b645e76800820801271000edc807a257fb00004037f98006e0804d83005c3c80300800ed1002a3480420e1ba8005e101e74000c39be5c0036080098f004338802408000b5075900801aaa1eb400361cae60001c08026ad0cb92880c6080092304b8ac801e08266570001e0800c080161b00b53880080800509036f8880160803ec5007be4804e0800869007cb0800208001af204c2c802e0800815009e108036019a34003e74c60800126942640006060ed800700800397018df8816813873804fe0803c5303d49483c008014450121bc804a0804be30019588042080050308008f5003bd5000601bce8003caa3ff0001c080006d08c8c8801e17e35c005c035554001c0e316c001a08006c593cea8802201fe9c0008,
  0xcedfe0000c6344a80072081e44b00188c842a08019790296d0827801a66000104f44000042061104000e0620e00034065568001808140350002b88006034a940032044368003c080144520c7e0802a080b11f00179c80160e92e000a8080175d219f9080bc064ca80004081bd9d000e70801a08012cd14f0148028080113901f6bc802c0913e8b00002c80060801145046d98803608a7e1900003480460800f5b004170806c080151702ab8885fc55c0600030084bdd500008080ca087054005402319c0042080011508b140800e65c7440028080015d08006fb016435002a029400003c08002230b8c6880480800925005bc880560801da518436c802823e794002c029e4c00240465d400a008001cd01a2a4801e5738a0005c0800f950a90d8800c08055b70047b0802a26d9bc01fc0801c3304d8bc804e080006b4398d88026419b1c00240801a3f01e70c8006,
  0x3dc848003608151c300036c800c0ddafc004a618dd0002208037ab0030cc807e081de670000908092340f84001002538c0072019c680024080095902e2c08018060d500012081cc130000cc821e099490029e099793300002480144846f4001c05298c00420800e7d002310803e08001b70aa08c801c15b7b400240800cf1166a0480900804b1f00ea54804a080013d0149e0801208b59ed00001480a008003d70047f4803003d0ec04d067fe4400b802f484002c080033504096c80405d4554003817260c001e7fdb4802a408d0c0010e080b1b30001d4800605cf58009808002bd00b2b8802e08002654ff9148024080037701d094801a0e1d700082226f14001e0802d3b01f590803c080f26900016880120800a2105057480061deb78004e0800e2701cd9480060804ed7014d00801a08030bf0025f4801e0827bbf0000d080122387a40006,
  0xe6fc400380802c930077748666080317f013d788006080476f002bb4801c082092900018c805c12eccc00040802195009474802408012b52c598c80140800c9500227c801808031ed0021dc807c080815300051c80300a7ae4007813679400306f26f400360711f000e408018d1002238803e06091c002e08001b10cc2d0800e090ea4000c080157f000c148064080014b0d8f3c8018c7dcf40006080092b001f388024027330003e08009a9186fa4800c080051500e284809c0b9b04002a06dcf0031c19ef48028402bff002a00801a23005390807c01d2f800068b6ee4005a047e380038048a58000408000593ae0c0801808000fbd9d79080180a2f60001a08018ad004144807ec696b00006048ae401741f01fc00280800337018bac8024768f6c003208003010065c080100ded20004a03f82400540a160c002e,
  0x80003d0e5f308010080051702dc30802a091456b000024804444a55c004008045ad00144c80300801e0700555c807408000ef091ae480ba0825723000178801c08005fb00270081820801b6b11f05c803609d172d000010806cb22de8005810000430772c8802008008dd0098088048080011508001250384e9009c07a0000060510640034203d76c01ec080358d0261ec803a0800655163710809008043b5001350800c089ea4700004880180293b8002408a27550000c080180808441003bd0803c0842aab0000488018021018001e080c5770001d4802408001a303b90480ae01a53800bc0867193000190801608013f304113c806c08017cb000b7c8036080025f00cea0800865f390002817ea40007a0804efb015d0480ee021b7001dc0800b9301a27880064a938c00240800593a7c3bc80700800a93af5e64808403e4fc0018621cb40074ce08f4003008259f10000d4801c0805d6d0041dc80320809eb300ab688022,
  0x4147bc001e04ef90001e0aae1cd00000c800208011a10046f0802208064f10086f4801e080015b707af0801208006550089ac803e01d1b000420806dcd011e5480360800aa909a900804e04d30c008408020fb00707c802408010c902d17c80300cd7b17000004800a0532e0013808001f70ce6d08078080690101464081a61a83b400341004ac02700c5fdc01fa02de08005e082b53b0007d4801a08001b1034c2880300ada08003008007b5021ea88094696420002408024cb000f1880621f1984004208000ad05ce10804608080ad0001bc80660808d0d00ceb88014080006708002e303b15100940800337006af8803607e4d4002a04b31800dab93f3c005a080f8b7000f80822e08040a300805c803402b31400620979a5500002880be0809f4300396c83900800aa9001e24824608035a1005c10810e080bd5f001ddc8038080116f00517c8004144144006c080049d146814803808036b90031fc8042,
  0x800815b3ce888034028410001808010030075c0806008000831df1008108082386d00081080120800a2120ce148096080551b010560800615ef4c00140800d3f035e248126144c20000ad58cf401e80803fcd00080c829e08077ef009600804403ea8801ea08009a97ad33c80ae08a2b7d000048800601d364001a08016e100d478804047aa0801f408003e56439a080221a78dc00a20804a8f000dc8808c080008b02290080040eb908003e2164fc003c08009e3038d74800a0800223011490800249826c001608004c726a3c0801209d64c700000c800808008db002cec807001aa9c008008002c500aba480302c762c003c08005f300485c81080830f83000134815409af5c03f2081e38f000e48800a4edee4014c61598c01e40800cfb21a7f48020216a24003a08005db0e17508006082183f0000cc80723d782000840841ce700016880080807b8b000a58804c73c6500072,
  0x8000d301a0bc817e3e6a3000300bf9100024955458003824228800060815f2b00010480d655d9a00024259ab80170080158300dcb8802a181ec40066086f2fb0001a8803003ecd8006c080327b02a82080221169c400da080005308000612d8139001c8d5b500006080227f002694800e5a0ce800a0080007f08001b103d039008c08027b30b3890805a23129c008408099ad000bcc80160800841044b9880c083a8b800783a2ee800420800061080007f03d55500020800ffd0013f0801208067cd0015f4801e1fdfb000480b786000300800c0701b940803c2e574804ec0800a97cd249083ba08bd63100002c80368952d000420800ddb02914c8076072c600014d99c28000a04ad24000c12236400440801127005434804e0805aa9010d38801c30b67000063b3d84002c07031c0006100f00001c08074a70003a880249d84800014,
  0x2c7c40082019a70023c041e48000632b234003c080074500664480b880436c018c226e2402ee4771b000ae0805f3b00d02c819e63844800680801733003718800a0821ac00320801f670029b080660f635c001010818c000208ae283000080806046edc0000a098b9f500000c801a080348b00ada88006080094d37256c806c0a19540286080003d080009509055900d813cab80020032ea8004260b194000c1e521c001c1d18dc0002cb854000660815fd30001ac8010a3d6dc000208000471f3b50801e876784001c080312100f84c80380260b4003c276a7c015a0803d190003c081080803e6303b4f080f0b4207001a4083f88001a080329f000fdc800414408400260801e7118f70080069804ac00660801de10086d8806c0803bd7000b3080960802dc5000af480340a2954001e080006d03e580834a,
  0xfc5800396cfe12c000a02ab40000208c62e900001480822e9a28000e01c064003a0a92a800063e68d40020080444b00178480280894c030000b48054080b93b000f84806e080071f065548801c08059d10005d080420878c2f000024801a1977280088080fe050009d8800e080041b57403c80a82754bc00c614f050003a67c374002a0800e7d0118c8803e080019100bccc804c0800d3d00b1b480721ae2f0000c080277f0c15d8803c083a4390000c080606d3f80015809b3e930000108376080e851000564836e01e86800543b2f600010080004f08000b307bb41009808008830147d080220803c35054474801e0803b530027908012080009703534c80240803ebf000c9c800e08192af002518800c08d0b000121a0dac000a8d2f58000808029a1000d48809408230b100018080240801c81170028801a0800dc903aebc80ac04820400143ea0c4013c08341c90000fc802c,
  0x80016708005cf00b85d002c0800bb92d9374802e4f1388004206a77c004a080031300a9a08024ba16580004080006d08002f906993100202aef90000c08065f3000e1880480800af30045088190b04b280024633e40001808000b59c2cd08036080108703f6e4800c08121250004748032265d6800220864d7d00008480143d720c00760800199121b90805a08016f700d8fc812e080c1010004408706080b14d002e74801204c3b0003203a00c00480803611000b6c804e17cf00003076ac60002a09280c3000014802a0805a1f00414880be080dc930032ac80140804963001bd480520800fe902fd3080ce08027c1000b5480483e3dc4001c08015b50366b48030113754002408011a51478ac80444a2e440030bea83400344449e400240806f3d007f5c802a9edd380008b65588005a082e8b900022c800a4b1ce000240802c770010c880069016a400c808003b3003d7c85be,
  0x1c944400b40804f8102615c8024084708f00004c80160800cf1021e5880ae0818955000dec8006b3ce5000a86c8640001465198800040801f4b130590800810ae0001180800be10375f08068080049d00e3008088080116f013fb080720808dad012b34801a0801dd71914c880364630e40054081de850000c480ba02a5900252080a585000164806a08164390000d8805a08002770174cc826c747be4014412383c0028080187d1ccaac802a0aeba0000c391d28002a04a154001a08001190800347013881005808120df000150801a08006f70034548028270594001e0800685727710803c034db8001e0810c1f003fe4810211d738006c08000651ed98080ea0801cf300141c80c680a1e00042166e840002080421f0013d8804e0bd6f73000004801002e38c0008a26574001608000c71642e080b416f8d8004a0f220c019e15627801c8330de80316,
  0x8005ad534dc8802008008e913c1d8802e080c9eb00078c801401d8cc005e08fec8900001880260448cc0028128c340134080077901bd9c800408648b900024c80200cbd1400240800c0b1f5fa4800c080013702ab8c806622732000f4080047f012ca88092240d7c06ca0801c7300b280802a64bf9c003c080013904e57c8018a12b6c006608842800727ec7bc00140800e9b0bc5c4800608001f30726a08052bbb03c0032028d380042486c0400342f4dec0020080828501175c806c0800f47002c2480b40800259011abc8012cbce78004208e124002e0800061062868800203b6fc00280802f6f003dec807a08cb60006c0393f800761539fc0054080031d098ab48348089efb900002482e809816c00980ed3140054042c2c0220080051b14550c800c031d1c008c080010708003a906997500160800043096360802002abe000c6,
  0x1d7790006008004fd1be090802201b66c001e15d770001e080244d0b3964800e0806a75001f48801e071c5c00180b6e940064080183503912c80f208002bd932c6080401c9fe000200e3620000a080193100d32c803e08064f1006d308034080006b03214881b20259e404440814db50003d480b212e208003e1862bc00ac080eabb00150c80144e7054001008002651e6a14801e080f4a3000180803c08022f7007728801a0cc1cc002408004090111ac801e080c46f007850801e01cda40064770a24005a08018fd0125e880802b5a58007008022910092b8814008003fd005a28802208149d500018c80120417f0000608193df000174803e0818659001838800c0807e35000c508118080ee4f001200843a2eefbc002408003710320148052080103f004320800208027af0005cc80820808fd50004c8805a080010d08001a503d9ed0032084576f00008080c4080006d3c48a880d40303b0001c,
  0x80005308001f70fdd4101620302ac004a04b03800160800ab501ac34801248e4a800140800a1f42cb50802ac24a84000a080fb7500070880264cb2a4004208002870118e8831e1077d4010c08000d31cdbbc802a0f141003c20810e71002654806a08383b7000078801408005270084d0801c237c4800240801ebb0f97b08062080fb7d00089c806c2e5cd400120c163000be0805a2f00027c8048080007f0800161036dbd408c18000078e303c80044df604005008011c500223c802208003550348c080e001c180000cce3468001008b6f4700007880080800071039068800c01f9a000ac03e8380074080be1500052080c4025278010802e3c80050551bb800ea08034f103d714838e080c5a70006d88032148844001008145f9002d24808c4a7304004c0800c070b4e7c80129f2ca000e408001f36db258803e0720bc021408007db020e4480060b1468002c,
  0x80655f001e84801208003550088f880420801d2106f954803e084aa800122a674c0042080364f00067080061e512c005a0800fb300e51080a812938001ea080c047000bc480060802011004b60808c9e3698002ea22f4c033608004a900e34082540805d4f00560880ae080067f002cd4800a080058f0b46a88044082ec3f000320803408007d301de6880de080010d080042701fdad00ae3a95600024080286701ad7880080800a6f006b78801c080085d00843080202207b0001208044ab005924801c1ad354007437b4e40072080019903e3a8803c080007104433080480e61e0002804317000144554e8000408004cf26532080b00800059331940807c0802a65007ba880aa1b825402f40800e7d050d5c81fc0800709036564805c08017f3023c448040080040f0094ec80140800b2902f35c800401a94c001e100000d9b04f080ce080015d08005c9019cad0076080b2d3004e7880260806c9701115c80700a2f30900000c813e,
  0x80170f004df881a4080007f0e11408336148c6c0498080cf3700014c803408021b301f554800e0800ae50753e0803a08038e300c1a4800c0639e40050288224001008000e3090e3480aa40f8800052080080f003c0c80023531b80058086b51f00004880242800003b54ae0801a080b9a70001e4801e08002cf29fcf0803c08017950cd35880100820c800129c2f6400020803b45001450808208015bb03c5dc8018040c44005a0202f80030080ebab0001088020080008308000a3056649003a9c15b4003209cc10007608012cd07de74803c4998b4000c0814e4300018c8026080012500de08807004570800d809a668000c6415e0000e02048c004e9e525800582f4a680318080341b03d30883e40800a619e3e8080200f5b40000c030b68005a08000e30800185038765001682936802400801433002328800202058400240709dc0006080dd23002150800a,
  0xb85ae0001226b8cc002408001df01e1ec800208111eb000f50803ab64174000c08002e301e744812208002ab00cb2081200910c5300002080160805803019d3480080805f770034b480462563f800060800823025df480680870b0d0000448046080003d08003591470910006080152902526c80fe520d68000c0830b4b0000508070214ef00084080503f00040882580355c800ae0800577c8e8b4800e0a1b0000a802e6d00130b732d0057608003b915564c8002080bd590001a0801008005cb012fc08002036674006608017c9004b70805406b818001808028c10bce88801c0800029223da08008080008b08004a901b0b1001e0e9a44002a08008e1044d40800c860878001029da080078054b5800020955525000014807808024df0017d4801208004e1029d80800a0803f5f0048cc80060454e0000e10b3ac000458605c000c080c937001fd480120800d8b00d50080620803f59000eec805a,
  0x1e4f90000a08004cd0380c4808c0b996c00106a1de40060035184001e08002930800373006f7900c8a717a8000a39a34400380b633c000a08001c1108ba0801201e42c0168080277f0161f4803e0569f0003a0947f4f00000c800e8e87a000840806ff5007f28800408139870001b081c80803dc1000600824e08009d90126a48196080061115f88880c86e68880232194ebc003008058d50019148032080103d023780804ed9f67c00220832c5f000060801a02f624005408032ad00dc4c802808005db002a54801208002cf1fce30801e080f13d00030c8032080009d05b310806608002bd01a8848006cb5508004c3ab0c0006008001fd009d80800e090c03700001c80c60d68c80066080dcc7001384806c080135700136c8094080b3870048e4800e6813d0009c0804c8d002198807c080dc99000240842208087850003ec83cc9aeb8c0012086c35b0001c080463da5d4002a,
  0x819bad000f6c806e080ecc900021880460800ac10026c48072083419f0001f88260080074f01fb588018080033d00770880400374b8000eab9734001008093a7008db4802a08007130080e8808c195b900028080ce65001fe080302392800024080f941002a48839e08001eb02194480660801b41004430802e2c9d24000c08011ab013b3c800e080106901a620802405291800940800b030d99b08054a3624801ca03b3e400fc0f2ca40028081005d0002f4801408015cd0012748058b3a27c0032080230300b81080720800269046b64807608002b3015660801a12bcec004c10c1f4001808013c30013bc801e08005a7020718801408007bb07b9408046261ce40042b3cdf000b00807dd5000730803a0803b21029d3c801a0811b670012388040032ad8000208001070800137042a7d01c60819fd3000588800803b04800522008a4000825aee4002e08029bf03caf88056541d74031e,
  0x35b7cc00281f6404000e082beb90000e8806a038874002c083aa8300052c8096085c60002e3143f400140a0bb4f000014806463719400360803841000408803c080055100b37080600800eb10020d08170080bfe1001790805a080c49d00187c800408009ad066504825a7216a0003008018ad0a1f80811808000bf021c30832608055c90035b48034082111900012c818e08003290800773004a81003408002a108003fb00c2890014080429104a8d0807c0802dc70038588018c357d8005608a80c002208037f1001d5880200807e4300020880b80801d9f001188805414ef8000140815c7d0020d8800a08020c5019d1c801a94a6900006083162500006480360810d270002788028080046305b8188072080179f0024b4803c02744403da152848035a0d418c001c090eac00360801ce10aa76080060cfef4008a080011b09f840800c77ab28006228ca8c000c0800ffb1df3bc8012080675b0061e8800a,
  0x80184d1f4bd8809a04ea7400189a60bc003813a89c002401ca9c000408010b100e3c4805408069890037a480ce08003d10583d0809c07f718042c19c10000521f94dc007e080636d000960801e08002dd01f2848012041d0000d813305000381c5ca0000408028ed01225880b0174e68008e0801aa7000d14826a0801af307fff8805a08028bb001644803e081254b002f68800c080028301da40809008034e10471e080280800119015c90802a080003b12b7cc804a3e05d8000a37dd9c0062047bf0000a08034450054b4800809af4c00667b8c6000300804ccd000640804e03698c002a080008b067bb0801e8731c4000408000ad08298c80380827bc003a08435d9000108801408000e90800101030081002a9b5b2c001e0804135038f9080d008001a500c330812c01aad8041a080e6ab001104825a0d8130001250d3d400222ca4380062,
  0x545f70006e04ef9400066e58e8001c304c500014065bd8000c08003fdc4d0b0801801b6a0004c0508980012080082162dd2c8084db2acc006808093c7000f4c801c020d840008080154100330480deac4af8004808004190153f880bea1fed40036082a10001a0920743000044803c0800751010f648078aa2d44007608003ad1ad5e88110080384b000db880a004609801d408001f7018900816e080019909d6ec811c0d576c025602724000320801b4701331c81660800d0f024ff0800e080179500200c806408011e70042b4800c02e49400380cd85c000c1a155c00a846cb340058021bac0032080028d0151d88006080199900ab5c800a08462d900004880060e3904000208047e101abe880421b755c0106893e38000208a126900001c800c08005810199e4804c0815683001284802c0813561000124821c080280304ed6c8096,
  0xcb9700066447bf4005c224cec00460809557000cc080620808ac1000e74800a87e718003e078a4c004c08067cd0027e480aa2e4b00002a08035400840802273004b74805a0857b5f0001108084082e42700024881e60f9574056e1ee4c0004e07eabc001ec6a6c800181dd49800500800fb34129d88058946c6800540879b3d0000c080140801f670007d88042092d0c9000014804e080543b002a6880360a64bc00700805707003954804e0468f00060080098f005a30801e03b99400060803a1f002118805a02bdac001e08002ab010ae88056126524000408003592181b4802c0861ebf00004c8078081434b001a5c809a080aa800025f79bc0046081a65f00040880240800185021b10804e0818e9b00192c81d00802beb051a3c804208044a1012b30862e04923c0018080025122f71c800608011c30822a8808651fa64004008020ef00165c807e,
  0x80079f0029e88072022fa4011a080188508c19083c00803ba70020d080de102e04015008005cf809154803c080064900417c80744490540022081746b000cf0800e0800b233c0c7c800c073d54003015cc74000c08018eb0025f4800a27357000ba080008911e98c8036071af0000e21608c007e0802e85009b4880283886380056080db550004c480780a0b3e1000014805a0800355014f788048080040f08004c100677900126aa0cc000c023f54001208016eb000a288012081eef90005548078080152907d8dc800a7676a0002007f3a000480869b5700011080a608072a300c03c8002080033d080048b005c810118080006508001f7063e7100a8080019910080085900800083080013309dea101b6080169305f47480181891b4002e036a380008047a08000408013eb24e8508050c06d30002e08008ad001f14805a080016100efa08024021f18004e21858c002a0800b5d0286f880c22e768c000a,
  0x801e130a255880360865bc000e0800e5918f52080902040800030d1dee0004e1b04c40070080236b02187c8054080281f01023c8026101e30003008a856500005080045ec00801580806449022af8807201c144000a7b82e00066080cc590011ac800808023f307999c801003b334006e023158009a8198dc000208005fb7a14f0802208033c1004464804208001cfacdb98801a08855cd0001048016095c2210000188122080020b04a6ec811a080009d080042d03875102d60b291c00660804417005f68813e051f7c022e8f72e000600806a6900022080a60807895002634804e68a288000603b01c000ec4ad70000a08131dd00054c800c08011591524e4803601bfd80032701fbc005e0de0d800065cb1f4001a09898ab000028805408016a92468908030081ff8d0000d080820808c3b0006b4805008001f300d6cc804604d220001e0802a01067f8c80de,
  0x8003e5003c88801c084b46300003080c802920000420801ec10137fc80040219cc00301e8fac004408151cd0003a48046080004f0c0000802a08003f1016314826022f55c00cca976fc01840804b1300fe4c80440800293054c44809c129f8c000405211c0060080413500aa1c80e022a57c0024020fa400e416eafc012c1dc404001608006470321f08080cdbf50007e02aa84001805273c012408d4bc001e080076d01bb4080900235e000de02a8dc00de3f3588003807e598001606cc3c000e02153000040805d6d009438805a1092cc002a080004f40c860806c62b0c800020800d1f005924804803ebe4007e0800f6b00329880040800be911e4d08012022e84001e080c763003750803e0d3e940052079710007478efd800364bdc0c00b4080629500103483d0080008901d7cc8276,
  0x622338005a080ac9d000804803e0804c33007a788012080115f0013fc801e080570501e8188034080052701fbf0800e767ca4003408174a1001644803c0800649b15274800208501050002f0800a492c9c00120feda8006c080003b063300804a08004e100367c806a0ab76800382b4368004c08006f112aa7081220800e4b092e64820a9c7378024680788c004c0805ced005d0c80080206e4000408006d342b69480124ae818003204ed7c002a0802353003e6083b808007c300a59080f0080085902b3b0800608003130138e4800808000b501594c80600800a9f001de480760801ec700385880385e8ef8002a08001b7024964801808006df007e1c803c080016f2a721c8040082a743000144812608007db3939908024080a985002ec8838a081735f00066c805076af3c00220800c770131708038069e20004e0800b891b1e64805a01dcb0000c0801ddb0455f8803c08018d9001c4080181fecb00024,
  0x8005ad4722148022084a257000030803808014e7087500803a1118dc000e080bc3b0088f08060080d99f006290800c080b17f00c238801c0800e21005b2080ea0801d9900084c80b0080064d1a88f48018080922f0002ec80100801b3106cbac8020ac0abc008e08007b5007c80803204d62c003039d1a4023e0800acfbf58c08212062314012a080147503aa8882ae07e56c00540f457c0024a8529400541902ec0010080434f041b5c802474c01c0062059248002409310ef000020807008002e3ca9680800e080049d01522c800a08002ef08005db005011001808000250f7c20801e080267b0152dc800c0543e4000208008bf1b4c1880240800c5f001780802e0800b23001ee480141664a4006a0804dc903cca881740800bdd0015c082364740f4051a01a6a0001a0600f400f40800281287cdc805004dd04002883709c001a4aace0001e08010f1003494803c0516bc0052,
  0x80002b86f48482580895bc023a0802f270279c0803008122470020a080062084f4000e08011ef018748801e08082d5000f94800c180c0400300801fe1079c3c8090080112d195efc828008080770010ec800208019cf002b60801c068b080008080022d8027a8802208010af0066fc8024080dd87000294802c1472cc0028060bac0024080006baf413c81d40801fff00d3748296080e17100147880fc0800d79005930800c0800a7f014468801c0801ec1081480803808006110046708034080504700ddb8800205c4c4007608046d301f3388032957acc003c387fd40004080288101cc2c800601bbe800440800eb7001e40801048dc200014080004f0f0c88802404d5d000640800e6b011d7884be0800dcd03847481a81f7d0c009803f8cc001cc4928400062ab808006c08005cf003db0809608018d91313f4803008021f5030c3c800208054c50004c0803429bb1800262abd44006c,
  0x80015b15f66c800c0800251080064900b1b5032608001df034de080420825a4000a4df95800300808a3500094880080803bb701f928803a137154001a08008bd0025f0810e0861307000044807e0801c3d00ffc88036073f5400420800a670015b880c0054de800a20802cb300edac80c4080052f0391d4800e9c958000640e79a80018084d52d0000d8806e08019a91c229c806421af1400060526c80032080e1350040cc81d2028d700048568140005c080010d08006d9011db9004e081341d001f6c81f20805beb000578803a06f6fc01b25a76f00120080c7310019f08126080db85002504802236d320000c08000b58201b8804806cdc80024180db0000208009e375b714804608000bf0800167237c610030489a80002a080009d08001017e9ec500720800af10c22388024747c00000c0e5068003e374aac00460805aef00bb20800e0b56cc000a0800dc9009c30802008038410205d08046,
  0x805071020db4808608000a303c6f88072020644026208001fd60ef7080b661709c005801a364005c0801615029e3c800c0ebf340114099d4c019608195ef000090808c080491f00bcd881a208028ed05fe5c80c00f53640018080dd890003cc8032080aaab0002e0800608001a50408ac803c0660340076080a673000cf0800608000c7019bfc803208005ab0166008066035b9c00a0173acc00660800161020e088042032cac0054080cd5b00023480c842d904034e08007b50d3850800408003350a1988806608004451c08fc806ed63f60002408003738b4ea8805203df5c00080800de700869c80640800071040e0c806208004bd0098188066022f9c00f40800737006a74819a0a585ad00001080420209cc0174025d8400ac02d81c00541cb6fc006611aeb80018080c3d3006af880180828bc500064880ae4a45f4001e1a3e80005608046f90003ec80e8,
  0x10fa9800900802b4f05c4e880240987e31000010806a506eec00300806155001344805a956fe8003e07c33404f00817891000aec8036033de001c808031c30053d080020cb6740018080438b0363c4805851bc34001a08018ad0292788016080014b68e50c800e2d20900082080b25b005754804a100004355844880100b04180012216c0c001a0804b1f0039208022a959e4007a0800095080045d02c7e900547e36800036039efc00dc08064390008dc800210000b3076168802408004690282d080f0080155f068fb08112080138100b99480e408029a103884480a204a700036c043f08041008069d30006b88066080c2cf000dcc8042546a580004080028305e3b080200818a4f00013080120800a61111c5c8010080d12f00018c804208006fd75c6a88032053c24000408016330027e4803c08000a7136e0c801a0a0e70003601d884000404ebac00201519e4004c,
  0x805e85000c3c8056080102138bfb88018080036d06be2880300eada800400803577000738801811d8b80024080464502e9b08122080613900289480dc03c00c02180800aa908f2dc80cabee6900012081f6270000b480020801f01002048800608050c900a5bc800c9c359c00160801c99045e58806c972fc0039cb59cc801b608009c70dbc0cc0480800cf10024b4804a082628007e0c15255000004803a03fdf800260802fb300dfac807608001cd007d70801a0800e8f085d4481f003fda4019e080cf37000d808038048c10005e080047f12fb34801408102790003c4804e0834f090000708012091eb41000014801c08007ed9007d4800e081fe5b0006e88048080189b1f4cc880ee080545300ff6c805a765cd800b6350bcc0060080041b397d4480040e3d24003807266400ca0800095156cc081740800ef92a853880bc02a3e000060800d0100505481da1578a0010c080003508005110514c90008,
  0x80016703c0e88076081a95d0002948194080357d001714802208003ad0f501080ce1735c400721948100022080800b000ffc80120825a8300106881380809b2700031880440802c3900f910805e0802b3f08bbcc81b608043a9023c8883b6099571300001c80a827318400ac080836900cedc81c203801000081316e0000455cdb800140802a8b000a90800a02ccac003c0801327001524801408014590e245c8004386664000e0233a8003008010e70593f880120810051000994802416be3c002404a2cc00ca25dd300228080110b0043e081a00800a7f0a7c60801208001af08001eb09eb1d0052080013704ce7880b6080011506596c80120aac0800183ad138001ec7246c000a157b1800080804511001718807008005f3002b6880f808000e301845881a20800edb01b2c480c01b902400da080dbf700235080a854b42000de0b22640034554d240030052404000c,
  0x3e3368013608023330010bc8048527484017408007f70064a480ce4d07e800542d1340006a081051900044480740802353002624800601c138000a08200dd0000b4807a080e7dd00035081c803a6a00264517a98025008003e501e2e88006c58f2c0038259844007c08024fb00078c803e08142a90008488004020a000056080814300e72c802a0800a7b011b008016080009d033f9c80420808c0b0002d0807805a1e0005008003770c31408210083415100016080523101dc005a2f71c800365d70bc00260b25d0003a03b9ac000c3b072400480813649003f24801a5210c0002886475000bc080b9d1000478818a08069170002ac800607ac5800666c960c005c03907c0096080038b03b2e8800a13fcec00600803143002ba48066080051b080052700a1b9002a080015d05874c806210de70000a02b944005a8f05980020,
  0x8005d1007f8080cc08000a308001eb0df399000610953c023a080d7b3000708800c080380b007e3082ae0801237005f6c804807957c00cc1068ac0022080002b08698880240800853321240803208006a302f5348004080092f006ef4801a0800529ca0ca08046d1b89c000808912b900002c804802287c0072080007108001b7413bd1002208002cf0aa40c809808007277dc86c82ee0807991001e40809c1ffce8000c08008f51835f08010080d8bf000150801e0800bb70860ac805008030d1021ac4807e080032b237de88028091408500001880080814f570000e880340800cc702f01080e4080019103fbe88014092161b000040812a02af6c0036080005908000970f6481001208013bb00108c802a08012c126c4488044080e63f003b80801c021d68003c4f74f00018080009d19a520802c080013398b898822c0802d610041d080d85ba04000142ea2e800461000017cc252c807208008cb002da8802c080021d0079308054121cd800580d27080008,
  0x1e654003e0801997032b0080a81b87d001ce08274c900005c8006080c3070001d8801e08000fbad96cc80ea0805567000ff880460802be701e9e480380603ac000a080118d002b38801821b928017a3e81f4031a7fee300004088a355000048801808c89f9000018802a0518ac00120801003001020803c0c952800020800a210026548010080b465002274800e357e680060051428004625e93c00c60825f1f0003f0812809a3000342226054008e08186970001e0802a07b6cc0006080006d0800161396f01000208020a1002d8c803c08004930308548066080027705d1e8801008002e70e6dd880f007d9e8000e0887e410000ec803a022218000e02d7b401e6080011511fe40823a08006df44fda480160352e000060815b15000bc4802c01eac4000a04138800a8080035b035e088020080bff3007b28800c0802ff907c28080647f09c8006c08000671a34608030,
  0x8df1930000208040080026b08005fb01146100680805e570015d0800608011151d5da480400800e2135834480020801b9d016000801802ac5000460802b3d030b6480f608054e9033e8881ca08048970006348034080024b08002ef01cd95024e211940003008bf47f000020803a9d1b7400143c373c0040099edc0054057804008c0811f2d0000ec806a0803607000cf0804213509c00c80800f31209554808a08021fb0034d880420218ec017a080075135a91080e408001c901f79880d012a608000c08002d7094e30802c21d0a8006a080422300128480fe214e58001c08034e100183080240800a2100f6a88024080001114652081320802113003bc4808681d91002fe48da64011608010910ea598800a0800e9b289d6480d8022494003608001df01cab8803e080090507bfd480180476cc0010038004002c08041110035bc804e08000c702f9788274037410000c08002830063488014049c10003a,
  0x8003710d4514806009522c006608023f3077f4080120800c9d170ebc867e684360006c08011a5001608800807863800be08042c500174c800208029830085e8801c08011a711430080200809df10017c080900c9ce0000408072070011b8809008002c5007b78801a08431ad00007c802401fb7c00940800161106efc801aacc9a00024080850d002818805408001df08002e700a43100900800e7d1c3250800c08003d733b9c88078230e7800120a513400480274b4001e080059504c078800401a670005635990c002408003131771f4802802f6ac006e26fed000ae080139f0029b4803a0326a0044c0831369000218801e0804133000bb4802e6a7550000e77ee64000a0270c000f2086016f0000f4801e080263b024ca080184dc57000400800f0d00837080120802e330838ec846e08003d1026cd0800e08003e508004a300e7c500100814c810010ec803808003cb3c74a4804608000ef0124f8802c,
  0x80013911ade080600800dc704f4a0802c08f43d300006880340805ea500186080120803d970058a480240805f11001d34803608e24800380cde08004c08004090043808002082d4190000ac801608075d101809081140801ab10061f880ae9d9b8400e00840d8d0002fc81da378a18010004093800027b535400120806155018850801604068c003608004c708005b3003f19000e0fa7ec00100677ac001a547ec800480802221003e988030080325d0004d8801e080004307939cc016084e70006c46c008006c024060011a02dd5c02e417062400fcd65a3c018601efe000641b8058001a0800509107fa48022baff60010a080472f00236c819e0804ac501b2f08102081193f000154800c0800a971d3374800a08001910ee92080020801a35114a6c806a08003474e9738801208e99ab000024807e0800c250e4d9880180801e8f00334880840800cfb0077108044534398002e,
  0xcbf12c001c080755f0010bc80ba080137b0105c080d80803ee1000b70810402af2800600800d1f479848800c0800c070019d0801c08015170351d8807201d33401080ec79c005a0810a0f0003908122b12ec4007c08070bb00a7ac81e20801d7d012fb0821a08023ad00744c818e0449800046081003f000384800809182c0082b3cbe0001a519dcc00228e2618002a080332f000564808608003ad0bbdd88004080002908000430f5d01001e2bbf54007a100001f247bb0801c091d88005004ac48000c34de600054080f8590004588004429570003c255858000e08252df000094804e080357103e300804808028df08fbf080c0144d90000a0f8a3c006009e28c0068080321d003fbc80220805d170002e8803c06bd30012208989e90000f481ec2e057c01360807eeb0043f880080800337080034700a7c9002e0809ff500a1ac8104080124100be24816e92b64802ec,
  0x47ad4400c808016b5013cc4806a6f6810004a080338300a5ec80468be630000603e964000c0800d5501791c805008001cf0db9ac800a080011b033d38804a65b3f400100800d3f00326480540320ac00743c503c002a04d50000be080125302dcb480e60803c29002c988102080187d129e5481a4085ebc026a033fe8025e7bf004006408016550d923c80360800d871c177880140ddc800016080f77300021c800c60f09c004e0aa820002a080867d0005f4801e08095e30015f0800c08005db0028f88042080018d0102fc800c080009dcbc19c804408bdf4d000014803a080156b00252080420e9eec00b451294c00062758f800302e3c9800320801337054dcc80c008001bb20a5e4802808ecec000e021f6800a608016930086c480860800377390fa0800607e61c00580800065b7b28c801814be84006c0802429004ac48044021e740114,
  0x800805002dc8801c66c0c0000ca27f38001208011a502799c801402e48400900fe5b4008816608c00a2080078d1c360880b608014e729c4d48034af1ea400420c50d000120800fad0163a4803805e4bc01963e49f005b868e4a00030080312100270080260632a4006608013f90fca2880ac1800007c5775080440800185011ba880060801d3f042cc4800a0800abd002808800206287c006c0800eed00fe3c806005bdb4001808076730018ac802a08007db140708801c0802d0700147080180800f6b00822081288a19d001060800cb332c9f48050206da4009008000a301c94c801c08014d50199d4806608019ed00eac080da0e56cc001eb7e7d0003c074b18008a01f52c01900804d3300300c82d87d4a0400100800be1028b24801a0804b6d00ef60803408b609f0000488032d75ef400f0080037704027481fc08016450010a4804a086e78003a,
  0xb509e8021608008e900dde483360800c410037c0814a085d2db00028c839c0e449c00ac08000c115b45480847c9b3c002a020f40001a9507a4002a08003b30078f8803a40c6440002049240001008013df351c6080065955e400360803ebd02f478802408000d3012d20801e08004493191348006080c7ff001428801209cf90900000c802a8b6aa00078080005308000ad4038f1001e080062f0e345480c80800bb907b5d48034080191500beec80320800293038408800a0810e1d0000e4803c08047a5000b1c807e080110503d110801a4325bc00420a7af8002808004450245b8802a080f8d7000e0480f60803457012918803208adcf300001c802808051cb0059348032080329f000610804008001df01737080aa02b85c023a066b1804800804285004e28806402ade0002608010f1002e0c80120b5db000d008011ef155f70802a1936740002080040f1a1f3880162ebc540056cd9ba000b4,
  0x801981058834807e0365b000c6080049d5659048004030d5c009c174114003e0808ebd0002a880160803c6b009b4c801208040670035e8801208013d9026fc480ba198180020c12128801360800335005bec802408008f5001c2c81760836a4f000098807804787800186e6b48010602d4bc000e14f680006408021e90198a88006da5e9c00241cdacc001ec73b480078170ef800185f77c8000e5d3ae4006608014a101f720803408086d70003d880840801a17006330803808007510026c082740800d8500424881460423a4005a08011a5042b9884547ed4d000140801e2f06b1f88016075aec00382b9abc00222e519800240800dbd02d960807808002ef00d110805a036c54003e080035f019100804208002931280ec800c24df2400400800e3500588c803609da8a50000188006151c140024080016708005a700e04d001464738c0012,
  0x80157d00480480046ccaec0018084278b00020480500801d87003c74800a033678003808008e10331b8800c0814c5f000230801c0294d800020803ee100995c8064080015b0800185013f75001808da5c003808003a9025f948052080107900d0388240080258d0069a881761333fc00300800ddb00c094803c1f744400be080009708001076f7279015c08003b900477080fc0801e25016698802c0bfbc00036080336b00058480408e785c0044261704004e0800191080023b00a1b1000c03e87801980803071004f1881e405166000120800e6b00dc8c80080215540018097b58f00001c82740b870400481c12ec002035d2cc003a0802e0d00129080a2251c340042048918005008023f9003f98831e0802d4d004abc80ac546924004e0800517003dc8800c08001e7008160802a080149900c5f48002111338003602b18c005e080792b0013e0807e028be4003e086a18d0000c8819e,
  0x8019970614ac803c081c96d001a1c802a08009e335940081260804b85019af4803e01b5080168081a5610004888012997ff400240823f8d000304826a435b08007e08006cd0026cc840208003fd84a8988090064b9800b42319e0002408021dd006038804c04efc0001832061000060864ff10000b4800e080607900fcb8800a0812ec5000eac803602cfe8000c08000530883b0804a024bcc005e0803f6502a48080480519f000020806ee3003bbc801608000a305c040801808115550010508042494ebc00420800fad21df688078080ae67001ab88096584364006e0810327000af0801c0802b270015a8801e0bc544002001f4140066080195b043b10842c08002f934af08805808002f50f0dc8807e082cda100081c80180800295080032b00897d004a2895c802400ae27ed0000088082067794005a08140e90001b0804808000fb582780800c088ae8004e08598c700021c812cdb8bd40158,
  0x80069d0391c085ee0800b8908342c80240c470c7000004802e080074f2ae7c0800e02374c003ad899f000d40351b8001c410d30000603fc8400369fdab801b60e739c009808059ff00103c807e0800337008e40800c2245e8001630bff400480800b4700267c8014081ace1000094801c06ba24000205919800106fbd780080080035b030068811408003d7425b4080180803ad5002f90805e0d7d3c003008002cf0e2a0480ae080189d0189a88026aebfcc006c081da050001cc8304082c0f90008c4808a08001394b859882a0030a0803182b4178008c08083d50030b080720801079000df4800608016b500bce0801e08002691565d48042033fe000127165fc00280d1fdc000602b860003808083570046f0803a114534004a08011690036b880dc7101900008080281f042fe080285264d0004e0801a7b006c3c8038083aeb500011c801c,
  0x892abc00100ec49c001e082bf2100013880381e5b78003a09f493900000c803e0805455003d48803a02aec4000c082b97f00006c8054080321700b49c800c08524e100012c8026104c20006a02ad7401b808011c301d84c825e08002ef080031d0137e1008201b954001e0800b1b019320801e08006b9d0d4b480ea0807c190107d080f8082f4410005e0824c08031d5003db880e45a98c0002208003e5268e9c806e146d20002809458910000308012080191b00111c800c08066b9001854804201a01000201cdbd00094a1e09800060cc87c000608b290002c08d5dab000068801204609c007008085e10001d4805402883c00fc05d96c0048128a9c005077d8e400300801f49004984805808195a1000b9480060800061080008905d49900122975640024041e440074080399103adec804001ddb4009c087b72700005480fe030f400034080001d1141f8808c,
  0x80e4cd000c6c80721d6130001a0913840034080756b000d44804e0816fc9000258805a027d440030837414000e234988008a081980b00088480be080059908005d10038b901f208008bd0088448006194fe80042080002b249924807a0ebbd001c0080011b08001cf0816f100960808e750015cc80aa0c319000960800dbd32288c802a9ed0d0003c179c4800480803b03002a888054080582d0091608072080101f0024d4802803d9d40002b53408003a0800c6d00e124801a08002bd02ce00800c028f7800540800e2700f740803a081b36b0014f4803008096a90002948084080068336e87480621315a002340800653002d5882523ba3f4002260d41000480566400008315a9000100800577167430809624cf9c0150080022d0800593011f05005677535801840800b93107f108024080013d013cc88078b780e8003208005cb1b0af4803c0836cd900004480a8030e54003c,
  0x423840006049200003e08045af0005a480120f6d6000660401fc023809810c01760800dc752acc881f208113bd0017cc81ae6c1ab801640806db1003550801602e734006c080194518cad4807e084131d0001b0803c083066b0000a8801a99b3bc001211b7e00028156510003cbb3338011a3d692c00180e4dd40056050ed800400800aed002e3880360241ec000208003fd5bf83880d008074e1000fd8801407af9000040800c070040088008242cc80084076af00028b3a5a0009608065f3006b4c8164080d2f100719c811e08053db002730808c12e7e800060801cb5001a548018044924003c081ae670001b4812c122dec01a442d9f401a408003372779ac8252080649f0003f8800a08002b33ee3a48048100000d7cb4ec8018c586bc002408034e100639c80267a807000367a8c54005208000430b37608006,
  0x800edb001b5c802e037cf8011c080107b00539081cc021168038411a150006e08124450037ac804c08000e314076c801405747c00b83305ac00060803095000ac8800e10000d30f2e24807c0800449c3708c80140804fa9014674812c0800c830469dc808211c580003e08054eb0002e4801c397104001aaba5c800240805e45005690811a023954000608017d50a6750802808003ad1c6d408042080e1bb004014801a24006800ea0225d4001c0b36c400ba0803c0100058882580800059132dc883ec895700015409d6adf000018800c58d1c0005a6bef7400388aa304003653dfb0000a2e686c001a920c9800661dee040066426e50004c080044f042018801408000c111a170800a0802ce10008348014080b6a50026fc803c6b9af40022546558001808038710006488032080c1c3004c24802e08006d9110bc880e00803a150007b8802e,
  0x800b8d355d808006088603f0000dc80280800083701b74801e8a9a0800023b1d64001008412e1000084805c08028bb09d544803c0a62d4003425abec000c6333cc00606cd3ec023a4879200342080002508004c10af47d0164080010708002dd01cc650016098b3800380806c7d0077a8800c0800493013420800c104d380058080013d08004a90251e9006e163a8c01f8171c44007e08004c7006e50805808002ef00cea080202a2f60002a01e494007001aea4006804099400462173b0002408fd29d000018803c0800199009930805057d75000b20bd57c02ba08000f113ffd8815c0802ba5000ca0806408000ad080014b035b09003608002dd02c43c803e080151f09bc90800a08009ad003774802c08000bf080015b43e9f5000c6417d4003408018c70246b481140d833c00e008170bd0001b48034080101f01b234802c082443900016480160809397001950800205566c000a02ec38007a,
  0x800fa1089724802c08007b5059ec4801c19cdc4003e0802419001b8880b416fa0000460807e7900033c80e408001fd1221fc80120281b8004408034d3002b008186c8659400521448d0006803068000f40800035a892b880140a01b00178080008b08000a7248b8100ec0800d0101e0c880fc84e5d001d4080544100c508814425ef80000a08018c100653480182c910c001a1a9b880082080e125000a2c801e08015670018a880360803983000444803e08104ed000be0803c0520580012080dde7000134801008083410001d480260809ebf00023880d015fe2800482c77c800ba0803ec3017b4481ec080430f018024823a08006231092a881020806065000d8c81380ac31400080800713027f44802208009350b08e083960431ac00500317540018080035500694c8012080135d051d008042086234001008002d7019ee4803203629800305fef18000608048ef0033348006,
  0x8000b3b4643c806699fce0007e16238c004819a62c00543fd2040022400de80018080022d00d3f8803808145f3003988800c080006508000a306f3b100481f71200006b1586c003c411f14003408001a3011b5c802a08000f108592080c803a330009649376c0006081a1c5000128800c08104210006408012bd31c400de163fa001b008029050d2b8083dc08190bb000438800cab0ff00008019be000480808b070007f08010080191b00f810800c06f108004e0800d550014f480ce08031b1002b60803c977ee800ba0803feb00328c8214080166d10dbbc808405cc04006e0853443000038802e0806079003ad48030154e84005a0808b0d00c4f8801e08000a7080051501527d000201a6a80046082c1530000b480624216d800041987e0007808000890310508032074174006a08008adc05ce8802401f410006208d089b00001c80c4113a540138,
  0x296a1c003a0809e800240801d4b026a3081080f95a00158080026b151a5080d8086421d00008080460412a4000c077cf4002a080575f014fe880120800313011bd4800c08175f9000204801abb9988008208089950016a4801a08008ad0106a0801008010910f7bc0805a96b70c00080801ef70007548028bc5cbc00480800293044994802608004d5028430802a080634f01fedc801608011a72d1e308014073fd8002e05dfcc002c08029ab06ebb48256080d53500070880120819d050005348374082d595000074800601b790002e4f9b840026080d711003508802a09b6e400040801f7500510c801a083039100006881540725d0015c324c48001e7ef44401b60b289000aea521b400325143d0002408004eb47d5388004080c371008820800803209000940800eb100b65880904d9208003809f5d8002220f034006e0229a80006,
  0x4da57c000605d3d8002a0800d03005dfc80180802bf300a614806008005db00396c80180801ae3011424809608053990003a8805408011ab0ba7e0800c0800e2f0038b880da02c59400160affc800128a639c017c2985f400fc78c904006601adb8004e080446500904c80162589c000420808d01000984800c5994e4006202dd60004c1028e8004e08010fd037d4c802412ea840084080030559856c8030082174500156c803208a39f7000098842041f108004e0eaecc012c080092fa5ee7c808a355f70003608116f3003cec802e7df988000c02e23000240800d13017f28805a3a437c00240711e40114080045508a624802a23565003022aec8c00de080013908cd10800a08034570723fc8030099141300000c800c08002a5022e54804208001df00c4e08018027030003c0800593002e98805408004ff27fc3080960810079000f24805c,
  0x28928000a1879a4006c147b6400060894fa900003080427f6ddc004408014e3000ed4800c08002d7084e6c80040816c910000fc8002041c80005e08008db2f9424847008011c30b311482a00805f95024f64801c0800949c9c3cc801e0c94500012b683ec002a035d180062354074005e08008dd001c68802002b3d80022049ac4006608002a10af1b88002080139f3264ec804c0800b8901b204800203752800a008006cd014c58805c0800a1304c1f0802a04deac005825dae400240806811003f6c8018080037109b7b4800817a32c0028080067f0095c480020694d000c640af240066080049d0af13880120940c590000148022063b1000380803a6d009c408426080040908007cd004505022808d7ed5000034815c080087102b144800608000fb01a6e0803c022078000408003a9b04a208030080ecc9000f00803c0803611039a08800c0ba2d0001408001eb18a7c8800a,
  0x6e9b00036080399b000a0481c808020ef0a328c8244087131b00003c804e0813b6d001410803c08068170004c880140801607247730802e08313150000e4806e3d08f800a8080043f004688800c563030000408621fd00004880380836c35000218806a080003b213dec803e0b82f800580804d65009fd8802603c1b401621b29180070080988700880881a064bb08008408112f9001160814208f31c00060800095136f5080480808c5300dec0832ac501e4003208017cb000dd880c65a4f240046c39e700036080963b0089c480140805449000404801e080058f00c4a0800405e638003c080033700d4a0806e082b30700005c8232145aa001761320dc00ea212c60019e01b1e4019803271c002a0827b7b000da080940800d5501e618803c0819c000720863dc900018c80080800c8338d10c802e4c6d7000140b2f74100000880fa08092ab00069c80060458b80050,
  0x80051b14249480320800a63016318806a02cd24004e200000787b0e88074080152b00cb60807808084910060d083126c610c000408008e93c9684806821ed1c004c0805a1f00045c806e146980000a0800a8b012c2480060803feb004da080720bd87c005c0910dc002a1e0a700010723150002a08008274c629c801408092990035fc802a080132714cc8082cec9d164020a0804c79006510821e0b7cc7b00000480d6082f0770000a8802a080a98b0001a4801e08e698004408018a700aa308018ccaee00012080040700373c801801e01c00060800161100f408004080150500805880bcb1b2c000be08002dd00711c80bc08001cf01c354801c1c8624027c08073850012cc81dc0842eb700035c8018a556ec0058081ce7300023480020802185003e00807e0801ee3006cac8004497de4003208136b1000cc8809a084f2790001d4800208001c9106ee0800a0814563001284800885d9840066,
  0x1511b8002c3f3110003a080c96b00021c80360800b030059708038080316d009b00801208013d9021bb4801820909c003a0704b8004823d798003808079cf0022e880180857efb000068800a0a2e1c0002057950006c08020ff0063c8803c08009ef003fe08006080048100a1ec80160800a49002aa88116083c51d00010c8006080056502e610802808018710026a0801a080007f01e85c8198168994029a082bbdf000788815a0800283359c4c80f838b5ec002a080026b292b10800c24d92800281dd3a800663455dc006c08002f9080046301388500140800b1bb8062481ae5520c0000605ed7c0078080201d074dfc811408021dd01ed74800e32048000fc0801efd00ffc880185998480028034a88005608002e700ccec80220879345000048801a0505dc00220804f09003ea085420800265005ce4800c2a62cc0088037aac009c6d373400129dcb18007e,
  0x13ea48014e083ae650001bc81f4080061107a5848030148b64004c08001fd00b19c802a0802e79001158807838c598001e0800c5b002e2c80260808a23001460800c21fef80004080024102a1808026081a4f10009bc80280224dc00120821631000b40803c0800823028ed8805c06eef0006c08046c7006ab8801225a71c002e0800d8b0607c8807e084ad470000b4821c08008bf03e45481e015d4ac00f008007092656ec802a080047f05e2308044069cf800483730a80028122c88003803f0580060b712880006d4afbc001204d6a800641c3c80003808009430053b080240800a99014e888030090378d0000588004046c20000206a55c006c1539a4002e0800bcf00397880de080ba0d002724806e0801a1700acd082b00fe25001a63da5f4015c0b1fa40016080078d10b300803c0803dcf043e1881b0080017f080033502761901aa08008211796948096,
  0x800f310a607080c00d81f0002808003975a53a0828a08042cb00040481da0d8c5801c6081432700018c807408049370005cc822802b6240016082cc0b0000a88012a3baec000c08006110035dc806e0800dfd01fcd080a0080d8cd00063082003c995000420805f770010cc8004600624001e278c28001808009f7002088803c0803ff105df60800e10b93400344e914400240801807012e948050080139106406480dc08002bd00567c80f210e21801b605e9ac0090130c240238c986340042080008924b4d880200815115000208819c08045e3000de0808008003c743f4e08004cf33780018080010d017ce8804808000d30179588002080312103692c801c03c83400260859611000250839c2052c8003a0800011b10a44802659793800782a0748000a0805a5b00d1ac802a0801ad70120c08036086af0d0001ec80d2c94350002c2d8578002e07a2d4010a,
  0x80769f001c8c8018379a9400807a7524014a0802f4508360882a608005950cf46c802208001f787c0d8802a080fabb00075c802408005bf07a27480360800167011400804205b554003620be9000720800119aa697c80060da2e0002404ed6800b61295cc002e080089f0290d08018080150b034ce082004b71e0009a01ed2c001e080e71f0016b0823a080685900a944800c080004308001b1653c7d000e020498002408002e7013d80800c081792d001268807808039bb007e8880762b6ac4009e09ee0f3000010844808aa7c70000c0803c08012372874488072082787700018c8050b633b400240801b7f013b7c8022072378004a083dcb5000164802808000e30b43e4806e41c27800f0080405d026b48810c080001d0a1b8080c07a70000020099a40006c08000bf0963c8800c064a90008808043a5017ac0805a0801813021ffc803008002ef004fd4801a080003b28ea588094282c300050,
  0xd37d9c00480802eeb00705c80a8029a3c00420b6ef8009c0803d75004590805a08001e704029c806c0d52c400020329e0005402dfe800340fb6d00002513c4c005808001bb243f9c8050b76d9400b20803325000d68803e08009ad3a5a0c80be08008cb001fe08014c7d5a800480302f80024080044501aa208054080094f07d54880109ff0780054080011b4757d08012077c04000804273c005e084de51000180806c08010af01abf88008080006d02381882ca08237c0204080023b50a8bc809a0804133000af8806608038c9017964801e08003370068408024044e08008a080c719003c9c803e0d38380036081c3ed00104c804208d684700002880a00800ae710e43880320814b7900044c8016080009508000a70dc3c9004202b1640006080bd35000c18801408033ad01ee9080300803cdf02d61080160804e67001fec805a0800d55004f50804e27948c002a080021d007ec08072,
  0x8916f8007e0802485076f54801e080146f00ed70802e080274d00e664800808010af023dec800c09cf7c00460800eb7005dc0801e01b42c00ae43ea98026c28b5b0009c0322a8001c01afa0002a0492b40044082ae8f0000c4800436339c002a4cfea80120080a4f30012a8830e08000bf0800151038d65002e06f27001ec0800fa1004bd880560802b6f000c64800c080c8f9002404803408069e5000264810209e3b8000208035510023a4808a08447a7000050801624bf34000c52049400fe0202700028080032b00c0c0802408095210049c880080b4838003a080059329d114800c0802440024080111500144c805c080e593003b9c80dc0801c4b00297c80f221d4c0003cd488680028080015b080021d073a5900740800f53006d308024080035f0071f885fa02001400d855e4ac000435c7cc0054085e6a3000054802a0801fd300906080140da0480016,
  0x804c61004e60800e8dca4c000c5928ac00040802cb7002afc802c0803c1700040480ba28fcd8000c7d9b00002804ddf000540587e801b204a0140070080044f1022dc800c08072770005948044048cc4005404d1f4013608002771cb210827208000591a048c80cc0790ac00a0080d4f900087c804e0529380008080095f027808803c08000df08001e7186cd1001808000594e0d0080940d21c8000808001dfbcad18801c08006170479d0804a0a5b8c00deb1f4c001120800eed0011ac803c08155d70006e4800208010730335e08058100002f4ec1b0c0c008006df15a590804a05ffd4004c15c17400620805c47007d808028080336b010e3080b008003d709761082ee09d1cc001008005f3164874802a08001a5647280801e08025e104026c801a0803cd100077080a62cf4b4005408025430007a480320a099cf000008804c080d5ef000f60805a0801525100cbc801e08004450093f08194,
  0x44ce080036b22da4002a0801c2b151458806808007c903105883720dd6bc0096d70a280046801d44001e0800be11584c08018021b70002c4616c800340bd8d000080727c000d28dfd04006a072258000e03919c005e080337f0102f080306bf670005002b39002ca1d7dfc001008001fd007134801e080398300078080e41c8c18003208000fb0800125015b0d00c01d2e1400169d7ce800840800d2b0265e080684adc5000640802bf3000918803ecdce2c02b6080eccf000de080181841700020080089b062b1080720801181004a6c800608123650017c0801204925c003408001df046adc807208394e1000150800e1572f4007008010690015548054081064500135c80540802881000ad4805a0800f0d0a3cb0806e4177840052080433902049081bc558eb802e808004e101c428801a082594900023c801e08016090030c8807c,
  0x2c716c00a2099c88004c08005d50048f0802c08009f70020c880d854d92800ca5b04dc005a01fa400198081b5f9001d7082c08375b0005808001a3054f608018080a321000cf0800e080076d00bb848016080010102d708801e2bcf14003e080f70f0007108028080385700042080487077300054065718005608b1f2500002c805a17cd0800240800095374b00831e100000b08000839c614d00047afb2c0006175590017c04f7f8000608074b900296c803008021490034ac81141b69a4004c15d47c01a008036bb06cee480528f1be8002a02e134003ca458fc00600800199122b2c804a0800125080025900cfc90010057a0800080800d0300e73880900818bef001498811e78519c00aea53ae0012e080251302096c80ba029f900340080467f000570802001af300018020f6000520803ca7018a74800e082f2730001a0806008000671f2020801c,
  0x17671403220800709016f80809e04ae040034080094f75fd8c80200803119008bcc803001ddbc00301b9a3c003602aaf002580805077000440805a08b17a90000ac809c0802d3b005d7480520ef010008a04b3cc002a0253c800129a7d0c00860800fbb000f88808a08078590014b480540800e5935f57c80044b795c0024080d5fb0003b480120800239006318800605169c003603b190001e083e6630005ac8098080fe9500153481fe0878ead0000e88474080022d05b1e08096241dfc004e04a578000a0802d4900084c801e3361f800240213c0002a080c12b0009248066080986f00966080120800025377c4c806c5e61ac00240d29b4009603315000080854fad0000e0803a08004b17a9f7c80c01424ac00140800841034e44804208004cd064300801008003fd04dd608012081320500069c80c8068d5c003407e894008a0ce4900062,
  0x6ee48000a08001f71e333c80961d8cf8005002aa1801ce0a636404e64cc180004805d430003a080015b031dac801e0800e59430ec0805411e1e80024080019100bd90804a08001a5013f7c80100800259082c14805c04c43c002208193e7000120801209a41c000608003c7016b30806e08084cd0010e4802a08000dfb1f440801e3856e4001608004a93ae1c8805a04602c001e08001c90292388038080010d080021d0fcce9011808002a5022548821e08062a50017d4817e0806a0700093081ce08009a900a46480060589f80032080042508006b900701d00760f6b280360080099b0a01888008095f001000028800a081826f00012c8032034a300054080946d0027988030044af800240821a09000380801e511214012402bc8c000206ae880016080cf790001d4801208036230005e88050080e1430024388024081b4a5001ac0804008001f30084c080080800139038450800447d91801b2,
  0x8008053526cc802a0280b80006080f36700013c80220e2a280006080aee50001bc80020801271000cf8800a1ff0a4004802318400060917661000018803808008e9085ec8802e080129715f9b4805436c7bc007e9d0698001e03c8ac004e080062f0062108048080188f1e3840800808039bf013e50803408004c706178880c0080015b080030503a8a9005a080152b057264802a082afbf00024080f00800265021c60804208028c1024414876a0abe480016080a105000dd4800e0d7840003008133bd000260805a01bac4000c08000e308001af0148e50006081b3dd00165880360800c9d4477848054081304b001e34807e8cc03801d40812bd50044f0801e0f2e94001c080022d102f8480360801b55017a90803c080223900ff48800e0803a6d007ec4800a08006fdb0e3088006080157f00516c80360800083369630807412d438004605cdcc00fe54eda00088082bc57000ab0801808602bf0000608024ccd6680008,
  0x80052f003e5880f203ed04001c03daf4000e080043f01e080804c0610f8007a08001b1014c0c8016080098f0055f8800e081444f0007c4804203f1a8009cd58ef0014e0804e79005de48120021a8c053c0850935000364800a080af6d000198807433dc6000600802ea3000e2080060800151161264801c080099b002e8c80360fdef0001e37179c00f00800a61003f6c806c20385c00020822b6d0005d880f00802d8001c08002bd0d34a0801201d4b40014080615700061c800c0800e1d00931c80ae1d8160000603b7a4004e447d5800ae0800685003a7c80be08006171558e080fc18856800da082f551000284802e08024df00067880065e2bdc000e080137b046510805a08003c700e74c802e0800b3f49cfe0814019e020046e085875d00005c80100815d8500015c80ec08024c502042c804e082ca6d000250801e02221c008209a6b0002c0800515004318804e,
  0x2cd19400fa087278500003080320ba39a300000480d208014d50012f8805405cde0000a09efc4100000c80125e43b8002c1811b00064084e9370000a882d001f00801b61f5a8c01ce087732f000060802c08013c3053218805a08001f3007da481422dc5d0000c042a0800620800bcf01e6f4805408155c30000ac80420802263017458800410ec00004a0acda400060417e0001208003e504b404801e12650000a227f00400060801337002ad080d20801f99005d5c80720802b4f000c8880407f2be8000c872a30002c04e53800d2133b14004208037df0041f0841e52b63c00180c5dcc00860dae4800460ed1a40222543a38008608041b700212c80f0680e9c006075b20c001601b5d000120804307014cc4801e105210000c08006b9002e6880863ae2cc00b208143fb001848803e0800a3d00ff94806a,
  0x802185000778801c7deec0025808169b10000f0812208003ad07af4484d80800b7b00a1f480900882df300008480300816d71000f24801a08009430124788028080393d00f198802408003d1045ed08014467fd800240b3ce0002a6e3114000c0e46a4001c5a9f3c002a08005cb053b98802621d8940006074d50002a08112a900026c8096080064d03caf081260c1150f0000048046288258006e0462f4000a0800d1f4137d8803808e0e3d000028802a0800e5706c79c803a4627b000080c9100000c08001d3007fa88018080022d3a99a88030081090d00333880940800c0b04d85080202255f001d41ce9b805a4080003d080011b176a01003820c3300016020acc0008080221b01930c8034080109d001c14800208e6a8007c82f6500042080008b0be9a48086080065525ab60805e0801ea10797dc80080800f310621c480304610b40016483f78003e1654c40024,
  0x80c41f00012c8026cb28b800a60804f07000b348026083ec0002e0a644c000e5b18e800dc080051b2344508032083b5fd00040c80120803a5104e3b880220509ac00900800a1305cb7480ae0843645000378805c08002ab648550804207a7c400460800d7903c000800e55cc0400d20816e07000f4080400800ad95a7d40801810b570001249ce2400360802f83008d0080240443b8002009579800ba080064100d57480220375c0039e2605b40622080b647000540800e0800a851596d4802ed1ab88002a0800083080032b06a4dd0002080035b00b4d08012080707901b18480124aaef8000c08004551540f0802208009490067bc80420812dc1000348800e0800089080009724e895005408067df0006ac80221d25c0007e080064700abe4802a080009501bf3080081baea0000619377400763b68f800aa116d4c008231611000440804ac50004d8802808015d7001d888020,
  0x3a4434001e080159b034ce8803099059800580379680078041c28004a3c6a9c00a601fc08002c0b114000101669e0001e080563f0002c4800208d86000400800d3f13c7a0805008079b10136c0800608104b300481c8040080085d004374802622e1e800120c236c00040800fa1013f4480c208052ab006088839408001fd101370823a08005db05b9bc8044080055725c55c801e08055a9013208806c947f000046080022d6ad7cc804a059da00006080018520e234801612244801a6790b34002e080001f1e9600804a080294706ab8c8012081cabd001378801004321800360800dc70494648030080f0a300030c80541b2a6c000e080052f00f338802a664aa400460800ed5074bf8803e07ff0400100801de10017f4807a100003b30275880781965680084042830004808174f700026080540800f670b142881560bb2ec000a0a2a08050a,
  0xb1872400020a6a9000b8019e000056442424001c08001a3009504800e83e3000028080018505c19080240815a510001c8804831fd58008402cd9003360800fd1020574800608002f51641a8803209b014000a1fe1e0004a080224f0015c482400246bc000c0800eb100abd48066650b780010085b891000078800e04648c012a1f2fa800120804207001554820c08016970097c481720809b6300c108800801b09800120a82b400823c4b0000c008007e1002b8080240321a8000e08193450013dc80c4d249bc0048080a7b10039e4808c0809f6d00035c801608008bd04b240802a0805c05016014800e05e250000a10803c0054025aac044a08005171824008026128954003c08003770d8f34802e08048b90092a0803208011590499dc8004080a69900048c800e212e28004c199440000e0292640030080690b020c248048,
  0x6f02802140811b0d0005d080c8081db150000e0800a080031d43ee9481b8080692f000434821c08535e500003481f2078ec000460a475e900000c801a08434c9000080800c086df8004808010a5134fd8801e0804a8900a9048028023fac0024080016f082a34807a0806f8500131080d60800d130053f480060800ab5003228807201e75c00420800a7b6cec10809078a4d0001a080007105012c80160808a790056108014080033b08ea4883f0080f791003b38800407db2000240800a6f0137b880180800241071a18806c08003c719a8b080300835d710000f0805c86ced8000c2d9e6000760838d4002ab606a0001208006b901e54c809629ba1000500deb30006a07548c007aaae808001c0802f4d000630801e,
]

theorem S0 : RSFrame.seg 52065017000000 52065017997392 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054014111450015500411514500141451005445110410400411455400515551514450154554414415551154555154515515000510454411145154410545415114414515455411545110550455114454110455551504415054540505514554550555454515415144551500415454514515545511414544515545515441050554514415451114501514414555154551405414555550515555515515514551544514054554511545515454554110454515555514454155515455110505545514455154551515504411514455505515415554551554514555550511555555554514551554555555554554555555555555555555555555515555515555555554555555555555555555555555555554555555554554555555555515555555554515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065016991808 0x0 D0 7684 = true := by decide +kernel

theorem F : RSFrame.finOK 52065017000000 52065018000000 52065017997392 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100141054014111450015500411514500141451005445110410400411455400515551514450154554414415551154555154515515000510454411145154410545415114414515455411545110550455114454110455551504415054540505514554550555454515415144551500415454514515545511414544515545515441050554514415451114501514414555154551405414555550515555515515514551544514054554511545515454554110454515555514454155515455110505545514455154551515504411514455505515415554551554514555550511555555554514551554555555554554555555555555555555555555515555515555555554555555555555555555555555555554555555554554555555555515555555554515555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065017 * 1000000 ≤ n → n < 52065018 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065017000000 52065016991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065017 <= b) (hhi : b < 52065018) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065017 52065018 RSData.cov b hb hlo hhi
