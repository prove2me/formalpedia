-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_44_b52065115
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:29:51.624693+00:00
-- url     : https://prove2.me/submissions/b350712e-b94e-476b-a016-689cd7dd1ed9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065115. Every even n in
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
  0x80364d000980820410d48800040804205027990800601d7e4001208071ad0150c0801e08013bb0028d480603702fc009608023590009488086080015100bd64804e0703f0003c055208003403a53000604ff350000c083c85d000438804a019a44002e0800f5b16258881a60809881000254835e2634c00060074400006e076c3c000a10f9500014080290509c38880480a9a080064084718900021080420800089035244813aabfaa802280800883005d88804e0800cbb00ce5c80b20265980030bd8ec8006608007eb029e1480140800b570056548036372118010c9ff45000420808ad70080dc800208048f700b8d880dc080460100087080620801e490013e48004168eac00488b19dc001808f279100002480060800f53004428803803b768006cb497f000481304c000340823da10003788024d3e090004a08093dd000a0c9602,
  0x8005b300440882280802ddf098b4881e40802cef000930806008002b30429f0802c080044f4783d8808808000bf08000df0371b90008080055d01bab8837e080059900d8bc810c7cd454008a0802221000b108072a9e1440002080041b0324e8800a08b0bc00b4084b27700005480064b9ba0003e0800277010ec48012080130d04f88080281846b0000c080189b000a9880020ad80c005e51e868007408d1bb100007080ea08a186d0000ac80ac0800a3171cfdc831a08017cb0167f08006080033b00634c809a314c10018c080eb31000ac881b2081c41d0000a480f414c244003e08001610ccb508018216140000418ae780050098ac800100804b590011e88038080274d00ff28800c90ae500010080067900525080b608006d9a2a3b480d608f6241000018804e08011c318300c80ba3824280018080019900925880260829a2b0000dc801208000b3080029502ce29000c08002bd05465080de027f7c00a892d40c01f2,
  0x7e2a4c000a0800be905b578805a08000e301b29480260862e130001a8800c0804561001f10800a84693c00142496bc00420988f000f4184f0800080f4bf8004e08002f5038824809ad33e18001408003b307d26080640913c8003c080089bcd12e08032080b46b00031c8064080405d0208bc802c07b934001809188c0046080391d01c92080062a5a54003e08035bd0529188084080b49500b6b080be01c164024e0806065012e3881860379840448082bbd900024c803ccf297c0060080188f00483c80e408117df00014480a80801edd15723c800ed1bf300046081247900045c8024378174008c29ae14001208008bf0075a08052080051504de2c806233f268002a212654000a08022db007ad0800808005810283408016080e6ad002f94801806134400d2081a459000e408026034a3c002e1e4788005c036e20000aab7d7c0062,
  0x7ccdc00121184f000160806cb3000aec803608029d500ee088056d5a59400b8080db91003d5c802c9f0f1400d008004e1037794805408a3ed3000054873408036b900043480040800c7301cbb4800208013d5055c18802406a900001833a67000a8080832d00f680807012dda0001808005db016830802c0801ef7000c98808e0819259002214800608007c900a050802c1729a80018080850d00035880161f5324001e0817b39001e008030177c60003c2284c8001e08999400021ddd28004608149f30017ac800808003fd240124812c086f8410000a4806602b048005a081ef1300049c803ad2e4000050080016f080031300bde1009008a440005211229c003826834c00be08056d500ef10846808000ad0962a0832408065fb0009a88012080084100cd148002080452b037750801c08008cb4387088002082c5bd00020c801616888800864643fc00240801da701d0bc803c,
  0x82574d000220801608000f1099f0c8032080dc0d0029908022080092b882234803c080035b01bc3c80563407d8005201bedc001206b7600014080264b025558804604f70400a809d3a5b00000c80060801d5d001050804ad981dc000c05210c000ac3e79000200801343002d10801c06a068001e0a5c6c004e22f800000608d204010408009fd0019f480420800161920f68814802be7800b4c0cb10000e28672c056a1ee180000406ec88000208006559b8ff480721277b0005e8c393400b60805a4d00065880180b4a55500000880160800097085aac805ac4f608008008178df001318806044fa38001c0802d61016e6080069a8a7400020800b5d019190807208024dd001cdc802805691c0072080015d414288807405d470001008001d3062250803208007451813ac801602736000120802635003b4c8072094cfb30000188032,
  0xfa87c00aeb6470001d20f35640074080124700215c80647713840020041314000a0818d1f001d58808c080074f3862c0801008036f70011a08050081f14500038080100800581005ca0802c1f8b18007c08005d101b09081380428a000300800083080040902a9c1025a078874002214e938003e0801f99000e748046080005308000d31e21c1001e02709c001e08205330009d8804a02eef4006a083c9730005a083960801807005a24818803715400300801c5500f41c800c0326540022bfe2d8003c0800971006330806e0cb5eaf00000480220805281007dd080206fcf7000041d45280044063800001c080009d968ef88002081598f00041c8048080049d110d348042080a0db006310803608c0fb300001c8088b0d54c002008001bb095a1c803a08010af02b98081043de20800b84cd1a8027e0820fbd00009481000800c61001cec810a08002f90d008884740923d610000108018,
  0xc45cc0102b0181000ec06a208002408000d3028730804e0803167004d14800402c55c009c01a6dc01040800bdd00a8f481300a8038700000c80604f9104002aaac418001801e5e80014080134f06188081a408267530000b8801c080018508002a102fa010012080075700461480140b2e1c003008037ab00142480280862b630000e4801a082fc4b0000708060080026b00a550801e08007eb1385e480820800043080004904b691018e080042500c73c828002343c0308080064102163480400800a810bd624802a08675f50000f0802669415c000a087df8100003080240d26a80042080115f01485c80f208019ed000940806a1d2d1c000c080e675000a8c80484ff02c005012ab1c005a5d1670000a08002410062dc80b045bedc005210bdc800fe3fb624004c087053700003c801e080205100241880120951e6b00000c806002def4001a0636500090298490023a,
  0x800aa93f601080ae359f2c0042080a5c5008e3080460800119128a548014077d1c003402bb6c001a2ae38000060c3ea87000004805a0804bf1014240801e080179f059c6c80040801ddb03012c800e05cba000700801c13040080800e080341b001e948042080025100682080220800a7f011e14802a6b73a807a00804e4f01bea8800c080085f00d370800601e71c003a08e650000c0823729000078802008012d1004988802a2eaa5c0036147268005e08015b5122c7c80922d5908017229760c0006089b6800a408004431a0d40807c08003975d8d78800c080836f00c4b0809008023c9007f50801a080a1fb001fdc801e0800a3121286080a88aa97000300800e6b00131080a82d4d600070080043f993cc0803e080beb700167c83a20800cb901de00815a0801cc903b49c80060802d3b0681c08012a5339c006c080244d00380480300dc7640002080025f022ba080180815c790002b0802e,
  0x1ea35c000e0804c7903e0488040c4f548002a6472ec00840800d2d455db480240801ac9006e1c805a3b14800060080033b00f6c080d808026ef001590803634479c008008c824005a080297502179080fc01bed804c00801d3f0066a8833c0801223045300801408008830f17f88010080266f063f78806c0800e0900f8a0800208000c508001b701beb50006ac8eb00016af083c0050034384001c0813f25000b7c8002080294704a6f8800a5b734c00060807771000d6881266e75dc00500801f1b00086c8060070c34001e0fa940002e0800bc302dd1480140800dd50204ac801c043a4c0050080010f0800443041c9d017205e980074a080013305595c80020ce8d8000c04c7300070095eb00018080118d2e3bc0800208005ab585fac80042e54740006032c5800262a0b14000c02b28c0018100000d8b3cfc80fa086e7f5000060801e0800a67011e74801a,
  0x8000610269808048185b10004e2dc9a4003006a174005221b01002760239c4008003151c01c60802e01000cd882b2049e3c00a8080010f00f4748048086446b0001ec803208002c51b863080100dc1d0002c036f28000611d58400cc081040b00028480660298480022ad56d4002c345d7c0028080892d00054c803808000a308001cf1411fd00848872b40012a58b4000280804f1900a4d0807e09892bf000024805a08001990d8240815e0804f3f00253482b801b47c0180211b4c025e08009050077d8801208015c100500c802e30e568009008011e7016ed8800c020ee0000e080127328466c802208000250800223231841007e08f574001a2e7890018601becc001c7b87b4005a084a32300010880060802fdb072cb4806808000350b77cc804611cd900014080268301f1c88040080047f05a6d8801e08003add20aa4802a0800e9501d2f88042,
  0x16624c008a080063d9281c882e83a18e802ce60bfc4000808000e9a3a78c80041658ac00260800949227d6880340801dd700192080300800025080004720a0010012a4c0f400308a6474003c600204008c4ca96c00421a4778002408022e50128e080125d44440010a7a09c003c08003010158048042078d20006e0801a1703910c806408009550d36bc84760800b235a6dd08028742b0000380b1d30002208000c713d874800608008151c7340850c0809f05006568800469606000140800a75001858802808017e9001c3880420814b0100102c80083fef9c005a02306000be082204b00018c806e888f0800400806be1005478804e15dd940026080003d03d4e080660fb57c003a08074b70061e0805c0806ca9000578800a0800aab07a10c804e080048b01fc38805a0800e7100516c80a45a6274002a0801a230020388076080b381005904808008007bb00f9ec801e,
  0x800d2107de44800808027c50c6aac805e08006bb01ddc0801e0800679002784800808042f1042fbc800608022ed0a6cb88004080033511ade08066080eb390002dc810a1103000162080052700393482b87a7f4c00400800af39dc464800e0806ef3000bf0805a080fbb7000484802410bca4007c0360b4002a08000950d81088026023b4c001e08000ad01fe208048cfadf00082080023b030f0c81ac963d9c011a01cac000d0080427302c220802a08001e7080057700a8fd0066080112d021d80801e0805209001f1482b4080017508002a10244fd001e6313a00004866658001e5d67bc00240800fd9029e5c80180838d050000cc810477cc3c02440844f0f00006c804208062ad01bc308038080d375001ae0801808029ab0ae0d0804e052fc400102853540060027e7c000e08147c70005d88004080043f00eaf08012081246d002184803284c038003a080006508000b50aa46d0164a9a93c013c0f3f0c00d4,
  0x80052f09ddd0806c4007e8003c080fc650001208032060854002e0bfca0001408012b51fff5880600805125007c1881120916ec014016ce14000a08024d900174083da0801f9703c9ac80fa081800d000b88813e032a84001208014b102dd988020171dd8004c3253e000060416ac00600417e4003e043078006a08003b9080079d00608500ae08019970184c880ec10000e5484ff080ea204e5c002e0436e0003802b030002e08005bf63324c8002c7327000280803a1300c600800661a61c002c08004451f7a7c80120801b83003ef88054080016700afd0801c098868004208049df00129c81380cfbac024808755c011e02d07802ba080178d0304b4802e0800f17000eb880180ff9a8000e080856f000cec8060080016701e8cc80223826680120400000371a4a8c1da0801bf700d9148008080002b084e84804e0800bb700471880f4080016f3684f08012,
  0x121c20001a08014750623fc801e10391000600801223004db08040026fd0002c080b66f001da8800a2199e400440800175c5501c8022021948022a66dc2400060802089007fd88238026d7803b60a9bd40010080b26d0002f480200802f0502905480220801139009138800e0800713004b4c80720a7f18002e01caf4012608ba1630000308012089590500003c80bc1f8634001e080037302e40880700800c0b019398803e10ee0c000c0802f5109889c801070adb4004e081c5ad0000a8809009a3a0700001880420804e4f0012b4812208023630a5700803c0801e01005518804c0812dd5000b10838c08086b70020d882fa1d2dd400420800d8d00352080c00809f8900c020804e080016f03c35c8004080132700621c8012b5b6a8003e085d39d00014c8022080047f09925880508f24180124083c3850000f0801e207d440030080440901dbd4802a0800e274d9b80802c0800a6100201880dc,
  0x8008ad03345080620800641003d24801e027eb00018774080003008000e50800607011621017abb62f4045c07060401627840d0001808234e3000380801c0800067207df8801e08003b301665c800217a56800240801807004340808208678e900006c80240803995004e9c801e0806037000978805403ccf0000e040624001c02b9bc00020bedf80010081545d001db880180800dcd0d69c8800c0806b9300033080ba03a23c00120bc8f8007e080982900d11c8054080f8f900204c804808040db000dd48032083b1d1000460810c49a9b802720801e2f001c9483e20802b310077a080360800287088fd4803c03ab6c0012080037703b9e8805a15f8c4000e0f28b8007e09858a50000148016cb6160003008000bf4d3280800808002510a4030804c278f8800382f3488013627e73c00907d7354002c080279b00133480b401ff640042406b98001c,
  0xf687c00f2080b813002530800a08000ad08001cd0da7b5007a0b27ad3000008806ac3d29c03726c1a100044080263b0007b880040846f3f000180804205c7cc00060841711000390800e58b12400ae08028610e1db88010046e7801880801ff3018da8806608043b500ad9c808e06f4e000140800a990106d8812a0822bef00024c801a2f7c10002225b2f4000251dd78002405dca0000c0808c9f006d188012086b13d000154810c080003d080041b0e669500c2086a45700009880289322c8001e127734004408010510055dc80180816781000a048064080002f08002cf1e78e50236080058f06df1080b20801d3f07698c814c03c44c035e0800ddb0661f8800c95910000260809ca300ed14807608000d34f6a288026081294700282480881c224c00ba08000a708001f70430f9007a06a85c00101024ec006808011c300155c800c297c4400040801b3b01ecfc800c040614006e0800f252a80008028,
  0x80012503ff00815008021350ef6a081160bad34006a0db8a000da062e9c001618be8000060800cb501917c803055b63c004a080dd87002d80802a49553c000a08610ff000138803009c2b8004820caa8013408062d701a8c082403bfd4000cc15f848009c083a700018040540001c45e1d8005c15e09000e408abeb100002880340802abb008a6080445f49980174081715f000950822e0803e570015f48022080017fb726d0801808a420002a0800047d86954801208004d5b118a88018735c4800082235580058776868007e08006fd030c24805401f2e40090080375d002124804208cc5d7000090804a089f27d00001c82b0080079d4e9f6c80360302700038080001f100003b3d18a100521ec8c400020dde18006c08003ad0041608010080006107a7c0806808000d308002f5022fd1006a0800e3b135264801e31a3a0003e09c03b50000148058,
  0x4031740028080043f0469bc818002df24023604d4700046106cd401580946a8500002c812c01bfd401d402899c00fa080189d1384e080180800755671eb0803808026c90cdf00809a626f7c00440801d9916f5f4803a0708f0004a1b70b4000403027c001a080178d087400816c403ae8001409cb00005e04c74c0014294f4c001208005e7006068807c080429d04ad0081503b1d20012c04e40800fc1593f000d2080020900cf248008080acbd00071c803c0e9f0c0036080dfc7002248815a08000df19b05481380e0814022459518c002abeac98001c7cf38000180800061080023902e05100500d2950004608004cd01ffec809e08003fb064e9880460800dab05cf6480020b994801080802e6f000a488010080146f00493880c25d722c00900810b2f00029c8034c753b4001a080701f003908803c080173301153080b8,
  0x80a1a500363c8036042a0800140801a350020f0802a02740c008208007e1002418801e01cf5c001208006fb04e6a8800c0802fed0236408044835f2800ac0807aa5004920803cd0e4680026080667300377c80340800503003c3c806608007570043c8800c1db830000608007db013bb4800225a14000284aa87000082053a0000c1388980046080b5e70004d4800c0800935510da48006208cf8002a56100c008c31ad3400a0080440b00360c81b808000c509b17482282d74b4036a08109990008b8802408012bf0af650803c08285ad000b28802635125c003a08de253000078800c095640002020c200000422ae08001e082d5bd0002ac80200bf57c000a08000c701a83880840800c11013020801e0804109031fa480501388cc00ca1195b0008a080308502523c805632197000520804d4100dd7c800e11ea500042080024100913c8030,
  0x80047f0ce464805a0203c8000a08000b3080013901b9cd008c3d48fc007c06009c00500c073f9000004807808230400c4081f2400180800db70017f4807e08001a30134708138d2048001e224445c001002c48400660801e4d00225083200800191011ed080d00591f0003208f03fb000014800a0800af30bcc28806608057ef00072c80aa0444c8005291b894003c08368ab00024c801a089cc97000028802806f018002608003a10043ac800c235e74001c31521c00cc32685c00a20800c0b03e7c080263f9f34006c01c8f400fa0800dc900e9e8800e08154ed000194810c095b7ad00000c801a080489b0004c08006082daf300005c8028084583b000054800e080f44b0038a8811a08010b1007b3483b803210c0218080166902020c8096305f18000a01a46c0056080121d003758803a080007f0b90f480020801655006010808808003fd4c4a00809e2ddcac0010,
  0x80009508002691809b500021cdf7800589b797800440800a3d11c1a080120c3338b000004800c1a5b1c000a062bb000860496dc02040812d0d00076c82f208b0fd500001880900a89180060080401b022398806e194e2400a80cc5401000004803a0825d3f0008e8800e0c66cc7000004801e0839ef5000080802e080215b06bf1c8020083294002e08005d51ecf188018080057748f2e880b608049e70042d4809a0800a7b00352881f80806785005c88805029fbb8004208f004f00004c80460799f800060d65cc001e08002ab00999080625b055c00de09d19004140b2671f0000088298aeb478000208067c10008a48012155f30000a084323b00005480261d7130002a0bbd53900000480064d5b50005e0a8e23500000c800605fe980084080016717dcc0800e08159ad00144480180772c4004c0809de70009548006080078b4481d0802608011a705f7dc80ac08000a30800107026afd0050,
  0x800e093ffcf08020112490000c08491f9000218803c0853eaf0002c0806a19e8940032cdc19800220800a8b2f598c80180800f950038648078221db4000c0800463007b84802a080142f2c1cd8801a0f93d401620800eb1007fc080b40c222800660800481148684807e0804be9002d50803a032e4400180828dff0002f4803001a9dc003c08000a3363594804e080067f05800880420806f7d003a14808008f312700004480100805449019efc8072081b9650009f080980d66c000c436238804a40802077010890800c08177e9000348807a362674001208003c7003d4080040800b65002ec8802608015670e86dc800a0802e250b0028802a0807439000dbc800eb82218000a08003ad00ba6c80540802f5100090c805c0824cc010c8e89b400803ba754029208038cf021df8801e0800c5b00d194802a272388000c173730000c486fd8001a02c434002a08036110011f0800a,
  0xdb1b0000608016eb002154809e08003e5004c88801208000a32025ec801e27bfc800900295e800245e1d20000c576f6800700801a0300568880e408006df2e5960801208000ef03ff0c80a80803637002214801436a00c005a5226b00016a7295c0048111a2c001a08000a308000bf20dce1001008000e901c8c080c20800c4134548480a602fb50000e08003970a271c8070080477102dec48020080a18700047c80580800ce3001eb480720801ec713a160800809f1d000100a71f000480816f370014a0808c5f43f8004008000ef080016f0187f9005a080b07b007fec80240800e9b02baac806208037a9001408811a080058f00350c806603de0800a008036bb010a88806c08007cf004290827e03b26c002e05c2f803b008010a30071d8800408012b3000bd0802a080017f108144803c31f62c00bc2ca43c001208052c70249288012080115900991480a2080b40d0037a080220800397adebb48006,
  0x80010d0268dc807e4411a8000408000bf08001910355b100021540b40016235620002a082bb4001e081b8a70003f080ae151464003c0c6924003e051400019208000a306f6dc80160800151023f7080ae0857ef500009c802a08000470e3d0080540807a23000228801e08000bf031dac808c0b8b34008a081bc37000250804c0802cef076518800e0800c7300142483960d7d700054080038b080039700a2b90010305c28002a08000e30276548006b04408001a0800de7565624801e081cdad0016e88046080033d01439480360800083080025905bf8100c00801f9d06900080540c1f68005608001b700c404814e08005fb009ed0816e51f05400c2027050003a080014b0654248060080280d003b64804a0862afd0000b8819808094970048588022080443b00eea480360602b800181cc068002a096375100000c803808052db00a2bc80181b500c004208284890006e08028040290045808006b9d449e08178,
  0x80850d0028b08126080028d0155948038080377f00bd8c80468ba688004434cf0000062fe82c007c01dff4054802b0e401f00806a4b0102fc8032025be8000a083c34700021c807a1d2e20006a080020b00aaac804203ad88006c14b5f000800b0950002a08095b700a1d4800c773a7c001801a344002e0800c110103c8803c0ad280004a0800a2106ff14806a084138006019bc480026080015d0451cc8048080039701f234800a5293380014080276d00e9c080581f06b0002a080aa8100210c800c080510700075c801e686aa8003e30ec0c02700801aff0cdb9481262bba40036c080817f014858804c0800e5d1ebd90807801c6200038817270000a0e1654005a0802b4b00d728804e080091d0340d4800e163d90000a1145dc0060100003d218514805a08001330199c8805acdf65c0020036e0c0030,
  0x162a2001ee086ba9b0000448024a41b74009008003010177ec8034137f7c013e0f406801740c201003740800425026be8801c08028bb003e70801aafce6400fa0c6b580024bb0200003611b38c00020800e9554227080160801ee30030e48044030a8400280803cbf0006cc800e0dddd0006c08016cf0015588168865bf8028808030c70005c8800413071000080806d73013820807803fef0004c08525bf0000d8801e08d9cc000e364640001c083018b000708801408002e33de4608064437538002c08000971f78c0801c08025430100f8807e0805abb010614803c080031d03935481f4080cc91002fb4804608066b9001620803804553000122dc0640012088d08300002880a00800061311e38803608b7d6100005480260801e8f01c4b080ca0808c1d00072c80388aeecc0028080122900b964808a080125f00b5f8802002d1b8005408012af0689608028,
  0x80002f080014b06f66d001e4ac6d003d40800de708ecd880dc08000fb079b3080786dc0e0018e052d2c0024080ba550053bc8088260fac015608003730780c0806e08063b3000a5480160afe78001208016970ac97480600af524007208000ef015030801a080018508001a30419e5003608000e501861080e807ae800030037fe000320657bc006a465eb8003801d068005a08058c7000724803008000bf19007c80660800dc705841880ee01cd1c029c086204500017c80580c9c9c001a62a560001e0803d0d003a24809a370770007a01c08404bc08028670010b48034080395b000684801e08062270114608072080abd300051c801a08762dd00015880942005200008026c5000660805a4d01927480060800b1b004cd88010027d6800065c42ac001e080683b0053708002025d9c000ad0e97800240801e1707bab080389e3140000a08000655722ec8186,
  0x8079cf0009c880881dd0480014080a3d50020e080420867af500008c800a08008dd071e08801e0804c2d00378c802a081774f0021a8801e0801d4b01245c802008029d700f0ec801e080346d0817c0801202b8ec005808000430d9e54809e1d273000be44418c002ac60a2000fc0809f7700b8c881c413126000c608003e5006fd48546080013d080015d0734c900a82a37a80012026a4c0004080010122cb24801e03d4d0001a080059320f8048010080068301b05480361d25f000065bc26c00120800067063ea0803010734000129c852c005a4e2268001e044e8c00320af9d9100000880780800679007e08811402c090018606469c0010080037700cc24802a04269000980800fa106f20080540817d4d001a78809a08009c700b0dc801e4405c80012080239501cee4802028304c000a080011b5b06508006081a1c5000414802a08124cf000ff080ae08009430029348024,
  0x808c990008d480040912240006080003b08007db04675900122ce8240006080022d09e5f880085a45b8001e0807577014f248012080148d145e88801209dbdc006608458470003e8801c1cb090003e0617ec001c099b233000024807a020ff8003c9fa010003a044ff4000e3d8da0001c08003b34d0f58806e43d4c40028080016f02fae480500803b23001d24808e0b8e00000261a7f400120a889f5000008806cafaf00001e080062b004c7c80540b9e61b000004800a080aea7000978801a01e014000a0827e270003c08026a88e340018082fd490006d4805808040eb04365c802008011d7017c6c8070080370103b4b480545d6c24035cb04784007202aa1000122693b4005a0804a0f02d4d880c0081f99f000478848a76b2dc00120808dd90064e080060803565025df48056636b0800b40801139025780803a0800c253627cc800808006bb0058848012,
  0x800a63196350805a2988540050057464006008039b300067c8154029cac004e08127f700022882b8080a0f1000a68804e0800925006c9c807e080ae050018f080920802d9d001264814e06375000aa08178f100095c82f80807ea70023f4802008234cd00094c800c081584100227c800c0801ae3072bcc803c2ad0cc00223d94a0001827e850002608b80930000148064080003533bcc4805a2cf628004e284fdc0038080044516f5ec8036030a10000c080058f006b0881562d1c54001e7e09b0003a02a7ec002001a78c001c08002ab03582c805a1be8b000aa1646bc000c0913a4900004c80120801a11007e40803405a408015008028d9009558803208085d30003dc800603fbc8007e0801b3107fb5c80de08003050a6e10808e0804df9000324801a080222b01acc08018022130001c08be1dd00001880420953b3b00000c88480abb540006080036d064eb88006,
  0x8001f7605b3880240800a7f011850806208032630034fc800a61ed6800b40802173007dd0813a08003b317632480de080e92d000ac0802e18cb1c003e63d40802280800b2d006848805e91b984003608006530024f080443b396800160809caf0024e48030089f1c001208002a502bed880c023e7b80198839b98019e08001150bd174800808158b10002bc801e08010a3041500805e04677c005a080646701b9f08078096120001e7bba3c009e382378007e080008b080025901f9fd004608340330000608092080214f000be4810e080259d00062080580800269013530823645a1bc00c408029e30299948008089aac000a082be430005e8806e03d124001ebb898000520807eb90003548062071be8008a0801e3d0063ec801c06ad040024080139f0093cc801e0c337800141eee6000100800e57006900803e08014bd01175c807895f374001e27cf280034,
  0x86292d00003c80020800d3d28f52080600823c51000220809002048003c008045a3000b0080820800943010d64800208002bd08005cb0052d9000a0802b4f043674800604b078000c0f4440002a0591e400360800191016500801a247e0400060e0ec000ea080153d0148e4800a2a6df80024081d07100177080fe79ac2c00120800fa7003df0801208008dd14bfcc803c4dcd94005e08004c7004f688102080ce47000354812e0801db701661881a89ee60800e005d8f802c8029fe800da5adb040058080005308000611865dd00964a0f88004a080014b11f08c80180800509004cc4804808c514900001480163f2b98001408079d90003a08046080107b0021548032095fd39000010802ebb5dd4009c080775d00543c80aa081c9c900026880120801511002fb48024185324022237767802a402373000080802501006700806a0c870c004210000832fe60880020818f3700038c8016,
  0x809f6d000428801001cf98001e08028670241bc804404657400160826680048082750f000588800601fc74000e080004f036b3080460800a61005394806c08006c5016404804a08191b90021f8801e11d19c001c431c34005ca55e940004088b9e50000248006080090500b2c880427754ac00b4082ff4d00021c801e06441000bc0391780016080098506398480140800bfb010b9480520800503027cc0801e0800dd300a2cc812008002d701bc24804a0470b001a4081f5af0000b883880801a2d01f7888104daec90004008017cb0043b0801208091f301046480da143d38005a08062e90182e4800a0dffb0000e08003a102f80480341bf0b4000808040610003a48046738210003219d0cc003a08008e10036d8805a080e4230026ac808a026a9000920801d950e0884803cd5a4540042084678d00005080b2081e257000d8c807e080281b07263083a808003b9006720801e,
  0x8000950688bc8014080013d05828c827651051800ca088aa3f000084801e04a958000c0800095111d80804208d06b700003c811005b69c003a080118d001158807808034570486488080025b08003608007eb03232480420802335062998800a0359dc000608020fb0294a8803c130d1000c83e3a2001ea08096350007d4814a029b68009e0354ec008a08000bf012778800c080014b011090800607967c003c0802519005c14802208000e33c27a8803c0947700038ab7b200078080026900a79080721f6f24002e029a30001a0800d8b002dac80180701a400220265c8000808040b70007a8800a080030500f30c8008080108700842c815a08002839e646080180880b39000030805c39f5f80468080010d0ac17884380a43d8000a0802e390141b480840808f9f00021c800e080f9e9000bc0806008004a900f5008004080e61d000108803001f96800120800463003624800e,
  0x33da38000408001b1050c70802608011fb0011b48016080026b0089288006080151105e9d480183bca2400080499b4000a05bc38003c085eecd00006080142d6098003a081ce65000a8c8026080094d012b78802203495c00140801bd90097fc801208073c10010b8800a08004810148d4800208003ad00e230800a0308c4003c0801e2f02c85c801208013bb0014a080721fea74005408000655cee6c802409f92400120802dc700a27880c684ab84000c694c5c00a802a06c014cc2e694001006ffb400361b8c1000140c58d800c408011d12de4608150080730d004200806e08003d102144c8030072e9c0070080137b00780c807808114710001bc8024c41b5c00320c28580034080001d08000491e4f21032ac0908400e608003f100b3c08058a3e5d000aa08016b505fc448004040b5400500c14d4001e0b0df800186954980016,
  0x802975005f7080fe5740b402e80802d8900151c80960bdb3803360863b2900002c80780803fdd0239bc80100800f0b0dd07c804e33e880001e1452cc0002080035b09ac4080640800565a373e88020080094302594880167913ac00623921680030901c58001808002590681b8808805b068001265a6b4001e08001a303b77880020800fa7056c0c801201b920001008001150c0600810204d1cc00bc08000e9012afc82da08003f10476d082f6080552700ce9c800c0802197000d84801608001a5008e2080a20800c5f2dfd74800642ab3000980359e000427e25f400061be030000a0aa2b6700000c80120802911000588802406d5900038080fc79000ee0805e15942c002a08052c9000ff0800808005ad056a80800c0849eaf0000c880481fe308002809ee86900001880327f9ebc00660954f800460800de70043ec81b2080413b002108854c2fec30036c,
  0x8001370acdf4806608005d1004e1880fe0800bf55ec63c8040092d95100000c8390080422f01581c816e1f6da002be08002f90800709009325001a3b61d0002a0a2a940004612774002c04274c007e086fc00012061c94004821db74000454030c00722252a001d608076db00126480a8051c5c0022080715f0008a0800608002a50c55bc80082fa7e4001e1b24f8000c08002ef025f30802a042b24006a0802d1f0a942880d408006d3010ae0826e020f0401c41fcdbc0078288614003a937d280044964c90002808177c7000f00802605f38c004803319401a20829c9f000de08048d0e5d0016202b3d4001a08093b5001b0880960811c3f00026c8028573b04000208015cd007a188024769cf0000a08a60e1000024803619bb7000200800a751ce250800a0800b0300453c80440800ad9450b2c802e0804db30009788024,
  0x80006b08006d90433250022080024b007ed88024080009d08001374daa21003c0802abb0025c88018026628001e0802f2700a7ac802a08004930ab3d880487c3ab800da5f9ca402e60802dc5027648802408031c700213080500824575000070800a08016690028a48090a2281400063bf9d0007808003e5006e40804802085000cc08003370639a88080733fb800120800c91002a94801e080098f44121880162e941c0020080a4570012f4802e0855a7b0000f08044080454901abe8801e6587bc00240800269095eb480040801fd300a47c85d81b0ebc022e250c9000fa0801279010c8c804e0477c0003008012bf0f8820801a08035c3004534807833094c001818a1cc0004091687f000024800c0801163003c84802c0810be500364480061f45580018750898000a080abc5000b94800c080004f08004eb0c17dd006c1409dc00fe0862e800760933b2300003c80261800007407aa0804c080c1730008288012,
  0x9cea9c000c0803aeb00468c801208003350cb358800c24f540003c08002ef3240d880121f57bc004a080574d001730802a08005c90800617004185008a6a80b800d801e5a80028081096700118880180811c7700028880089c2d6800280800cfb001e7880780f2e6802a8a4f1c802ee0803f0b01d90c82a0080357700613c800a0806ae100fa6880480552480014073570001c080268100b778802608000c101421c800a080043f047a18800e1d2f940004080009d08000c7235765000c027f9c0078087359500012c801808008e90023f480241ab56c004e08023c5021fa8802a08001a36e57948140082d08f000064804e08040f70012b8801036bfe800300800509339a98803808005cf009d2882f48a66b0000a1916640042080457d03f4f8804808013eb0017b880600812175001d58802c0a6c665000010801c080017f50ed588048081c41d0000a88002880244029a08002411075708004070d58006e,
  0x80059939ed7c803410ad9c002c222f34001c08ff1c010a33098001d8080470f00b4f080680800223013f008376201e9400a208001bb3f459080200805ea5000a30801c0805cbd000a38800205e9c4005e08003fb005778808c032380002808094e1009990801e08007c903863481f4080a9130004fc80660802597001cc0800a10764c0044080078b07352c8046049a88018c080103d0015008018020370002c953068003006975800780780280070080363500097880f008011f50078188026047f540030080ae9d005cfc8060080303700ca0480ba0800db7015f6882becf44ec0166080002f08002ab07e541003c45a21800141d87600004044c88001208019151443cc80060800b1500f3a8801e0ab21c006078e6ac037409749c011a0820e790002308096083334f00017c800a0803ec90310b08054da7c18002608026cb00248c80a80801f1b0aede4801c,
  0x8deb000183f2420007821a55000785645c0000a39893400500830bc007818b9bc0042080164f063ae8814444afb002646e660800d00eb96800240803daf006c6080504ee140003a36df740012080501b000ca8802a0800b2d0ca764802a080015b080050902bb01009008006b935ce20805c08000b3080057702a0090102da3f140072061dc00028073710000608005cf469e54804808001917350b4804e14a138001a087496f00002c805a0800e0906c6d0805808003ad0f0de080120809faf002454805c05e4740232080051b0044a08158083228d000070814208001cf88ded48140080f80500337c828c0803413001d1c80b60801fd3001c28800a080249b04f2b4804e080594b00244880920801aa7005464801e4dcd98004208000fb05ea14804c01a61c000e18ec600030080419300d600803a080021d0800223009bdd000c6331a4001a0800d8d45994080460818e4b00015c8014,
  0x8003770492348084080020b0449b480d6080370100318081280800c89008e9080b8093540000e094ecfd00001c80ac0324840014081a9ab0000ec803a08015c5009b70801a0800c83001f1c80420802629000ec880ee0484bc000c08057230278dc801410630c0072087813d000178802a080cce9004eac80520809445002700803e0421b400cc08066c501f334802e0632d0001e2e92840060080002b33d074803e080269f00e22880780efa080030080063d00c8788192026b6c0226d12488012201dc14012a08000fb08001190111c1028e0802f090011c4802c01be8c00a0abf6cc002408000619eee0c80181ac58c00060803b9f00922880302d721800440800455020260800422e5880054080138b3af4708084080052f0291a880141e334000fc082a979000128801e080016708002a507098500460800a7f0d0b008002080590300570480b820bb3c00d40801ab118f95c80e80803e1d00285c81e2,
  0x1af2000042b4568006208003e500448480480800b650050e4802805a1d40032180ad0005208ab9400360803cdf00d740800e08004250800529008325004803349400d015207c012804bb3c028c080c919007044805c044c2c00a822540c028218878001a408020ab032eb8802e02fba400ec080018d01027c801c0ecc4c002a2b9998003208009e317ea148024080136707fea48036702c20001e02ec1c0078aad65c00a00804d1b0002dc80187ca5bc0056450ab800220597840018ae5f340006c95868000c4b8e800002a161640058080035b00b004803208082c7000398810608002d702bc7480ec0817fdd00097c82d608025bd000a88819025c81800ea44499c0032082d47b0003808046080c2d50034d4800c0800593140eec804a080899b0005d8803a0801a0305d21c8030081591300210c801e09ae480002,
  0x80c7fd001b1c808e0800d1f001cc8802a09de05d00000c80560e87d802e20801d89006d3c825c10050c004edbc3600054080085117e4588036080028d4bcdd480380ba2140036080827b0007108034080009717fa48804a220264000a04e5a0007e1800011465a14c03e0800371472a188028080adcb0011888096081828300017480082714ec00a8bfe64c0016036f60003008000833ee80080a2080044f0056f4805060cc1400460555f0002c022bb8010008210f10008e8800e0802c870384ac80420dbf880022080040f00a68c808a0800335014340802006d70000420800e95002abc807c0802b6f021144845608000a3019608800608029a10016bc82de0801b2511b9f0800a11f8d40014368374003a289aa000080800e3b57fcb080540805e490002d880b8080109d00b898803c08002c50053408006080009d08000b5675a45001443eb14008808063b300227481620816a2d000768802c,
  0x80128f05df00803e08007130a4c2c83d208002ef0084208046c98d540038082ed390000c4813e0c1f5800d808009e337fc8883d80808b91000308802801b498007a0803dc901d66c801008022db01ad9c8026231a28000608b1d3d00007c802208003b93ae528802a08014b70734c4803e080028100a558801c05af0000180800e95012bd080120804429002a9c802437c5cc0072080046303cd8080661f33ec0060080048b3b2554802008012fd1f6ebc80169f44b8001e056eec001a08297bf0001b882c80804a8700055882cc0800337004df0800c0b4ed800a00362b8009008051070006d880bc08021f1080800801c08001c90215e880541764600194249ea80010080155f12763880242b5570003e83d3f4003a100001fa86ba08002231bd4004e08001c1096a0080b2080003b08000b5164c05001822f7dc00260821ae50000a0801c08000e508001df02de29008602de6c007e0f1b200066,
  0x8021a10602e0800aba1734013808065c500774c83841693ec00b492b31400200842961000094806002b864000c081efc1000c448070090c0c000208001c108002090a4e9100602299d00078080003b080008b0575810034084f363000138804808021e503d00880269139fc000c08c084001e12d3b8007608016c30ac704816a084f9690000f8806a08971e300003c80680801d2300b17c818408000a703167480c808000e9177aac812401c35c0086b0982802b61cedec00da0910b5500002881180801343001ab88002186224001c03e09400120800a8b00d4b8804808070c3005d48800c1d9640002408011ab0d6ea88002081f3a9000c94801256a670005208010e73d557c807a0536680078080065b003718800a086665900014480380d94fc00720801237007960802a0800cb314905c80e204de68001826b4880024080035f061530803208000e30448cc8054080429d0049f48022,
  0xbe497000f05b2cf000980800e8702798081f0080080f02aae0815e0c9990700000480369e1fb800480825c7b00062881a8080023904dda880020bd8e400160e5ed8006c068010003205bf7c001e080217d005a50804e0e253400340818d570000b480080802ac500066480046ab4bc00e467c53c001808052ab000a2c82525a2fb8016a5812cc0048080090502b60c800a08002b3018fc08020080293f003f808090c44ba0034205f2dc0042bda9880046215f64003c08159cb00050480320804223001550807c08018a704aa78804e08006550043bc802a08008a500b358803e06130c00460c720000721445640060080139100ae0c808c2033a4004c08066eb00650481080800fb500174c800e5d808000d6317ba40024093169b00002482e808635590000548002081d563000248801e08003ad0b7194801e08394210000408012082a6830009ac807e,
  0x48ab30001436b828028c080008b08001330313510072080238f0082ec80024822b800520801b65000a2c8002080073702f420800408009ef02f83880e6080025f08317480a619b9c001aa0800241040d94805c08003ad02a6a4822256be700294812e58000c08001391eb1d0805808000e9080010f02e9810002080247d00643c801e08003e57c6b4080a20a4a3400520973f4700001880180792a8000606f3fc0024085007500003c803603caf8001e080230b06ab54801a0391e80034083a4d1000150802a5b1d6c001e08003ad76da00810a0806f9b003d7c805e08038650005d080f011d8d000420801c3318d6d480260806079000580800a41c64c004a08096c100fad88012081ace10002e480b20811baf00051080b008003c70049f0801c08002f901b85880663559ec001a080dee3000208800c498620006608058030004fc801c0626f4011a0805171019e4881d6080017b24d634812a0288a8006c,
  0x806f7d014f70801a0800c110140cc801e16096000880806fbb01e0f080ae0808f15000d4480444542ec001e080166f27bed080300214d00034022848009808020b9141958801008000530f0bb8806c13dac0000c08000c1b4958880480801d95000be880260800abd30daa480360330a0016205726c031c05c2d40284080c70d0002d480e808001510df7dc80660801bd704e9c0801e176e44001207f62001d60800dbd7affe4803a0800053080006d0bcdc100c208238a90005d4801008003ad080076d003fe500024c5c98000c08000a7032e008016083f9eb000084801212afb00014080183500b00880100957481000018802c7bcfb002382666a000e0397ae0018605f0e400044267bc003244f60800640801afb0076e0801a0cb68c004039288c001ea48e300078104340000c082b97f00007880481cfd8800261ecf1c005a0549980034,
  0x8005cb85be0c801c245c4c00a208831d10000f08078080019102454080980802a4f00fbb0801e0ef5dc0064080169f000ad480aa0804b6d0258f8800c080214100eb608004bd127800380800d8108f3c8802824f048004408014b103ff50801c5004d80026195e3c0180036dcc04c2080042d00ee48803a0296640068b817a4006a282c30014c080052f727018803608a467500004c810e080035f022450800a08017330028ec803c07edd4001a05389000460800e21103bb4801e084558000c08001cf0146d0800c67c87800d22b548c00380faec4003608000530530a880100803d1b00052880361583ac001e0668d0005a080092b021c2480303973ec002a033a08003c080018d13c8f080501d683000e202718c00b6055a2002381077f0000c04966800600dbb5800aa0818875000194804c080a907001a6480ae,
  0xcdf05c0024461a540054415c2c000608000e9080015d2a33c100bc08024fb04f3d880049a91400042080e8510066cc8072087bec500010880a208032f902103c82ead816c0032e0342540044080032b1354dc802e08002230150008038080006d04279080040902b3f0000188042080d6bd00098480d242b8e0007408001cd0f273880720871087000044805e0800191080046900c7f900780800d2d012d9880180c1f08005c080002f08000ef071501003c0807fcf0007d88060b202280082080134500c59480980800fa700d2ac803008010a30ce1bc805808012cd1473e4827208004d500e36080be1875b400060405d800020c8596b000004801e18b218003a083b87f00003c802c0840f9900019480b286113800921b241c05e60801fe70049f8801808020e3000c7880d40405a000540800e350017f8802e0800d2b0f9e0480381bf9040040080521f00656480fe0803ee70152908016080c289004c2c80144fd2240078,
  0x42eb400160833e930000a8803c0800f53091cb0802604211c003cc2ad94006c2a962c00dc09ad03500000c80c00c0fe400c009daac02ea91dac8015406f24001fa7c4c54001208007f701aa98800a032754005c0362bc013c08000bf1e1a04811a0e4ab000b605858c00460410b8000808314b7000068801227838c001c08002dd05444480020b29a8000a0816b49000654806ea5638800123ac15c000408012df0bdf8480260806695003020805e08000b34f0404800e04a6d8006ad5969c00da080164f02168082a608c812f0000648366abe528019e080277f0022ac800408001390800455018b7d0032080043f0267408004527aa8001e081a46500015c806c03c654004408004bd004bc4811a080038b01b698803a0c2f3400500800e2f02d484800c067f84000a1f0428000cc356700014080a3210046188016,
  0x89547d000100802842b790001e874b54000c01c9bc0248c21a1c03a61234800036292c2c0056081f12d000b48807e01d82400a8281d94006609e5bc30000108118082b4830004208008083db3b00013080be12684c000608438950000d8815601c2b4005c027a6400460802f83008a18807a198664003c01b46c0010080015d09edcc804442af0c0010034d1c006c01d16c001e08000b508001cd015511025a0803ae10004e4829ec31ce0000808030d70070f08096115fac000a03b55000624903f4008e084750001a08016e1051aac802a080178d075f08804008708d900004880680809733000fb880420806f53008234814a084b81d0004408036d7924c001608002dd01bdc8803e0909ddb000034803408132f1002eec801a1ca4d0007c05a58800ae05b014001e01cb000126028344003205b9d0004e,
  0x806ceb0003d480dc4f79dc01520479b000640622680006080f02b000fe480da0813919000188812c322b50044201bcfc01344d10ac00cc080222b024d7c80240800a81001c0c80040ffd2c0024080036d0e6ab4800e080023b011c0880402158080020080010f02f878807c08004a92348a0805408030e50298c8802a080041b00fb04800216b6a00066080552b00e3ec80042bfecc001801b084007e2107e00006081cb490002dc809e045488011a2b250c01780831a4d000654804e210be800420800f07010494804a08bee8900004082e81fc0d00016090bc4009008004250049ec80664efe58002a0808f4b005304803c08009230e5c5c8002086627700008883762ba8a4001401e58c0070080032b00c5f48012081b5150000f08008080971500f5e080420b3cbc0012065bb800062c96d400220801607014568806e3994ac0006,
  0x3f53c00b8067314007a08010f301a9788022082b54f00015c801408013bb08ae14802208002dd00dc9880540873900030080051b8be930802a6bb4f400a20221b8000e035c2c000c0800233020b348058080305b03fc0c801a100006106e3e0809a0af41c001808052c90016a4801e0800be90dbb40802a084040300006c801a03ed28003c080de4d000140816c082a901000a68802c051010000cc790480018080489b00dcb880120800641253e7c807047bfec0024080503f004efc8044080fbe9001444800a04446001f40887ed1000098813c23220004160396ac0016080e609000738803002f9b8000c0800151080017f063871006e191614004e087c2110000c8814887fb8801280839923000088806a08a3b350000b4800c0874afb000084803208005177b62a88028b25cd8000809ac180004106aa00050056080001e08003710b65ac8036082982d0001588066,
  0x80fe57000f24800c0231540050080975b006cac801e063308003008000ad04aac880040800dbd0872a080120804a4500d05c804801ca1c001208000c102c268806608007cd00462c8012080022dc21168808c080050b0046008028ca0170008004933006961d63bc020e166ae8000208001f704caec801e5111d8000607cbac00220e2f38001e08005ab06b2bc80444d35640018cc203c000408000bf1bb78480182b24bc006e08006b90404b0802a08000895704e4800406a9ec0018050f340050081e15d00043480460655c8001408004e10800679005751003a3d4fdc00124a33e8000e081937b00069480702dd35c00bc43a05c0010586764002a0800dc700fc3081980802f4d00a2c083b0081a81b0004a082ec1eb83800201fd5b8001603615c0062083bd4f000098805a08157a90002cc80de785f18000408012fd0049e0801a,
  0x54420007a0804339004b1c802451dc9c0034b0598c00e02eac44041a08001df0f170880d008037070008888026080067900240480160fad10001e080028dd82724800c080018513a1cc80320cfba8004e08eb715000044806a026448001e08000fb03bb74805408014d500f144809626b24800080817e330001b8805e08020110018fc806c09c86eb00000c81040800c31001cb481fe08049ab001370808e08001e70337ec8074062ee400a006ed0c003c0800265009f24817073476402c20864bdf000030803802a800005a0217b4003c0802ecd090cf4800c02f68c000a0f3c18002a088ee4005402b20c001809875400b64a747000ea08007eb00397c80040801a1100c05480060212b80096410394014404ec5401e2037c90025208058f9000ac481c6080a55300a98080983fdc30004e080599f00398c80a8080ceed005f148094,
  0x15e7c800540800f0b0012e080820f98c4002a080387d004548809208c474012a0800043449790802a080680300030c8086080274d03dfd080d0080059900dfb08048031e00010808001e711d6f080e0080e6d5000bf080d008000a74490d0802008024cb0b24f0815c086ea95000028822608045af01089c800808000bf080063d014ccd001e2eff00002208027530121a4807808002f912786c801408d34db00007c80de0800b031f110880047dbb600014b24e48000408006f702c190818606828c00203ca35402ee0477b80058080020b02d9a8800808c488009462d8a000ec03eb58000a08000d30340d4803088e5c4001e04d1d8000607ef24003c0338ac000c2000007437394801859de4c001e0d1a9000446dd2a8001e287794000c38317401360801a2d007cf8818e080021d080060d00772d0070356c34024808002a11baacc80520ae768003c,
  0x8b0dd900007481180800ffb0013a48194080078d00275c80b40805d790018dc83c001d91400480802c5906f11c808408015250012dc8006081b4f10000b8802a2c437c003a08028070011a0805a08016a900de3c800e25a0f0002816c440000c080016707057880060802bfd000e4c801801aeec0060080009508002e302b5fd000e0801dd7000850800a6b07fc0090080bfe1000e1c807e081f1dd0002a0804202c13c008c0800335290eb48270080166d0103cc853abeeb3000060802ba5054a6c806a7cf7100008088580002e2b8744001814ae34003c0305f4002a08010fd00b2088008138bc8003a17f7b400180802813009f5480260670a8001c08046c700af50801e08016e5009bdc801e08000890b5ab880080803b450124b880b8052c980006084f00d0002ac805a01aaa800f203488c00a801cde4016e0720e800580804c7900d33880300b2bd80008,
  0x803b53025634800c08021730082cc801608001750566e88030080027705eea880200806b270171e8804c0800641070710809e8ebd3c00c0a6b72401429a947000320800e35011cb4803429cb8c001e0800f5b182958802c045eb000420773840030a75fdc00161643a00030080028d930cc080a80276f000b40bdb2801161da87400900588c40042d6db180084080af57000370802808008bd15e820804e0803e630012cc807e1575d8009e08000c508001a30a30b503282f57c4001208003fd00685880427bbab400500805c09000fd48288050e840034080041b1cdf1c80540804fcf00237c80600802e3f00d8fc801a08060f50003208034080123713360880120800af3001dc480540509ac0008756f2c00e40802e9d00166c80521d56b00006472d34003601e018004282d964003e075148001c0823c05000180805408cb08100001881a6,
  0x1c93f0001608a5a3300009c802a08010b1037fb08054045f780006081c0ab0001148032071c68003a08012710014048080081d429000244803c01fb940012033718009a1f739402fa0803fdd010080826a0837ca50000cc81e67abfe000b408004190f1d5880364add2c005c080045505e2148024157afc001e408e90005a081458d0002e480120801c811147b8803c5bf8800006080588d00674c80060247480084080002b0538a0803a10e47400620a076800365621d4006008a46cf00004480280a2a5c00746442c40018080015d01d9b480647b7044001a082e19b0003b880102d1c98001e0879b410000b480140807e91001d74801c08020c300150c83f208002a1007b088016080079f01e1a480502e2b74007008001190361bc800834522400227b35e8005408026cb0063f0803238035c00163366c002c6be9aec00b4,
  0x16f91c009a082a385000120801e5bc5540078080eb850015fc809208006f7007ab082220805ea500051485d4248f1c000208065a500c0e0800401d0e800360801edd00f1bc80da080a52b006ec88004049a10001a1f22b400180a9c84005a06d568018c0810ff7002440800408025810125b880380801b31002ff88034026460000c0802f4507bbb880060802fb304fd1c800808015c1001a6c80400801b550081fc8056080006703800080ca08032290005dc8026294c2000280802335009ed080662d477c00544c833c00240800d031037f4805431803c00620ac808016e08013070014748294080162505c2848480d91e1c00360807b9b01773880181c50b8003408000d39d33208012080594b024a5c802a080056500b478801e027a74004872de6c001e08007130088208008080001d31d350805a094b891000014802a0842d2d0001e880b23364a4002a080808d0071108080,
  0x80e68001e08007571cd3f482e29f418800c00822c850001088092080cb71000fc4812408002a1006dec8110045a94018c19e52c010608004b100aed881920800f4f0c1e3c8038080a33100e414802408011474b0344801205eec800060aa614003608001850d4090800c080044303ef38809408009f500201080060800dc94cb7148024080332f008d3c80089e53ac001c92b8b40054080293f03707482f40800a8b01a3c485e808002d70c23f4803e0afbe8001cca410000aa30c7dc000c08019cf00128c80220812721000ab0805408008cb1fa4a88026081181f00413c807002124c00200800371009c7480463bb0b00008080f6dd0050208024080083f008f188018080040f100868802a08134ff00158c800601e93800400800427003fa8801a0804c4b000424801cab00e4003208dffd500005880604030d8005aa0267c000608019fd0293d880401bd158002c08010a30105208006,
  0x8007370deffc80981ef67c0028080038f065d248044a9598c02d0080184900d1bc80a20c85a000d6024b4c003608247f10000a8803c6de330021e083fbcf0002bc8058080015b029f348018080230b0221ac80ce09c4e80046031e6c006608000a308002c501f2c10156080571300147c80200804bdd00109c801e0a923550000088060d757080046080044f01b8dc80840802089003a4480320220a0006c0801bf7000d48804608001bb29906480a808158c30008c48042080013757c5e880622870840100073b84003208008cb005b00832e3fd344007a715db000ae0a466c02280802b3f013934812008003a10581e480c0080013d28524480f01a68dc000a62c910003e081000700061c80700805c7d0004a480440802cef000664806a245b38002a0800df3001b6c8018859c2c007e080119b001428802007cbe8004e11984c000a0800a9702a738800c29de10003c,
  0x5e4e800020b9b9c000a0800095028350802a4fc524008c030a4c004008018df00540c80ce8c2e9800282e8a9800c608005cf27981c8098080024b00a50480ee08002ef0247808128144d1002a4080030103502882665abfd4001608015b5001ef080b60fe84c00580802033100dc480680807aed009a84808813563c00320bfef0000a0801dc51a7b4c80120801d71005718800e09929c0058080d4ab0001a480443ff2d4002802bf74005a08000950720008032080011908008ad01078d00100f2e7400080803871005a1c8148080341300e66481ac0808885011ce4802a1bb3900214092773900001883020816f51000164802808001a501ef84801401d764003c080015b099c2c801008006b905c70c80020802987007fd080160979ec003e080675b00a108806a080121f009c5480540800de506489c801e3587d00054082dee900049880424d06940054080291103bba48078,
  0x801085001f2080140e89d800120801e0702de74803c08006070ca864801e0803d7900226080a80801ad5002b3080a2080227f0fc47c804631bb40000c0804219038088801e0803afd003a1480981cd9a4001e09fe80005a0842e3b0002b4800408001d300e34c8002080610f002440801620f964006e01f8080046092f4eb00000c800c0560c400327fc2b000ba0703640346081fff7000090802c171518000c080803f01154080300800071080024b04846100101b93c0005a08001eb0ec8bc806008037d50009b48090242814001a0800377030c0880120805395000454802a0330800198081531d0017b083d616683c0024080006b080023b0a2bad000e080094d12c740803c0b62780006d11d340064080002b1e873c805a0804ecd000b408068080a20700c310804c083b2c3000438800c0a1c40001a0807603007a248048080144522c8c4803c090c6690000148064080028d007c74803001f6d4002a,
  0x241b4001e08001c90d80088030484828006a05ad4400aa05bd5001120802b2700114c815002de94000208014cb018268806403cb40000c08005155eb9a8810408032150536e080168f943c00e0080694f0044cc80601e004c006485b99c000608017090ec220803208028bd00c224803a462708003c080221b052d1080141590f8009c0826f8f00007080960800e8f00245c805e08099170064f88098080b69b000a7880f401d910033008009850020d080180802d070b40608068032cf00066090e8400f407ded40014081482b0033d480a608002ef09715880622e36e400820828c0700066080e61cc9ac011e022b48010864dcb8000c286d10000220b4a400a208026cb0097d880120d025c00060800edb0014988046080472f02d3cc803608000a301e180806e08016b500bccc80ee1145b804aa3451ec0014b1820c0076,
  0x179c30004602982c0018080beb700039c805a0cfc0001261a6244006208000df6b215081bc08001a56cac58805e1a208c0036082d2470000908038081e34f0005e080a0080023300c2a08230080078d54ecc0806a080a97f00072c80e0581e24002e051f30008008003f5025db0803c60f95801900801b410026b8802608028bb018e5c800a0800071080011b04d7d9008a02229c003220866000160bfbbc0086065de800882cd468006208010fd00dc7c82680879ea300015c805008003b9007fb480d66d8c48026c08000e9076d6080040a489800060800bb700a344800e0815ac30000b081de080042d00a01480320803ec3002cb0800a0805cc902b674802a5bfde80038080671901404880180802a73067bf8801e080163d09e30c80104060440018080125311b6d48006270270002c02841801b00801d950018f881de655254029ca6d7a4001608050710057788002,
  0x805ed9009ca080105f370000a2080045d01fb2480140947cc1000034801eb49b680076080115902f814800808016332c788c803408003d10ae9fc8012021330002a0800dc9002b5c80780df58400b408002a1ce6db4808c080a5cb001b9480ca019f9800f2080264b003e0c841a0a53a002e209fb5c004e08017e1060e00801264681c0064081895500014480360800c6d00f228806611a2f4000ebcedc0000c68a8f800282d7698001e088590f0000b480120801a230287288038082aaab0000588006050014002279e37801140802405000690800c09a43d3000018806e9cdd9c01540803091027a4480c6375078005408044d704044080ea080085d48adf4800c0801229004e848014076bec018ab48e3800920803055026d04800408000ef05a024806201d618003c080091d0049d0800c080080f00bb28802462d130003c081485d0014c8819c08495d30000608098,
  0x800065080045d071689001809275f100001880bc0804973015fb0808a2dfc94003008007c900c07c80a003c864016a088018017272306c006c0ac4ac001e076350006e0801b7302ba54801e0e09d8000c080004f0832c0807602297402121548500010266c70004208000df21375c802a08002bd01c6c8804808000a703709880f60803707073d34804e08013df03876080020800dd300880481240b274c003e0800e1d00428880300808e01004a6880d00815b1d0009d88044087e067000130802a56476c00b415631400e40887aa300001c813208004190aa068851c019f100034080103f02cbf8802c0906f37000010802808008338b61a0803c08004fd02491880060814f4d000b4c8014080c96b0072d4800a0813969000ae0800808000fb9d2b30803008872d700005080e80800d4f088b6080de02b62c0006c6d3380078691518003011b1e8002489a3c0001a0395440036,
  0xd1e5c000208000a7048158803a691e3c008004613c001808ac6f300004c800a020880001473446800340800fa71cc1d0807e01e3fc012208010851ca930820a01ae9c00120819d8f000208805e6002dc0014045e3c0022080349100051080840dd1a80336080413b000ad483c208010f34e87f8801008002a5028c088008037dc800240803ba5001960801c080003d080013d0974e9006608006a100c1a480240801b250055148002080a231000a10801e05aa0c004608000830600d8807e0837ce50002dc820a05a7f8005c080c5a1006200809c6e40580042085ff75000034801001d3940026080127900a808807208049690003448012080730d003bb080340d3938016408072e30075e0820431fe5802b2080138b000dc480ea080cb99001f60804603702c00600223a4000615ad88000c1916700026080130d03b3bc80042edc1c001e0464a00024,
  0x80042dc77b8080080802af100f0b0801e72d9b4001008004c1008d6c80360817c6b000eb880020803b4503a46c80960800dcd10d308804e0613f401f68515b000b408004195845f880200afbb6b00000881960541d4036c08002830b6afc8012080151f001b60800813d7b00012a12bdc006608002f9012ca0801e080006512f64c80ac05f5d4002608009d90067c080121374a400a208332ef0004d8801c080105100ab608086029f44006603c9f80012b07e84001c08017cb006cfc801401b314003a3c7b9000368c5fa400440803b2100157c80305ce0840040a6a49c002a0800acf29faa880d8097338009e08008299fd304823e0801b4f08cf40813808009f700d7d084980faaa0002c92f7b8004e171d34002e08016390ae4b080e60fa27c00185a8a040030db2a7c002a08003f1080062f007a61003a0800335080061700855d000e033c50006a,
  0x8d324002c080327b0038d4803a080175d0436f8807a15262c001c080006d08000e5023bed001e04d640001e080f17b0029dc801e08029f302a858802408078e500bd008042082577d00015c807e080032b12c7808374080085d0026688054080619d0003d0802a3dd45c00040b580c0036ac32480108080bb2d004ea8801e08851e90000548006c1c710003807fae0000608031b1000d0c804e080045d029a98803c08028510056c080540800ed13a3cd8808402507000b8080044f0814e08032047e1c000c68b24400b89d2684004a56bbe0005208013670463d48014284dbc0016508578006e08008050079948136280000377d66081e608008a52508cc80fc081a0ff00038480ea08001a306caf881ca080005908000e50e78cd020a05c0e000062507ec0036080185516935880cc82ed9000b8081e29b000420806608032cb00498c812008000ef02f22c802a0810d270023408026080334100158c803a,
  0x800059913788801e0800acf037f4480800800a8514549c800408019b50088ec800e099c38004008007eb012ca880060801ad7001cec800e26baf00016081116700444c804e1c534801ce0802921001d7c80540804d330003cc80140885c3d00010c800408001b10800617012dbd0038080122926aa9c80cc0edfa402920246a804681417c80054080089f357390807a09aad6d00001c80541338ac000c07bcdc000408e024900006c800e0d523800541824b0007e08001851297f4803c1c1b0c0040084dec0002241c58005808000a3021d9880600293b8007208023a7000f9c80303ec844002a0f2f7000200819fc1000110805408110e300102880483d1d2801b0322d48005208207ef0000fc805a025b000062021b5c001608001b7011cd0820608090e901012483ee15da2800980801e6d193e58803a08002f50325ec8014080386f00248c801e08020770b51e08016,
  0x44550001808059bd017dc080780807dbd017e5080540801a1719d98881040a1ce0003008000a708000e56d9fc1000a08000b517003480720800d2d0097088024080118d001680808408b9c8001ea571dc0042c86118000e49a38c0082080546b004758800608003b905cc04819a08101330030c8833002eb2803342abfd0004e08024d903a4c4800661f03800148b654000a60800d3d001b9c800e04ba8800241f5eb000060800139017084803c08000ef06d4d4817208000a751c5e8801e0b1e7c000e035c90005a07ad1c00940800923001d34801a6d8ac0000408000ad0c2b68802608002833fd57c80ca0808a4900097880ceb59d74010608039eb000ff0853608004193e061480045c0fac00180bdad4004801cc44001e44f940001a080062300850c811a69e0c8001c08001150187e0800e0829cab0000ec80240823ac00409af71c0012,
  0x80cf65003338807008009490426a8801e081e049000b0480f208420d30000e8801c0801319001590802c080059500c628800608024f500f334801c0800ae73a7484801408075970006c4800a0800853399dc88068ab1c480006051dac002e0800977b337c08018059190003203745c0054734fa4006a08456530002708072080ef950014ac8006084cf3f0000c0805a8d179400020dc988002810a47800aa02f33c00820d16a0000c08009ef01e0a880080804297022268808208000430794dc808aa139a002fc08074a7019b5882bc0800065122430809e080058f11786c80044ceb1c00900801499057024808c0835240006637b680024083cead000320805a0af65400d621c180000e0801885012dc481b00800e2701511c801c0802a9d00992480600dffbc001208005d122552880440800e570325a0804e36e5c400040806b9f0008c4800808008531ff8c4802a035ee80034,
  0x1acad8002008015cd02a578801e080025100e7d4806c96b744005208000f1065d00803010aca00078080092f01899080300801b591277d0805c0cf3e8000a08001af0262d4800c1a9a24001e08008c30cabf0800e0801b2f0a9ec480c44a94fc006c78ee14004425987400b8081514500032480500801bd1001fb4804cda927400bc03ca3401440807e79000a3485348788b4000a0802e6f0051a8804e290b74001a08526c7000068801e0815c1300010c808e08000e995e7a0800e1f6664001808016a9031144805e080013d01cb48801e3739ec001a08012df0a7ed88016080944500111c802a0807a110010c880240a5360008c0802333003b4880880897213000048802608452e90002ec8016080018500e700800e080006d035edc803437bdec00f00803659000fb480480839697000054801408097c30024ac80300923ecb000014807601ab98005c129b20031008007d30ee44084dc,
  0x317c08008202f94c009c11208c004a08075a100951881d2080002b080020b0bcd0d001e0f05b800660800053080010f25d6050120080020925391480de0803ee104fb00800c0800cc723c718802008014d5002488808a14eb2c00c40800ce33fd14c82cc080042d04dc5c8006080ad450003e8807c49df70003808001fd009b008048037ed000580800029080015185df410134080222b0009b8804208001a500fa4c80124be7b000460608f400300800955005eec80e04979d40096a0ce88000402aed000c808cccf100004081501aae600060080004708003351ef0a10016625dac00f629e72800180803a4b00f888802a07b57c0018021bdc003e18030800cc0802e3f00490080220838b730004d4802c591ae4000a02d3900008084ee1d0001408004057a68001a08e820700001481a42d4b140606632050001c4233a8002008039cd021bf8800a080bc3b007dac8096,
  0x46f80c005a08000710800191035701003203dd9c0070589c5c00062dd230001a60a53400d608024170316b080600800ffd00129081a00273d001a80a0380010408003cb0089d880e2080037100fe4c802608006855914b8812c08008bd192d708052082527d0004ec800e238c70003c08008db0019e8803a08002f5080032900faed003c3007a4003c2a99e401ec04c14c001a86661800b2bbcdc4004208001ebaacb80804e2ecb840002031220001c083f1df00022880020806f7900f9a48054083b5c100004c807208039790034d880300800a39004498807609df1400d808000290c9eac85be08010f10c15608050523600003c080151702f54880063be7b4003c040b8c0016c1ce78007e06b1cc0020d8cfac000ab35a88008c080359900181080180803a6d0007c08024ae756800180887c8008a588a840012043c10000c,
  0xc29094002c335adc01240807e9b008c0480180801ef70a7334802a08004c10044e8800c889d10001208005652c829c80d2080011904f998801e0a73640008080cca7007cfc80be09da4001260e7c9c00ce0ff5a8020e0700d40122080156b2b814880780800f6b01e0988064080405d00174080560800fad01cdcc80a0085e2f70000b4800eaa4488004c0800305085f2080360851a2b0002f480302e518c0008080329f0031c480300848ed500027480420293e0001008049ab0279c080a41451a800580472f800780cf1f8008c08011a50031c0817a035584018a08010510a17a880f808004070c3248801614196c00262f4d90002e309384003841a8bc005408008a5043a5483f6080268f0038b08010925110004a9a192c007e02dac0004201a3a400040807ead00ad4c800c07047c00960802afb013a10800e02cb540010,
  0x200ac002627f7b8003c229e80008208762b300003c81082589e4028e82941001a406598800720801b7f0a8ef4802623534800123a8394000c080052775f92c80720a4a98001e080074f0ecc9c8010092cac0032034918003c08008f97e6f8080181f31b0000608038e303490480520800cb570e1e0809803595000b808339a900030080de03be5c01ec02b0440096080213500a2c0802609115d100001480180801f910be544807863d5c40004080006b02b524801498dfc400106f317401ac01c58c015c0800139385c0c80fc08064c901a7ec811e0315c0027808002410d36d080a0080380b02e3b0800c080095907099880621464dc00fc447824006008012b500200c801e080556302b9c080160813d9b0006cc80122bb7b000540800f31004cc8807e0800c5b1cb84c808c0800e2101417480f00810f1b00014c804208215d10000d08022,
  0x22698001208012230045cc80143aa4f4000a0ceb6800060b073c009811ad3c04a8081adc100105c827e08870b30000a08046542bbc00120879a7d0000308042a6337400308eb36c000c4794e4000e080050b1598a88006080017b088fac80240800d037394d480161ad468001a0c919ab000004809c0800c2585c06c809403e5a40084048c6c002608688db000070800608013930010b480ba8c3d10004c0373980026049c0400be080541300231081083800003808500802604df6c000a082becd0001e080787613d00026054d0401ea0806c0500b67083861179ac00540802653009214817a0809bcf004058811872c168000c07f92000080804bd90006b0801e05f734000a0801ec702cac0805c0800b110049a8800a285324001a6e6a400070080021d0077a08044084b82d0000c880700a62d80030223f08002a,
  0x801bd7049a0082708006e0031e0804e67005c6c80b2081707b000180800e03b084000a046e9000080803feb002bc08022080174101d76c80e60801147053b70813608010c90021cc80180800611002fdc807242ca50000c1782d8002c0800095080062f027a41000408005cb71d28880020800fa1001e7c8040080006508000c5030985005609f66801fc08302030001b08008019a0000644640880030cb3f28000e10fbf4002e02c820000e4bc844013608014451290d8803c08018df0028e0805c04ed7800060803fcd04991c80400801337008ed483320822ced000128809408006a320ed10801408025e100813882bc0808f150002d080d40f7b080024305300002e080cbdd00627c80620800c2f180460813808026f50015108046090b4e7000024804e08008f902c9588020bdd3a8000a14570400140d74d400460255c0018208006b9044df48046080094f2c10f0805008000ad080017b118c310004,
  0x84a9c30000b480ea2fd9900030080042d1aed10803802f02000d608023830010ec804e0269580002175abc00660803c1f003d88805a04a83400541ddb5401cc0817ad30002f480660ab0180014037d2000220800cb5017ae4802c04c4a40018023444005a0810cb700332080129fa2f4009008005ab0ad2248010080007fbb650c809e0ba5c00036080009711f3ec8042080b7cb000770801802e6600088294c9000740800301005878804202efcc01d8080033dc27204817408019a900810c812804d74c0046080102500195080cc39e14800361e851400382608fc000a022548000e01b91c00dc08039a100d1f48006026388009e11960c004e080eaeb003f708082080003509ca2c800212c47800660802f75007714801810fb34000608010930072e0801e08100400462525b801e813d6f80024,
  0xda2834001ecac9c0000c09f788001209ef347000014800a0801115000e10802a5dc2c4003008001cd080076100a6a500a8080a93700321c800602d42000540558780092080266f01bac4822e080033d418ac880700801f390cec28801208011d7002e5c800c12acec002c0807859000fec803408007e10032dc802a81a33800207a13c8001c080097703d0508092080118d34fedc80540802cb700121c801e3c26380030be39a8001c082183f000990803608f895900002480d40802441001f2480400802a55016f8c8126080022302f43082a001e9f000e004d0f0016008000c508002a10375f1021e08004b1006b0c800a080b465002b80801a0855ef7000164804894d9140070354a8c002a0af098000801a12800302831380036296794001ebd43f00022080351700b33480565067800148080981500033080421202ac030e08003b311b250812a2c09c400fc,
  0x230d3c0096081b2d5000138810a080014b12f7ac8226a28d7800b4080060d019470801493b8a8009454cfc0008008277f30008c08072042a1c00120645080088614b98002411ee6000240800b57538c98805a08064c10043bc80142202f400665a347000823b1cfc02e208031430534a8804abdcea400300801edd002a74809c1e707c00d208082930005a880f408000e37c323080b62d4714003c0808551004424818c080006d0449e4800c39634c01960800d81010bf080f0080e521004f508024482a78001a083767f0000648022c7bb7000185c646000480802851024810801e080148d04b6cc8036080e401001ae880140800cfb00778080f4080027700739880f20800959009574804808004d501ccc48084315f3401ea6d1bc8000e0520b40010598e0c00060800043a8c000808008000df08000e5040d0101f855c450044805a4800002,
  0x80215f002594800c0800be9085e4c8010082658500048c801801c86c0006bbd3100078085604d0002a08090080102b02acc0836c031fc800d818e6e8008a45396c000208010b1022fa080180800b8d150230802a0807e430006048028a456140030077a840048029d9c0012091f7c70000188014084f57f0000b080a2080338303b894801e04d170000c0822ca50013b8801208001af00c79c802a080019108002cf009a0100c608001a54c07fc81267b60b8046e0c02871000004810ec36c10019e0800f4f003154800a08a3079000060804209149fd000024806606d650008c226118001c08095e9000240800668a75c00180aa2ae300000c804808002c593d104805a0802a8b02364080a208003c71168ec8006080f7310001b0801a08006f7389eac80a608001e70757b0804405af580048664d380066192dfc02a6081c08b00014080f408031910036188036080258d0058a4801a025108009a,
  0x236d400460801c09009828803e5c425c003a47b81800140e9090000c043cd8007602313c001e08010a30016b0805a0813f6d0010d480380ca61fb0000048012080741b000ab8806c083171700073080c6513f0400900814c11000d7c801e0800dab023e2880760b2a3400901bd7dc006c08003f562baac804e080ed790046c88008080006d09f9b8800608010870d80148076080e4a90001808002839edc00361c4b30000608014210010fc8012023fe0012c2336a800c408023e302cd0080b4085bb73000108801e16140c0092080115f002368824a05ef7401a60804903000c2880ca08104bf0046a480507abc8402629361200242080046316c5bc801c080004729dccc80140f21ac00041ce39c0012042570002a01a28c00080800e9b00211c806608018ad00aa20806008033cb00046080280807e050002d0806e07bdf400407061dc0038,
  0x1a1cc004208001fd01acb8807a08cf3c0016080c937000fd8802a0800b6501704c8180081d4b90002348072080151100a890802ab80ecc00322f8c18007808001eb06f7588018192cf8003c0cc160009008003d1004f4080a815851000e4087f75f000038808801ffc80006080017f00c5948020907d2c000a081594d000138824e0816e4100077c800a0800757525ca8863c0800db70018f0800c36ed18000e0802141013d3c8006080489b00091080a00c2f10003208001b700d8a48022a582f8002c08009890029f0804608003df004674800e08005990fcb68812473f5600026105b740042080a6ff000170803408209dd0002588030080128f2420b8800208080db000b548096132c9800180805aa90014d88064633a200056081f6eb0001048070080076100420c80620817407000550808a080ca93001084821403fe1c02be08025f9068a7880b408006fd1591b081860800a7b0089f48038,
  0x800fbb3cfe24801c06bc940092080103d00856080300814f8f0020c08010080095f008460802c081dd5b0017788028080025f02a8e8805c09f8c0004608000830606cc800e022828005a02c12c00420800dbd0033a0802206d82400b0203b2400180801af30059b4800a05c958011c0801e2b007040802a3f12dc001008025ab0d1c048020080543b00e10480520804729000498845008002090263e8802a08226810000b48062080051b004bd080de080883d0015f480821e87f0003e0800f433bc794805201d7f000446767f801321f3ba4005e0e07d8010a08e09e70000348088080048105394c800e1190a8000a03eb2c007408028130043fc805a100003571be5880580800233395c58803808011fb000d28805408000431a065080a8083c20002a08011a10114bc801c5815ec00fe01b57802e03973f80102974a0c01f408056f3009f5c80dc1649340054,
  0x80007113b5a08170168740005e0802dc5000c9c803208c904d000020806a22298402180802fb3042a6480760800dfd2ede50810a0802fed00b4bc802e0800b570eb4408026a80614000a08004430094e080084127b0007c024af8001404e970003a080bf5f000e9480f8082cd11000064800c0ad09c008eb66e98002c08065f3002a40807e523354003a08045610003908132080808d00ea5480182dedb4029c08004270bbf1c80466d31e8003208464c3000064802208005cb005d9081ac081e5bf000148824c080624b024220818a0801145004b0c801406b2dc00280802db3002d6c803808007610024f480be05de58000e080560f00324480542fafec0042517b2000040356b8007810b318003208002f907e1fc801801bb3c0058082452f00012c80140805c7701deac81cc080050300c4a482d8080010706a77480b8080294700bae4831808013d5005bd480d808000610800305052d650014,
  0x80010d017398809c08de1f100001083d0cf8af000508ef7b0002208088fd001134802408f992300003c809e53a96802da079dac00e008386390000ac80280802c8701a04c8032ab4f40001c08006fb00a2a880181491d8004e1bd4940044080008b588e148046080028d028578804808000471186c880660805ba3001f7480424c46b80014080425b004f608016080ff2f002cf4805a080009d08000ad14ea410012080092f057bac8012052f98001a080397900c5b48012080ffc70042a0801208bbf2d00006481a20809a75004d2881f443f61002fe080008b04eec4801208002a502fa9080300800ce5029e50803c1c3338001408005c90070d08028080019904c4a080a40c6428005a0f74bc00180800fd101816c800c0c180400667543f0004c117558000e118ea400280730a4001a08007b50182488118a89a98002a08003f50a0a6481a60803c71000b788030594ae80064,
  0x80004308000ad03bb3101c6d3b71400d801d3f4024e93c0e800d801ea78003017b5080006cb5b9400100800a570106bc801208029a700ed7880480800443167538812208000890279d4803001dbcc000652b4780102062bfc000a0802d3b0128a0801e080549d00a02c80ba08025b1075930803211005c01060806f170003c0804a021bfc001c080fe1d0037748020082b447000694800a6bcca0008c0940d8001c080089b1b93f081220c4c1c02a099cf7c03a609c000001408005cf0800607004b69001008000e301d928802c0803e0f001660810008002330233a0801402847800ae080aa6b0002fc800a0804c07027a98802a0846c310001a480121eac50005c1fcc28000418a350000e0c412c500000480160804c0f014208803c0800223011a30806621434400780804be301cd4c8020080064d04958c80640801aff02642480960bcd60004401ee1800d8,
  0x800d1f12e56c802a080020b03f860804808049d3034870807c05a888002c02b880002a5dd624007616f7400038080650b020470802225be7c001208001bb008b38801e55be64001ed8531000260223240016080023b010ba8802c080580d0003a080760804d2f004fd48002093b347000010800608001750123f480360afe28001c0800ffd011e808008481cf0001eb85754000a11efe0015e6342dc01544bf12c011c08397af000664800a0827bab0001b0801a0801e89043684808e089160002a081363f00015c8074080033b0b5f54805e8919180018046b4801760801d39003db48078080009d29099c801608004eb03c210807e0a45ec00b605b73801680ed80800061a391400109dd2a40006080007f07d28080dad5b1ec00340801a1700189c805a080025f6094b08012132a44004209eb80d000018803c6369300050,
  0x80020945f3d0800a0803c430004ec8018b2ea7400240802a9d007b8480500802a13062444802a08007b5002fb0802e0800e2f06d014815606e118002c098f109000010810e8c620400960ade6c500000880221d4ef4000e080202d00224880c4080023b031800800208031390006f48018080434f0050fc8012119a38006a08001f387489c807a4a39e0000a1a043c008408000e3039d2c817c08001fd096c7c876017cdfc0030084f0430001bc800c08004bd0800595004efd000c0800d850964d4800608adb000680e9c60000c198988000a08186950003b4802401fe3c008a1bb058001a218ca400241790e40034080073722191c801477d19c00060802bf9009700802408008690137d880400800a8b00d15880600800ddb00d3988014080015106ad30804208003d70800829003b9d015401f02c000c218b8c000c0be5fc032408182470017948024080184903d22485d66b14c80002,
  0x80045d00de5c802a08000fb1d3438800a0d0e54002408007451368848018080b82d0008dc800e7e23000036023714004e094958005808000c50176e880c870011801604c9848022e01ce5400fe08014cb0f3e20813c09d488004808003d7280ed8805c054be0008a08040870376cc808445721c001202c060008a02354c014e130cb001c819da6000020800b510232e480300385dc00220dc9c80024785c70003c0806c7300d84880020c1afc005a68a74000a2394264004e0802aeb00a960805808013ff006c30802003a930009008059b30065b080100806ee30002d0819e080016f23309481be05340800fc030380003008000c703f1608004060ac8006e08008a501a83c806a05d5e8002013b7e8002e3c53dc01a65f668003b412f5a8002208001f70114e480600e5a340002,
  0x80000d383c7c803c04068c012c0800665011f94805408004cd66845480542f8cd4001e10d3e800902825b8000808005cb0b2ef8819e0812ca30019f480dc080d49300039c800601e528018e080e933002794802e724bc0050a0800b8d0034a4801e04b2100078080015d018f00803008061550008a0806e0854d79000164802a884470004c080041b4fe8b880123db0540002061670000a0800bf500236480140279ac00340801c4504c1048096087f0ab00012080145597c800703316c80312080040f0a0884800c080102100480c801a3f1a78001ec314e4002a05a0c80066086fbd700005c80304fb6f4003c084ba5b0001f4803c08017e105c2c4802a97aa5800240868fe90000e0802a075e2c00342a927c00300810189000fb48048080009702ef748404022f4c009608013bb0123408034d965a8003c080007f08002dd0b8261001a0aa98c0018,
  0x8002dd01d97c800c8842440072037bd80044350cb000fa4afdcc03842fe1c402220800bcb002b5082941f0ff80002218fcc002a08013f903ffb08034080049300af38800e08006bb0022e4805a08800a50000b880280ac908002a07a2ec0054080c45700795c800e08003b30e0590802a080015b0251848096080010d064c3080040286380026081858100028480760800359023190800e08179830003a480a608004cf080079d002f59001e080642b002ae4804a0803cd10013288040a4b3f8002a0800ceb34c7f480980808641003acc80a22b5710019e0803445003e148006059cc80432072b24016230fe600010080002b08000596d58410024be8588002408001df0089d0800e0800329013b1c802e2479f80014871090003002e2b0000c08001c101ddf8801c0dc56000480803cbf000c30805408005810b656880960801e0b04547480240800e2701d1b4806e299668000a,
  0x11fcc4001208002a10054f0800608059d10006b48032080098501a980800a0272dc00240363e400260801e71003748804608016d9000a748014080cea50026ec8010081ca21000eac81d60ecae801120803e05000e7c800c08092ab001eb480020e3fd80028c2e96801020803a03004bb4805a08000ad06009080802a5a70004c090e467000018800e081644006a1f10b8001e0804f910049448086080016f8a2cc08004322ae8000c08008a5106860803c0d498800600800101372af8806e080092302a29c84d808178030000b4800882633c002208b5a8012e080128f0014cc8210080064101379c80420806c55000e18800408003df159300804408002332fa418807c01b48000120804e2b002e4480060851451000210800e08100b50001648096080040940a00880f001fbe8001e0805071000b8c8006080503f0048e0804c5cfdd800360702cc007a0895165000028801e085a95500008c801c,
  0xcbe08000808019b500362880340800b514033508026084614002a08007cd2364508022080072708892c800e08025cd00be708016080008306ad4c80cc080015108001b107e27d004208001c108002f500cbe900c808000bf08003cb01f019015c0800097d46ae083d608024fb00dee483d208c07c300003080241478b8000646db74000e08001752bfba0804614f40c005a131b20003008051cb001d40801a2173f4004c08000bf08a8c4801246f590002053461000040f5f58000c39df50002c30ada80076080085d3aa70c807807484400080803491021c14801e080b2b70002308090bb9ab0005e0fc984002c0817891001444802a4ec78800360453340046080001125ca7080b6b5183c00047d3db400560d0d9000c008074ab000970812408182510005e8820c080005333f250c1920804ea100049c841406e1bc001801e03400340802b5502e6bc803210c7c8000a,
  0x4620804c2080c99700030480160340f8001231e8dc001e01cb7800189b5a880002080095515eefc8018026b040004080032900f5c4802a0a62780006080e37700021c808a08e58bf0000188018080564b0005e8800c02a9f0000808016bd03c4c0802e2b1ba4001805084400260296a80034044100006e080024100632c816601dcb8008408110870005708056541c840054080059f188eac809c080033d2ab30c8216081066d00285884dace288c009a080028d3befb080321fdda400220800dc7003f188002080006718140c801009ce6400629dbbe00010080d021000300800604caf4003005205c002c05156c005a08013eb004e38803a2f32bc001208002932d7e30800c080006d08003d102587900800612c80016081d4f100029480c60809d61000420802495a078004207722c00320800cbb1326d0803421ab480030,
  0x2c5dc001c8b1a0c0014053464004603d1a0006608006b9107cc480060a9e4800080b1c08003c277780000601a1c4003c080135d0098748046057f90000e08005110077a483300b0fbc0082046cb0001a08002ef0e84cc80400a239c00ba01c908009608001cd00bf04804e418b0000d42bd608019226fb34009402d4ec0062041f38007c08012af007410804808463b50000c080ceb814ec001809f11c0028035244000e0802beb00e78880b838e45800b601e7dc024a08026ef000ca8800802aad80054bd34a002380c5fd0000c080035505b30880200800071080010d02be6900367935f4009acb2c9800122e098c004e0818e59000558801e0800683004dac8038082444000408fdd33000024800c0232bc00480804dcf0098c4800802795c02fa080314300095880a8,
  0x497d4009c4a0e0c000c08080c9001e2c803c0800b23003bfc8088080457700e0f480865c5a60004c01ce1801a61e9574000a0808fd50009d8800287fa94000c608494004c0201fc000c0803b23000ef4806052d0c4001e18882000860800e09112a3c8016080288100193880120388bc00aaa45030001046d97004020838dcb00017480f6080092f05f0a0815608001fd011ab48032080109d105790800c08000f108006bb016fd90030073628006408008278e629080260800bdd04b6f4803602a998011e08075fb00210c80fe056aa0000636c9dc008a0800c1100d9c0807e08015cd02a34c80d601d298007e0f4adc002c1e15c40004080049d006ad480260331d00016080ba5300026480920803f8b002aa080b4080089b008ed88214080c7630020d0820608003b303568c81ec137dec01c00811d0d000174800c02ccf4003c08018e503fb4c8068,
  0x80240b013c2c80440bfdf7300000480483524ec00040800b474e52448036081516d001c388020089df87000028807008006dfa51b488006058ecc003c0bfe44000c08988c003e08042cb000a90809408014590a4088812077df4803240807bef000d8080243bbbd800421d933401f20802c5900b430840e63072c0002080020b016c70800608f4ac00060804fd901a648804008c6880050086b6c90001788018081c3b50002188006262aa400160801f8505f550802002fc900048080a855007340800a080085f01f50c8038084a6c001e15bf8000fc080164f1b6f58801c25d730005c082ab0b000098801c08269bd0005a081381fff5000f8082d7bb0005008084049d3800ac08003e5010f20826604ac24001e20a6c8000c68f380005a36860c0046020940006608011a102909481a0461924007808000c5025ff4804c02c7fc0014,
  0x1b8064000869f6c40048098d5d3000014801e08062a500a2f880120800cf124387480100800139080033b013d650006082157d00007880541ec540000808003f51a2030807001a3d00050082c7a30001f0802808001511830608012085f0b100009c802604853000043b3a48006e0803a310055ac81c208a3080022293bec00564ec8c80036080125f077cd4801e02f950004608001e709acd4802a08004250080708072294204013a0800b9b0a244886a804c5f80034080017500f480801208012d1369594800c08006830097448062080ceed00038080280800a6703b7308024660d08002a08010af001824800818139c0028082140f00033c800c080013908006d900c51d00e60803871000eb0801e082bba7000334803a0800cbb0634e0806608020ef001194801e182b08000c0800883003780802403ca68000e080181d0221a4800a8785f8004208096350020ac801808056710051e480263acbb8000a,
  0x20274004e0819dd70005e880200b3218000a9f9534001855136400380802a5f03118c8022080276b0054308018085ce0002a082982d00012c802c0800b8d0181548082b5deb0000601a9dc001408004693feecc80d6040e90006c17c478001a08006470d419481fe047c780498083a58f0002788024072fb000528b06ec009e0800427015b30823a0267dc0078085551f000064800a0800151069168800c08092a10002a0800c08003b3423468801e08006170dfecc804a080622100a0d8801008021af0339d88026082ba410000ec80580214bc000c080039700483c8024d1e884001a051ae8006a080753d00576c80680627ec00240844dcb000064800a080228510a6588002080cac3000124803a1527f0007a080138102c0b4808427001c0058080235100fc848096080068500b14881380800ed101243884144fc62003ec08000e506a68880300932b83000028800a,
  0x802597002a0c803008008db0e8d6480180801bd716845c80065a00780048a27b48002603751401240801a6b00098480a808001510921e480c01c565400320802485001d3080300ec77001983c8b0001d247accc0050080201100337480040800685006ccc801e9c5088006808009ef003c68805808138cd000348803cb6e6800080080f99d003380827a98ad5c01e2080026b013688805408008ef122da080ac04daa80014080384b036e20801e080010d7c757c803a0800335787410800208003c7c0d51480be080004719479080680be3a0001c0378180060080005913b3d8802c080013d080014b09e411001008002650097508050080044f007630800c26c1680034080094909e4f080267c0e34008408001df1b5a5c803ab2054800e4080057701398080b60b714c00f00813c79000eec8508115434010a081e2ef0001308090cdb5b0000608003d1008834801e080080f00887880e2,
  0x80d16900440080c609124e100001c830008e8fcf00006480a208007d38157d080a20827877000284801c0801f970e99ac803e080b70500015880040800c610084f080180801645001b00808a0fee5c001e0800f4700e0108032080007108000df7d5b2d001e07bc50006408002a5005c58802a06980400320a5cb0000c5f8ad80004080024b6abf90803c03fc48003612bd3c003c080826f0001d484160807b1900261884de08046d3002994801e029bb00030080bfcf0025508030080013706ced08002065884006a08008f94e2b9880d8019c6800060800871003b4c8014080063d1c5c6480ac40658400060802629004c50800e06cf4c00060524d800220801951003dec8020080035500533c801e0842c31000088801808007550e799880284698180048080055d0c8b68808c02da000054096b9800f60800959002954801c2be4d4005a08b080012808afd0022e2cf5f40028,
  0x8591b3000050803a6dc6a4001a369d58006acbc60400147224dc00305b29a400060802807009ee0800a08017a5003864802402d21c00680463e400040592ec0018080a8e5000204801e080004308000b53a920100660ae774001e0802cef00bd18804a0864a8100002c804809066400360801319007cb8802e045d44000c1fd91c00143ab5d4004e080d63100041080ac0800fb504192880500aafc3500000881c80800f6b41880883ae0800e2700418c82dc8d9184007008c752b00005480120802bf90756f0807803d92000380800e95037630802a3e957c00460258f0002cd6dc080042080860f00788c806402eeb4003008005b30364a480842ef20c00180800b51002cac801413780c005a08077d5000c88800a080036d01f26c804418019c00640806a9100039c801e54a008006c080050357c9c0800c83dd98006608001b1080050b01bf3d006e,
  0x80159b017850801208007456793d4804e0801619028d7080140800e6b0096c880307a2918001e080335f00074c80a6080170911f280804e03cb1c002008027af0d756c8004080ed1f00081c801479f40c01602cefd400486e6e4400200217e4023808128e1000504824e0801a2f02579882e608008dd01fb9c816e0803c4f0087f0808c6d37d8000a080010108003c70138e5004407054c00043430ec000c47ddec00305eb144003e080038f098d80800a0aa640900000c80320d50c8001208012790032248076082488005c08000a70c68c080760a710c00802e02c4002a5ad700001e08112e50002bc803c0315c4001e08018fd001bd0801808000f10119208060080baa1007ee0807208105e9005464801e0801529017000804c080283f072d08802c094401d000010805427e488006608021fb01e88484a8b66fdc05120800e571d963880120802dd3001804801808764090000c48012,
  0xa47c94001e0da9b0002ad13fbc0022bb96980092028474008e080191b0d2e2880080822a090002a8807608036050089ac800608002650356d080960f47ac00420800959001fe0800265072c003050af8c004e03f260009c097df80004080059f0074a081761a19c403b4080472f000334800c0800eb9020aec838a0804789008da08042080040703c56c808286ac48005a080011503cf0c80360800089026ec880200fa7f80028080041900f168802a38457c000caeb27400561689b000040311e8001808006a300a1288074080037306ffb0803c03d448007e2a18040018080a64b00083c80b406317c001c08039a1005b5c80420818ba10000a8800c082e3a30002d0800c08002a50563288024c2fc70000609411c00968bf5a8001208133c026c23ed74024c0804cfd0003d4832469589c004008032630005948006,
  0x233e8001e08047fb0242348018a13dcc00800809c6700b3cc804e038d10013604b12c022a9d33f0001c08004cd04f428801a0806ef901414c80b8083eeaf00048c813e080026b0f44e882f008083d70002988058080ae050007088008080064101aa2880640801319263af08024835d5800360800313ba06848014cbd32c006608002bdbd57b8805856e818013a081f7c900007480761e4d58006e019ce400a077c70c0050080044308004c100588500521c38a8001e2075dc002402a474000eb82b380024080110500ac9080480801607035a20803614bc54022e080138b000ba880940800ed5006090800e0c980830000048042042e5000161d715c007e080305b0083e8805a08010a5012fe4802408003d74d70548248039934014a0f6cc8025c0804eb3007bf081640240c8008230fa740018080112705e7648008080009508000c702c3e50046080045d625db88026,
  0x443c5800120848cad00036c80060938a31000018800e041d7c00240bcb04000c04c50400160356a002a80d2d1000be0800841011934806e080ac2700032880280804ac30186a880142b1fc00016080142f00696c80563d4618001613625400080802a1d02371c800a08000e940f99880260e5f3c003408007ed09dbfc8008d3509400c00801567149614813808011d7002ce480940800509007404815c03084c0090ab353400500800ef9049ae4804207564000100800101010e60805602f0e40028080179f000b7c800e080048101c65880d2080022300fa9480d04cc2240080084210100008c80121470a00064089ec930000d8803e0808483000ba482281b40e40070080421900170481640804fa50003ac8066048d48005a0803ebf00172c80880324fc00200800059080026924c41d011212f990003008000fb080024b0ed5710024c2da380014086cc650001608034,
  0x80887b002628802a08000a3080049302ff65002602ddb8002802ed5800120801241196914802a122f700074080068300cef8805e7684bc01f40800a1301ab348006aa298801380800b47016af8830c08000c737f69080400481500072103b54000613cc80002408700a5000078800c470e20002008000e504d2a080580811ccf00081080503adbf000341388e802c003ae2801e00801f510dddc880963751fc007203a058003a08009e3002ea480482650ec004e08005d113927880126bec2c00ce02b37800e40818613000e30801c087edbb00007880360801ea103c98480180807033007d4c801e080153d31f26080660cb304005ada3d6000f808895930000d080240810f19000268800603468400166b6a300044082bee30000c88052143ba400a2080008904a640800601f91400680aef64007c080570501302c83ba7f16b802a0,
  0xb4b780018080ecdd003b688088a5931802301c1e880078083b8f10001a8802204e06c008c080089f037304800c0800985001ff4800402eb24000608090370087f0804a02d6ec000608b9ad90000508028080015d2a9ae080262f4ac4000a5124c000180800029080003d05f85100f26788540058080048b00a47c83480803b8102055c80200815bef0005cc828001aab4001e0800d793fba30801a08104210001048058090f46f00005480680815113000344801208314a50000c88030080038f2ee6288048218068000a2ed754014008013eb1e553c801608031ff018888808c4ab99000340802d3b000948809c080010d08001bb03cc3100260800427003704802a081c139000af08046309594007a081aa910001108006cb5e4c002a085794d00005080360cef8c00220800a493eda8080180801c4b001bf0806201e26c00363789e003e4080075700f2f8802a080cb29001eac80160936d80030,
  0x3bb80008c027638003408018371a1c0080240801c990094988002acf49c00060803f5f030ba88006082de1b000a6c8114080001f10c124803c093cc4001e0802da9000640801c0279a8000e0800a6f082d9c8016080017b080044900ad410146080062b034f94805eca5138004402cef000060802831006f5c80160801d530008e880082d8fd8004c9d4fd004224da9c4019604602002a0080003d08000b304b9610018080007f088f508032090aac001810ec4c001608002657eddd08138080083300318080080804897004d3080540800bc30118e8802e01a16c001825a2a4005689cdd00012a51d54000c0805b87024914808a437a40005411f578004c27570000542395080084080042d0037b0800e447c8c00705f832c00da08019db12862082e008007450836a080bc0801efd00e82881d4080260f027c408070100007f0313e08012041064004a,
  0x19d31000600800287127050800c080ace100c7688030080065300c46880120800d130020ac80e63f45b80072080006b71e0b4802a45e1d0004607923c001410517c0076aa99d0001421cd28002802806800600800773037e78800c08000c50800515021c01002a0800617080085300336d015c036bdc008c0aabf400300be7a4001002526c01760802429064ed0813008003df168e70807a35419403420698f8012c08057c5000f4080ae0801ddb0044748102080017f90f56080280815e990000f0800e08011c30013b4801c080a9b1005afc8012080004f08000ad095da9003c12e7600066158b74002008003df0243d4800a08006f794d880807e08002411f3ac480c208002ef252800801c0ee30800080879807000028800408090af00033080f60803ca7002ae480862fbcb8004c08006b9465d2082a002a66003d2080027702934c800c08033c10443ac808403f90c0032080011508001a3019329001c,
  0x801ebb000ab0801206240c000608040610241e0800631b6e400080224ec00240807e470009f480100800757008c7c805658bb50007c0a4478014002dad80010080043f04021880a408f2b2700001080040805fe3000cd880901f7208003e41662c002e14b1d001680831e6d000780805c080a759000568807e080121d0e3764826208002a5846168850c0ab1d000a802e2e00084461e78000a08002f5025b84803603c318005008014b1003758800629abbc003c08007c901d45c800a080102b0131a0805c080373f0052e88010899208000c9431d0003c0426a8003208023030166848004080055719841480aa01a098003a41870400203a4a64001c088e90100011480240804207019f748078080597500d43480140800a1f004a8c82e8081f5fd0003f4843e01c9a000b813ca7000da386e54004e0800985011d2080520a887c0036,
  0x80154100310c80ae220730006a05ff34006e0666a0000a1dcdfc000673ed80002c0a8448001208012d1003efc8012080004f0d58e0801e08044290053fc803c047fcc01f808014b700275c85100800617008714800a06f888002acb25e4001445fa1c004608000352a3c00808a08064a3000ec480440a743400401f11b40030415c4400200432ac00a20801ca30010008004080db430011b8802c0adc60002ec18ec4005a153270005a08006070af50c80027cea48000a0bdeac0012044ee0002408002ef08006d3009649000608662570000b4802a5c137800920c3cd0900000480100e3004003c022044005a0e2de800560800c61009fc480cc34c0940178084c3b100003c80620c15d0058608001a507e62481e2080060708b54080a8080a7290013f0802481768800108a010800262c78a40016,
  0x800b2d723fd080fa4651a400bc08017cb00a1bc80460800a7b00613880320804a8701130c80064e5af80094080013d08002ef02d6c1000c08008230099a8803c08008e1060ff080260fbaac020e02434802f41c026000080820f8900029080760833dd500030c8008080051b004054802208007cd1175d080c808001c9019600804c080d1710004c8808408009a9004560808a08008510361d482e808000d306ed3c80f0080004308001c1295c4500062bc47000060207fc00120800c610089a080020802327001a4480360819777000c1080545fc668000c028630005a081cb2500052c80360800097080015d34cd91009c08003d1022408800a75eafc044c02338c000435e164000e01bfc800480463d8004008005151133b8804a08008dd00b9d48010080089b35478c802c4b09d4006a0800d3f12fbb88006080013903a4ac806208007730091a8804803272800a008009554820b8800e5d74e400be0800e5d003ba0801a,
  0x802c4101c68c8230180001721ce3c802807367400240801f7b00267c801e20a018001a08000894380dc8058aae2fc005c02f83c001808034af022bec802405b4b400908860fc001809a831900001c802a5fd4d00058bbfc8000921605d40064080009591217480120ec1f000241697280050082728d00069880160831d650004ec80267013500010037ef0000e039704000456265c0026024b8000640801445019a2880207c9a38008a023a1400360804d0f01136880c6853514001e0449f0017aaf66e403662bc4b0022e0be54c00240801cf900448c803c67e8cc003a0800481029be0802a1782e40026080d5f50075408052080595700051c803008006d3029ebc8024cbf694005408004eb00528c801208034c9005e38800c1208100168250d40006c08b70b3000078803c080031d0197d08050,
  0x806d2b006408801ec3489c00aa08000fb16358882f81084c80498083bdb50000d8806841d99800b27d1cfc001208007c9832590802c08017a50229d8802408055c9021310800c08038ff002558801c08007b561d10080320800e271752ec806008017330103948076082afaf000090809608026830daea480120efa6000540800223018108808014805800240331100010080096b003330803608000df060c2480560785a803f6021ecc014abcfd28003c01e980000a080007108003f102f3ad00567ab6c002ee08019db004f54805423334400101bb88c001e080044f0b1ae0807e08000a3080094d01674d001e0801a0300caf8800e08016150023bc8046086a000036086fd49000054800e03f428000a080016f036dd4805a0199500012080cf6d0029f48036247c20001a0811cf5000334800c09adbdd00001c806408009a300405c8024087ae490001748002aaf3c003d6080005303cd8c827c,
  0x8019fd00163080720349e4006a08002876a5f188018080008b08001f30e26390024080004f0800059468de1006e05628400520604e0008c081014b000268807e0ff65c0046080467b000540809c08000e5028698804403de80001e08062d5007b8c802a080098f0b5150801e0785a4007c083d4c90005f48048088635100003c80f8024e84004c02b34401020803e8700342080b659fcd4001201d0f000880803dab00060081943747e801c8080413f0008c88294070420007c083b1f10002288006080dbeb000bac80b608000c108001eb015e51000408005fb04a5c8802c08038c50019308066a6160c00d201bee0000408088a500022880ea0800fa304458c80066af668001408000a7236e30806008005ab00901080be080f1a5000ce480c608002690253088002080403f0261c480340800eb902e7948042080357b0009a880060804cfd006bac8008080e6e90021bc801c0800a3d00279c8008080a6cf001634805208061c70004b0800c,
  0x378f000240d1f58005a08000e510ac4c806002ce5c002c080eb63001354822e179a40000a0800067080018544ba65003c0ccc2400420806f3d01ca1080060802f29000bac807e080049330e5088026080753d0020cc80820804253001938806008017e9005448813a2708ec00f613c9a800c408049e1000a50805a08007b516d76c803c03537c000c08029750038dc80120801b6b01d358802a080062b007e24801a01b040000408069b5000a38802ab166fc00bc03353c00ac05bbb400e4030d5c007a08004cf0fe64880760800089043f74807e0800259230fd08020082aea5000730805e0802a6b017fc4800e01b20800fa08008bf0030b48042523f200074043058000c0800a31009860803c0810da500501880280800757015378808a0807b0100ec7c825a0800e2103aaf0801608007db02ccdc809008008bd012b9482ca08003a9017df081340800c6d80d608800a08002510f9c54800210df900030,
  0x8002cf02331c80380804577001eac825e080020b08006ad00e1a100840816e070000b881e0250bb8037808003df451e38801c0346500002bd5ca4000c07a75c001008000172760fc802c0326440046080037701845080240800b5d009ac880fc0438f000d213ed2c002008011270020b4802e081edf90004508084403698008c0801c330dd630801610b74400480861c19000084807e0801273000e88801808001d30f66488012080013d068dcc805008002dd54be7c81060800593328a58805a08004e12fa4d4800e150e98001008004b103d698801a08059f501d9d4801c0807a69011e44806e98b2400060080869900070083000800c8903530083040800713008a78806208b6f2700001c8012c9d8d00034516b28000c086501100003080240800aab009df8800e18e7c4008808009ad057d8c803c08044c90005dc803208000ef1769c08028080a061001590802a080210d001c2c804e0800f0b00b400808c080095f040808801c,
  0x271218001a382b4c01480b8b5400fe080a44d005098801c080094f1fd4c080e005f80000640e4ee8008a0bc2ec035c183e3c004c023c340098028064000a080055100ab90809e053644003608017bf0018e88012080017b00dcb4801e081bc85001888803a0800a931d8dac80180806ae701c97480201acc9c00420828a03000aa080705ad74000b008019a300aae0809602fc5c0018080eedf000d1c80160800e2100d1e8803008007b500cf488096080844f00020480b03a6bf400cc0810ff700016c81f6670d58046808018070049f8804e0ff6cc003c080751f00030c80080b756c0022086defb00009080140800647014368807e0801f910012648072080f50b002c088006080e2790023e4800a6dab08001408066290076a08018b60e3000280800a7b170a60802a693eac0018a6c2fc003c08024670108cc806808355b7000074808202e4d00042,
  0x80e8af0007a0804e0800fa11016cc803007e00400040ab744003c1ea4040038080ab0b001414804619e85803500227380006080132d05728c801e080037305dd00800455708800380800493127dc8801e0859a7d0000448042084f27300011880120805a17001484804c04326c001814e4f4001ace0918005425d600007c0808293001128808cc035900010080aba700795080b4080300d0019f881be08864a100001c80827bf2b80032080121d01426482940800101080078d01885501f8083315100086c810805da94007808b46bb00005c80280806ac101c17c806208193b5000398800a0800e9b0125ac80660802665001728809c080817f001d40800c0376680080080025708002a502bee9006a3fdc2c00180800eed10421480186bc1840026029c98002a1da67c00580805d41007044809e73fbe8027a108684006208003713b6e108052ba2cac0006080002b08000490603010024,
  0x8036e90067b0807a08032cb00fadc80160802735000d5080a8030fc00284070cb8019e69a16c0052044778005401fc5000060802b270011948086c253d80030849328003cb8c640004eb7d784013e0807f15004778805e343fbc00060812239002be08024ad87b8001408001a31b0650802e059394025a08003fd046720801608024f701dba480fe08010fd00215880464927a4005408001859e04548012026520002c080006704a37880f008001070995d883fa080040f14322c803c05ef14004e080001336e8e080180800b2d04b6f080260806c83016f2480120801885015b8080d608003052b45d48030080042500d314801a0801a3f0674c0800a08001f30343bc801a1ad428001c081ec3d00144080443bef480004080671f0003f080682f7da000340802c9f0029b8849208135e500198c80720800779a9671080300fe2b000080291800058080008908001195f51d10038,
  0x801d3f16a58881d83415c801e008000bf0222a8807e080015101433480540802fb302316c809008036e300372c802a08005111e2760804e093a63f000024801e08000a31bfee8802c143fb0002406bfd8006608001c901fd2480520804b3102c4a880f00800b57025db8801408098410024d083be08008ad0068c4801208010e70037b080020801241001e8c803014bf64004201cbb800180800049062df8802808005b30405a8801a179014001e6702f80046080334100246c809603d20000ea09e97c00140816a75000434802a08f26f3000050803a257ab4008c080c0bb004ab480523f9a800032091bb3b000014804e080481d00038080600800851056b40800408001bb021c48801e0808bd5003924801e0800409038340804abe5d5400d2ae4fb8009409c360000c08310c3000048807a13facc005a0806c970003a0827c08004cf35abd881c008000e53f9948801e4ba14c001a080022d0180988004,
  0x80051700d59080082c7040008e086dc1f000144801408004e10034dc80280264540026d54b20005a080832100493480220811651000918800ea3ee9c00400800fa30120cc805020410c006c22739c008e1dd798001204d1fc003604aef80404040220006c0c726800160809c350003248042080089b0dea988014050a10004660f3e4002a0800d0f006630800e0800665004c84802262a8d00078080013d1fb540800c080017f324df88348c0a968013e051c9c001aad5bb800d0080f3d100040880260953ab1000014800c0801e2f00567480120801169002bc0800a02d654001210000117de668803e02461c001607fce00062080006108000bf07545500126504580096080141b02c4a48192081772b0019788180080477d01020880b40800edb0016c081980855da5000290802808039eb0579c0801e080068302877c801208005f30104a0800e08008bf10058c804e,
  0x8240010003fc808a08001eb01e8d080023fe56c00480984c4006655e2f000764273bc00420800223013f80802008001cd4f9340804611079c004808022ed0153fc801e0800dab001c38809ca5ec10006e0800191044294802a0812c1300118084ba0815b4100201c800e5fbcd000120800be110fa9c81b406ad7c011c0807d8d0041a480240803d1b00524c81c806955400ee028cc800840803f590137708026080539f0005bc800a08050830026d0801a08ad5a300001c802e1495800014cec2e8000a0804b0d0065c48006080062f534dc8802c080008b08002930a35a100220808bd90001ec80420a2a68001a0cbd04001c08002f902cba4803c0360cc002c0800a9f0252448058710f3401761dad400468072d1000f044c4d000d008002e349c05080120b48dc011a08194f50007f8806e0803b9f000514801693b2b0004e080022d49ea44818e0528e80004,
  0x80b2630013508084a1adf80086080a3af00146c807e0a5580002408008ad003ea8805a08006a30025e4801c0805f63004ddc80020806c3100b8d880306e6d98008410f9a000300815db7001780801e08021f100155c80060812a2d000278801c080076100d8008020149b40001e01ebe4006a100016f00c3f080022767fc04540803f6500038481409a388c020a03d6f00292080a39f0013ec800e026290002408001a576581880040806bef002820801e08011450089f4802c01e9bc000a08027ef003378800c08000470b05e0805405227800440bf2d000667ada34003a034a10000608019ed036b7c804202b860003c08068030002288006083d3a900012c8008082be050002fc809c0e913400d8080b40b0088f4860607a3f80052080f9e900018c801801d2440018081fd210000cc805c08caf37000074806a081caa5000258800e02227400ba080006b089288800a,
  0xcbeda00096083ddf900003c82fa081e3a9000180876e080d20d0053dc80260808c8900fc8880060eb15c001e080076d18bb108006080031306302c803008707990000a480480800bf522dbcc80300824583000074800c04a93c002443f864000406ee4400120324a8001a0817fb3000b848016080005308000b514af7900020407bc001c0cd97400120800d13015168803628e6fc008a080a0db001d88802008096a9000e48809c0800cf70015d0800c0803dab05fed8801e1d40d4002a0803f3b00a9b8802440ca80002a1540dc00180805e450075748012081897d001148803408036af002a908074080018d017098806c020c50001e0e3f2c016208013930099d08058080002f09600085b806e2b0017a5bdf0400802f25c40004080006105b4ac801a0800e9b0028a0801c0801e4905bc68800236534400300196dc000c1c4954003408033cb00132c804208001af3cabc08018,
  0x4238d800d802cc1801269ba0a40036080616f000b60802e07dbec005a36fdb000fe0860cc00e85807dc00200821fc001202c920008e419a0c004430e8b40058080118100588c80480808ac7000a14802a37b6d800bc08037610046f084c6080afd50035dc8048494a9c001a27916000540fd8c8001c08001a3268b0080a80800b893d185080180800dbd001c80807e085ee400980de004002a08030ef031f00801003a020002a1e635400320801d21139078800631fb44001e0400a000a00946e0008449c938002c8093c0007e0800c890178cc801208adc0b00002080b4350078003649645400463783c0001207f29c004e022500008ccae6e8002e1a358c004a08108170000f8800a0803b59007374803808091510007cc800a080010f0435608044047498001c,
  0x879f87000050803602f6bc0018084ff4300009480c4080aa1700bf948086058760001e080022d2cd8ec800424dc74003e0806ac1006560800a4a4c9c0086080087153170080a62bf86c005a080074b096900800e2e1f9c001008001cf00980480140933d6f00003480300806fb500e854820a4b0c9804b40802c570078c080061406c40044087854006a08082fd00cf1880020877ad900008c80ae256fb800580a960800960803c2900948c8008080743f0002bc80b8080792b004914803c0802e7f002f0480420800119015360803c08839a7000078808a74264400020800df31dfa10803602ce54004c08017e113fbb480860800191019c00803608045af005e54801e025928000c080007f029540803a936fb4003608340d900006080e4a13f88037a03e60c018408018f500507c8032080007108001c1099d790010151de800680802239002f48800c08003df0082f080040900180050,
  0x80003d0e7540802a0822ed7000444803c0307a4007801ae5c021c08002d708003cb0070d502ae0800ed1481030834008006ad0422708020080060d33b2f0801208015d72ad1a480d602dde000180ddd90005a182b2c000204148800043947d00014318a4800047293c00038080136d21db50804644930400120800101040b608098ab7a300018080025108003e5008141000608009e30064fc8040056634000e91dfa8006a25fb9c01640801421001e2c814e0800463011ca0801e08011d7004c44802a08007f7063510803c08012fd09b02880080805bb1000a58806608046b10006048184a1529c0252027c30031e080690b0071ac806e08054490039f880180817f350003c8800648380c0036309230004204bfdc0018080dcb50004348006080043f1d8d508064080ca4b005898800e023284004604fe60001e09c384006c081fad5000cb48048080045d1802c48056,
  0x8004d592501080820806b41001f74807808000b31c72a4806601d490003008011ab026d308060080188f1bbeb0800c0800de70127c88048056688001a1eec5c005e1efdf8003c0801c8100198080480e95b000320801bbf005ddc803008001b108001cd0c4d850016046b00006ec80bc4001231d2000028028590004401bb48002a02026c006a080006d02c400808c0d3f78069c0dbdd0004e08012710796ac80060861380040029328001815c108000607611c010408004190316cc801608003735a17e8802c08003c70a844080601cd900001c0806689011ad880362fe524004808043eb0005948018082404003840ecd4001008002f901fd4c80aa0800f0b00c3c88052080ffd90007d4802a0801d75073bc0801409d3e8001c080026506a32080ce2a430c0022080d235000d80800c026538004e08006cd1f5c6c80aa020a28001c,
  0x41f0800480809037001e8881540801c5503bfa082a81b09b000100a5e1000500c59900048080006d0c3580800c0872eb70001a88004083ca51000120806052c260000608000df1756ec801213eb7000e001a69001fc181578008a0801c27000f9c801a0ccf500006a115e400120c934000f40800241012078800608014e309654c80680d5bfc01ec080124100cd94802209e3a00024077478001e01fd9400740ee87c0052c0d650006c201408008c49d36001440910b8000692edfc00580800ec366933c8068a41e44001c080378d004fec80a80804c610209dc8024582b4c00ba08003df019a2881520f34ac0334082aacf00062480380800eb102758c807608038d50004e080440803db50067e8803c0800107046fa081ae08022e1001be4808c0804bb5013ed4803a070308003c01e9c000060839dc100006c8062,
  0x111f000006080056500b21480420800f5348ce70803606d65c003608001f70232c8800c08079ab003480800e08178a30000c4800a0802abb0009908006080326f0088a48018080028d07f374801a21a2a00030031e80004629471400ba0800511003a808006072984006208002592f8c10806a083a46f00048c80060800107017070803008079000560800d0100787c80940800b2302061c802a08003fd0050b880382cea98007047668801100801f9d0020d880880801aab00b5688210b6d408018c080065309531083ba0d8dd40048b20df4000e1fe79000060800b8929309c800c7c5b0c0016080006115d7a080384d17f000540805d670003288060938ac8001c97a190000202380c002a08050d503b2e88006036f34004603e5200006080247900bc4c801a0800b3f0038e080580a9770000e083d42700009480600801645001b6480400800f430484ec833e,
  0x8088f300e51480600802b690006cc8036080012503a7e880120800b113090248006080031d007068801408c957d00002080a607aeec003c7b0f54005a081352f002da8809008002f500613880480820bc70011588008667028002a20132c03040a8c2402a6080025903f840803c0800137080017b0b4ca9009e8491dc0004059b5c0002080018d080089b00b3810024461068008a03fb8c002808bd3970000248054080ae230009cc8002041ff8000408001c90b3160805608071e100082480283a00740050086b0ab0000a482d608051a70368f881920804a1d01e32c803c2b1a5c001e08008050ede0080100800943022f20800608016150f5ebc800679e70800441c23400054080036d45f18885100800d8100132880a04ce4f80006081569100086480600a14b4002a08001cf040d88801408004cd0114b0804e15235400642ae34c004e0804dfb003f308054081e61f000288801e074b740006,
  0x80035902e788801a08005d183eb4481cc1bce7c0516022920002608007ed026ca4802408061c900b654802802b56c0006022830009807a500007e080737f000e14800cc5c52400520213d800b0ab0208007c53b2f00120080035f0685b0802008003fb022ff08024026468001e908164004c0809d1500af448014080157f03321480460869197000060814408b19cb00001880ec0801bef0568c0821c41ab38000608019a9003584805e08006df073740803627753c021e08002c51954d882c819e7c8003c08002e727b070800c080246b01462880440800c2f386bd0803004b050006c080098500360880060800fa300181c81d40fdc6c0016270288001409aba0500001080100800419055b90800e0364c4005818b8140078080078d0097bc804e031e48000c202e60000605f9ac00560800acf012758807c08005170037b0804a19dfa4019c,
  0x6c0f4006a0371b801f26498b40002041e60009008006f100298080b208387d3000054814024a97c02da08018df002d488026c631e400720821005000478803a080009508000fb12066d000c4050e400061aa360005008000430638808018080e68300013080408a8370000608678a70000cc804a0800a3941cd10800a58a70c001408300e500005c800c08034c9060d4c804608007790020d0803008000ad0695108084080110501114880d4080003508000df04ff41013628c524039e05ce58004c9570000014043b88000a080690d00126c8060080654d005f64801408160730008fc800a02eab8002c08001b100d270806008021a1004010805808001c1009f008056093434004c087531100012c80f208177010008f880063679e4002e88299000c607622402e408020ef0008cc80120802d61000578801c04e6c00006081a981000c3c80080807fcf0009f4800a0805437000cf0803c,
  0x808c170006b48314081363f0009ac80e81b1a940042080017b080024b06045100860810a0300032c80a810a0fc055008000835f61b48002080215f02c630800a0802fd1000a2c801208037610066d8805c08f380001008005fb00aaa080020400640042294c8800280814d0b0004f8800e08003731588ac80060431e0000a080049308ecd48056080afa3000620802e0803bd70010a4803008053f500642c801e08000bf07813880f20774ac00400800209795f3c80d80579540392aa2d900024080762d014708803637027c014811db4c025a40ccb8005a040124002205b98000aa2f4ed401a41fdfcc0022084cf91000120803c08013d5001308800c10bed000442765f8004828fc18002208563710001148002084e3d700005080220802e2500068480060800269848460804e08000ef08001b7024b7d00920805345000860800a0f1f8c00560801ad50028a080e4083528025e,
  0x8000c701d3a080900802629015fc0805a0802f6f00e46c81027ea338008a5857d4002c020c0c00160800251091cb080060479dc00140a4f9c004008043cf0005c4800e0823f8d0001a08004080041b12f34880323f87ec003c0800d3f009c14802a08012230574488012331eac008808003df010ac480e6089b4a70000888054685e40025808003052612f083c00801645221bf0801608000fb080016f04b0e500b0080006708000e3050d5d00f00801b55007814815408235f7000fb4805a080831b0008e8802a0f7104007e08008ad05a408800234ad64003a0800bdd1eba0080320d79540004081cde70000fc801454e3bc000601a26000400844da300036080200877ab9000020800408061550015a88020080137b01e4d8800c0800bfb13d740800a08008150021e48032080067f0ade18800a032bec00960800d81001de880024c72cc000489e80c00240391ec00ba08f34000d4613eb80016,
  0x1f21a4002408016b50136a48024080031d080038f004ced01440801b3b002a5480020800c7300c4408004864a380008080032904efb880580e7d38002c08001070525a0800a08030cb005bbc802c08008051272a4802802d984009808000714e6a2480dc0ae81c02840811449001e3480462fec38009008033cb00073880560800b1517380c83469b259001b8080085142f0a0801208b4803000014803008009058b7efc8046081012700105080200802231008750801608001330d3164802608268eb000f2880408fe7b800505d26980012084883f00043c808e02077800260801b23015e5c8058480000363897c80120801fb51185188002396f5c001c08008bd107514807e080018d013b60801408040450037b880d044386800381ee2e8017408005e711c38080d60bee84003c0800c83012aa481be101c6004f8080071f074f30800c08083e9000218804e16636c001608000f12fa270801201cadc0006,
  0x800f4f1ed6b0801208000591e3a74803605d72000483cbf70005a03ad340038122c6c0046060ae0000e081cb19001a6c82e208036e90034c0801c2ea928003002d79800360800a972fd72c8096024a50012e0807d750011d481ae080b269000af88026d2275c002808374f900009c814c203dc40004080be7500018c80180800751001fd4806c0239c400320836229000050809a12f42c00180e0604002c0802ea5005cb4801608098b10019f88038080abfb002a08801627f38400e6b183e00006027b54000a0375c0005c6ae2a8000a080e717000744807a08007d300350080300bda6000a80bc4100408080031d0d28c080c0033dc003660a910c002408079390005bc801639a080002a08039a70012b4806c08046a900102c80902a063c001e4b11b8000e1f4894003408000a707a6ac8008a3be6c0004,
  0x826c0b0001f8801a08029d500610c801008015430ebbcc800e194eb8000a0f3c54001208009590022208012080008b0e5e84802a083063500067880c6021174003c080380b0005dc80500800e955e1adc825808413dd0003ac804e30c3b800160800aed1a48ac801225600800a208001a301cd7c802a08006c50038d08002a12964000a08021a101f398801a085633900008c80181249fc001c0800029080049d1b0d5d003e08006a1005ce08004027828002408001d34776f080a808004cd01f800800c08015f700bd188024086020b0001e0803c1b32580120080e0f3000a68801808005275097d880120fd32c000e08004fd1eba38807c0cd08002a2080279b000664843805df04000c0819ecd000b1480060812eed0001b88058080074f0127f8801a080010752b724802e08003a9004128802c080079f03c4d0804c08006790047b882a2081485d001a3c8024080025908f23c8004075b04009c08004b102cb8c80020894829000038801c,
  0x80173304fddc803c0800f95037a3480c6081090d000f00805c080025102d2388160080002908032880140808e6300602080a603d46400120d0fb00036080db8f006a5c801452c00c01663552f001e8304ac000c00850e870001408012da7164001608001bb22da30801202be840020080157d00a3fc8034ae91a4008452896c01b660459000960801e170051fc83deb69148000846e2180022080044f09b01c804a06cce00052247764001e080089f03750080c80806f83004790801e1a4ba4000408018fd00162c8044087f82900001c80100197c400740800a75087c7c801c184b54028a1c04500030277310006c5ffa3800ac046140001e083f39700003c806808055fd000394807e5435a80108080085f013838803008005cbb322b88024081eff70001008138080049d0b987082b201c69c00280493a4005408038a70026f48036,
  0xd17f0003e08033cb0019dc8030080035548503c804808004452df0dc801208037f70615208018080016700a9d0806a34fefc008408008bf0114cc803208167890002308018a71bc00006080006b04630c800a0801c8d0bb9e080900807e410003008158047170020a187bbc003a045a08002008adb800541d7da00046080260f0be0ec8074080047f9c881c8004080035b015f6c80a4080576d008924801e0921c93000020811808017a50a7c70804808003290268e080720801c3d003bdc800811fc54004608000d3080030505dba100620804c2d02a6d4801e08001cd08002ab01c521003a0efacc00ba080017f0a23488038081636d0000c88094080b8eb000ea080b0043640001c08034ff001038804e0800355026dcc810e364a7002e4065ab801980a1cd801e608002e30d43fc8012339bf8001e604eac005831536c003e9f4d80000a0801297016af480200800fb3038434804ebf5a300046,
  0xacce80004c01a478003c0800aab0195f0800e0bb19c004008001510ad604805a17baa0003644295c009869fecc0010080683b022c2c817c080096b024f04801808257d50000748072145ad8001804b05800be14430c000c0e1504005405ee5401040800dc9003a6484da1d4a70001c102e8801380be0c800120800095404724801eb01f78004803dc9800360817a1d00293480180800529235824803e08000110800239ae8f8100a808000b308000e910a871000608cc9c001208003711a24008066cf1c0c009413b504018c35a5c4006e080332b000d58801e080dbc7000314801014fb7400381596f40064abfc8400140d1eac000c0819f9d0001ac803a0804d2f004dd0804408030b90024e88042636f74004c080002f04f2cc803c03bc0400fe8c8c88000a06f804007e080006727ed1882e808015830171a88234,
  0x800557c5b55480080801511184034810208003b3677600828608004090069fc80420e8cb0002c28b9b800100800293396228800206f8cc0048080006d5efffc80060802c2f0019788090080d7a7000a488004080175d00d83080420800f5b23282480745c899c000c01ff24038a083db290004a88064080006b0c32708272085546b0000d4803a3223f8000208b547700001c8012080aa150008908016080448303b8148012080064701d700801e0a0d4c0042080089b2822408018089250004e080275508ee54800e080dbad000fe8801cb87460000808000170e083080fc09dfe8006a020874007a0c2e7000540945f8007c0801de100309081140805e75004818815802a1d8007825899800de0800305009efc83960800c07015b008022080103901da84803e08065e300a34080880808837009150806e094d2c5000014807601c938001e08004490278ac803e0844ebb00005080040800eb74aa4088014,
  0x3e1cc00625b9780003404e67800b6805c9401da084820900005880061c02c40010080011903b754802c01a1d4007e1fe5780276080040f01d72c8082608178003c08003cb991dd08030cd29f0000608009e359841c80240800cb90cbafc801803d3a4000eaaa3d000600803a5103d7f0803608009850b006c804c080047f02499c8006080042d2ba34083e694d51c007008000a7080033d08253d000c072dec00060cab90004803d4a0005a080024b02493c801e5c4f90001e1cb2f4013e08055510002e8806604160400320800d3d0170488012036cdc0090a74ca4008808011ef019d1c800202f210006cae88d800a201bfbc0034076a64006c08003b933813c80840805d9500084c804404b794000a21bb500008b1b36000ca080010d3c8994803e3e43d0000c022898005e08082b5000bdc8054,
  0xdabfbc001ece1948007808000b301f0f8807e3057fc012e08003df25094080ea08542b700005c813c080172714e7f481760800709007528821a0800d1f001df4809c080187101de14804810818c0018069d44004a08046b100054880f00412e800103b7dc8001a2d99ac000a080001d0f96008026b0db84002a0800be900a0a0801c080166d023058805a1b0a2c0002080bfe30016d0801c7720c8002c1d9ea0003c084640300006880b20803b1b0008ac80360fdff80104091c1ef000010802814b8c000a80932929000030827e080094f2499ec8028080671f0039e4803208002e70107c08048335dd00330206e9000e8273a80000808000950717b080f654a86400940802fb3002e14800c0386c40060080048b0083f4802a030d500026081467b000e74802a0834baf0004308028779dc0003e08bce9100002c80040800e3b025d4c80663653d00156,
  0x4149a4001c3ce8740066100004308000c50387a900620c884c0060195a2400220248a0001e0a56c2b00000c80300806ebd000bf480141cc0b400d008029d500401480180a4ae400080b5cac0052094de8002a08005f3002a24801a08084a9000eb0800a08004eb006c0c80121547e800240803d1f0106508018080021d040620803c08001bb08004cd01d0e900500895ecd00006882aa115044001e08052c7004218802c08005ad1130e08024080210d002f0882caa9150c00040806193000b4c847008a748f000074801c080c18b001c4480080636dc0090080cad9001d14803a080857b001c80806e037324004c05334c0014080c5fb002f3c80160800125035fe8803c0ea9c0001206954c001a482b88002496032000ac080048100d008804896b0e8001a11894c0096406898000a080062f1fad24800c01e684005601aa8000460800b7b0052148018,
  0x8009a900819c80c0b259fc001238000034e507080360c35ac006008173f300012c80200800a7b0fb95480120800b9b00640080760804e5300036c800208616d300005080360835dfb00074c800a4ec9f000180806fbb019da08024048f480030449928008c0203e0002a080e42b0056b488508b22dc004408005036b3b7c8034080180714f64c8008080260b0018c4800a08008dd0dfbd8802c905a400046080eaf500051c803ca745dc002605c230004808269f90001a08006080161900cf94803a08a360000eb370ec001601c4e8000889030800340f13e000ea255fb4000c06d95c00300800c6d51df14801e0809f53001ea880020808acb00094c81027f3bb000280a6440017c42ad0803ea0830bd500008c80660801bef01688883660344fc00a0081056b004b9c8014080009d03001c8034047a24000608000a708001cf09f601000c1c48f8003e,
  0x885ad003d8084f375000080801608549dd00003c80f203c6b0001c045fd8000805a9c8002e080052f24be5c803603a320008c08003350387b88006c9b8e40036080a1350001f0807008005ad0161708012083d0b5000234802038f05400940865209000174800e0804c0d001b98804c08008bf5f3df08018080005352f380819a0b8fac02440e7ef4001266f120000c423dc800060801d3f093ffc801e08027a700084080cc088976700004882120825fbd00070482b8080049d026464800a08000c12e500080380768d00004098358000c080013d080067f00fe11001e,
]

theorem S0 : RSFrame.seg 52065115000000 52065115998620 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410510411441510500555410554114450514511455454155144510414110404454014554410555555510515555555554515555551455555555555511555555555555555555415555554554555554511555555555554515555515555555551555554555555555555554555555555555555554555555555555555555555555555555555555555555555555515555555555555555555555555551515555555555551455555555555555555555555555555555555555555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065114991808 0x0 D0 7627 = true := by decide +kernel

theorem F : RSFrame.finOK 52065115000000 52065116000000 52065115998620 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410510411441510500555410554114450514511455454155144510414110404454014554410555555510515555555554515555551455555555555511555555555555555555415555554554555554511555555555554515555515555555551555554555555555555554555555555555555554555555555555555555555555555555555555555555555555515555555555555555555555555551515555555555551455555555555555555555555555555555555555555515555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065115 * 1000000 ≤ n → n < 52065116 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065115000000 52065114991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065115 <= b) (hhi : b < 52065116) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065115 52065116 RSData.cov b hb hlo hhi
