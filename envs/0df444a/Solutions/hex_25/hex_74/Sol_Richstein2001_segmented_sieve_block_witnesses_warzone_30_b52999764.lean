-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999764
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:51:59.944304+00:00
-- url     : https://prove2.me/submissions/55041aa5-44fc-47b4-959e-11042b06febd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999764. Every even n in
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
  0x80217d1323e4801a08001330e3da0809a019f2c002c12c13c000a080973700a0808078b7e790001e0805675000d8c801abd56e0000a39126c00268801c000480802803035030800401b048000e2ac10400480cacacb000004805ec689400002080016f06223c800a080545f0049988012080191b067cd4803c03f144005a0800f4f64afb880141d509001d80800be907968081ca080086900bc8c82d408011f50018e483f82bc78c00104caafc008c3d18e400125deae8001c080009708006230182410030080041900de60801a027404001c09350f500000c80081eeb3c001614860800980801e95001e0880960800107019fc480042cc8bc00320983c07000010805e590154001a080835100020080640800059080009d968659002c2f07e00052080793f015984801404fc9c005a40ea60004608070bb0077f480080ca3ac00600ae5cc1606,
  0x3a31f0001008000c702331080b408145e70000d8802c02a5b0011e0921b4003c08004a90565d48042097912900001880080803c71008ed8801e0bec7c001c0800175202bb480200f647c006a08001910800455015fc1018890781003d68604b400480b661c000613e4f80014036ec000be08020b10b1d8c802a08bc64500003080201956d000600383b00004080477d00310880380800481031588816c0828d8f000360802c080028700b488804c0800d811ce4b0806c0267480032080970f007a2c801e0802813000a58801c080000d5c2b008048084f0eb000030806e022cc40024196474003408006799f287481ac08002a1080033b0177ed06460809b2f007b00801408000a716c4188042807154000403caa4001808008f904c70480140800d8b00160c80180800067080042505a7cd403414e11c007808000c105307c802408002bdcef3c4808c0e27d4008a09561800f008003b301d42880e2,
  0x807a2d0003908048a210200012080065b00c45c803225de18004c080538f0019808006080299b0b034c812e080023903236881560800ad9038944802e219b70002608035ef0009348004020424004808001b70094bc8056080011901018082803e8c8004fa08023f9018314800408008e1bb1c4c807871c52c003808011fb00298480288f843400060800355267ac880661603bc0096b5c7100096099fb5300000c80060803d7b01c4b880140802d71006170803c08001af09d3d88064080c7bb0063f0800208318c500024480640800c3100201c8054a01eec000e0801faf032da0802208129dd0011ac80560811821000770800a080030500c6b480564e931000b4080250707ea58802202690400020800859003ac0803605ee8c01440bfe1c04121ed728002c04337000d00803055000b70800208ed40700002c802408f1b5b00001480cc028b8c01d20805b790007088044080da5f0006a08018,
  0x8027170960348046080238f00292881a42e99200066042774005408002d704e51c800e0801499142e70800c08004250cc6e880f0080092303b7c882f209cd8c022808026d5033edc80300a635c004a067fd000460800595a8e8a480142382c4008a08000bf08001bb0a3d19007804508800543b65300012082b24900010c80c6643160007c080023b0af4588008080079d01b758801e0800f5b02783c8048080be6f0001dc802e08000b50485d080480800ae515066080081dbeb000280800175052bc081100800d4f05ed20806a2fadbc006e06bb100066080427304306c800c0805beb002c3c8028080838f000414810e08003e50e0ee081dc03cf6800ba020414029a17f84001b03a3660003c0805e490032f880280800f430ec148805aaa793c004208003771036208002080080f0e8c9c80820801229208de88032080068341cb3480182180e4004c0800503003c3c80c0081e9770001bc807e,
  0x842b2c000e08012c100bce0800c0804799013eb8806c0806c7d001af080065c8a9c000c4c0e6400120b9dc8009a0807e61000ef480502d6ed4001c7c806c002a0a38780020080769f003068804c0267f0000e2f5fb4001e080669b001058801c2f3a60003c4132f80032081a7f10014cc800a02faf0007808001df00a2c0801251cc3c002c080430700c334821c033e4400824eb6b80140080c541000568841408867fd0000208246080184d05d50c800c4d117c000ad40538003035d9780018668fe800260821e8d00073c803a0800d55605748806223a98c00405496cc006e080341b04628880840800c2f31621080040a6a58004218a76400069728b8009e08020ed01cc4c8022080007f030498801e19652400500820407000374809608022f7000c5080700802f0b009b10806802e2e00010080035500d7408026,
  0x4d51c4000e55d3c8001c080285d0021c08090080012501e060808009a3c75000020803c04cd780006080ea6d0028e4803c08162ef0002d4804675c648000e08484510001e480667176d0001208029f303dea480120800641c26488803c0800dd3056950803a0865191000024803e080007108b8808078c48b50001c08005e703b118800e044f14006c08020a1026e9480406f9edc0074080032900f244875013b2a401b407800c00380804d410034b48022d93ec00002080015108bcf480d60806ffd001c5080260bffe400280800e1700366c80246a793400680802e3f000fec80163db810001e2062bc00260d29f80016080015d201b1c800e0802cb700bf6080102b73400042080028d01368c80260800c7302d110800c08002ef08004fd00746900e8a788180008080201b01902880a808002650196d88046c6ca440098080060703e24c8184a8e37c063c080201d00276c8018,
  0x843fcf00003c801e08001759d8708802a080d9f70063e48096081f23d0000a8800c34ef0000080813ecb0022f0804601f95c001a01f7f0002a218b6c00220801dc5007cf8803c9a3fe003da0807e2b00346c85620802cdb001368806612a50c00aa075328007208038d5005e7c8004080062b0041948038b39bfc00220de9d8001a080548f0176d48022080063d0d4f10800626a7d4000e785be8003c042290002e0800581005bd48008045874001204f24000280800dcd357690806c081d071001b78800208007c9010d9c80dc08036bb002ae48086080055d016bb080a0cc2b50001e08002c5aed2e4800608ddec100007880480800b4702a048805017f3380058bbe10800ae08096a700ad04856408b362700006c82880804a5d008844803003d3ec0002096bb0001c030e58000e0809e6f0006c4806a0800b5148cd08802c36fbb00004706218005a,
  0x2ae6f8001c082380900120080020803653004a9c805a08000c108000e33ba4490046080065530e9f480260800755004bb0805a0b8169b000004805e0801e4f023d008032086c29f00004c82a6080010d0318d086600c61f00048519400001c08016c325fcc880302910a80002ce482400461bf2e800a208000f108002b305a4bd000e3f35980010094293900001880321f05ac004002f37c000e0802e37003bf880280e71c80026673e8c003a0800427012168803803d048005a299e34002e080204d02b0988050081ae990006b880120801aab0cdb64800a08002a50dfef08078080001d5ed40080420ad0c400307b626400f208002c50281d881300800137080024101f0f9010a039214076208009a903be0080121e70fc006a038e38001e03e58c000c1f343400260803fe90009e88022080039706c60c801a11c7500004024eb80080080156503f5488004088d0b90001208006,
  0x8004ffd2619080360801223030ea4801608035bd021ee8803808008c3016b98803009a5c8006a3096b40006097068004408006410e7b00805e53c0c4001219faa000320861e85000104807c080135d024d5c80a801bdd40024085578700015c80fe01bd70008a1b272c03ea6fcfc8001e147dcc0384509594000a2df6f0002408033a300ee3880201c55980016080010f080012500d4c5001e08000294eea00803008010034b7da080300215400006c35ea4002c4c9bdc000a3a1fb8007408011ab1d122080d00903c00006282c84001889aa7400620f7940001c1b388800c815c2a80040080127d0012a8804e089bbb10000b48002cb7428000a0afa940006169f38002a047b440054081bd25000144801e5ac900002c0803bf50042388040081b20f0000a88080a4d0f800700e2cf80008,
  0x64141800244ea260003c082fc7d0005e880b6030d7c004839f59c0024080c49100304c801801e25400849ab3c4000608002870060e0806452d898002a080051104026c80201b60bc01000802807003ffc83de0800bc30017e8814c08003e5004db0824c080366d007e688078abd58800220a827c00440800aab01577c808488349c00220800a9f00f9f08056080ce99000b6c803a043fb0003c0e39e8005a080475d04a154801e0803b89003af880380807a5f002de88010846f780026703bac002465946400460802c41023fe88090080a4b9001ed8835a085e32700003c848208aacbd000080809604747c002222d610002c0801aa70041d8805202daa4001e080067f5226d8801804db08000614697c00440800da3045a34808a08039bb001900801608001b1032544803c30f72c00060802bf9054cf0800c08006f1003138808c0e79a000a8,
  0x8167d7002fa4801208005d10718b8810c0823939000330816a99ada4003c0a07f85000014856808013d500450c809e080159b0e53b8802806ffd8001e3be3d400380229dc003c190f0c00340802149000a8c8014083d78d00033480301326040006083d5170000988010146dd8004e8ba91c000c0871af10000b480780a8d2c000208000130cb540c09c080086971b438804008000d3014b08805c08022e5034c3080363f5434003c05c2cc0096080078b002540802e0809ce90060848026080497300f9e8801c0802b7b014be0806608176b300027c80e6063968001c0bb350011057d1f001d45a6bf806340802b6d018360805008005cf0410c080041240680060080abfb0061c88020037bb8002208691af000024801e0800a1f15fd98814a48969c0008080f38b00235480420820d00018ca39a0006608b12c0018081fc15000164804c080099b03a6a48012,
  0x80c5a7000138803e46639c0016299c100048021d20001ec19af4008a080085d45f4b0805a080e01d00081c80560b63b000b40b336804240800b030a56008014d26908000c253640001608005097e60548006084e28001e080064950da2c800e62479000420808edb00268c804208003f1003fc88064080010f016ce0801e0805bc90049bc801208003cb0800665005d01005008053150002e0803a080006d08d1bc80ea08000c51be4a880560252ec001208002690161d88006080af3300052c812ab5fc680312151c4403f6080051702ee48801208114eb0001a4803e25ea88004e08016d30b5bbc80ee1de14000420812ac1000204808c01bf3400122ff600003c03a6a8001602ec2c000608000fb080018d0dbe71006808040a9007e80803c155278002208031ff00153c801a08314e9000110804e0827343000a248006080105100ef48803487f78000200801f490038c0805a,
  0x2a08000345be6a801860800bf500cdbc80504fbaf40084081bfd30001c480d00dd424005602c9f8002a08028d900a334800c080110b0039dc800c082998100070c808a443a80001001b960001e088dd1b0000fc802a08001cd08002230654f1004a072094006a080011b08001df00f16902840800443007060807208001fd080024b01276d00fc080096b0492dc81440be7eef000004816c08000a3080011b0300b5004808015cd022164801e08015410c75d8800841f8280004080152b02934080080800a6768e1b0801208001af0dec2c800a0805035000af8805608012d100628c80b80800cf703c32480a20802cb703040881d0080017b08001c100e009008208001df096444801205e53000200a21d000240cc6c801d408044090003a080540b8838001c0470400008080aac9000430809a022d0400840801e4d015d5c805008228ef00019c822e080026500731880b208063f5011f1c808c080031d116534806404ad6c000cb2752c0042,
  0xe077c007876e404011a080028d14c04880f6080cf370052c4800a42004800180802ab9012708803c0800209c906f08044080089b08397880ee08043f100063c80ae083c48b00009080a2080366d0045e48446317140006a01eccc002608004ff4be6e0802808001df1becd0801401e7780094080683b01fe0080080245b0000610c25c001e08153e300131880220a6b0c000c09df4400120266e8007a03e22400340805c8901ab14802608005c9006b80804e4d616403e88dd4f4001e083668f00019880180800a13017bf88020086517d000148800a0800a63010d6480b401b87c0008a7edfc002a74bda8008801ff68000833afe8007008000b30459488246080014b037284824c0800eed004ac4805c22b47c0016080562300198080140801915000fe8807e14c224005a080913300c6e880160822cfd00069c822812908400300433bc0026,
  0x8002510cca5c8048183b94036c082f81f00065485646480840026b34dd8001e47ab1400180802f6f027d9c800608024d7001b508010023790001adc62d4001808006850174dc801c8f553c00de1cb6d8000608009ad04fd94802c096ac40040069a2c001a080d24700026080062fe5a4006c0544b4002e020160001a4fc61c00349e931c004801a99400140b7bf19000004804e05b850006010000d30380f0808416d078002a04a8ac01ba08003df00576080082b7ef00556080683f0002f480f2080055704d30081cc08008ad27f678800c080083307bf30800c080045d003588801208182510008c4809e08009892b9cd8801808032290034d880183c1448000c0801f910434e0801e4397fc0028081ede100182480660807e0500295880d4a33c6001ae083846b00009c803c0800b51002dfc802c0a624c0006917b880006,
  0x4bea0006c080019103847880c22a8c5c008a081702d001690806c08003f58dd6788028080085d00bdd88048048438003c4098c00140080094f0365c0802aaa546c005a0800f5300af58804097a5c8001a080071f011734801e025f78004246bc5c001c0800a1301362c803c1bc57c00660800b5d0068888014083387500082080e408000e340ffa880c408007b5c2661082d8080037310b0a0817a08091f3008da4800a08001b739e74880140803e2f000410801c2c0f2800960800377080038b005125000c074e14003e366a48008a08002f500871480a8081d86f00086c806009936401f239e5d0008a0814321000f6480160806d0d011e50800c160e4800180642480006080108519436480120804d2900b89880080802b3f0c221880be29429400c6080139f02b920805446fc68000c08002570075608014080a58b003038803c0e0fc000a88614f0001294406c0034,
  0x12b730009c0801f85002178814003c7d8004c6ead20000808004a30049d0802a14102c0012080089f002d58809008000ef02b7a8811e18d11c0542522a58000a08e667d0000248042080016104a6a08062080724300dbac800c0a23cd5000014805a0807e71001a90804e16f964004008013f9007df4808c087682300014c8024adf9b4000408081af00062480b0050c14002a08000fb080013907fb99000a02ea7c001e08000ad080044901b289002a08003fd03291c809e0801b910e085880d661565400e40800ed5262a94801e080ec690001388008b466f8006c7fe0a000340801dd70a2198805c08002b300d9c08120080603700320080841626680160067e18016e080819d00189c813e1c3da0002ca12928003c0801597025870813c0800151164da880fc06bee001680812fcd000e108026085376700002c801808036af0005448012080afb700c490801808008415f380080ba08040f700085c8016,
  0x216cd00046080065b003b348032085b3a50001c0804c11ddf800140802593003500805a056a9405bc08004eb2633ac807a08020ab001660806002bca00048090b70300001080300846eeb000050800a08012fd15b4cc806208000712c9938802e7def8c0062080cb09000298808a0800295120b2480349d8f54001e0801f51000a8080740810e1f001448805e686b5c0030080006d1a0bbc814ad47fd80054080007f080021d01e84100920800d8d1897b4800cc7192c003a40209000122c2674004864db7400f0080009d08001b7039ef5023a0800083080030501df89023408003b9052860806208000e5080013703a2ad01360806661010e9080200289f0001c081bb69000198803e0bc17c00b808009fd00ae3c802a0800107080016f00fca900147348d000360d2a2400960800089043018801882e6e800240803ec500040080f417c358001e0a89a7d00000c804a088029300009880b41d642000d008002e30297c080a8,
  0x2ff0fc01600efc3400c80acc1c001008000e3013e0c80120801b3b00706882940a68c001b2025fac004e4e2140003a080006108004a3036f0d0002352e3800040818a9d001bc0802403b4480020080d265000928802808002930800493019459000cc971700018c97860003827e5f0024c08006cd006148809c080006d07cd60800c0801b37004ad8800408051e3021cc080065f1dec003c08010fd02d5648086071c90006a06c5ac00360801cc90155d08236168a3c0058080061f02534480140801f49003f2c81ba058bd8019208003a108003d100c93d001208949000300c01b000020737e400720802735014b888046080b8390004148044080014b080019103699500580861fe500003c824c0803119000aec80b6081bb5d0000a0800a08003470049d480ae01e390000e082f90b0001b480060807a150007e880120bdeabd000004802e0800fd1003618803205cb040036021e680024,
  0x8000892096888024080686b003b408020047180005a080195b00ed94824c0ab9c400160d027800300825ca50000d881140800869136f80802c08057b5024cc880522ccacc005408000950d448480fe02b3a0008e13905c002a08013910341d08008080007f080061702c06100307ca8000004080017b184938803e07d0fc00120856f650002c88082a739040042080041903021081880800c95001f408030a9bfe000060a91e400362510380028080040901b318815e051f4c014201c18800aa09f46fb000014803608008150078f88004d79c7000d8080023bc9daa0802c08008dd002fd8834e08112f900160c825c080283d001b248050080a12f000ca4800408028d9000e9480060804ac300048080200800e57064b40800a0800af301e99c812c52f1ac00a4080fe69000e54803013ef44005203622800ae449acc0048080451102630480320801ad500a438808208004fd017994805c,
  0xd4a1d4001ec297f000261f022c001003221400309db9540002a3cd00011228d07c000208bd080040032088002410000292b6bf0800c02efc800b00800125053828805e09f2dc0012051a68003e020d9404247aa084032008fb02100001c800aa03fe0003e08037d500100c80180aec1c000626dc28000623e9fc00660801bd101ac5080120835d1f000104800a0800065080031d07e1f900440262300010080010d080016104b391001e08008cb085824803c15717c009e028fc000760800a131b9dec8026139f5800160800977110e2c806e080b8d50014008040080017b04b180808a394c44005a042078015e01f7a401680812805000764804608147830001208200080059304346081140616e800120801b5900097c800a088b7cb0000c0802008004b1009b0080d6080629b005634808c08001fd00790c820ed83060000c,
  0x800b51168bd080240802b5500c2e88044094d30b00002086b4078cb80004035df0005a0801a2303da4c801e0abfc00030080786d001fe08008b8c49000240804eb30259a880040802ec3035400801808353e300039080065a54cc00360805149001b4880125ef2540078080058f002904801208019b5005ee0801a09b2f4003c0800ab5001c6c8126d4ee38000a080e7e9001b84801a21f1a0004c2e3f38005a801d440036034308009661dcdc00bc0800b7b00164c80ba9f40d001b008000b50cf67080d60800e8f0a86848014090951d00002c8396445090000a08019fd001fd4803008022e1008c648012080075147bdb8803c08013ff00bfa0800605cff4003008087a10076ec801e0803feb053a1880e6040fe401b603fac000580801d5d01d7308056082279900070c803a2b9470000c0803335040bd8801a08033070027ec805e67f2d800424ac5a4012c,
  0x1dc41c004002f8740006168cf0007208007134e057c80480800aab0056f480f2085f57f000148806a0802c170013a48020902aa4008ec9f5880096ae404400428f92c800420800097355f8c800808007e127b224800c03b7ec000602c5600072028a840112080ae6b009f78813808000e908002a1011b9901529e0c84014220000039b028080860800b6500502c848c080094f0f10b4802e0800f2509b70080140800a7f1b20c8803a024da40012080004f080005303bc41005c0585f80012080469d0015f48040080325d000504806201a6e0009c0803aa9020b188004080d9ff000ea0809c080004309400880480820ad30000788066081531d00015c800601bcc0000e2ec8c40028ca3be4001a0800209022a20802408032b70566d880580800f951609088024041e20005c024dd801860812c0100229c809608031c301b49080280804fa900186080140800859571b3881740260b00010,
  0xad06f7000008800408002dd014d6080960819b7d00015c804208044c903537080928448dc005808115550018b4805c17590c00dc0800e750405e4809208025010e7ba8803608011a7005944805a066e7801aedaf72403f60296a002f008008dd099ac0800c348e68000639dea400340800a3906c2dc802a0800d6900372080120806f1f0030848044080010d01029480160800293010428800208033eb0015ec800c0800287d71e248040019ecc018023790c00620800af30015b8801808645dd0002388024080125f002530800c0220280012482dbc008208003c77d2170805a285ce4009818538400a8091aa7f00001480cc0827b2100022c8172080149f002ac08024080019100bdd8806e09dfcb70000148028080008b422b748020376f6401060800035080014b3162010056080038f01b81482a00c07519000004838a0f53000010059160003c3d1c280042080002b0800125448a7d003603db78006e,
  0x80004908000fb404ac1001201b2f400540800aed22a10c804208002bd08003fd0114f1001808014bd00b34080060804a7d003f6c806008004b1af5534803cd371fc003008095bd000e948254080059f18f19c805e0800e8f00b86880bc080001d080050309344101d80804c33000db080c60800fbb00b16c8002061400001c0522d8003061c0680084080132742d1a08104688aa802985b61b800540800f31085080801a056dbc000a080003d13aaa8804a0800dfd2b2b0c801008018eb12551480084b2324003a08000ad055500807208000a70800151041ae50018138a14001415380c0018080157f01c594802a08016e10adcc080420800c0702eb1c84ba0801169133e18802c019f700010080042511c1f0807807d820004401dd9800240800e17041e3080a00804bd90147908006b77dac00180698dc000e08021d7005a58802a024784000a9820b000c63eb2cc002c08004c1030c2c800c08045af0024448036,
  0x80e1c1000fa080764229dc000c083c0e500003c802008051f5020e6c807e044f600096080635f0003c480100699b4001435d82c033408046c9001aac80781fd2d400680805563002f8c824a0800cb91061108080080038f02123080280804bdf020e2080ba07cb5401220815fc50008a8808e080016f03440481b00832e6d00060c8008080024b15fd9c8034080003b1c0284802602dcf8005a08790ab00017c8004555c84000e081cfe50001d080240847cef0002d8809a531b4c00c2070eb0007e0801c2d00686c818c1e9b74010c09eb43d00000c800c080090500d7f48054080a18d00084c80481000035c1ce9c801408e1fc01f20807a9b0001d881c6080041b021834803824814c001008000c504359c8080038ec4003408087a900b30480ce0816f390000c881560210a4013802c50400282572d400180803761013314800208000ad40463880460b2c14000808d8cc0016,
  0x616b90000611322c000e53993800641afc40001e0cb334003c24b604005687b5a0012a254814029c08006230050b480280800a6f00a44c8030112c5c0024080440b0125c485cc08270310007f4802a0c57b0005405a0580006090674500001480280800eef05670c8002535388002808001c10143888006080144d24c1d4800e08017e90a58f08030080061f03f6b08022081639900158480240bf784002001c45c00483aa68400a601c638000c080010116b5108408080002f08002953549c1004a0897dc00660848ba50000a0801cb16558005608039fb00e74c809a32b0c800200801c2b0079b8806c0800139060970826408009eb002fa880dc081e4750000f0800e05a89c0004080164500a49480720801a93000c18803e29a50c0018080654b0043dc803408002772997e4800e0374c8008a080015d2737dc80340800fef07c6d4800602fc1000c8,
  0x11bbd80030a9bdf8000208ce593000064800a08002f52dc5d0808a01f26c000e32b3c0003a6bc844000208000670241d883d010000530590b8833803b90800ac08002690b4ea080f6787e540020081723300016c80460800fb50a42f8804801e4680086081b60b0004e480060800119076000807e140a64008204ce000020080457f0005c08024098678000a080006507a2a48002cd1ae0002a080009d17b07c80164a9a6000263680fc002e08002510800371037d8900cc0800241027a20803e11c26c0054081336300178c80840801db7156d6480120800ae598e51080f40804d9b01339881a6080118d191a1c849c0a0977d00000c80920800a7f08bc40809408001390ef1a880020a58fc01bac77820001414e688001c940d40005008001f70c8960800408064670003d8803816bef8004601b3b4009e0801e4f009be0809c06d7d80010080002b61b4f8806c,
  0xac6df4001e5dd590003e080bafd008924800a3720000030024ae000120800f530051e4802a0802ee706b23880bc08023c500191080160800b6f0f6fcc806606e35800a808000ef023e3880a4080020b0116e082c208004cf99df2c80260806e89000250808e1d8314006c0821a79000e7c802409869400240801e250dbc5480620800c41176ed8806408012790342c080aa0b7f1fb000004800c126bb4000c09b63c006406978c0006080019902afd8802a0c55bc006c0802ec1002a9c801a082a12b00026884b608002090184fc81da08001a308a5f8801c0800815008f1080420c51cc0020150c5c001c080116902876480020809b270076708040085efa500009080140800eed01f468801e180244008a08093d7009f5880160801f670040bc80120804cf30033d8803c08036e9007110807e08098b1008c34800c08ba9b500003c80320287f8003addce7400de080058f004218803c082fe1500069080b4,
  0x8001f3db42c0802008085b701568080ac08178bb001a5880b002e7f8000a049c5c003c056904005047e0f40022080014b06fe88802a4a1aa4001208007bb0035a080620808341003cdc8022080afab00031880aa0811a5f00036482ec01a18400500800511047114804e889190008e080220f007a4c803e0801169020e7880be11becc008c0800a631d5bd4803a08012710084908038208ae002d40801aad01fb18804e0801e4f00a71c8036147810000e0804dfb0004cc801802257c00760800f251dff88801408033730023f0801e08044c900187480b867c16400ea08000b30a8030813a02d32c030008000bf080012526e60d0036080e875000dd080400800871273690805c2744a8003a166c74004808008a5015234802a08008bd436da08026080c82700445c8012461d7002161352bc019208001bb023f20800429ef68000c0800a992ccb8080360806bbf00132c801a053660000a,
  0x9c86000480806f3d00305080c6080016701e97481da2f5f9000c66bba240148521bec00324a4c50001e080fd85000104809a08016d30272a0802c081a705000998803417bce00012080363700243c806008003d1076554808608204d90001d080a023b9b0004273ff4400146c167c0006080020908002f90121890070b9f448009209bbdc00400800bcf29f0dc808c0802eb7095f3c83ca04b97802401581a800a20d3e3c024608024430024d8800c08001c9468f60801a2e35740012081a7d100191880d8ce6ca80006080d58b000424803a0819b6b001d2880020336bc001208ac10000608a6dc00040801543003324800e0801ba711b040807008f8abf0000608006032fdc00142000005bf5e64c06c0800a5704b56c81720800683a7c7308014080926b0001e88270082bc51000058831c2b3dd0002408e4727000018801a0801615015f7c802a080c37f0005208010,
  0x8111eb002aa880140803b21056cc0800a08002f9007ecc807a0801a2300144880d0080041b7549c8810e60f84c010e2f4ae0000e49a66c001ed26058002809e8c80006167ed4003208000ef15e438800a08004c703186c804a08004552ddd60801008700000080801849001570800c080017b080018d00ee49004e436d8400780ab50c002a080302301709880180375e8001c0800a8b5025f08042080028d012e7c80681b9164008a4239e8014408009f7047a208204080013d3506d882260800a1f01a5a48134080009702ed5480821de0e00006085bf330000cc802608000c708001a301251900460800a97260acc802a0800b7b083178803c082d989000630805a35cf7c000e03626000725bf6b401de0800c25005640807804e57000260abca4004608447dd000108818c080370701eae0809c1584480002085668900005c80a808052c30003ac800a080000d080006d204cc10012080aa15003f24803e,
  0x80b98d00052880141489d0001e24b7740036082a743000148804e0f6df4053a0801ae302460880406a70b8001e08004933dd1cc806c0802ec300825c803c045414011008010a50b6264806a08001375687b880180801f390dace880120803c1f00059480060db6d8003206152c005208001152618d08294080dcc70044e8800e080071f03bee48072080008356d0f880480255580034834e7000060854af900035480180804c8d01199480440a24040018080493d000394805e01e18001400e6b00005201ae14006c06632400781a1d74005a18dc2000981cf390012a05fcac02520800617040ea880e6080dfab000464803a08001af00f6188002035f540012080510b0009b080189f8060003caacfd8004e08019a90191bc80125942c800780800acf01c0e8801c08467270000c08126080121f00132c809e0287a8000420a5700024,
  0x31ce6800060801459000c4c801e5604700022080ad05000dec80240800151049734802c1a98f400b43e2f54000a0800779015690804a51f2bc000605369000642d1128000c07ef900072080273500177c80124ec8280012080037308003d7005c1d006c02afcc00aa081886b0001e880d22d17a40016080014b015978803e01ffe400280800a6112f9548002abd2880030080648d000358816608025cf03f1ec8054080028700c054813e0800fb3008fb88546649b54013e082d4c7000960802c0eaa280018080187701fad8804808126d70010b880580809d2d0012a880380801f0d001c288040066fd8000e0845d970000c48048080565f002a74809608020290174108024020af8005e9fec34001a11c94800582c2878001a080898100220c806014b5f4002a08000890f4660803c0ccb3800b20800bb9015d7480260806fbb00b99880460800959b0562c802a,
  0x89a343000018806e02225c00d20801aff003248822608010030018e4804408029a1062534804009a9ec008a77a78001f408014a100d3a8826e080028300af2c82403a221c001408115010000dc80040855def00009c801408058550113fc805e028c38000208004cd003dcc802808001b10102fc80140800c9500222480160c2b80000608046e5037d64801408b76c5000044801e08032f9009a90803cd0d9a800360826305000674801c0849b2b0001a480660804b1f012bb880080889edf0000c880ca080010708002a506fb7d004208000612b650081fa08035d5000ebc806008005ab038284801e0800b8905ed308442080183b00954c804a0800167080029304c559000601e794001208455b3000188803c818ef0003614cfec001e0eb358001c0806d7301a4f0808408f54d900001880060801d9900354c8072081690f00274880600e2698018276dd7c01ae0801c19008aa881dc03872000d008001eb101100800cb03da80008,
  0x80155f01493480500800c078650cc803637dd200016080048b004e84805c0801e17106484802e080f44b000660801808009c71d013080140800511104eb8808e3b943c00560391c0009004e86000240548f8001e44d0a40034118a940032050570005a084cd63000404800c081e5570000ec8054163a5400069fc4100012080629b018a0c813e080023b0275b0800a08046810003fc803208029f3019e3880d004b498012208010e704c804807208043e10037d080d0080004f034e90832a08021c7000924839608d093d000090802a0826fe900012c800e21e660004e22c0e400460803c1706b8088014140ad0008a08017d5001d2480167195b00020090fde10000108100032550002a08005e707f764801a085a9050000f8801608078a1000474808c045a24006627eb48004607c8fc001ac72d18002a037334013e1350c8003c080164500b2f08004,
  0x8000e904b4808048bafb70007208183b300044480480807e790130ec801e08028db0099c08048c6f690010a08103ed0000f4815408032cb00057c828a0801933001ba08036081170d000bec801008088cf000534802008000d308002330ea7f54028080062300a10480c215b8400118086c9bf00003080ec080035900bf68806608015cd079a9c802407593400d20820cc5000580806a20f0ac000608063050005a08012080ae9b00c1148048380000379c764c0f0080059f0191048032080f425000118802819fed800205e6948008a0801b9d1a287c80040803feb0014f48044080012502473c802801d19c00c608000d308000df10dbc9000808002c503c538803408006fb0050a0802a08026dd000e04803cda0244004e16f3c80014080fa6d0016d0805e1c16c40210080189d001f14806c080008b0b070c80e408018d9001704832a066b400330031da00008080003b08000970ba1f1000c42c5f80006082aee3000c44801208003d70d7b88802e,
  0x4e3a800240800ad90bfe50813408046130062f880160800067080017f09dced006e081e4310005008028082688d0000f08122091ce4032208002ab006e8881fa14334400ca02fb2000b60ccafa1000004800a0503a000142c5eb80034080025101aaf080b00802a4f0c64d08004080037705680880563a783400eab3afe8003a021a7400b61b0f28009a080c0bb000e1c8048b28b1c003c080c77f000654800c15caec0084080042d08da7480060800407017160800808015650130d0801801e6a000e40800bcf0013d8805826b6080464097d2001600800b6fa23120804a0846c3d00014c800a060ca8006616fb0c003052fc4400984e992c00341991f4003c08009f5be7e44827807ee9c004e08017a52611d0802a0bb21c001208000fb14eeb8802a3e3ef4001208018c7003140800a2b7e44001a18ab38007808152950003f88004,
  0x8035c302399c809645cec8008e0815ccd0008f480b014b2f40138087254100008c83ae08307670003e0803ac769ec000e08009d903e9f0800608005ad024f7c8016219f48001a0800cbb00a724803608017bf0adfa8804e01d9fc001e0800c07061760804e045f5c00ac814494007a080485b00860881f21a4604000a0804e2b00ca80805a0800971227d24802a0800f0d3b62388042d60bcc00904328f4006042465c02c608014b1001f5880d608032c9083a3c81e20807b55001af8802808004a900f408803220d68c007809902c000a08106bd003ae080380800709002d50800a0313bc003e0979f6900002080b208066d1005a3c803c08001af49fc14803009a7da500000c805a080243d002730800e0b8db75000004801e08005c9307228801e086483b000074803457b0dc00263aeea8001cbabdf0014a08085f9000564805a01b378000c090b33d00003081d6055fe40016,
  0x8002a50191a08042080024b019d3480180800419004c14800e0801f9d000ad081180bdde000d21c41e4001808012df00dc4480206ac22c007c6a7424008c501bd4015002873c02f408008510fe6b4832419d0e4010e20c35000580800277042ba08006022cec004272e370005a2dedcc00540800a1333111c800e0800e4b1269b88006083a44100004480100b7dd4000608004d500fd208030ceeec000360825c6300009c801201b21000f21b77fc00dc0371640078111b7c007a0282500012041584002a038c0800300800f4f0055a8804603414c01d61f456001de080009d01f20c80d4080490d0004fc81c0080137b006054822802820c003c080059fc6e6c4800208005030042d0800a204bac000608020270343508002101ce400702a7fd40050d49ec4004208011c30b132880040802d1d005ac08056,
  0x80166f024044803a08345e30002588032089802d00006485d643808801ea09303f700000c801a083bc1100023080342c97a8001208039a701539c802c05c50c006a35ca78001808005cb2ff598802409e520004a02f944007c0365ac016a0800c8300578080220d52f40008080026b404cd4802e0802f2907a370805a08004d5120a2c800e080031d662e0080ee04ab8c005c1e704c00a0086ff4900009c8002080002b08d2d8807e08012b900b6448046247b60003c08018c100aa2881a60804b3b006a9c804c04983c003204e1a00048a9fab0004e02ea0c00040f678c067408429610002ec80540801d4b00131c800c080047f01a39c802808007e10407f4801403e3b40028060edc00486e2c1400240448ec0122080c433000160800a082c95900075c80140802f83002c3c801e1629b800040801bd90356a0807a080521f006a6c8030080010f08002810180a50016,
  0x1f0444004671911800fc12f66001bc081b3950002e88212060ed402b803a8a40022081916900057080260740fc00060c8968006a0426b4001208001cd0f7ec080749fa13800bea913f4000e05bc400012037e74000ac8b51800200800d3f008888802a9346ac001c02f664018808633250000bc8010080648d01179c806e1e1bd0001808000250800035579f81002e0841fcf000294805401f92c009208000d31c6bc8818002e3e802040800df3211c90800a057c24002008004190e7bec8070080006108002770bbd4d0026080024b11669080340800d2108fe98802631ff5400280801ba7125f048048080060700597c800808058f90002fc803a06f888005c08009a303040080280804dd7002970800c04237800080805ed90019e8800a0802f1108bee480ba08001cfaae200802c3bbee8010208000f1013f4c8046080260f000f78802c08061c900e4408012,
  0x27ddc4000233298000be341c6400a80ad166f00000c811c081af53000fec805804671c00fe0801e1702533083e4041fc80040082c1c700031880540800c11022fe0801e080d2c7000444803e152458000a080a5110014dc8152080468b0029308264080e0d700011880186ab248007e08005e70e2b9480120800125013eb8801084f048002c023260001608005fb00e04c80300e217c000e5023a80034035130001204afdc0006103fe000920800fd3002374802808175850006e481020805c0901d868844c0814f8f000cb0811808210490007e0800208005c91bc2448024058fac002a08eac6100004080160802b8d0336fc808c08006fd00202c8022080769f007b18807a02254c00ca53fa9000984acf80007e080051713912480b2080001f077220801443fec800060800fbb00370c803a08016f7002a4880060a0e54007e080032b011a9080560800fa100a7e48030,
  0x804a390162d0827c191fa80088112f3801ec0802f830021308026080078d08762c802aa43d10001e0bee1a700000480460800d2d111b588008080c0ef00174880460801517007fbc80127cc45800064c70c400740801edd004b14804015099c00420801d2300f2d080c6080051b00e1e4805408012730301a480204447b400fa43fa2801f408009770026808018080042700e1108192b1ea2c04c201eb08002226ca24002a080048b854d3080e691688c0094080279d0b5344801e08016d90070e08038080004908001070626910028040c20002a0801e0b01dcf480121587780018da32680030680f88001408004a304afb08004a129c800c80800dff002128801002ccb80050036f88007208014e3004afc815008003290069648030955fac0022081b4f10005d0800c08045ef02a49880060dc9ec0008afde24004cc8667c007884048c0018,
  0x8001671ad97480dc08002bd1aef74813e03b718028e08013f9356874808a080010d02d138817a080023901cd04800208017f503283080340f349800440801877094000803006d420001803c6b000d208000430608a4803008b20810000348046080259707eba080fc080015107b43880cc08029030061b0800207545400b2080059583794880021dbe74000c080127d0743bc8042080e4d300657880540f90e0004e080043f0f82dc80180800cf10e401c8090059c6c0090538e2c033686ffa8002e0e2be4020c0803e4102f50c809c0800493116584801e094340001c7e1458001a1a663c0024083d00100015480161a28600060101e200060036ea00018080753b000330806608029c3000bf4803270af80033638414c001208180a30007d08028080580d01da60803c080018d030c78800c57e1f0001408042dd000958800a76602c00a208001c17b909080e0,
  0x1154500526080015d08003ad03591d00480801d7100725480086866540012082a8000a60826cdd0000e480380511e4001608008830eb90880baa58ba4000c08019fd00a53c80440804937000c7480ba17a310015c029f480060080026910aa88801e05748400220800cbb7eb3e8802a08002cf11e5e4801a08002870075d0804674a93c009008002c5011bec800608001d308008ef007c3900c6987a14008c11fefc005e03ceb8036e08071c90039bc80b408072d7003c14802a053d2000d002f1c0000208023c904c5ac801008035ef07cd0480360d6b30000c0800557002a488012080bd9b000354800c0a6994700000c80380801ab1002a4480520299b8004208016c31b79748126080019904318881e008012470037988066093a34700000c81ca080fabd003d48800c0800fb5236e408012083070d0001848010181734003e080620900ed80802a08039a1023b94804e08027af001f9080360a5f44006c,
  0x80013308002a50417fd001a080b7d300040080280804bf7039c9080320800f4d0015ec800404ff5c00d46358c4002e25b0c0035c10ddf8000c6240700006081a95300034c806608021dd01c868803404eb7000660800905004f8c80240800071080025f24723d001407bafc009a0807721002c4082043088380414080268101a670800e10031c002a08000290d7d20801c08003f10669d8801e03fd74006e0808189008350802a0806b570189d48012132c58001e0826ccb00031c80600825e730001ac80a608000e920fdf08020db8a1000d00804111001d1080fc24631800500812bed000478804c0807dbd001b0080500800815c0f9a0803c9481e8001e5a8464001803c64c000a0808f2d005238801a07f0dc007e0a0088004e082ee25000634802a8f35580060080276d031678801212e8fc000ac0225000240847e810003d880180940ca5000018805c01a8600048,
  0x26430c0030080327b04f9d4826c08061ff00035c82140f645c00987bb50c01360800e214e8c40801a2016ec0016080614b010da080383e0d10007210000670ddb24800c0943fc00280882f3900006c8006080c15b004308802a0951ac900000c8012319f20000c0801e1700cca8800204aabc002ea49778004e0801ae300eebc80a40804627000754801206fc20004608001615916cc8096084de51000348808c3c0b9003040826b370004f8808a0800a8100362480e0098fa2d00001c80e22066100200040870004608024790525fc80064733b8000e24281c003ab8f6c8001408030a3000be082bc082f7df0000788026045044005a08000fb08001c10361e900060801091013cac8022083e6ab000048801e08013af007f7480060800301b0b3b080560805ae501ab9480c03560cc00880806155006e1c80d84d57dc009c0f4efc003608008279444c0805a12120c006c,
  0x80139d0050ac802408006d943e33c803208ae62b000020801c080d8250001988026080010d080017502c43500220808fd50107b880601eddb8002a08028ed00df4481020801d5d008e8080e450b4b800de08000c10d8e648030080009d146dcc8056023db000040800e2f010f98804a0807a590129648046080007f08003b3023a4900b6080102500c0d480ee08001b70c4380816e08014711b3984814c08003f50de83c816c0801525006084800602c628002c0661d0003008005cf04a5f08058052440004423c278009cc7a20000a808076df00cf508060080b309005b70823a08becc700004c81745c876c005a08004551201608004154638001203c14400480804c1b018144808a1566f0007e08013d500345c800c080123100e1b480260818f050005308022087916f00018c806c08001012d15cc803c0805e2b0003fc800201a2d8007049f0080104080022d080027704631100a80802db502362082ce237ef40026132668005e,
  0x800ae5064848801e532794000e03710000120800ceb040954804203f44800045e99500030080033d0eae70800201adac000608000bf04622080c405c7a800320dbe1402920800841033e1082d8080455300da2081a209bdb4010e0830d610006c0804205f934000e01d0e0001621366c00020801837003ef0801e10c54c000c08e5640004096f6c00202744bc003008095810005e4800c080641500085c80be080025f0ed4e08008034ed000720804f670160f480a007512c00266b67a00064086dfaf00007880504c5ec8000a0806ae1000fb4807a080035f42c55080660803a6300064c8010086664013a09b2a2f000010828e08c32ef00001c800607599802e2c75afc00700801a050025d4801a08000c1036010810e835f040048080144d001cb481d81ca8bc001a08065a5001180801805f6b0000ab1f54c0018,
  0x8030a3006c9c80367dc880017a40fac4004ec22e30007808000fb08001fd0ce10100b62f065c011a0cc7600088080089f00837080660515f400123f0720003601b30c005a67ecc000a808020fb02607082c60800b9383507c8040080068507eb7c801a80f4d0002a01ff2400ca2b015801520c120bb000004802e08002ef3d9968803e0800329006e3c80d60707a0002608296dd000314808208b8571000030808a4b33cc004802e764000808010c117f1ec801208064c90004e8809a080b4e3004194804208019ab0246c0802c08002bd01d00880288a85c8000604df7c0032da6ca80048049fe8003608008ad00866c801808008db00f96485ec080164f012ce4824e08043af008d58806c056c50001c080efb3000618802c24db200022246d44004a08001390450b880160b319c006c07c41c01565275f8004e0800cb5029db48012,
  0x80317300a670800a084fd63000054802608000ef34463080300803001003670801802d580001e106c0c000604a06800040800cf1507810801e2bbe040014080122301f45c801030e3f4004a184bc8004c86d480001808001d301c3b080de02b46400120800503325a1080840810d3f000138804ecde65400840988f7500000c80063f7b1800080800277091798809605daf4066007bf34004006d3740024080a4f3000f3c80324589900102080092b030b5c80a2047018010805c8880042080033d05c1d4803404d43c001e0800b3f0445b0803808040450060a080244be2d80012457dfc00160802e3900abd88050359c98000a07d6dc000619b5b8006c080136d004c50802a024234001208001b7019f38804a082b82f000374806a08001a500fab0801808008ad05a7e08030042900002a0801fbb008e74801266d0c8004e,
  0x3ec0c00120800edb01cc788028131988001208054e900153c80726b82f00038080017f00c02080d83642d00004347388006602196c003004448400b0713b84001008013191deb9c806c15d044000208099910006e0806c08028f701fc2880827caf3401e208000c1080010d075d01035a11971400b881617400560801b590188908018cdca00014208005290062c482cc0800869260f0c801603dcc8000809f038000c0f7010002a0c987d30000048018130a0c00100b838c00060802fdd00366080542bb828006e080048b1fa084804c08027350062ac807a01fab0001c08041ab041a788008127a0800100800d2b311d78804208149f30000b4800e08029690035f8804c160170004801c32000ce085501500003480ac0800db7096dd480960800517016080812e080aeb900a45481660802c570017e881d032558802ce0966dc500000c81d6,
  0x88816f00002c802e105a38015c080224f03f720808c086102d0000f88102080099b06197c8412195de00014685148001e080aa35003194801c080031d06f504805a2d519000ae080259706db9c80780809b6f000954800e08002417a15688040566bc8002608a63af00008c80525de3b8006e20bbdc001017aedc001403172400161cdce8005c037e50007e03cf44000408021d700234c803e09e179b000010801298a17c012a17ab8802240206b00024812408004c080202d006630803c029928034a8de75c03ac080008b04caac801209472800120d89fc0042080f403000ba080067e36b4004e07b768001e080a135003b34801408071e1008d4c8006031388004226cf3c001808001eb3659548024080e68d00035c803a09061db000018803c08214c900012080381d4550002408166690010b881ae08008bf02970c8020,
  0x1cb7c001e0aa908007ca7a9600020080184900ad2080180803ba7000a108064082401f00082880380801763001748804e0800a570212e4800408003f102b164807408012410017ec8106080008b04aa60806e080fb1b000ab4800461445400ce0654a00094080069d45e47883260800d0f0f973481d2080821f0018d8805a08016e500b5a4805408000bf0ac074807805d6540006081c2890002d08012080003d08006fb04479d00a402724400060229580040044f5800564b64840082080594b00cc788098081e67f000118825234d8f400b4222ca4007e95ddf00034a9d92800c0080010f1a0b98801202730c001e09039f100001880260802e2507ca9c802818faec00185d68ac00140808131003a04806428b1a4001202833800b03db548002208003e508005c9009f6d008a2de1f0018636504c00bc080042567d2b4800a2587c800180311b8001a,
  0x5a75780012942444000c08001cd01c80c8042080003b0902b8800c080076d00dbc0800c080274d02eb4880380800a6f02415880220801c45001d6480120800aab0128708030080240b00339080860961e4004208011e723f320800c080023b006a88803a020f1c018608018fd01d538808008000e534980880549ea9a000126858bc00760801543006570813208005d104809c800e14abf0001e5e781c000c06bc2400fc3e79dc00c008070190009a4806a0808ec700069080180800db7002c40836c13ce7800020219a4002ea13a4800060eb56c00267af890002e69465c005c12a444006609e59000ba2e1a2c0006028b1000061201c400a217410000be0800295049644843402c684007c181d04000608001c9011808805408004a3024990809802edc0001e0802267001d54800a0848425000270803608003b308003fb00cc6d0038,
  0x1260e0018a01a5d4000e02a110000a06aee4000c080115f01224c804226ac0000ae94a364001408e0f4004c08004d508005ab0031ed007a656ff0001c08007450353b8800e1385cc0006042d100012721cc4000ac37848003809bf3800a66e6f0400aa088b78300002881420800a975acb9486020427c001fe1f462c00a2024e8000063c6304000c08000ad03c88480120809a13000f98801e0895ce90000448004a3aed400020802b55000a9080300529d0000ac3b27400060808c7b0076b08024062ce8000608009070752c480180803ffd00ee44801e1a88f000060723e4001808033ad00d6bc80900ad2bc000ec1359800fc0801c1900cc408004084a6f30001f880c80af97802b81392e804320800137022dfc800a0800fb30138c0803c0813b1d000768807208337c00300803a31053f348036,
  0x2f890001609304bd00000c8030080df8500026480300806475004614804e0806f53000af8806601e99c009e1e0b2001500805117001640801c0800161019f9880069b3acc0036932a9000c0089f100008124e80022e08364270000648022080501d004260806c1b66a8000608010910590dc807a0802467000938801e0800c6d02c1dc805e080061f027210801a0800679038e3c8292037ab8010a0cd2d4018608003290667588004082c875000150802a0e17bc00140c9af40034081e77f0013d4805608005c90a010080340804c67002aa880a4a9c2d0006a0800823530e448002080247f0044688070025fc800420800e710096b480122a6150009808586730001408030080617901b6a0809a0800a9f03d74c80740800d1f00ad2480720829dd90004a081f60800b47087e7c8038080d1d7002e7c8030080009d080022303319d001614b9c8001e01cee40246080003b08003a1058b3102b20800b5101193480b6,
  0x801223023d7880300803f67002c888018031578005461bc30002a3000003d55b24802016ddf4000c0e221c004609af965000018810a03221c01f801db34021c0891b7f00003481ea11be1802180801bf71b528880220800b65003aa480bca381c4001e080dc9f003aa080100800eef009fc08072080034738ea7c80065da5f00084080006d3a84c880180800101220d2880c6180001797946480142577ec001208001e7051040808e0257dc0066080094f20e7b88018080004904e4388006081903d00009c801808062fb00eb4480c80808663004ae4802a088436b0000288370080166d1ba3c8800208015290393bc808a08271d90005f080480806be1001100801c08001a52fe158800c0a8990009c0800fad001fc88002080013704e55c8004080006708000c103068500240241bc002aa6599000783d03e0001e42aa1c0012039a8000081072d00108bf8d60025e0800133080034705bec501da,
  0x10f384000c0804115001b64805408001df011614800c080019111518480280800dc904581c80140b02fc01ae0800199148200800cdb493800300800c410e7b5880080801505001528803602f84c00161e95a000140800ab5003d48805e0802cdb000ef4803208fa957000038800408005d1ce78d0804e08000b57b2d0c80682c71c4002208009ef0133e08278080538700d1b0805a080013db2620482e8080355101210c825266ebd8001e080097701d3cc80041324a4001e08008e1002868800c08009554749f0802401b6480030064518001a57bdc40040080607301017c807a14e7e00022493a64000608003c70046508008080018526d280802e01b96c007ec58488009e01c9b4017e08044db002fd0806215283c004007b09c008407700400380800305333f74808e080253d003558817c13702000e4a35598008a48002c0010080328d00402c804e,
  0x80da0b0006fc805a08011810a1880804e71fe4400f208006d31f1e00800a0800cbb47efec803c06105c015c080684b00fbf4803e455a4000b208763550001a4820a777af80014080017b08001af01222100424affa400a015f354000e080224b002a40801e0430dc001e0809539007858803c3f59900028081000f00048080447aaa580234033eb0011201aed4003808000ef08001010475fd00040821fe9001044834808001c103936c800c080179b00119480200803c4f001f4c800c02216c003a076380000c0800565015fa88044307ae0002401d0f8004808014cb0aca08803644c2f4000a0800f4d0074e8804e0821d910010bc80204df26c00300d64540010080191b0019d4807401ff94002807d52c004423e18400061fcf6000540813ddd001d68804e0804ee90150a481e40801ff300084c809e2b26e800825c793c04e0bc50d400d4,
  0x8137e30002d4809a0bb2a80002080dc6f0012ac804e149dc8009a08eda7f00005480b6182a08007c0800e75004500803c12c6a8001a025ba4002e0801945026778800c3289e00008080650b007d508022080061109fdec8090080080f1d7a44804a08048a10101d880660679cc002e09597000860815fa100185c801e091b835000038827c02819002e208008831229cc81f8080258d000e2c8192082f69b000088801049f81800204269f8001c080601102a300801408026690011a8801c067aa000540803401026148804e080058f0085d480a2080047f08006790066d90006080042d068ea480420890e630000a880067527cc002042fa4c0034080481d02f4e48096064bd8005004c2b80270080029309a478805e080016f08001b100afbd00120800bf54aa49880309056e8001e0e6db4007a0486980004080298f071c708096080103f00f8c480542c9ea4002a08001390152e8802a,
  0xf3e4c004e15ba000024080102502b8a88042080067f0317c4801a08137cf0005008012078e54000a080fd9f00097880240842c77000180801808003fd03a1d08050080013d128e70828c60bc88000e1a5514005e080046908006cd0075c1002c4c04f800166e430c0158d518ec05b008018c7008fc480240201840002080008b02c4e080100800d4f468240801e08fcd8b000024800e50b9d800580801e4d001ba88002080020b071e64806008142870002cc800a0809f370004e0804a081f733000074801609f1e0013a4b347c0006080135d0042a080040815bbd000558800c05a7800030080023900b8e0805c660ff800b804cc08006818000171af588c0f0616c58003608011fb083d948214080079f00ed5480380800443007ae48016082d595000108807475fef00114325108001c071cd003f0080263500de30802ad0791c0042082be89000a688002080083f0056548054,
  0x50f45c002e08004b101ac88801208013ff00309c800c0832d0b0004d48074080da7d003a34800a080159705532080d40b4bf8013608034d30152dc83cc080018d060c54833c08042850037748002371de8002408046810037f0803c0800ddb0021e8801c0806253001500804a1f1e940048080b7ef00a09c8042080064d246968801608357d300068480421ba6c8003e50fb5400160801609000c00800823d890000a0eb44c003c0803d970004ec80360e5f08000e08001e701d17c8078080ce4d003adc8006864320006408006b93ee908812808000b513eea880960803f6500123481081380ec00d60801253013da080180800083080059501cb91006603acbc004a10b5f000f60b029c03463283080206635e34005a08001df00ad98801801ed28001e0819d1700151c8022083ac8100010880840800035080003b5362e1005ada91fc00023091a80088081268f002778807808fc72d0000188006,
  0x822ac30000d88086080265900167c800422adfc006c080bcd1000dd4809006594c001208004a9004ed880260b8844005202f7480066080007108000fb048f9d0362088193500002880cc080acab0065508046310794000ea6a738008201fd94008404a40c0032080004f0e41d8801c1cab800006083cc1d00042c805010fc1c005e3544f8016e08000b32c913c8056080015b02a2b0801e0800167082fb4802a477e000042080438d003d24802a91d728007608047fb00081c81bc080e8a50001ec8066080085901e918803818f0880012c822040064059784019e080850900042083ae08005519f5e448024029e1400320802eb70164188004c6489000380803ebf000e60801e1365dc003a0ee1d000140800239019108806079b1a800100f7e18002c048a70003602e1d400520279c000720800ab522d70c80326d77080162,
  0x809b6f00b840813e08039950078dc803aa5fbd000fe084a0c02400255c400160801fff002aa880fe19e044004008008e9011c34802408014a1004c5c8038080143b002a9480520aba50002615412c0054081a02f00066480d6080fe270005d08050095aa0f0000108004102bb800440800e2101fb80805a0348dc000c08efe4b00002c8010080dde900779480240800ed53d956c80bc02c29c00b208005cb04641082e470e428003a08001b7045444804221ef10017a5e650c0032922538000c1d80c0007e85e0bc024408010030102fc81923a5eb800fc0d2ea0001a1dd36400182543cc003a11470800a824c138000808000f108001331982390006c7092400780801bbf13178c804008f454003225706800d821ee7801980455c8014a0deca40132080570500a750801014667000120ede1c002a,
  0x806aa301d478800edde40c008e080099b0054f0803c0803ee1028548800e035ddc00107550dc001e08084e3009300805404c3f80180080085106b20880b601a70400fa054108002c08856f300002080520871e0900003c801e082736d0003c080780800b9b30fcf08026136b5c00180800481144f148006080032b017dc8805208000d3023dfc8032639d40000c10fcb800287cfa28006c080002b080015b116701022408000c508001df021e99034805cd9800041f7be00078081a30f0015f0808c486ba800160807a1500072c806c0800c5f01245c8030263ff4003008a4ec00020800e75016d50801e0800175080051700e09d000c8361940058080044f3e4504802a0803c8505c20881860803b5300d2e481f408007cf055fc480168f5218000843e538003c66b770003a11844c00260de9500048258a000040080195b009180815c080006b08003ad06283900fc8d16500008,
  0x253330006008029ab037330801e0800d2d017d4c80300ed49c00120801a2d16be3080120bc68400160800043080010f3e99a10020407f20005208006a30673bc803c0fe43c0006080002b080068509ea49002008081af00071880240802861062c30806635528c0570914e9c00de715a18001009f85800140fc940009a0807e010003e48044080206501783c803a1e7350000208039910067cc8052d859e8000e0801499000b24802e08009ad00e4908026080290300949c803c02f6e4001039fec4003e01ad100058060a200048080068302ad50802a0822a05000b9480260800f5902107080660810aff00025c809408f2b9700003c80669318f0008a079f2c0230080a5e900080c805a04d008008e0800cf1269eec805a080043fc1ec48806e09098c012c08a81b1000034802a0ebf10004208018a7267cbc848a080ede5004db880200804a45006818805808001c9034f688060,
  0x3964e0002608032cb013ccc80160569b8002639928400280801993000f3c803208096e500089880540800829012680806a01a61c00367d904000500800685294920800a0853ae90001ec80860802abb029f808070094f20002c04ca08045601ee3c0240cd571c0186080d9250043308004084a7eb0000a880600800223009d08802a082e219000894800c060c9c004e084aa550002408132046a34007413ab0c000a01d9a00038055870005202f844001408779c005a1041b000280800a670166e0803008001b70558c080120c7944001a05312800a618216c00b608024f5000fd081a2080048b4ca0f480180800bc30b6a54800e08000b3045fe08022080251900be74800808191dd00161c806428079400480beddc03de08011d1000d08801e0807e3500048c808c4680ec002e297648018670eb7c001a08005cf5c1fc880cc,
  0x23490c00c60800b23508cf881c808004fd126168803240e07c001e0815d2b0017f8801c0520b0000808026c901ff40803c080022d762e38802a0806629021f7c805818bdfc0014082dabb00035c802a095b48002408009c7033500801e06277c002408002c5066ff4862208005998f5cf880a80875c5900004880421bc2940014083413b00004c80100cd674006c080279b00117c807e08005a772d818802c08019c7007e10805208004450081e4800e3041f0002a0804e2b00033480120803847008948800625a99c0112080392f000648810408005b305c18080340800f6b118ed880321b57ec00180890be900001c8058080028d050e5c8098081f5cd00099480967875e800cc08008e90057e08022c49fd4008408004190996e4817c0d922c023e0d152000fc08003a9054768802a0800ab5039a2c809843d8b4015a08029e3034e90812c080004708000b50f72d900a2080082332cb44802608000d3012d188034,
  0x188b58015408004cf12432081f8065f7000020800dfd001034805e082357b000090808608005d55b22ec800c054ae40024080048102fd6480460801c2b00340883a4b80550004e02e504000c03580c0012a7ad7800820cc7a400ae08042890009788006088194000c08483e50002dc800c084acc900024c805a0800fe90037388102081fcc0002080178d02488080a6cc144c005c266f2c006008f25400d8081c6870007848094080570b001d7c81a0087e44000c0800d870d42c48040091e79f000024801a0800065080030104daf9001e035d2c001801aabc008806bcc4005a0e2d8802c40802ecd00c420844c08001850150f880040800623006a80800608007e1015474801e0801a7d0012a8803e083eeaf00017c804852ad940078080177b000ff4801c72f90c003614db28006e080bff300014c802e080637d0005a0805c4ee48800304dc7680082,
  0x1c6900022080215904c13480c0080109300405c80b008206030001cc84c6080033508004430191a1002a0804445000d74805a0805cc30236e880140d40f000040804d330189d8800c08098dd007cb080620c6a54002e08006c5371fd0800607b78c0072080037100b640808c0876c9f0000b8804008026f50005b8810e1db8240002080486b00c238811208067ab01c6d48060060cfc0044080061f0c323c808e3fde0000140802af10149d8808202c9ac000e0803d73045d288006311a6400120350d800ba080e63f00040c801e1f46c8002e08140110013ec858e53f82000bc04b4d8005a2d1c0c001c08002d714628c800e03fda0001c98dbb8001e0801867006aa4801e08036bb000a50802c0800de7002ba88036021b3c00960568c0002a080625100e81c80121e99b80048080066508b49880280827f1d0002588012080385701425c80fc080112d03447c80260889ca7000080821c,
  0x8f8c4d0000288034d92f30004e08007271e899480440643b4006a3410b80026080007108001cf021b85001608001bb5c5020800652821c0018dacd5400aa02ca700042082f48f0000648030080661d011f9c8024186e440022080d60002c0800c610027f880245d970000b8030a5000c6cd431c0080050e9400543c3a4c0088080006704758c815608030a902bb60824808052a500355082e00748b0004e0800a6307d304805a0800c831e5d00800e6be24c00c60800c6d006838804e0800c41006b2c80220820ed3000f488084080049d056fd080801466f0003ccad2280010080139d002688803201fd8c000408034f100543c80260218e000280d46700068080314b0092008006080035900786482820801ce10b4470801008755150001b0808690ddcc00101d65bc000e0b5a5f30000088030080004908003f503f459000a0800ce31014548048080654d00a914801a,
  0x4616c00460811129000738804208039ef000bdc801e08033d30013f8803c08000df09e1f080320802cdb00ec3c802e0af230003c080160900232880780800443010ab8801e0800577005a3c80021000eb7001ad880a612f744001e0800af10098a0805c02e978002a04075c00b208367eb0000f08032080028d007364807c08049df004a0480a80800bc3011e44800c02147400681d34bc0078080b0870001c481c801be8c005e080067f002ca0800c08c2f8025a581c2400587a4b94004e08001610204d880060980f400120824b81000318808c0800e4b00278080764fe00c00680c864d9000004832e12a8480050080151101b89880166517ec000804aad4006a746d4800aa08000c5029954802e0804ce7023028800245de64007008055390007ec806008001fd02268c800208ea60004c32c5c8005c08089cf0014f0821ca3595803e2427e2400ce,
  0x62e040028081a1970000fc802cd832e400640805f0900045c8038132bb4002208008db07fd40805a4d901c00740800b47024e24804c080028164c83c803c3882cc004406d84c005402e03400e4080049d0054ec8046082012b000e108072080017b08001e70fbb8d00b0028fb402440813edd00047484c8080019902ef4480080805cf9013e7480a208108430000e08064080a3f10063a8801a0800061035e6c800c0807ef70034c480526bf1180030081c1b30002b88038080dd39006cc880460802851001ca48036080274d05aba080801ba4e0006c0ac1080022764004004408065530009c48034081ee95000354801a08048130040a080c0089ba310000a080160800a7b91287c8002b92310000a08039e50067bc80081edd8c01d408110bd00026c804e0800dfd443cf881144e2fe0003a080351700c3cc803001caac0020083284b00016c81e06d3bf4024c0ba43c013e01fd7800d2,
  0x403f0001c0802b4b03478880c208000e308000ef0425ed00121f24f000240801b6b00a958800c0702100004093348002c080327b0062908018080715f0081e080783975500016080009701cefc80aa03e7d004c00801613086f10802608048b9000ea480227c64a0000c080048bcad1d880441aa800003008001f3078be0807c080685900085883140c4780006c06a65800180835087000458801c08005030e6c40800206b0b400180803e0f00737c803c03e6ec0018080824f001abc800a38c6d000920806da500083c80220800f43001b1880261aacd4001c08000fb08001cd0409ed00420706e000120807dad00c3e480420802ae3067248802402b5f00194c6a0d802b6028ac4037a086698004808004a90323c88040052e480068047e480042080f7b10005ec80d6080080f19bbb88006080146f008bd4801e08253390003f08006039eac0032031ee0001e,
  0x176bd4003815b49400ee080b11d005160801e0d9cd4002a039150002408163c7001608800808208790001a880480918e800dc02c790055834be40000e08001eb0084148030be8e6c0040089aceb00006c800608001cd110aa880ae05b4ac0038080099b0d8acc80040800a9701a4fc8018af899c002008027e300bb94801e080064994496880720801e8900cc8c808a0d0c40011a08020ef020b0481960805fd5002b2080bc0801241026438802a0800065181514801606e59800620a256c006c16f34c0046080006d080008b646d41002a0805ddd00dd7c8002323d5800165cfab4001e0814e1b000d80803008149c50004208026080279503307c83a608000a708001670922c901800803071005da8821601b834000201bbc800c4244d70003e8be0c4004c08002094f230c80c0022c2c00c6080042d00c450807a0800ffd0419ec80043353dc004201b5d00020,
  0x8013f900dcb0800e77fa3400ba080051b210d60861c082b0490001c8809e0801ac902f0bc80a23ffc38003401e60000380800b03003c5080460203640032026660001c08005770abd98809c08002a5094770804a98fe9c00707e7f5c0090080017f04aea480300800869029cf4803e0801d87001240803687525400400837da500006c800816060c001c0800b5d003dbc80562c94a000280bbd700078083b4ef000060801a04edf4002a08008bd0037b8801c17eda00002080360500046c801208016330015b8818a2cb2cc0104033b1400060c2ab0044a0e335c0180080597b0068a4812c042f14000a204930003e0807e7d015454806a08007c900ce40805a5afb7c002a2419080024792d50001ea8c7d4004803f9e4006e08001c100b6a880180800dab02e598805808021850087d8802008072f50010a8802201d604003c,
  0x2a2574000208f1ae1000038801c08051f7001a4080262abd74002a08002590195a08004080e629000888806c0800409334ec0801e090b58700002480d201c1a00012080295d04c4dc804808002ab07fe6c801e08000df224490807e0819093000e64801a03e54000c60b9157700000480121b5cb000220809b7700d7ac8056066760028c08f4361000018802057d7780046b31a2c00426e8f980012081d4cb0001d480c0080018509ba3c808a4bfc0000180800eb90149d0809e0802e0d0188bc82dc01a534004c076e9c007e102888001405e160001008011ef255300800c0a82b8001e14f724003c08054110140c4808a0802a13015ea08242045be4007e0edca00094080008b21e448806e560cec004656c910004808000437be8808006080043f735b04807a08031ff01028080dc493d2800e6c5dd3c001c080032900b9dc80440827c0d000be48046,
  0x7cf02c000608018c70083b880320800035080033721325d007808000c7080010105178500640780b400080800139044bfc80360803c29001bb0800c024e98000608097d3002ddc800a0801247000e88800e45af04003c080ba79000a4c80cc0c2f7db00000481360829e75000240800e08451930000ec801c08009c707407c800c08107770002ac804250bfb001080b5bc000501acce001060811ef3003fe4802469495c03f0080010f107a24814c084f60d00008c8054080013d019a0c800a5867e80104147eb0003608011ab0192a480402d504c00380808f99000e6c801606d5d8000883f9080126023b4c005a5d5ba8000c08001f700a8a080901cc040002209b694001e08028bd00f6c0802a080074f0c1d1c804408349400fc39796c00b8080016718db5482ae0312a0044a16027c001208000df0157e8800408001cf0152a0801a12742400700800935003f3c80a8,
  0x802a4f00a65c80680806c050005e480ea1d7058000c1e3380000a08027b305013c804208008cb029b08801403d0400076b5ae5c00065d4248002408022910007808084080020b98245882880800043080028d08a6d9032008014bd001ce880120e35ac002a0806f79008ed0809a21fa74004ac6cd8801060808461000a8c800e0800af301c6c08280080355100aa40809008007090028e08006056b2c000808043a500d12c80061f3738002e0801c091ebb8c8086080019900ad5080340801639013308805c070310004208073f30149d4800461875c0002170320000a77565c005a08000c77afb6880060800d2b00279c803e803e10002ec6120c0074080136d31233480f00803ad5002564818c87d30404b4081ccd500033c80361a5500004acb687c000a631c9800bc08197830000a08004ac3a88009e100002b5060d4800c33676400100802c23011f1c8018,
  0x4aa20400b4088fa401680608c401881911a4008a257f6000649c05b800a82fc6e800a408034c901a9c082a408001990d3d588020c52a38001c080291105fb8080380805f7b00049080123bbffc015a0801db70baaf8802c08288d3000260801e080042d05157480ac02b38c0032080070908ebc8800609725c00cc080103d00943c801208001df1889208052b9d72c00124b4fc8000c08299350002408018b58d50001ed3cc5c00ea11d3000006080018500a674802a08003590045608002082c6fb0000ec804c0871d05000024800e41dcf800300800b3f253028802a0bc74c056a0894f4b00002082a408350990005888008085e4f900026880a808195ef000118802803e05800680802d61006e38803a7ab6d400204d9a1400120805747000c40802801c530001e080130d00a4648012080315d03db3080304bce700090096090002a,
  0x96c3800040553500006261dec002a080040902eef0802a080387d028e6c800608002a5186ab0800c154b1800200864a1b000218800c08027c5070ba08010c59b80004a089befd00002c8058080ca3700039c801e05310000c008006792d048080067426ec00184de9bc0092080059500a82080a222ee2c000c28dc24009c080004908000e51126dd0208a79964001e08001e70e7cc08054080082106868880540800e2f0134d08006081e535000084805a01ec90000e13daf4003408077ef01296c802c080332b00d6b4805a229960049c0803d0d05c4d88054080317f0054c080d8182df00024080033b010248804a08025730de4c4806048f97c014a031420001802f090001e0e7f94000a08002f90a0f20800608002a505ee84802618c4a8002a56e7bc004e07191800042e1610004208012b50213b4803883023c00067b1f10000a,
  0x347934002a080ab73000cc0801ea7f28c000c8754540030080266f001b0c80428a4c08001a0d9c84001209203000f031f130013c01fb780054080021d18efd08008897a60000c0809aff0012f880883c8d4800d20f33e4001407692400160800223203280804408000bf080011b02f6f900281282f8025409940001a208013eb0058bc81a6080139f0019708042080008b3792f4805808000a314808c80541caeec003201ccd00028080655702406080120800971004d1c80262076d0009602edcc0024080006d2418c480640333840050080576100131c804e0fa3d8006a080048b003774802a2ac8d000d408023dd08c3a88106075c84003801d63c0012060188007c0848f590003f0809809afc3300002081b485d3880012080245f09d644805408aac2d00009c8026080021d033220805808001a3019a7080682f93e005c4,
  0x244ce400286e607c008c05558c005e08012230635a0801e080055d1c5a448006082a6ef000168801408316fd000410804002db7000a40801ab9002b1881729510e40254050eac031201b3c8003a080003d139cec801a9c62f000280800b11005e808038a64690002802cc40003e0800eb90012148034080144d162d8c80180ab3cc00740808159001ef4802e0815bff00016880360801b9d01f5e480aa0a72e800460809f7d0008648006019f5001100801b2f02c3f0801208432d7000064802808000fb01a3c48008080385f003cd4801008029ab05520c80120802db500e3e880060853e270001bc802a5af8e8006808024df00342881c808006f7c6a0e880be46134c00a409c23c018008005d10e395c84f608009d96ef1488002080138b016d3c802a0805ddd0011208010080078d942cc0807e0339540008b3c83c0006080017b0783f8807cc97fb0003208002ef08d01c801c,
  0x4d3c1000021f311400220444d800680800b150016b88042422b8402985eddfc015008001cd080047f01619500440836863000554801610d070008c029398006cae05e000767a4dec01b2025f70034c08b878000c7888e0001408001c13dd1c880368f67c4001e6e6930003c4d84680004a413f000180800017151fe080087ab9d0001e036754003401eaa4001e0800133011bb08042648d140038080486d01a8b481540803e77002b14806208004090043108348080004f080009d1be8010046956184005002d3bc003008267c000473e2340012080095f001c38804408001df00e240801208005a700601485aa080094f2c0958800607002c00541231a4000e0b43435000008801e09091b900002c8030081cebf00017c8004081120d000a2c80180800241a7f1cc803201bec0009a6150b4002a08034f103ca38801a,
  0x8006df036bac80260800355008318803c08020ff025a30818408004450b56388068250d18003a080071300756c800c080b32d0001748024074ae40006080b8130003a8807e023ba400500800f4f0054c4803a09f03af0000188042080d5670001748012081188d00486080120800fef1e945c8168080132d089634815e0800d87302a50807008008510638708002022124001c0801565248b44808c0804f7b001984800c959bdc004e443618000a080492b000414802003173c05c80887c4700002480f6077268000208028030011cc802808a9cc007e0d0518001a21e9e4001c0800cf702eadc8038030064002a080020b03b49880a2080116f00f094802e18772800969542ac0018080285b0044648038080f58300022480c408001f3008ea4800e375ea800460812479001aac80b008025bd075734805e05fac000240788b800180800b6f5e58b8803e080c8b700193c803c080006d08005510653ed00b2,
  0x80130724a7848078063434008e07c098003004dc88005c07d710002e0804223003cfc830e080160f1b2038802207179c001a021d4000a0080157f000f008068081048d000170800a080031301a3dc800608000c1060db08002078b9c0066080452b0011c0802e080005908000a37e8d6d0054080048111b8fc801e080007108000bf59520100180430b0003c080017f08001d3019a8900241eab30002c10a8b800240800be9052cf0800a08052bb00093c80260988267000010801e081ab3300086c80280819f7b00011480980d4c0c00f42a261c004a4c23f800ba14c084059a080214900d0d080121e922c0034080149f0424a4801e1afe08009808069430073a88004080033d1d4b7080360807577008db48038a19fe40022080010700dcb08024665d48000c0aa1900048080110b005ca0801e080625301848c800c5ecc2c00781c88f4003645bd9000a40f18b8000a,
  0x2b0d4004a08046d300d61882a4080016f00aaa08084035c8804c208b293700003c81f8080259d001e24800e14d87800060805a110011cc802455747c00306423f40004080a76f0001ec80660699c0000809599000a8320e6000180844d1f000130806a08967870000b4804e08013eb00b4c080140e658800540803b210006b0802a36882400060800a130214308048080008b158e00801008002510e62e08060080009508001d301aca100565c5d3c00e41b01f40070339d5c009810db2400a60800f6705397080380804e2b00062082bc4166e8017608034a507c26482f4151eac0004080031d00e6ac805a458838002a080069d01002c80660800bc3093438803e0ad66c00180a348400702efa040012080298702c6e88018250ea8004809556800183d63f800180800655051b28804208000c77c553480b66eae3800a80800b233193e8802a,
  0x800e9b00177c801e124230000603da7c0030080d46300402c80423f90c0003257233c0012028148003caf3640006408005fb119b98824208001b708004eb012fad000a080010d08003fd0100e100442966a8009c4d8ca000d6584604000e96bc6800460800a211dcdcc800808000b308000c7c2e0ad002809ee4400660463e0005008004bd9e61808052100002b2f74bc80300bc79c04d4024b4c003e08003e5c8c0f8800c0d8340004e09f98dd000014800c1b9e74006c08005c9322c4c800c080226300155c803c087f2ef00001c80600807d75001c04816008000f105d9e4803c0416040026165b600036632d44001e081be1500018880521593e40030082cd1d00071480500800d3f19f3c4802a08063770016c08022080052f004f4481048cdb1400a00476c400660800223c89718802c08004e102a3d080100800c5b074130801416e8d800220800aab00312c8024,
  0x4a99c0036dd97880054a66a20001e15311c00120c3dc00034080038f22ae68801e080003d09498c8026081ba09001bd080220807d450017c48014080193314721480be581a1800cc0800347006ff08240253cb00134086083900003881b4080416504ef00800c080008308001910a4449000201efa4001e44aec8008416ee2000e408009d95c53b8801c08002950cde608110165b8000060a27cc006615e16800720c696d5000004806408023e3005274800e08a1681000020805e6e14a400020800b510031a0809c0351380046100af4006c08031210009b4805c08208c70001cc80cc08055f3005be48064080007f060564804a366688001008004691047488024080033b080060d004651005a05076c01b8d641740166080011b08001e702a481003214c78c004c08000ad01500c80fe02499804440f73000106254ea400140a27ac006608000ad187000800a,
  0xbd4b9c0012080032b4a3298802c100010114a16080a003d3e0007a080025108004690162050190080002b0af47c859a059148001a1073e4004201f72000701e0600001a422bdc002e1f623000261105ac003c06022c003c080e68f000f7c802808014e71fe87c81aa020b50000608175e100045c803608003fd027018801a0802f75022684801cb0eee400982a25e40006188e90003c082db570006b8805e2d40bc00500550e4007c0a35f1f00000c80020816ee3001d6080a0080188f010fe0808c080a32100c1e8803a080011b04836c80320ea25000d6080258d00d89c8042080645d01a9408038938e3000d808000c5080020b0128e100c017a3a007aa027e9c00280938f400120566e8001201ea1400303c1fec0078081169f00186c801e0800edb00d3c8801e0896c400b6139e800034080d7110002e880f01b88f80002,
  0x8009232273ec803608028210c9f708042080df01002b348046429960001e08017b918af7480f80bd0d57000004801e080509f0002d88072080319f00f7b481840800e2f13598481c40800d693e82a4826261b540002a0801d7b000954817002c3fc00e2bb90c80048704fb8003ec6bb6c00460802bf90032708006083f46900006c8264bcdfcc00300a0e38100000c803208009fd133e98804844dbf8001808024670059f880180804969000c88800a08002a561683c81bc83edf4006208002231af6088030080179b000d1880fa08003d70186548050080044907a80c8024080610f00a6dc82109ca8f4011a08098fb00a01881d4080095500c82080061067bc003408004bd01b8dc80020802beb04d57880060800d0f6ea3948016a4169000020800b89002ec4803a191ec8001e08001375d78fc801201eee800200801675017db880d61233fc004208f5980134082fc930001c080420d394c0010,
  0x20c4c00180801b55000e7c800608018f50318a88026080009d11a3c4801008003013bd6cc801817c8bc003e01d3300064080b4e3000258800c0805539004a7080b606cd34000a02c8b00012020244004208000c108000d3088de9001e08018d1004c44801a08027c1074e88803008003290051f8804681f9e400303709ec001408068870210ac803a5e84b0002a1ce51c002011c57c013c315ef4002408089090002ac811c0d21c400600800be104601c8054308f3c002a0800d81002cd8815408056390005a081b0080003b54180080201fdb40006a0d1e5c01fe1666b002c41f74d8007408014d50513808010080015d01ad60800c062298003208032cf003d64802e18af98003208082bd0069a4802418c5ec0010080008b21008480b608a350002e089431500006c80b017f044001e080013d0144988006560c5c00520800115080060d00d6c90026,
  0x4252d400125316900042083733700039c801808920b10000e4802c6b9c74000c08051a100120482520803ad5016c788168080a6030003c8811a08000970457cc804608031b1053778802a028a0400020800029d1000080283ba1b00030080003b0800269042a51008404948800080915b80034080028d0afdd0802408d0a9b00007880141cf2a000160861caf0000cc808c01ed6c000a0221e8008a08001af00ec04802608033670228c8803402a6c00084630af80020049508002803b028006008020b9000d9880b4b72280004a080538300155c804c080035f1382c4802a2bb30000d40805c890090e880a8999688006608012b9003f9480582f4294003c065ed4043a0803cf700142083ba04762c00d208022030b823880340758a0000e249934001c086e32100018c801a0ced2800220810c1f000a5c801e08001b719b078806c10eb40001e,
  0x800a6f063388800a01b75c0054158f64000e0800071027fa080461dc8a4001a08016f900116080480807d8d008110800a01fa7c00021cae88002808009fd00dd58804201cddc009008010f14efec480b607e45803dc15d0e002d808004a9006d108220143970004208000b51f58c48036080018d0f63c080240805747002b98805a080109d1caebc8020649bf4003a3b61900054081f3eb000fa8802c09f0d4500001080182f3ba0008e1d15340018085345f0002048014081834d000164807817705c0024085a72d0002548060405164004808002c5008c6c801c37718400080802cef03124c80700800269093594801eabcc0000da02257c007808135c004207c97800043502b0000c0800e1d043c38806c1888e00032acd65c0514080127900eafc800e0816abd0008a88048080189b02310880240db920000a080083f0021fc803c,
  0x1116640028096ccaf00000c800203502000b40800d3d105ce8801e0803f41001d74805208002590800397027ac900320807a5f0026a480120838d73000230800ab28f54002a08ac499000018802008068d70002d880040800dc7042d2080020800b1b006f2c80180a3294013c10c0d4003208018a712fc50833c08345770005688022080048b01242c80141f95ec00101e0534000608001cf0a5c0080d808007551f23908168080033d010680819429046801fc7ff7a00066080005308000b5064b2500080cd93c002e08001d308004c100a7e90038b3c5a8003a5be90c0026080059501b148800a0803e6300a6a4805a082ac6b0002d0801804050000141a49f8006008011150163288064088c4c10000f08044982148001e0583e40042080074505891881320800ac1001acc864208003cb0108a08274080010f2140f88014082e6250000508040083f68500009080182fd060000c081fcd500016880366df98c0032,
  0x89ed55000024805c080477d00b98c82ca0800b9308cd88807212f82400220800089021d208008080015108001af01a1d1002207c6a4009208000430b7278801c08372dd000090800e0802bbd00856c80100689c40018b347ec00920801b2302f6e08016160f4400840256bc0024122f94002a085b79b0002d0803e01cd14000c032c54007e0800277a44d40802a175cf4002e080480b005070801a0802d3b008ecc803c54b51c042458ea1403ec2ea7740136080019900cd68803e03af84003c028604001c08000a701c8e4804a0811f890045c8801002f71800420801aff001efc8030080079d03b78480260269f8000c01c4b000120805cc9000974800a08013f305f208803009d3731000018803608011831442dc806608016e114d7e0801412ccc8001e32483c001e2206400040081f7e1000240816208006830cce4c8308080060700596c811e02f3d002de,
  0x43ed0001c04fb78000208005d5007004802401f06c00524a3e68002604af3c005e08023e3009ea080b6080830b007414803c0803b7b006d048022080222b001818801414b3d00042a5499400100f27240026127ae000040805441006ac8802a01dd3c00320800755006b20806a08a1d3700003c800e045ef0007808000a30b564080a007368000c61e1adc02dc3d59e400060800167117e70869808007c325c00080420804273001fc480b277f7a8000808008bf0040d88012063ddc0004082265b000edc8008080612d000d8480040814783000954801e029da8004e08038570228548014080457d02ff9c801e034cb8006608037a300106c803c3c0cc4001008001f7169a0480180484bc000835f864002408005d10091cc805a34595800a004ced8000608007b507190480c21636280036080094316639484c602e0200126,
  0x8017cb0081b4802608ad81b000070802a0804c670057d480542e5c2c002808062dd00315c803608006f7010308808c0817d730007a0806c12027800580800eb9017b0881ee080028101348c81cc0388d4001a0a0fd1d0000108006030f1c009406e4cc041cafa48c004e08096650001a8804c08009a3005a30800202eedc00f008000b308000c51d6bcd0004080130d36ef64803832acbc000a08002e30bb620801e19d304006c08b12e900005480180801d09001adc801203e23800127bfc9c000208021c107aad0806c5066c8008e08739610000b4800c0800ed100291c801218ff60000ec976dc000a21f8d0001a125a34014804658400b402838c0108080085f244614805608031670085b8804642143404ce08007cd0049e0804203f1d4004e0b55000290080316d00a520800608003df009d24801008001c106642c802008003a100dcac808e0561180044,
  0x82247b00033883660828a3900009482b05251d400f0081173100092480267dd170001e462194001036d71c007e41cc88001262f94c00060808047000af880140871ab30000208024080132712ecd880165ada04002a0803daf035bf8806008017ff000ca880442bc030006608048e50009ec800a0800125012cf0802c0803fad04ea888064080006d8182508086080086900223c8084ba56e40046183030003c0801c8100124880301bdf3800180800e3b00a6c8807edabbe40002081e0070001188034080001308000c5561001006c0a00c8003e01e7f4005808069c100029480c6080008304bed0807e07769401a002bb7400220802501002790868604a24c00c6080088302f488807e08012b300ea8c801e08317750000e0801808000fb08001f307a0b10034033348000611b14c002c05d0ec004c0804e1d000924805a080610f009c18809008001e71e01c88012080063d004674800c,
  0x8003cb30489080207aa790000a1db374003c2a7c44001204dca00038080254306a850800a8fe374007a082410f000898803a03255c00020cc470007cadd558000e6b061400480800ed163d774803038f77c004c037f2c000608001df014a78802608099cb0002d48130082398f0009fc803c04469400120803229035ac0800e26d0c408ac0821965000124803606ac60004008086b3002e20803e0cb7d4000449e654005a0812d0d0019f8801e685b9c000611c9a00018080010f025830802c0800df3008c988042081f271000134800a6da1c0003e02469400160800425004a58803c08000c11792e08084080004908000712731090044029150001cd4abe80068042ea8002e60a2fc002080272c006408009354caa0c801208001b7cbfe80800803e630004208066f50095148006080010702bca080760bc3c40266,
  0x8000ad080010102112d004208006fb2c5ec0800c231ca8000c082188f000ab08056080006708004430a1285003a08446b300051080b6b1475c0016080ee81001668803e165a0c006c0c3cf2500000484ce3bde7801e6733b0400400800049314f4c804808004c700a05c806004185c000e08001a504d4d0804251110c0016080115f0baa80802614d494000405cdfc00180800089134d3c8020021e6c011a3cb0d800160b7c54004208312ad00025880141aa3b000167fd274003c08023c9054a2c802a08023f91111f8801a0802ea500e204801608000c5015fa88012471e7c0018080538f008ae4809e40c318006604ec1c021a033228002608006bb420284837274bd48006c48f440005408004cd02da8882c4080277f0010f080b20ffb7c005008cb5cd000014808a080a7930049a88010080163900b3b88078080371b0028988024c3e6a00014083bd2f0002088034,
  0x1b06a8000808c3f800480800443554408803c076af00040080842500051082a208005d18e889c80820498d80030080005902e158808611c9b4000408009070094a4800e080017f08002dd0225b9002a095e0b100001c805403a514002e01b7200042080013700bff4801e12dc20004a089fc67000034807808018ad000b0c81e092b4b402d60821d91001450816808020fb0b5ae080480802011156b30800a080def50001d48012080145913f4e8802608017d51103cc808e2feef0004e0915e4000c0802eeb0006548018080009d08000d349dd85003008085e100197480300a2f6c00021b42580142479b5c001e0800a75ab4e1880260800f290b74648058089439700003c8066080092f001b00810a08182b10008ec82b2500218007e08032d103aa44804c08012b300137480a40bc8e87000004805a08009f700698881fe089dceb00003480121c8bc800100802abb005e9880720812d510004148006080cbb90046f88042,
  0x800a8501030c80188f83e400280800cf700fabc805008007270107ec81fe08025f9000d2881720802d3b003954802008001916c1934801e0487d800160801f0d0013d48002b88748003a0812eef00066c801e080142f000b88800215fbd40006384988007208002930067cc81000369fc00c008041bf02d2dc80262592e8003490cb7001162b190c029e088019d000078802c1f7230001008000b564f23080e40801307114f48808c08011690109d0802a12cf8c0012033c6800ea08272e100019c82f808000b308002390c057d003c01c22400f00801517000aa4808a27346800500803d91002cd8803a0800ffd02da2c800e01b1b8001c080056500816080320801181041f8c801e0bdec000a2080624b003ac480e8080112d1d961c83660800a39037fe0801aa1fbe40046469920003e5f771c002e0800265080029501e6d9004804c608001e0b564400c20a1ccb30000088028,
  0x80085d001aa8801870f4d800784de8e802882cbd4801620800aab04af14813207b25000040801aad0013f880441469800028078e700038080023b015ec08004649e18002675736c00f40802e7900180c80080800c5f01d6bc801c080007f08000ad6f5f05004826e2fc0020053bac0036259f000136a27f4400ea08010853bdcc08372080346900ba0c846e080017f023700802c0800bb7003b08800a082fa3b00006c80300737940008081d30500092c801e08033c1065288800416176000021120dc0022ca6038005c080064708d0e0802864b2700008080ff71000580801e08007f709dffc802e080011b0ddfe88038080aa590001b880300e3408002a08002f922dd648016c2e998002a08009d904b0e480260496e800a80801c0900fa78808208024dd03357c81205158d4043e04f18800ba08697ab0000b480860ad5adf00000880240b22a00036,
  0x80689f000284812a08001cd022920809604223402de08328800420888b97000064801611bf6800304b58980008080059544d188805a48e83400660800d2b2ebb98801c08000292e7460803c08b0551000018800604ba2c003604dd9000b6080736100238c805a0800617003c508310080188500b9d0804a01cc0c0018080470500e35c801c080115f0dc3d4821208002a5005870812646762c009c08002ef00f0648016080972b00666080060d1604007408028bb00ae44801004572c00b608008ad00d220801208005ad0035d4805e18fcc000120804859002934802a0801d0900628880240ee2000014a9d0a800360800e5d596c848004080186700d5cc8036080019903d5a8802a08031b1014ae4804a1ff7500016080067f01c32c80800338b4000408003fb00606c8042080f02f001398811a08370c022806a794004e08000890a1fb8812c0801dc50225608030080021d11d480808c,
  0x738c9801200803b8100165880b41000035336cb08106a6cb840182072c2000520802fc3020904805a080013708006f100c37900fc080086920457081703f9df000e4994ef8000a0740dc002a080005908000b5089d01002c080044f008168809a0800f4d049e84814c0810811002224804e080260f01dbc08006081fa870003ec8040080786d006bac802a237c60003c066828000e5eabac00301e0b4400e803e8bc008008006cd00504482ee07114004247849f8003c04c500001a082354f0006c4804222790800060bc354003c08380fb0003ac804604981800a80829909000b58802a080328d012804804a042100001208036f706c44c809c083686b0001fc803608021730cd048803a080085f529a7c80300a10b9300000c8024081be110009e4804e0800ae5005e8080600816c0004805f910003c080116901786881b808019a30930f8800a080015b01dc7c81b2296630004e,
  0x8095810001f881140427e001f2245514001412ca24001201b35000040818cc50025c8801477438000129e3aec0012082db05000a78801808000fb010fe8801e08006b900c4dc801292fae8000c0a52b00018080062f02a46080820f084c0272aaa5080028130488032608000ef58fffc805808227990001bc807a738908002a0803ad500a0f4804608000fb03529880300d711800e60411040036080baa300a6c0804211975c00120801915163108802e08044db0003cc8036080003bca1910802a0803b890255e48026080015b016c70802808072fd00216080ec05d14800ee0800b110e96dc817c08011c50b16dc805285d2500006080027773dd54801e080364d0600188002191a5c004e09ea980004735060007e08154f1000744802c5d206c00220800be90031988084080002f08004490697810036404154013408016a9079c3c80ee1fe0f0005c,
  0x80042500606c8032080033701cdf0803608037f70554148042491f20003c0804bdf005a3881d27bfb3400360801945002a78800e1294ac00160802fa5004530802608031d5000f7c8210080058f32bfcc80ae0ad708008a635d5c030a080d60f003de0811c0801ae3002f788010020b9800020804c0700092c800a0392d0007a3413b4001c081d6e70005ac80501882e4006a171630000608a7bc004408193090000a480a00800095ba276c80120800337c16038803e08016ed00102480be089520005a479394013202b93801100742e8000408043bd0364e0808c03eee8003c03041003d0080245f039030800e4514bc00424e52f0004608020a114148c803c0821db7000834804a0803b9b0075c8800a080011b0126548068081bf23000784802211f97000a8052f8000327b3874004e038380004802d5f001ae08006c51c99a480c6,
  0x80968f00fcf8804e08247ab00007c80e8080010d00ea24800c0806f9d000954805057dbbc002e0803d73031668800e08073e5001f3480100800b7b1c5cfc80240800161051f6c8054081c80b0005c48086080033d00dd60800a089960700006c803020f01c001e01bb70008c0649d800b80802ddf0006d88024ad8c2000147b90f8003608016390041fc80184092d400065e20d0033a0f78b4020a08008e913c758838442b100004461b908003a08006d39e3c0480360805363009a68802408034f1004e30804a08000e9039ca4803a2419680044080014b97994080d608007db00d98c801e05b66800260803067056be4807644baa0000c0801db70f2d7880080bcc380004080003508003010bceb100140814d800422638b4000a080006b080008307f4d100020806917006f04803c0800b11280fdc801e08093550050c88018082aa9d0001a88012998c7400a6080033b0681a880b6080103f00df34801c,
  0x418d4c00389bf65c0004080619300a734807a141d60003004b040005465f758001608c8a40036080521f02af00802c058e880010101688001808009ef017898802034f2f800400c994800380b68539000008804c642b70000808001a30800239025781018ac39b4c000c080076102777480260803f410012688028080094f0267a883de080014b0e56bc846a08079910101c8801008006cd32bae88048100248000204807400480ed9ec00060d0b880066469b34000601fc00000404fe78009e080229d0027ec802a0800a630d44f8800a082366f00006c80aa0801e6d0083008016080022d0800265017a9d007e0f6d38001808013430061988024080233506ca2080020c29679000004800c0817a5900022c81021286c0011a08007eb003bfc82fe72de9000020800277025b64802e080179b008e50806808008230a6a60807e0880a9500005c80ba114430036c,
  0x930999000028801c080185505a8a0816e06986400f00800a9f8c439c806c08e44c002608005b3262f00801e1d95ac00181fb9bc00eeb41d58001e112b8400080291bc004e0805fa1008d5080060806fbb00db948022080018d022080810e103e2400e00f778c006a08009552015d0802a177b7c02c60800259080056500d931421c1a75980184080004f08001b7068f71000608042f100fd44801808015b50743dc80020485300028082135b00096080320800463003a3480a809f6ec0018085484014a288568001c080003b2a05d0803e0b1b54000a02d7e0001a2169f400a208001d3080035b017f49001c0877da1000090809608006ad0097ec805420f70c00560a5ec1d000010808e080009d08000ef380d9d01c20800427057990808a022d6405cc080011b0207d480f6338f6800040800a7b01d67080b40498a80020080141b002638803008201670006e88016020c940018,
  0x800e1d001a148072073718001e06f5d400060fd3c000223bc1240014080a2d10007348034080094f001b3c800e5219f0004ca052e800c8080026b02e34880b8432b58031219575c007e0800137080014b0351d90048ab9fd8006e0802e390011d4801e05c750003ab6a33c00a808003a9080052700a89d00720807bd300058881e00a80780168224d78000c4930200080080009519f160800c08148550004188024a3ffc00030080006b080024b0c0ce10040080648d00a9208008082b0c90005f0803cc780f800180427b80004080017b00bbe0803e18a63c00401c611c003208007bb4471c0804208b207300008c805e080a331000300809e0935de700001c83360829acd0000888216081ebcb0003dc80101f155c00060735000036054ffc00f0081ed850000cc800e020b58003626d944003008019b1007684802208119530032b8802408000df0dfd408014,
  0xa8e60001608164050019148002080087197b9b08076080099b05579480120800e350dfce08050206140004c080d94f002928803c2967300008093cd870000208024080927d0007e880dc0808939001ce0801a031da400240802dc701564482820806b93003b20815c08063d9005078813008004a3032418803601aa840024033cb40026080d2470077a8811e1cd8a402c6080a8a9005e40800408006f1aa39e880060801393003edc8002084008004608008bd04985480148b57f40012080d5df00059080720b1d94014804a5ec000c0801f85015f3c801e089e6890000d8803e2796f4002e08007c912b010801208cf4f7000024803e0801d4104277080d6024b0402720800611005c8081620801a1701dda4800a086e380024081c3c90001e0808608164e900220c80d820c9840348080162500d99480b20813c0d000150801808019fd03f180801e0800c9114e554800608009232c9f2880de08017b30c38348008,
  0x696f0c004e04b07800663f7f2c026a083d0c3000078850408000bf08002e302d48100120810d3f000144805c05926c009c0804783009e0c8030594f2c003409328ef00003c802c080be5b0008ec8006080028108005570085c1003c0800aa915be1880d03708a800600844b250002e880aa080063d1b9944800408021e500177c800c080003d1ffc5c8050080b051000334803c1ea60400480597ac004e086c90008408006cd00767880ac08019a9006c3082660bac9df0000048024080fd970025ac80040873873000024804a94bee0002a080181307150480a60800eef000f00803e01e5fc00a8080023902849c8094080793f004a94801405746c00844edb44001601c9b0007a1aa0ac00123ff3f800060801e01000814800a0801fa5001008809208029e90070cc80e2080aee3005eb080f8abb32000b80800fa11b51f0806c08001d311c71884f82c719801280892a01000038802a0255bc0012,
  0x80165531479c804a08007b5021988800460bc40008a0820eb70000b4801e08001a505d1b08072b423940008080044f06f524807044be9c00385a1d9c0046080008b080048b01b8a1001e08008f50b8fec8048080c3bf00621c8006075b280090081907b0007c8808408003ad080055d007f210036157fa4007e0340c800ba08001f71974cc801808004bd00b0dc8042080031d00af508008084bdc7000080802408003a98aa3288126c1c774007c93c7ec00c80aa6d404380800dbd0028ac82be081948f00062880060804d8d012214804ea299b000540a5c2800060801549002024806a080169f0101888018026058000604a5bc002408636970001a4801802c54400120800265cb9b50801e092edcb00000c806e3ecc98001008019970865c8805c027880001c17cdd8005c0803605000b9080ca971c3401c401af0c0012100006b080006d08b2d10028115b00001a49afcc0004,
  0x86c71b00015c80207293a4002202deb800ead0683c0002080892d000be0802a0800f430c32748028046254001e169500008008004430e9c00804608062d7000c6c80140801cb504135c80ca04f278003e139784001c08013d90c4e6c800248e500001e3e5234010c0801db30456248314760084002a453290053e0825fc000e0e91c80040080469d03835880663d257c0042058db8001e080048100d05c801e019f50002c0805bfd0008d8810808015250048c88010312fa8000e08011a500367c800a08018130155e880380800b65047228801e0d30fc002808032ad0433448026023ed0008208004491928c4800cddaabc00446a5ebc003014e11400340802a010407c4806e03579801200800e1d001c4883fc22709001e008016cf00db10802808001cf080023b0387c1000c01be28001e0801979031044801a868a48002e,
  0x87244003a6199200048086d3000080800655018d40800c120e080012740f8400280803d8500843c808c08032a7009a5480060a6daa3000010807c030a68016e1017b401be080042704c7c08036030b6c003c080032b80b1748096080015b0d0030801e0803d91005ad48024080010f042fa48216850a8000a65d8e14009017f1cc0026109fb80076080052f005b2c8068411b0c0004aa32bc00140c33151000004803c080b60900023c800408001010280d4814c0eb4bc004c08d785b00003c806e08007f70032508030080211300191080040800a39002a1881d4209f40000e08c617b00002c802e01d718004e0b4bc400501f35ac00228d3c7802cc0e153001800a2830020e08ee24004847ef8c00323035e0000c0801d3f0033f880280806869017d78802608001b704414c8012089408500008880164c4d840030,
  0x8002590d565c80e408000170800065b75f5d011a0801645000a708088080cab5004e60801848aa70000608036e9001b84800c218b44001e08039790258f0800c09b8f8002008014cb00231880240800ef9021c5080220d6d4c003c0218ac00a8081a27300027c801e080138b000be880022a147400120800119037a80806007264001f8080010700fa90819808633eb0000a0839614999c02ac044cfc000a0800d69267eb88024631d40000c080033500ab18800208242cb0000c480340a48b2100000c8012080008908000a70759790012080d42f001a7c802a080f93b000120802a080006d080015b0923ad009208085eb003bd8800a37b4140084081181b00480c80023eec88001008057a10092b880440800407008960801008013df0018c080180801b3113adf0806603d0a400080c776c0070080070900d2b4802a08002330fed00804e083d35500003c82100807fcf00839481e60804e5300343880180802773004ba8805c08000970800295073cd1001e,
  0x97d150008a0816853000124802a01cf48009a080f8ab0026f48056080312d0014c880223014dc00bc050eb4003c048d240088080003d080026b1371b501380801c1902655c846a0c47c001a80800685003ff080f6085d3a300003c801208001cd034560800e0801b47091ae4800c26ea74003a119a78001a080187702711c802802721c004208001a345c210800851106000b41f6bb8001001ecd8001a0807bf100e20c8024080c91f000c44804e08005cf04bb0080c00800257080043f02288102f8789c9000020826b1900020c8070080214f0014c4804e08001df0425708006358ddc007802ba7c000e080033516adb880122f5ef4003c08002bd08002ef00a58d001c07593c0018080002b08001517a8525002004e8e40018080064100625480d60ac48800561c36c400360800883540dc0811e080ee090003b480fc08000e305ab0481522052b8002213299c018e05318803ae,
  0x107cc8001c080001308002f90ddd01002c0bb718029a61e5b40072207130006a080169f00360c80920800cc7037dc8805a534074004c085b57900003c8030081f1a700051c801e08043e1034110800e03d67c00160801b73007f68800608009fd00ae9c80148831b4002a080a1ad000fe0807e6766e4001014fcac00780800295010c448032078f10025e08019b51b2f2480160853aa90000488030080015b02cf88803602331c00721559880006441abc001e02b47000240803eef0036d8802a08001b10494c481880802363000e3c800a58edb00374080612d000f9881ba093438f00003c802a083a5050000608008080007f01cb10804e082751d000fa4803c0803661005e34801008019b1006b7c803c07a2d4002632b11800a6083921700011480561db160000a026484001a0800617012cc881060714b40056a8e5a0000c081f7ab000f288034080028d2c97608008,
  0x803367000ccc80380803b2d01f6cc801e081b2270005c080960803e8100c124802e1f6488000e08004930dd9ec809c08154ab0007048078080016f208c6480a603b2680026080035b00b12c80acb76aec0030080c55100149480564078580010036948007a0b9aa57000004839008b70f1000034845008001a50114bc800a0462f0000c080065b0047b8805c0ab1400006046f5400101e8e74002404f8e4002a7e29b80008080102b02f198801c3fc390002c02d74800100801565001488804208026b3002ba4801808044830069e480545b3944001e0829cf50000608012080229100639c8054080011900d35c8012080039707e1b0806e0800a750765dc801e939e38008208005cb03d6d480020802c390c419080220802a2f00ecac802a0c1368003053a10800020800d01698d7c800c0816b9b0008ec80302ad38400dc080074b03c4ec81d0446eb401de26278801e8,
  0x5a2c1c003c080753d000f84803c08011054ff41c8020402934000a08000df0114f080620811db50001dc800a08004cf048ac880380a683a5000008800408000490a9f808056b40c04001ecca028007e03adec0036b09710010008065e300027083fc0802527002448801a0801051002d8c801803d90c001063054c026604c3a800cc080052900b0b0817216a43c002c08080ab0005cc80340800cf7588e4c807e0348f0004808000b305dba08012080006502fdb480321e70a8004608039bb005c9480847ee484000c0802027135bac806c12798c0026095b8390000288034080067f116b20801a0802a6d001c548006d482e00012034f7c007e08002e3023c00801608022bd079fa4801408092d700247c82da0801d710084a883b6090b775000014809011c5e400220809a5500f3d8802408000e3066de0806c18ef88000608387010000e4800c030e94008a080353302d8108072,
  0x80076d0a752c801809e0c4002a9bef80006808000ef02f9f0812604a47c029e080141b000c78805a08172e50001148020ba21d4001808037a3018f3480240818143000284805e0800cbb0552008048074a90003008000e509267080361ef2c4003208208c900034083400b63400086081ba87000304800408002b31a4444801423d7ac001c5e91c4004e0800b7b087990802a080020b0a2ef4800e08003e5481940804608006fb1724f4806808a13110000348046a5c948000e0808a41000b8480de0392800114080067f1138e8802208001257bae2482c008057b500e53c802229b9500002068e1c001c17d3fc003e6f17a8000a0f7fa400d20df260001408100c3000d78814e0d9d1c000e0800617615a0080460dc0ec007a070e8002620800359008e1480ce05df2000580b09d00020abfe50004008014b70039f080440819637001168800a,
  0x3f93c0003c070c080038044668000c089e40002a3155fc00be04b270023608003551b0cbc8154082ee2b0001bc80020801da502451882100865b010000388028080075101408880981a0798001e080006d0800233142a6d00a81b5d7401620337a80034080023bc2820080560800049218734803a398a60003c1cacb800360803067001a34804e08054fd016da0802016cb200058080095f00d110803c100002b725cb8804808075e5006e8882760803d730009fc818e0a096001da26ce6400045cc82c000c253e24007a0292a8001001f188004208028d500105c804a15db200042080034702ea3c80040800e213b4c848024080595700294c807808004c704e74481be0803d7901586080f0080074b0152c0813e135ebc00180800c41009a9480ee2f46a8001808d27390000488008081415b0006c881d451b3f0012a081f83b001614801e0696c0001e,
  0x80e8af000e04802c022414004c0809c400360804973000c188032148b8c0046080024b0296888066c9a77c00320815d3700111880307eaf5800780ffe18029a080545500525482b8498b0c009c0800b9b3b9bc48004253074001242db3000240846a8000e080078d0020d4800a08673c90000a8801a08006fb01d14c8070130254003c08c394f00003c801e0800e094ceff08002ab9254001c03530400180801e1715cd44803608004b100742880a4020f900010080010d01a0d0801e1bbd9c003c0c300c006894aeb4017a180000d758c0880ae3453bc06b80b766c009e08005f30033d0801c080003b08000490dafe9004e0834fa90006b4801401d59400f008000c7222ac4802e0903393000018802c29a080002e189e7c00240810240020023ad4001c7991040014080003b080018d148ebd0058469b84003c0800233080052f015e1d00ea,
  0x801aab18f6508030203c5004920804045001a8482ca08218c50004e88016080017f00ae3c80140808f3f00728c80400804d0f0066b4805404353c0048882a74006008008ad06a554800e08c39ad0000708010151350000c080027707de088060511548000c0bbbc0008602590c009a0800c773ac80080180235b00002080326f00230c803a080064d1a14c880600800223007308804801aa180014080c0130046a0801c0800b9b006678805c0800989131f5080841cf5b8003a08007bb9ce67c80720801795016b90808c08007cd1d1c2880100800455271758800c0800463006e4080300800b1b5506e08066080a8fd001e548024067bb40018080007f08000c7191665003e02e9600022ad1cb400f230086803043ea090018e080076d008ad48130194afc00180246cc00360800409050448800202c0a40004083292300018c802a0808f59001f6880080802683012788807e08009e30ba68c83c4,
  0x1a0e8c002c05b184004e08002ab03b0908060080238301e1d08004cec9e8001e080224b00717c808a08001a5038748801203a29c003c16482c002cb439d40028919a940092a0f2100004080146f00e388802a28fe8400240801e9509d65c808c195adc014232a630000650720400382cfa2c0090a24ffc003c90d78c0046086247700015082c62a004c001608013870029b880960805c6f00120c80e0dc798c038208002e305986881680800acf007c9880200800fb3001aa8800a0eebfc000e0800049503bb8803692c7f4007608005032a0990804408912d10000388042083dfdf000044801c080d6610002c48002081cbaf0016e880ee080003d08000531b7fd500320803bd101ade880160803c350010bc805a081d2970013688038029888005408375000460b871c006008005fb00297c805408625a3000174802c0f53540006080059519f1a88024,
  0x14feb8000cd74c40009a081246d001fd48060080a3e10052bc800c080153d021384803e0adab800241053b00070080266f00b7f080ba04bb1c0002080032900d86880469eceec021c08b287100003c827e2a5168008e254f040014773ddc0012080021d01c910801e0801a93043c54800c083b87f00026c800a080184d001428805c0ab0b000060800ffd06d33c800c079acc000a4d4c4801bc059ca000320805a17015724801e0800b9b035d80806408000290d9ea880c69adff4003c08000a3018c3c8074080015102cce4801ec0bd700024b4c3f80012b78894001641968800380803059000b68803408001df0080a080f8abc11005f80802755010ec0801a45e47c0018080d88f005ecc80160801ee301b7b080e4082f0450000d8800e6fa534002401e9d4002a08002cf00631082b6cd60ec00380219bc00160802ec1007c088012,
  0x80038b2e1b50805475cf4800720a769400080800a61013934800a08063f5006180803c41a7f800480801b371beef880140800f4d25f13081d42b40a8001e028b040054206cfc003a08d2d0001a08008cb077644800c3107a4001e08000e50972e88004080904f009cc080120839ee300042c806c08075b500344480b4a48b0c00b40807957004d94804a04172001f8080079f02c9b0801808062d50167c081b4080236b0bca1881265f8b6c00840835a0100027c807e085f1670000788012757e9c0348080064120eb548042080033d011550803808172d5000fa080180a0a900018080040f3bc780800c0800035080006d0fce6900900f8d08002209ac44d00000c80360df1b8021c020e20001a080092f6aadd480183153d40006080191b0018d0809024893000a8080004f0800287155681001e0800ceb00cbd480ea0212b001d2080006b08000bf30a49501ec04f0d400c80e785c0006,
  0x80085d001edc81b6c218d8006008007bbbfced880102ba4a8006608192400068f4a500014080828000ad37ea4000247d6500028080023302a8a08014c3dd68005e0801609008634804237525800840b1b10007a08026350180a480be058c80006c0800b3f04a778804257eba4003c0801543033c9c801e03df500048090f6004dcc7f3e802520768bc000408188a5001ddc8014274a540028042c5400241badf40006cb091000140801499000b788042d959a4005808041f3000414807202ec50001408002c50255c8802abd742c000a311b20004abd50b4000a0801159044c88805608004d50397cc802408110c3002c24803a08155f50001b0806802c20000ee08005931e560480544951d4002c080103911853480ae08009a9004a18812c0800bdd03e93084d80824bfb0000c08024081040b0007688024,
  0x22df24004c5a7e6c000608011a5029b3880080801a17001718801e320ccc0006028b1000100803a67000d50800602dec400442f7b0c005e080006b1b7bc080383059f000189d2ca000240800dd5019198805a080b807000734805e08002a1005bc8818e0802029000dfc826e080997d0067508174b215c801400830df7000088814e08116770044948276080026500a800803c27f4080002081495d001c84803c080017b080035b00cd3d0072080a475000178800608064f7001d24801808079ff00e3d4803605878000400809d97000300800c318fd8007e080159b000c6c800e080a0bd0008f080604cd0b000340801aab007a2880080800665445318800c080d535001480800a080319f00fef4805608002e71dc9c0807011e86005de08068bd000aac80425b9c6000b8080023b1251308014c9bbd8000601c4d4002e0de7e00044080bf6b001fe88084080653f006530801208003774ef11c806c,
  0xa71c6400220801da7025a1080a4080b8eb0008c8805201b60c012c445a34002608aeb7b0000808088cae3f0000812ffa000160805461002a5480380800ab5043184800408001070663848042080001154c97880440403700156021afc01a4c6f50c003a080094d3bc02880060818f2500015c80060de5d0002c94d908001c03852000bc9007b800c60928040216080ae9b0002f0802a0ef42c001e06452000280811813000450805402fc280096080038b11c60480f6023f7000240800295029388803608018df09ba9c804e0da5800024082b9370000a880f20c083c02440c44dc01ce0800a1301e270801e08006bb108ad48020080d4e70013dc8010112e0c003208257a700019080220801d53001f7480080800c83060d3c806608037450151908012080253d088aec840c0a837ed00000c8114326f94000e0803c3505bb70800408000670a03c8806e,
  0x801b3706b8d084ba15ca8c0012082951b0000a880060806b59012024801406d73c001608005bf01f428802601ab9c0064080273704baec805a0b733002cc03974800640811a7900015080560802c17019c1c800c0366bc002a08002d702ac08805a1f1f5c000a0896ef3000030800e0807b9b0005548004080058102d75c803e080016f00c970807e080a21300053c803a080013302d72081146c7d8802f615352c017ec93ed00036080398b01eb348050022384001808005db0084c4802808a73bd00002481be01ff2800040800017196200804e181a6400fe08014330091d880b2080f2b100105c80020802fd1000e00801e0deadc00180800de701c45c801e0802429001688802a080018506629c802808020ef141c84803e0807a15002c9882740800c0703219080a4080f25f0004e8804c080c1bd005eb0806c0800985008e68800205835400de649f5800dc9193e0035008073030002808096,
  0x382ba8000c087d1ad000090800893a520006c08001c92e6b9880300800aa9095138803408008dd12ad4080cc08003cb00fa3880c808072170010d8803ad77ce402f05b92d40054163c640048c5803c005a0b984800346c1170001208041bf03c834807a0815589001c78800a08029d707aa9c801229f9a0008a08219eb0000fc80187576a40092080025f0307d8817e080393d03aa34800c18479400f60800a9f9f9bb8821603a38c00020a49d8b000008810e0825bcd0007b480be08785c900015081ca4976d402624b2628005a080115900816c802a08001b700add08018250b60001a0807baf0086b4800a080016101b5b8804408e97000a890d6c0003c0564c8003c16cb5000045f8a28004a76630c000c036c04004004bcb400500855373000044801cdb0b04004408000ef01421c808e08017e10092a0806e03362c020a,
  0x8004b1017fd48424080872b004434802ccb49ac0168ab457c000a06022800140803af303c3808024060c9803c008012bf030188805e2a77c4008a224b98001a044f14000a0800443027ea0800c0798d800961b2754000c08274c700006c801a0271d0003c05cf4800640229b000362ebfb4001a72e35000044a11980078989a48005645df640024d4576c0238080010f123ce4826a0800013080006d0c3001000808003d15210b080106ed5d00008cebac0005a080aabf0056d4800608020c5003b00804015fd80002008000c507cdc080720b6e6c009a080775f0038e8803e08026650f298c82f408145b700358480220800745047280814a08067190005ac807489a814007c0ac7ac0030137fdc000c080397d000b64801ea16718001a080521300033480283a049401d0036fdc024c080169f2d0e3c800a,
  0x8015b5182b208482041704003c0cdd740076051c480008085f9d70000988046080d2e30044c48018086c16d0001148008080101f02bda480ea0a37fc5000008800a080a46900213c80180800b7b59bb9c815805807c005a08044590463a080240233a8001608009d94f329c800e02e730006002819001123585fc000608000df123ea0c00c02ac78002601e53c00166bf3d000a23d1b740024089dd0300003c80da080bfad0024508106022d1c00da09c172b00001080a00800a6731311080ae185bbc001e1000013ab145885b2186dd4005425ead400920800c2f005168803a0804bf700039c80020d9d50002a08000df08001330124b5004803b3ec00360f0a40000a0727bc002408022e101deec80080285a4003c08011810f50e4803008004cd00ad0c80340802225000f9c800607ca28003c08008bd00a11080b0094de41000010801c4c20180026,
  0x2b170005407e43800840800d030e21a0800e030fbc001e0805d17001238804861cc18000c0804b13001a60801c0801f910071e880080ccf68002a0800a21168a64803608039eb00adc88042081140700184c800469ce4c00501000a990043dc81aa080bcab0001b881122669c40014129784003a18d7b8001e6125ac01820bead80016080c2050003fc805c02fbf4004e08c48800040801145013e9080a408047230008a881906c475803b01ac8880154aeea6000200801f01006f2080100800125c495008002080346900226c801e08532b100004080ca08076f10127ec80bc0800da300caf481f608000a308000a701d329002c0800c110223f0804808006c500afa080d0080766f000240806e03218c000a080751f006210802a15a284003c08014bd0e1294805c080016f230ecc80060801cb501e040806a08046df001f4480aa0eb178001e080008308000c1054f35001c0803c8500357c8222,
  0x80c55f000138801e0800653008274801e15df20004804bc3000aa080085f00878c802842c084006c159e1c005c0c4bbc000a10df8800440800dc76fe0808036088cbfd00005c813808017b3000acc84de0800923015108817c07fdf001600800fb51cf950800c080c29f000288805a025cd40050159ae4005a0874753000110803a11403c006c0800dfd04167c802a686a9000320800805060134807e01e7900048080bcd1002080801208077b300524c800a024648004224a104003c688d3400061800005080004f7d5141000c0800455078858802608002e709c91480182e3c4c007c080031d0e016c800e265088003c08000970f2660801e08009f50218d48016034de800bc038e400066080030508007c900670500643b4dd400d205a94803aa080c59f007ffc84ae08233dd0000788018be0428003669c14400143b68e400220722700060,
  0x80118300ea4c805208019cf09acc8806c030cf00084208ea80140080079f002ed8800608f42670000348004080107302a44481dc0403cc02944f87e4014e0815faf0022c8800c118980005a136254000602bd4000089088d000060b8916500000481c8033c34014208338f3000210805003c83000580800b571c14c0805c082d74f00014880240806dc100fac08024080144d004e8880040622b00060080044301daf0805407039800488567b800020802a7300064c808a080b61b008de0801608070cf00626480488a67ec006c08009851fcbfc80920b7218034c08011fb35d1b085120861c1900017c8012039ab800180801e3d002a888058d71a6800360de984001e08188290008408030080010f6a14608020080690b000d60802426e05800b2067c2c007e02f1a8001a0cb76400189d609c00180473140010107bd40036,
  0x1cf00004616005c007e080f5350019c8803608004a300d2fc806c03adac0014080025900b3e4802408016ed00232480960800a7f006ef88040cb36e800021bce44006031207c0018082fecf00004c804c080259d004bb480087ef92c0100080325d022644808c08002ab00b344800aa98cf000a8080aed1000c008024c75a680006080dac9000dec80560c8f00000c08179e1000098807e14707c024008004cd00e2fc80f0080028d085a2c802e08018350011d080620801f1b000fc4802a07ccb8005a08bd1f300001480be0800eb95b7b38800c0c3090004808031ff0009c08078030210004e0808041000234806224c7f00036c56d140046068748005a08054eb0042e480a808015430105fc820a08003372ad9e0815e147374006c08011a74d2fe48046080078d002c408042186a5c00ae08013d901c4a0806608018a709fd2c804a080065b0059808022080132d0fe1848008,
  0x3c4b000620813dc5000d0480040811fa5000b94801e080062301a32880061ca3ac001a0817d2b00141880121eb404001e0802c3900f0b88024080015d010960800a08332d500009c805410000432e05b480140844d9b0002a4801008206270000fc80060affb0003c080021d024d98803c0800dfd2e3c20801a08021f1000d84848017cddc0376080048b014e80802408011831106288014080077906f2908018103ea0001ec5ed1400107a055c0018c75fb400c8080161b0319c480240a258c0010080ad5300297c81441fc28400060fe088001408014a1017660801c1041a8003211590c00061d3b88001008004bd09d698807808107770002588072c813fc004a040cd000240eb3a800540800bf54eda80801007fce000120807a93003a8c8246081c6bb000090847c08194bd00009881f005821800180791e80074114ec00034082bdc30009d8802c,
  0x88f2c000225fbb0000608053810118ac80729d05e000ac0800dcd014d188018028e780104087c6c10000d080160802dc5074cac80203206bc001e08088f30136e880160800281177c3c8006080005308000d3032eb1005a3d0d4c009e08018711d2a80800c080003d076e0885d60805fe3007804814406f9bc00ae6210c800705d0258004e0ddf1c002a08015c10cde1880560800ce300bb94802a080057700e57880425f9bc4002e08000ad018bb88006080356500099c800cb28744004e020058000208006bb0229c4802e08080f5015378800601c68c007e08017f5007800812e0256f4009c0806ef3000f74800a0800139018438802c080602f007c00801c255828002608093950007c4802854165c005c08021e906fa7c86240809cf10012dc80e408fcb400ca1ee0d000060800c11004df48036090738f000018805a0801343105cb480420800ae7031020803c080152b0028f8800c,
  0x800a6f0048688022080e8690025d4800c0800e9b00b25c8032080b8130006688004080028305184080240800b2d03f6d880143e1bb000b209b8e4900000c802409b8ed900000c80782ab81400540800191018cb4806e0801c09004c108046081ad4f00219c8068089c11f000044833408022030086f480d808083290006fc80568c4110000470204800200806ceb0200f8803a080a87d000234800c081681d00189c802c0804efb003d1c803608001eb017798800c080d5fb0024e0801c2e46e8006e95820400e82ecfd400620800e59002bd8809c080103f0021808022c62574000c080023301dc7c80f00421bc00aa0801bef1797b081c6194a54003008008db029ea4804467730c06361d98900016080125f1aff34801a0a187000240800a39a59008807208007c30056e48070080009d080041b020ae50012080c82900018080740d5d78005e09096c00380800df30019ac802e08014e302be30800e0801ecb06a12c8010,
  0x59eec001a08fc34d000010801c08ab3d70000188002080a5e90066ac802e08001a316393880660a27bc002a0821ab70000a88068080b5ed000358808807282800440800e2700b830803c040e8800160801253001854801e6edc30001a0808021000a3c80120802807000908805e34737c018e08000c1015d60849008000b30711c0828a081340900424c802818a824002a064488001817bde800a80800a9f002e38803c08000d3016e30804408168dd0003e8802a0806a9100037480100802e9302cba4803c080909d00c9fc800e8b2b00000a09b04c0062080f2bf0014c8801e11fd64005808045af042ad4800e08eb4690000208042150094002e0802eb700a5c0801a080a2a9001d74801c08034e1001704800e0802bcd0261588124086516d00003080260bb6b8d000004860608000533214b88240080052f0fd2c8801808021e50dac48801008002c500ade8802c260b70005e175104003e08007c90122788018,
  0x1e960006601ce0c0002080f3770003b080100800c4102fc10806608002510092948008080ad45001cac80280f5dfc00a20244800002276764001e080c9110032c0804258a5fc000a029ec80194053f80000601adec00c0080eec90000f4818405600401200bee3c00180800ce50018cc807a080068301260880780805a130015e880046377d0013257b1cc011c08032770034048250061a1c0018080145900315c801a5dddb0003c08009a3001978805a08005b30b15e4802a080078b0062b080f608484250001e4818a080007108000e5135b7100440801ad5002af88076086f689000024800e08001252f37a0801029ba400072074184001a080363500785880ae0801f990530148034080015100b22c804a024c50017801ce600416098910d000014809a081dcf3000c00804e09c1a4005a0802f6f00063080600463b0004a727ab400060822f370013f08046,
  0x8039dd010284806e0806997003250808a01e7ac033a080038f06499880360807a2d000414800e081b433001ee0804c080031309bf8880203020c8001c08003f50060f080140338480052b1f594004a080025f0a823082887fb62002e0ad5c20005a080051700582c802a080102b001608801408096cb0039d080040d81c8008c080011908002e3042f7100600813f49000cd08022080305b01a73c801e39fc30001a08015c51a2d5480280801f6702be6c8090080142f00abfc80b0080a74d000fdc800a0801039051e288018080148d002748801a01f39c00460428880044080004315484080040f5688002629f1bc001808218b10005ec803a08000b520068880620a09c4000a080076d28a730802c0800f6b0ae2d8812a021ec4014c4402cc012608002cf009860858c080144d0f24d8802401b7800006042b9400480a4367f00000c8060058efc002c080201d00efcc800cdb3bcc006a,
  0x80fb4d0003d8800e080ca0100757480be038580001808002391a7ab080080800eed017fc0800a080043f09926480180804be30088ec8026082004d0001d0801008000fb08001610cf4b100b604fbdc003a080124100189080a20810691000b04818008007e10071c4807e08004cf8b3ad0807208001851bccfc804408147c7000184801e2914e8003a2da1040020080384106a334803a55cda0056408007c363ab78811008003b30ebdc88006163b94003408000650800101caf83d002cc6b78c001848beb4000c080425302a92c801e0807ca30010b8805806dea800501ed418002a082202d0005b4802a080094f1142b0805204191c00120801697044748806201c0fc00221e1260004408090df000ef8801e080062f00d30c805a08058d3000c3880240801ab902e7608016080022d1c09bc81a608138a70008c880240802cef02f360800a08003a902c55c807808000b30297cc800246b838002a08001c94ea31c8012080015b00a5a0800a,
  0x8100610001448012080021d008160802a08009a901f83c8026080187d01a18080d008002f902dea0800e085329900002c806c03df7c0036080b91b001e8085a4080023b00ee3882c6080795700cc8c8018040214000a09d87230000188024086d8130000608020080023903e9e0802248e5ec004e37f200003ec175e400a0411864001a0801093052f3080a20819f850008bc801068895c00860800ac17421e0801c080188f066be8801e080004f038f0480c208017f3001d18809c0804fb703359080be080048100b0f4801e24e11800980804ac3011df8801e09e3fc00528c707800302c74f8003808035b7013838806008013bb03ea88801c0263a0000c08036bb021dc8801a08005810028b4859a08003350330a081440e8658005404c9300034080fbe30001f880262597ec0012061af8008e08003b903897c800c08147dd0021cc80620800101025ae0810c08020c30066a8800c06c330000c,
  0xafc3800029ddf3c0012035bf0001008027b90054f080323d4074002809810f3000024800e11e60000280806d5d000750800c080031301105880140fcad00046a2e25c008c0800257009ed4814e049830062a47f544001a062ac800100d7358000608009f500990c8026080044f0197b0801e0800bdd010bd4802a033860005a08003c700abf4805408167b300012480308e30ac004e115d780030080095f0019488018081cfa3000088800c1704e000182c72b00016083168d0001a48012097b6000780800e4b002250800c02401800540819ecd00057080380802195006e0080be08000b51030ec844c02185402760802921010900802a07d48c0070080063d0116c4809e080e7e9001b108066080c9af000a54801808012bf0044b4808e0803109005a78801802e3980036099e75500000c8002379f880028059628001208087a100234c8090,
  0x9a78410000108006070c640052080027700c4e080360800bc301f86c800e91f0b80010ad7288001e08da8c001e03b7c0009c08001a500a668814004305801840800241040f8080561f9a6c04b63a8ab8000a0800de700a8fc800c0802e3f0008948056082d86f000070808e01ae140018080d53100014480240800be107236c80f80804aed03842c8106080051500a500804a04c984003a069a38001408163db000c7080420c0ebc00288e857c00020800259299ed8800a0de42c004408007cf00243480a00859b5d0001d48006cf19b000620801d530049548024080152b009034820208000e308001af05f401069810f8100012aaad0400100800acf01017c804a74cbb80028080076d0089e8801a08008330160dc80820801feb0027f0805408001010da628806608005ab122fdc8008084ba7500004c800a08004cf016308800e02ae8c001224ede801ae08003fd872db48012,
  0x2848001380a182af00001082520957ac009a10c0380006080051b080062b003a2d00180800cc74444ec801208059e900061880080b3758014a70dcb40034080233505580c800c624b94000c08238c0054038d54006843589c00060872c49000158800a2120f40006080844f000d6881280233480232080131906d584818c022b54002a08000e35336588026081023d000f0480107061640042080204701e258802608043c700106c80162629b0002c5ed7c80028158d48001a0d55840064057c24008626efc0006008003fd00b9008012080042519fd2c801809ace400760800611116ac0806e4ce6f400760c30a8025808038e30776e8828403754000a80fdd90022806ffa0007e031c0c00badb3a100046080059500cc6c809c080010f080026901e6cd00a20f0888005c1028b0001c051c180014,
  0x80030102c99c800a0b1540000808009550057d0803c564ed800460800ad916c52480a408760df0000748012096d40003408006f1022a2880244821f0003e0801a5103922c8016024bb800060800dcd00128480680800de700c26c80b20800313236a488174d173c0000e01cbf4004009546c003e0f3578004008006df02a5e8801e082fc9f00006c8678088fec003603d8f0002c17b5e80034152fd00056596bcc00b4263fa400180eaebc0024082b0210007e4801257532000240802dd3006688801808017950bcd98802e094833700000c80240a98e4001408115630002e4803608032cb000830806c0802e79039e98803a76841400180806ceb002784804208032ad00fe1080140814e610000c8806426f70000800805297006a00800c080064d006a1881fe08004430046b4812608eda93000020802e089376100003c803c05ed940108130284009e,
  0x8057230003fc820062b19c0024043b04002808050e301800c801e08024af000c90802008011053a07f081e4d69938013405554000160800d0317cf7c801805631c000e040b58012a080092b0c65ac800222363000301432f00058080468b001320800c08002a50b650880140579e0000a052c74001268944800960801d0905f7fc8038080035f05de2c80a870c6040012258d48005401c0d0006008087dd002cb080160800025080044f0d0cbd00a25d558000ec08022390e4db885da6c1aac003808747c00b80811fb300057c803803fd64007608409970001088008d2e8a8002a,
]

theorem S0 : RSFrame.seg 52999764000000 52999764997894 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400014104100015115111551515541550515545114554155545144555451155554505555554105155145055455144544545144115555555141515555515155154505501155554551555514154155154555555115555555555555554554555554554455555544505155115454545511455555555555555544114555545555555554555555555555155555554555555154515155555555545555555155555545555544155515515555555555555555555555155555555555555555555515554555555555555555555555555555555555555555515555555555555555555555555555555555554555515555555555555555555555555555555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999763991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52999764000000 52999765000000 52999764997894 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400014104100015115111551515541550515545114554155545144555451155554505555554105155145055455144544545144115555555141515555515155154505501155554551555514154155154555555115555555555555554554555554554455555544505155115454545511455555555555555544114555545555555554555555555555155555554555555154515155555555545555555155555545555544155515515555555555555555555555155555555555555555555515554555555555555555555555555555555555555555515555555555555555555555555555555555554555515555555555555555555555555555555555555554555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999764 * 1000000 ≤ n → n < 52999765 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999764000000 52999763991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999764 <= b) (hhi : b < 52999765) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999764 52999765 RSData.cov b hb hlo hhi
