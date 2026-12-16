-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999810
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:28.667668+00:00
-- url     : https://prove2.me/submissions/73fc3d5c-cfac-4fb9-984e-0d1cedbcfc3d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999810. Every even n in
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
  0x91c040004002de40003c2d75d8002a480c24006e08001b1080079f0095d9010c08108a7001c808020078640003607214c0018080021d00b26480360803bc30015e88016054e64006808c24e500002c801015dd7c001e080035f007ce0804208002390cda64800c080015b0800257017815003008025b10fc60c808c08052450012d48046080001d08000efd26cc1033c04c1e8052e09734400560cbd40001c2a2928001a0dd7a40010080438d01a3c480180805633009b94800e07a48800600801f0d014be8804e0ec6cc002a0800d030053d880640801d990017d0800808009f74930608006246dac002a08001c1074e008052081e1cd000174805a08002ef03bb0880060802bbd002214801a081be530003b8807e12361c001239b7b80034080005908001e705ffa10002030a9c002a080015d013ec880120800e9b018eec8030080327501302480160655080032080022d00d3dc8010219e1c162e,
  0x610500008080998500f82080540800c910376d880180802773000ef88070788a4800300766c800ae0802239008e8c802408020a103b64c827802d49c0064080028300e22c80fc08002390291848074083b18b0001e4800608b093f0000408022080008bb81e8c8002c34628003404aeb00062080056500696480164b882000022b5194006034c5ec0048031a14004c0809b2f00051c823009ffa4039c2d4e940024080058100719c80ccb5054400be49314000c008006c50036c08086084e6b300004c803408005f305328c80180f3a44006c0800d030020348140170b7c000c4d26f400040812ac7001e9c807807683c005048598c0034080f11b00030c80120801c81056a78800e0801813001f34802a08010bb006aa8810e08009d92ccb34865a3593c80036080654d000a9c801e03cd60000a0801d5d0ab984803c065bec006040f704004a,
  0x205c400660800355068f0082440800f0b003d38807e08013af02196c800e97dc2000ba0800e3b003b2480340804ac5003fe4804408000c10149ec8022a694e8002664095400fc0802dc500376c800609eea8025260d6ac02c20805e5700d5c08050080332f001720801e382afc0028082f935000564801e0801d71087f78803e1568d4003c370e1c004c09c27c003606ace0000c0511380030082905d00013880b00810ff7002a8882320801de10542f48018080006708000b505ae65002c1b620c01da2168d8011e4278240158778ed400a20800d8500b31880420819cb5000604809a032880001208062ad00420c806c08000892c1294800208035b703b180816651ac5c00c60803bb90073388032c3f40c004c4fa7b400080801ee313ccdc8012109a78001c672540001808002511d0190803801e9e0007008001b15634c082880800b8d0068708180,
  0x74e60003408006bb021228803208017b9007c248022080005306db3080069ca98c001e082561300106882b40800427ab18e082c499a8b8028e080035b1db444800a081ecaf0001388062084150100010c805810647c0002083f11b0000b0801c8252580080aadde8002803ae48001e0c04d4000208006b91a20e8801602cff40038c3308c000a082d14b000468806608001cf0bb134801e08001eb011df0803202793400460800f5b000f008012080058f15fd2c80423b8308004e081d933000a2c806682e5d001520365e401fc080152b00fdd482b20acad0003e131cb40034080143b1d1bc4817a080510d000b5881b0080adc3001ae8805408000e916347080141af278003c056a500048080138b0029e08012080b50f0002fc802831c8b400025953a8000c08000a3080052701b0b100a6080045d0037448036092f8800b0096c68000c990020002a,
  0x30978018608002ab00bab4825826949c003e0801835008750804008551930000308008024700002a2f570c00060801edd018ce080460800e9b0294b48008089c0c000c08055ed006824800a080007108000834b4d59004a08057e5002e9c80880800c4112177c805004801c001e90279800120800d3d06d4ec80720801b250078108060080015d020d10800c08955800484e99580016080064d0026dc80380801dc504b244803003917c00523b8ff8003e3cb1040006052ac0000604529c000a080666101abe0801a99cf64003c09b384003a085bf8500018081d00805fd5006320829e08027af07247483620982297000020806607439c005e110e3800085c9ea8006c08301e10005f0803c0337e80034b408d00008080001d08000530bf681005e060ef400089940cc003a080d12d0003c080b408000890313f8806808b2ab3000058800403db000050,
  0x8087a1000f2880280a2cd8002c1272a0002208004bd00483c805c080002b54676c80122057c0005aa54d5c00820800c910f907880a40550c0005808052b100357080263097f400c0080146f0196f480de21e1580010b18a4800060801c73128d3c802c047aac00ea0800bdd004c30800a051c6c000662e2f0002408003550046688104080017b57304085083056d001680912600048080010d0c5a90802c6d6c1801426d4b74003c080096b002b5c801208002a1015dc8805408000b5050f7080140823e43000068802401a240002e01ce2400322a7480003008044bf04b4a0800c0809e4700078880127da4b4012c08244810008b4801c0fd41c00624838b0004008000c7021a5080120396fc00a20801fff01657885d87415180072081da5f000dc48016489fd8000e08138110003f48010020a0c003c080083f01cf2c8036,
  0x2fd7800448a45b0000c08002a102735880669055ac00281fcfbc00660803a03015990801808005579b412080360844d40116056158009a08d7827000024804a2f0f000018075310001008697f9000030802408002873941b8809208085e10009c4810e194a88017e0802a2500093c85e8083058f0009548006080ac1b00519080022134f4002a37ea58001c1b0240001e080072710920c800203ff80002211e5e40020039ddc006415390c000e08642a70002488012035ac400520802fed06e9d082a20810b1300010c80160803d1903d86080480800029084150801a081228900016c80223a48f800388820580016080271900c68480180802ccb02d33c80920802d43000a7880c60809b77000574803408006a102b5fc803e111bf8008440c0f000543f88a801ec08004ff2ffad08208080059f00c8a080b40fd45801b20805afb0084748006,
  0x82101d0003b08060db4bb000124fde94000a304a880002080895100152c802a49d060000c0808fe1000c288004252540003e08dd4c004601e528000808001d301d4f88066764a4400b891d48400c60325e000204834a00252081a56100011c8222080055101b6c8807608004fd04e7ec800808e6fc00220800ef9008568810a0820f5f000cbc80d2062d40000a42804c00e60807027001d60801808000a70323b0801c5f89c8003c080060d65a480806208016bd00bfcc819e08c1f1f00008080f0080103d0014208028781dd000249971b8001208008270accbc80480801d410029f4801e0800a810593588018a048c800300319f8000c88d2b00012080141b0204b480065277c0005408003d1729768802a067a6400267c953800fa88794c01ca1deed0025208012b9001334804e26fe70004c352ba800c0,
  0x800281114a6c80245c3a64005e080262901b1c8801e080061144559c80421d968800e6c29d04015c080132d06c1f4846e080219500f878801c08000e308001010ecd610018080214f042ab0801a36752c000a2106d8002a080055d1aa5dc800608027ef083088800608001cd0280a480e00802add000f2c80640800683050994810a0855a0002408168490012988118080014b0de198800e34075c01020b7d58001c31fbf00012269334002a08000bf17356880121cff2c00020596f0001640170c005a072cf00008020bc000780801a2318ddf08022082728300036c803804831402e6083ba4900027082c4080090704ea98804e08033730142d480026591b800c608623cf0001c4808e02b200002c080222b0426988006475bbc005a085b8e9000028800c095a6cf00001080240806e810004e8806a08015c50017dc80261388d8006408003d701026082462981f40032,
  0x5386ec0018080607900162c802a1b4a4000540818ee9000138819ad7654c01aa2025b00084b093a8000c0804cf1019c70809a230574007ea6a4c0003008001850232e08038021670002e08010e700161480180800aab0032ac804825d76c003008006b9005cf48024080016105bf1480540801e4d001c148006080032b04345880cc08019ab00246080240828697000108800e499b7c007c04980c00620801ee3009ec080be06e58c0084705ad40470146eac004808058730002bc800c3b3a04001c1a6bd4000808013af2570e48022080214100bcb88048b69fe800bc0802c570234e0804c08008bf006f7880b4080442300b820801e07cee400240800dc7276bc4803608003d1003e1081f4055d18000c06c2f00066080f99d0002a4808e752fe80038020d28000c0805e9f000940802e08021dd08ae7c800c0df2b4005c0801b5502b4b4800c,
  0x8048f7005e98800c03507000200801393004e50801c08013370016f8800e596bdc003c24e7d4015a08079b7003b10800e08020c302905c803027916c017823b6ec02f4088044300009c803808009d976d55480dc08000950691a4805006da24002a0800c25087e00804e063704001608000b5080030102026900142b3c30002408002e32303c88022180001185e18c801e0800e4b009d68800808001af79254880040f9450001408ac0c900006880581fbe58006246fc1c007c08013d52e1fc48024294294006832c2ac01661d1498017a080003d14292c8020043de4000a08082df007bf0806e0801af300be4c80060817375001558802a08003019c4bf4801ec5d898003c080062f1394808016080c8ed00519c80140e665c00a208018b900716884744e8600017a132d54001c080020908005cf00a08d003c021e1c000c0f447c002a5d957000265c8c7c0070,
  0x833aff0001a48398023924006c08005f3051154806024ae34003018d4bc0030080006d02586484f80bfa8c0052080044f003540803204b5cc005e362ca00032089724700005c800434cdc400020d9e100046082c15900015c80365941f8002a08000c7213414800e081fd2d0002d8801e03085c0004081ca3b00023480140831a7b00004c800601da5000e20800af100f0b480184a8f2c003c081d4af0019a4804a0800dd3071410802e080202903f8dc805a08003470aecc08062096344009408000fb05742c826008002690642f4805e03d99802a008006a108890883ce04cdd4002ecd2ba0000e0972ac500001c804c080357d01dd9c80685e745c00160803a670011d08008a1e2a000880804031000db0800e081bae70002ec800a08077e90058e0803e3b8774000c08baad300005c800a470598005c072140002202307c00200802acd041f8c803a,
  0x7644c00063a13b8001a16680400341166f4016e01b4b0013204ba74007e0800199018330802009ad50000a051c3c002a8fbb480038072c68002a8d0e0c00663cf0e800181ccb3800520806dcf00201c8020080116f0320ec80480c1c7c00a0083bd9d0002ac8008092823d00002c80604e0634034c0801cb712ef04814c1ed9fc002e40396800680803f650058b8809c080881f005e1081384e1fa001680800cb9005ef0810009ac50000c080b5af000258803c0801ff300ff00803671009400060851d6d0001688014082b7170000a0800a0880dcb00012c803e0805bb1000c508094080078d1d0f88808c0800de521f110801621888c0044080023302416c8052080019108001eb0984d900b406453000140a6d18000c074cb0001008001c9055d70801408016690147f8801e100003bc27e3c805a339398005e53ed940060,
  0x8dbf8800681e78080154313b00006e0808f7100050c80cc0801cc906eaec81200235b4012608085ff000200800a3536ac00120805bf30010c880202ba7680012039d6c000c0812b570004f480580800095024fe4804e080006d142800811a08127f70038ac824c07379402e808384a10000fc80e608000a3821ed88024140e10000402a6a80036080651101aba4803c0a5b6400500801565003eb48028080003d24d944802c285ee400100820491000504802c06b4bc00241141c4000605bcf000e40de6580222080b951000374808208030bf004440802a483ec40014080010f019eec807c080028173e3fc801edb2fd000080800209075e808028907fb0001402f7e800b208013c3009894806c10d9f4034a080072701f798801c080018d0800277087c01004a0805df100202c80521276f80014080371b00166081ae08012310cb0dc80da07a690002e,
  0x8201ad00094880d808009231f64b8802009e41c50000088012080316700170c80044821e4001eb066d0004e0802be7066c0c810201eff0008608015c11eca0480b208000e90243008030744960000208005f3071a948012af2968009a08015050016ec8014080568f0005a480760804b07001410808a0800773140a3c812c080ddfb003a5c804a21aff00010080115905a2d080f00800a9901d1f080aa080008308001a30449e500acc0530400e60800a39003e48829e08049df0041048030080e53f0026ac80cc080baa30002c480303820a4006e0800fef005828800cb509100012080023901234c806a08009712c4be8802008003051a6648805e0f986401dc08001df08003df00b8c5026e8a5f880044080305b00e7e0800a0db1140012080008902197880060861ea100011480860803eef012590805408000c5080013d02a579006c3efb7000220804c57006534803c0800095080012502262d003204fc30000408019c702fce88042080265901620c8096,
  0x800a571581d8800e081b911001984804c0289140030039c0c0012031ec0003c08006650027d88018220b48007e080094908307c802001c334003a080020b570288802c08298d50005b0800408044ad00196880380800233032e18804004e97802520800cfb00b46c804e06c6d80228080101f009dc880321484cc0012080006b08000c7084d010058924e70033e0c76f40016b32068002c0a21ec1000010807c08006a361b5b8803e264d3c000a08003a9018ee880624cc7ec000c08001cf025684800a0800d813668e8801408466e1000050800408002dd0a48688050079b6800cc10b7300142ae03e400e00800da363df9c8004080918500090c8158135064005a05f2c000c40800bfb0898f8800205251c0016080293f000dc880440b1080007808000c503ff7085701bb030008408614210002788006530f840082412008000c32ef80000c,
  0x8004693524008220082d0310000c0804808002a1132a50820608d575b00005c800a10aaf0003e089b3c003c0cc19b700000480102768ac001208dbaa9000018810a1ba6b40024080571f00817482522a6c98020804f42800260fadbc001e0802d49023a40804e027d6c00580aa7b400200fdd54003a08005c90180c0800c08319af0007f8801403ac0000ae0337f40058080056500426c8030080062b0042cc805a08001bb06ca20800e080303b0006dc810c08135a9000abc802003ee4c00060800aa90127a0804608581cb00003c80320800287429910801c0827cf5000678822a05498c021a3e7e7000840849ff3000048800c080023b0f531080440801a890b4d5882c40802e39008480813e080051501e7c480460994347000018801e0800b8d7fb5c4800621cf90004a045d0c0142080074b17158880120a3d4c0002697b70001c080012515f948803239532c002e,
  0x8004811e86dc803e08035d50008e080100800295080044500b7c100542c6c280096080bbb10001ec80301ec72c000c6bf64c00128e24b0008c08012b30074d8833c080089f0913c080be0807b400368e7f580054828bd000cc0803c8901ee588020080635f00a41881f008005d10027d88032067fac000a60c480005c080249b000968803408000b308001f302c3a101c8080015b082b9080300802cb30015f08020080024b044c508048080335b011920802e08002e70665348020081164500175c801c1244dc0020081afa50002bc809a080125f125f58800e3721dc00f4443d3c02f00800c91001a0c804e08001910182488012a1dc2c0018080240b0013fc80040826a550000fc801e0827dff0009c0801e0e39ac005c08fa115000014801e0800bfb00e15080182a7be00004024f48000c0802527030fc0800860205000820802135002a9c81560815c8b002d00802008031c7004f408016080050979d004804a,
  0x56d2c400380807b19005da4810c080037100644481920800cfb003f78800809d6880012be1af4001e4f3c88000a08007c9468d2c80020800773016ff08012080018d040b8c8052080093500745882c408002f9015720823a0871dc100003c83360801b6500fd80802612a0fc002a3ed4a0001208000a3b583bc800c0817c03000d04802e082678b000af8803608a5f9500006c816a6af678000a1a9cc4005031d984002408f50c005208009590675d880067f20fc00140800fd300988c8034080002f4e4d64800c08024cb000a7480320802fdd0042b0800601f64c005a3095f000240805399003b78800a08002770069fc802605a6f8036c080002b080004317495101b015c110014e0801cc017c59d9c401a40800b3f0e0194803a0802069000ae0801a08011c301df5c80100800355069864805619aaa0000a0802f4500486c804e08006231ea47080500805d7900e590805a5f08540040,
  0x810e77000120804aa204c40052098cc53000018809230244c01f837384402b2080501b009df08004080201b002bc8800c08000491185f08032788a34000a0800107017ef8803c0800175013ce0802a08047a502b0a48006080150505a180803c08010c103a8a8803c15aad0008c0805b010009c8811208031d5018834816a0cad80009a08004cd045c0c80600ffffc002608001b1080024b0394c1007643cd940012475bf000060800c73003f24804e01e4c800923980a400240802c410022f4802e0800f4700a8c0805c0800359aa3a3881a2238a3404bc035e5c009e081e6610002308018027760007608868e70000e48074080f8d7000a24810608001a3009600806e022d4401540800cf7019dac808004510c002a18bcf800120800ce577300c803c088832100001c80280800821003dec801e080002907e000801e08029d700e454800208003371b5e4080180aeb30001e082e96700013c80b8,
  0x805293000308800a080041b00516c80600801625033ad48006091608004e28587c02c608bf17700007080ee0800e4b06327c804820892c00020800eef032cc08022082b121000084800e088cdc7000020802e05a9fc000201ce800174076a38000a0cadac0020101cb4000a0804601002190801a08001d3038dc4802a2bbec800300814c3900179881fc08003a9008730803cb866c8001a2c1fd4000a08000970800133534571007808337eb000060805a040a34004402b16c004c08000b501ef0c809c0e75ac02c4027f3c007427eaec000c29255c01d4075974027a08003f501071080aa080744100bd048076080062f01509080620c6a4d7000004801006855c00cc080150b05f574800c080007f0a7d3c80127cec18003cd38c00002011c9c0007208005bf00342480a8080125300821c82c48b39f4005e080077305cb38804e08001072b2d748006,
  0x801387000e9880129978640010563f64004208062fb002220800608000bf0a1f04803008013910013bc80920800d1f0011908054080377f003a78800c3e9ef000c0432e5000a608198e5002034806615fb580138699978010408063c101ee8083ca08000c5080055d022225008008538b50000dc819e08006d30033d0802e081598f001b6c80728b07d000b008000950b5130804601f284003019b03c00ce0803067000ab8805808016cf054528800c01e9c0000e0ad4dc00362c4e68003c023bc0000a022b8400021e08f800a608005ad0256d4801e09a92001ca0801db303186480cc0b27d400240801543006db480180acdbc0016035c7000140805c7702c66880229c12b4002a078c30002c0801afb00452880400800b1112f97881320802bbd03c87c805a0c79e001140800ed11f27c881ee21240401ae652440002c08004631089088018,
  0xd1da50004406486800280804dcf000c78808a0995340012080089f00fae0800c0807e73000348800c080004f1411b0802408011fb2feb18805c113c300022690ffc008caad2d4022041919c03420816f6f000450824c03e1480008058fb800ac0800de7246210808c36afd800340805e31004410805068e7b0001223e36c00300c658c0046080007f080020b0de4210038656650002417ccf800040835ee100006080380823a0b000eb0809a08058df00737480422ff4180018280000308000ad5ff2390038080021d00d95880a808000b5080010f048fb9006008000d36f4958801803510801d822ef4800900ba498000e0cddc1300000481d2080f2930001f8819a080010f097b8c8030080406700e0b4812a080006b080020917d721018804129001ec937c48001c61aac00044080605300f1b8800a08091bb00021c804a0806bff0034f0804c080c731001ba880660802f27035b148002,
  0x803dbb00056480aa01b9b80004080029304be708024080102b006978804e6fe5ec000208007f700359880345f724000620461540054677e54003a5e27e0006e1bf28402ee4525a8007830f6f803582b2fd8000608000dfcd854c80120801db312df08802656548c00127ecd88006a08010c1005124801a038c200016093712500000c8050080282100059c801c9d31040084322adc000810de0c00dc0efa9c00a2041868003008082930127c8803651c414009632493000681da200000c0800313491d5880ac08092150002108048080006107ec008086088ff1700001c82528fe93004680800017161480801c080549d002028800c0825a630002d08020775c10000c080008308004b10291c9001c08004e1028da08002080103900fd3c80420291f80040c928f8000e080599f001c4c800a08001c93e2cf88072080082700a584802a,
  0x56b8c0014080690101439c801c0800bcf0794648014080026b068704801c0754bc00600801945017d9c81642703440472295f2000f6081ab8100011480e0039e3c007081c8c400aa080013702cec080ae0d8944013c084ace700003c80c077d48c00442de02400480649cc002e1e6cd8001a0800029152ca4801c080229d0019a48006080b7130031808066054ccc00120800f0b52b9f0801a08ae7400d0753fe400420800eb1058d888054575d90000208ef7c014408001a501e19480360804d3300825880780800815002bd880a6080215900072c814a0808233004ed881c2080d5c1000a2c81b208002ab5a2b608034080061700acc8803845a71800a808002650d4588800683c5940058452a3c003006d524008c41bd9c005a02b61003ea02da0c0048055864001008028df002db480360800283d40a60806c08007793736c8804e,
  0x8023ef00a434801803fb640006b31f30009c080013927d03880360816ae30001d4801e08003a10074d08014047728005a08019a9000cdc80220800985005c10804e5a31ec002cd16e6c0082080008908000ad0516190072d33c1400900800b650cc75c801208004cf00fff0806e08f1d7d00001480160800653061518802a080017f08001af0095ad003c08003b30117b4803c08016c32a342c806c057f2400120807ea7004b78801238253c000c081cabd00021c808a08027530aa808824e1527bc021c0806b5f000a4c800a086ab7700009080420bc07c001a0800059080052f0962f9005ebcef5c00060801a2102b2f0801e08001cf75759c802c08018b30583e4801201b1d8001c085e1fb0001e0809008002d705dd80810a0800c6102029c8034080b377008c7c800608e18ff000018803c080563900468080602e6ec000c246a2ac00480802275001004800a0803109031038801208055a900596480060ac608003c0a71900012,
  0x8017b9047384808235a54001040800ef900519884200801aff00323881aa080015d6a589c81020a77a0006408d6d8000c08110e3000b4080182e1b5000061cb27c00200ce169f00000480465e8978003c08000895d2ac080120901c9900003c8008080aa71006bd4802e066ab0006c080009701f5d8802a114954007408020c30008fc80706924b4001e083525b000180805614e514005e0801b250017b88020080743f000698803c08001eb040de08064080071f075708804e6c98c400781b756c001408054c50113ec803ca3a1ac00a008023dd00444c803c92f754004e080107b480558805a01d7cc001808022db00a04480120800869014f10802a06305400241000083220fec810e09ca68006208000710800133042c7500f008078d300af9482f40b128400f608002a1016b2082ac3ad9d8007240e4dc001e0a6f5f9000008802a24223c0052081f3b1000bd08042,
  0x27eb8c007e1b40e000140800653023fc8801eb311540018081a5e7000ac4801c04e2ac00de080038b21afc8802c740800002803cf30001a08003e5020e64806408028d9005c34802608081df010168800604c3840016040dd000020801e9513a6bc80c608000ad0901a0804802eb10002a01a92c000a0800de526ed88802c022a50002a080056589c59c801e080649f0035c0801c05fa48003208027c01180801af30063cc805c5177b40124081293b00015c80b08b7b0400cc0d2be4059207a3880002083fe6b00026c80282d17ac003c0800d4f2a399c801408001b100e90c804890337c00ee071d1800b4020df0003605ed34001e0800b9b006eb880063b9214005008017c913cacc800407d1fc0014157dfc000601dd800028080010702e5908018080033b26280080620b7dac013808cca3f00001c8144,
  0x800503021600801217eb6c001a0801a35124dd88082080214900e58c801ed289e800540850f3b0000c08032093fdc0006080096b0492d0802415e2d8002201ef54001404e95c00280801c2d19fc8c80784735bc0132098d4801d60809275002bcc8306080017b05b1c08006c2843c0082080f0d9002310803c080788300049880500800049175fb8809c081809b000320807c31351800422965bc005c08017a50087bc8088080157d0028a48014080a71500b1d48090041a74000c28e2fc001c080536301ed4481160800b110024b8802a0bfe0400a608821800180800d8103eda8803c0802e0300237080d20bf31c004408012b516079c80540821c070000a4810c080014b01284c807e080022d045078803c08044170004508060090f1f90000308060080061f16afd080900374d0024020dc30008a412554005c080214103c9ec80840884ec30000d480fc2105a40334,
  0x800469028fd4803e08007d3040f18802808065710159d8800e0812a73000bec803643e020004cd60668000e0441ac01ba0800053080074b057d99027e08039af034a5c801222d37800821afcac00ead9e6c004040800a2118605880100800af300aff88018080007f080011903f0a900060800f5b19ea44801a0800b2901ceb88024080260b0006e0801c246c4800547f5780003c080025f0445388008095c2e900002880a06559c8000e6e57fc001c0d5d740050306ddc00fc0833a6700011c801e080036d00a4f080a6082fd890000b4800e339478001e04b4fc003608010a3007880809c080033d0e1d18801808007c90ead88802e0800607367d9480540800449035cac801a080016f013720800430ec2801045d301002a00212f002a0082aab50002b0817208041e701812c805608037d50019c08070060ae001680803ebd04b0f08068080004f02d04080240806179016378800a0802db30052bc8072,
  0x1c1970001e08000713281c4801208003c70b4750801a1d954c0012832ec800120801b470016e4803c0806791006bbc805808002f901ab2c8006080010d2b7ac080e0081e34700020080f44ae878006c0800955050dc0800c022e18003054bf28008c080039700979080280800083431ca0805008001e75350c0808469542800be08ad8c00aa0800335297968801c0801a17005eb08014080023310ac4880780800cb901f478801e211c040018269af40064055cec00fe024ae800640ed420000e2365ac006a5eb030002a020e2c003c185c04026408699cd000024849a080045d2f2bc881024b6304004c0800971002bbc801808038c5017bbc800e0c11000094080690b002aa8803014b398000e3e237c005a0800e7127c2f8802408167cf000920800a08360430000cc801a08000b508000e5057ad9001c0335a0002a083ea9500005480620935625000038800a,
  0x800bcf002110821c2af7a80186080c81d000a84800a049c38001a0800b9b10edb480121e7360004608164c30000fc800c3607d40036a9c83000060368dc00b405fea40012080ea710003a8808050c378000a33cbc402d2311800028c08002a518b50880ec0994d00018080008b034de0806a08013912fbee4804a08007c305dd58802408000a31d56f0802808001eb041820804a080456100050c801c0a058400080326a4000a080089f0573f08012080201d00231c800c0800b6f00783c80300ec334000e08095f9001408805208a5493000024804e036c7800840800a7f01a49080fe080064700d27c802a05db60000a080264b00ede4800c080127d0165cc804e08008ad10a1a88084080006d08003710868b101022c2194011008538e100019480240d2a04043e6333b80054047bc00330087934b000020803a0c4c2c0006080085f812be08002082b93700049c8046,
  0x80368f00c15c80661c90b000260a02940028080085f87ac4480260801127000f88800c080017b00f37080461b8424002001ea34000c4dbe34001008000ad08001a31927ed000e0803afd03fe508078b2cf6000780800b1500167081eaa6a40c0248080e0d70078a484a2137cb8005a020bbc008c368c44001e08018d1054ac08006080a9b1001e8c80160800ce500343880240800191276e4080566deacc003a0801e6d001aa080120802659031a4c800809a4b4000697da20002e080c77f00486c800808025cd02947c802808024b50008648078080d4e700015c802a08015250014a0803c0a57f800020802e3f06307c801e080047f017968809c01bfb0004608006070039fc8150080eea3000414816423792c01fc080049311a984816e0801c8d0244f880080f3e98003a08003a10104dc80e061e9940042b3e2a0001e081d72f0008fc80660806f11000308801c0800269011ee08008,
  0x80143301409480360804e3d001c088002080014b026cb48012081f859000160803408003fd0037c880181a60e800ae030bdc00200ed6d4001c0bd99c005a080040701aa00800c08008590cfeb880bc02c3f00160045ab003ec2d222803480801a7b05775880e401d480001608036350016d480600806e9f000d5c806c080137b0c12cc800c080a7b9005dfc8018080006722908c8014080cf6500037c810808009433799e4801801bd0c00340835b0700057c801402aeb4000a296448000e0800c73001ad4805208bd58003c0800aa9417f30802a090d0b1000054801e062fa000320801cf3015a848088352b0c005c08000fb01d90c805840d0ac00b402330401a00802a8b059ad4804e0801d41002380813c0892c990000a8852e08007371493c480382d62fc002a0804ac50004e8801611b47c001808391130000548074080e7e9002b1c806a08002f90a5a50814408023a7012fd88006,
  0x3d6020003c080d9510002e88018cb59680042080017b009a1480d40812c0100067c8064ad163c06b002974c001e044ed8001c08114c10000f08066283f2c001e56ff88006e479af4001611e1a000320801a2f00118c8006ada25000049f8088006c026df000a808000b508001b107260100080802803006070800c051dd8001c02a960001e02e2b400a2080002b4390e08048082a5f90003f080bc0737f800540808a770002b080363c9fdc000cb54a140072080b2b7000f9880420b40640022299ac00062158dd400420ae187b000008802a080358102f15c808a1dde30016208015f70021ec81d45db20400c624ff5804ec08003010059c080be6d9524000c43e414003622c440006c08008f900448880322f5ffc0058066e7c002a0800035080061f0937810032080161b00cac4800c0d87dc0028,
  0x80e07b004bb480260d87f000040965880048842748004e0802ac501d49c80067a90100024080161b01486880066f61d4000c03e4fc0024093acd500000c802c1a02c40016080144d091e78811605db5c001c080085308271c803e49e908001208001a5028a3c80120801f5103415080229adab40096080280d006300805c0801a51041728831e0802cdb04a65484c209071800040800b8d155580809c080010115493880180800061080055707513900120801c270028bc800808033cb06cdcc803a086f7000180fc840003208349550001248042080035b08003a9015db90010034f9800180d8af80054080002b6566a0802a05a60c001a0810a83000208801edcf1a400220802e93001bd880264ce82c001c0800a2100218480a2080025f2115f08006080774b001344804a0a50b000c4099f78011009564570000288012134dd4003c084f4bf00007480160803b21037c808030,
  0x8025b1006c9c8044082a7c100011c80e2200fb800b608003b935b4fc80f408005990295bc8026080021d849f3880460800bb771847c8024081e0a9000eac80481ae97400540806187007824814608058f10016308012b6cec4058c080161500807c806e08005b35b7998806408009a3010d70802c9ab4e8001e022ae400520800e9b069dc8809e0d241c0016080024b0436b080800808ac1002c30807008001a3062310806807a1a00006080059f0bc8b480220801871007c50800c049cc8001808021c10280f88012080087109158480480801951003edc8078d4217c00240801faf031614808c08004ff4a4bec809008248630000d481d4a40354001e0808eff00434080160a80ff300000c801202a630000c0801d5d007818803c0824c79000ae080786e529000360800397007e6c804a0804c7900031080d808016d9004fc0806a02f6f404c401fa9c0036052ac8004c080055d010aa08014081ed81000218802e,
  0x8002570800427010799002a080605f01da5c815a08001a300d8c0805c080023b0068d8800a08016cf1b20c4802a0800305014d6082a603e9f4028a0801cb70a474081604dce8000501691e0004c08006fd3f79f8808603c8b4005a081f8a90007e880240cfa4000340801b55013038805a0cba8400440c1fcf9000004806a080274d000d68805a58e0cc000e080146b026df8801808000bf08001cf0921990024080015d10808080820800e5700942c803e08004c11b76008004080021d00ac98800608007c9003e1c804e065a30002008022bd0126b080b8151fe0000e0801999003c4c867e03cb68023a080409100242c80de08001e7016c78801097c9c800020800065080011b15b06d00f40800e87007434800608014b7028140801e0800623002f948030100b54002a0800377181410801808005d100522080440800287013b38801c0320a000020801127033b14801604965000080ff6a000460803ed706206480843d92fc003c,
  0x803d4300083c82eead5c9002ee0800a61001ce48042081e1cd000410800a058584002a0810d1b00013880120803a1f00ef4c80180801e010078cc8054080035fccac44805a076308000c080009d08000a71ecc6100183ba0f0001a0825a2f0000648012b52428008408002a13fc370c07014241000a208001250800751013765015c080acf70067a480069190f800500800af1005588805a05978c00968d26680088080063d002628803617bb54000e09e94a5000010811a080363b00828480100800a8b6ffdec810e08006837ed920804e080071f04dd54843a03ead000360800d69001c54805e01d028003e0a0afd9000014801602ce80002a08006110358ec800808035ef0022648184251304001204b6f0002c0fe198000669b18c0108080235100386c80f60809301000350811403f42800100800f0700e538804e28133400180801df90009548060131d9c002c08042f1000c74804e,
  0x801b6b0037f88086080afb70006bc807608005e706a86080da08c74c006a03169800680ae5a390000088196080465d000e0480bc08002dd00eef480c00723c400424ee120008e08058ab0020c480b627dda802da0828e71000d7480a408078bf000854801e1f63600028080901700993080562779ac002e166548004a037394002213c4d000ae02dc54001e3523f8000c030180006e07a35c024c080c45500016483a81c1c8c000a11e09800063487a4002c43bb140016150108003016f5d8003823891800460802513005fc480500ad614024c17ce7c00060ae3037000008803c0801f91013a0080220c9b4c0024080326b00095480062dc888004207f1ac000c731814001e98e8f000060805d0b00b67c800e3c7d080046065a9c00425561b800fe084d15b0000348048,
  0x820254002470e0cc003c5ed10c001e081d9b300078080180806dcd00141080129a6d04001e080d655000270801a206be4009625a11001c2080017b0bf3fc818c080134900448c84a2080031305ebf0801808006551fff80801408001070cd3d880540823d1f000430804008258590008d0801e080187f0031448044082268100100480580800bcb03ed0c8144587fac009e4ecc5800a02ee078000219d1dc000c995ce4004003ede400780aca7c006647f220006e0860a910000dc801e080dab3000de8807817cd9800220228b40056ab6f080018041f38004e4d91a401200805a0100044c8190080087111306480aa080ac8b006e78801e080021d01e71c80be080020b012cf080f208001b716dddc82560230a000300808ce9007a40801a08028070012ec804c0810a3300021c804a45e060003a080210d00b82c801e0804b1300999080d808004fd098b8080b4,
  0x80902500894c803208001d3083d20801e08019b102804c81ba595b900072080034703c8c480c20e9cd801723ff06c004405bf04031e1ac8a000160812ab70006cc80860809aeb000328800a0805dd702a7bc801e08004c75fe90880540800b5705d9f08018080017bc07c80800208008e110c22c8042081b14b0012e880942c7b70006017b7d000240803e0900412882820a12a5b00000c803008008ad042504801e084e92500007880086f45f8009c180f2000362eb5ec00540771ac00241bf854000a0801d09031410801e09a9f8900000c800c112d94000e0751000012061edc000a080109301e97881f4080bbcf00496080f6094c4c03b208018c7011250802c0800301006cf880400d363800020737d4003a0803ffd014ac08062080008903b18c816c0800455019dc4801a01cb10002a06f7c400de0811bdf000220806c0ab5a800d227c8bc0034,
  0x8009ad0e698c801e0834cff000238809c0803a51021f80800c0812889000488800c55045000a808001251c9300805e5a483c007e34e97800f27489e4002887f864001a9c6c200042086b2550001e48040061254003608001fd02f130803808045050035008078da82b0015a0800313039d2c808008ae0d10000348096080052f003170817808a9c510000c080980801aad0052d0821c0808ac7000b68806c0801fa500b600808e0a8354000e0800a9f01755880720815c730011ec80be08dd449000018803808001cd08004eb00abc9003a01a3ac0030081477900111c800c082a90100018c80840806593000ffc8284081096300034c818a0811c17000678812e0802ee700836c80401db3a4005408000d307fc8c80061388b80042026784008a019ec0014602be7401ec080153d002404800c13480c000c054494003c01a53c004008010e713b39c80020800293007df0800a0800b652a597c800c,
  0x56c440006008017c900a300801603ef1c002a0803c650004808060080205f0225c080fe0803d1f059d2c83ae0806c5f00b12884e0498278000a674bec00661182780030080112716dfe880065601240024031b24002408016db002bd4802c277c7c0018080422900ef5480109df9ec006cc39834006608008ad064980801408005a700e018803c080004f0eb360800a080049dcd9b0c805434bbf4000208215470000a08028080031db39bb0800208028db0669448028088584002601abd000220252b400140468740010137cac00ea84e3700060080003b082d70802c0806421008be8805808038d506eaa8805a08005150dcf5c802408000a72182a48006080008b037b00802c080099b001f48811e08140990006b48036080004f124200845c08001eb009108827c2ae8b0002a08035a1002ff48012080011901501880120b91fc001808008e10c1d94800202d88000c6,
  0x8b2f27000014803a02a15000aa081c38d0010ac835e08001c1031b00823008045af003f208034d0bc48014c0769a0002e08021b50478ec803006ff24000e083589d0003c8801c123db0000208b2c4000c05140c0030b78254001e0801c45030808802a2ce294001811b4cc01ce080285100a118825c062d0000aa39ca84002206d458000611b044001e0805c330013e080081079f000129f05740016b490c000481ff4d0010a04cdec04c8087504d00002c80c42b569c001208000e5017d608018088cf4700003080140800565133c28804e08e8140034021c8401220b6140001608002cf005d3c80361b7c08000e080b2bd008fb4801e01f39000b421f658002a08156590000bc80c40829c450006cc802a01f72800328d97c400c608000b50b466880223a0ddc004401c0e4001e,
  0x827f35000334803c08029bf07a9a4803c083b94000a08002393ca398800e6e4d040022040278001a04885400363119f8002a0801345001d748016855108007426ad1000180800d5501be208010b28b4000e0080040900b80082c40800ffd026818819008004eb00fca8800e03599c001c08003e504647c8038030c2c001e0d3948000c0800ac1ad41c080a08ee900000c0800d2b1721888092080006506e254802a05a910002a08f79400be0800029080018dbeba21005c0800107135a58818c08001b7080026b027dd100b80800397059b208134858808004c0aed20001e0c68ac000c0a3b2400660805cbd00054080b402218800aa090794d00001c805820dfb40044080715f00956c80160800ce30032a08008080481d00dc3080220803a4b00048c809206a178003c1d773000047fd448005a080139d010c74808a0801069084120806208018670020ec800c,
  0x8003ad7bcf0c804408058bd00085c80c60c3b60006a088ff0f0000cc800650f2800062af015c009a080052f00d7b88056080074500c04c802ea3b7800006082b06300047480020802353135250803408724e70000a882a6080ca8d0004bc811008059ff0110ec80600ca9f402b00801979063f0c83cc08081b300a80c802a08003010800425019651000634f35c0002083738d0002808058058b90001e0815d57000954800e08001c925a1b8801602a2340008860ef4002a0804549005a8880605d7348005403a7800036083c1eb0000ac8178032e14013205eec0002008d5800024c25918000608003e5003efc80103aa3040014080014b4d218c8096041528003c02bfc0007802107000ca08079b100e45480a8080336b05832c807203259801c208ad140240a02864004a311b1000120802f11001214804e08014d522dd50804e0800bcf01cdb4800c,
  0x806023026b0480100803533004344805a0bc7f0005418fac800122fd8dc0050237aac001c080102500f3fc809e163ab0009608056170020a480ca08008c32069d082840800e750345c880100800305056bf88014080470f006f4080401f65c0007e1841c40096bc00e801a6083823100004c804e869cf001f208006f100311c807246244801360800977011bec808408120950001bc8086065db800280897e4d0000488042081b35300159c804e77acd800bc085c00001cccf6d800060800ceb00147c804263dc38003e080e37d0011a4804e0800097053660808408013f33689f8804608439930004a480f808001a500d4e4828e0800d4f56a58082e80803581021a90826407a788000a28599c00180d905c001808385ab00009c80020322d0007008016eb161a30802a2bdf640036060d50001a04dce4003a08049690008b8801e08004cd0ea624803c,
  0x800503378ec480380800577009bfc80602e89340012080a04f007ab080160816c6700189c80503a5944013608011ab006a6881ee3dc22c02f2089ef8011a080127d0017ac80de08000471100e880620801f8500071c801208010e706ca40802a4d81cc0046a6e9600018277b90000e0800e5705845c803c06481400060804453000f70801008183250000f08044082882b000c6880481e3d18001216598c00540255a4008206a81800ba08182c900042c80ae0802519005da880a2380000356bb64812234ecd0026228a1e401ca0a8a04d0000088154c0123002d8080378d007a80809008031c300f3e0801851b8d0006008000f10196108024a699d8001c080011503c6f0800c11b278003008097930001c8801e08006d30f05ac80360801319009090802408004cd0046988002869aac003401f86c00080802eeb000dfc80960801a511089208058088dcfb0000308056,
  0x1000035316534800c5e913c00ba022628058202adb40228080341300073480660833ffb0000b88028080227308bba88006080004f0302dc801e0801d4b17a1b0805439211800440800a1f14534080640851125000048802424e9700006081280b000234805a0936f000300808f9900cc30801e2245ec00840800fa300aa048006173040005a0801115016bfc8008080fd5500356c80220904057000018803c080038b2d33c080120800265acb69c803ca046640014080028d0288ac80309b10140010065f1c00e01f5c0400100801fe100912c80120800b0316d598812208217f10000ec80ee408558007208003f5951894800e0839d75000068807c238aa001a008005111fe22082580b82d000040800061263958801e208644003804184c009accc4f80078a6d05801200806d3f019cf8807a08970cf00001c80a6c1ce18000c080004308001cf084301002c02cbe80022,
  0xc3c2f7000004804609aaa0003075b4c0001e4fcac4001a12a5b0004c0800125536d18800e275294002a02f648005a080e455000d0c8004d326fc002c084800700005c809c121fdc01ea0481c801bc080730301bcf084c8080b5d500a9e0805c08029870034b8801208002690291ec80ca3a35f000080800137034960802408810f7000148800c0dcdc000040800af311a3a8803c0801a21099b40804e0253ec001a0801db705269080061c560400c4022ac40002080737f00855880280ab7f8001e0801aff000fe4802602cd80001c08000c15812c8801808094a50042a8807e080364d0227ac804a07ceb8007e048b6c0006033f80008234ff740032080038b8779d880063bf95c00ae080136d002b1080120805d0500e684800c04aa5c0030080103d08cc74801659da98004408005f30081a08060080038f20dee0802e0fb5140008,
  0x818c7f0001148060092ad5f00000c800e08f9b65000010809c081e0d30001d8802e0874a4700008480420800115291be880fc294240062a080035f08004eb00f295002a08001df03c67880020801837277db4804c070ecc000257ae0800100800119209ad880205d3338001608006b9079c44808408026ef01446c80b00803e23015694803c08007ed003fd48112280818005408067190006c080f0080e7fb0037e0801408024050012f8807808049d3000458805a080db170008748018774a7c000c0803833007b1480540c97ddf000004805a08014bd339c50805e08043eb001c8c801207ca1000680800acf24b840804e0f9e3c004808004c75556ec820e88a5680408080e159000d0880200802fa500122880061451cc001826461c002e807e1000260801591027094800c0805c0b000c948004081eb15000abc806008000b307e2ac804a29b8d0000680b754004e08098290001788006081e707000094801e0511a0005a,
  0x5b9c900030055d30020e092574022a051d40003a0807ed30125ac801202e038000c082b7770002d080620803c4f00bcec80360800e9b1fa5a0802a080082114ce3c8076080082900282080b0080264b04ea4080060cd9aad0000048096b1c83800100800a3d117df880361509e400240bc8a40050281554005e0802669020e08803c0801949052020803808224a5000d70800407ab68005a1caacc01f208006a1003a5081ca0800709004bdc8012048cf800840244f0002a04f55c00280823a8b0012b4804806000c00a4158a1c02be08006c50039f8813008041ab01ed0880c803a028001eccd744003a8f3c880024085dcfd000090808c08030bf00fba88010657c4800500800c6100cb68802e0800443134f348002080567100a85880126cc97400581738d4002cb7967c003a153678006c0803059001c8080480800d2b08223080a2,
  0x801327001ba88014080017b094ca0c0eabbd59401800b8ac85000004832e0808bfd002af0802408000a3030c48803c041bb0001808008e10342c080b40ecd4800ba08070ed00042c824e08075d90035d8801608007372aa0bc804a0fcad8003c08042050004708006080071300a0b480040800d01041a8480321bd4a8001c845d60003c080119b09874880260809805000f148070022d3401dc0858b6d00010c80c0080035504757c8028640d34005404452c00c21d4aa8021408534bb0001e0807a082fb0d00098c80600801127001de4800468dedc005641a77800460484740128bef964014e08016f70e478081f808057ef003bd0801a070b44007c0251dc001408a213d000034803a04459800660800b1500f5f4805c080277f0059b480240802b3100de1c801c08015410fd5b48038163a0c001c1dabf4004408027b30143fc80be0800409080081500511900c2080dbad00043481c2,
  0x126b940048082766100021c806e080016708001c100a4d90040077b3800320800b6502395c80b808021f107c224805404cc2c009e17ff2000b4080314b03e648800acb7ce4000808019db000d9c800c2343bc000a083a8070003488048111558000c08000d3048d80801a06ea640072080089f47fbb880220808fc900bfdc801a0803df301ca30803608008bf01213480480803bb90161fc808a080039700a9a08070080078b002d0080a80823a0d000570802a506004032a0800095080010141e4e9010e0801877054204823a539b9800ea080a46900051c802c08004a90963748060117ee400420803dcf0220d8801c9a03b0005c08024bb009178805e72b48400bca60c9c00703e283c00801dcac4002a481e7000060801d4100841c802a240cd0001e08005abb3b3f4802e08007c90042d8800c080eab9000d2080e6099171700001480042430fc0062080241904d368809c08250870000d08124,
  0x88dee70000a880266f3fc4006634ae600064080011905d2e8800208028bb00088c807608bc26d00001880309ae4f80048096e7f100001880300815695000708801208002ef00df74800c2b659c005a084a249000078815c8e0f5000ecd72c1803c408002e7080051b007ef1002a080029329e1f4802c0801cb5000b0c801803ba6400e2080a6c90006f080cc2717e8000c08000610800313097681001e043e54008a080073700789081040801d350035c880160267b400300802c09032cac801a082df80006131014001e1c6420005250aaa4000c0800a61030f3c805008000a708001af147c05003a080c80300057080300800bfb29e4108014098be8000a080384100056480320807de9001c708018080aa570006a08006081a3f300017c801e0355e8005a083f2930004c48012080020b39a400833608014e70038cc8384080431f002a1c814445884c00040227c40018080005908001751e822d401e08009710b82308006,
  0x4a6a8003a0800ab502a954800cd268ac00420212880128080050300503880ae080260b00064c829e039cf0028224cad403920869a6d00009880060805cd70111ac80160fbb500006080022300a0bc8090080035f029484801a024cb000ac027a38000e080aa3500019480120801fff024788800c080119b07fb40803a0803fd30063548030087663f00003c802a08e299d000018801a05226400160800e2100dae8807a1eee6c00a086802c0062027740003cd31a08005a4578c400520801147005fd08062209af4011ab35bb805520801aa704706c80045fcd8400180807ea70076a4805a080271701291880127aeb6c003c021174009808979150000bc8024294a84004808000ad079fcc8072080014b0386e08126080cf8900059c800a080090700be80800c080006761b5e8803c08004e10782d0804840e120001a08052db0020b4807ca29f0c001e,
  0x2be7800c0647bc800ae0800137047de48158124c04001c049494000c0804c1b0434ac813808014a114f28c8038080658f001e14815c0335e400040800f0d010ca4859c0f6ecc00223000003c5331080120ede0400264d3a40002eddb9d40038080029300611c8084552664000604c42000180e3090001c08001f302b458800e0801021000de4800a30e268017044f168006602cdf400400802b4f001b54805a080189b0d4118800e08001d3027bbc8010080046900bae4801a0851967000128801008010930e48b8803c8093a000180800905255f90803c0976e3300001880bc088ac00210080092b03dea0859a02af74001e456710001208008418a7ed4803a084eea1000078803008028d9038628800c110760000c503e980006922c740066046b90009e08074dd00b53c804608091bb000738806e080549d010bf480161c70a0005c,
  0xb266c004208007bb0053f0804202992400060b39c0001e01b79c000a08005cf00b4f080a2064f2c003e94fc70001267becc00061fc18000540800e8f6f972882460808d8500d0dc857c080618b0041fc806a2362800006045dbc00180801f9d001884806008010e702a3b48002080019100ae8080b40808d5b001b28804c080280007a02c6b40040080442300c2948030dd49e4004408cd4ed000014807c080308500423c806008795f10001a4800c022914004e0816685000bb8800e19b8d4006c3bd944001c0800185012174804ec2e530001e0800bfb0116f4800e5fda5800a203fa0400300805a290011a4801c08b4ac0048081d60b000594803001c05c0008080491f002894800a217e1800062797a4001a081a0a50021e880d222c6940022080a757000180801220855400240384e4003208003d16114708004,
  0x11cd00001a078a040252080023900ef488016070f8c0008061dbc003408152c90007d4802c0800bcb01a14c802811cf64005c41538400220801183001da080740800ddb009f88805808004930299888002080e68d00157c802808240010000b4805c51fcdc0048082ace50005e48004080172707466480062553480078103368024067a4a802d0021f4803f68b9704000e03ba80002408004cd00cf38804e06f41c001e58fae000d008003df1ece408012081418300072c804a0800827007b688052412d34005008030fd00de5c800620eec8002804ff38002608129dd00028480540820efd00013480060aa468000c080089f094250805e279eac000e08000c14ca8b8801808134050001e8802408013c3035000802408005f30424d880be08030b9080d84804a13e7e8002a3cf3ac00300806727001094800a08129310034e0800208008e11567248084,
  0x1e202800200c14f800040800137067800806201aa34007608000a7503bb0805c063908001c12c1e001b201fba403e25502d800321bfd8400420808b130065f0801c073c98003c8b52a000080843793000050801607251c003c0801997015b04809e080017f023690802a058b94002809b2f2700000c81e803f2b4014207c0080074087a70006008011a7000e308022080048bbd3dd48036082662f000060800c0800047080006b18dcf9003008005b3002928802609e6449000014806414481c00a80807e4100750c81a4080024b0074dc800e74f96000420ac37c0048075e54000408018c102481c80240808c810001a4804a0841425000248800638278c004e13508000dc0800685080071300328901463cf734042a08016e1002b9880a4080098f046ae08060080064d01d42080040810391003468800808012b5001bb8801608021e90020dc8038081451f00035c8016,
  0x498fc00c20207680004089501700006080320821a9100013c8078088eb53000034801e080327b00089080b205b98c003c05ec2c03f003ae2400180802429047a3c80440804739013dbc801e0d1f60000a0803029000654800802d19400401050b40012670638008a1720d400aa0803b0302bdf080180933800012080010f31cd9c802808023c90016bc8044080064700890c8090089e4b90000a48052062040002c109678054a087fcc0020080c8e7008464801809a594000a1cbb7000380804e910107e0805ab77e340010080004903a2b480540801387001224801804ba7401d00812365001cb482080cdefc000c080036d080055100de85003c0822f090003cc803604c9f80024080013301d64080060851f1100003c801e5369e80086080e1bb0029748018080821f00031c8138080024101db3c824408003e5080052f00b5a500a4d52a1c00040290640096,
  0x1124d00024a6a2c800380800449004c1880220802813000eac803c080110b001cec8006080050343a490801208262c10009b48002080011900fc58802a091eb3b00003480a01132ec002a9d01a0025401c408002a34ce8c001e0805db902b748803008019970293d8800c081bfd90000b0801c0803bb70129a880a40801bd900bcb080407122f0001a080e22d0025b480040809467001a4c800e08000f1080035501c799003c041f2000600863b9f000220815a0269dc0054082d197000054806608011d7024d38807a080078d003e3c8382173b800120020f40002002bc000018596a100010080089b1a973080b6216b5401d208ba871000060804214f21400320dc648004206c12400649dfecc0014080264b00107c804e08004271e5eb880540804f0700250080280800049104850806608001b102eac480327eb9800060086799f00014080f010b2600054080007f02ff988046,
  0x8109630038b8814c082711f000490807008001c1121b908014080319f0046488072080004f06490c8042188180003a0802f290007d4803803798401180806ca1008ba482be080748d008f7080086fff200048335f90007808006bb1e3160801c08002b3080035501ec4900420803d3700b124800827bfec00280800dd303a704802408131b30001448084863544000c7c8d7400381d37bc007e0aaab004b00802fd100143081a40806a6700294880302383a80070375c78001208d035d000024800c4f59e4000e0800841044e1080a0a3a49000c808008530b092080f039bd80003c0800eed033b6880280800611418e488098080180701970880164d805c000c080c4010002c4800e09d2d39000008804606d5fc000c081389500021c8048d3b1ec00380240ac0016043008010e08000b307aae485f00806bbd000244805a0800d2b0064288004086b38f0001208014080080f63d6288004,
  0x3eeb8008a1240c40016080013700f25880c008037f7017838800808b8580012024d84004008006c5027cb48080080193300580c816c0271bc00900ad02cf00000c807a025648000c0cb86000f60800edb00bbdc809a0828cc900084080ce080363b055b34804203152000c6080067f004ce482c20808c5d000330801a082a48700007480600d3c84006607423000ac080023b4bfd08803c0800c7300fc00805008389b30001a080069297bc00820805921001ef0805408f7a80018082739d000828806e0801387005534800a087a30300013880060856bf900014480a8143cac0056080baa100068080f00e2660013208009ef45a414818a04e168006e0439e400400800c25001974800216ec68008807cc68000e01c49c00100800af109c84c800c0df3bc0042080001d080006b763921011c028e58008e08010c10032f4800608029f3000780803208002e30505dc83ca,
  0x80007f08004eb0246550050080061f00760484548dd3440020080fc0100037c80520801b2f001ad0803008407e70000908096100001f7d202c801a08000a3080031d01cd310078811ac0005408215170000b8800c08024df000b0080400801b250e7d80803e08008bd05371480404045ec0030c98ae4010408002cf0518d4800a08005e718fc7880740a13e0001608125030008ac80bc0570d4001e0802ddf000f4080d808169ff00161081ea080021d02a8c4801e08024a1000a808116080110b0e4d84840c1031940140095c57700002c8142080045d0315d88012234264000c08010690f7fbc80780800c61037bcc8066080144d00aa40802608000c702d44c80544b7aec000622eac0001e02e1bc001808290bf00005c8006080119b001b08805218297c0012080026b24450080626a42f400363305b000460800ffb5b1e44800808008f93aa50c814a08000d304eb6080700803173002dc080c00a314000680831cf7000290800c,
  0x80094f025d20806c08000d30832e8805e01a66400240800745601bfc814a08104210004b0813409f98800465e92e400240805579000f24801a08001d3c578808022081b4190001d48012080087108be78806202696c008a080e90300184080243c3268029e08022e108507482360800b1b2e6490805e0800829007e6c80e404e84c0006080083f13cd4080b6ae12bc0028080044f08cfdc808432e44c00120f8e08002008001f3007888805a0831cd50000ec805a0995da900001080120b1e2c0052080015103a338803e080029301029480f6030200016207bbfc00641d3244009e0260f8016801c6e80052082ed7500009c801e08080410028f8800848fcf8002e08079a300051c80321efcb8002808038e3000648800208015d71318ac814808134d700015c8054080587300093c807a0800f17209368803608263f3000b7481ba08000bf13d148806641925c00320624380046,
  0x80007f08001bb041df100742837d800640800a617e01e0801a080364d000b2c80b208021e9034758802a08000a301e7448066080275f006d088006572454002a1ca1d800b6082577d00037c802e080001310cbc080e0080a9d9008f8086100800a85001aa0826608039a704619c800a0800503007c8080360800a1300444c802a080aa950009c0802c11d2d80006441244003c08095f900594480a603bad80012081a85d00018c803e0931e0900002880220b7894002c51d8ec004c09459c000808001cd03dcf4800a1bf660005a0805f7701f2cc806e0801f7506da30800a03b49c00200ce9cc003608e970002408044450030288004080004f08000b5287101007e08024dd00d25480186ebcbc0072080024b01d0d085a6080430700204c801a27f7d0006406283800360874311000054802c1f5c440078087c5e500013c802e0800565006ee8802a0800175080059f01da25006e0810da50003e880780ff488000c,
  0x800eed01158c80320800b47028cd8807e96dcfc0078080b4dd0028248022291a3800a432daf0001053535000320f202400100800e4b094e84804a12cf08016c08007d31f30e080440802875000988802a0800653002464817e04f4b8023401c6e001440429480354c446d000302c95500002080538f0078d480400bb9ec000208013c3000c08803008010790215c8800601c564002408009590fbd4c801c0804c0100c96c80f20983acd000028800a080a5dd008afc800c080222100f6248002080384700945880600800c892d2af8804008036b9005a18803c08020ed0044d080a40808fad005a8883a80800ab5001af881f8452468020a435a6c00120801567000c1080100803cf10086d080240800397004b788030080c893000768803cae49500024059c280038079018003a080002909813c805a080d9b5003450800e080add1000d9c802e0806193011dd880860f8e24002e,
  0x80085900210080361e8acc005c094ad40012c85778000c0800c6101e820805a6287d4003005b13c0004080024b38835c8080080130d0204f483706d91c401a6028a9804240836e990005d080441376f8004e481b94009a17c3b800240801ab1008d30800c0800ce509fee8803e0809f4300020c804208069a30104a8802a0dfe4400040803aeb001bcc802c0811b55003964802408006410069048004092c593000024801a198e600028171f9000900801633001f5080480b856000da080a28300063480060800a1f005260801008011a50021c08036855f9c000e0952a8001e1256d400d844632c073e08006ad016610804005e530004e080006708000ef031d95007808001670204cc800c081943b00117c8014021244004c08013910235bc800208019a9206f9880640320a0002a034b9c000208016d9035978800a27d80c0006080ba79000ca8804e,
  0x3b498001c1000025782730801e0800fbb017d9c800e08008a50143f8801008036cd009978803c02244000840800089080043f0201490120080095513a1a8800c01f0e002e478e498013e0801c8d0015bc83f447967c00480aa400700000c802a03b850001a031d6c017e048d20006e085c55100018480528604600012acc32c0012066cd8006c075c0000380800eb703a1908004080472f000cd8800202ea2c003c58a944001e08533c300005080180800f43000ee080040b93b80038429d280010080024b042c4880444b598000400b2b0004445cb218051c25d1c000561b042400428286d000c47b4d2800200e813800346b51a0000808011e701fdf0801c081a177001248802a08000bf08000e52204f500020800bb90101c0801e08003131180fc802e16915800260bd9f4000402c76c0014100002b1cb0648016,
  0x80c941008d44801e08012cd3a1c5080100c5e50003c8520d800e40804fcf00213080c0080dd5f0056d0811639622400e8020afc0068041b9c0072080586f00056080a2080096b004edc805e0800b150ac920804ac6fa0400d00800f430079a480cc353b74000617bd58000c080664d000570807a080038b04b0f4807c08012d11ae83c80ea0800a7f001b90805008033070031d0803a08005bf003534806219703800780807a69009598849215fd6c00289c21fc002008005ad020f6c80520800125080016702163100420812f4900330c803c0800d1f0021cc800e08000ef02207880c408005f3010fb08146080bc990005448096080024b02c9c8801c0fa08000620334dc0030207afc004c0802285008004802c0800e214df20c800a08005e704d178800e03f794001c873b4c011a4d56b000600ea4b0002a08002d719959c802002e30c003a08005b30028c880360810549000ccc801a,
  0x8935890000b4800c0801b2300dfec802a082e42100009080e6137c2c00760800ad90018a8809e0805cf90007948016083119f0001508030278490004a4d07f401720800139142bd88108080002508001b107042904560805a29000534801801ff8c0098081630700029c8072083fba70002d8802208cafc0008731fa4002a080011903ab5080280801c550d9200800c4e12a8008c2bc4f000240800e273017688048096f58002a0800d134f92ac8012080038b04eb80806c470f680036080594d00ef54800ab16fa8001208000b5080017501e7a502d8b62f4c019c0806ff700216c803e2cc260000411080800cc0801fb505d30080306bbf20000808c379d000070801ea01d940048326dc40018080004f234cac80b8080889101326c80ce095c38009008147bf0009b880ba0617e4023e080b993002988805a0800595019b6c80320801ebb06ede0802808008db0f7a10801449ead8001e,
  0x8000e508001070746a5038e43c0f80038080042d101a0880300800ffb0aa0d8809a116ab40012032820011049ec400132080089b00884c8084d2f08c00180a37a40094080d94f0037a4802a05938800e408025ab00ada0808401acb800180800d3d4eecb8805c3d987000360803d3f00083c806a1a44b000a8cf222001d60495a4004660c7f801640820897000160843e085b4c0018078134000a08001f70082e0803808006df1d9cf080043168780080244c2800060805a130029bc80423883880024077a10008203a50c000201dfa8007e08095bd000d2480fa08013f30d04888038080061700e6a8800a31a7e4009072060c002a080017b04cfe0800814eeb000222e72bc002a0c03a80030062c88001224093c002c0805a4d01723480103e27f400682aa4b4002e08054df014eb0805a,
  0x487780082831ad402840802f05000ca480e8047f7c012e3f4b5000063ade3403900ba1e400ee0800871003ee88060080fd0d0019088050080008304688880060801f97141a5480300800fd105f6ec8022082008000616d304004a084e0f50003b880a0080026907c1b8801203276c008c0800d3d0027c4801210e248000438511000960801bbf01f31481c4083b3330003a4811e08012b31b3f00802a08039230011ac81ce0809da900051083780801421006960823a56ff3400020805cd10030c8806c08000971ebfb080121051940012036ea80070080013d016d28800208020b100658c80160bcb68001e8d297c000801bcac00120801c81003c28801e08005570800773002bad000c0e3e3c002ad0a9e0006c08058d50004e8807608001c907317c8002932458003a0800a7f01002c80141b1ebc0048dcf7540010080394d0014c4800c080004908002930b52fd0248,
  0x80249b0169388008080004704fda880c0080020b780f08808a7418b400a20800517915e9080280800067080015d1a2501003808497810000b08048276a000016095afc0038080012504b56c800c273cc4000c0cf84400761421e800724a1da40078068dcc00081b544c0016080074f006ee880720800233193914801a081e44b0000e0802208056750003b4806608000471fa6d0804e0af20c01aa06576004560800907023a9c8242080060dcc38308028080074b090ea0803c080325d00ac38800620bb84002c080098500ee1c8066378b48004630d8b4004edb99f00002059f44007e3a4d50001e110a9400161dce0800927bf884000a069990007204cf74002608000e97c60008018c8f9f0005802916000020800ec31cd5dc80060caf3000de0ed7340024081cfe5001afc800676a900003a09fe55700000c8002,
  0x81fb0b000158806c5ed350001c09261c900001881ee086830b0000f4804e037d200106316d7c039e01eec801aed7cab4002c08031c700124480120800551008fc08034080675b00049880746e40d000a607bf3c00ec58dc5c0054085c543000134801208001c902ea00803008002a18eca6080160802c09031464802608006110297e880461893cc001e055aa0000808016f9016eb08034080051500958880a470b86000ba08001b701d72c8108ab367c0010080496d000474800c061e0c004204d46000060a4a6c00080288ec001c080727f01b954806869c46402c20800233042f1880bc0435400052050c1c04440800dcd01650c805c08238a900065c802e106800002a080008938ce2c8044080be07000154803c039904009a340b78001e24e7840044080025f007a5c8066b03a280004080082702e5608006080063d4697ac804e,
  0x805999007db480c00268fc001c08000291b65ac806808572d100020c80280829a0100033c801a0800427080043f005bb90004080035500b160803c0806539006bb880384d76280076080107b001a1c80d4d5b95c00165ad8a80024080467900297080200800cb56c04d08016080d24700243c8014188504006c3815e4005e073ae80012080037700df2c809e08005fb483758805e1966a4002404499400260eb748001053938800ba08198f50005dc80200329cc00dc080993100087c808c01d21c0012875410004008005c90e66d080fe294e6c014208000250800089512bb1016805118002460800577124794832a08026530030608026847dbc00360545c8001e028304007c1cef84001e195c48002c08002c5197de0806c066ff8001c0c9030006e0d8d64004cd4460c001a08001fd0c140880342d7500003202a22c005a,
  0x1d61540026080029503a0a0800408def1900001880440b00900078080109d04b6e0823210fdf40056dd1f1000340808b91007f0882600801a2f00a14884000803c5b0178f880440889a0001e080e525002224802a0838dc50000b080600803ca705b030801008000f113f7d080060801087001dc48012080123700138080502f97a000d20838f7d00007c80220580680048081ac0f00019880620800071080011b06504500706b1f540032031ee0000404e558000c0800c5b1485c080180800bfb0614d080080804283052c0080c40e347800f20a0752d000014801c080026b00794480786bd66c002401ff44001a41249000540b5034100000882c4080f257001ac0834e0800aab2ed9ec802e1afda800540800043080008b392fa1002a04257c00300802be703ea84802408053950002f4801e02650800240800641009ba0802a0804d05005d3c80e6080a22900b4808070080edf50034e0804e0801a9314e98c8008,
  0x84c73400240800511005554803408001df0258b48072022140000e05392c00a004e9cc019a08026810e43d080b4081d51b0010588064080028106cf008068154db000460804f91013c7480600a1a2401500800af130ad1c8050060e2c00220280e00020d080e000c008000a3c030208184080160905188880207a4808002a08004bd326a14809404e90c00980851b40262026ce800384c907800540860c050001d0800601ccb40016090b58004e17a0fc0048057a2c002601afe0000c7c7cd80076080047f02aa44811a0800be9025638818208092ab0091fc80d6080017f0577f884100b43a21000008801c0800a7b021de080140942985000028800c08025f70012a080e4080374f0019288052080217d098244802a0269a000fe080040f038134805209c54000f00826e0000c0800bb71dbe18801e080110b0783cc80201742140010,
  0x25a670002c765068001c07548000920c571470000048006080044907ad7080c65425c4002a08090e900079080b808010b137170082ee0853555000054800e0808851007c78803c08123d90012b0802a080034700dc9480240853cc00520e049000269a180c002213a640002c1fb368002e080019105406c801a08001e712d38883b80800071080010d0d3d5901e00800a99009888800c08021590010b0805608011d100b7ac8012058dc00046026394009c0b0a84009e080136901b4c080e808001c105a9f081202a6870008c08110c3000788810c055c8000bc05dda800ae23b4e400760800fd30f1a4080081114f0009609b989b00001c800ab3427000020809b4500d534804601f4a0003c04f6c800c25d6854007e080118101eb18820801bdc800f25ddf840256148ae8000c080009501bf90804808077ad00192080240820cdb0000788002,
  0x4667800fc080046300fcb080126f4a5c007678b400000ec2ba0c003a080247910bf90801e48cf6c000808055f300d91c803032e9f4000c08000f108001d30118650016080002b08000e308aa8100380806d0f00c3108082902ea400380844de90000f4801e0800239313fa0807e08305150001cc80a00823a9d0003848018080032b023ea480623c647000420228dc0004087ce35000174804ebec2d80026080154902bd44841408ca440328080c487005d84817c085c68d00017c80c055a32400640800805001ddc800c0811617001d64800e049fd0005408021d7000a58802808019151b07c8804e080010d0aedbc802c55dd140018b2c00c000cb1029c0022080493d033c18801203b0340006158988003c0801d9f0f243080364b2f34002a080064908b230806e2d652401964be08804560804eb30170348026080115f006d7080180807bfd00e6c08010af5f600048,
  0x36750005a080013901fd34801a081e7ed000118800c080011901c370801c08041ef00a93880480802d9d017d48825ad0b3d40054080224f072cbc801e15ae1000706335d0009845d0c00058080229d107d9081e2080457d00e7d480d20803e0f00baf8837c08001f7080028d07065100140802d61001588805a0c91fc00780eb304000608001b7014168805e0898bb700005480120800373080047f012b59000c08006230137a0801a04bd840018080010101a5e4804c0d122c001e08d4ca50000788018080009d080026509b299005a02d69c005a2000003a21770c0124f23fc00480803aa5033ef4801a080046908005d1007af9001608005db28f41c806608070c70114f0802c309e7800480825cd90002f8808e03a68c020608028f7000820807c0826ebd000a9885b20837a090000e4803cc4bb7c004208015cd003dc8801a08008f903fe248028081056b00045c80180812db70000cc800c080163d000d5c8008085bd4001808008510077fc805a,
  0x82d3eb000194814a0213e8012c080005914ab00803a6780cc000c0545dc005a0807eb900024080ce0805e8500abac8036ce2ec8010605466c010a2e14680022816d440006080285d001248802c080163d000c10802808c29510000608026084cb6500040c801002e0ec003608016af04b198803c08001c1149bb0800c0803c85000408808a080006d08000fb0233650030155d9c03020256c00034081a0990005b8807e0347dc0032021b080048083f9230001b88070115ea8003e080038f7375f484843aa124000e13ea780010080008b0f57a8800c0510f000320803bb9001ab48006580540000c080198100363880580829f1b0000a880e603baac00d8083dfdf00019c810c08000b314291480ba046ef00048080397d033360808408017f3001a8880ec02c90000660800175014adc805e081678100019880300801c13000e28806e19838c00ca1a14f8003c,
  0xd066ac003c876c44000a0809301000a208006500fdc006e0cdf780028664d880002080706300158c801e05f4680064a7d2a0006008001a308f2e0802c64c538005a04f78c006a9635400024080017f0467e8803008eef1900001883f00262c800860800f6b02e8dc80d6635b8001e051f6c001e008014bd030f00817408013451a9b6880a20956ea500000c80089ff4fc002a033f10001213fc7c004e08026b30c2b10802a0803347043774800a0800133014b68800212158c00b4080026b087ac4801e08026590040a0800a02cebc005cada4c400120800eed00a6d0803a53d75c005c084339d0000a480300802fb3074c5c801e0800dd300bd3880540800e3502d2c080460d88ac0060081a73b00099c8068074534027447e86c00f206f6c800cc0800293015c4080221273bc006e0477e000160802597005d248044,
  0xc84034007eaf93d800180802fd100b498802e08003b3003ef4806608007e1007f8080f21fe3a404fc08278a50007d48032170240002e02558400300802c39062a5480240800e1d016fd4801e08106eb002100802408016bd004ff8800608378400a4080031d02017c80120800a7b0c9340802803e43000800800d4f00a7308004019f980050082577100015880cc03a670006a0467f400f6080360700375080c803bba00012602f8c00240800c9d007a2c8004072b04000c9a4afc000c0800905090d8c804415406400361bae38004071686800680803dc1000a1880300803c4303a3b880fa080109d03a23c84e00e058c00b4a512e40014023d64005a071d2000a20803a1f00085c819208021e5002368801608000c50ccabc800605d48000021e0f74003a7bc528005c14ea90002a0b25440090080047f2dd4d480d8,
  0x805eb7000564806e083ecef00041080220a146c004e298c50002437348802c015ce1800880cf1c8000c08021d70fea60801e0800a7500d50c80367ba038000e08567490001ac80247faedc0022080863f000210803c080014b08003a101606900060800cb304db2c80180800df374b494800e08009f54c5940808a0800059080010f04d13500043dbe34003203e9c000400800ef9052ec0807a06d4fc004e085b1db0002f0804603e8ec009c0806f4d0109d4806e1a3710011e08076b5003ad4800e0207c800ba0800f470047cc801c0801843002c0483ae08000c501527081100828b43000430802a080a0db0004dc809008b54db000034807008000b5032eec802a457b780030080151f004a888020326f0800125f80ac00d60800029080033d0818290014080090503ac90804e4b635c00700babc40012a21bf0001e08011d100531c8048962d9c007834682401be08e02190000288192,
  0x81e64d001a8c8030080808d017674805808057130045b4802ace67600054081f29b000228803215d0b400941d184c0104080810d003be481020801a690d39a080360809841004b2c802e08012c1000d98810e55800c004e08007730166e0802c0800d2b4dda48802ad88f6c006a097c200018090bd000ea8dd4f4049809ed24300000c80120805f63000d088026082bd890002448034b5cfbc001e0800565019428803808103210001288018080096b0024f8802e94fa7c005408004e10044dc800c0801e0701ed4481b60800593053d3080120808bfd00a794801408415db000154801608005b3004f0880262dd4bc004e15b59001b40817b7f00010880ce0802519003c8c800c43636c006a080ac7f0094e0800e08002f908004b1015eed005a511e100048078580009c17b0d800040800fad2c3f4080601000053378480801217dc6c00ae085231b00030081e20fc05c034608052930003908012,
  0x6861c00a201e7080048080035908003710080590044080055d018010803408003550ee218800c080340f008b50806e0cb974001e13ece8001e27dbf4003c026d8c003c0800a930f77b483006d48840066cd768000e40809c5f000298801618912c00060800bcb019c80802a237b94003008003e500fd5c80cc07edd4010e33f31800e60800577447a9c8276080006b0ef86080b2081c045001044801a0268580034080031d00d3e0807a08001af080032b02e125001011aec400240800e7509edb4801a080021d080025705d2f10064080038f09ee0880320801c4f0100cc802a2744b0009618febc007e69ecc8025063eb3800900918d800800801fa50ca258801601b2ac0018050b44006e083aa0300031080646dcf380042098e65d00000c800e080d8110043e8802e0e97fc00260806caf006a6080100800067033300811a0801afb00549c800e75949001b6,
  0x8bcbdb000014813005525400081efc7400100a4ea400020801237004a608030894800000c0800ce5015248800a0511bc0068972b6c021a0800f250047d081fa09c958300001c8114536df401980ba4237000004812a042f90002007e9b001840803b2d00052880263be9ac005a0801b470035188016022164001408f7505000014800a03e580002a0806ef9000d74803c04e63c00c602041800123942e400420812c6b00018080381a1a3000de0809c9700612482fe1d02c8003808016c30ff6e880302923e8000a080023b03150c803c90c7a4015008000c108006f70158ad0092db1468001c080065503ae008048080052f003db08006a04f4c0018080245f014b44802c08075f5002254807c9c6fcc000808001af062a5c80be08c9880050cf6818034808006850033688136080187100119480320229e8003c146360003a,
  0x80069d78ea9c80300421d40050082498500055c8010080130d000fcc803222707800066bbd540036025d8001b41e64c80216080156b001d7c81800802fdd0064448414d90884000208017a51fa2408012272c8c0058080150b16524c8066060de000bc0800d5567c4388012084ac210000c4807c025adc002406ea5400740803d2100264480180800119080033d01063500060337a00012080296902126c801c05321400020800fe901a6c08028080370100cc30801a20392c00280b997c0002080083312252880960804c0d003944802214b78800ec0b9aa001b0b005c002c8089d30034208009eb0036b4816408071630002a480100807e35003b4c802c0878be10001348004081165f0000e4802c0801a2113052c8028082c4970004a4804208026cb003288800208000b31d3abc813008000592d8b2c80120807ded003150802a08a49c900006c800e028340002e035f1c0038,
  0x802803036998800c080245f03ff50803a12285c003608003f104527083bc0859eeb0000c88214051c30002a082cd8b00018c8132270fd800b4bdb910000208003f1008644804e0750d00030080042d10b0708018080036d00e020801e08006557a1d3c800a08008290141f0803e65ea2c00101ad7a4000208082bd000ad0800c0b7748003027e8d800c6576b9c00280804ea1004fec800208013490db9b8806426cbb0003c047c28008a0807385014d8480a20806997004200811a080119b192f84859c08072f5000adc809408112990000fc806602ce2000c2c1020400103e0184002c394f6c004208000e528a1e0803a0fb82c00ea08013f90020288002080661d00e104804e0810c87002188801c080363700c300801408005cf0150b8801e2c2b9400300ee9fc0016036330008601c4cc003601f808003c1d2de0002a0801069003a848028,
  0x1e70d4009c432ffc000e10000a30c8600805e080071f00888c805a0800f4d02fc70803c0813fcd0002e8802a573a7400620817ec300110080b20800c412cf2a4805408079d500654c800e3219380016080201d020454801208008dd0e4d388054102120002610462c00041bde6c00140818d69001ffc8012080011b080033705c841002e0833b63000054800c0801e8f07722c80980876740138080042d00537481ea0800151080055100b32900bc0804c0f0396e0820483f8e801f008040210003788206080061105258c803a100004f0a92188032096703b000014800a080066510b300805c01e32800be08060cd0013a4801e08012b30705f08024080337f093b2880022a7b6400120800095080023b0701e10004080300100f888803e075afc009a01d598005402d5400192082cc350004d4801a081378d0000c880840808be1001520802e5141640074dddf1c001ed254a0008208021fb003b94806280f39800a8,
  0x80112d14b998808a0803c9700495c805a083d5fb0000f0806c08001e7022ab8803609a436d00000c803031fd9400080800d210027348046080277f0745b080780805e0d0188a080b0080002906b2c081cc08007ed00397880065f40240012080296f00fa6880ec0a0720000a08001bb0f0f2480bc17b61c0012080058f002d50801217dcec0004021dd4001e0800223006ca8802a080034706546c8102249f9001e8272ea000a24fcb1402324981c800900374b80006080055d00ebd48086318400002a08798d10001548046104460017608038c500b8e480ee01d2c8001a1b9a8400460800fb522d2c88014080040f00a03080166a377c002608156f500225881380366c80346d9179c004a0a5f6d300000880ac3ee110009c080169319b798802c0800167018b808010a1b260001209286cf000024803808001a54c7fcc8114080491f000cbc830608004931eb0788022,
  0x821899000dac801202060800060800d4f265e648018054e2c00607b557c00b808003a9019134806e34a3300022a07934002466e0ac00560800e3b22e6c880ea0db9c40208081b655000d2c801e213648004203093c001a0800a7f0422c08004389838002c0805b67002360802a73a71c059a18ce080072080294700067480100803e770032ac80120808ee700dcb0801208011d10121ec80121c5588001e080075103df8c804204c818001e40d6dc004408007cd034414807601ccc8005a080033707667480900801537018e04804a0813f25003d1080424458d400283e5cd4007409641bf00001480ac0586a4017a234d0800f20be8b01000004807808000c1080019904819d0084c52304003c0802a250216f4802e080059911d6188054094a1000321e433c01c80800fa1014924837208124450009b8806c2800005d27b80801608016ed005e5c801e,
  0x2c2354003c02372c002e08038cf04f158803c0800dff54ce10801e3c5cdc001a16bd6001360bf2440078158874000e26808800340800bcf002d008158c0d630013e08002bd22ff7c803c080457f001c5480060806c5f0092f0802208005cb01517480320f2db801fc0325500048080310902e020831e082948900012c802c460de4003a08027d10398e880080c1e08004808001a301f4f88006069844006a080038b01789880724a38bc001401e11c00401a757c00420800f070ae738800e0c41fc004808009d900790c803a292d5800ba1310f40014080112d2faacc80480804789003214804e0de9a0000a0800e2f22be648248042184028c0804d270003b48032080006704b080803a080085100d9148048077964004e14fe200038080269f0532d0801011655000ae080762d000ef48018080122b000f0c8008083137f0004c4803c,
  0x8dc74500001480520803cf104f788801e081b389000354800808024af033e1480580dc944005c0800e8f04aac4801e08008c3004ad880a20801f0d013aa4807e0f6c68000608d602500007c829808004bd00435c80360818a5d000ab0800208109db0030148006080ad8100082080640800ffd0150188068080136d03041880282d2d4800620804c4b000e5c808a6d7ea000b40801619001dd8826a4b5c8c0228080271700adfc80180802a83008e3480462e1448003208b0dc006a08004cd00db6080540bc4480006100001108000493b7a2d002a1cccc80012080098502e3ec805408004459c4fd4806c6bb08c017c08001af0eecf4822e08005d1c96b20801e0800133d3adec804e1d5bb80070947e38000c233f10000c0809d6100085880269344bc00280803f8b002394804808006112ebf54807e58953000840380280078368ce800661695fc028e0800bb90015f080242df6a80026,
  0xcd1388002a0802add0017dc8042835ec000b408008ad023ce8802013503800160804e9b00165c80207c2164000a08032f9007458801e080041b0102e4801208011470774d88014055330001c08019ed027678803c09132000540445f8001ea247c40042393348003c080008b0800241048a810072080003b1907ac800e0800751009e8080180839601000070802a09abe6700001c800a2155c8001467964000720ca1e69000004810608001c900e5b083f68efe84004408001cd0290b48366080398b00b11080282ab1c0002408090c100022880020808df700b0a480664cb8d800240d0760000c0800083080008bb4e85900120808e010022e4803c080130d144c348016a52d0000780554100026080062b016214807e08025f70ad578802e03f9e4003c3539dc006c0e5a64002408002510f2f4c80360813d8d000c1880140800527084f40801e01e8b4000a0802f45039bd08002,
  0x80023b0b6d6c80300a70c4003c08184a90000fc80060800329283e188018065b38001e146724003e048bb000220800f59001704803c1157ac0014346c5400840eea84012008036b903145480f4080172300f2dc80080e8f6c001e0800d8d0273d080f005447000667eb39c003408001fd0800239024385031208013ed05e99884080800c83016848806e04021c001608036350009c0800808005e7071810800c04401800100800dc70751988080187ac8000c6444200004032cb8003808210290012e8801c22cd70002c08027e300e978804e080005911e75c80300800481a7bd148040080142121225c80561c9ab000ac02abe8008408008bd00ced08104080abdd00a568813208091f90054d480c00801ef701249480225608e000e00b94e0018c0e29e805d62a6e0c002e19c5c000800801df90009408012080156b002abc8034059fac004e,
  0x80a175005660804c01a808000808021a1001b68801c08000c7645b4080140803be3069488804072b9b80042084954011a494d600042034adc01d6080076d2009b0804008002410072308146082d39b0001ac81ae71224803c6080f38f000594801a08025f90f3688800c080bea9000670800608041b70021a4801608331db000078800e06266c003c080768b006b148010da145c001e01aa18005008007bb0042b8805e814974002c085253100002c808e080263b089328804a0845ac100004c80be0800f5b079038801a08035e7040fc4812c08137c30009ec8064080c0d30006cc804e043518003268186c0028081ba13000204801a02fd70009442d06800780806d25000798801a080db2300091c840208008ad6f2a408004547cc800320803c3500133c80b808041f30128348006085a133000288801408071870077f080340800287080069d006c490296b451c40024080b21f005a5c8022080a7d1005a30802a,
  0x8004e100aac0808aa8ebfc00280800137207c5480b608033350004d0811808000e5a434c0801e1ab14c00420804f09000600801a08917c0004094f2c000c080130700792c80d40801e950ff314809c7fbefc03361027a003cc084115b000178809c08068ed003490801603c30c000e080007108001b70e1bc9001808003551c497880540800dab0091308016080433701e9b48042080002b79eb4080181f48b000180409e0001808001c104b5d0810e0800557ba01ec80140b279c002815783c000608044c90015f080240838639000048800603e10c000e03952000280331b0006208002873832dc804c08012473180b4809808049030217dc82b644a3a8022a38edec01ce39230801a26bda4400de0801931005e3880087958a8001e2dba1c0052082fff50008e880200800d0373173880280803b81003948800608a25b900006c806801cc8400c60805bb1005f008030,
  0x800977148d7c807211c568003888b008000ac17a3c003c20a954007a080cedd0040a881b608472d30002e4852208081af0002d88198678a78006a6f1ee4001edb6468000c0801391001e008018264ff0003292aebc00066807e00030047b0000cca727c8001c022290002a032de4004e08002d700ec40803e0b7b637000004806608052c7000bd880040800067039ff0800c01d178003c0800a8b015ae080960800251080038b019dad00020e4050003008008690560908040461f1000060800ac11be34c80127dc9a000cc08adc80026081540100215c8046adacf007ac08021970022e880a008033d3000e2880302e762800500800751013be88010080022d00c588800208b3a4d000014800c08005db003314803408290d7000b34800e12bf7800220800fbb00b10c801208000c504c770800e080043f00bf24802206a0b00048b964000020,
  0x365b340016278c8800c62285ac003208006df09a2f8800a39429c004808001e725f5e4806c02aa2c00060974d000303213f000780a470000140a2e5d100000880288e6e180006082f28100051c803604b3900050356170010207d654004e2ce5d00022084dc5d00020480420800e1d0489d8802a0800199042b1c803008433790002ac8018080099b057c0c805a0800013556710803ed8640c001c38d7d400140801e3d0904dc84381d27cc0016157ff80006086668b0000b48026091494d00002080ea080673f0021f48046080615b0018c080c6054984001208278db000090800c1deae8003c080001f08000e3087001003e01b94401024265800034180000d8cbcc8801203636c004e25714800020800ef94904bc801c079ac40108023afc002415c2c400246a6f2c00181bf9b400ce080003d0e4f10806a,
  0x801bd70fb1888276024a6c05b008008db65bc148006080727f00480080420812f97000564800208d4cd7000038800a2b2ffc0066d9f848001403e4100024082f9e300011880043bf5e0001a10d7f4009008033a306bffc8088082eebb000294806e0800edb0c98608028080480b0285f0800c0459d80012034cec0012038970000e0808d0b000d6480a2081afbf000790813c081002b002d7881402c3a58004808011fb000d1881900c2dd8010a07468c042405c37c001808001b702520c8020393c74003c340334000a3513f0004e08001df042ec48042080061704f53080480812785001fe080185bf170001a07a1340016080062f002a90801e080464501dbbc802a080285d028200803847e550003098bc1000ba076f2400120d53580088351d9802ea476f74025e080009d0c9fb880e4197e30000608012b3001d0c8018,
  0x4c4ac00054080166901e858801e54fdec00080826a3d0003ac801c080e1590001d480205f7e2c033c7c1ca4032e08000610d2600808a283494002a0803d9700268880140801d39000ef0803018ff1000040821bc30000d8807808006b9016998802c0819c3d00194080283459f000fe08131ed00029c802a080092f0049a0810c236ad8009871b4f80004080ee49006990801a081c6c700169c8030082998f00011c80ca62bae8002608036bb000544808a080011972995880be15a554005ad8ff18009029dbe800fe01db0c026408041cb005a8c81da8df38000b208307ed0000cc8026080675100037080942956c8003c72633000380819ab1001340806c082060f0006f88034076f8000240dcde8003c08000fb01eb40803656d99c001806fbdc0048041eec008001dcb4000c080a91b0045748096080281300221080460329c400b6,
  0x84f24100004481240832a400180800757004e9c800608870170000608012081b8930000cc80c8080017509affc80129349280012080e1bf00016c82a0080be9f0090ec831006371400125b67a0013e06048c0108c002dc0012b07d50000808009f50051e0807008000ad0800119019d41000808003b31bc650807608004fd00dbb4800e0800209191de8800a080606b000624803008002410800359007ced002c03dcdc001e080b01b0012a0801c0800445014b08807408adc710000808042786b1401f20802e7903c05882da080690b00bbec840eb6c35801c408042910022c08028080078b022e308008080002508000350d3d61000408007cd037008802c08001332533008016080642b00030c804e0800029080006d1061b90014080063d0041b0804c5077c80056167984007808000e5080014b03fcdd00123b33680046a695e4000c050154004a0800337011d8080a608003b90083f4804408002a50074b480ba02a158001008002090c5328806c,
  0xcbc50000a08002390e18acc04e080009508000a30aa221008c0820d11000f8880049612000344081f59d00042880bacd9694023a080150501b0b0801c08538bb0000a8800c0848400006169824002a0838a91000360801a03a12c002803c8f40038afdecc00640800fb3003c248056089f57b00002880720800cfb24367c802209db30002a028014007803276c014c030c0400b2222450006208008292e484c802a0806ae7000a2880c6080008b0498c4803406a46400540800ac108a27c801407c37c00724e3b500034022a88002008175130008c8803408008bd01c8c0806e8951b404b40800a6f15a04480ec080045d028544810008007c3001f2c806c08c19c002a080156b001f68800e08010af00308c8018081dab30000a480a680676000260800c2f00461c800a080058f095700804209b9c4900000c805c081e61f00008c805a846f70000cbd2dc8014a,
  0xb9822800120801537001ffc801008012af002fac80864c811800786fca2800a20800e35003854808e01a628014c082a6730007f08120151d30001208007e11cb31c80220639a8003801bb9803c03c7cd800a030000054e7ae8800c08077e1005400808485a118010208002d7028e54808c0803517001b8c801008003130ba45c800e08011c50e80a080820a8dbfd00000c803061a9f40086148210000a08020ed0021cc803c70bc6c0026261e38002a02665c000402c544001438f45c007808024290066348010080013d4fd6dc808a0813c8700189080d4080095f03af8880fa0310bc00ce18000072bbf38824c0800977040b20805202009400bc62e7a4001803d1b4002e0b5c38004804e5e8003c0803c5b016cb080a84c97a0000ec5b61c005a07db70001c0561a800d40804a1d006d7080280256e00008,
  0x804adb00082880508d3968002e0842ff700021c801201d32800a276aa84006e08038d70111e8806408007cd0026708068088722d000040839408001d33b0268811c08b22470000208006026f5c0016105f480020080a28b000238802e133ecc003608001852ac36080241a2728000c0804541004bc080387475300078080029300dd20802208008bd5bd64c80320a73a6300000880460800cb9001bfc803872fbcc01961ab59001b808000bf3561e0802208021490066cc80ae75f48000c86607700094045858003c08000c5043cb0800c130d2803a808001752865d88090080402b01fc3880080800acf001798800c9884e000300817b670001408058080bde3000270803808000e908005810324e10028080122b0010508026cced6400066a985800fa0831c4300009c801e08007c38a75a8804a52add40012080543b01cd9080120d8ca4002408002c500efbc802804f5e40056,
  0x800c0b160ad08020064b500052080775900170480ec929794005e080094f3e75588012080018501e1ec80240890725000024809678156000020810d27000104801607fc50002a08022db037f5c8006080003b080010124ab31001e05157c004453e16c0010081942f002484808a0c5898008a3101dc00120800fd90be0e0802a0801ce1008f34801e096a50002a02e95c00120db5880048489be8000c08000e9039e708128080002f1692208016271374010e0800d7900ac38800208e04df00005c80b808004ff336234800608b597b000018802606e644003a065a18000808004cd0265b880820e387400c206e080027c080103f06ec68810635910c0044170d8c0160353c3401041568b4000408000e34f87d4801410f8d400cc0825fc90001dc83701ca904002401b78c00260804505001150800c08b1f89000038801c080042d1d5b608084,
  0x805c330005dc802a080065b00b17880382eff88003c0803e2f00077080040800053080045d0641590026080009d080015b016bad003608183f50002f08054080f96100033880641be6a0007a1bb32c001c060114002481a1c4002c080007108002c5032af5003c08a1b87000094800ad03ae8008408098cf00168084ee089fe9900001c81fc0802f750ac134816802153400182f9d6c002608003a12d45208016056afc000e154328002837351800020805633002a1c8058080061701c53c80501b47ec00720291b000a8176740003408000f13757688038080405d00cc988010878f28006816d3c8000605d64400540a0cb40112080040f010aa0807a9f870400c6080004714b8e080340800709029cb880b4076d7000da184c240066198550004c05ee4800081038b803c6080016f0250548150522e5c001c080145922ba7480020800da307b3408028,
  0x801acf0114a8805008000c51e15888022080040700d65c8026212258000aa7e73400c8080229f094f348048284edc01740a71bc00f6060040005208000830800859029e2d00a24930f802120513bc045a08502bd000180802a0fed6c0054896b1400060800d3d0017e88062024e24000a206d60002a8f8eb4000808020e7000e5480ae0881d81000160805a08022a30ed7e4801c080f2f900021c800801d4a40004095a4d100000c803208059ff0074a8806c08000670d8d608034067d28001401ae30005808146650001e0802a0803ab70063e4805c0fb7940036563198002a14961403a208001b708004a9015c71001835c4a004f00305400018081767d00015080b408001cd01b4f88020092f080010356448000203a5a4004c1017fc0092080dd35001e38801e02de2c001c08039910024fc804e05b428000c08002f56ae120808a,
  0x5f21100020080008302aad080041ae5180006087a7cb00003c802c0bb09c0028080179f00e724800808645bf00014c804e34fb98002223961c003c080087107eef4800e0824f0007e08016db009b9c85a6080ee09000118819c8ad4d00084a45ba8001a08006113948c4810208fac3700001080b8080017b0545a0800608003472227a4800ebd339800ac080119b00cf60806055e7e0001e9bd0840018c31fec00141a75e4002819ebac00300bf4e4004e080002f27fd808018a5453000a408002ab0af3d8800c044110005203e19c007401cd8c002401f624005e8effe0004808000ef03507082062d8d3400ac08018d9007a1c82be086d1e70000308050080043f16c31081b4254aa802ea0800935024844802e083026500025880120219cc0036053028005c0820c45000110804206a3c4000c0805c51002824802e,
  0x79c9c005408001d30a7674801002a26400c80801f4901af9c818c0af9cc00c420a9cc02300e57a404b0080c5a7005b7c804e080380500a0e880220802fdd002f4c804e23e3f80018870ee800080896c07000038800c0800239060af080400802653072e108032080128f10117c800a15b2f80084081ab000620a51dc0016080033b0c8640802008000d30c4a80803408002c501daa8801e08008cb7a388c80561000047143570803a080df01000e04808c09f884005e080401b015678800c46a0700012080094900246c803c9c951c0026080013d097018801c080015d73c590804a080a1ad008e34829225f008008a0871ec060e11a93800100ae708009007b498000c0800089023550801207797c003e65f45000a298ece4004e47df10001e092ecff000014801c04500c001e0800599350c4080320db21400041fef9c0042,
  0x641da000060805dad000424806608403cf000058801001f39800060802527000ef480ce080035f1237c0806408009a3020e68802a435e640024046a3400502ca8cc006ac0961800ae1e44dc010808058f1006f9c804408019fd00887c80180935c8300002c8012081f26d00166080120846ac00120800a3d050e788040afbb280032080283105027c822617308805880e9e6800920f877c0012082dd670000708058080002f0c4fe0800c08001df09b448800808000838a5e588018030298005487fa60002408058a90008f8806c17ba80001e08010af00353c801208044530006e0801e20795c002231cf200018115470001808020fb05bbc0800808480790000508016080078b00fbdc80082555e40048080095f03a904801e0a90180034080d559003cc0800808385970001d08006080023301c43c800c087efbb0000dc804002ba7c000893ef8c0060,
  0x8003055fcd3080ba080c64f000324800808038e302da848012220b2800300811ba5000d888006080274d022c9480ee02a900005c08008512888788024080060d0a2800800a09c93c0014080230301fd74800c080011900ce7482e2080072758419880c0751dc8051605c36c003008028df00a64c802e1000043081180801808000bf01a5b08048c66cc00006080002f25d6048002619430001208179f500123480dc08008530396fc801208000830549f0801a091bc4001c0800fa7018cb480660800133028308804208001d300cd14802a1030e0004221b97c00480f567c002c03059c00040868195000144803608001cd009b40800c427d280012082fabb00008480243b0eec00380801b25013354813208287750002a880be088e8ad00012c80d403658c003439c1bc007202803801a03c06f80400d00a28002a08a427b00003c80960800647080064d0028c90014b9ccb00018,
  0x81449d0004f080a60800e4b0010bc800e0800481003de8802e0a5141300000c802a0800d0303649880089d8358000408004e10106e08020032c60000a1851cc006c080061100dfa480060817585001908802a21c5dc00780e67e4000e083439f000068804e0800b9900662c80241d9d1c00062e140800540801645003290800a0a6184b00000c807a08000e90800335041939004e046eac0046080e0950006008014139ee80060361b2800589b0bf801dc071ab001065d224405cc1f0aec00060800053080024b1e1901008e077e74001a080fd99000130801008072710026d0801e31719c000e08002650555e880880801ec1015d98816e080149f0f713480444c790c000c08009e30026d4801e08033a301b530801601cf2c0012080035500aaa0803008039950264c0801a0800e0902c8f4806a0801b5900bfb8800e23020c00100801a2d00120c808002653c000a02eea8003c,
  0x800af30040dc804202077000060e4cf40004080d631003dec805a19b918002c080013d0137f0807e06e72c004808454401b60244e800a60884e930000cc80300211a4003808113650001b481ce3981400030081980b0018a08052cea2ac009608240970000f0801e082268b00029480120437d000ce08aff4002e9d9c98000c2e1ca0005623e03c029a080026b02e940829a1152ec00c608003fb035900803cd95de8002a080bd8f0088f4800a0800fad0e3760811608bdc3500002c8034080082904392c801805c52c004e08000f101d640802491b6780020291e6800040800059080006b03af5100080751600034684a08005a081bb9f0006fc808a08010fd030f9080840e173800500803bcb0007e880940b60a00030083a4c50003c0814008000e5054c4083b80800427043d70829604cbc4006a030b10000e0800bdd001e2c8012,
  0x2eefb40020084661b00004480160852c0002c0735e8000608736400100800ae501de5c805a1361b80014080021d0d1560807808001679cb3f080307337b0000a022d7c00180c96fc005608005f304cee0810808007513f9a908070279630005a159b1c0024080014b08001c10ef84500300800f4d0010d4802008078dd0067ac805a11d820037208000ad080034706ef2d001e0818d1f0001c0801e40a404006a08000e32725b08068037de00016da82b4012c08eb9c0096027ff000ae0819b67001c44801e081df75000858806608d807900003c80260c1180001808043a50008b080e21ee244029008a014d00002c803c0800e870019cc804c038f7c00cc0803067005964804a0801a2d005c90800424a128001a08002579f037c80040929e3300000c807a08126590005a880400e3298008408004250d395080140275d802da0800d852bcf8c802a06c3c001d6,
  0x92e9802120800d0f0c733c820808001a30800277014ae500148cb31c00300801a4d008cb4800ac28008001e0800a6300f12c801e080116f05c67080de033bdc002016a86c004c01e474013408101f50049e48358425e5c002c080023397a06c80460800abd237000803c080357b000a38801aa0816c0004088b2eb00002480c007b96c0018080291100261c807408015c500a30c80363575a8005a080014b00c1cc80ae08029230223e882ca307954003c08004fd0189c4803a080735b000d98800cb56fe00044080016f02cc68800c02f90001c2214f34004c4b4f14000c6b09f4004e0658500036080136900f8f480960821d510000d8803c3317a000487ec870003c0681a80036b9a7ec02521249380062162614003c0983ea5000014823a0800b5d026b8882800818247002148800e45de4400400c07d4003e08002ef4130c0800a,
  0x50ffc003c080050b758f9c804c08028810300fc80620807d4d004d188040090124f00001880085923d800040800c5f0531c08036080010f080011b024bad00f20800eef5e5fb0833c08000e540b428834e080069d2337d4801c080033b0111cc808c08a4095000044800608002410f3c80800a084c7ff00005480062042a000781a175000140d7d2800764419e40012038a18010e0fef4c000c02a2dc0168242424002608003cb00692880480802d1d07a668801208303e900006480280801613002f9481160809f6100470880400926535000018814c03dee0008a080017b16d5c481a42abd1c020801e75c0296080ffc7000518800a0899d5b00006c800801c79c001608002a52318e8801452679000460810e8b000114800e712fb80004080006508002a106882100200395600010043f800078080065b0b9cd080f00800445008bb081580814e5d000100801c08008f90020e880320818ac700028c8046,
  0x85ebd300002c81660847b0023a0800025064794801202e78800200800443003ae880963c7ef4001808002d7195764804c08003591c6704800e080021dbad828804601cd94008c111cec0012080fc7900184080d8165430002408059ed000608800a087da4006c0800407015e04800c039bdc002402a15c0096199bf000720ccd2c00ce080b119001270802808000110800337182b81002c0869e3b00005880240411e0007c080003507c3688008a56908001008000bf249a98828a0800647062d8c82e6080170f009678808c08011691778c0801608002ab02d57c8050080096b12a2a48262582510006c08143cb000348806208228d90007fc80465f8338005a6873cc00180800fd9224e7480aa0802ac500925080304100f0001c022cc800200800fef1196f88022080149900b6dc800816d27c001e080065b003968801610c8b4002c17bbf4008e081715f001d88800e,
  0x7bd030007e126fc400cc08125e7001c54820403118c0022023df000361033140090674fac008a0800e1d00e97080a80802e5b02232085344dcbc80032082420900008c80287a98740044080149f01cdd48016080017b08002a103d3b1000208012d10a270c800c3989d40042646db0000c0edd88001c03cd20005408004091cb468800eae12dc008e08011ef001a4080a41c0bc800f00804dcf03bc38803a080006708001991d7745007e0800241087798819a082e2730002a4818a08012b9000f6080208d6fa0002408188a7000b1880700536e800064032b400020824439000988805a0904cb90000148096080015b08001a3070b990004080041b016e0080920800e6b00328c8012080050b013eb88060b4ce78016c0853c2f000060826c080051702fc488028075438000c0814b0f0001e080681fc6f0000a3f2274003616eb70013a35a79400a02e96bc0050,
  0x27b48007c96f210007408046d500068880d63ffbf400021a1f0800301b53a800061cc0540076080064d07d3a0801a080005908003ad02abed0004080007f164f948048080016700d68c80081c04b400840800ce5178bec804608007cd00297080081efda0018429191803868b732c02260828e19000900802008007d30022408010080003d080008b046e6100120804b3b026f7c8020080078d0025e480d0080038b3cbb5c80e608000593e4bb080c00801079003e30800a190a64000c0810e4003c080022d03d9a48002080711500e1b881900828309000b288018047fe8005410e390009208017cb04ec4c81080804325026b64842c0839e6500044c805408117ef00046480d809f59c003464f9d40030dca334002ad28a300048034aa0001e07da2400360803c3501bd98800e3a6d2400341b6984002608013f90d16a8805808a26bf00007880300a66980074,
  0x8019fd004b788012203afc003608055b70050e880420808509004a64800c0800943545a9c80082723cc002a095b147000028801e08069d3009524802a02f708002e21c69c005c080c8b700062c839608e748009c080ccd1005f60804c040f380014074860002808003c71ca7f080300802e07001830800208100a500277480400800251025b5480ba02fe68014a0237e40318062484006c08002ef0b115c80d408069bb0028e4801275ca10001c05e7e80006045e64000818d114004c0800139080022d00defd00b6080108709b34880040800e71211230801218129c001228ad480014212f0000580800737024510805c08009c703fea880840806a2b0029f0803c6bef4800300803a4b000668841ebbd13c003802cb3c0022cbb5a8002c8d6650001e54295c00ac080229d061d64818608082b5004a10814c0801dd70084c8804806b5e800f0,
  0xf44a0003e02de240054019fe4001c0cb61c00141d4844002874d744006631ff8000060804801000b04800e024508004238a61c008e3d3788001e0cf63c008a08014cb107598806e06b06c00ea027cf8018014bc1801cc0800641008be081b207623400160342f00012363024005a08003011cab6880089a71f8000c08004cd0031f080820800481004aac80b0080450500050c808e02ba70002c0868b8009c08004cf0c0f8081240800dcd0340c881b0080e7e9007548809c5591a0006e080930b00033480225b7280004208002d70111fc803e08014a1015e80800a0809d5b00fc3c8062080332f0004d8805401e70003600801609017a4081c80280d0000608006c5437d44802a966070001c0845f31000168802008021af0777c8802808018c10105d8802a15fc540038081a55b001acc8028073104001e,
  0x800be100f024801e136380001a02135c00060800f4d263cc08018080011908002410a25f10054026b78001e0804b3102d1c4800a0806571026298800608025b1099834803816f6340058080457d00f50480680be13c00763de0f0003001f110008408011c30038b881520802dd30028f4816c08060df00113481ec08011ef00dca4804442265c048a0802d9d00f3a8806c0800b1b929700800223e1bc000a08008bf002b088008087db070000588012080768501412c80663be858001e15dc3c001c080189d006f54801228413000141b0958008443bf20000a0804d8d0077c48066080044300da4081860809faf0089c4809e032c0800040800617059d9080420800a31008dcc8068080999100048480820800649011808806e080016100b7dc8136028fb0005608000e908005db02293501c22f5c60042414cf58009008077a70003d8800879c8e800820240b4003208005bf0e86408010,
  0xbbbdf8001a1269bc0004081710d000d2c80301894bc005c080121d0040f4804c080676f0004d4800e08062270006b0811411a2480394265bc001ee08006b9024d94800c083b1e300008c801c04296c000602dbe8000e080025100bbb480040830e69000624807e8966e8002c0800e5900289080060801ad5060074800a0809bbd000bd080560805d65000c148018080010f093c2c805a090aa9b000020808e0872fd10000b480265b403800241cc3300018b2f6000022080052f01a034800c1401240008080050300520480302f308c00a0164e14000c08024f700b57480621b9ab8000a033edc0090080066500993c80f823ddc4012a264c6000f2080044f0b466480a00962f4100000c846a0af8f9f00000880be020d54016a07e9e80022ab0ef400064e529800680800209080eb880160803ed700729c801e0800b6f0022b0802a080013d10b2048060,
  0x80130d005bd0805a12625c009c9374fc003a0801b590040508060080496d0029d080120826d400080800161171e5c80940451a40014088a00d00005c8138086e8403000800bb90024bc81b020420c01ce08002e708006f7004ca1002408037490008c880520800d8b002634801808025190009b4801208001fd0bdea0801e0b046c0030d1a89400a8150804002c02e1b400e80800a3d624fcc80380a792c001839863c000404917c005408044f90181d4801a08035ef004388816c08aa6ff00009080980852dad000080809408002092862a880020803a2b0054dc804c08003df0376a480020800269080058f008b2900ac08033fd0062a08024025698008c0803daf00be0080940824709000b5880de08001150344048198080390101fe84810a0451e8017808035bf019fc88030b413f8000e0801ce100121c80e408002651ab97c803008ce3400368f51c8007e1330fc001e0804c33002ce08004,
  0xa63ee4003c0800e750035c4806c3075b4002c0800709003f8c80e2039c60002a080da8d0009cc805c06716c0012080011504c19080520246fc03f21f77e801800ab4180084325be00028dcf5f00048182640004e02b7dc002608797bd000158809a080003d28967480600802afb0199d480200806c670021ac801e08005e70089088046080091d01cf5c8018441564000806d2440168080281b0037c4822e06d5b000162426f4003008053db000f3c8030081dd9b0007a4801e3a83a8000c08000a7080028704fdd1005a0804aef0003fc801e083550d0003c0802aac48d400080800cbb643dcc8048081152d001da4803008007d3079a2c800a0808c270006188002080018508001f308dadd00280800d3f00588c814a0b66d000080884db70000a0801c055cc800060801f990194ac80387becec00d6080316700e700801e080269f00f0548060080010d1cdf04800c08001f7080035f00d315003e,
  0x6c63f0002a01ded4000c080029542adf48026085ca3b0000288084090c15d000010804e080326f000a3c80c00819b0b000d6c83700800119080059500f325011008625ff0002248022080b885002c708006080037700dac480183e1d4400140805bf101640c800c03f14c001608000670347b88006080028102dda4806876adc4001208c5780064080005305f640805ca17398007003a24800ea080858700054c82ca08438f10000c0806eb4101c001004b8c4001a0809589000430807e02e75c000ad7be00006c052458003e0800257048db4827a0800c6d269658813a080605f00048481da060cb0002a0801a5101accc805e080031d017b8080200242c000043c9e5800360845ea10000e4805c097b1c001608000c7054f1880aa03ddd400164105680054080ae61004140804a0aedb4006601ffa0009c08003df01cc2881482372b8011c0801bbf015020800a,
  0x80c91700059c80d0d8d23c012e331c4000060800cfb79a75c807006003c00024f83d000060813451002b0c80661d3e78005208080d700771c80e602216800904d5e8800160800035080003b7648150014080076101ce9480900c6a540022464f70007e084268b000144814a0263a00026082f1d300095c806c0809d3d005e24808a0803f7d000b38801e3affdc00820802e6f001cf88032080bfcf00018480060862b1b000068806c0273a0002a07b04401305314a40074035bf40006493c48001604e92400a824048c00900802b4b04e30c804e08008db003a8080d83855f000381c15a0003c0292a8005e0804333002064802a02122800d20804f070130ec801408005d1196ff48018116be40030080068555ad74809608007d3015cb0838208022870055148032080022d3cf7a880960808803006be480120a1cbb10000088004327c300060,
  0x8001610667388030080011b0257e8807ed9c92c0050085b5430000d48076080009508000e302ed4101140802a5f000b28816e2064fc0326080003b080006d056951001c0b4798000e0827299000254807e02902000ba08002230b2abc81e00926cf10000448114080035906d574803a08022310010b0802404d20800f608005b30031ec8002904fd8001c0808e51001fe0800c095c5bd00001880b401d2200012335b44006e06e1e0000a110db4000202b35800585cd438003e0675bc002403a9b40004080357b0396548008080097703e31480ee084200700006080b0080048b01060080b40801aad0215c880a85ad44801de061b0c00200512a4001008089110003e48048020ae4003608004a900b550801e080015144dcb4812609fc2cb000018807805a5b801080802f6f042a3882a608003b901c5fc806e0800d2d0e0d8080b40849c6f000118800c080003542470080520800125080096b00daf50050,
  0x140270002801b7800042080227f1121ac80bc06670c002408e2340084b1b354001217ef90000c04611800b2056a0c001e08b9899000048802a08001df01656c80de082b9ab000138803232cdf4001ebcb5f800580826e3d00016880f80836e81000068804c081d7ad00009080080801bf70255e0810601f62c008a095f40023685d4ec03ea080007f0800295087a01000c08176e30001488028189eb8003e0800f59002164804608001df8a47d08012080a29b0066cc805c0cfc04000a0ec4600006080010f176a24807808c8e7b00003c802a081c8df000ab0803208722a100003480a80803167016f6c803a036cd8008c08000f10800199017471017468de180048287258000c123280000a03e0ac0024121344004e52a178000602d984009c08006fd002bd4803c0800dff001eb4805a0801ee3011f588018080aceb003258804e1078740012,
  0x8024c5001e2c80725dd2b802946b4a70006608018b9001004806402b23c000c045c6c002446677c0068082101d0003dc80100807c8b0140ac8072080103d174b5880380800e5d064e2881680801025008198819208041f90006a4800a0267f00044080048b18a958800a06be8c004a41a62000340800713063528803c080006d080014b03bb8100620815d1b0000c482040f16c4006408078e5017a54800c084459f000384800c08185f900048c805004e434002808007d3053d3c807e08319c700033082a8080004f0d61808024020d9800280894dad000018803008000d30a1d7880743c59e0002e08025d9044e5c80180803ebd000a2c8042880a10000615e67c0018d0f9ec001a029ae000780801fe7000cd080d0080b599000450830202e09402be080039708004e100ded100220803605007f8c804212a9f8001408021e51055e080045262a80024080051b014910803c08000490351d88044,
  0x838f170003e48008096554008a0800f252cbf788036442954009408018130d5294802003e3a400120800745d68b3080c60800335211394800c0822cc10003f480c608000650aee2080ae08000fb0da6848022139e000006241c5c009c080020b0f8c6480e4022af40438080472900252c82be100006b034f0880f27f534c001c0801e89008034801243db98001a0b61ec006a08000610b78408008080006b04225080520e1384004409bfa4000408059b1001a9480c80857ee70000ec80340a27bc00440269840012b0ff68001c080b20005ca01888001e08000e5038f2c8022bc42b80038088abd10000c88084080c17b000a7080ba0b9b6401680803143000d4c804c689844005428d33400cca7dbc400f00235d400320995a6d00001080c4080013302a8e880c0067638000e0800503023d1c816e080003b08000e308d1d101ae45f9fc002c,
  0x1c0c4000a0800df301ad18801e080ee4f004c448006133410000808016970b32a080300800c5f6752008052232c8c001242b23800a8080244d0006d8824604536c006201dca801ec0800527004c4081840801b650278e881b006a8d800180800b2d00f9a8800e0208e400460819f15000180800e04a38c00129851c0003c0aa258000c060350005a01bfec005a0842a970002c8803c08dacbf0000708058080013d010fe0802a670e24007a1f1428001208042c5002aa4800cc3c4340040043f8c0048080065300236481100809af7000a0480520802485003078821608016cf004d7c807a08001070800223109b69026a03c95c032204ba500008755180000a02409c00500812599003e2c809008099bf000f9480420831cdf00008880220800949002a3c801e080011508001990d74a9006608002ef0151ec80300618fc001401a9bc00100805e7300483c8024,
  0x800277091d24803408010f303a85480f2da6f0800940809d270003c08014080268f03ec38801e093e113000014800a036588000e08014b70496cc801c080028300bc048026205328011a226eac014a0800d8d01ee20824a080bc33001884805608004c1006ee08100080002b0a06e083a40812973000328802401ca50001ec543dc00040801307000d448002206a58000647c87c0016080002f08003f110281100a80dd040004e08001e7008244801a05dad000e20800b29034cec8018465804000e08006653607a080161214ac00267d6be80022895fa4000c080071f18849c816408011050025e482da0b80b00030362f10052404ec08001e0820a9500077c80060d2e60007208c002500001c8006058930001208000e510198c8040080a231005cac80565d9fa00054083ed01000608805a080691701894c8058b2e9cc000c08099f100c7d480064baa100032,
  0x19c6cc00720800ddb0018b8820a02477c00b808030c7021204800e080006d0366e8801209f5731000014802204f410001208031d5017d24800cd17ccc008c16e4c4005a0801f670037d8801208047cb001e4c817e0802b6d01bb58804e0804165000624808a02d0780134023170020e7519ec027e0818df1000e18803a080017b1913c480307bdf5c005c0800d5500422c80820253c8007a0800e2f00c02c81000800d03022dc480f6080263f00d3c8800e080ad81000fbc80060801dd7000c20803a268b5400b0080040700541c801e080539900c2f08130c172b0001e088fdb900005480260900735000028800408008270031e0800e08004cd00568480420800709014d4080960801981004694807e080023901c6d8816c08001a30c36c080e60800a610043fc81a2080014b00bcd082a008061e10037b081587d314000280d3e9000380800241084b008028115830008c080033d5cd9988004080388f071670806e,
  0x8006cd0105a0806ca0f74800e80804d9500208880421ae5b403980801acf0019648084085244001008000d30800745015025005406d89c001a081fcaf00008080460801a3f0015b4802c08269bd000e5c802a01bad8003a08005518f565c80740d2a340004ca49040002080493d0007a0800a31155c00367e6ea0004a3655fc001e08006410526f081380801c45000e20813c0826ac700034880bc0801733001bb080185cf90000460e3f64013408023510049348198383e24000a080005308007ed032e69000c03fcf0001e08007733556ec80180ddeec006c0807b77002a9c806008001370131f48024080006708000c102df854032080594b023600801c0802ecd002d18808402784001284b9d3000b29a4a240090084f62100039c802007cf94009a0804ee9001728808c080667d00092080f40800e5905bc6881700801e2f02d988805408001df08002e3038a11002808019b5002820818008413bf0000608032,
  0x8029ab07f58880b40ba3a000e2080444b01e4bc837e0812d2d0038a081227a96a40010528c840038082e7c004208003f5015518801e080315d0024a480220800805019038806c08013c30038d0803208041ef005ac48046069d8000ce08014d5002d34809606ff380024061db00058080018500a2c0800c02efc80006086ce0f00012c805c0841cc003008000d301bd3c864c06b9940042083bacd0001388036080085d00270c80f8784a9c001c0800ef947ec5c803e080f937000fc880f00807bfd000d48800a080d04b002274800e093ce8007c08123710046b0800208005db00701c803008d128700007c8028080534502a62480426b8a58001220c1fc005008043f9013924807002eb24001e080016f01c308803608001bb0bfeec8038023e5400d011b914000847822c002208101f5000378802401ed20005408029e30042788150080007105b24882d00804735000ca8802c,
  0x76b380058080003508001cf072259001a01e34c0040654e9401e0080151f000abc82d20800b2900b7208034080146b00eb98808c080e749002e60801008005e70366c0800e28ac24000c4d0a2c001e64c79000040807d330002b8803c74f250001e08064f90032048024081fbe5000684804208014210277688054083a6850004e0801a01ce1c000408010871d1f24801808064a3002ba480020807f15016fd08066082b71d000194801608005bf09262880c265428c000c0802c9f004c7c80042435340092081cf01000910803003385001180800edb0ac86081be08010bb0a0d24801c8307b4040808026d5000aec81c83735fc000c0581640008085007700035c801608001df080035f01ee29001a08001b70224cc802a08ec77d00005080160822a8700006c80440801d09035714802a081dcc5000548800c081916b0001f0803cccd0b80018080a76b003e4880340803275001e00803c100002f080004f051e290002087fd53000044801e,
  0x80083300c648800e2648a400e4395aac000a080903b003690802a080050301c4348044080033700c6ec802a080035903b780809a0800a930089ac8002081cfbd000988809008052ff002ae8801e02299c001008004250e69c480d208048ef008d18803e0cb8e7f000004808a080738d00c968826e08044bf0487bc84f2045e28002008257a7000ed88070078dc8000c080008908001670a93e1001408006fd12f2d8803008005ab01d1f8802432df50008845d2c000060802a6b0141cc805401eda40014772ffc00060800dc7008f9880a27d47c40016851a4800061e0384012e08007f7025600802a0800f5b00124c8060100003b05e72c807214ebb800c609180bb00001c80520800ae5012a08803c0800779010aa08008b55e300066080356506e48c80600800fa323b0cc816008013673b852482dc36453c0014082fb8100019c800403bbd40014080083f004994800608003fb0184d8801c08007511112108044,
  0x8041090054888246022564001c08003550071348012080057722bb708018450cc00012d55dcc000c087d90500006c803c08005fb01335c8552080094d0c616881dc08013870938f08070087e043000030801208008f900c33c804a1638b800060699ec00300801871009ff4802451b35400640801c130496bc800808004490548d4800a080031d279d38803801d278001e0874e4005a0a31a8003408011f5008f70800871ffe000520800241231504800c588cb4005c081b6350004e4803a03a218005a2a6114000612145800a2100000ba179e481101153ac006c0804a7d01a374808e4006e0001e01c26c012e081d8af0002388036080d8cd001954864608007571db8f081341000053644ac8804e3ca30c001c0800191068c64800c0800061080064902a33d00202a0b24001c080623b01da9c8012085a559000120807808000e514ad50802c0800fa1007808801c071520003c,
  0xb80764006e0960b001144de618020e3381b4034a0a55c6b000008802e0802d89001134807e080091d42492080f80804be3000350803a11e28400300615b4003e0802f41000aa0802a0c86aeb000004809c0800281019b64800a08001b708001f706e401000208001b1581aec802a08003b90d443880640800ec32294a0804808047cb003f90821840f7e00016080090700aa94805c54bb0c000603fa7000460801d7d008994802601fad8002a03efe4001c0800dd5003d5c806608001a36e91008116081c41500094485e208275090000d0803c0800d8d00b3988004d882b0002c051ff8002e067f140048081c8c50002948002225b48001c0800c31006f90808a08001cf08002b300bc9500202aa684003c080e8ed0006f4800425a48400721684f80006080110b00165c806c080042d0cb364800205b4b0000408009ef0125888068444088001c0cb16000540801e8f000be880b0,
  0x80063d0065b881f40f0050036074f05001620646e4005e0800a3d2e1010809e0d008400220800b7b685e30809c08470dd0000788026080e93b000c5c800602390000044bfb28005608098b1000554804608000b508001bb0764410038080049d5978b080040800233773898801e35e25400a40830af300055c802accf79000480800c110030a0806001e220004c080011b024678803608129070011dc801402b5f400ca080a7590001e08036a1a77401bc08008bf021b948126082d20500081080f00801343001470804824e4c002d60f201c004a080006d046b80804288f50400040800d69001104801a0801feb0008c0800c020488006005a5180066084ef0500008c801c0802fb302b89c802c08003710800527005aed000a080015b035f88801408f2e85000010829a082c8c900034c802e0252c0003808146290027b0800c081afe3001768802e08034a50202a480020809793000898805a080e76b0003ac801c,
  0x301578001408002f500664080241c22a800a8080af2b0014a8800606e8cc00280800745080078b00207d003608029690635a0803e046ba40030023a4c00040352d40062280000534a878803a1b933c0074080070900ea448012080033700c458805a0804955000f74801e0d0808002444ee80001608016f7006b1c81d6081210f000118800c45c730004e03eb0c002a2d78e0001201f1e4006601bb3000644da948024008002d707273883eaa5efc4000e877ce8009c0805f950008c0801cd3af2800720825e1f00006c804e67888800aa08b52b900001480300a9c64001e080230900ace8803c080a46900022080060801d7b02722480b8080bef900077480029ffce0001cacced8000624b85c00aabf75c800461318bc003c09f845500000c802c02ae3c000c426094009a0800fb5021720801a080115905fa6480fa,
  0x48bf98001c0b32500002080101f0057bc802a0801de101d558802808017cb0392b88470162818002803bef8000c080035500528080020804ec100f1348030080899500710c801e08009c78ede6080164f9ca4001a08001bb008d808060ae88c0001c0804d33001e48803229b0ac00a2704f2000061988a400f4083389900006c81280800251046c6c8036080042d008d10805e0ad5740002504790000a1e15cc00c61f7c70010e76290c01ec0802acd068c7c8096080368b003b10844002095000d6587e14003e08001a300adc8804e7b1dd400301a002c000c0800277012d6c8016081034f0004f8807808006c50024a881580510f800180800b6f006b188012080016700a154800a0801693008ac080023300bc000608163f70001d0805e080021d06a404801a0800d3f1fdd40804020874004861cf854030c052e54012c080074b14a5dc80ae,
  0x8005ad002e5c804a03041000b2083036700030c80ae08003f500a71081860800d0f63882c80360814917002fe8803e0800dfd0c0c4c80b43c592401d46ed61c002a0800653065ab8801808017b3005878800a0811fb3000e04801a0800c9d00e38080220837ea30001ec808a0800ed1120b288042323ae40018dd2e5401f4034c04021a080476f03c8e880fe08004ff005684806028247c0090080a7bf0002a4802e080017f080036d00d021003c0800cb5002f588030080074b73dd788018555648007408028210e9e1080100801247363db080ae6acc440390082643d0000b480660806b87017bc8800201f0dc00060814a29001e2880120803e410023fc80340850ac10000b481e003da0402e874927400120aa08800140358d0007e0802fed006b74800c141e14005a01d8a800540801fd3000e20803a080069d0036e4801a080185500a688800c0815d37000460802a034c7c00060800bc30281c0800c,
  0x2e569c002a01ae380068077288005e039324001208003d1cc1b1880080812f830031e8801008006fb0040f8800e0803235082e34801e08000d308db6080fc6b1ef8000a8500d400c867e9f4000a0801f911068f080620480f400160803ea10003c0801808006530a49d0804208000fb01fbe482660819c250009408088080061720b4d080bc3097e8001608ecec0030513f5400540805da3013194806202b0c001f80e5c10021a08ba98500009c80d4080a6f10013e48006094b38001c0da9100048073aa00020372020002808001af20a6308048076b00002c0cfbc800160801a7d003cb4801e081fce70003c0800c1e2b68001408002cf0182008034080094301846882a2080448f008c0c80de03360800b82fce08000e0ce1d4020e8656b0001a080022d04c9dc806608003d7024b90801c08002d708002ef03d51900660800fa10063848024,
  0x8165950002388078080634100d5b8809c08003f14aeac080348c1c18008001aba8002808007f721d068804e1923e40066322620001460e48802aa0809c5f001b0c8066209b380056080c5db000c1c81c208004bda1e1688004080007138b3e080060fb2d40008082668f000af4805a080009708c59080780800fd32f66e0800a087ae75000024800c08002570159b4805a080b8cd000780841c0815913000238802a03e614003a080023b008880800659c4840068092025d00004480103b6ae401aa099ff0007408012790020a880340802e250008a0815008000430800463069cc100f208147bf0015f480760a7f70000e08019cf00098c801c0800a851b4be4800208ec73500005880167e8c3400ae0e355000b6035ad4006c08206e10001dc800608c60df000040806c083aa4b0004e880c00800b6500ef9880a0557b0801a40f1f200080575020049208014a10223dc801e080006b0e6c00800a,
  0x22e7c000c080127d086a4c800408166a5001e6c80300a5578700000c80380801087126c8c831608003a904d4d8800201e0140016358b1800200265d8002201c8b4002c025154001e080018d42035083a808026050187008066080075125a38c810608107cb000378800608011d70187ec802a1504c8000c08000d3083850802a0d9b54001ad2f848005808003ad00f88880060802ff9000f9c800806d03c0088080102b00285c80ae03cab0014a080e1430002f480060801d3f182970800e7f975400127661f0001e19f4ec00a05d1e84000e081cf150004a88072065984000a086b5cf000180800208008a51d2234802a173fc8006a0929d1f00000c81b81e12bc02147edac4005a08018df002238810208296db000b6482e8080457f0009cc8030080e4af003e94802c2d00ac0012080d2fd0003c8803c12cc20002408007bb1badf880420827f25000e848096,
  0x82bccf000068827008657800164b614405e808119a70001d48030027a7400020801387275db88016251e74005012a3fc00283c8d9c0026080043f07b1f08016025f1400320954a0002408002bd00e998805808034af001b7880560800e8700136c802427851c00340800fa70b8a04805c233dec0046098245b000018802c0800c61006f508040080ad530061b08008065720003408000df080028303ad8900740415300046080011902340c8006130968000e101ccc000c08005ad0298c480542ce72400c608010f3002150800a0950dc003c0833a2d0001bc80741ad244019c080013d3f546c80d20801e4f021fc0807a08002a109619c80a008076630008048008080010f01714c80fa0800107030a9881761223e40148039894004836d77c038a081a9930008e880080800c89030b18800a080020b0adf7c80144c45c4000c08005cb00530c80180800dc7097ea48090,
  0x8f65a5000048807a030d04000a080205109b280806ebd7d74002a08836db000070806c06e258003c08089ef01180080361cac84009a080e98f006960824e02830400b4043bdc002e080031d01b000808a01a10c0060080038f007a3480360c6240001459e7a80082047afc04763bce880036085d73900009480222dee68004208d829b0000548036cc02e8003e02836400280823a1d00006c803c0800061080009d5c1d150008080c09b0035b4801207f7b0001670085400020820047000b60804608352930000fc821808758c012c080274d009574801e0800047959110809a0800871098e8c80e60800cfb0024b0804c02e60800020801ad500263c802a022ca00046360144002c08259910000c4801e0800b0305a40080040958a5f00001880301154b8001e080395b03bc7c801e3f3ae0001e080cf3700021c804e02101800f00800599008e688128,
  0x8076df00039c8018080963d001a3480080800713010b94837e080070902f94884b01055c8009c08003350222e0800408031390014b8806c08000a708000df069a8100300800049032460808c01ae78003c0b9230007625f9bc001e0eb1580024080006508000fb04fc21001a24f7fc000408009590065648018080154126528480180800d21046ee4801a02b630001008050a10026d0801208001250a50cc802085a31400047c05e4005a08042430011708032137e9c00b4080008908003a10aa70501ae049e48002a03ef9400142a2d94009a33160800fe08005ab03a18c81f0080890b00630c80b008079c900058c807601b8d0000c080017b03ff48801807bac8000808a685f0000388042039c04007802389c00ca080299b099b1080121cd91c002a08162a30009d8809098f8f80036080050903549c83ec0802027000a04803008013ed3066dc8030086371900004c8016080025136ab788030,
  0x80122b00591c819a084a0db00029880225730fc00740801877000f0480ba1b66b8010008003b30ad95880082ca2f8004633521400240adf94001a08007ed002ad08004100017b58a9b8802c0800a7b0022708018080094f00f08080a0081925f0020408032a1faec07443ba79c00a208010f1002930807608261670003e4800608153a7000b588036cdc584002683cde000166544a40026080028709675880461b0d14001e4bb5e00096080024b0061bc80842880e4004402a92c00de08001e701a198800a08015170087248012080da9f0013b0801808005bf046ec0802c0d37a800b8080032b0060788080080023b26d6f880040635d00012080164f01df04802a434ef80026722b64005208001b7019f38800e08000c5083f248034128d9c000c080b567002214801e08010690035d08066080118d0154748018,
]

theorem S0 : RSFrame.seg 52999810000000 52999810997506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110104100000454550545114545154100115114015514451055515515144501145511045154145545101555144500505555144555545055555044145144155514555155440515155555114015555515145555554545555545554555515554555554155555555554555555555155555555555545155155554555555555445555515155555555515555555555555554555545555555555555554555155154555555555555555555555555555555555555555555555555555555555555555555555555515555555555555554155555555555555555555555555555555515555555555555555555555555555555515555555555545555555155515555555515555555555555555555555555555555555555555555555545555555555555554155555555555555555555555555555555555555555555555555515555555555555555555545555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999809991808 0x0 D0 7641 = true := by decide +kernel

theorem F : RSFrame.finOK 52999810000000 52999811000000 52999810997506 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110104100000454550545114545154100115114015514451055515515144501145511045154145545101555144500505555144555545055555044145144155514555155440515155555114015555515145555554545555545554555515554555554155555555554555555555155555555555545155155554555555555445555515155555555515555555555555554555545555555555555554555155154555555555555555555555555555555555555555555555555555555555555555555555555515555555555555554155555555555555555555555555555555515555555555555555555555555555555515555555555545555555155515555555515555555555555555555555555555555555555555555555545555555555555554155555555555555555555555555555555555555555555555555515555555555555555555545555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999810 * 1000000 ≤ n → n < 52999811 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999810000000 52999809991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999810 <= b) (hhi : b < 52999811) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999810 52999811 RSData.cov b hb hlo hhi
