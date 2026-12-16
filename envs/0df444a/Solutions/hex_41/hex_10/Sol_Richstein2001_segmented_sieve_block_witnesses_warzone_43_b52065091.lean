-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065091
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:26:49.556337+00:00
-- url     : https://prove2.me/submissions/4da5d364-748e-4448-9df0-fdef4159947f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065091. Every even n in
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
  0x80055d004d80801601bedc00121b0b700018083a55b000300802c06339800fa2712cc0104080247f105dcc82860800233d40d60812001bba00074507098001e080a3490001848096094b12f000010807008000c50e9f7083ce96559c000408008f502e494804a388d68000c3c06200024080004f0552f8803ab2119c000c080dc3100567c803208000a701781880280c87a8033602dd4402b417f63c0006083935b0000c8800a08001cf05ad5c804e08009437256b8801436c760001608000a308000df0511bd002a08003fbbb9da080840333180042817a0400020800bb704f430801e080279b002764802e5d8c58000e038534002408de33d00002c8046778de80068023c98007e0804c1b0023e4808e0811a4d0001e08008222fd000d8080038f02bd2080c40803f8b00043880020809a61005f448012080f743000b90805e08009250029ac80920b88d0162c,
  0x800abd590b9080c60800061080023b06ffa5002a08013bb0074f0802808021d70081c08092080e72f00322c8010032a84006e09ca6000780801cb70e34508054559ac800283ac8d800180801e8902df4880660800b29a0dfdc8042072fd800480800a3103c55880600800233080055d009ca900ba146f3400ba0800a7f2e3380814cdb5818010c11b89000080802eeb05fe4080400bed40004404efe800fa080109102b7dc80c008003f52aae84824602fb68013a0818abb00011c80e2080024195d48080ae049c2c010a08001a50104b0801c080c253000138802608d5cbf000064815c0c142400420801db70144d0804608047870012548054080da5f00036c807a0802a6d037bb8819ea6188401080b9fcc00520800bc30035e8801202bf2c003ed387b800e8367368004402f6c00022080618b00147c805410793400d2a93290001a08000b508002a1019845003ab216b80044,
  0x1061b80030080018d080044f00f259000211315c005208002f50076e0801e080208900285c802609fbfd30000088034c024f000ec0d496800b20801c9900246c8014080017506bc6c805e080179f096f9081f4080017b06633880123e141c0012065e60000416fcf80024c4b090000c08002bd284da88050184318006611db0c015a04ce4800320801f0d003c348178129b1c00cc33b9dc02a20800b990017688012189cdc003a080006d08a7b080a4040898004e17cf3c00a00806179000294807208646c9000198804e0bb8cc0020083152f0000bc8036080013301e4c0801008024af0931e0804a4e706c002e0801139041c1080fe0b6764019c08000df09f02480320812f9b002e18812c19834000543f12c8003a080540d00e07c801209420000780802af1002850815808001010402a08040201120008c89d9c80004135cc002a8,
  0x30c7e00530037d0004200343400016116e44003024b42400140c9afdb00000480b40800a5700200c8054080279d00f19c801c45b85c000e080024b2a86f8802e05706c0062080045500b9d8807013b258000e7bd57400060801a7b002a80801c3d2618005606569c003a0800f0d019b78801e975f6c000c02deac00c67cef180078180738006c0801777007080803020aae00060080b609002be0865c0803a4b0189888196082187b0000fc801e08796bb0000c0804808051a300a7d080260802593009a548048080fd0f000ab4800a01d4c0012c08033b9004d5880c0b76f48000c4bdf500012034df40002080dc99000128804c2089b000200807ba9000770801c0800125039378802604b1dc000407cdf4005a08b482d000030801408000c702d388802401a9e0006008017330036208024080160710a2e881da080082102d2b4859e,
  0x80006502e4a080322427dc0030083969700010c8022487e780020119cc8000a082ae8f00006c802408027c101c85481220800a3100345880d20814f450006f4801c08006f1008bbc801e2983e001101b620005ee15ac1c001884a4ec00060806ca900024880340e268000b40f46c800f20edd84006408006ad109e0c802a151c6800440568700010080095500f930807e53067c0006080ce2f004e48801e080031d05427c8002347008001c0800265231810805a025fbc002012fddc000a0800293015378804201d52c0072080004f044580804808048070007508012080bb2d00033c801208000e51c4328802c0816ef50002b080e201b8dc00080800a63008edc804cd4046c00063887b8001208024d906554480ae13cb18000c496d400008200770000c11b298005a080150b007d0c80404d4c54002c2090140016,
  0x39e7c009e541d5002c20802c4100050481b8080a459004f7c806a080019108008bf009ee900e008b0f0b000068820408007b525490080300821e6f000fe08090080103d001880802e0800ae7a00c8c801814b23c008001d3e4003408001d300aaac8006068e800018081286b00111080443607b800840803be30194c080a00801a171b5280802aa3c50c000e084c9f90000d0806408003b94a33e8802a04e0fc002a11cee0004804abb0009c0800755009fd880780821ca3000708803c08054e9007cb0811c086333b00014881ae0800fb31b4e0c835c0807f1500173c830c0802b6f0a598c8010080529d004b3c80080800209012ba4800c0847555000064801e579748000407158000242e777800140801fa5004e7080280803b45001a40806c40153800503db54800280bc478008c0237a00078080082100371080100802b3301c230803608004432c6a9c801e082834b0001f8803c45ba300048,
  0x806c91016698817c0818bcb0008c08168080014b08001eb00e651001613526400140800a9f7d0d64801ca955c4003208005b300b180801614b95c00600999af900000c80180800611004c8c802a1ca550001808011ef1bd620800208394fd0000dc80be080591b00a320800e17d95c007e04aa88001c08005fb00e25080380800fa3003a60803a08c2f45000054816808029e9001764810e080316100054080140474e8002a13e964002e0800047036768808606067c00220802cff005ad8801e080062f044394821208011d121d19884fc0800e71002640800612db6c003e02bcb8004801ce880022080008b0a35b48024081bae50013a48006080032b3faa7080320377e4005a369868000a080892d00083480480800167154584803208026830015b080d8080d0ff000f4080520d45bc0002055388001c031ce00020566de00006159f7c00280800fe90706148014082902300009480e8,
  0x8009c7001734809808001b701e8cc810c080b647000c6c800e04ffa80042071ffc00f0ab9244023208001d308002ab02e5010078116670009e1446640012080b047000430800c0800089020288803a08415c7000114800e077d3800a008e162b000018801e7af004001208001b199abd8806208072110002cc8018083753d00070480160800dfd0176e88050080184908c4b880100805fd5012d68803208063f5022b64808408c098300005c802810e354045c080013300ef94849e083a49b00007880267dd3ec002a051f6800180812605000178801808042dd000f38803c0264a00018169ed0001203032c0004080013d010044801e08136b1000798801e1c691400180800301336ffc807a58a04800220724bc0060080a3b70004ec802a1f9e3000386ff820000c0807e730002f8805208001fd2f9de4802007cd14001ec329f800c60800be900b72c816e080006d26180084e4,
  0x800053111f6c801a2dcfd000220f6ad400e0724874026e208f50004e080079f00276c800e080050900825880423d4d0400180820195000224821013d4f400840800dfd0b7c7c80460801073002c70800608053e90145ec8006080229103bb0880c6080254b02cc6480b6028e2001021bb44c00d8ab7de4001002eadc00320a0910b00000881ea080076d0314c480060805bc9009588802a08498400561939b8002e08001391978ec8006080024b01ed20802c0a57d8002e2000005a6f4c480f20800773002c4881723600cc0102047220001801a55000140802ce10005a8802e062dcc003e086eef30000d080520fd20c01403a6b040010080109d06ed84818e082989d00095081a80817aef000240804e080074f019e9c800e084357d000088805a1dad9c006a08000e9080010f01518100782d69f000e60804c330010cc81ba204690000c0e23080006,
  0x164fd4004208005abbfbdf08036080065b0026cc801e3a0498003c08006b9742550804e0b78b4003004f22c00be330978003008065390002e8800608003378d3da480324c631800220ab174007e2c1228002412cb400078080f70003208187610020bc80480800dc7005144807008004270b5e2481da0800b99009378800221d2ac00720801f97001060802e08000e5097fa480bc08006791042248046c8e20001cea5f6cc03061980780198145308004208012cd22908c8038222b0c001e08007b5016bf8804e08678dd00005c800a215c88002408000170ddd00803801b43000421adc2c001294c2680048080025100c238801e0801da701ec1c804e3d2f80002a08002dd0378d48054083181900004c801c8635ec0002080669500e968801e235c4c024a08000bf22d328815262390c0114444e740058692c04000c,
  0x3f322001300800eb90579c0801e080065304017c856a082b5670000f0801e08008e9003e1c800e0235580024080007f080040f0b045100b8080d4a50051608038a374b0000a05265c00540800b650f8d0c80380803eff0064dc804608001cf0402188014637090000a08060df00d85480449cd87400720803ec9000dd0801c080930b00070880140cf8f000180802fd1000c408006081780d00196480521d75100062b21114005465bd440018639fbc03c422f1f4027e080102501c1b080124afa6400180800a6fccea7c8046080023b00a830809e04bf1400f03079c4001e080172301d9988058080137b0093d88018080201b0a9ae8807a0801d1b0a58a4804e080285100177880a608017ff05ad74800c4d8014003c2a9504000801a07400821677d8001a08008f5003e74805802954401140b30dc008c080348b06187481b441a27c04140aa4fc0038,
  0x800ceb09304c80400800d2171b91480e4081514f0004ec85366fc550004e0818e63000f2c80167020480030080277f083c58806e086cec002a1e5f38004e080003b08005cb0515d5004c0e382c009008092f300063c80380809b8d00052480220804bf700ae308026034d14001c85b174001e0685500086294b0c001e19cee8008a238f84000c082fd970001e481d2080302300f22880d4085390006c08051a10006f8811208004eb00b274819a08003fd027a00801e0832e690003bc820a0a49300060083ff530002308030056c900022080008311580c8060028ddc000208020b10058e880722196f40018042b3c0064157d1c000208036e30121d880280800a6f6b0c888054080028d0b6eb080369df68c000e083c78b000098801c02c5b0004a0c1dfc003a09d1eb7000018818c080332b0718b0804a08000530725e48016039b10000607335c0032,
  0x80e7dd000c088082080026502e7ac8008081c8c500022480ac08012710956dc811608072d90035608072082c8ed000074803c3608cc000c3d476400280801db70009cc800e0816e0500088080101787a00120080006108000a703a1a103120eb92c002c08061f100edd4804e0802443113438803c36bf50002208000e50800137010255000e08211030001f08004080010f00dc388224406be0038809129e1000030801801bea0001e086d73500009c805608007db00e018802e08002bd01269c80680800e4b004f94807e410b90001808005d10036a0801eba1d9c00060805623000a78805e2c9604004a08016f70105288018090c38002408010af0a2f5080340773580020573b9800100800c8300fc18800c080004f14451080260801f9105a734807e08002690150f8802808002a1087d6882c4bade90000c3dc2a80026080136d004da4800a021618007a072f4400222683e000560800d7901c8d48018,
  0x1c67cc003c080010d082e74801c08356110008648006080001d08000bf2cacc10026080e9a10001ac8012080ae4d002030806c2245b8004008000e90cb7a8803c08003ad07b300803801b0500036083648d000314800a2319900038080022d012ce0802208000df080032909f96d000c01b3e40176080035f011b288060187ad8005808b7e800b60800199028cdc822008000ad08000e504df6502a205bf88000608140dd00218c800c0802273000d84800a0800f6b01554080020408f400100801085123eac80020819f15001d38802a080074b07273c801208021af0047e0801e080071f0156bc8004080035f22440c803608034a5062310802004579000a008037f7000ff081ec106d88009e279a0c006c10e65c0052430620003c08008bd18715880980733a8000c1acae000be0803c1700113483080800cfb052cc480400834cc00062717580012d82de40098080246b004cf48016080012567a5688008,
  0x8480070003b8813001a26800482200c80062080349700c8a48016080169f003c48809208000c70b5e14809a08014bd04c6e083e4080017508001b701add900684ee0780432080043f4ce16c800a04b7500002080035f03df7c800408011c50166ec80081e0824001e08122ad00042880060e39140022080a0750003a880060800cf10023ac801a0441e8000a08005cf00c444807203eeb0001e3ed084002c0bfd94001e2a6220001c080002b831828803008027c1018018802008b9d1f000028809481432000066c1adc00cc0800dab0073a4802008055b702e1bc808e0800883072d20809c080f227005628802a0eb97400020800679087bf08016293cc40014b3d70c007c02409c0050080393d0310fc82681d850c048c08005bf07b144827008085eb00f33c80b005f81c000c080090700319c800c080017508002ef02afdd001e0818b290001d08024078238002e08000670376448038,
  0x8028d505fb7880280569e8005408018ad003f60803c08039eb005ce880560f804400060fa870000408000ad05b2d88006080025704a40c803008005d1139014803c082bed30009cc8020b68924000a08000df0179d0802a1893fc00080813f19001414803a0986d91000018802a0eeaac0032933fa001020804b6d00289c802e0800191031980804e081170d000414803c08004fd008f64808a01a47800c24d922402260800905004638802c061150006a6cb4cc02840800ad906dc84848a08004eb2079c080020806efb0101d4802808093a700627c800608005db003d20801821d170006206b47c001208024410006288034080001f08000e507a761000203d64c00060809b350013d080060802fc300179c8024080003515717480340803c6b02a9e4801e01b2280014170a50000a0a5b1b700000c80780806f650002f4801204ea98005a08062e9000654800214d5b000300803d7b002cb0806c,
  0x8016bd00f5708066080011b05867480540800f5301bf9c803808962e10000dc800a080006d03c7f880200a86eb50000088088082cc8000e05360c00b4079ea4024c0835e010001f4807c082ee5b0000cc80180800b5d00195c805008004490059e480408dc99c0002080003d080031d0d0ea1003a0803a790006e480ec6c00ec036c156dcc02b80910bab000014801c1294ec001e08005f39c9fa8802c08027530d3a0080280528900024030dc8001e0800071080010103fccd0018323b5c00500a05940028084b1430002ac801a027cf80010be3a8800180800599024378801808003b905cdd88002021554006a082c80005c026f38005a259f8400064d39c800223707dc00bc08018b9097dec80be08000612ff0d080b4080f60d0007f880d40801f7b0979c081c8b449100052080085301c2b480200801a1700a93481242aa7f403aa0a17b001d408001a305fed88018,
  0x8005ad04fe2c80f60ff3b8001c0c015004440800d7900fb88803c0697b0001a0805cdd00529480300806b8900d72c803c02a0640004080006d06b85c801e080184d01dbe080260806bff0015a4803a063960007e080a09d001164801a0dc370001608000ef027bc4806e1a87780016080103f00cec480a80887f400080ab644005a0828d35000988801e0801f0d0fd714802a75bff8001c0800a810196e0804a080050913af8c807608f907700006080a8080026901e4b08050080c731008890805a08044a1016ae4826e080118d002d60816e022b0c000c0db36c0084080015100daf4803c080138700377480141d044c0006080b5690029d8800608397ff00014c8006080064101892080160805f5d00068480263364b80036302aa400240800f67506aa48016068778008008002330e5678805808093f700028880920800eb90acc5482b608045c70018a881dcdb99b000183cfb200028,
  0x81ab43000124801c08044db002454802a080e84f0001b0804408045110049488036058eac0022020a78000c0817c030001e0808cce295801909193f8003c080000d15b6708192080030500504c80140804ccd00073c80520832057000540802c2b0118016c080221b001c50803c3eddc8002608004810034948040080170904be1c8038045d1c0130080062f07601483de4878c0000e0b431c002a2eb0d0004808011ef00d940807007836000080974a45000010800608016c325b85c804808006c50028648054711a0c00a813be2c00300801997000dfc80701a3fdc00b619e43000d808509230000a08048825110007008008530313508032186f44002808004cf00b55c8054264204001e09484800360800c110a2ad4803e028310001c260808007e080043f223b5480380803139000b24807808016f70157e4800404d1b400369282a802ea,
  0x261a40024080477d000fd48012475fe8001c080575f02fdf0804e09aa94000204c31000ae080312d005e9481080803bd10005e482ee0b60c4100000880fa0800fd301ad0c8176080332b02ff4880a0080057700feb8802a0803f37000894802c080016707c654801808a7cad00002c806c038a0400d20b34700064080002b08006850730c900360800443007b548072080e8bd002bf88072cf087c000c080c311002514803c080819b0004bc801a089c907000050800a08010a5002ea4801e1e8e800012080375d00513c8002080013d01c408807c3e4a2000260800259060b5480b20801e0b031470803c080189b003e5882660849fa300007c81620800d55315a48803c0800b99003350801620bdf4005a0800067024bd08012a684a400207aba84054008017e101c24c80060805a95003160803408025430026288012084a14700030c800c08000ad3e700c809803ab04003601dea000100800071081300804e080016fc92c1c8014,
  0x28c064003408044a5026ff4800e08147b30021b8800608022b7052b7c806008003770053d4806c08157e5001cb481500800923008ecc804025d2a4015608000951623a881b208080210151b48028080008901d54480da426fb001ea03d86c003c080692f00d074802a08003d1030e70803c088ae8008636ee3c002e08001cf080044900f991000e2b612400060801159287a38804c0a7670006e080045d6deb7480a808039bf0033bc8060247e340060080f56b000104826a0e4710000c08021f50ea038801c08002810bfee08002021ee4003a0802429000b2881fa142e5c04001a565c002c080370101ab34801c134ebc00180b244c0042030390004e0802903001dac80420d0fb0002c0aa645b000008800c080f6dd001720800a0801faf00111c800808002510cbe0c801608001b104b0f080680801d870696808094080032b01294880c010c5a8016e08009f5016b84802a065358010a,
  0x326c90002e08039b302bd9480486bf1840008080b2f9000c6480be08012fd03c108803608011590019bc800c046f74000e0997d8003c044900000c08006bb003bd8804e01ce5c006401c86c01265f3088015203855401f2a0d53002800807c49004230800e0802ec10057ac800a12f7800056a0dca4002a0809ac700028080ea16f3f4002e08020ef061ad080fc049f08018e02ae2c003c1705ac000c10834c001634c08000120800611009f0c8012080398b0009d880366b5d040186080021d07a0408008080628d018350801e080429d0087ac801c0d34dc006608017d50065d0806c0800fbb044a4884aa019b6c004a32c4d0000c02807800220800f43038fac8006080227f0061f8800e080b8a5000e5c803c0842e1500016c80ba1318c000ca080e071001a4c81b6080011b79eb4080268cb8dc0006080685d002608804e,
  0xb5771800380850a2f000248804e4171dc00420845ef500026880283586c8000c01e2d0001e4223040008054a04003408008f90213cc8020022cfc00888e10dc033008023b10e90c481623089e800f0080357b00d1e8817c081e44b001030808ed19e4401d0082cc650003f480420800bb7001810802a08002f500a18c80580800b890af8fc803e080016708001d3015f110046ca070400480801f0d000d8c800e0a6138002208010bb11b7948078138354005a098730005c027f580030084f8770000e8801008008270109088020080036d004ee8801e0b3614001e030f20008a0802fd100194c81b4084157b00024c83ec080082900a43c83060476c0001e080c911000434800a0803c710008d0805668a43c001e943e98006408e5c0000c080050301b288806e08000e5253834800408002ef0083dc801a07cf1000160a1f94001e086f983000108808c,
  0x1c9a00010080881f0004808018091fcdb000030803c100548002c0800295006880801c25438800d40812e2f002fe08006019f0c00ac080026b03a2b481740807885006bdc838a291540013808074fb006450805c0f221800fa08001070800655014125015c080002b08004631b65ad001808007d3d69194802cbb3acc004cc83ba4002c569f440084081826f0002448036080068304e28080302e80a0006a08005f30ecea480b60339a0001203d844003c0800c7733595c8042080032b014e408030074660000a08007cd00867c845e080017b1fba30801208003fb08005bf00aebd004002091c001e0802467002b508026080009508000ad53690d001e0866eb70000288082080141b01c854801247f7000032307b8c009c14e1a40096080011b087c2882160800125012dc48066718cc001e408012cd31402880062b3cd4005c6f7d5c005208139f1000cf0800e8eb5bc003408010390026348012,
  0x800265008b34804c05dedc005608004a3a585e880120a7e3c00c00801d9f1948e4808208001851b4860800e372d24004010e53400020802a8b03fd40800410822800501511a80006080090525277c8048215e4c0606a14e30001c080022308003c7008d4900566f655c000a08001a500b9b8803c081181f00048080060801fe70398c480140801d350f1fb4800408091510085a4801424799c00284b476400061000059097d4080600800c411d1f00802a0805c09001a9483f2083575b000148803a0b160c001eade2d8004e0808e7f0104348006080152500f09080240839a79000348802608003a14eb82480421375a8001c0d75e000da0809ebd00de948076080618b0046808074080a83b000448803ca80460005a6af1140150082106d0001cc827003b26c003c01f3640024080028110499c8016080adff0003008030080003b0baae0803608ade6f00006c80260804121000a888024,
  0x803a2b0112c8800c30c900000808007e1503e70801608042850010ec803032a06c0008080041b1b60d480220a9530003808010a50321e0801e06f0f401480808957000aa48246081c18020c071210036c508a98004e0968b1b00001c8060088b29d00004c80e20800e75367608802092f638000a080c173004dc480060d06f800900800269008208802aaa9dcc0014080163301e8a480040dc8b4001a0eaa00004008007b5424980802a080b8190005dc800208f758003a438e4c004e33802800540800469003b70808002567000e40811ea3000598803c42c3b0005e080fa9d0001d4802a087a20d0000608042081a80d000bf4820a9cc85801e6080205100717c8036616ef002e20800f7f0134ac803e08005e703a7b0801c0803001009948800c0401400008080006b299870801c0801f9105590880240803ee10426f080140803275002ba880a03ce02800fe,
  0x100008906365c80421b1af00088084c777000060800eb55bcc000a0808ce30008d081d609013403f41642d400020384b8008e08003a112957c801a0800683788b888036080009d12ca948012080050b1102a880ee03609c0066080085d0141f0800208012bf01af9c803c15fc940004bdbc04002c0802807000a9480e4080a64900085c807c0801645002a0c822a08003b901ade080220806d0f000324801a0804c3300753880161bddac004a084669d000038801c21da70000608011690402e480f2544fc0003408430930002b880240800eed023070801e08005d508008150027e5003c0800455347ba4800e033740004c26eed804b20e4584006665e85800421a7e54009c56c1ac00220801327072eb880600802fdb064f9880f0083a8610002888050084522d0001888012a49ecc0006080123700f72880180802923001f5880660b13040004080134511e83c802a1446f0000c,
  0x8408fb000484802a080135d0581388096080026900ab0480300ba669d000004806a080109300262880780803dbb0006d88006c682d4008481959400ec3f95cc017408002bd04d9a482ce1b6fd800b602c894002808260d50000b4803c849144000e0801b7f04b0e8801e1a284c0040a3a31c00ae0805d1300e6108044067e58003a08151c30001448056080013d1afea8804c0964b0000208046c901d35c8444080122b01027480220800089080018d0231010060063b40002c080a1290008c880160875bb90001a48012080055d968bc880180804a03002178804408022030109a0808a08d6a8f000034807e080392f0005908222026da4001c08012411433ac80480801db700828c807208009adcda9a080180ba03000f605955c00240800bb7002724802a08000f11af11880bc0a8c500106080013308003ad00cfb50056080349d0004b880ac02472002281d07300012080025703564c802c1c55540030,
  0x810769000ffc80961b2a7800ba08192370001ec801808006bb0b841c8044080914f00526c805208004270129d88062080c5d70003ac80901d470c002e08001751aec0880080801d5d0138e880360c804cd000004801c0420cc00440802a1300055c802a0800cfb09af88802a0801e710df1e480609d20a40066034738006408011d700d5c0803e021b0c005a08018a710909080880802d49000900800c081e34f0018d880501ee1c80076080206904dfac80cc08669a700002480ba080085122d7f0827c07c60804a0654518007e080068501764480465d96f000122a6fe4001e08011050037b0801e3122940056132da800182add68008a0f4d44003c01cd54001808d4af700001c804c64e2f400146e891c00f00801e1300094c8052080a4ff0013c8802a76ff1400567035280030031a18002ad5e9cc002a08023dd0088308024029d28001e,
  0xdcecc001e5eafd000786a3e600006080b3270004a480080749ec0006080313900cd4880102087280068080352d05a9b880160800df3070134807a83e9b8004608040df000aa480140808c27001594803408000df0f1bfc810a0800593015568802acd8dac066402184c00660800209014eb08002080030100c124807809ecfc003408000a308000c70d34f5002408085b70056f4800e065170009a0800d857fc5cc803608004eb003d5080020629140004116154006003ad4c00120803341025c8080245d84a8003e045b8c00de080166f0fb30080340800ae704b048801408000ad0800329060fb10012076dfc0148080291100288c807208017a5003258801e61c5e40090083d499000114803e08004190800425005f010004630e8800500a5c94f00000880ea084391b0001b48004080011b080016f02082d005c03dc040042080050bb32cc0805808057d1001d7081bc08011ab0061388296085fc4001c,
  0x8001d30220cc819808007c90a973c8016c55a40000652a4540048089051b00006c80444f462402ca7aa388006a0802fed00128480ae0802333000d388078081611d003198801e0805e6900f6fc8030080017b080045503174d003e08138430030d0800408023bf08f4488054037f20003c065d1800140e0900027682eea4001008001af0ad16c803ebae2580016082b72100009c8006043740001e01d3340014b57e24004c0b289c00380802cad00088480340223a4001e104bb00008080a9c100a820800a05a8340044041aac0010545f940030083e1ef0002048084080fc61002bbc80620803d970007b882b0bc158800c007990801ac068600001c0800853195f48807e0381cc00120801ad7001ae880b6080368f0004b4805a0810e8012c05e7b0016e0586c401540801e3d00128480141358e400160802b7b00dde88006,
  0x5d85b80028080266f078ca8800c080103d019b3080e40806be1002d78805055ea88003a28d07c001e45aa5800380807bb30073d880241d89400016486e7c00420804e1702997080180801ee30053a080420801cb71c47cc80060385500056080008908000c523f6a5001c08095e300063c805008054f7004834813c479e5c0120082afd10000e482600899540280080125f0d52dc8054080055d00cf0c8054080028326be3c8002164e000048085fa890000b0800a0801d3f0108cc80300240cc000e0820f27000520804c080127919c5a8800208001eb01feac80660899efb0000f8803008ca980012080247d00166c80340808baf0109a4801e1b3c900078080153d042f60816a761c5c001020cc7c01d608000491eba4080360805aa9005ccc807e08006f1002008805808112eb000c48803608004bdbc8e248110080cdd90088ac81780800e170010a4802a080028705c08880b0618958002a08005c9479adc8144,
  0x800b23b9b590801e080025701cd04801208008f587d7d08072cb58840012080152b159ca8805008a6f870000288004080476f0059a0803801ccf0003442e658000615eb8c001a080b25b00347880103a7988003c01dd3000ea1b1404009e08083e9000520803a0800d0338dc54801e08000df025170800e98e9fc00280803f910016ec813208001d319d160800e05f3bc040008032c900162c801404444c000a080049d026508802a04c4640012080006108000832ab8510048080006d035e80808008000d3013e808096080052904147c806608018d100d318805a3b584400307a6bf400220800161043a7080080800ed100122080400803e87001f208050030800002e08005f3004524807a0800d3f004af0828008026c9006b1080480800d0f028860801e0473dc000e025168001e8c363c00060807bc7000580801234d22404f24732480060168e68000608001fd130cf4805a,
  0x801c3300b094801408ed5c0018041804005a08f802d00001080609af130009c08597650000c8821a40481405004f5f34001e58fd0800600800097080017f029999006446e720001a327db400780802a9700062c8034066654003001d48400140c3c94001680d960003050fa00002a21335400b00805c75000ac480044dd444001e080079d004368803c080048b0056708074377d98002a0801c4b003afc805208001f7927e70803008f7f000121f916400a40800e1700146c80580801da7129e04800e080358f001ca880420803cbf00a12c8070084e00b00011480ba9546c000aa0801cf9003c5c807c0803e23000ad48164091a9c0540038294023a082d60d0001d8800a31c65c0006097308001a3b0e6c00040800053260934802408002e70498fc80262b77b800647b8880004408006b900831880300808b93013c488034,
  0x8021dd004aac8102125310010a080035b0057f4801008130450004a48054a28f7c001402393c00be8460300060239190000809c20000280800a8b01a610806204009c000a08018d90add1880140b97d0001c080006b08003df063319001e4d71a4003e08003d7859e40805a467abc001e080b5ed0002308064080065500f438800e0800755007fc48046080438d000c6081d60811a3b00073c80a00800907261b0481c8059e5c019a0803bd10078508018080045d28ec80805a0801357006574819016e45c014a08000a72b5af880181a2a58000c080046921f570802c08002573216e8803c08006f7002200807e0bc3cc001e0800b9b00309880300d8958004602bd4c000e08035a1008e408006080384b007f6480600a6fc400100800b3f253cbc800ec525e80088080856300fca8803c080560f015f90808c0d3658003008015bb0010a88088080134f00190880360816f0f0004148150,
  0x803ea1002af880ac08055a90303f080120805b19009114804e0801a4d03fbd0806608000e508000f1013c2d001e08019cf0108d8802608325df0005bc809008003fd00ca2480160802e7f005fd0802c05fae8009008079cf007748801c0800805019e60802aa6fcbc001208001df008b38803216bf5c005208015cd01f32080261471fc001e08000ad080015103f18900340800301005f10802a377fdc003808000430c34c4c0c6080058f640b20809a0987b404b6080dd5f000fc080f20800aa901480c801c03e8d400360800a63001fc8801a0802d9d0015c48006035b280042081c00100058c840e08019ab0e8f78801e08000e90669dc802a08027370023788034080072701d760805c09fa7e9000008801208002a13b6dbc800a971eb000241fd7a8000c08007eb00a2308032080e19700010480040a9c8c001835928c00729a7bb0008a0884e7500003c80f2080035509f5188274b80290026a08032d10783cc810a080153d001bc880fa,
  0x35db140004263994001e08f238d00003080660800115080029500d23d007abd1fd000ee2741c4004443ce64007008012cd0026ac8032080015d080026b0b5e294534080101f00728080161d4bf400a4a69f240016080259f00cc60805c082e98008e08658db00005480180304ec008408001cd1b957c802605003800400207a8003c060a50008408006fb016ab88042083dbd700021c80680f6c4400ae01d6980010064218001a2a8294001608449f9000048803208002690ad02480a091653c00060801867074e08801484b78000460801343000f9c80781ac76c008609cb36b000008809408784bb0000f0868008000ad050dd080e4080275f000818805201f4c4004a08027a701abf0800c3153580082082271100021c80360800b8d6af998804e08000fb08004d502eb5500488311ec00ae0805093001440801402774800100803afd0013f8801e08078fb001014801a,
  0x2e800000540800cc7003e8880aa19dd1c01740830cc007205b3b8056a1a1184010203c8e0002e080108501761c801e11ba2800a80dbd68004e0800137249384805c08000bfcf502480304605dc000c1147f4001603df80007808007550061b0803c0804483038f288012c8d39c00060af8d8004a0845857000074802e08032e908d0d8800c2012a0004e081ee53000084808408140fb0007bc800e08000c732ed608078ca2910004e080075712bbc4801e0801843001028803a2d7a1c000c08366a300015c802405019c00a208000350d8cc0802a080d7150012cc805a2821080014084af0006a082434d00009c80a20800c6d0049988120081285d0020b880361fb02403bc5271c400babf88a0018a0d158c001803b2740032085bbdd000058803c0bf84000766296ac000e0acd68006c08cbdb90000208066,
  0x80009517623080180802cdb003b80802a08001250e6e2480580803b5905628c80785ceb0c007408094090009a4802e08016070029b880a40800c5f2a4700803a08007f700a41c805a08004a90156d880025ff7dc001c0800a31001d94804808001f7014874801808001c148ec6480020801327004b2880c60800ec31bb5f480480800eb900edbc800a021c7800302733a800540805413007f20809c08081430013988042080006502becc80f80800409a67bcc81c808001850488548042080095fa87c60813608cebc03fc0800ad9008d9c80ba8cc418002a46cee4008408416390001d4806208001df013c28803c0800cbb001c3080100c31b0001e39b49c000e01a99800660886fb700005c801e080dbaf00053080943e4ee800323a4b3c00060802e1f065db8803408056ff0022b0800c083fe7d0000a8801222554c00147b39dc005a866bb8006608013f900160c807e0800b47232ff08018019ee00070,
  0x8001370800175037c7500da081176700020880640800c956b2b00800201ee0c00120801c8d08f098801c38da200038c859d000b40800d814ab8f8810008001b708005d100ab19000e0bf80c002208013eb00a09880d80800a8b005808803008000594e73688008080055d046078804e077f5c0046078660008408148310019c8805c03a42001a2080098913068c8512084e3800465aba0c0050080886100023c8036080107906d360800a08000b540ee4c80143425cc0042080158f01ac60801e0809f8f00716c8064083c8e9000144801e0238e0007208000e9c7cf5c80263e43b0003a080112d281a2480021b87f800b20a7ea7900000c805003095c00220f50d00024082c7970007688024080015d455ee08038080189b0c463080460ed06c001808cf5ef00006c81260199f8000e081564d002b9c802a080026b29468888bc68f880001e08010bb00c68480180311040008081a5430002d4802a,
  0x800d4f00a77c801a202be0000a08002575f3dfc80060801c3310fe00800802b73000343f5688000e02282c00300af6fc002a1c7a58007c1c1340001a0805387001a3c80640cf5ac0054080003d146dfc801a0a3411f000008807c2e6b30005408003ad1b850883e4080458f00198081560804e91000a14800e0800b3f0b1298805a080491f00072480460800265080041b006a9900260803325024f44802e01ebd0000205f12c001e9d21f000122337d400640842cdd00018c8024080072765a00c805a085f4a30000d8800e2f29f40024080f3fb00086c803c01d1a4001e143f5000045cfdd800200806a930014c8800a080044500623480680800ef900f61c803608031db057c28803c080281f007b8080060cb42c0058080011908002690e2a1d003e08003770fd2b8805a1d963c006417ef1401a4081bd310000fc824c421fa401b80802a8902f714820a13db780076,
  0x80006d08001f30eb3ad00700f2b44009605b2f0005c0f47080022311a6c001483063c000601e9e000a87ee1b00028744900006008001990b8140c054080038f08004d50094f900300800097110508803256e99c009a0263a000800800655249b2080c4080153d001ff88446024f5c01900d38e400380800c9d09dff4808408003cb024a04808a0803e6300052080c008317170000a080780889cd5000050808208004cd00576c803004b81c003c1345a4004a1a840000162e64dc00081dc53400520831663000060800e08005990dcd148016080274d019848805432ffd000180800935031e00800208007cd08007f70021d5001e08047b1004c408130080003b08005ab08af610164218a680102080164500679c80e80372e400c014793c007a08000a708000b501535101442f89b80354413f2000220c7a04008654e9500082080052725904480367edf200006,
  0x80071f03395880302d1fa8000a080723b0019a4803864da7c00182f75fc0028080141b0011f4801e08051a300175880080220880028080051b061c38803208046c702bafc802801f2fc002a90cc3007b2080c2050069748028080d69d007b3c8048230ea4003c04c164000e0800335038fc8801e09a4a4003c08071590061fc8010080316101128c8036080813b000378805c080da5d00104080300800dbd051ca081d8080004f0c9db08068d4c7a0004643728c001a096fa000044ed488001420f8d0001c032ef800484eacf8006e080135d00fdc4806008035dd000424800a146a180018b978e8001e0801d23002844859c0801c27030ee4804608398990002588012091c2c0042080052700a0e0807e08002f9a48b8480c6080010108001072ebc19000e08331af00016c805808c3d3700003c800e084d10001808002417d270080b808000b5058230801a1e202400c0,
  0x80afbb0023dc801e0802047000c3080840800d7900847880122f9f7c00300207fc00368b6d58013e08008210bed34801408005570047cc805870f1dc00c02263d401f20c1c200188080474b0153108066082c4d300038c801c08a5fd900003c803e080067f0072d080a20800c41086b4c80400801583001044801e080080569eaf0803608005d500696c80b6080013308005110161d90006083f035000244803a080a64b00187883cc08005cb031920800e0800e570010c480060801fe10043a8806c080008b3a47a080ba085ea4001c080531500141c800209ab0f7000010807e322fe40004068304001403df1c00100802ce903636c800c080085900e904806c536664019e4b2388006005ee48022408001fd025330804008008bd44d1b080500385f0004e0caf6c004e0800d69004b68802a175b4c00160805bb10002888006080e25b0006b48068071f74004e0800137015d6080d208583cd0002448072,
  0x80160f00de48821e0c00bc0238b3d6b40192080026b15d7b8802c425e100054080044300387880360237ec006a33346800140800bc30030e0807c0802d3b01366880b630c1fc002e080015d00c1208054048a68002416503000020803c3500ad24808a05a7a8001608000f1032994805c08001eb2c70dc805a58000028fdbd8c08208040b1000504810e039ea000a4080266f000958848c08011e714dc80822801a750005e0800d8d00cfb4801e08023d5005cb8800228c9f4000c375c14001032c334003271e2280022304884000c089f7c0036080149936ff3080180806785000c60802608001bb00c54480b208008bf037a70800c0805803000348800c2040c00030080008b08000b51f4fa100ae032e2c00c80462f40006690de8001c080041900567080661b82bc003e080675b003388803c080044f016cd0805a354fa4003c08437d7000094801c,
  0x800a3901ae1080064c3b64003ccfc77c00720d8c6800ee590d9c00d4080052f00a57c800a0802a5500351080240824433000bb8802a36e31c01aa591e40001e08001cf00b01c801a03955000124f7344001208024a100084880400801091003e8880ba08039230039e480320804a0f002210803406bf88033005c0b800020a267d100001480220266a0005a7a69c400560801da701aa40826e2c4b940002026d2000ba08673850001f48090286a8c000608d0400054080016f0800293016359001208037f70248fc802e0802395006468800e26282c003a1d29c8004a08087c5001684801808e6305000044807208010e7116fe0803a08027af0f2e2c82d006b9f4003239d168000a08137350003fc800c083ceb10002f480c80800aed192b14807801987c008e080005308005d502f161002637a3e4002483aa240022656c5800bc080229d0b5e50801c,
  0x807ebb0026d8806a02c0c40002288d000088080052737cc508086142a54003008000e305bb1c81a406368c02b0758b1401b0080102b15b6348230040bdc004808020c307f31c800c0ffa9c0004078864003608008293729008012080003508000e504c6bd004408004eb407204800408099bf0002ac8002081500b000128803002a2f8010e08003fb00b01480280572dc0060089bbb10000e480b4086bb150000cc80506a8e540004080078b013f5c805c081c3cf0000f484d208002390d00b081aa08004818e604482421e279800fa081539b000a2c803e08008db005df880061bec5c00660973891000010801c08014590081d8802a023d24001ed80df8001e080033b4540bc80080802c770665e480340800bcf007c8c8030080177b0050dc80540989c40036034d400014080155f0105e8800c0809635000a008018272bf0006008029110987b08244080313901ebb88398054d580054,
  0x431a8001e08004a9046c24804262f97802a45e3fb002ea0809c650006f4808a7f17380036080170f002f5c8076080011b08b650802a72bf3400d23b94780084080040f00b9d0807e02db7c001468522c002aa593b8001e0800e0902debc80940800e1d183b34800c080329f049d3480026bd8a80028080a29b0088988008422ac8006602cec400100800dc90088a482301631cc033c081a5c30006ac8022054ed0001a0805123000cac800c1c280c000c03982c00102cfc940048641784007208b3e67000018803208003b900659c804c0800eb106a7348008098ce9f00001c82bc08000df08001f301245d00360800bb70175c880661356cc00f6218c7000020ac0b4002a08009eb00767880100800e3b01d538803c080281b00d020802a080792b0036e4804801e7a4001408000970194a4808a084ba090000408082216dd4006013dc640092,
  0x802fab00152880d0081330100034883140621a00018080254301cbd0800a0800fd15a10ec80021511080004081c46f000db080780803a03000ba080b654ff4c00b208007bb551d30808c2351d801a80804cfd0003d88056024274002a088857900002880368435e4000a08003a11b5358808c60a9d000285673c00086afaa7c000c08bec790000148046080a9fd000c3081020975ec700000c80361db9e000fc01fb4801a40800185ca326082ca080abaf003eac80de080f3770002d0800e048d7c00367154c8001008003cb8124488038080031d260d688046080032b034e54806815590c01440c6a015000004809a27ab600116a2e89c002a45f220011e02a2ac003e067b88002a4a404c000a035040001a3c493c002408000c5080041901522500d83a3cfc00220801867016b3081f80800737018de0802a08001d301584c80440805f5d001e4c8036,
  0x88868005465e16000100801b7f004800804a18a24c001808010f3002ccc800a0815c41002f88809e08310c300024480360f8a8000060801537043774801208000530fa8d0804c0231d800380800c950257d8801804b778003c06c0e0004208004e1003c148072080109d3d940880e21656fc0020a82cfc011804e09c0104080325d02c6bc810208220090001b8804610000612b6c2c804801cdc4003208001fd0770688046540da4004e080017f15a95080d408001a505639883f00802531000848801808044ab01f37880c60800107010514803c080c90500935c804608034af002718801e080236b03009c800c0805afd000cb480320f3b3000460800f471047fc80563898e80004080155f002d908014025f28002272438c00244fa0dc00ba08000c1280de880900811905000768842e0b7b8b30000048024080004f1504dc80162c48e8002a2f26ec003625f0c80068,
  0x4bcc400060800313007d48804c08000610bd420800e24ac54002e08131b3000168802a260a9c00080848b4500008c802816902c003e0800617a1ccd8812402b170009e1203c405fa0801cb51bdd80803a088a12d00012c80122693580024080c24d0076e0801201dc1c001a08021b3001168800c08743c5000050805a57b584000a33457800aa080019100dc64804608002d70072d8808a0800f430011ac802a0801e6d002b2080620800d1308810c8084081efdf0001cc80480805dc1000c34800a03b73000f2080514901f8f480a608003712848808002434dd400302af79c00163e9df0013808001f75e3380841436ae1800067a9c9403480802a1d000774807801e90c00180800e750032348002092d8800280978d800200cb30800a82068b8006c3b9ea000d2088996900001c80180803d3301b0ec803a08007ed00bce8802a025074003e,
  0x62a13800540800151014580801408e2ad50000588042080006b11a09480782cd904021a080004f0427b080385f8b40000408030d10018a880380800acf03b9c8801233e56c003005691400280800175a060a4801208f7d11000030801813fc20005a08070e50072fc806608231670004e0801e08005150e12ac800808021c10027dc8024080006504a5e481920803ec300e218802202733c07da0803ec90005d08086080205107a7dc802808180cb000a448002081b92b000730800a080001f0800119715d0500500801db700139c801608001bb0237f0801e0801d2104fe24801208035a10656d0801e1a8164000814074c0018080460304c544801605977800560e612c001c08023351182fc801e224808003808029f30006c8800a095fb8100000c8032080025f006fa080241457a80066081981f00011c8016084ad4f00036080ba0d875c023a080035b038b08801808000e3025ba8800e0803b53005eac8078d0b08c003c,
  0x800709744060800c0e7c4800200804a39005bd880242cb34000f00801d9900fd608010379bc0004e0804ab1000ef480320b94400024408de8001e080da150007b4800a081485500040880920800e7d1b12ec801019b57c002624620800a208092c500260c81540803761000834818e19c4b002a02767d0003004e590002214de64004405a71c010e11f4b802500800a93002dd880020800b1b052424805a54a270000a58d55c008a46ebb800120f65f40026683528001e03b0e400a61afcd00054080223900b8c880320893bc003416a3640044042934002e0800463005bf8806c48d02000660800f0703729c803601dce8012e0855d4010c080006b08002e30a1515000e03ee88011e080062322217480e00810073001cb48214391dc40158081700b0006dc805a08f3bd1000010800a08116c3000444802a,
  0x55b84001e0800db754a2d8805c0811ce900118080220805c770114fc801a081231f0016a8800a0809ac30001a480480801a6b006744801e191a78001e0800e2f23aaa4803082d64c002a08013c3147c788006080702700c5ac800c080002508000c1455665005c0802195058a5482100803bb903715480045da974001238da500006080d5370001448078080087105f034801814f304007e3ac698010a052da4005408008531cc45c811e08000bf710850811609ed1c009c0800a7509e02c82584e5524000a0801ce10080b880540801091004b60801208000bf08000c50735b5000c047b2c007e0e2ae8007439be00007e323084008e0801e2f011f28830e1842040018080139f002fa4802e0a52400104080f25f000478803c084957d0001c0804604d94c005408018e500bb5c806e501d7000bac07474001c076ac40048025e9c015e080bce100033881020801b23062ac4806a,
  0x800449016480803c08015370f0428803c08161a100281084c00801613000a50814c0800335087568829432deb0003408cea470000188030570d3800b00800565003358807e543dc4002411a92c001667bdc8001220000052e6a0480a808012af3ae924806e16f868006a08086170080dc801e10000475d8088805408932f9000090801a0aca5400581f6fec0026080531d000c80801808058150015d080040801609000c1880060802beb004fd4802c1924dc001e080544100ca4880662296c401560a4ed91000010803c2c81c8036c081a0990009a0804c080071f0021188078080059902de5881b20bc794034e02fed8006a0800407030e94803c08fafc0008080033516e88c800602e3f000223c3b1c001808129c700050480060801b730030308006080018538b71c80a8080013d567594803008002a500c5948068089ee4b00002c80820800e3b0111608012080028d656a0c80140bdb840010,
  0x8000291c28f480320825165000200800a291414000e08003b3467e70805830eb20022e21aa940036044dd80014080bc99004bd0800c08001eb009de88088080009738b788823a08026270010a481d404163400329c3ec8003482e7e0006208a21630000348024080038f02554c800a5b7d00006c0800c5b0033488008331eb800483445780034080c39d0052e0801a08235bd0005148040080c13300054c800e0800e9b0031908036083e96b0000a480964b0818011e10713c000608012df3505b08086080052f0787ac80fc8f76a4021c0800617005e248208085e4bd0001a4803c0800fad09dddc80d40bc06c01ea080595d0046b081a008001a5043ff0801007a9100042080035b39c984801e08086b30002d08008080008908003a109bb0100240808fad002768801c585d800042082c11f00039c804a082e3cd0000f8800c080068315bc308004081a2eb0006d880ae1928ac005c43f45c005a,
  0x40801c02b208000df0c09b880e40800e1700179080240800745348b48802808046cf016cf880427e3bdc00480eedac003808006230068e4802208001b7094710802a0806d7b004be4800e0800191108fe0800a01e234009c0bf2a4013e0802659085578821004300802be1f0434001e0800a6f00e700800208007c30a2284801e82e140001e05075c001808098c9006a94802a04e200001e2478a4004614a07800260801c2d00139480640800d552d57fc8122b8ece000e808002dd01c89080da0801613004edc8096080152b00151080c4512cb8004208008f54bb8ec80180800fd104065c829c61135c00120801835002968803408854e3000090807e08066cd017e5c81f80800a39003fb480440809cbb001c84805a05a118007208012b904b3448060080015135e54480b825b4d400500831469000134808208008e90de33080a42480c80010080187f000a98817caa941001c6,
  0x8002811e3a5c850a0b8ec0004a08001eb08003a9009d3d007ed9e1d000ee1e6ce4004288ccb0007e1ce2c400020800f67034b10804608349010000fc800c027c24001408010f34940b480540801669038ac48010080010105223c8038080059f0d127c809408000fb080030103d2cd00ec080052f224fb4810009bb2c00da02d1e8007e08009a301c094802208007cf004e78805c0802d4900212081620801867004c3c823415194c00dc080472f0030e480de0803cbf006180802a08c3c430000248024080008302472c806e08000fb08001f702fee9008e08000e908001a501da9d00360800265024480806c080033b94bd9880301a00b8003202db2c00120802975001240801808059b3005710804208008330e925480042d78e40056c9dd9801c82aab580364d12500000636cd8c003c08133630006848006081d87300075080440b5558002a3ec29c004219c0d000d602e59c004a022a50011a,
  0x24d9c0336bb0478003a07f404001814379c008c08dfadd00005c8076080292302dab08024080b9f9000558803c080010704773080ae1d175c007803798c003e07f988002812520800fe0800ae502c654802a1b6db8003603a0dc01c60216f001ce1b489c00200809ac7005144803a0802291002ee080500800e875495c08040080006b3cf0c0803208001a3178d1480360800be149cf1080827b6d5c0480080031328125c80c0a42bb400020802d890578f8800a08009e3001c8c803c08000d31276bc800e2cd7c000060804d27026dd4804c020cc40032046f7800847215700012080dac30003ac80040800dcd007ac48074397664000a080084142d5d8800ecd30f401660803bb90034208056025bf400880ed78c000e08000c1080011b4ac879002a0803991041d5c80045ef65c007408017f50012ac802a08002dd08005290052110058080001f19d7008096,
  0xca963400180901fc00360804fd9001b50808238dbf4001220131800d20812b110002948044080c8f90016048018086249500003481501d96140222080289f0036f8813c08003ad00d4d08008060da0002e08001bb08002ab02ef75001e0e54580012044e5c00660800d3d002028803608036e307cf5c802cab21d4001259dad000e8082409d0001208332080110523e20480ae080f2bd000260803008001b700c8c0804860967000f05d6c50005e0a9c5c00481d7dec0126080088300604880265019f4003408042c50005f480240800dd302cd6c805008002951dab8c801c42801c00060800511110d4880240800815003b10804808002c507c9808104080954b00051880164d7504001813b0fc002c1100fc005808016b503e6ac8018aa4d740038084c1c50000648130080061100363c80da08009e3024160804e0801c8b005fb4805813920c000c0800067080009704bf3d008c,
  0x59eec0024080064700a35c803208327d30002f880180ded180004080ba25000900800c080143b04bbb88048026f5800080800161d28f48817e08001b1014ea481c235e57800504b8498002e08098c3000abc806e04e7d000c40c379804fa16837c005a0efb400006051724002e082f9cf00043880f208b84c0010088661b00009c802a195f00002c080050b0081b880103ddbc8000889882800422b8e2c005e080026b05578880600800be10c2b38800e08083290002848034080020b33ff548054081937b000a44800608048a100744080180800851140130805408000df08002b302d4990098080bd9b0003e8826e08002f502118c807402b75400420800b89010190801e080265303d19c8046080159703c1088024083adab0005a0801208206f900014480baa22b680078080156b007428806cb67180001e06f8dc003255e5e0043e080059508006470066ed004608004eb018a688056,
  0x803e87037a28809e0807e2f00efcc80cc05ce4c003008011d10056548082080009d10b5d080f0080064d025ad082340dc998002602fa8c00100c615c002cbbfe6400480800e270014a4804208006fb3cc35081540800c61058f98828e080456103c1bc8072080013d07e9a8801a08019b1002c84806c041a7c00120474c801180800551003e58804a01eb9c00f40c7974008609c520000a0800b2d00a65c803e0d2b300018080118300fb60801e023c3c0006114ff80004277b90003c0801b25003348802a0241bc0050085575700008c801c080007f08000dfa0c11d026c0805fd5000cd4804c0822b1f000714818e8bd860036c045f2800100819ad50003188014080028314150080b8026d30007e13316400180ccbf4001808095b700f24c807408003cb01371480289aa9dc003802f02c0064080038f24b55c809008016390011c4802a08001670179d08036,
  0x12c8580006080064903d6d4801a0a860030000088042080045508004c10033f50012081bd0d0000808006026c5400242330d40256082571b000a80834408067ab003f2881620fcefc0064023e1400360815e9f002a00800c081ec590005588008080025108005c9007719002e04c86c007a0802149004f8880400800955057d08806e92da1c0006080208901e82080162f2c74004408d2d40144041f84016208001510562a0801608003710040ec8012050a3000903191d0000c1f5f4800560844f7700017c8076081e26500060082a0080092f392c4080c06a584003ea0801b91001ddc8026080161b01ace0802e7565f4000e08033470088488006082461d0004ac800a08199a5000918801a04a14c004c14411400260803b5903eab0801e0c078400060aa0271000008801e21f1dc003608003b985438080160b2c8c00bc080073700529c80640800209100bfc804879d934001e,
  0x808105004e34801e0223a8006c080049305f180803c020b8800603b67b8002209cceb300000c80900473f4001e080a3db000378808c035bd0002402e4d80034080011513722080de48d65c0294080002b07a994806608c393700003080320801543000de4807c0814ee5000954810808c1bf70000248030080aeb90088a480201776ac000c23575401200824bc900052c802a0c45880054098c9cb000010804616ad6c016a080e61d001270800408004a30508388080044e880166053dcc00d2058818000841c34800420806b11001244807c08001751093ec80244f8d2c00320803533002840805a0837f07000074807802dd94003c0800251011fa480300807edf00037c80066f3e08001842d0a8001608682f300008480ae04b180022269467401441ab914001a714e8000b40800eb7001cd8800a08041cb01c8b4804408000ef0c8b9c800a,
  0x8007c900ec88800808c69410000288036064f340040080013900e5a4801e08000610331b080680938649000020800a01abec0050080d4150001848070175dac00b008018d70206d4805402628400120800a859f6b608030080091d4b6e00800c08000e9080028d0454d9007e080011b018cec80a00837d8f0000cc8024080006d1ecf24802608001df40b728807608005570508d481264b1e6004c40803ab7000a58801edaadc4004e0800a8102c68080120800aab00e8e480280800907037a64806e08001d3016d50801e54b8ac001203c4900034080035f0b95c8815256826401ec080042741fd5c8070116904000c08085ff00a6148060080469d000a148002080151100c7d0801007e0f0000cac4b08007a0804ed700086c8046080c6550061c8800c086460001a2978a400464853a0003c0803d7b013128840e0800137080022307d43d020007466c0022080005306d0088008116fc800106fdfc80002,
  0x80072714bd28800e1193a4004808138ef00035c801c0801f39003c848096a0f1e8002a08008bd002f1c800804b3ec00100a76940030088dccd00002480960800c4101bc4880661e91ec00300803b7b025494801208000b50237a88012081ec910007d4805a02e38000ea085bcab000114800c0806f1100071480a40800805009f94803c0800e35044e0c809a7f7160002a50d9b4002c08216230001e4802e080122930d878801e16c56c001e252120006c147e28003c081daa3000150801e0816105000b1c808c0cf8fc004236a7d80070080b40b00223880080246980060080045d056bb88054080357b00272081060af3d40152131330007cac01b800840800be90345f08018080035b13f5c0816801be100306089447500006c800c08002950162b4805a413b080024022dd0000e2022dc0036057b08007209817c0070080109100207c822e,
  0x801b2f1e1608821e01b07c00520889f8008008072cb001aa8802e01e9540006c471900012080a1c5008a6c80089da33c007808da53300001480ca2495e8003e08182a50004ac801c503fc400623d6ee0001c05320800c241ab0c0006266798007891c618011801c428033808066c500077880700384a8000808016af00530880ac6270c000ba08000ef0fe31c81024c9878006e79aeac002a0873e8000a0335f4004808001190281ac80021d9150000604282400120349c0007e08048a1000c5c803a29c85000f008081c7003c308014080021d03b0a8824c75d2d000ac080074f0455b8807a0801e1704776480f60800175870e3881440800dc9004b1080a6c0b28c00440a2d8400480801f750018ec832a63323800341edef000140815fa10000b88016080a379002dfc801e080062b0564c0803c,
  0x286dc0016080643900039080680804e850007a0802218f03c0062023a28002208222830003b480560899a5d000028803c03e170001e080016f014884802a08022e1033620804e143f0c0082c9edc000620819edf001e5c804601a850002a0429b40080080c551005b8480b8080014b0dee1c80260812121003ca0800a080067903906c8428c170cc0058080111516b8c4802a20fec8002c161c200118080012508004cd00d9b1034404221800600801a7b02b4a880700804e050024d8803202c56c005896be8c0008021cf40034080011b080055d01c9bd003e08082d50083c080300801b7f008b6080160811de50011ac800808002bd74a96480fa1d001000900804d8100039080184810e00024082988b0000d88038bcf048007c0801d870014d081400806cf5007f9081e04b6f70018c080050929bb9881fc01f560000c080035b065bf88008031898002402dbf0004c,
  0x59cfe40034080576100102c80541f16940006080002b080006141eb01000c080ffa700010880660800d2105348480420800b8d0039a8821e5b6e8c003c080183b00fc7c801628078800c608078dd018864807408006cd21c7b480f6081169f0032a882f215276c00cc08000fb0703ec8066080163d003090802c01d078005e21f8340020111e24009608016a90028d080280800a1f006b408054106f9800201cfd18007c0801f7500b2e080140802ba50059c8801808028490b8cd8808808f625f00004880180800f4f084498803c0853b69000030806804fa800016d2e784001e08010c100baa8822a01d62400043a9884010e1ad5a00060200460010410d31800047c2d50021008002f501bb70830608007b5028b0cc0802a05d40012178180006c4df018001e080d1ff002204807e0800b9300c7f0800a08f7b7100002480262d3a30000a0253a40050,
  0x2d6738002496780000208dba40003a01971c0008031da400820800f4d008d48801408009fd02a0b0807001d010001809b70000e40800d81022428831408001f7025f3086700ddd30000c08008a55bb558800e080151100e6e48006080096b124990800a03dc5c001e01b4e0002a270b94002608000b309fb00803c0810bbf001388800a3dc944000e080176300161880188197a8006a08abac001408082b1001bc4801e080d577003cb08010080161b010d108012080321d000954804208000fb017bf8804408002870afe20800663a3cc001608053e90019c88002076bf4005a05f39000120315c4002a08002bd1d739880100801feb0d285880c205afec034e871148003c0800269013a80800408a7ba9000048804e0800f594004ac80d4144b44006a080510b0046e080180804339000d50804e07559400260e8fb800908a57080006,
  0x19d5d801c82a6c980034080d981004830800e1b2054001c04cf740006d64cd0003201f2dc00220801271002208802a0911c400b05d11b400282c56140030080f9a90001d4809608001910096488068065f08001659c8d4003c080058f0830c48006080acab00070880200800607131948800c029800001c0e815800843a89c00050081f5550000e0802801f2f0002c9ba5f800180802a6b009d7880241f970000520802bf90075e48018080107b0025748086216020008808001af00f990817a08030d7000abc8048080017b080056500c0fd00261adbc0005215cc0c02d808063d900023c8544080011b163e24804e08001f758b078805c0cb7500016087942900008480140805a01000374808408010a50b1ab480100f0ec400082d7fcc00060801bef0082b8800408a31bd000030802a080416b000924800817ed9c00ba080191b000d588028,
  0x142698007a080a9370075d4800a107550006e2854ac024a082a95f00018080240800371028308807e3307d400960800053080022d0fc5d100120800985001c748020080a17d0001cc803a0244f8000e080076d0d9694802e1b9240006672423c003c08075bb00146480200bcc2c003c0801723004ec48034356bec00180802b3d0142ec80020c46a80066080033b007d6c801208004bd004d08800c654620005ace1d9c02a6020120023e080136d001efc803808001af00e894803c08001752380fc803c1464dc00ea082d48b00013083160841c4700057c80385427d400162fe0f8001204b21c002a080095f08e2f08002a764dc00220c6198000ea3fe8c01609592a40026080002f05eb40c028080187714e1d080420800dd50011dc8032023048004801f5b800dc940d40000c0800665020b08801a3525ac002278969006a4,
  0x81825f0000a8802608089cf00ef9c805408004a300608c80042efac40060080233300d56c80ae0801f1b00ff9081b80c1580000a0d202400420251b8001a0802267016ef4802a08009430072a0801e080061700337480120802bcd0154008016d254fc000c08979f30000cc80c603a29000961cfc7400480801a05004b9c801e0627a8006e0801e710013b4827c08035a1011fe484e0084aac500022c80400809f230010148002039ca0001c08018df13867880085650180094ad4750008608003370c3f4c80f60a9988003408061cd004bf080261e7f3c001608016a90442c8804e08000f185fbe4802a0802f410009d8808408004cd0089a0803cb62908001e0800455021ce4800608014a10094e0800c0800dff0035e8806c170850000c8d4758005a0f5424003c18d29c002a08000490800061039f19012e08014e300daa4812c0254fc030a0800161080016700fd510056084586900014c8016,
  0x8100e1000558802cd612f0006608000e308003cb0627ed021662ca680022080430700054c804e653bc8001408008cb19ae108004080011508001512bc1890030080063d004c3880f20801f011590ac85c40800d3d0056a4810802ffb4004c03a14c002a080015b18d3808006575154003608001eb0afcc88030d2fbb80018087221100004880900801f67001c688020080022d00c418800c5b480000e201c0bc00900816b170019bc804818fedc003caf6fbc00620804613009310804806e440005413263800100b305800ae0802f8300c4bc805c04cc8400160800bdd001458802a080022d0424d480b4080017503d7048006080001738dab08030729990007e1d7c240006080004717ca7880020805903000b8c803037751c009059f53c02a608001c1080023b0abda90106080553901940481b204e1e8001008006f701444880da12498400104dc8ec002c080164504dc8c80fa,
  0x8013d9001bac805401af0c004808000c1242714803c0819b17000f8c805a4533a00012080959f001b7c80420d2638007808009fd0afdf8804e080610900075480426ea568001808132d90000e8804cd34ca000840598f800509d857800300801c7307ac48805285f0d400f8c756c4016ea5dcb800360275e40066080422f01171080a0080107b34aa3080122cb0bc000c080006b080040909a77d00200b9293f00000480640802cef000eac806008002cf08187c806e08006f100c010802808041350177c08060080006705ee0080c8080038b031310800647a2d404300801051012ce480020803d7b007400800a08062d7025c8c803c080580f000f2480180800935003954804a0726700078084049b0000408034080356500292880500822963000f5880362eb80c014408005f30084f4801c092fdbb00003c808c0787e4001e91a398010c08007e17da8a0800c080393d0431e8800c082888f0000908024,
  0x800ac10025a4807408fcf8300001c81360801d5d0955c880a408002f5005bd081240318780114080069d003fc080081e95f0004606afd4000c3b5e84000208030c702aab8802a584e6400060801709136208801206065c002e027be800c2080099b2127ac80fa0802383002d30832604053400e257bca000c80808bff00e330803a0800a13050bbc800208297b90001188012083fc790000bc8048099ad8f0000148052070a40004802181000962e1e8c00083d74f40076080606b0162d880b60800b3f00227c800a04a688000254f24400d050349c002408157030002348038081e7af00064480946b841c0050080671f0017ec801e080008908da88802eab90e4038a11f3e8022e3678cc002a0804ded024d9881200805afb0004088134080019104fba0814802c7f0009c6c3858000e188f2400280802f11000fcc80200803feb003a848054,
  0x8f056500006480280802d3b00111c8008184f64000c042dc4006427a3bc002c04bff4000608006850e5060817e0802329000864801e0800649944bf8808c0800a6345c8908006080980b005f5c801e089b8030000e88006080121f026cfc805e0800371074d0080420806a3700057c80960816add0012f08054080082104036886ce080035b006eb481a8080434f000b348012022cf8001a080002906e14c80100a42d4000608018c1001ab8801e03ea6c002c071a040094a7b91400423d5c18003edb3ddc0004051354004e080061f0c1f0880260b52d400222a0d6800362f5c44004a026de8001208035330330f4800c03a9fc00523d816800180eb8a8002a080064704e44480d45a1fc4004ead7e60004e975254001e087821b00014880c40801fa50033c081f20800c1101b00c81103dcdec017808157e5000b7c8062061858005e,
  0x9904c004002910c001e08045af002400804808033b9000bd0801a44d64400227a2188002c26cea000360800067041a04806c44afac001c0709bc005a08002cf193710801408129fb001ef88028680e6800b00800f595987788118130ff80024081060006808021d700d6308144adb52801d235724c0026080193102007882dc0803dbb0094a08198080017b00f1d08012080083f01ec9480580806227000774800608042290171f0801e08010fd2e58ac80301eddac00300910eab00003c800e08002cf08007270097890166022404007e037ef0000c04eb88002cb0d5c0000608008050643ac80580804681008d248002080026b37370080162e35fc004808002332f3c6480360831ff7000648801e8f9e14003e73c12001ba08014a1173fdc83720652f801640802e9701720081ba02be84000c080881b0072cc8008080ee4900281c8024080365300262c800c,
  0x800e27018a48800a0800b6f05cfc4803808030d105a49c8046109488006201ba640004089f98b00002480780800c950017dc800843fd8c03060efad002da0803f3d0112d4801408045490202fc8006080d36900020880040807f610023408006154d34001203c45000560e75b4006a08024fb00267080123085ec01947a12bc01180807159008394801e023b3800c60877bc002608044fb00038081082dc410001c0275880048d6aef8002043b93800063d672400480806c19000be4808a41d0e80012c861dc0006080075503519880ee28f0bc000c08007cf0027fc809232acd000160800e17162dec8050080d19500040c80100803dc1008964813208001b7032b2082c6080add1000ed4804601e31800540800d85003ba0804a0800fa3046e8c8010080b82b000b64808c07f93c0496195318001e069084003290bf480006,
  0x806dc10008cc801e08016ed04200880649fc0000018075ed00008627dc00034080161b00e208802a08001df17cd2480e008050ed01a9fc8004a4f96400060800e0922a610805001d0f00180080a40f006830819c080181d09f138855408040a900c6508004080c1030013c8800c0801e6d0434d080440494c800160c9d440026080b7ef0015508046080040f00b6dc807408000e5047b7c80340800175080022d01e295400c080060d00432c808062a32c004e080008b01d500800c08005c90e49f8803a08008e90a212c803872ae8c001c09209400ec962a3400a60804255008f58802419cda0009614c88c003c0d30a4004408013eb0016cc8246080357701d2188210081561f0015c8837c080391d0004b0800c080a1290001f8801207aa6c0002080008914d97080a00838a1f000630801a0803b03006cdc802e12d380009e080285b05e91c808808008f90075cc801a080011b0ebc00801c080073701ca888098,
  0x801613002904805008528c02464e8828013e0809d550010f4803050ade4009a080298f004f988098993e9800f0081a34b00044882e04d6e080098042cb8003c039eb000240a0af650000088010080062b29e0988044080f6370035e0800a080035b02df6c806608002c5012300803c08011c34c9d5880060800595b86cbc8012100009db38ea880ae599ba40002176ff800460c44f400440a56ec013208ca800004737118000c123120003c081607f0008588074080005328d20080182733b0007c080089b007518800c74f04000c20801147071bac82d066f28c016c0ae15c005a05d9f0001e6b148c0018bc934c000610d8c8000e080891b00196c80580fd6ec006e066a30017257303c022a534d1800be0806bdb003aa480320801f0f09ef08803008006bb01f418801002cd48009c081bf23000a20800e,
  0x5fe24001c080276b016d0483c22601b002881d7ac00028ad661000140818b65000418806a0800c11158cc48060080dd3900030c802a645de0005608005290081d480540852b4100036480341080b4019a76c790002e14b734002a08001076c8940801e0c063c00b408124ab00117c806208054eb0130d8801c0803275000720803808003773085308060b9cd50001801c3c00054086b0770000588028449298004201c26c00123c0ae004c408064c900281881f0080fb8f000138800283ffa4008a7c4560002a0441c4002a8a7b38001c110940000e2891a4004008099af0001bc805a0759300002048fbc003436a404002005f83c004c08041f90003fc8072019f680054080016129b920802a08026d5003624810e0800013080002b9dd191002601b254001808068ed0008ec8012080010f0800295012bb1001e080158301732c8028,
  0x8027af060924808010069c003a0802b9700b298800c086bcd500003080240805da9001de8800e080a3a50047bc809608001fd00a420805208025f7001cec81b2048a880114080016f38db30800a8a02ac00540816a7700114c800e0801af30204c8810e0800dcd12337c8064080a91300213c804e0d74d8003c04c4a00012080045d0ded448014080118303bd4c80220804c4b012e108042080289f01d0648074081cdcb001264802e0800e71001158804e082481b0000fc801e028dd0003608000d30800337084025033e04f88800100804adb02fbc8803c0800737050430801e3922bc00d801b20401e6144a38006809bbff9000008800408317dd000060800608008330078cc808a1299c000389b029000100837469000390802c0997b8004608025cf0032c482940e75dc00180801f0d152d3c802008020ef0082c4802408000a308000e50162ed0012b1a8080024bd1a80003059242000780345500012,
  0x600098007809333801d408033790043308066085b7c0058080377504ba1480322974d0004008004076da25080901460d000060286ec000e080142f001778800408000f1080074f01c4a1006c02f14801c2a9cb6c01f80850beb0002dc80e0245f8c02940815f970006d4807c0800101080013707caf500320800f7f00c7308010080002f078030801a16087c00ee08001b1033d20800608005cb00e37c80140808ce30002cc80660803079009920804808040870112f080a608000c101620c80020f26c0001c154e48001e080164f097fec804225af880026059f5c049e6dc9c00024065c480046076854003c080421f000834800e0801a05018368809a08127250027b480020800269080035900d8e1004809a7d3d00001080c6492e2400b26f9660000c08001f30f160880663d7664003008012b504052480200803eef000914800a08003d70608588024080032901ecc080060c22bc003c,
  0x106b5c005e3e7a68006c0851613000120803e26b86401c601e85800020800e8f0895948012039e50004008002a5007b9080c6080075539d97480080541e40028080ad81007eb4800208098dd0017c080cc0800a7b033f08807208086a70021a4833a7707f0015208000a30654a480de027550008209d08c002408088eb002c4c81b00800e3b020c6480020800be99109c0802e3c594c000208b45a1000020801208003f5134f0c80e868d834001a1170b8007c080006b080008b180e4101524e398c009a08005fb0059588042082b925000384800862fa640088080125f109ee4800e084aad1000058802808119e90001f8806608000837eb904805404c77c000e08034e100759881ce38359c021608007cd02cf0081f2053954002e087ae150000c080de0a4d6c006636b0b8001214aa8c0032087216100005080400809343003e70801272e97c001e08004cf8bfa708014,
  0x6f8d90006003d050001e0801c730022bc803208dfdc500001080060f773c003a080004f0800329047eb100f602aa2c01940800fb3008dc4805a01c62801de080afa30006548032080cd150001188418080002f08000e9287e99400685edd4004e08041bd00a1d080626276f4003c04e32c00400801e2500582c805a08002bd021e4080180244b0000e080109d0031e480843d9694003608000830a0d00802e096640500002480686043040016bacb88000e080154900ade480785b2514001c081826f0002f48014030364004202810800160800bcf0192e4803209e22801668c0a24001a8b3bf8000608005a714602c80660800427d26fd0810008000b30cb130813808001a30b54a080480a88d0000808005fb002e40803a790e0c0014080759d00280c82e60800347007b4882e20810777001ddc803c080011501497c8086154610001208074e700314c803603b8000006,
  0x80545f00f25080580950a00008080002f0800071856151002208092e7004f4480782adeb4003808d9c7b000014800a08004bd0d6b78801402a0d0004e15baec002a080004708000532371c1003c0ca1480126082c843000314802417906c009a08006d9438900803210640c000607c9700022cc0054004e043b3000800c84b0000c04c688002a080201100db0480060800ffd003548802a08002410b0b9c802a08003f1059b90805e080058f0029ac80ce0800e2f292978803008000b36547d8803a2e19f4002c08039fb016004810803f814000c0926f31000014804895d88400601c169c02a00800139080018503d2d501540801cf30102fc80622ad8f801240804ccd00db608228145d10005c08017d5002c78805408042970554308064c39cd8002a0800097031d9480e60800371119888809008040db00f718802408000439a402080826a8b64003e08044ad007ae0801608012b904f4dc8012,
  0x80055700840c80380800eb74e62cc80160801a930073f8802409226fb000030801e02244c004ace762000c693b444001c092d5cb00000c808c08085e1001d3c802a250fd0002207095c001e080015b0a281080180801639011a00800208195c002a02a568002a74a4f402402100ac02520a32d001120800c83011dcc83e0426f94007018ec040006430920002408003e5003c488006aeee44000e0e3d100006029d74000a0819b350000f0803c080038bc8eb7880cc228cc000087fd890001c0800115c106388008618418003c10baf0006a0802051033da48050080b53f000914803ccf8d74002232f1c000560801021007cb480a808dce1d00004c817408019db0a0c04805e08010870449a0815008000d3062b808210906ba001c40802b3f001468804008076db0004c882a0081224d0006188032080b9a1008584803a080303b0150c08038,
  0xb0fac01400b63d4010613a2c8005615994c006402da1400e608055e70004d880660cba4400460276600012081d1770001a48332047588004208052450171a4802808003b9088c44806208002090149008010080062301a4608050474ec0002208001251f5ec4801e080027702de4080e408125d1000ca880120c765c00a408003d121fb8c847e082b51300009080061cef54001a151250007ec9c9bc00d60800907599ad88024052da000207ea960004208c14f500001c80060802a730019108040080005904f7d08042084483300051c8006080043f6d998080260801d2116ce4c806a080d481000120801209fe1c0032080051b01e718826e080546d006654813417d03401ba0800e9b056b208092080427300a0b4819e0359c0004c08ddf9300007880200244580058973308001e08000e9024c0c8108081d7730003b480c213cfe800041fd0a00066,
  0x86b23f00006c80c807539401fe08020ef0ed09881ce8aeb840082900b28003e53509c008a409b8801201e31a800060818b9900009480221201c800180800fb512a5a8802408043f10380108078080011905e2c08006080105102d41480ce026638000a08278b90000b48030039f8400020802add000be08082080138b00119481040a0d8401e4084c7990000e4800604c2c000480823383000c9080200801931013c108046024a74001415167c060c0801421008ecc805a08008ad0073d080460a6ffd700000c80380f0394005e5eaa18000640b57c00141e72f40034080052f2a5814802046253c002a08000f10352a88010080021d488c5880441eeb60004c632cb800b008012cd1354e880340801b4100ae008020080307d0014c08006486994003a02e8c0004808000c501a31080121b9f0c004a0803b39008998809c083e597000040823e,
  0x8030ef00114482b61c0c080006085a05900003c80300801543014c4c804a4994d8004e08026c900286480be08000f1080036d00fd21006812db50003a080031303f84c801e7079a000c0080040942606080c808028df0dfc1080121349cc002a080258101427881200802a890c1618801c080157d006360800c050868003eab28c4001e0804e2b0039108042080015103140c80b40801855000f64806616ef58003a089562f00003c80f80849e3700016c80e2c38f10008a0800a7baf92e4848065e29c001a08084230005c880663cbe34000c0bcfcc000a056df00006083cbd500003c801401be2c00043949bc001a08012b5018100807c485e38004ebf2f2c0044080047f03979c80c0080422f03ba148006080637d004378804608a0817000024801402c494016e03bb48004c127f50008a1f84bc01b2063ef8009432d39000361682040018,
  0x8032cb00084c804e080023b09cbd0803e08062db00bfb48076304008007208314bf00008480129b61000008037cd000301d2b50008e0baf54002a0805a5b0003608032080d9a90015d480124a9318004007b5b80008033638001008035c30341b8801808130af0008b8809608000b308000e50e418d005608009c703dbe0800a0324b40018080041909e67c806c08002a500594c800e5f4c98005e1da99c000e91e7f000647207f8002a080236300564c805405ddd4009009e6ebd00000c84e0080100300614481042ec91c02260801e0b073b1880020efa1c00300a954c00467b3e28000802ae080004a3a790003c01eb8800260806e770011bc80760800b1504dd608038044290001808000e5015f8081f6081329700209480020f9e30001c080058106fe2880020802fd10008a4803408075eb000e7c80320801acf005138806477cac002ae,
  0x82501b0006b8801608007c907ca7c802a028c68000671a354004e0810573000d80804804d2b00036080042d049fa4800ecc812800163d719c003008064670015b4801444cb0c001809dcf40012086e1df0000a080120a944400220800e8f0027a8803c865c80004e08fcfdd00003c80681bc2b400a808f98407e008005cb04016c814e3f0b28003008000a301cbd8809e0800d3f04fce4804c0802f6f00504c801208004a3005f10806203046c002a0bfd280028080094f65788880260804ee901d5c4803a0c0ee8000c080085136add0800e03ffa400ee08004c10048d88002076364002e080020b00b748800808007550041d8802e0b0f9400d2080eb3900058880066fd1640026099cb190000108022080081500a374803e0974787000010816ec06a3401560800bdd00e33880160805527000ffc85b40800b2d00241c80760802c77000978800c0cc8100012,
  0x8076210064ec8024080061727c2ac803c08000ad1997048054028374002c066b5400160f3930002c0a970800c6d72144000a080244300547880020800b032f7f14806a0802c35000780800e43dbe400240808cc00dc086fc403b00805b0f00a7a4851003cadc004e04bf68006a05d0cc003019b74400068eb588001408001a308002a10728e100040a4d18002a08000a33404ac801208310cd0000608032643784000c5e0c0c004e080678100041880164b71640072088648b000048802a080079d011d3c80201a8e940012080060da97680803c080293f02451880280806c7d0029b8800e080011b00ee4c80cc080503f000ee481d2541ce0009e09e5cc06ba08010734c8530804e0800f4d1f5104804608000bf7ac658801a0a624c000a377040001a09526c000a08000ef011ec8806c0a5ae0009c0f78d800141ea840000c,
  0x303adc003a08000df080011b26e9e101d4181db80174181f50045803c22000700800047051a80c0144171b8001c0804d05000420801ed0995c00507ccaec0016080da1d0036a8801e08006d905d83480680801da7001424802802034c007e0818bdd0000c0805a647ebc00b4080413b002afc801808b4f0b000084800e2c52e8001608004c7015bdc8060ccdecc004ac3344800060800bcb00b374804808087b300186480060805cd101f2d080162b785c00440802cad000fac809031d704000cd5fa6400100f32dc007208001af08001b7013a41000e080122300236c808404af74007209f158023e0801ac9008e74805c0e412400a0087b4f10000b480c6080043f4a96e88162082e28b0009e48014080663100407c837c0801ead191b2c81b2af9bd00088080016f00e8e08012080162500450c801a2dfba8007227aa2c000c0800a6319523c8022081fbaf000e288006,
  0x58234002e0a04b8002c050de00070207f0001d6081b9830000bc827008125db000184801608001c16b1d6880980207e80094080076d00375080e40827b830000d880324d44f4011a078d70000c08005e703fd2880420808639000e5480ba080019101138080720807c81000fbc80a2083297b000118803a0838147000114803c0800b030017c4803e08220250005f0806403310800180800de5007fc880900cf0180146082aa270000bc805e0b5350000679f8cc00ba08142370000f081563e9eec051208006fb48b840804e080e7fb0001ac80180805b250043fc801edaefb8000c0480a0004e222c4c0058153b640066081348d0006d8803008005d100eda880020c827c0138345eb4001e987778005a1fb0a4001c251a6c00380800fe90017ec803408015d70e83148036032ce80006019e24004e0b136000241db7b80062,
  0x80cfa90040a480180805a67001f4480324245700006290ee400823f27600050080847700f58080060adee4004095877c00a48e1bac00e80800ceb15381c821e08a0a0001002268000861047ec03c02f471c00420800a490040f0805e8336f400120807c370002d080908a0330008a643f2c00120800355007008808c3e71a00046083d24000c0280d4005a476f2800ec080629b0120d0800c058a4800280231180018080a5d9000fa880420643d4005004031c001c261564002408000e503c87c80060800989736428806e5a8a340036217de000d88fa7f000e80800fad3f13e080d27126ec00140806d4f0016f4802402d09400ca02c9e8000e0d81fc00060a15900094080224b002bc8812627d5fc0024080082300813c800220e81000840809cf1000e48805a,
  0x800e270019ec805a08005d1375240838007a5c00090080156b000ca0801002ac000032080150500363480040800337029fc480480802c9f00a8e48150080efad005ba4802a08031730039f0800c080094300ab788018717588003c933f90000e06f6d400b203543000320801fff0f0ba4808a1d4088005411347000162382e4003003bc1c0074251bdc00040800cb901eabc804201eab0000c08001cf49054880683f82b80022081cfa300090c80240e2e54000809694ab00001c806c5859940016080136921cc4880d80800161080033b02ab5903080800eb1043f1880a65aad3400960800bb7503070809608006ad02f5bc8086080e2800e408004c72e5e3083820bfe140020b878dc004e080170f0bb03080706a15b0003e080063d00434c80187266c4002e120948005a080058f0dbe94800e08000e908192880be86ba9400f208012734049a8809a,
  0x5454000c60a035c001e06ed48000c100001708000255761e100200821c2b0006a0800a0d35e40086200e0000340cd2a8000c08017e9000d80804208053470069fc806e0828bc10005e082440221e8001a03070c001c09b0340002527738006c080075703521080460278f40114080119b0012cc80cc02de6400a206aec00006b6a7ec00c0080004725781481fe2378b801ac080306703fb60805a0801ddb03f41c800c0bb93c00780b284400580800b652eba44800eae89d8006c086f0bf000080801e08013eb0124cc801e0959d8001608000c702228480180b1e4c009601bd80002c0800eb902e62881780769c8004a1d5c6c002474be64007e0de32002401068a0005e0802e79005a54809e0802b99004d78801cd94c7000443e6398000a180c3c00540800b290feae4801e080074b00cc90801e,
  0x5d9768005a08029e30090fc802008000df01c814805408db0c700004c800c53717c002a0808c990005b08012080010f08003e5010bbd000c080163309836c801e080543500431880420801d751a0c4480348d52d4036e0ac4f001ba3f6024019208005c9006a9882603ac5c801120800ed50ac6a48024080018508001eb079555004808006550e00ac800c0800c9d4c4d54801a0db5b00054bb79d8001c46521000380802821000940800408005cf0028f88020d9f9a80012084bbc000c0adbcc00f608004810037f08018348d6000b208181f100110480f208096a70029988010080055d003b88800eb7a0c400640800b570056ac808a0800529010440801434afd8024c0806c5901090080160819489000fcc8024080210d0006fc802408022f70042fc84a06bde3c010808008a5001994812008003df34e00480780820a1100008c809008d723700002c803a329fd0004201bfb4002c080052705e6ac800a,
  0x1cf224003283a118007c08025cd001890801e08268b500026480fc01fdc400080800623a147fc8036c70460000c25d108003c0807bfd0099b08024022cb80012080fc950012c48192080136d004600836010000713a10c0800608a16450000dc8070bc679c003c081604b00048c800c055a340008080274d000ae4809c08008f53f499c83f40acf44000255dd1000420803ee70157e4801043ca94001e080023b00e4f080ea080079f00423c8032080474d0175b88004080052f101a908006080141b00948c808c3ee06c0022080e68006609bee1500000c80120809f43000198800c18f30000080c019000be0800233007584807803eb1400d2080a0db0002a0802a082d9770000fc80b46c1c8c015208097330003808070080337903996080060acddc005a081d5750001e0800c6f3bb80048071e3800c2080e1fd001334802e08007270b4978801401a110001c,
  0x801337063b2880022fb684001c66b7b4003c448c5c005a08001eb1f590080260b9eb40162080f01f0002f08094028ed8001e0664a40032080300104cec88018081badb0017c88004080503500d95080f6080378d023e8c801e7650180042080011b2d477c80320f3ca0007c98cef8008c0c5630010249fb1c00460800209080035f00cb41002663617c000a080006d08002950664e1000c08002dd214c08801214a74400c032f88c003e58c4180306080033702fe3c825c0801e6d174e3482d20800a61015ec0802208006f7013d34800c080328d05dffc802c08029f300214c80720816fa90002d88010080433903cb888012081500d002acc800808316f100008c80762723b800840f6720000c080c22f000d08800202aac400820800aab07fd40801a080084184a51c80900800ffb22d61480b20803fdd003a68823a080015b016e9c810a613700002e12d134001a0460f00022,
  0x458c88005c0452200012080006d08000950961f5001804271c003c0802f09001e2c801c1ec1ec00440610940018080365300bbac80049658bc00600899ab5000024800808001af08002dd04c90d00124f59e800583a00f80020d8ed98001c08001c90132c081400a70c001b00800185cd5e60839c080619300e348803c0259300030083cdc70000d080240805197001eb88010080153d05fe68804e08001512ba3ac808a1312f8005a0801da50ffa8c806c050fc4007e08052b1000930821808002b30073008022080850d0044f481281de444000408020fb00687c80240801885012f0c801414f03c001c0800fd9001c2c802a080008b3e8a28801205be84000c0800f0b01feb4803e08177e90021108058080000d22740080802c8f0000be0806fcb014a2481a60800ceb003d1882ac0faa600004086d18004208000a70394bc80420800f5b6036f08018080a0bd0020a0806c6242280030,
  0x56b6e8003a054f6c011a039b700018080226300804080060807edf01629c809815620c00ee052b4801940b830000420d429c003a08016cf00ca68801a080401b008c6c804211d190005808014e30077a0802c08fe01700005880f60804cf300316482640800fb5012bec828ec490e8000609f93401020b4d86d0000088070ba00180048080021d03c1f8800c3a49a00026466354003408000fb0211d4800e0802fed001df0805e03909c000c08025730210e4800e01f52000047171080012081514500146480780800fb3003534802c08000711ed88c800422a064002a08000ef080018d0728d103780851529000120846408255eb0006c88030080142f0050c880040533d000240800dab01a838801e080823100f3fc802a0802fc30275e8800c0800407056c4080060800097080023903f9e5005a37c08000f208005e700525480dc5855c400a803f624000e080373f0137d88010,
  0xa0cdb0004c0808587000288815eb6ea5c00a00376d4000829a97401cc0800737005f4c802608019b1009178800c026b90005208990050000cc802402b6ec006e56ca980046080917b00029480f0080052707da3c806e9bd700006c8527180084088f6110000a08076080059500bfac80181055ac003c0800dcd016a7c80021a68b805ce0800ec301d04c80620800bfb4a6c788072095014f000034801008000490996e4801a0a3c077000010807866f1000096080bc1d000d9c800a080015d5988c080080803979003d7080120808321008fd4811a0a31980010097a5800061400c40042080062b2cd73880140516800016087586b0000cc80960fdba8006e08001b108001fd010b35033a080020ba2319880ae5c3fac00420800755006df8809c08004d501c740801a08009f70092cc8036080023b3f6f2080600b3420007c3063780038080edc5000c58804e53dba400a2,
  0x8740e700002081bc08009490084b8852e0800e8f070f0480340809635000294802a1ae4700060022950001e22b4d40002082e1db00023080180802513005c60804e08022670015ac801c1e650400f80939d8d00001c802a080006708005a702aff900ca0800ad91b093c80260801087006298801c1d17b0001e08004450b445c8014080504500e774800a080018d072558802a2d38f4000c026ab40038332ca4000a080035b1c38a880380fa35800b2080e3d100011480e6080014b00ad3881f60bec8c012608000b3074910803c085439b0001988014233f9002505b149000201201d0010c0823d9b000078804a08001fd055484800423fe14007208168dd001c6880b00bc42800480802e850011f880e4080060d0106a08010a98fc000ce080094f1fc6c480586f9c3c00020802353070df0805e08010b10187ec802c04073c000a08009770064688002080a7d700d96c805819bc240032,
  0x8143c3000194801008011a700c2c4800c081234100456c806c0801fe1003804800c198e34002613800800040801979001a10800e0801c450063bc800a02424000786a70d000063fee140042080e7470003c0801808000490485108008080013d00f700805216d87400304d031c003c08008ad02693480124bb220001e080300d000b04800e0caac8005a27a70c001c9031ec0078023fac002408030e50399b480920800a632d9ac0801808047bf0348d080100826d5300009082ac079848040202c25c017a080202902022080e40805c0f0005288086080011908004a300e5b5006a073398002c112960000a3bce440006080050300c3008020080109100f740800c04ad8800227b9144000208006fd1992e080282a98100008080025108002f9022a01001e0800d0f020a64802a080014b3b7ef0804e056d6400720a55b000c40402d800fca3f2f00008,
  0x8004fd0373f880420806415013644808ca22cb40004173bec000e0800b7b0024f880600648c800ba11281400883f7d340090098f22100000c81460808ec70086d880180d73f80024080232903a9d081e03c7490034008000fb057c90805a087e10900006c8006080042500afb080920800a8105322480040b1a8c0056154198001e2f698400f0080665b00faac804218eae8006c087373300002080b4080023b84c458800a05ed4c003627d758002a06e3dc0036255888008608000df16acb481ec083b6090000a480300800e3b002a4c802a08023a7000920804615117c000e304538005208003c70d36bc804e3e6cb800429ab6e400180800ef9007f74802a080099b01ea50801808005570033c0803c08c00730000188024047400002a0811f51000114803208006d3060ea883cc4f1810035a08004558cc80c8006080a1b7000170802a1000191049c648018,
  0x9440b801d60802659000a2481a408000e90a0e34802e046c080036080131902931c804e0275d0002a08008bf0055d480120800c9d0018a8804201f01401c408c3d6300001482d00b45b4001c0803d7b048804801e445c08007208001911cd73c805a0800455a11ba0804e080010706903c805a02ad500008067c40002e37d9dc0080080025f016bdc80100806d99001404806e38fee8002e08020ef0036b4800e1b4150003c08831b30000f880f60803d2d00346480b20816d53000378800848c718005e08005cb587ebc801e033420004a080014b08003710119bd015405fd3c007e5f7588001e097b49f00000c802c0801ee3000d04805408009c70deca4801c08194950001a48480cf8db4036614e6f8002086ab68001ea67a7c001008005bf01226480141429cc0030060ab4006608007f71dac68801c0800355059700804232886c0056082227d000230801c,
  0x8020650014f0816612ca44003c0800f25006264809c083189b0002c48072080049d1dac3081e20916a05000014802808000c102ae7c819208011a1045cd8803c081e8dd000600800808158ed001e50808a07685c000a081b9f7001488801a080c313001dbc806a3ab24000980803d030008308010085f44f000030803221e3ec002a0801ac9012bd8801214c36c002408007cf2424ec8126030100001603cb7c000c0800b5d008694801a0801147005198803608bda0f00003481ce15aa8000fa080096b001a4c831a0a02dd100000881f801f37800340dda00001808099fb0006f080660ef8bc006cd4c304005c08008513b4fac805402e6ac002e18e070008408058d5007458801e08017f3005f048006042120002c080049d01c76880460899b05000024801408003d702608c803a080006108000f104e2a100d202349c0044051e740018a8e444001c080010d07d9c480501e14140022,
  0x8205930003948190187a94018608061910100c88086020b7c00223d06c800080800923072d58803a08002e700ba0c8020080bafd0001cc801e11cf38001214dadc00420900157000010803c08005cb042898801209d4d400120800a1f0034d0801e05d30400344b30e4003c09fccd300000c8026080cb290003e8801608089b3000cb4803210f85800423c61dc00467380a800b4080021d00a20080921411f40088080f11b0001a485ea0c6698031eb4928400600806421011d5c802a4ae228002871c4d8001208030d1005cac80383ce95400042566a4002a080010108509880320206fc00124c2560001821aeb0001c08054490072d8801808030550481c8800608a7e3f0000b4800808001e7080024b016ab500220e2b78006e027424002e09de3000180b9b80009208e217d00003480ae02ce0000ee0800757171984828a,
  0x3dc4f8003a1fadfc00a40801bd7005b84804208033c1001288807c080011502a900801203465c0050081df270001048034080348101b4ec80205066fc005e0800c5f07eee8808683c3240082020d480026081fc4003a0802e1f00112880740800337010ee0803603745c000c082d55d0000dc80be562b60008c768f680640080100f053e08800e1c874c002e080d4e70004b08014080082306ac48801c0691b0002008001390278308004080146b110a48801e080189d001584803608013d9009b4080600802f0506b10080eaa0df1c00320a4264b000008800a0470dc011c58f474007e7b3380002401c88800544e5690003c08167cf0015f88018080018d1b051880100803be3000648802408191dd001c80804a0803d190007fc802208004d50142c880060800aed002d6c8002080253d011288801c08012791bfba0802008024d70348a080540809a61000328801c3f7a400476,
  0x82db030000a8803c0801c2d003a808176083acbd00028480587a4cfc003008003cb827afc801402165c002a08001eb04ac68801c0801393005f7080021000071164194802208004070044b880ae080218500126c81d002db0c013c0803acd00108c80845c2a4c00140811a79002fbc801e3153f8005208001390b72348012080002b080010141fbe100e608002dd01561c82e6080078d0056e8805c0d1cf00102080010f087814804e080008b0a6a9080226665f400120800869024cd880e40800c7702f940803c1a4438003e04dc540058080017fd6d9f4801251dcc800020802c9f012ee480540800d2b0018f48004100003bc582fc8054080026b6029c4807e080011b09342080200803e870015e0808a080314b002f7480f015c3ac00460802bbd003c60805408005d10834a88012080021d01e8ac8072164af0013e03846c029c08001e7031ed4800c08024c509940c81c8080088300a504819cb71f7400121e76380020,
  0x45240c000e0805d05000968800a01e17400260800443080050b003fe90084d618100226328b6c04d008000a703bf2c802e1a92f8002a0b6c3400440415b4001604e90000380805117014e9080a6080574700720c800e0800e75095e78805e02811c005cbf2724005a080759d00170080060800293057e54804e215bb8004608481910003b4802a080028701d1788044062ab0000602b24c007209ee000084083b13d0000c880281521d8000c08fa3000a808003013186c080de0857340060080204700282c8048138bac00e601d12800ae0800d01005464857408000df24129c8008024164004c84b004003054b1b400120801fd3000ca8802c0288a000300379c000120804cf100411480a84c4a1c008e01eff000780801af300a8c08030080481900a920800e19c0b4002e08003b90568988036616e840042,
  0x80026b02344c800a0801de1090e7080661195440032080227f0868408028828ab0005066b53002ce084559b00003c80aa080025f1884e0824408237190004388084a7cdf000020802f8100478480420939680022362274006e080010d77bb28836a081195f0000e480202c52040018080cf9d00063480040800b4760bde4800608007ed03c1b080368589e4001808006490199d480e606c238001c0800059110a30801402c308000c085d84b00017080160800827077bbc80380cb9e400960812d2d0001188054080068521da0080280800e59006f3081280afd20000a08004ff005b2c846ec4d7f00062021c1c003a080267b0106f8802c0800455012a60800634015c003c68d724003c08005db980e04802a08006ad08f870804c0803d7503ff78807a08004cd0080fc80d2080434f000be0803608003df05e7e4803c081695700089c80220826b3f000e2880c0080048b17941880cc080475d0022208126,
  0x80021d00e08080300a02a0006a0800eed00327c806622a88001260801ec70079148774092304000603a8c00006080601100093c80180804e910004a48002a4330000900800d0f00b9208060279ca000780801c730581b08012043114000a0601c8000608003b9010b9c802c08001f302354c805a0800a210036e08034080016f25a418800e4a7b2400880fea24007802556c0050080150b003b7480cc85e2bc0022080052f01d9a080860800cb52eb5a485260aa89801160cf3ec00724247d8001008066eb01624880e00801a51004b68802a08065b90013fc8006081e649000488809a082569f00107480260b1ee8700000880301822e800a80800503002ee88016067fd4003c0800a7f020e2c804e0801e010079c8809611c814000c08006fb046e24800e080a7230033f880041c39e0000c081799b000348803c08000bf080010f5581b100620804a8700250c807c08005151596e48008,
  0x220c80014108730005408036e30043d8801c083a7a10000f0801808000e315936080060801bd9001cd480840a7c16100000c80aa5d3f08013c080005908001eb37ae810110038720002a6d5ab400ac080108507a8a4800e031ef800420818343000fbc806a7092c000080800c310a7cf0802a0dd5040022084cfb10001c8806c2846400012090d5bd00003c800e085785700008080c40800025080034712112900120909a47000024800e01e538001c834780003c080009d01b46883d801a028037a0809acf004d0c8012085d6f50000408048036910001008001cd015db08008080040f04558080043622f80014056e3000828a486c009c313a7c00ec08002e359f6fc81181967c400e408009c72c91b4807a4642f0001802ffe0004c080992900a12880442b4200000a08013d90031448042353418000e080349101209480060383c000160800853008afc804a,
  0x806be100a91081e42ea3580054080006508003d7033a81005a0656340284525d240010059db40014080f2bd00011c800c63c7ac002a0800509008a108024a4f90800340800047080010d27f06100e40800511013098801a08035770005fc808252566000245f458800500eb9d8001c054b4000ba1236fc007e0800b5d04ffb080301c2270034208002cf01bbf4801a082c3c9000098802476e07000a073ce3003269d059400fac823500080be1710006005b25000a81bcd6000100801c8d0672c08036099184300000c800c02b6bc0008048a0c002408000c70311e4804c0833a6700045c80120808293003918807a08006fb0667ac804c036894002abe52280008d24d08003c080164f030ac08018587590065a08033eb00a4ec8048084fcd900032c801001f97400385c19ac007c28f5e4006001f62c0036,
  0x32f5801c20d7c340042080044500e6408050066e600012082121500146c80a808b655b0000148090243c3400120800c2f10ed18808e08099cb000c54800802275c001c081d43d0001a48098080085f001fe480100800e1707e444808c6d226c0064331ac4005c08e5e4900001482443b7b1c0002be5130003408437ed0000a8801a0800ed500fdfc802a08004ff06382080d2085b74b00013c802e08000ef053460809c964ea800da080074b0031ac801c149c7c003e06418000fa0803a67008d0c81d608155290024a082bc1bcbe800209fa0e8002e08040250005dc8026080022d080061f00a481001008093dd0008a0802c086acfd0000f88006080636701496c80220807d3900c1c8800c02d1e0006c0800e2f49ae6880480808477000ac8803608003554d44d482060c9dc0018c356888001008029f30bc0b88042d13e2c00322fbca000b4b86618002a0dd60c017a,
  0x2c8614001202fe20050008bca00016080029305c49c80060281b800081e97d80046a0395c001e0232500036081fed10003e480d808004550050348074080005315eb0c80181238e400e80800f5301b3b48030084e26b00006c805601e080000608c8ac0018080acd9000b4480369d2c2800640800b93035e50800e0468a400d820071c0022037800003c08262430000d88038080487900eb18843e07dda401200812fcd001a748192808b3800b808011a703db78809c1f96b0001808003d10056a08018080370305103080300800277143430800c08004630046388002080026908003a9006eed004205b2700022084c8cd0001bc804e0800c1101af10805cd45688006c0812e270003408178081157f0001508066083de8500012c801406307400300849fa5000034801e0809de70005c0804008197c90000c0812c08016b50e8c9883480849d5100010881680800097077ce88060,
  0x1b2b5400102f5e540012080a3090035a08006080c6350007a480182e83b4000e01ca3800a20b3294008208000b508005a702d6c1000808001af04487080480800a75003260809a08016d9002034802018000132386248016100000d08000436bdc01404e0802aeb000f3c803e12abf8001c080023300c3f08078768540004808000a308000e901bcf10014344408001c08008ef29f8b08012529c44007e0765900024080155f0119b880c60231e408101ab0740062080024b121da880160803833001974803801c72c0018080210d004a6c8016080006d08000710ef40100080bfa50004c08000e9080018d0181f90042080028301995c8042032370002008097510004f0804206289400240851e150000ec802e05c7d800180801337000d38808008000d30173d880480802c7703ad48800a080704f007bcc80620c98500006082988b0000ac815a0800551005f7080ae08107e7004cd4801a0eea00013e08232510001ac8160,
  0x81ac99001384805a08018b30181d0802402379800285fea2800560824d9100020c81300800269080039700a2b5003215a7d8000a08001510484d480420800a85068df0801e0800527037f2c808a080011501902080440800fa7004fd880760a1a16b00000c800c284b1400080b9d7c001e01dca8044e61fe54002a0802acd08cad8803204924c002a080462702b1e080f06b5700013c0800c0b20569881c409410000060802ecd01a6a4803c080017502f764807c3fcbdc00020800db700ea80800aa335e40054c7890c010e0801fa50040f880720a8dbb100000c80200802a250514fc804c084685500003c809004b51c000e9539f0003c0800043050b78802492a9d00006080adff00017c801608000df0baa98806c0808cad0005a084d6c06c2c02b825c0e400fa0d14f00042080016108002c5046015004a080069d181198804e06a45c00840804f25010a3c801c0801e0700b244805c,
  0x32e468014e0493bc0498032ebc004807650c010ed87a70012c02b9f8000c0800be10a7e80805c080402b005d2880949464a00014080204d0924f8801e0802a5503949c806a031578000c080f881002c108020080dfd5000470801e1a75cc008408025bd000cdc80243580040054334c9c001e081cd2d0001608018088b04f0000d0800c0812fd7000118807c08023ad00dc2083c80b0e300066706e6400400828ccd0007a480360ea5b80254080062f09ee1080dc02605800aa6e44cc00c008004bd548c2480e420169400040801c2b0178bc81500803d0d02613c80509d2ae4001004d70c0042080166f004830805003d4500018728ba0003c06f818000601f2d4000a661ea8004803085800ec0801f1b0171a0811a0805c39001e14829e155c7000fc080175d000a38804e0800f310b697c81ee088158f000080813e,
  0x8002a5015e0c801808085510006d4803c0c530af0000048004051564000c0801df90bd6cc8024038cac005a0800fa30115f8804e09b142d00000c809020889c005008011a504a2b480e40dd374000c2a5bc4002e080018d048750802408017d500e928805a081e83f000b1c80381cc4ec001602d5b800320458ec00ca0583200134080ca25003a88871e08002c500a314800e4050e00028080b26d001bf0802a080008b08000c72e6fbd00681b055c003a08004090094c8801208004e10080ac8026d42748004c02031000080800ce3006320803402fe98003208003d75e065480060b46b8004e080dd5f0001c480640805ed9003294801e08009d90112f8802c23bed00028d2e700002a0800e09003774807408004491ec29c8076d948f8002005bf18003616b16c0028119a6c0068035af400180809815000b848012130498002a060494007e,
  0x4f5b78007c7fb12000620dad34000c0246ac004608033fd006a9880240805e270002d0804e080082100429c805a08f220003e080427d000c1c80220800c25012f60801806a110000c080027717dc48803c08002d70097e0806c08035650236288048080003b08002e70f7f0900020804eb50160fc804e5e8aa80090080dde7002338818c08044a50402e085229c6ff401c2217688005e0800f4d0c2cdc800c304ecc002c0c56a400fa0800b030014e8801a02aea4000408006f10317c480180bb284002a0806a7b00340880180b0868001801bf18002a08767e70000b4800e180aa800545f2040000c06bcd80022971a2401aa080021d9ca590800c08032b701a0e8804e086736700003c8098024d7c003c0d1e5400520801d39020610815c08051890024a8869201b214004014aaa4000e533828001208019db03c244800c081326500040c8048,
  0x115e84003002309400ce370420009a0832d6700008480322c667800dc080003b0ad730801208004bd002f948026b8dba0002e080023903966c803001d7e4004e3e19a800ea37794c01ee0800bdd00ad0881084796c803f40800269028c20802c08030e5000548808401c0c0000408004eb002e988060080011905abb8804a67544c00420818ce30000a08076020f7c00969d1118000c08020fb000e1080fe0801807175ba48036080025701f80880280709c8003e069f8c009608003555d09d080c608227170002148034080253d005c1c8026080250700f710807008001b70086108026784384016c080188502223c803c0659c40024a48a64003c0807d4d003bac8006020bc8003804d828001808081bb0054b8819e2e008400dc043a0404460805b01000ae8813208003fd4521ac80220c3300000c08000675a0eb880ce08000ad080051701aa7d005a,
  0x8001c10218f4800c080451300497480960805f33008ad8807a08322ed00007c83d8020f0c00340800cfb06e154807808622bb00003c802a1b8b3800260827e9f0009c480160800199d82c408006080232f0106a4805408006470294fc804210d868004a0aa87c002a4afda0001c0801073072d68802420a360000202d334003c084ad9b000334800a327030000e01d2fc03c408001b70eacb4801e08000b508001b1025b9100861c24cc002408013eb000ca48046081d63f0005d0801801f560002008000b308007ed01dc61001e08040bd000a2480288a1fa40024050514003208a1b330000288070080b61b0001c8801a73676c00520215700002129dc40136080006505d000806c020508009e0daa2c01c80ece9c015408001cf01619482cc18842c00465a04b0006808017bf0658c080f60800095018c04800a033cc0000808008ef00739080660800097024f2c8004,
  0x5797800680802fdd0080188024080201b025b408120080034728400080ba0802ff506910c824608004cf0f6e00804e08148d300137c801608000490800053040999009679d7cc000213cad800281792080066081671100024c8036081a4dd001380802a0808c17001eb4801e0800167067c5080500800e87002d50809a080217d01e6848114080191505c88c82ca39186000380800083080018d1506d100f4080671300388880540800e352cdba0801e080033501c47c802cd162c4000c08018b316325c800a080246706c1208032348184001e080095f01480080240800709162da8812648c7b403780231ec0034087c9f9000024802c07c264000a080079f006078804a0805e450020a480309af13c000a0a6c20000c3481c8001a0800eed00212c802414651c00c6019e8001501cea6003ac0800d1f03fb28800e082383f0001dc80280e91fc0014d5782c000a080078b261d20802a5c62440060,
  0x808a490006e0802a08004bd080050b00b2c5003caab82c000a08047bf0004808002080017b08001f702d28d0006268c700022080009503a3bc802c02e44401120eb17002580815e3500180080140800b2902fc48804208185ff000d1c800603704800900800bb7002548814e18c264013408018a70027ec8036026c08001e105664001e1163c00012080023b0636d4802e0803ec500534080420800f7f00a7f4800e01a1a0002a01985c006c035fa4000a08005290185a080600800239023520806c08000430800301051bb9035a0803a1f01de5c80080800a630a4c148046083d985000138800c0a8de0005408038dd0186a880389837f80036080827b0001dc801e0801faf0013a080b47a28b800060800dc72064bc8036080049d06fc40805e10a2bc00ba76c65000a47b6e380424086ba97000180802a08008bd50afb4800244cd28007825cdc8000a080eb6100020480320801f67018f408034,
  0x80835700140c8006080029505a2308016073404002416a61c00022805c8005e0a4320300000c801a081d6f90007a880660d8c94009c08002d7061a2c8142080004955032080a808002a536c93081a4dbe538008c01da7000840800e590691b883ca080026908005d1007bfd00620804c55017210800c08000a3062c78800458ebd0005007dcf000040de528000608024a100600c80120810dcb003d0880600d5fd80056080642b00190c808a059938000c080191b06f8c08018080cea5001690806a08009c722d2d48018081300f00018c800208007cf05a488807c06fb100062d7efcc006c080c56f001e64805e08002090e5c08802609bb8400840802f0500b6a480a60800dc90710e8832a215ebc04ce0800095080011b1fe7f900200281d8002408012c1127c60804008250370003608080086560000c09cc08001c08004e1003390802a0805a0d004be480c601cc5000a2743b5c0026,
  0x8136b10004b480b4080035500770c81a20800f5b006030806c08008f501015880a208002d70055a4800c1267bc0036090b29b000030802c0806b7501e188803c02c780000c08013ed005c1880061650bc007808068ed0178cc80343168cc0006326d48007e0801f4903c2ac807240df28017608005e7006484800c0b854400cc08095f9000764802805efd4000208004cd441e9880120803373008f6c80040800a570045e4804408004eb0232e480582c94540158477a6400301619bc0004082634b000084806e321c100054080332f04e418811209bc9ad00000c81b60803857010c98820a080015137e59482e20800581011940800808003a90a78308016027a740014080dc7b003a34806c08005c9030f6480280803551004d7c80060803259000fd88068080c8dd002c4880f6cd6364004c0813fdb0000b4819810c614003e080ae8b00296880046551a0004404b44800d2120e8c000c,
  0x964b8005a3ebd8c00240800985c80ef480700800029056a548068500b0c001c20e044003808075b90056e48036080219700d198805208006492d81548056244f7801060800de500fef480b4080a153000bac828804c3ec00a207cd70000245caac004008011270031bc826c06716c00ac21c12c0020080e97b00011c81920800b1501668880108af6d8002002dab800b2080676f000a1480022046b0007e0e0d640072487eb0002808001b108003a900b6410006089f7c00660800089080014b4340b9002608003590c1e8c81a40805d55003a5482b808262390002fc8022080002f05a7e080242fb5d8001abade3400160802cdb0004f880a80802635048af8807808011c300a848808a081e637000abc8042080005315a020808008126f700176080e20815e47000c54802a080628d000ca88044319d00006a0800071026cc48018080009714ea94802a53ae580084dc2d200002,
  0x8133c70012588052080041b0df10480420805c290024908020a5295000760800329008c6480e608001a3028e38823408080ff000a30800a0c30e4004e0801e4d001920802a08000c108000d3031f45004408001251d7c4484860802a550007a8800a08005cb002b5c804808079b70038dc802a0800985015b40800e024f94006611bf480130241ab800800803d9d010648801c0800f17077c40803c08000e50352c88174080044f06a56080f0080074b00dc80801408005770059c8804c08070ab0015c0803e080166907c04c80460800d4f0b1dc8804401a5f0003c08000d30800239018579009608172630000bc802e1fbed000140b7f580040519c480018094119d00001883a89d80a8010a080417b010e448022081b7c70002108074080dd69000a58804e05ca04004808000e9157ab4808208007b516e8b8806217ec7c00961b19480190080636d000498817a08073f3001be4801e08001af080028d00c9190044afc7f00006432064004e,
  0x80020b009cf080440801aab0bd2688012081ae6700019c801608017c90787f8803e35d2cc0034080103f10776c800e0888b9100003880340800fbb010b30803008000710846308002684c64002a080bcd1001868801c08005b3006360801837f890000e0800e3b001bac805e47fc58004e08002f900a62c804408076db010f6c80c41fcca4002457b214001208014bd001f808042082d0fb0005f4804a0888d6b000038808808037f10004088080bd56f8001e08010a3359c0c81420804b5900de7881dc03cfa0002a09887c0042d6748800be08042530105b48212040d98015408174bb0000c083600a590000200800269007ac0807e0803ae5023564801c0800d691ee3f48006080014b0457808012080373f00548480200808c990016ac802208016330166388038080008308003f10b0f09001008000f11cd388802c09e4a350000108010087e1000801338700006ca5974004608001370511c880e04b16780090,
  0x80818900464c801c03915c00080805d1701867c80180808ef701202c80600808a190011fc8016080158f024cc0800808246a100029080360805701006fec803408003dfa679dc80304d328c003c01eb1c00c608150350002588020083d54100006880240800a8500167080d8598fc000040800455003738803609990c00981432fc00d00802531000f6c80840ce6dc01141fb95406ae0821bc50000f080fc53e0c8001e08001a388698c806e0b4ee000460802a250493d48024084768d0004a4800e100025100a270800c0aeaf5d0000088022031cbc00020801c4b001e50803008000ef08000fb1c25b1003c30def8000a080266900db3c807e3e863800ba08002590060cc801208000bf016b30800201f7fc003401be6400020800c9d005920804c08013690091c8800e08bb77d00004c809c7e76c4005ab916800018080062b08009430027d1009c02573801440800c1100455082e2080021d0298ac847e,
  0x804a1d000320844e080bc83009324800605ee78000e091c8d9000034802a8b7b480004c98dc0005483b998007a0ca07c00040b730c000c019f14001e08021b30007f8803c873ed0003008000350fe2b081581dedc0004e924cbc001c189bac009c08004550066cc809e05c72800240832b1b00085081e603b7340348bff3fc00cc54c164009a08178e700022881b889c9d800588043780014574f400040027b4000180804b43000b70800e498ae4001c080006504428c80120802abb02da68800c01b3000014807898002a080135731ef148030091c1b3000014803c081ef2900166c80b2500058000686ff7c00120818d31000198802608a32c001ca1247c011a08003b914352080c6080201d000abc8068080cff7000b5c80a2b61f400648080307d00223080be2923bc0048099c9c0080,
  0x801d990dd7b0803a55272c009c01a64c0020530ad4003425d1fc005aaa0fb800d20800ce5028644801a08008bd0e30f0809a4cf08c001a0800373229628802805212800200805e73007c8880488cda78007808001b70bfb88801c08000c1080023902ec21023406994801d008006f7023608802408002f9038a10811405e3580162080029500a62481020801ad71b6da082c20bf8d4001e0802f57049aa080028f0494007c080260b00dc2c801a08018c7017c50805a47647c000a12d42800140800fe900bcc080120802063000d1c805e05a720002a02585400080803a63028144800a019a5800780815faf00013880320802d1d0a0e64801208204a70011308058080e61d006b40802a0803e8701638c801408048790010cc8046326a18019a0801b05002404808a032e3000de08004cd02c34481720800751040dd0805c080009701e5088046080019908003b902d53500020802d710008f88114,
  0x8013c3000b40802602bcc40036080202d000b48803c06b0900012aefde40078080049d02cf2480280800cc700279c803e09f3b0001c0732a8000c08017770892e0806e0801ff300dbf4801c0428c400485c613c003808092cb003a1c80340803023005154806e0800c89828a48806408001eb01dc40804a34dd7402ac080684b00139480de08075a700200880760488c403ec080114701643c80520800a930291f080b00801db3002cb08094083dc790000a8803c08000599fa59080720403ec0012080169704e9a880480800c2f002538800c08009f702298080081e0b500046080044f97c73480449e3cfc018a0742c8005008080150032f88030080402101721880ee080153d24d1dc80965bdc40008005234000280e1f30002031aab0000c0805675028768802a082e1ab0000ec82c40800371093ac480a207487800d60895b45000024803c01f074013808018df0c03b4813a,
  0x3843c003208021b500a2f8800a2a1e6c004e0816c9900022880140859a8b0000808018080477d00977080161d0afc006c08000d3080013d02a8c500200804937000a9c800632b40000d008058f9013fe080060290dc00323e54300018187ac0003c0800fd3001588801e35d014002e42d77000680deaa0007e08013ff010ae48088029b44013808000c1080010d059ff5011a085a72d0000908128080005308001670efba100900801cb703f04082169e08b40004080017f08002dd0242dd002408001b708001bb00b91d00020a12c0002808007db07071081e0160530003608059e30011ac809e0804a450437c8801e04d80c00160812cdf000360801acf98ec001694f140000245bee4000a0f4f0800600805ea5011058811c080025900ee1080a8081a5eb0021a0804202925401f03ac1ac029c053054008e42b77802586f1cf800620808fb300083c8010080489b0017dc802a,
  0x801529078f24823010699c0006bb0be000360803b89008dbc800a08005ad004260800808000a308000c702e9f100520800a7b00197480021afb7800123eb34c00280804cfd004914806e08019930077a880100ad11800540805e2b00b3708056080055701141c800a0801a3f0a107080380341e000ba0800fbb230ce4804e72205000220803acd015c9c842604e3000132080035901c9bc802c6bdf5c00600800823001e1480280801f990246e481400843c61000154803c08066c5006f048018080018d01636c80040800af318c8f4802a08011d1417210806c01cfc80086081452100220c80940800f6710bf6c803e08750800d00800907006e288104080004f844b80801c08116510049c8800e080abfb00065c8012120688001c08004c10e1ab0801a0c181c00240cf044001c101f34006e0800ffd00cf4080640f76c8033e18320c04fc0270e4000808003b904183c80160805eaf0047888006,
  0x306740000433dea8004e080055100f1d4801403358c000605a7d8001608000fb08a35480cc0800c0b021d148092080007f080035502d501005a06b7c4004608000ad043bc0820a6fe70c03c60801b2301c9e08050080085d12e980800608011fb05161480100801f0d0d823480320819859000af08036062cec001e056648002e02405400a40804ec100866c80120800049cb28808060022fc000340801ae31a164880c6083d84011c080ce7d0003bc81b002f4dc011403037c0012992f980066080064701d43480228d610800120803b210028d480240b80a4000e1c3210001c080008b01c90880080806f7d01937880640804f6702bbc0807e09d554004e08004fd0bc38880bc0800d133204b0815c68700803b80800c7301e52880c64e4734002a08003710f91c880189579a8003c046080002402bae80036080b38100033c806001f5cc00c0,
  0x1c5594009208000ef1b5e0081cc0800a2100c8b8801e04731c0050045f04002e2b2c300050080067f004c90801801e620001c0c65b80008080e4a900386880cc044a80004e1c5f8c00461534c80062084487b00024480120800647004a30820a0580340148080064101ffec80367f4ee000300800761002d0080c008005a700468081860491ac013408007db01f2ac800a080236b0b3088800e224e0c00d6080a3db002070807808014990bc7c0800e081ad59000224802a048f70003608005170338e480a003504c0002025b20002a82b90400060803fcd000ec0801e08009f50105c48016080008305bd88805401b6f00218083cd63000280842c0fac88005208008f5009a74801208750c500006080ce0800fef03f6f48004197034000c1e7fbc00620800089073c6081a80cfe70019808008ad0974a0800e06046c002208000c112bd008020,
  0x80077905df48808c080064900aa0080160800577564864805601ca080040080150b1a08f8801409248000520804b1300c7d4801207ba08000634a49c000201fa1800403d6ea800060fd764003c0813dc500387c805c02c624007803ac1c0042847d68002a4446ac000a062430001e103ca4003c08015650142bc80ea08012310a765880c602b01406c83bcb240106080007f08000892300a10020412660001e028874003c3b73ac004e080416500299080580802813000ea08002082bbe50001548036867890005a0817a3b0003f4804026d984002c0800d8d655b2c801208000e31ce8008016972654001a0c2de000820cb63400740ab64c00544501fc004c080013304728c801e0801a17001758811401b7b0000e09897e500001c800ab998e0009663f3b4005a19e0000374080035b04d03880fa,
  0x80095901a88880e401a330001601faf400020800427031f0080960801d4b019fe480280803b030011ac80a20758400024024e28000e080127903275c8046080030102d570806208002830800517014f8500062e7c80000a0802f8100f084810a093e80500003880582c02c80420080175d002ef88264080026903246080140800137080020b01af190004080550d0008d0806008000713e02b08026676714002e080263b007d5880181f5318002c0b1c800016080ae8b00264c8024080013d022f74803e85a650006c0815fa7000b18805e081672300018c805649e35000120800cb90c6dc48018124c6c004608003f102e050806e0b15d400069fce4800c0080292301bd28800a1b7f7400484153bc00c60216d800201948d8039003764803d80864a75000088809c8390b00010080e7df000690800e0c8c74002e11a5580030080004f0347b8805a080076d0300b48066,
  0x1c86d8001e080062300935480061b9810004a03bc14000a1289e800420808eeb0003848002080095f0ac6a0813208659db000184802401e89c00060813d9b0016a880b408001515ed080802a0244ac0012089712f000028801e08005270209a480180800167030be4802839b67c0060087264700003c8054047a8400f6080b1050007f883b059c9f8001c6989a0002a0b715c0080080061722327c82ec080138100164480bc080cec9001fe4802a087398001c02e5f0003c080107b0125b8810468fff00016d75884003208013d5004e208004080055700eb6880080837ffd000178804e0803379000adc802a080236300c8f8801013af28005c080059f84db40803473c93803fe087c8cd000184807e050e6001fc08001075f4eb880420996d0300000c801e0229680006080009d026994800c5e4e8c0024080f3c100050480feae784000580800bb902c970808c,
  0x4bfa3c002a1f7ef0002e08000a76cd1ac800e087788d0000988016892d04000e08128d5000e50800402605800260800955c8c06c80900800a2102a8a4801086211c00200802c590633a4802802d2ac0030080069d52edec807801e83400c008007ebaeda7c803e080051501a30085082b48b000e625b9ac0172080aa5d006fc082ae274ccc000a080025784e010800e0d809400060fd4680036080cbdd0088348034080080f05df24803c17fdb4001425e2cc00180ec50c0016080686b00a75880304a8518003c08003371bea0080140807bef002218800408045f5002af0801a080036d10051c80340800dc91e1d4c800208003fb01c8708058080310900e880800e33e7ac004208005d135ba60805201e2ac015c081b03b0000b480860aac34100000881660802ccb01896c81680800373017c94828a2405f801a213df9400184be964000e01d9080010,
  0x804b430031d88054080428300490080d07e9f60002a080c0bb0049748012080073732f448803008005b31314d8802a3be2e4001a0800e75002200809c01d55801e01a6318023a195ebc0468065074000629da7800a20800a930d82fc80a008033730038f480140800a8100b0cc8004d86dec006008132cb0001a48062080011508001fd0122810036040b2c009c0800f591b041c801e24d220006402e6c8001e797ae4002442609c00a8081ed190006e4800208ad0000100801169216ba0805008001370800329013241001c358c6800060800d3f201cfc80120802195004ae8801e08127790003cc8024584d9c000c080026912537c804421374c07aa0800d852391a0801c080101f00ffa88024081a3d100012080144b60c8003046d7f8000a0b921400240800277299b4480200801edd02adb4804808006df009e3c80d0bc1bdc00da0801ea1007e0880244712900006,
  0x4a392800480817803000108808609a69c0022080020b1a6ce880240801faf00ab00800c08017f3069ac8803004a928011a0800017544764c2a2049cd00148307380000c07d808003808094c3007be88040082a5a10008b8800e26a80c0036384fb0007802740000de0801b4f00401c828606d308014c0834ed70000e0803c509ff8000c0813ba90002f080421edd54009a03bce8002c080c6b9007000800a3b6bec00420800e59058a58801208006ad03b43c80260812653000398804008021351587d8801208001f70862d481e849ee540064084f58900003c83b6223df0019e07d19400046130bc00fe080098f16dad081687ac2c000822c1204006c080d8d700030c8002636b2000100806251018840803605f814002a08011a5001f80801a673e8c00400a73ac004e0704d000200801cc9004870802205064c0002,
  0x801e17016f98803c0800185931f808006d06d94005ccd57b4002a08268b5000818802e025fbc0008080b9830047ec805208dcb83000078838412057002340800b2d3126d8801495e24000820893f7d00005480ae080010d21a860801a080f2270005fc8064080c4a500512480360801319014058835667a74c008a08003b3040498803c718040000caffc4800060860efb00002c80480802329004484800408016330afd94803608011e70612a88006081727900096c801408010a5044e7c80040a75b8100000c800e0ab8c00046080ea7d00045c8008032fb4006c0d8b9c013c05e8fc0090953fac0104082647f0000a481440803d3f0519d483ca829e3000020327a40012113eb8001c080043f33f9f08066080031d1e3594801e3ff888009e08ef0770000148028250a1c00540803c0d04e09c8014b2079c00f6080358d0006e080cc05b048006a1849bc0066,
  0x80003588d5b0828a080002b0800359055d0d056e080113901e1e0800e03710c0064858b6400680a3c6c002203c5e8001a0c93ac000408010c9002d6c801e1e6ed00008274a2000480fab1000100815d490006308018080282102a000800c139ff8000e084c1ff00007c808e08005510800805002df10026c2069c000427fe7c003029c214002a39ca0800b008ea38000a0803db501388480860315b8008805b038000c080002541be0080026a945c001e08003f100c2c0802808002f900e850802608003f50540ec833c08000df011fd4813c080298f02958c818e020308037070c5a80074080029500d6d08006082ed270003dc80220808fb3012300801a021194001c0b547c005c0800eb100169c804e080582b004040803a379efc0014092acb1000014800a103830000e08005091c0114804204bd70002808eda00012080408700d44c8042,
  0x852b9700020480020830e510001908048089282d000040801c0801ac904a44880840837b5500018080600803dc10081c080f60801a11007ca480360664f8002c0803fdd00ba10806c080175d0014c8833c416b4000fc0801d990089a88034121f20008a080254b0345e48012607f38001a080144001c01ed8c002040b77c006c06a4cc00fa08009a951ab9081f208001b10221dc80480533ac01d60800e5d0e333080a61bdaac005a9be5f0000c080461303cac8800e0803c8500066480121089c8002a63892400280801afb012dec80fe1cfaf8004c086400017c080a3e5002098808a48ee2401720800ab509b9708096080014b06cb6480384a0714000c0801459017df48076082d41b0005d080025bba1c005a01d67800300f3148008e03294c001801ee34001a08105e9000e3880d00b389800c808012412aefd8805408010f30494008058,
  0x3afd400205bb6bc04fc08013c300de0c809808032b700e09c804e0801993000920803408000d3015f18800e019964000a882ee80038041fc8003c0803bb703b56080640fa398000c08000c708004cf030901000629a654003c0800b5d3a06bc803e080016701b80080de08005c9005bfc821018964c00400800595002ff4802408001cd032eec80cc181a1c00262995b8002e08e979700002480141eab340004080671300603c80481d265c01dc3de6f401da2a0bf0004245d51c00640800d0107bc3c808008021c700220c800403f294000604f8f000ae07db74001e8866f80024080157d2016f080ae66b5ec001a54ece00106080009d080036d0766ed001808024f705691c80240e2a7c002c080a9c1004354804c080002905768480320809bdd000848804e08002f93fd13c803408229c90000b481920802ec10008a080de5d3f2400680b2cf400a0,
  0x2811fc02000805f350008fc805a08128890005f0800c103af8000c080082300310080544b2ba800460831ffd0000fc8014464ee4002205f6a000120808785010a7c8008150a0c005e144d50001a1173c400dc080c24b0019ec80f20858db70000a080ee080051b007b9c854c095eaad00000c80a40801af300281c80f00800a970042d4802e080d2350040c880080a065e5000008807608016a9006144804e081ca51001410803c140ec800480320280018080161501dfb88026080da0b0005ec801c0803bd102d0b480f20828fe7000310803a0800ce3114edc80080800a7512706c801013e0cc000808052db00298480580800167166ee4802c080024106fd54807802d38c001208001510116e0806c959098000a8526cc001e080002f08000590a1dd90072086c30b00018c80420b6670021ea2575c003a08032ed01ffe08020cc33e0004e0800283011d14808e080615b002568801a44426c00e8,
  0x683bc0004325f74004a08001f300db08802809d0735000018802403c090001e0807b55000ccc8054080009508002cf06b85d00060802159008040802608019b5015484800c3fb3ec001208056710161f880ca0445ec029a08369d10002d0823a080317f0959ac822e0800101032ca081fe033cb4000e07e1d800340fdce00026081af1700079c8006da5ec8003603699401021a9a28000abfb56c007208001b1016f20801408056d502630880540812247003770803c0803bd703372880280230e8003e05756c000c08146b7001204801c08257710010a4801e9aa4c0000216009c000c47c60c004605cec800380843f310003e88028020c8801260808867005f04801a0802dc5000c08809601a39c001808a235300007c809614e1b0002e080057700fec4821c08001df00e0c481f808000c708000f11003450168081dd3d000fcc8026080667300d370807e0807115001dd48028,
  0x8004b1545b90829a0809b7700152c825213aa28007608018fd000954802618cd60004e1cf8d4004c0800c8900c4d48006080371b062520802a08064150136ec801a4254b8004c08018df0810c0800e080017b01675c808e08000df0146b880f80510f8019c01c7a00030081b97f00138080060800e1d017c1c8068080748900022c800408007095ac624804208009e300db78821e2a24ac0342080384b00050881e014ab38006a0804c790010a4803c080019924398480620801511004348800a080079f01fa1c80380a151c001003a23c006c2671ec000e09c08a7000010800a097481b00000c80420801093010e48800ebb01a4006c,
]

theorem S0 : RSFrame.seg 52065091000000 52065091997660 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414004104414004510004504504510510410510404514100100104504110414114100414110510100114400510010114414404114000104510414014114004504004010504514410400514414504514504114414114104411455410414551514554510550514115555554155454514515455544554451551555514555514555551555555555555555555555555515555555555555555555554515555551555555555555515555555555555554555555551555515555555555555555555555555555555555555415515555555555555555555555555155515555555555551555554555555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065090991808 0x0 D0 7581 = true := by decide +kernel

theorem F : RSFrame.finOK 52065091000000 52065092000000 52065091997660 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414004104414004510004504504510510410510404514100100104504110414114100414110510100114400510010114414404114000104510414014114004504004010504514410400514414504514504114414114104411455410414551514554510550514115555554155454514515455544554451551555514555514555551555555555555555555555555515555555555555555555554515555551555555555555515555555555555554555555551555515555555555555555555555555555555555555415515555555555555555555555555155515555555555551555554555555455555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065091 * 1000000 ≤ n → n < 52065092 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065091000000 52065090991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065091 <= b) (hhi : b < 52065092) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065091 52065092 RSData.cov b hb hlo hhi
