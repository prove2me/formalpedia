-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_30_b52999752
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:48:28.601482+00:00
-- url     : https://prove2.me/submissions/c112f648-ccab-4ec1-9f4b-62c8614c3dce

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999752. Every even n in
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
  0x92012400b00800d016009dc8076020cb8027202fb04003a8075d0000c080005908001eb03dae9004a1f2c2c005a039370000444cce800200a867530000088058020bf800da97520c000a0800a5705aa50801e377f1c00eaa750e0001e04146c0012080a27d0057c080260312f403f609e57b300000881183e17f800360805e3901afdc801808030df071394809c048b1c00200801ce100170c81b603d68801542800003be46d0c0f20a600400220811d3b00235880380809d15000b68803425f29000500821b090002b0807e4c293400160846f21000168803c08000439073b08012977fc4000ea63670004601af4c001a08001a300d7308016080098f00a79480200213ac0010080197900e49c8048045dbc002c080ee7b0019fc805e0814f3b0006c080b60803acd0018ec800a0800fad1d5ec0801e43ab5c008c0d924c15fa,
  0xb88f00018080062362aea0801a0ad3840006098521f00002080880800dc7006810804408102170019e88006dd7f140042080040f00b518802208211b10006b4801a080042705d700801c0d675800360c79a400020c2a080018083a199000158800c08012cd02a170804608c924500003c8122080006b0233c0814a080135702cbdc8666080007f02a9a0801e08001b702251c8028080013d1b0f0c800204a51000040804813044e98801208021c10920ac8042647460004abd7d6c001642b52000060800ceb0035ac80aa080098500488080463596ac004e080c179004d88806008005cf13db3880800f6b4800460315fc00240803a150034d4806e0801d95007858807808000350903e8803408005571c8450805402e3f8000e6d81f4039cb0783c019894df54001c089ebc001827c60c002a080d8e90001f8801e4b2ff4000e08035ef0017508010098190001e,
  0x3c6bc00060840cd3000050805408060bf00032880ea090bee300001c802808121db004764809208014750343c080c40a81380044026f3000be347ebc0018d42a040006080153d334818802c12b86000c6738a34009406137402ee080060d19533083c652197c000801fdd400580800eef0078b4808008007bb0053bc8016080adf5000708801e0800493074cac801e0803d3700e2e08062080314504c76c80540a5874002a6625a000d2080043f020dec801802167c002a080091d31f3a8803a08008e100c72c80560ef9c8009603a6e400120801d69003e788078194b880006080250700629c800c0800617005924801c080085f005ae48096080015b3a5db0802c0a3d353000008803c08000670800469027e01001608009e30051fc8062081110001c0805a8502eab881381175b8026c14deb0019c080011b01dc88802c080076d04ae0080ae01f46c021a080004903b0108030,
  0x858eb5000284805e0800a3d001ff8800e08002bd00895c80161460d0003203e35c03460801e4d002520825a05249c009a5f9fb803ea08025cf027a748002080341b00e860801c03946800500885b80040a70268006c0808423000b108044087e4df000028800c0803f91000430804e9b38cc002acce32000060bc33c005e651978001208096fb000924800208005f30043f0800a2c1d14001a0801de1000a5880820800d2b001e9c800e04793800485ce5e8001008000e3010c9880547fa370006e10384c05568c6568000201a72c000c080a3870002ec803c1710f4002402137c00840805ae500031c80340800d011c82dc80062cea70002c02c9f800ae05384c001e0801c090f236080040b986800380873111000058801e085025b0000d4804202f398005806742800140207d0001e77d91c000c,
  0x8013af00f594802a45bc7000068c4c54004e08007db1beef8800208000c506ff04801e086351b000028801e08003fd9c368c807821a0ac00400803e33000d148038080008b02c5c481ea080120d00f4388324080019900aa70810e08041bd03ad34816e080253d01d62880c60fbae400c8c2989c003c0800a6100739c8084374b64002a080023b46230880062194e4002a100000b4339d880300b04cbd000008802408b5cd300008080cc3325780006a4e2ac007c0801ec104530c8002080534700082080a0057120002c821c3800182bb8180024080052700b3508042097783f000014800408a0b7f000024804e051228005007c6d803a805cd5800a20801d9f023a14802808302270000b480a40806427017e7c801008de640002242678002806067800240800f31659ca080ae080a7570002648048339e1c000847b6e400120818199000a00801e16fdb40018,
  0xc9ed38012a08001910132cc83740805aa1002b4c80721748380078034a9800460800c9100a164800218000077606d8800c080c941002390806001ceb00048080025f08b880807008081bb00bbe0821c080259d0cf43880060757440038245e2400ae08005d568cd508028dd13c0000e026224008a04e110000c0801a170cce38800608002ef013c4c801008000a7080011502ae95003c080067f1199c4801ebc74f80012080017f1379ac807a2a92000024080184300165880400fed4800aa080033504e37481ea081b65500045081d6080139f006ca4802e080010f08002a1048cd900120800dc74e675c80140803fad004cb4801e08ca26b000080812602c8ac043e08069a30018e8802208002ef412aac80060800f67002208801a080f63500025c81c8080594d001d248012080096b1c2680802a08595b100008c801808d306900004c80400800815068d84803628ac70000c0801723022698803c63dc8000362dcd740018,
  0x4cfd40054729a2c003e1e1880000a21291c00061f2a200048082dcb5000150802008022850064d08060080245f00c670808a02825c00042e31ac003e089ad870000e8803023a6280012080283f001144802208016ed068fd080a8084e4150000608030080074f00e4c0828e08006f1025eb4801808786c10000248038b6d96400060823b2d0006b8801608003b900a32c80d20805a1f00d2d8840808001a501ec1880da02084c00646c4d1c008a08000830b92f88110379868000c0392500042080103947de84806c08002930d98c48006080092b012ab880b8080b303007e4880321da0bc001e0b49e8002a0d72940018083c239000344800a3914400012088811b000114803e58b9e0004008001990964e08144031f6801c20cce4c0012081d4d1000a5080081929a00054080ae59002858805227ea5400960800907005cb880e4032760008c,
  0x340500006080980900021c804e0802f110388688050080e66f00018880520b2aac000e288c38007c080062307d310805a0802f6f04764c800c7d58fc004a0c4d500168080006551494080100800c5b0531608026d16f24001603c0780030065e380072080035b53dc3c810a0cc110040836e5c0030c160918000a0800e570028148018082f1a300023480120800e270015c080480a88d0004e01dd0c009e3728780012ab158c007e25d3780018d6ec08000a199df4002a08000df18e8e0800e30b2b40028080017b599cc48042080011500f0f080d208037f70015cc800c54a5cc007808013bb08ca0c801e047bc800b60802e7f07ede4806009059c008408200b3000704809c035f7400a608007ed008cd08030088ae93000030801260408c01260800be100c240801ec4f674005608005bf005ca880c0080011900db68851a,
  0x7c62480006080fc9b000a14800e04c0d000040800ce51489c880060b910c002c09c48c900001c80043b0dfc0002080025904f208804c0800b890018608068082847b0000d080960800ef905b0fc8058080149900131480780ac17c03964af08802640835e55000210824633330c002608015c1001aa880160ae4bc008a080ce15001a8880560502dc00060800a7f013c00800601fd74001608000bf080040902ad9900380b69e890000088034085dfc10000f0804a97de7c001208017e900d8e88030081c6130000c8801208030df00a8f48016080004f0899b88098080c385000628803c084377100026080dc326118001ab8c5dc008808151cd0005ac803043b0cc005603d048009c080357100056081bc02822803a808000ad02e0d881eab2629c00684868140078080d34b0012dc800a087f90000e0803335083134800a0800d85006600802a08010510020c4801a08084e300cc888004,
  0x888c990000388064080004f075900802604342c0076465738003e08002f5004d44810608003ad0117c083aa29fcfc0022bc689800360800d692d2d0c80140801367014dc480c008022db00116c818a08033ad03288080420807663012da4804808a43f500002480120880f03000168806e0802ee7088f54800c03a8dc004c0801d870e36f4808604de3000060822f3700063480fa084c73f000030803297ecf4001e080fb7d0003b082a00800f4d0c64d0801c106098001a080222b00155c808208083d700cf60809c0800f4f006888802c2d98b0001e16cda400e408302b300018483e408001df00fc14818c08024b500470c80100800fd300693c802607e380008208026dd00360c803608002a504a0d0802408b32f3000018805a08517d3000084801e08000a708000b521e359005408014bd1e4350804208181d5000984800c080010f083bbc808c0ea8bc010c08015b5003234803e08074b70006b880a8070fb800cc0fa4000034,
  0x800fb50aba80803208019a921961480180800ab533982c806a7df6e8001a0800c2f0dd374808e080299b001a28801e134cf4000803488c001c0809b8d0004448066082c1bb0000788048180378000808000df080012512f09900363dadd4003a0800d550cbe388098138308009411e5600030100007f358a40815c1ab5480090066a9800d403b6c0008a08061cd0017bc8046021f6000ba0807a9f0045cc817408710870000b480323c9ce00168080109101a270806605752c0256080100f155658803225caec001e46fd980048b998b80070082641f000f18805408056f30056a0801a08c9c0d00004c809c02029c00280800dcd005334804e0802c3902ed28805c081099900023080182e88600004080049300e7a880660803cc703aaac81201b0894000e07e650003c080189b0081c8802a02594c00186374cc000c0801127003a0c807208134c30000f88198,
  0x80044f00fa64800a08000e30800119072a39001e08ad64d0000b4801e08075a10003c0800c0ed9d80060080013d1ad64880180800f4d0b398880fc2ee84000240801e71009ee8801870e0a80006239b8c000809798df00001c800687dd2000281df8b0008a3cfb9400325f39180562080dd7d0003fc80080805077000a348018154ffc0016080146b020868806842e308003c0894bd10000208018181450012008025ab0beff0806c0802c0900078880c041bec801123e2e5400a81ba164001a08160b1000ef0805205cbd40008080153d01d24c801008026ad001764801a08009598480c880360802e790073fc801208001d308002cf03a149006c080094300ed80801608014590099cc801e090048004e08000710d6ca480260800ad90017f080720801ebb00082c8052155b9800b4080558500054080f0080905300b46084400498a000d2069f94004e080416b02b520830608004eb00c494800a,
  0x801c4b0420488042aa8ddc002c024e2c0042179fc800c408008ddd3761081940864f802400800fad061f58815c104ed00064080004708000976bd67900b605f53c005440e5bc000408034d306989480601c0b5400561bddc001b008013690013a080120807f3d0044848022080079d03a00880300800d870fb1d8805a02814c0006080e8eb002268803208002ef0881248034080335b044d54804408043e700879481422df7800050080041b010220808a08007f7001dbc8006a1a740009a046404003808220c30000ec80be01b060001271592c001a08090c5003de8800c08011f546c030801c01be2800ae08003c7035d0c80f00802287001fbc821203a2f804680226780004080024108003370264c1001a0800e1d77bab4801e023a50008208288af0000b4805c080692f001634800a08002f90253808038080dcb70002b08022080043f005bec800c18bd240012080079f0074108062,
  0xda134000a080011b634c38801e01fd64006e0801ad70489d0802e080071300255c803604b7380014154400001e086eb9700002c80a008007f701cf14801e0800c31003828804e08016970053ac802608030cb000da080880921feb000030803806f0e00066338ee400460425e800128389d4002c346f9400460803b9f03ca8084c4557ca8001c0806a8700f540804204040400180805b3d017ab482f61059a0001c08001fd0caf688014292e40000a08030d100a3bc801408010c9062f148052080025f211ce0803001a8800072080099b00447c8044080f59500526c801c0a484af00000c807a10bd2800540801a23000d408004025ea8007ab682bc0018080d19900046c806c04094c002e19c0e0005604bbec01f008071ef004b3c803208d8b0001c0800971001d5880a4080103d166ff0800a0f473400023e6fa8002203a794001e,
  0x9debc001608000831de3e080de080026b0b33f4806e15c38800ac08002570c2550801e2621340024080ed95000924803c0556a400622bc5b0003c01b6680018082bb4d000ce8802e386b2c0048d75cbc0036033c900030025b30001208001d3080042500b2d5000c0807a5f001c2c80b4036ef401ac09fe2e10000148148080259d00129c83ba03b13000e604418c004c080687101923c8024080263b09f9b48042080024b007620802c0800b8d35f008806c0803f4103acd0805aa9627400760800e7d2465d0814a0800da301d484800207cb68004219bc4400480bc5ac003644e5b8001208077810010dc804c0803581000954800208010f3004718802208ba0400420278d00090080c3e90093f081585ec8a00178b0a3f0010a34588c027a0848e9b0003188302b88e8c0024080840500328c8048080080f1aebbc800653ab000072,
  0x80110b036ab080500803ec3002990800c024788004c080016f26c6a0803e03d57c02ec0802f7d001d7c83b61a01e0013616761c002a0800af300582080124b5f1c0066425c70004a30b6d4002208007f70031688054081188100063080200a31f000bea5a0ec002c0957740106410eb0000808032d10007c08024066f98005408007cd2a50508018026720003401f938001404faf0013608f45400180a098c00503df0ac0004080ae4f003a148096080033baf43a08050080155f000e80800c081ab33000088812c080a057005bf083de0ff10c038a08001b108002a5024f410004080006531d688803c7502400054080050908a3488006082e72300018c8078103e9c00080800fbb0477c4804208005ab0af73880480800373008d68802a0801d3902f9ec806a08010a300201080421ede0c003608021f5001020801a03e14c0088080044908415c8008,
  0xad82c000e0800bb900232080129e33440012517c28012415735001ac5d0db80352033b1c0062039830000a0800167050c648024027dd4001208003a108004a3005fd1009208001cd08001eb00b9ed00240425b400c608010e700302880420805381000ee4807208143fb001ab0800c080052714ece8808258f31401400802fab07d4148132080e833001090813808027d102a040800a080146b14f2ec80061db020000c08018b304d7d8801202d1ec002a08143950000f0803601d96403b608022f7027cf8826a081f8a9000acc803a080005305a2d0803c084b6cb00025880140800d3f00131080120802e33009a0c801655500000540aafe80012080f6050031d4800608004090037388066080004f08002392c5e0d010202a948002002d8980082080b4e30001a480720800a7b6344108062080017b011f9c80880804681032cac800208002650948b8807204979c00d008094a5003c0c8006037f98000c,
  0x8001a5008ebc80500454340004854a0c006001c584006202bf28005208003c701cf5c8002080045d0bb190801c08004bd00598880124d1aa400320809b5900035080220800f0d5ad7ac807827819c003008032a707e93c80d208011ef0095888078050f280030080871700265880489b98f8000208021f50095b48034100015b00c4d480362c4ea0007a080dcbd0002e4801608008f5046440801e02520c007e080066501e1f8807803fdc800540314d002280800acf4e6360842040b5a0004816cf500096080e7550011c4800208008511fbfa0802e080135700102c807a6850f000a80800ae7019a008040028980001a04be74002a081193f000278803a08005b300e6dc8078080040902432480c2080011bced7d0802e06fc84009e0877d7d000088803c0801843005c00808e03e1fc000260fa600060097f225000020802a08221590000dc801c162f6c000c,
  0x800fb303ca0c80760800377005af080501ec71000040585180030026e680048080109300c6d8801e17df9c00600801c09000ec48012080155f00b0e8801a4505d4017824d7f400f825d09c010008000c50800517029335005a08228290008d08012080089b29f60480260802d6100f8c08094080015b040068801e052a34005408007615cfa54843e20b2a800026cb114009a6dfc80003c1be3e8006e0801b59000f3480460800eb9001ce080120b4aa400020d36e8004ca12f20003e0a52a4006c08003df0b4a3c802aa8bf68006008013bb0ed57880100803a31002e98802c08002a161e80080460800c5f008c7c800c59fc04004a052b2800540431e000460824c3b000f248038080009501ebfc85040b83fc00420821be10007b8821c080151105a5e08258082a9f700013080545bc628000a1e3fcc000c08000d3047f7c8018053c4c0024,
  0x894d4400300805a2f00092480621342b801f01a2e780032080244d002b9c80100809e3b00828c8012080183525eb7080360800e6b00a3bc8002080144d00fda080101eb4000018080004f038d908080520610001208020b10125fc81da040658037003d1b803560801b73040454801608007f71b8dc08050080098f0361a08004122658000e38a56c0016033630006c0800b4704b978802c0ae0a0003a080082326ec74800e08cb300006081b22700026c800403056400720800049080004f035aa900420805d050042fc802408008bd030264808c08208d9000334801608001bb00b86880a808026830009d880440e0db0002a11cf2400580800577079d3481b2080035900c8f880be3650ac008c0800ad902663c804e4abf78013e22493c04240804bdd01de2c800e080aa590057e8804c0846667000060806e0800b5162c374800c0599fc001c0801a2f000a5c801a083fbc50003408012,
  0x80dd6900198c8096cbceb0003008003f1003b70807e080c15b00017480061b29e80080080103d00146880d6080028105f79c801e5b9ec0006e08d3a40042080009703b3608040080074f04c26081fe01e75c008c8abaf400280800e17006354803c080a1e3003d5c8080080038b08e544805808047bf0014c4805c08098290006048162057a48028e0804e0b001c1c80b40801db702dd64802e068b38006008004e1073de8806849515800180814fad0000b8802a3d3c540028439af400129469b0002408014b10d6bd8800e01e8ec01fe08033350009d0831808000f122736080943997c800248486d00018080033d007740801e2b87ec005418e3640012080033b080044900b6590090d1e4e8003c0800b930035a0802c1d0ba8002a04f81c001c1b76d400062e6050000803d8e0006401ac88005a083425f0000cc802a0803cbf004cb0808a,
  0x989508002408552f70000608074035078010e081e9730001e4800a07e9a800080e7a28002e087e659000054809008002bd01a274802a0346c80008175268001679974c007808023bf0f15b480360886b5d000090801e08000e901b4bc802a100001708000590ceb81003633ee8c004404cf34000a0804bb30005b8801a103624002a08002771c81d0804608003df01101c803e1e0698007608001a3021b4c80a802ddbc001e08e470002408001c1080021d01ba690072080518901c5248018080010728707c8012080022308004c701aa91003c0b9898005c0800259021dc080b4920fd800c00812b81000638802209bf44b00000c8072080305502b8f0803008001f356c430802008034f103fd10824605539c001e0336e8004608011270b72f480260800713002e1080463f97a40012080010702184080b4cc8238000e0737a403609095b40054080099b034fc480e2b7c450002a,
  0x800283018db0807a080774004c3c5f64002c8f5de40042080dd53004718816c1e0f3002e40aa5b80058080038b0673f88002dca324001e0df478006c081497d0001608010022980000c0806fe9000ac8811c080a493001fd0836c08000f108001cd04bf2901f60d57ec0032034088004e0807ef1004f4c803027ae14007c0deb64001e2f4618001202cb8c000e0ab328003005556800a85038b800340800377008b80803e1b6b1400280807973006654804a080008b08000c10279a100460813fcd00282c809615fe5800500807c19000bf8806a0800eb100d4dc805a0813a5900084080aa48c3c40006028d20000402539800320e52140010080009d0c858c80cc0cf8f40056080328d028a50801c08003a106b7a881dc085b4bf000220828e1b8554012c080017b01801c82d60800eb700200080940c7ba800121c104c0066,
  0x784740014230f3c002240dcb80102083111b00020482d029d87c005c081181b00010c8042080b2c70012988048197158004858d7680040186558000ca44ed00054080025f089f88801808011fb019bd8800e020534003434464c001a08004490777e0801e08009490028b4801201b3400018080080f011cf080e2080630d0004a4835c08080ab014c2480060378f8001e080041b0a9e948078087b61900004480100800d2115cbc4803c37251c005c0810f33000df4816e08b4be100007080880536a0008c1d1968025c080d82f005970800c082d9f5000528803c080010f03ffc0802a08020470a75d48012a9a44800080800a930518a8801e080006508004930a8b4500720807fc3016ce8801e798eec015a08051c1000b28800c0801aff1db05080480800067126000803c186858007801bb2801b008e7947000018801808032cb005568808408001e7032a00800e4f2fc4003a,
  0x80149f132e808012080026544dc5c805a2dc6e80046355494004a03785800120801ca3014bc480160802c0f002538802c83ec60000c0803dbb044368800408312790000c0802c0803a150100888022080514700ab24805a08023ef0cbdf080b691253c009a08007c35f8770820018b5f00012080100f011eac80060832a9d000220806a0afdac002608001c1022b80804008000a79ab9008098048d7001cc08004cf07edc8805609b26c001203fa580016093f6c008416562401221bb05002580800f4d5d5bc0808a4b53fc0022037218001808000a30cafc880540803a6301cf50803e2f9bf400223c07b0001e2a5844003e08bb357000028805e44952c003c032f1c0074083f3850000648012055bc801540aa6d0005673aaac00300fc3bc0208080013902c1cc80f2080b0ed00047081660800e350cc0cc80c60803acd0016f880d2,
  0x20b14000208001f7009830807c2f35f800ea082306b00039c8098035bc400a208000ef080021d05a711005808006b900384080180800287027cf0803c08005810954d8809e080260b000de4802a0800e7114a538804c0f645000bc1934c8027a08001c909d0a4800256ad00004208186d10002bc80580805e2b0007d480840800dff00c24c800e080049d009fb880060800df36b8f3c80c60800bcf00a030803408051b90165a884f8225a9800f608006f700219c80360800251be30e0800c0801e49014bc8801e0c6d44000608002839bfa0080200a5ec00010030ae0007a1a0824007808005cb05c4f4803608076db000490800640c52c007815fb6c002218933001ca81a2bc005208005fb027f1880ce08018c1017f5c80124c06b8000c0800f5b0028008040080c3ef003d80802c08004c15603f8804808001b704d0a8800c081f80004c08013ff016428855e08001f70081cc81d408004258ea4cc8002,
  0x8000df17d2a480100801c811226f4806605dff0012005d1b0000e1e8bfc008a18cda0008e08009eb002e44806e01b308000408007e1bcfe2082c633e76400040830b1700006c801a273c58000408d4d53000030800214551c00f40b1dbc011c15464c015c080078b33e65480de33011800e408004b10039d082880873e85000020806008041ab030620807808002f50800443014931001c08414fd000048803008014330253c8800c08054550075c080240bf628009030f46800120801ae31c677c801e0c1458005c080058f022e408034080038f14e5a8802c08042dd002380807c0899bdb000108806c08008f56805b080c010d9d000429985ec002408000ad04836c802408001fd08005270111fd009641019000da2350f400700801b7f0531248002080976f00dbb8808808008ef3f6f18801a46277c01180805dd30188c48062080107b0549a082b008053b9010a40808a080071f0eb0a4803c,
  0x801a2302f2ec802607b92800040802a01021540808a0800f4f08b4ac800c092e19100000c80440800b3f8a7a14806c042614002e08056230136688006073e240050080029500b20c80160800c0b0b7000802a091f10b000024802408000a708000d304a4fd000e084eeb1000358801c080009705d3f080380800d871502e080c435bd28012003bb3802c40806b590004b0808a0550a402a00800595005ba4802c029a140006080010126db08803008047170090f8800654e554001c02201400080253b4014e08122390016c881164eb83c0006080030106ab50801608076c300c9cc800e08001fd010fe8808805fd48000206b57c005801c23c002c08005ab0062ec8148080a11100cf2481c80a2ce4010a0847f89000058810c08082b5009c60815e080dccf000394806001f3ac000a080230b0028b0801a04f154002e1fcd4000320806dcf00035c801208014b10152d8800a19ae8c0074,
  0x8030d101972c806a0800d8b04b408800c08078a1002c10801e080157f0026348018080013d080025700f6b5001a080a9c100181080f408023c9001278803c080019104f8f080240947280032080048b01d254802a081fbb3000df0801608004090bfc6485e2080028da3ce608156097e7410000248032072df000067b225400160800419035ef8806203cb24001e08369bf0003c880600800da30125c88010028fc8000e080535d00322c805e28c860004a081522d001304800c3f517c01540801b6b02f1cc801408175f90013f48010082122900029480320d796000040805125035d48802c080fef5001e808004081de19000828803889d7e80054080008908001070aeb61003cbc075800a60a0d1c005c20f56c008acab49000661118a407c6082acc7000078800c2f18a0002088532000d2081b9370000ec808a08051890185c8809c058870000c2f7d580004080276b0056708024081b3ad000348805a,
  0xa2cfbb000014803029711c0004910704000672ef58003ed4290c000473e2dc004e08022e10021a8805a028f5c00080801a4d00a58c800a0800071148a70804a08002f5008e3480040805b1f0006e4800c08024410008ac804808008333e6dfc8164080cf9d0006648480735ba403060e0818001c8ceb60001a7554340010407f9400140a6bac000a080035b1bd890807e0800cb9003bc4808a08000a701c380802008015bb05e4c080c007604000300800371015c20800a08000e5080016f1b7435000c08002f501206c80845aa47c006e081a2a30021508040110130006808060730020008094290ce8004e040c74007408008830020d480e2a01c700480087576d000030809e080061f01183c800c0802a8b0016cc801c2c3184001837cee4005608001f301ec08801e080036d0823fc807201af08001207b3940066081c3b50008f8805e08077f300233481d0,
  0x80018500ce4080080800fa1001af0800c086c25300002880521824e4000c077004000611dff0006e0800d870ed274800c0fe15c001c08741310001a4802004f604005a080326f003f108160778a1000b4039f1800c80841a11000038823a063c34006a0801237011df080140c22b800e8080faab00013880561880140246267c80008416a108003c08000e302fc0080100862437000120802a080090509ad94801e080003b08d810801e080041b0051cc8044561a0400342187fc006208063ef003c208004241368001a080289f0395a4806a4aa99000860803ed7002bdc800a08006836332d080a208000710cddac801e0801ead001950800c083649f00019880a808029ab0441d8829c084081300007080f408031db02dcd88014929300001c44b8a8003c6317d0001207c1f4007a13eef800c0080563f009c38843884a9280076080028712d89c8140,
  0x1d041000280801b4f059700801e08012b900c054804208031c7009cc0803608499af000054804208005c94136708006053afc002a0800c7310209080325de23c004e08001eb2967b0802a02072c000c55bafc009c08584450000dc800a312e280020080357d0434d880100821d330002e880420801c45030abc80080804e2b00976c801608000d31a6e08805a08008db01a6dc809e08006410e2d488268080148d004cc8806e75675404025101e8011402d9b001e4080010708002e30157c900120800191010c8c8042080047f0073e08086080235100e47c800a08014b7002ac08006080756b00d22480420c75f0004408585f50000f8802e616a7c00200800737031bdc801608069970106e0800c01e378000808008dd002a68801c08003c722b780805a08005a701c85480500806c7d0006f482520803ee10031b88022036cb400c00805197000ec4801e0818fb9000618809e080031d012274805e23295003de5f3d0c008a,
  0x8001bb05ddd8805836b98800d408022f70027a0804c0803c650005b8806e055d9c003c080007f08001a503dd2d0082d6a850002a0809505000b04801e148b60004408000bf0800167241f790072365ee400160804819002e38819408009550847a0807e0bb214000608074b90010b8805408000ef021b90806c08051f50004b8801c0802e9d04d76080304ef600039e5d130400b408024cb05266c8148080903b004ddc809c7478c400500ec50c00644ef95400aa08007b5006b9880040800067080035902adb1000608002098b31dc804a01e85000061aa0ec0040080020b2ae64c80420808369000c60805c082f3e3000758805e08003cb0117cc8026438f2000427883fc00700800ceb019a6481020354d800500877bfd0000388010080187d0029e880600a2a0800680804cf30005488006080a5c500a2bc80780801f3909004c82e61f37a0009e080028308002ef005b0503f604b448013eafedb400f6,
  0x800e170020c4806c08001c900e16c801e0800a31007608804408345bf0002308058af8600000207b584000a08010b107d988800c086fe4d000150809603810c0026327ff80084417c50005883ee600104693778000a62012400320800b23053f2082200511e0020c18d078000c08000df04d8f0805e080083310af6480b015dccc0094080327b0044948018081f6b50002dc807a57bd5801681675e8020808002e7030a68802c0664d0000a01d1fc001a2378f8003a080025100d8b4800812cc1c00160800095019f388038080f0bb001fa8802208055b700123c80200800cb900e914800408017b3102e0480d8082a5750004bc802408001cf420cfc8098080045d014614804208051e300095080480800c771135a0800c5267480304080025905454081980801c8b00c9f08008080027768c1808054726518009a08023ef056034812e0800a93009a88801e0824cef000104802a,
  0x80025700b0408054176d18019402d97000460df5e40050102d6c002e08000e3013d28801e01a88c013205854801da080013d02427c800608006850057a8803c07adf000500802c35000b908012084c5430000a48022046c68002408021f10105c080480c09900002080277f002a8c80b40800a978335f480f00752cc00120804625029540804e1dfdf4002a08001750842b0807235c6ec007e8590d0008217280c00c2080149f0016b8830604be5c002a080c18100020880300803dc900d8e88004080044925a5e080120803a1f04239c80a809bf9ad00000c801835439c00329402880012080019901de84803a01bf0000c008002c500bb80806207864401129f520800260800529004e5c806403f62400320537a000de08c93c0192081387f0002c0802438da88001e42e30c00460555f000500801acf00d9308022,
  0xdd594000602cab800280805c870145688032084d653000274800629a8d800180a0fd8002e104fdc002a08004bd00d6c8812e7cf5d400be039b40002408001150d63f880720a920c000e84e04800068a415401bc0803ba500100c80360806727000658804608005170cdf5c802008001cd063a548088080274d005d8480a803fa2c001801cdc401b6080479900ec4083b6082f74900010480226fa8300018080006d02bce08002083a085000064800c3cc91c0006080016f0172e880180b444a10000088012080024b08002c5034a6d005a08003b90055f0801e52ab84001e0275d804600802159004a888032a9bab4001608032150008b880140eb040001254b99c004613eb1000481c95000012a9e3cc003608007d3ca6e9080260b778401067aaa9800140802b7b03739080187b2e400144087e20f00003881ea0801b050c5d6c8012,
  0x800e6b00ef58809e080060d09408480760821d4300045080ba07374c008c046b9403ca0800a6700fd50804a61fb0400100c0894002408007096bfae480120804409035730802cc7ad380030235bb8004ecf2da4019e0807e9b00284081f66b0dcc00361cd5c8005c01b1700018043600000a080072700a8cc800808013073d23dc803417856c000e0861f39000038809608009a3001e5c80bedc47f0001401b188005e081ca0300045c80240800a310500ac80020803c4300fc808028080001734bb1080501eaa500190080005908004d50310b10008083d64b0003a0801008004eb097440802c2d65a8023a05dbbc01e09c97dc000406926400b499899400aa2b12300316080042700ea3c803c2a4074007ab8d09800a608001f70123cc80200800959abf0c4801c080021d080048b009205002a08012df02124081140a67280096080073704cf5c8014,
  0x55a7c01dc10d99c002840848c02ca0837657000060812208025070070dc803008071210009c480040800185058b6c8042073050001e08013eb0484a480260a272800d6029c6401400808bbb0105748012081d18b000a78803a01df1c00020800f474352608030080008b08000a7c56301006a08000ef080013d25eb4d00440801ab100131c801038736c005c0801e6d04d8dc803c6ea154005a080007f08002dd08aca100e4044518014208001670fb87485540803d97002b7c800a402348009001dd7800540801ef700a1d0806209f75bd00001480160532e000302aeb8000260bb7cb5000004804008000f106ed9c80aa15d8e00030025d0000300351e0003c80e1d8000c0800493003e3080044307b800180801aab0024a88072080025900df7480389376e400960ab2697000008815408002b31c43d0808408004c1018498805c08000df04631080303e94500022080c5a7000e04808a,
  0x981c34006a0800209927fc0805a096ec4001e080769f014190808a08002d700e99480320800083080011b06a5c900ac08000950e3580803c080efe9003e5880a8080003d079728800c080a00d00e2e08020dd49e0004608003f100ba3c801a080dcf900206080220803f59002f34802a0834ea70000d880780ff7c8002c9917c0000c0822f990007a88034036e400032080a0e500429480102405ac007808006a3143cc4810a13c22800640800ec3001d70800e11c044000a41f040001e150e1c00360801163004d88803c08006b9005e2080b008002f900e14082680817ab9000c90821c70e048040a21e8cc000c2a94dc001c0b71d400020801a23016f3080121027340004080a4230019d480240803925000e04803e58412000c60805fa1027104801e1b7f28001e4d2bd400600824a5b00016c806008182890008d4801c6f8bd400021497e000282d8430002a,
  0x809ea100ca10805808036ad03ae60804403c5780040081b347000288804e088217100005480021fb208002e4bc95400de119ee00060080305b003f6080d4027a88001c0800ce515bc40800608021b3135ec4802c1519dc00f008ca2c005e080095900a5c083f01e88e002b2080233300083480440ba2b4003c21cc7c005e026f400008080061100f37080341277280042255bc4003c08584b300009c8002081863d001d388048080014b016c28802abc3cec002408009f74e66dc803a298428001e0804eb50230348108080008b08000e31a4625002008b721100009480582644ec00800816c4f0018c4803a08111df000c78802c080038f0144e0803c01a9d8002a080b0410001b48006080195b16767880721e944c013e094988038a08527cb00019481f808164a700013c805a082f131000670808e080e7fb0002f480e001adbc00220800a97003990800c08002590104b88032,
  0x814bb70000c0802008011e7035980801e080024100ad0c80040802861090384804e080013d00fea0803c081f0670004f8805a0969840570080299b06aefc801a080756b0015e0801c72a818001e24ba8400ec08003770800623004b5d001c2bff8c004476447c008208003cb01a4f08044080dac9004868803c081f99f00043082620800665008c048090080854f0064a4806e962ff000061568fc0022238bc0000805c3f0000c0a2a18003408002e7703170802622bca400240ef3140022074688005c08002f50422e0804008c979f00006080f2081ecaf000334828e225be001f25dbce4000a0687d8003c49c8f0006c08752800f8080015d02f498806a08082090001bc8024863ae4002008003f500467c801e99323000b24b53ac005008020fb000974816001ee7c0170080a9d9000154804090e4fc002c080059304da648028035fc4001a,
  0x233640362072c400316bd333c0054080424300c6548014670f3c0010080008b08a0fc80080c50ec005a4d9a20001e080de770001dc8004080254f00d26c8032622558002a036e8c00100819f970001a48062080030100b600802a0803bad00ab2c80fa08003f1112038801214499c00205081ec00220621f000120800d0f0027cc800c08003cb008c1c804a0811a3b000bc0804608015bb2ad044821c080fff10001bc804a0864fd5000128863c0800511759190803c36c69800a003cd080024080125f12c93080180c4740002408019ab00d8488012080040f042624801208000e507bed0801804788000960804a7d00d38c80540800b8d050a9c800e08001a308001cf013cd1000601d4c40010080134f0d5b34800861409c00120a95b0005e0801b3700a1dc800839a9640084078a4c005408151630007f4801e080003b0800161261659002228857c000c0d9be400ae,
  0x89e5c0002080345700df4884e4031e300020070e70000426c2c8002c0805a67007ab08058080849100ea608018084ac1100003080b40810b5b000768807808fa35500001880623f5f9c001c080050b0981fc80120c14880036b98bb4000601e540001a8220d4001c08273ef000abc803e080625f0013488030039dd8032808003730831a88014543f800018084f2cd000070801208007c309f6948042047a0800520209f400325934e000040806e45005b988080080421904eb7880a208058d300aa5483060802333000b788160b12358004408000d308001e703680100402f1a8000246c0498001e0800cf110569c803802b27c003005af1c00160800419046e00801e0a2c34900000c80c68a0ca80120080afa3000618803203ac64001c08011812c324480144b6d6c0028080271901af1c80f2080135d00af00805808003350046b080e00675100106,
  0x80095500a88c802a080015d04959880540602b001bc063208058208046a900541480840800b65492dfc800408001190c900c800e08025d9072788802e105ccc00060800829003c00804a0430b4001e080402b000b30802201ab1400185b290c00a80800b47009984800c080c6eb00054c806008088fd0071f48036082788016a080020b4a1c7c804c080b201000384801e08006c59a3080800e0d1edc002e01dcb800080488f8005e080326304a184805011413c001601c350007e080015d06c87c81e80892cd100010c80e8081e1cd0003fc828e607158008c0a43e0014a0811eed0045ac803c09cb240150b73a7c00340d7f7c000208804430000f88058080059901c78880241f4f700002053c14004e08000430800223223cf10100080065b613e30809208003fd0134d4813ed2bff0004812f5c000280808d9b0004b080f011e950002608008411bb3fc8064,
  0x808f8d0003cc80380466cc000a09a038001e0801a170022ec8176ce656000282de310004e080074b0026048114080004908000f1172cd5400608025bd005f40801a041fb400162da7a000b008015d701430081da02b45401d402fef40180499aa401d20800071031b0080301fb9600032098834005e08000290800061169f81001a080033dca9f6c80660926800028027ab0001e08001011d27ac820c82ba3400e20800d2b2c6e38800c0802aeb0018008006082502d00017480540804c6700276c805008010c100fea480ba01eae8002808023c5124e488114061d4001581a41d0009c0801ddb030ed8800a97d0f4006e049a68006c09ee7c1000010803a0800b57158de48012080b5990001988020080108501ac48800ac7158c0012080045d98f40080200802861065a4081560801a6b0045d480280800a390499a480fc045dec0090080098957cc24801e08007790d2db08032,
  0x800bcb0a8384804835226c00489f9a44003c032d3c002408000e317e3ec80060816207000210800848afc0003a08005578d3e3480200ec8fc004c0801381004af4805a080a53b004a40815e3a075c019208009a9027a60803c082abff000668803408001992d09008026084099900044c83b432bb7400a0c47d9c002c25ec740012037e100054036608003a18c60c008a0800053080013d0bd421004e34f854010858eb7c002a08065a10137a08050080018d0f1240806a0817279001f2c802a08029c30af038806c0801675006cc080a20800dff016d9480e6035a50003c080b6870002d882be080051500829c80180836ca700025c805a0801e2f06318881cc9dd4c0016a080003b17a214810802af7400be080015b4949a081dc0801c1301fb58800c08008bd0e5e50800c0802ec103e5e8803a0d40dc0030030cb4002a0807a0f0005108008080004f06af40805e1e8a3c003c,
  0x1f6740008080134f0459ac8054197974001c1f53cc00120802e1f00be50807a095fb4001608003fd1e3d50802c0845f05000308803c053ea000403d3aa000e6080671f003b8c82b00800fd3020634803c0a5f3c00a833620400ce0800161590ed0801e08098b100b5e4803a751560030c09a158024c080008306351080440b43b80018080115f512198800c080d3690011208018080250700a4f0802a080ae670003d4801e08005657b66a0808a061b4c001e08005ad0096d0802e035d0c003c0806c5f0004bc80300800a9f05da1480084ca2ac00041e975c005a08001bb0165f0804a0313c400ca08000252401f881f20801eef0b853c80b0c066a400880816bd3000ec4803e04abd8002a0fcadc0024080049d023b7c80180839ea1000044807e173f90005a080a1e30007e482bc0713f40026080fa9900149880b4253390009c083c263000388823e,
  0x808851000e808078080298f0117508028021e400074bbdc68003c04eda00010080049d0030c0804409a56800240d8af000a601feb4013a87f790006c204f58020a0809f95000d2483d20800509064ae0801208001eb031d448054027c4c004e08011a7098218807815ef3801aa08027b9044d1c802a14f5a00004082af7700013880780803d7b002448804e03330c0006080015b4f80008018033c90002401b708001810a62800140413b00058080003d08001f7043f810018080026501ecf0812608011ef051a8c808c5c1014004247e0a801962706b4017c0898b6300008c80580800e7103680483da0d7b6000b208013eb007af48008080299b005e9c80041b75e4006092331c005c53eeac00160800c894512c08036080029300f48c806e0807af900a6e880100800b5d012ee8804a080dbad0003f4807e0808351010b6880a67b0264000c,
  0x83a1ff000504802a0804333000b10804a08000a70df02480361941b00012d17dc4002a785588006a080157f142eb48084080007108000d3027ead000e0801c2b027d4082c40801247253cd8808808bb217000048800608272830000e48006080aea7000a508050080bce1004c90828812e7e00484080097700a308802c021080000c0805b2b004d0880462c4ad400020800a210313b8804c0291c0003c080357d00ac68802471f580001a077bdc002808001b7017e44801e0800029152ac0802c902f78002207604400140803e8102923c81c80801b2f008b3480720800c2f027f0880a208003b9b94344800a080011501d5b0809808012af448d008100080004908003770993010252080da510007d48012285ca8045001a5980014385b50002226b83c004808015970038f4806e08000c7259f40801612ce340042080092f001b90800c034e18001e0808f8300c684805a1b11880008123c58003c,
  0x806f8300ffac8010080023b0a87bc806808080cb0055e4806a080033703fc18803c1042b00038080011500eec080beb29fbc0018080373f000984803606c2b801500c21480080498b9801b083d7d800720800ad9125c2c81000bd51c01d0080844f000c8c8024966e9c000a0b8188001208000a7080021d01968d000c336a2c0060080005904fd94808033cf0401c80de4e400403ff90c00c001cd7c000e0800dfd07aae080240255f8001e03558400124e9038008808004cd12a2a88108080125f001e488024078b7000aa08007c33a81b4802817984400c6032b20008c0fe8e80106728e44009c03834c0062080016700f740806a94acac04fa0d863800840c3f50002a1fabfc002808001190993848006aca640009808013f907c8d0804603edb4000e0800c07024d18803c080969d008db08076,
  0x800ddb002dfc802a080febd002550800e01e5e4004208130eb001970805857fea000a897f950000c026118005008000e51ac5a8806c0808321001040805808000ad026a3080fe080f06b0028348012080034702d370807608019311b32f48150024444024008003ad0056f4804a47893000940804f67000d688060026328000e0b2de4002a2e437801aed4118c01bc0809f230004d4801842777c002024a384002e4f5fd8002a08242bd000a5c80d80803979002acc8002d036d00096239c2c00640801bd1018f24803e07a2a0000c0965a8006c1bc490002408039fb006e688034080b5ff0003c080261f86f40040080336b000714803808261fd00010c80ae0800b5d001e5881b43875400110080008308000890762a1017208000e523814c821c080fad90038f4811c08023ad01267c80100800fef10818c80320800dbd1249b8808407c040011e08001e71242e4808c,
  0x80aac0082080ce2f001860801e08000a70e3d3c800c6c849c00ba1ba30801e6b00ab40024080010d01f734803609439b30000188008083754d00045880060807fcf000a7c8024062e0400040800a81053724803e08007bb00b1d080ca080075500896483f0081018700210c831808007cd7b120c801a080383500189880180428a8000a081392d00213c800209469d5000010800608079ab005654806407b69c0066080955f000510805c09bfa8008a0ca23c1000004803c298ae400e809b784007e200000591e720809608003b312b574802c3a14940006080c46f000190815c090878000a0801ae30052d4800e08313c90000e88024080fd5100016080060800dc90011a4809c3de8fc0022080058f0e07788008080546b017338807e07f27c00c4080006708004c103d76500e6080118102a71880ba08008235a7d3c804801f30c0102144bf0033c07d7c8007e08002a1104dbc80040639540018,
  0x2c371800f808010790011f8802a0806647002be480b40800dd5005b9c806a0803199002268861e8d51cc014a080011526ce0880a80800f4f210258803008053950363a8801808a56a70000188014b498e0006008b1b450000a0800a08000b307821c801808008330098f480600806ca100b61c801e080545f001fe0802008339530003a0801c080048100bdd8805c080179b0014908066080177700bad4801e080e9ef00080880420803aa900625c800a08013073a6dd0800853210000700810e17002b20805a0803c0d00369c8008080658f01e10c8018218ec4003a08001c10124f8807a11565401920800e6b004120801209392df00001c801e08094690004c08012083248b000244800a08007e100f168802a21f66c02120820801000070840e93ca9c026a08003d107e3e0805a06074c0054080074f6d69ac8012080144516936080fc04928800824e5484002a0801169011a908008080362300ed40800c08009a3022838800a0802f4b022af48038,
  0x16ad3c004a3e5250003a0801093003e4c8042080564d03247880600800029080048b1c9399400e0801a89034e14801e0832c3300010080063b489c000a084c7410002a080060800295007fbc81160ab038007c080052900ecd080560b92ac0016080082158888880127325f400f2080fde50005f080160800347006c9c8042070560003c606108009827b8e800400ef988004e0825d030006e482cc10297c03ea08053ff000eb080040800257432e58801a0808c270020bc801c08003f50095ac802a063678000c08005b3012a50800810000137c1f00806408001190292988012095751700000c80380805c4d00037c801808002c505cb64801608000a309c79880a8157968001e06825c00f61237b0003810001a52f4860803408089db0004c88030080169326d018803204beec0004067254000e04b0b000160801843001374808c08003014789ac805204fa58001aab8c24005e,
  0x800d5519bcc0805a080074b053214805a087bab7000078804408000df0540508040083ff47000090801e5b65b400140812f2b00298c80460519600012080a387005e74807a3bdda800d0082961d000ca8806c0604b00036081c2770001448008091ef7900001480ae1c6898001808000ad04ed88800a0800b1b075d5c801e1f645800240801433003e10811408014a1038838804e0801db3009abc800e0801c2700c2908102080100f002c748004080156b0054b48026019f48003408003cb030db0807208083b900c3e482be080018d01b990802a246f24005619d170002aa16c74008a18aa4800ac0800133186870808a21d86c02489e4b8c003a0800e270025f8806603786c0026080d50b001540801e0e6fb4003008038c500d34c80880800ed50070d480c2080035501aa10809c08016550033f8831e08133790003ec801c080099b066e04803208005fb1e7d00819c081bc730010c8800605a5c4000c,
  0x80c1db000648800c1e62d0001e0819a47001cbc800e215c4800060802c230030f4803a0801675000dc8800c3de660004475cce8001e47d83c00609fac94005408008e15af5cc8034081aec9000da480120808ab3006e8884ca040b4c006ab6b08000ae01a8bc003808005d101620480640806e8900ed0c80f60627000044083d0ab00005880240800a9f006550805e085b87d00006c80f20914d8b000050801819d9e0000a0816843002754802c822c44007e2fb1f80132060cd40048020c3c004c038cdc0090125a24005a080013d080026508593900da080103d00170c800a45ebb003e006c2b0004608003b307e8ac805008047dd00476c8006224fd80034080723b000ff0803c116fe800180801f01003018807237902c0048080017b36798c802625832800524a4f0c007257d380001e10fd640006080b005002c88803c,
  0x894e001d808051710038108062080c39500017c8058090f540014080139d004ad4800a12e640000c080e917000bb8800e08017d5071a7c80046cf1a4002cc5ff240100086b5c002408157c30000fc802621c7b8001c0800257463b60801251384c002a080004303ce88805a089f5210000b482a8080007f041cbc80180af204022c08500ed00021c81f408006c502a274822e08005510063f880900802f830338a8800a0816739001d34806e08098290006e8806a133014005c0833c470002bc8076062550001a10bcac005e3e20e0000c08005290234d880202bc378000a696f8400060b026800360801169006eac807a050ee800280800c9100c76880da0801ec7010b5c83720808cdd0039e0807cbf3c5802d20730dc0016026fb8000208020770b0a64806a08000e308000e95c6341002c08034010009b8806a081adf500218480120cb5b0002a08000652a64bc82fa,
  0x80944b00243880700800ce30065288012080a5e9003f548012044ca0004808058970074108044080092500d868801e0506a4004608001bb37cf80804e08003fb0620c48084081723d0006cc8014080a6c900026c80040809631000dec801208020ef001b4880300801ce10019c88014884500000c0802627000b088034080015b080019907fc810012081f25f001134807802e584006c080a8370007bc806208011e708a0d0807e09ab9400060802eb1001bf881540800853c04c20808a292a6400e608001c11c3ac0849e5947dc02160800aa90110c8801c080000d345360802a1e73ec006e9a4810001c08004e1006df880300800e17041f28800e192794000a0801bd116f0c8801208006d93c46ec8006080808f01369880500802719007f48804008075b5000738801e212b5c00420800481003c48804807a058000c08263690007b0803c08009eb010e188012086d0c100003c803c96639c00aa080261501bb488066080047f2e77c4804e,
  0x26040000c0800167792c78805408000a7047e80806e0807a23000c148094082036b0002ac80a2246b2800cc081d8e70004e080240814521002ad8800603177c004a080015b01b39880cc080b4dd00a9a080f40273d805b413f730005a08c37c300005c808a080011b0d7d988004031e0000180800abd0255f080200823bc100023080300802ce9009f5080406ddd9000e408002ab0d4238804e019efc001a082b57d000068800a0803e8100077480120800acf688ce08002d71854005a027f5800065638e40064891cb400d41cf90c003a080263f037758800228d0cc015003c2fc00460805999018798816a08059f50053fc8300080f265004a4481bc08009f700f28480ee0e51a0004e08017f3008db48060082448100069c80620801cb7009d40809407a7d800480806d0d0027788032080075502565480160945a8001408000a735aef080ba080127943e0048022080035f080065b0088f90008,
  0x80029300a2d8802408001910297c0802a1f9cec007e08002cf059370801e416d6c0002071e3000640811cdb003d6880803770180040080076d00571880120800257080028700b7fd001e129558006c08002bd01a550802a081ab37000b7c801279d6b80056567604000a080263b001cc880420a7f9401340802e3f003044802208f2b27000018803e0806a6700157480f608170db0000a0801e1eace4022e08022910019a8805a0800e870028ac85e208001f701cf10800a08007cd07fb3c801e9a2480001a08005991a66d4800408001853c0d2c808aa431300038080103d0020c0806a09afa0700000c80920801df500c05880040456c0001a080025f0800397006965000c11b63c0010080107307bbac802a084300001e2faa44002a08002870077d080a2080016f20a84c80301ae92c00120826cbd0007f8805a0805b97024d74816a080181d002920811a08066c500c58c804e0802519001d30804e02899c003a,
  0x568b8001c318330001a70e1c40046582930005008009d9109fd0800408007550a6b788066081153900024c808c08000c708004b102d705013e03a328001608012371aae0480360802f4d075510803610a94c007464c78c005e0809991004440809c08006b90076388552082b0c9000bf4804e03f348001a081d0710004dc808a0b128000121181a4000a08005930090d88030080307d0366488020042568000c0810133000a7080700800b7b09ac50802c08004e10525388016080025903b5ec8020081f33f0007ac801c08062db000a1480b61f49a800300801fd30011088030080bd1d000248801e0827ebd00052c80840804d6b000adc80542e56f4000408000f10e26d4802a08001331674c0808a0837ee50000e48038d3bc8c002e15b7600062080032b01af1480407310ac009e023d20013808015c10d4ff081740802c9300ee8885225298bc00a2059600003008045bb0003a0804c,
  0x41f8b80022080efc30006b480fc08009894ac2d4800c29940c001e673e48006c081f5230001e0808008026830121a080960315bc0574aa01b400360620a0000236a84400fadc84f800681ccd180024083a693000410800c080bdb300036880164b7434006808005a70564948004080094901a55c806e3219e801c008001f700a938800e0324a4005402924c000a080025717b50080363d938c001e08008e9069f18802608018eb000cbc80ee082c983000b1080323d3ef40040620a24003808019510080e480d6081a33b000ed080ba0824701000e7c808663afd000a00814059002310837a0810b9500028482687675a4003602b7400014085768000a0808cab002d9c8002081d000090080c6b3001ca08028080154101bbd0807a080048b08008530048bd003c31a1dc00f00b543c000a04c7700066022c5c00122a6fc0002c,
  0x8002871bd84880203ca0180058080048b00e9e88026131a44000a02b7580014070cd00018080031d008ec0801c08100b5001c98800c1bbfd0002606a70c0036080023300666880ae1cc01c00d608145cf000150802a08000b511d87c802c2d78f4001027d41c000e081cc130001788006080294702467c80180ab2bc007c08008710db534800608013192e08188014080c1330003e0803408023c90017e88086080058128385c80b25121480242080011b00e894821c4e0c14044a08d575b0000688036080141b0a414c8006080011b08004d501f941005e0830d1f00069c806c08400bb0000b4801208006d90554e8801a719a6400100803f650034448014080e3270003ac809a08170e9000ee8801e0804efb02ff7c8006080202713fbf0800c0275e80030b5f248008c0d8b80007808003130b6210804023d690002c080017b01bcb8800602410400a0559c44001450a5a401fe,
  0x80b7cb0041d08026080707500391c80280b14a4003c828084004808001a517b914802008077c5000fac804c0800a75019adc802a08103e5004260801e3653c4009c080127902a024801a080018d013c78805e0801a5100303c808404a1b4005c08027d1027884806008006cd0cccec800408004ff002d6c80200808acb00056c800a080b6ef000ba0808603308c00403af314000c40458c08ee080076d8a0de0807a030ab4001608001fd118200801408009c71b1168801802b2f800700800623766f388012080152b10869c800c080afc00200801f7b05309c8024080136900b35c800c755d14003a080047f02dd3880a208024290034bc80080802353006c2c802e080008b1a9b98803808008150c63b8805a080a6df000e74801e126cb8001c088ec2100003080b0595fd001780800335d846e080984fc3f00060026e9005ec08007570b9a48800677fcf4009e4b7db0001e0800abd009b9c8016,
  0x800a131d0520801408636a30000888060080029500e66880040800355080038f023d91006635198400f008003fd23c81480540d3ee400620800e5920d218804e080ce4700373c809a6e5ae8001e0800b4700d5e4813e082cc8d000450802021d15000120802ff9000fec80960802f75027800801608700db00006c809ea194f8003401fa1000d808005a700d980821e0809e4700898482fa0800b510385d08028080007108000b326a601005072e72000400800c11002fa0802028d660002a1cbf4400940567fc00140801dc5008cb480040800593005b8c80541566b40002157d18002a0f6b2400ba2b0280003c4ef3e8002e08002e75fdc248030068ab400781c476c00d8102c0c010e1ad0f00002080d6bd0010cc80360e9d2000460f096c001404b3c4010e0802acd0017b0877a127bc4003402727c003e1c0fa8004859c788001c,
  0x80570700037483fa057e40001208e5fc001e0806f790004e080207a22e0001611cd0c000618235800021147840064080012518c8c480141852cc0022298e30002c080d4f5008338804c080015d02f340807208002d704f194803c7a940c000208470350000a080120800c410c8824801601c6b00050279f700028862fe000440a7428001808194a70012b880121a05f4001208000653f33a08004080024b789228811693d064014a0800fa700890886cc080024b79d9c0815c08285f7000e488004080077900df80801e80b29c001e122388002408431150005408060080009726880080600805bfd002940802008010c905630080100806da50029a0802c08011470027088070323e980014041180003a08934c001208002f51b2448800c08013ed23d51080300801f0d00f870800c01ff080006080156b08b9a4802c4b24ec003a080002b4936808030,
  0x800cf738e90880240802d43068460800e0824629000074800a080732b0008108024445008003008043eb028968800208003c71c146481900802b3f00bd0c801a07e4f0001606cf9c0006097b480096084cf570000e4800c08008057d12ac80020471b0008408128d7000218803003030808580801da50008688048081607f000118803a080582d00d1dc800e08011e70ed86880d0275cb8003c105ea0002a08019cf08823c804e1dec50003c080006707cb7880540354f00032080235907fc7c8006031420000c08030c702a818805249af04003608001b137fc38802c06bf200006297d940022093c9000420800d0f074244801858dcdc002a080066500d7b8801208036530314c480080800427014e24800409d641700000c80ec4d53b4002a0301a0002a054acc00040801e25001e6c803e0800139a79e28801634cd7c00140b650c01c20800337275cf083de,
  0xec24c02a40807e01002484830208091bd0043a08052080028d1f61ac80440807e9d000f2c8010306f3c00720806ac900141080540a6ff800200800f2500a538807e050ce4004008012af02060482602b100c001e0800b930620f0803a08a534000e08002ef00a100801c171198003c080035b014fd080085977c0003007636000fa0836f0d0005c480f607b00002ae7a72a400be0805f3b01ff688080081b089000548807002cad8001202118c003c06a014002c080059901801c80c0080305900b6ec804c08031c7000c6c807a080384106eba8800603539c00160800577006f90808a082d98b000084801408119a7002ffc80480805297000334803008007e16a40ec804047169c00785288f40440077c2c01ba080b800164081c27900077880ae3350d400ba0388a8002e08004cd0277ec80180800b3f012774800e261ac0002408001fd7c1cc88028,
  0x83aeef0000b48002749f38000c09ef6bb00001080580800abd0027c0804e0a24a4002c0803109000f7480240804ac5002864803608002510c6a58812c06d940001e0dea9c001e93f688003008001fd08006df00a559000a1378d400208b484c000a057c0000b00402e0007001f5c000fc08007cd001f38812210463c01a208002f9007ec0846808030710019508020025a90002a02fcfc005e08002e3016f20801a2675ec002208715b50001988038080310300060880ee249b64000808b5faf000014806604558000100800139099c60802c080076100c5d880a206227c005808042830035648026080afbb00084880580d25880054080161b001a70801a08000a30a6b8c8004080364d000b3480240812f1700051c800c1f03ec002c080042708bb04807e0800ceb100180801ec759d4005a0337700016082e30f00024c804208015c50025e080b00801337018c80808a,
  0x1f5bec000a0c5da800b0080085903c77880180c2ab8008e1470e4003e08000594bb510802e4f0494000c08000950285b4806e088ae0012acc276c012208001f70d9568843e189274001809c9ac009008006535e4644801c080458f002d3c8078081097f00038480aa28c6c000a804cc10002208007ed005a9c801408000e50a20c4803a0375f0007a8a807401ce3570800024080015b0800509012279001608019ed07ff8c8030063dbc0018080062b022794801e23d240001e2fdccc00060350e8006601c5cc00e40590c4023cd73054003c0800b1b22d50c80463852a800060d250400363f1cb0005a03aaf4005010000472d638c800c046db4001c29f10c00060663c000782f5d10020c9821d80106a6218c001e0805a4d0052b0800e181f3400f4da409c0030,
  0x1f6b4000180801f7b0050b08018405d60002a0804d65000b148036080c59f0010a08006080006b021b848058080a60300417c8008130a9c008a080048b056b40800407ae380042a08ccc0212080173301ab70817808007eb00eb2080b00807e7100b2c082ee08002bd058d5481243e33c4003e0a07e0004c1323d800129f876c00920808fb70004c080d61c826400cc027b04001e080099b0042c0800c08000b5090708800e489704000608009d933d400801e084a42300005c8036080167500e0188016128f04000ca0a5440008100002921279480460800c117c1b68802c080326b07f1e0802e06ef6400260634180046080068506d0bc801a0255c8016e1a0dec03bad02b380082080035f00df2c80e04c0bf400880883a050000fc8288122274002408023f900b2bc802c08013bb0afbec80060801c090071a88034080247f00c3f0801202e4040050,
  0x8002770aa13882b8431908000402b71000320801b47010ba480a608007e10a938080b4674e68002a3dcd1c000608001cf00db1880bab3a9b40006080004f03e418801e08020b1001554801816e3cc00d20801525001728801e0801e2f00504c803c0800c9100cec4801208010a540e030807405ea4800f02372a8007c08105d900369081221f9f6c000aaa57b8003c0800527489b4080ba5658e400140d60ac002a06df100034079f38000c071af000320802867000d2480a80808c9f0001b4808808823a50000fc864218274800900800241025998802cd37f9000040377b800660906240032094928001e084268300005c80820809299000318803608009231028c4800e08eb793000010801039333000420954f7f00000c801e0801ae30015f080360800337053c4c802c549d2400a0098eec007409fcdc002a0a1bd00018,
  0x56d05000100c9810001e209f04001808006f1002ab4801e1555980042080127900819c80144a5e34009433c0b400485d780c0054080c7190001bc804203c52800e0080006503afb880780800e3b61a48880f4058aa000060817e8b0002c48042314bb0001215a1f4009210d048002e08000290a38cc8018adeb6c000e0805e310016a08034080c96b000ac8803c080050bbd9fc08582085d25d00003c81260800e9529aa508026080300100136c802a06ecf000ee08008e901104c801a550840005a206aa4006608000596449c08004233058005a080982f002574805a08003d70d86f0803c1bee38002c0818af70001008016882bc4005c48578c004e02cd8001480803afd0082b0800e080b609000554807808039cd00127c8012080a3af009c408028080031300c7b0805c0802921001aa880a2083f1400ea2808e00066249c940216,
  0x802b69000b0880660802b3f01bc4c801e08005b3890c608036081d311000b8c805a080038b01cf0080041bdd58007449c27000780800bfb0576a08046080010f03c9e4805621f2c800227762140036080038f0548b8801808004c70dc3c8800645f7bc00200800a31d97254800a0801ab109463880e006fed801e0080102b012aa882160256dc01c2080033b00780881260fb18c000c4cff64006c08043930230fc804c0218dc002a0814e9d0002d080121bd6bc002a08a619b00007880d2080597500adac804a0800427032ce081b65d9d0400f608100490033f880040800c6d00bdc0803c083cc25000468800c080ec51000d508030080203300bb508012080001f0a2bac80120800b4700efe8800c0800067034cb0801e0df2b4001425ac9c000a082f6d7000438810e080164f02ecd4829c0806bdb003ba480ea0800a2108adf0821c08005bfb5d518804c0819495000180801ad1a6a400180830d7f0000f48006,
  0x242f800247516000054376fd8002808011fb002d18800c0895275000090800608004090ad21480026b74a00030559d8000340800251006fa8801208001c903915c80020577d000be080155f01cca480780215dc007e08241630000a8809208c043900005c83600b018c014208001bb0104a0805c080701900027880ba08000d303fa9c8336025238001e080260f01589c807806bfe4000a08029bf000d9880480c7338005a6a96ec00240800fa100108c8038080078d0155ec803a3645d8000c080023b01b9c0801e0800b7b0366e4800832035400f0081756d0003748016138348004e080258d03063c800219bf380040032d18000c08002a126c1908090960ab00194060cf803e20800a750258cc80060929de7000018808418aa10000e08a77c001c080ee4900032480661414b0004e08004450165b4803e0c04780178080009d0e71f88260,
  0x803aa500749880460804f190019ec802ab01678001e744f54003808609c007c20640c006e08087f7000908816251356c005208017ff0013b080de9dfe8400380804a87002c5c802ace5a9000b808005a711ef20807218222c02a808009eb0e4e2c804802240c0054080a3fd003404800464fee4001803c18c00ec425a5c00160807d8f0007f8803e08006a10e90248210080043f01ca0c808201b0a8000208e3fd700002c80060c9778003608a8f0b00004481543c3924006e0286a801c80811a5f002138800c08000bf481250801c0804e2b0007688042080e243000aec8060080018dd21a7c800c080021ddb0a8c801e8290e000a20933c27000024805409b454004808002090628a4801e0806ee3001e788080124018000a080015bddf31c804802bd04014a0800fad0022b082f6080253101db4c80840801faf000d348046080151f34f8f080c008008bf2549d08014,
  0x1d624c006a0801d710016c880501fac38000408004cf019950804ab1419c008e080115f00a4a0804e04b54c0020080007f08001fd049e0500a80801f39002cbc800a08440d70004e080320810c9f002054806a08001df080068300a969025236c96c014c0821137000524803a0800a9300661882c42274f0007ac1ebbc01240ee614022ec3202800243f513000241236780026080170f0046c4800608016e102ae50808402c4e8000c08fd70002a0580e4001808004070ecbac8046080a693000180801808042f1009a50800808002d7472fc080188d5210000410003800148083a0000a62f2bc006e080091d007090812c06acd800f0088234f000058820208003f10047dc8066080085d0609d880c6489abc027e08000e346df2080b2080089b00cedc81b80801433068d64810604d580006211162c00060800bc3002110801e08083b9000374802e0809bb1005e388020,
  0x84ad050000d08012080023300f43c8034663594000811d6dc00c6024568003632351c011e0800f7f1f7160802a0824d69000684803208018c10011688186033a9c01fc0800e3506fc0c804e050ad802be08045f700f384817a0802b9700310880b4080a80b000e70800208001f301705c802817fcdc0098028814000c02926400060b0428008a04f85c00421069d0005e080019108001e706450d010e0800a1f45d18880480802c2f064ed880683ada980054049d3000341a1be80002082cb6f0000ac80a667ed0800542f1c90009828f880005473dbe801ba01fcd40020081ad89001b4c81e00802d9d036764810e080059f0511b881ae0800b2302693480920866bab0001d8803408001e70ebe60801808f5b0100003082660800fb502d83c800608007eb00686880584d5c08001206435c000e080041b055108801c080ae0500063080420a1dfc0050,
  0x801e4f0abc60803c5d11b8003609e0c4001e08000df07f68080180804c1b007f50801a74465c0052080b69b001e78804e02007c006e01b500002e08002dd0ed63c80140801acf200f5c803a08006bb0091088084080946d000900800608008e100f744801e8e8ac800180804393009b588012080247f0021248044080b7cb004754801c0804e9101c56c8002ae18200018029c90004c08002d7009768800c08001c9476dc0801e0803e1d00ff2480080280b400040800cbb059cdc8018020ed4004208008e900b14880360723cc00b608009e30128e0809a649fd40072139f08003c08038050023d0803c08003730c0528800e0b61a4008e270a20018c190c0804320c9abc01ee2d64480004252b40004808002b300f5d0808c0803095050548800606548c000a080d43b0065b880025431dc002a201e200042080045559351c801c185334001a,
  0x8041770021648058083b1fb00051c8050708a54000c080003d324104803a2daea80012080067f8d8cf4800e08178f10005f880060807e61000cbc801e08009d91b02b0805203fedc003812a9f4002408112b100089c80120eae30002408030fd00302880a6040794021c01dab404c809517b700000c805ca9b08c001205808800e208066410011ac8024080033d05c1fc80200804dd70076e4801208000fb01038880160802653007b3c801e5051a000260569b400760847f800320829c5300043c800a08016550ac5f08074500788001208001cd2ab29c806c080713300358480d61c9920006e0f1684007e080040730c84881360800a930b45dc806864417c0006080009d071d4080660def34001203205001f20a62940066082b35d0000a0864203209c009c216c5c002808012fd002064802a080016f00d5c0802a08009a90028bc802acf64c8003c,
  0x5658c001a9c8d70036c0802da1018bc8848c080782b000200802201d16c000e0647e0005a15aebc00820613f80060072b5800060800c31049f1480060393f0000e0800de5008aa4802e080007f080013335aa99002a082f8f90000fc800608009ad002358800c08007510b9fa0800c080042707d1d880320803565000814800a69657000300809c2b0004b0801228dae400660825a470003c0801208001b100b064803e425860003460e23800060833e710001d48048080b56f000654803e18f4a000be08226270011dc803208003b3025f408034820e48000e191074003c08001a30b92dc809a080002908002512aabf10006827e5c000e08011ef003e38815a02127c058229433002520801aad016c5c800c0801445021b648074080375d000c44800c08004cd007414800a44cb2000ce0800d4f127a2c802e7c42680038250328003c0825cc7000c80801c7c0488001a,
  0x8152b7001c04829a4ed25001f24924e4002a1b0e48008a0801b4f00f25482c40800e9b1247ec80e4080e4c7000ac48004088b98d000054800c0801aab02804480080b76bc0034080055701cf2c8042a815d800a207854c004e08001f300b4788018080c27b0001c8800608162d90000b4804808016d903a74c8060081ac29001f74809c05bf5c00500805a85000754805e08001eb140e988024080a93900c27080800694f000a804c720015cb05868004008002d70f80b8801e1732140074184754003408034370004ec8096080233300e79080c8080011502576080fc0805d8025e0806cfd00ab8c80e811ca2400f007254c005a0802b99000e8880080800175037e088004080529d001830806e080491900286c801608001b7d15968800e080247d000e84801608051d3021de0805008046df01324080b208088d3003c84805c08f2d8300001480340804df90017f4812c08133bb0001ec8014080051100370c804c,
  0x8006d90335e08342080010f08001bb0687d502c29dc218001e081ac6900030c80cc08013c300813c810e080b49d00031881042ce3a0009c071cc80048282278003c08009a9001be0800a5fae34000604bd800006050a24001408375fd00005c804c6020ac001e03bcb800a23ae66c00260804b1f0010b8808e0801c7301529480060498c0004a7e74b4005a083bdb500069880280808e0100f498803207e14c0102098bc002b629abf4040208045bb0008708120d5ed900048028c800008096375100001080286d28a00038080078b295d90806ac0d974001e0268e0008408f63e3000018801a080dfab00052c801808015f700cb8c800c0801a11230aac8004080ffef00489c804808382f9000474805c08275c50009ac8030025954003008020b1000e448004080101f0041f480d80c521400146b707c005a0877ab900005880360803cf7030d348114,
  0x803707000bb8800e32fbe4004008492cb00039c8036280590004808035bf03c60080ea080271700405c80020802e1f0534f88064063420000e0825baf000e8c801e0800cbb00d0a8806c062b7000523e4aec00240e26bc000208010a3000f40802a0804e53004dd480600800a9f00b4dc805a322a0800be31f77c0086080149f00be3080d00800d3f003ab0803e75163c03c04a419400220800bc321f630803658f62c000c0803d43040464805608039e50064a08030080101f2f8b80820408016c3005ae8805e080030108586c802c34db6400a60800107080024b0fd99900020809007004a9c803a0808dd9004e60804208000612da38c8072222ee8002a08000c51c320c80b608002ef08004d50080c9000a503e8c004e082737d00025880140f7b2000160805c4d00057c8024080202d039474804208085e1000228804a08018d10e34d480100801147070e3c80420800445294a508002d88aa40070080009d08001b702cc4d0056,
  0x80110b004ecc813e08018550b311885a00810a71000af8808001d3a800300829b4b000178801008025cf0c39a8806808035710075b88006188aec003c08018a708f21c801813dfb4002458df3c005803e8a400240800c0707cf5c8038081c70b0004fc8054089c02300004c8016da9fd0001e0c35640012080008308001cf046c51008608013f3049fcc80660804d590003f8801008006651cd568806c2e4400003e274b4c00361aedf8004e080849500559c83460801e7101743081348a3f28034022d5f8000ebba744000aaacec800120801d6908e37480600802501006804800614a82800240800b1b5dc5a0804a085bcaf0002d4803608012af001160807c0805e8b00b08880380f8758005215aeb4002a08003d1cc8f408008080033b0d6ab080180803bad00b2008024158128005e080325d02040c8350080d8f5008014818c35eccc01ce07596801f60ba5c40012,
  0x80050317d6b08022069c5400180501e40002069f58006008068ff003ef880160da844000608007eb005040802008039cd000c8080361d1e6c0024080041b45d59482ac6c8c540012080276d000770801008009a992be3080360800e090017f480300802335000654800c080048b0273cc8006080013d01f1408018172fb00020081f26d0002f0813008031b101425082300801cb7113d50820a0800aa9001a5481ce0a1e60017a08045e300053c8016183b40006c832908001e084694f00003c809074d8ac0024081068d002904806e080023b08003f1006f69001208039830007ac8028080082303e334807e0800313052128806e08df5c00460802aeb0017108024186d98000c0841f4d000210801e0a2564006e080023908002f9006b19001e01aecc000c080b9cb000b5c809a082179f0012f080142ac2c800400ad7a8006c47e7d000480a83000062643cb4014e034aa00096,
  0x80051b005bf880066b78ac00cc08059f500432c805c5c605c02a0184684039003d99c000403a59c001e0803ebd000468800c09a0b0003c01dbc8004408ad9fb0000d0804c1d4918004208034c9004d1c80180802e8500156c800e035bb8000403cde0002a080017500a07480060800313013ec0800808857390000708010085525b00003080080810e7f003b00801c199038004a06389c01ea08032cf0017a082e4080122b000f988112041e14001826e9d40044080020900ae7480ac0801cf3007be48002511fa00040038ee00006a71b64000808008e988a6d4806c080011b080013d02dcbd003c0816e83000dac803461f554003025ef54002c069ff401960800923025a58807208341c900027c81200803a8702bf2c801408000b508000c10945ed00600801bd1106cac8024093e0c00120a07eab00001081bad5f324018e086f70300002082380465f002c0,
  0x802c7702d6c4800608009710017c88010080280700d1b88008ccf508003408015c1230130812601fdf400720802e9305238080c66e5bcc016a080052721d3a082080800bb902f61080b024799000d608004ff02f574804808001b1d748ac80380427fc00160817f4b000c78801208024f7068c04804401b284002e080006d06903080060800c9500137480c8131474000c5adb94004c3be0a40036080003b136c98c1100802f7508d00880540806b9500d49083e236e13c00260800a63243c4080400800a31347ac080ba0840f2d00003c80141ac05c001e021e08001e0cf4cc00520a6e18001a15ab7c002417414c004208005b3ca2f888034083cfa300006080c008002a501b360800e080a897000c3480160800115115788803c08007d313f560804e01cac4005607367801f80801d5d009338819208256400163abac8005a08004550a75ec804e0800287026fe88030,
  0xc53d630000048022dc37e800200808a4900da98814e0802c410012b483d208a4b8d000018801a081b2530002fc808e2195580086080024b0612f4800624d7e000300c0b00005e060f0c01381febac0342080a3e70001b0800c01ccc8000e69974c002e08ebc00002080a76f000374800c1bde34005a422fb000040802c9300e1d880320273740022177cc00008cac1f0003608532a3000124800a0801e170008d080087c30a000960801c2700172c80660fe2a8003608158b1000d64800c081fb3d0016e4805e080015d014178819a0800dc7169ad482e01e120c00aa03bba000580800cf1021a50800e2e84cc005841ad5c00500802e5b0289c4819008129b500099c807a0800481005a1080960310e400780681bc006c01b97c01d8025f8c001e03f090002a0802c2f000d2c8038080232f01c2dc801c02ebb400e0,
  0x2ec2c0260082945900022481420803d8505671881820531ec0352080045d03c4b0801408013d90165f880d608004250067ec802608185b70005908058080008906db00804ad5d3ac0004085788300009c8036081449d000468800201ac5400424b901000180223400006c1b254000a08006b9003660805a0800e87001d4c804e0800ae50050d0800e2de1c40006113bd8001e080128f167474800a87fb280056735cc400280801c9912749480f0419e4400320800049080009509065903ee28f5b400140801f670008848052056b5000380800c07026f0080220800f0d067cbc80145a1dcc042608020ab00d7a880460ef73c0032027ed8002202657400cc0801feb005d9c809c0800dcd0ce484801a08004cf0180d08010045ab0008c021c28004608016e107c7048014269b84003c086449f000244801207911800282e7bf8004801df88000e,
  0x24fa9c002a0800fd1141ce8801e0e7a54000c04b1ac0016080139f00865880808aad4800be080c3d1000444818e08002a1112330827a080a8c100365483d4503924005e01e8b80024202410004a080032b040684805401c274005a3d34e0008e79bd2c000e95952800163c477c002002d14c0010080c8e7006c3c806e4d09c00042230224003c4e71d4001c0805a4d0090cc8006027000003c412c08003602607c00029c34880030080368f05dcf8809c0802c9f0ad080832e3cf804002a082890000e0dd36c000a98eda000140ec1c80036080314b00c46c80580422ac013808043a9020d6c80ce036bb0002a2978cc002808003cb017ebc801e0801c8d1a40f080201181b000426623b4002ac81a18000c080275f0018408016236c7c008c082b9bd00009480a0,
  0x8009eb2635188058092e0801080804b25001818812e0248cc004ed81a50003a8941bc00360887e6b00015081340d472803900800cb30a9b98807e0800359080037701bf95003a080093508785880720800c77008f948062adfe30009a0801f9d000b648074084ad6d0000dc802a548720004c0245e800500801a2f0118d8800409a2600056080ee09001f4c80960805c0900a838800a0804aef02a9b4808408004b100b5a480f008001a3b6252482120800bb7052be8801608010a5002ab48012080050302b45880660817d49000114802a09d488017a0801d7d001aac80c608000b50173b881b6081f4c9000e34812c130794000e08007b5007318810e0802fa5009fa48066082c75b000bb0805402df58005a05b37c000c02489c00482766640010048c6c002c56bf7c00664a4238005874e5a800420800ddb00ddc480183b2b0c00500802875000cd4800a8a0150001a,
  0x801565000fb4800c091bd2900002482062dffa0011808001af0c0b70821e185ec40052080003dbb695080240cfdc800440800137080018d024c410016080020b00ecf480268b0ec8006a080082703b9dc8164be80d4017e03045000202991500004087e82f0000488050396848001e0801fe701d44c801825a90c001e080031d5bf0a080524b5d240008084e23f0002248006089a20001e0c6974000a08d33cf0000308048080acf700078080a8022c50003819444001fe0801183002d9480fa08003c70515d081b2a727bc01b03fef6c0076031da0001408007db3a74988064080011b00ce10800c080040f0353b88030b36478000e080c6a9000e44809c080062f0335b4811e080013d03a518805a21660c001823dfe40050080072700af0c8064035a24002002d334000c080122931e86c80100800fd302894480ba083a300012861e340062,
  0x382ac017a26447002e80801915007100827406ed480104080020905b270803039679000340803bc3000438804e082c3450000cc803608000c7622d40800603c3e4009008000e504131c80140800fb300106c801610000073f4ec08036080236b02d534800208113dd0043d0808204ac7c00443db11c00ba1556f000a002f73002fc37a54801e6cfdb4c0004084974500045c802a06c93000b637bc0400e408021dd02687c805e712e00007408031ed04be388022082a10900051c80600800e9b0136148044080024b008ce480463ed900000c0227b80008cb56b8013208002f5007a5c80640c201c005a3cc58800680800709010c58800408b9233000060801209ca2c00180ca32c000808058ab0004b480601ed39c003608043c702d8b08064080049317f26880b4080024b5477a08006080c77f00633c802c0805723004d9c800a14d0180012,
  0x800125080016f066cdd05d4080033d04e08480483721bc0020080815f000e84800408043f100c90c80c8080dd3500055c807205a01001180805a3b001620802a9a49c40018080244d105294805608099cb000a10805e082f3bd000084801808168c1000c54804408071830114f4801c080323500053480140802e1f00102480100b67cc005608000652ac470803c080002b05b79880180803f8b00f45880282377f80116225c1c007808bb34061e02ae800060098240022e7555dc002eb1bda8001e3354e4000208001af074338800a6e45c4001e08003c715bb9880500800745025cd8803001f7a8002e080460100f84c8012029238003008001a50190c8806e0801849000bcc808e6f6ea0004e08003d101a8ec80b60803b11006e088064080a5dd000cf0809c0801231003168801e15c4a40042027b5800260803e29026fb48006021280004808236f300073080120806c8f0003148084,
  0x142804000a08001370800191013441001402048800300800c5f049e68800a5a9f6c001e080602f000d3880240804eb3002be0805608092d70002b48030332bcc00a2698e70001008017e9005550806c1c52b80086546fbc001c08038a70051548008034d54000405d27c002a22f608009667c734002c090a7c00220412e0013e2c6eec00860803d3f005e588058080d469004cc8811451d500009208053fb00057481b4080019101f0a480480b2a1c0026380b5800b4080035b07b2f082a678a1140052501cc0007a0803c650016dc80ba770cc8004c0800049080044504a941005608010af04e50c80040848a9d00008480786a835400784cb4d4001497577c00240800029301664804e08007130731208016083279d00029480306eaabc009c8a6d2c00a80800eef01cdac801208001bb294d9880020808ce900e744800a0800d2104b0308146,
  0x802ec1001fb0803208007730027048088080016708001a50839c50054080007f026514802408033c1009d2c80a4036d3400120826ff9000460801811c950004c080059f040128804a080319900127481000800cbb0329c485463f4a580356b243cc001005bd4c001484434c003041e4e4000a09c7b000560800b6f4413ec8030093453700002c806c2282ec00120853965000158802a03ac3c00346ff3fc001aace1b8002e084f16f0000cc801a080033510c68880160810097000324803c082536d00098480200829203000b3c804cc2022c002a0800599002838806c06e0a00008026950003c08602db000058811208e60e700002483800ca6f4055214b310000408345770002288036080af270001ec8050096cd6500001c800c0811b4001c08005b32a3aec802008099ad0009c4800a1e4f3800085d6ff80006028f2400943db30c00062f1618001a,
  0x802b130067b0803ecf6b2400280381e4012e02567801de08003fb06a55485306df2340046081dfed000120801a027e8c00040801025215c1c807e274cf80038082d70100057880308180c8001809bbe80028080006b755538800201f444004011016c0084419754004805a0fc004481ebc400343d1e44005a080ec29000be8805c0802ff5000f20802e0801db30010a4804a13cd30000a0809f5300060c801808001194ba344802a0871e8100007880980810279000d78800a088d0350000cc800c0246fc024e0801b230057a0849c67618802300802a5f0b8ac8801e1e20ec0024082c6c50009c4801c81c63c002a08013812d73c8808c0800b5100f460800a0823ea3001284801e1c7910001802496000360c6c9c008c08018852685ac800696c290003008017d500f4d080340800f4f01585880365b482c000e0213800028,
  0xd4b50400f60800ce3005ab880a608000ef080015b208f15007208193bd0003a884e80800c6d00822881ec06601000884b0f60000c05c5080050dd6e18000a08020c306246c8012023a90003e049124000c038744005a035ed8000a087489d000024801a080fee90007a080649e6c88009008000675af1088048080094d095d1880365a36b4000c08054d10025bc800c1472dc01280ab15400845478c4009a08011390f5e80824802a410019e2f5e7403b409f6dc00523a87c8001e4221b4002a0800f175d3048800eb57744000a3444a8007808000c10141a8807208001af1ab974803007e93c001443547c003c08238fd001324800c0801645004e64803a070ff8006243973c001008000df8b583480180a4337f00000c802c047e84004608005f30e3790801201a16c005030668c00b208884d1000048803c,
  0x8001a3012af48004081b42500042c80200800dfd00c5a48058083c4c300066c80b60800ffb001b8880d8a42c480004080e4c700015080360f97d400480803f4103da04803e08022ed008948804cb9a660002a0800529013524801e08050fb000690801208007ed36d9ec8078c17694003806577c0010080006b05222480440807f61008254812c2b33f400700f0924001404397c00460802c410124f88030080793f00760880242492700078dd4de000080807ced002590880259d84c005a08d1680050032498001233e97400640808b13000ce4801e080018d00fff0801e080061700be14800e02a548002e081551b00021c807a0800bdd00d838802808028c100b718806608000830e963480600800b3f675444805c082552f000764806a062940000209b53c00369d6330001e0801345002614803027ffd4002e529398001a2f60ec000408003730c95c48014,
  0x5b959000120800053060b94803c081bda30001a4801e1dca18002002c2d80052080d5b50061a4802c080329f05b08480de08001a5080038b00a281001636a0d40014042404001608080f500db008024080055101d2688054160890004a080021d00ea44804c08019810d9cbc801a080006108001f71e7f31007c0616f8001e080302300bd54807e08001518ef0808054080108700eb98851c0849861000360812c72f9d8004401c840001c0815515000558804a086c5f5000134809c42a3ac002e0801d090b71e0803601b234000220d37000a82c79200028339930002c196808004e08510df00008c80360818d73001a308054088f2c100005880061c09dc0042080188f001b5880180806f2f004618801026dc48000e0805c0b0099c480fa0803a87005b0880860800dcd04bfbc80061ba9c0005805d450008a051fcc000e097711900002080c60813987000de484fe566a5800c6,
  0x800e270a833080540b26980042080035900474c80480800101012c3c80de0800ec3068b08808c154f60000cbb2d18009a08026dd0c3624802a0425400012268b0c001812222c002616a8a0000c08072cd008c0880c456bc8000021ff43c00180fc1c401980803b030041fc80d8080f4750008e482aa138af8013e070764000e080037105d880803408003c702c5988036081c35b000144803e080215f0216b0803a097fec024e54dae00022c3bfac00480ba26400140a50d400461fd328001a03049401f643969800081100a8001609aa45700000c800c08078590009fc803c0831cf3000114804a3a03780004080259301bf9080aa1ee66c0042084cce500006881ce4ebe8401440823845000e8c845015be94003608018b90d0a68805813c068001e080033b16c8e480360800b110018f0800602196c002a,
  0xb0bbbc01480800cb321f1a484340c62bc000a083a60f0001508002cade4c000c24cfa4000c08091bd00396480829124c800c8081d66b0009b880181b1a78005224651c0014080009729cf8480400800a8b6f3e4c820c418a2c00600800e8f01a10480b8028ac4003e0803a2b0005c8807c08001190d63b0801ec6c8040036080a29b00b238805606c4f400060801b7f0381d080d0139fb00048035160001e09e64c003208017091cfc0080fa0803ba70016bc8090086435500009c837e0801e2500a950811c08026c9018aa88030066878005a0b76c4003c0800ce3005ce480220803b5f0166c8804a036e44007c08001070589d4806221c848015408128e3000870801407ded800460516e4003008008e909edb48050080decd0008248028080010d131c64800216b68800840800419010ee08070bb7d0000bc080293f003308800a0817cdb0015848042,
  0x8049e700121880800800cb3434ba88012080105112d8048016080091d0900d88014080142f02b700801c08043c7005d7881920666fc01b00800b6f016a64809e04b1b800dc0800e8f02ab70800e080f58d000544802808005ab011bec82241161bc01de080006d0800119033ae100ea0801f7b002cdc80c6080007f0b0580801e6f423c00740802a89000bbc80360806a91000df080162a4ac400247d69dc003203419800120801c09045134800c0808edb002d64801208009f7002458802a0803e5700887c80700a1547f00000c80d40801df90028ac807cbe515c003608003d70064f885ca08d27c0038213bbc002a08002b308002dd013161000c080044902e8f8804e4922d40024080419304ddac80060800e21007bc88022080119b065c048014080e0050004ac802208002bd052bd8806c08009f516e810802008052bb00dd5080660800ec311dae48042080341b003200805e0815a4b0005ac80360801e170103c8807e08011d700894c80140800e7d00496c803c,
  0xd650b40024608c64000c05760c002c08005ad10715c801c09b2ca500000c8006565c80003608999b900002480620283700034080777100448880200800175343d0880220801b25000e7c800e08001e7010408801e5896dc00783db53c002e0828aab0000c08036080676f0221ac802a080042506e400807208050ef00c2dc8032020b58008244328c003c16e654000208000d3080010d2b1c69010808001b120c6f880b802eae8001a1cd594004eabf6b801f62f93dc012209edc8b00000881e0ad693803d80800445018de880960820fa50000a480220804faf00d60880960800049080006519482d0006080023b04f4a0800c01fd88000c08001c172e1308006113cdc007a0803f590009b08018080413f0121408006080015d01b47c802a03f6a00030200a80007008001010257a080660806cf500530480600818f4900021c806e10ec0800ac08009ef0f7e60805a150c6c005a,
  0x8690d000066de144000e0803ec3030488804001a5080024da21a000063777fc00121436d0001e15054c002a0800c414abc20801e09902400060802aeb0053e8804e08069b300a70480141af87c001608000651be0b88054080179b008880807e0802f81001be48068080197900656c8204082d840450080a98500046c80ea080e22b003aa8802228b2640024b98d1c000c08001c10a817480d2d60290003008053f3019dd080600801e07084cf0803c6f9d0800320800a97001f0c80222e965000560800b11001c94800a0808021008c1080780801697006600800808002bd0514308016329994000608022f7132e28806e080345700a334801c02840400cc080005308000df11364d002a080a4c300028880262f1cd4002e08053990332d08020040f1001302d12f00056052f940040080264b018e7c8050081b59300022c805808bc0e9000024813440ef340688,
  0x3d2a8c001e03d6c80056245a1c0030081378d000274806602e3a00058d0d970009e22be7400c60802a6b09afb8804c0996f000b0117bf0017205993400e008bf35900005c833a0800419b0f65880c6080116916431c811c0bc4df900000480460800305006828801e080229100375c8012146ce8014c155bf0009c08053950003b8805a9e333c0082082a145000060808c0832e69000388800a0800779064a04805c01ad4c003a3155b801220809c5f0040fc81380375dc005e050868000e0e1644000497fb240012096ff0003001bed000360801b550011ac800806ac340046a9e318001e058674006c3b0eec00b00800989007244813e3e879802d0080340100054882d0a6cce8002408017f31523f080045b3188000c0800595235c5080120db864001a08031ff00236880700fc19800e4,
  0x810fd900038c80ba06b1c80012080118d0a135480600803dc9001d5c801e08021c70253888022081719500257480f6935928040a1c0fcc014808001330157d4803c080276d024cfc801808d69c002408059890005dc8200080560b010f6c81b660b698001265734c00060c7508003c080044300b710801c08bf83f000018801e0812f49003fe4807e080161300324080180808ca70045908026080015103a0fc80160808d91007ed88026080010108001c9157bed00460b61c000480801b59013950802a08011ef081c2480243e8bcc0002031c10006458e4c8015608efe5d00002480320a72a8029808017e900961881d6080010f01981480a60801cf3001050847a0800029159564801ec8e1a0001401f6580046027b64001448afe4000a128310005a08000a710287c80540805723001a1c802c08003f10a30b4800624d6d0000ad6fb24001a08039af01ed4880120812f830003c48028,
  0x800335004650807808000d30618008012813b64002008007eb3dc3cc806c0800c6101458481425a2940031e38d42c03ea080026b087a5080680802c2304f3a0800608003f11cd054804e080724301de88808487f37000d208041b7004894803a08391bd0000d88024186450000e080202d0050bc802408007e107b6d48028c6821400560801aff03985080041a12e8005008006f11223c880280829e9f0002e8800e0b96f0b000004805e654720008a150144000208000e30f7178815c08014d5003d9081660800a7b00b2a480a208010f3032dc081f40b268801c20801bd9006a7c829e22477800b60800dc77b4eec803a095da800481733b801680805efd0131b8803e08074e7004bbc8040100065b00e70c801405db8c003608018d900ad7880060801139002234803430adf4013403143c001608001390236408086080059505b7a480220800c0b008e50805a080dc61000b64801e0800029358c808032,
  0x800359033f248018d284cc00240803aeb00abe4802421cdbc00300caefc008a08006f7098238802c3bf2100076025adc002a08003290800373005a31005a04c4ac000e080e611002f208004080139f0277c8805a0801723000bc4804403058400e408118b500016c80220435f00024771f48001e0aafe3900000c801e03e9d000184837e0000c3bcf88007e080195b0138e480140801aad20d85c80b20800065237000803c081a2eb000198804208110e100246c809699358801c209521400ae08028d507423880cc08137fb0011a080929be1a400be080001f080002b5c0341005c047e7801020254e401b008010c902fd64801c99594c000e5df650008408007f708664880100800de700ead8800808000b3200de8800c0800257494300800a024a2c002005a6dc01360814d0b00084080320372d4002a63d1180028100000b80ecf880180800b9b04c938800c,
  0x9563170000148052969a9800200759e800040803d1b0034e080540c0b2800143fd1f0011e02a4740018080102b00624c858408002c50073048046089d0e50000308008080018d01970080162461bc003201d8700012bd604c00420a66e8003c08035170143b08064080473502167880021b191c005408191e1000284800a08008235da1b8801e0802773006aec803214fdf8001c80e6b0010a08070c300202c802208630170001388012068de4006c3901bc000201ca48005824991800b608328c10001f4800a08010730044e8805a080128f03d4dc80180823809000084804207bc0000de98d45c0012080059f427f20806e08024df0264448118d30cd400083c629c003c02beec005a23e9880432464cbc024c15d72c0180189e9c0006080048b0d4710801c081f93d0003d88050080035b5d9de8801805265800a6,
  0x33ab5400260802c9f064048800c0a1ed001540332580090323ad800240800d01085a408006081b20f00021c802608008410052e8800c72a3d000220801db3000ffc80060806785007080801e08008298893d4805a0aa19000d2080049335ffac804e08004cd04a31080061182b4007e027768000e1999e400ae08011c500ad30801014661000d2080565f01ef6c805a01e1c8016425d5f001ea0376a401b242264802e217ae3c00465d751800240801b7f006e40800e01eafc000a0800301008eb08020080266900a0908060245b30004808016190e4d00802a08008e1383624804c0800fb3004ca4805a0800e3b001c2080203469a001b009194000104835a0000c08003cbbc7eb8802a08003a972435c800e0800d69002f78800c050500007001ae2000a80801f7b01ac7081880800c896d12c080e2080004f05ecec803601b6300062,
  0x800b154e21648036529ee8046801f74801b09303e8011a1de60c014a02845000240773a8004087c4f8001e08235130006b48018081181b0000e4803c0800e09001dac8036043cc8001a0ec9fc01c6d76b680002046d14001c0647ac003820e13c000650aac0002e0375b40048bc013c001e080067f0028388012080120d4873bc80120845efb0003f0800208024170020bc800a36bc58008608b7fdf000034809408001fd08003f5006fe5000219eb80004013b90000180801b370a56f0824c08016c30dea0885b4090f77d000050803a080238f01a55c80fc02f18400200415c400160811c9b003348800e08025f90052dc80060800b93049ff08010080044900a230800c03e47800600494b800602fbc3800c808003d70497d880880801ad7002d788032080024b5713f48012080128f003910803c155128005208009eb010a7c8090,
  0x16d89000cc9b3bb8002e0b6f0400a808008f502febc80960365a000560801499004504825e1ee8e800940f1f50002425e288003637d5140032084d58000c080024b3556a080e408016250247d8825612a85400f20800e7d00aa68800a080c3bf00072c800831ecdc003a0252f0009078cab0000608264970003cc800c08203450001a48126080071315a02081e60654b400020813a57000470804608000a35581d4806229e000004e36c5bc0060080307907d65c81660e569800ec0536000034154ed800180932b57000018803201a78c003a0800df37679d080200807ef1007730800a0b51c4001e0800053080006b07380100420800097409fd4800208002d70edc28800c0801cb7002020803c997dd8005408012b3014e40808828f530000e0241ac00060804325004fb8803c0800955129d10803c08030c7000c98802e0804d33000b7c8044,
  0x800e570dad74800608e6921000010809c01b2c8000608069c10013c4801c0800bcf07f7ac80147536c4002802a924003208000e5041738802e061a34024e02ee80001c5d2b38000c08001c930e550804408001013d0cd8803a080042d2fee3c801e01ab08002c05c720002890bf10003808000bf0154a080900806d7f005540801808007e108b690809a03b07c007e1e6960001808004095be1b0800808523e70000a0803008058ab00e2c081120800bc30bfa9c80ec08e4840084aeee9401ec4c4fd401d40800a1302dab4803a084f66300004880ae50439c001224a6f8002c0802fb3019090805aab7e2c00be181a40006808091ed0016f0800403cd38001208050770006cc802a080015d083df08024173ef8005a5cd4140014097d5c001e08206470008f0803613cde400060abd519000008822c08023e3004a4080620800ed100362c8156,
  0x8dc24044a0800047080006d0d0201037208008290199a4803054987c00141c30f4003608001e701415880300800ab53f5218807808003d714100880120801aab00305c802a577ae0006c9b2328007608003df07f2fc805a082ba690008b8802408013bb082fe08030080259705b1408020076d0001320a6f7c0018126be4000437a0f4000208010a3338920801c0319c8002a04d1fc003208002770bdf1080dc08486d700043880140a11d00124327fd802540804f8501ba60812601e31402c830297c01280801c2d01d95c802808056ad001464802008006c59fd72c80ba08010850064d0804808003550e16e08070080008b080024b0d4701001a24fdfc000a09b9f47000018800c080694f0140a08098080402100ba7080240804db3000f688004080018570e2a080d2255bdc00aa087814b00014881360800fd3002424812008032f3003a5c815234395800ca08000894896e482ac080041b68214c8008,
  0xc5984006a9f17d000260800e7d2b2e3c80f608002ef8ed8a881d204365c001e01d628005c080017b080093500ac61006408000d308001c10952f90066084e90700008480f67d8f2001d41e1db80006082b97f0003b4800e08000bf080025f013cd1000605d17c00420d91c00012a05c4c00281e1fd4000c6db294003604a02800e40812c95001200820acfbc4c004a2230b800340801ebb0d5ed0803e25b77c000608024f50f2578802408009e30066a0824031d12002803011a0004a08053450068e480040944f7700000c80480fc42c0054024abc00140807a930154c4800602c308000c080015d092d80806c026d680126075afc0036081e83f00187080be01f5fc001e0800c8300f2b880321275c400100a45a9700000c8036080055100d3f880500a10d8002a080102b0d25b480482f29e4000c05e3dc004008059750142a480cc,
  0x7e47c0088157164000e01dcf8007617370c008c08058d500100480ee0aadd80336065cac0054026d6c000608003550750a8800c080013d03a65080566ad98c00fa084cbf5000390801a0801999001f9c801e01a6000018021dd000785419a00018080010fb3a530808eb2ba2c01ac08036610056b4800c1c2e6c005a06c530005e86fe8c014008013df15868480f60800ed10135b880b20801e3d0bf27480120800005601bc08008361df0008408080bd000b18802ad83e6c01de03f4f80012080ac3900306c8020324b1400ac080029308003b301623d017c5fe1cc019008015250015fc802608451610003e880162cc9c4004204cfc800720a0c44f00000c802028b95c002e096e8800200800de50a532880c4322980002a05abf40068541024027c20b3f4007608018df01e9788006080457d001f5c8014,
  0xba7bb800fa07a6c400c00812e05001be480963a4c88003e0800eef002444805208014b1039f48801a08002231c163c803007355c008808000b308000df06ff3d000e849e3803300846891000058816e0801231016fe480ac04db14001e0809b80060089ff890000188078022848003e080133733c1c480dc080094d007c74809e0462c8004c4d3130007404b6b800181f7e4800540eb850003c0800be10ae2c8811e041844012808001a507545480822b540800689a458802a60e739400160800869001d4080680806a3d00c230801608001b74acacc80e401d8d400026dc298005808007b506d9688108056b9800f61d589c003c080010f08004d502b26d009837420400f4080281b000ffc804408240cd0003a4802a080016f080028700bc6100f40803373000a6882b84dd3d8000e06040400340800cfb0c92ac8002082e8af000080807809fd4df000010801e,
  0x8a654d000018839629cbd4001408c944900004c805292cee000061f631400500800dcd006784807008c484001408047fb019c248058b0d81c00540802029001494806077dfe4001207a07000a2134a0c000233564800520802c1709cbac8014102934005a0800a4900a418804008026050017b881fa0806b5f0003f4808a080044300a9a080f608006df18c5fc81c283bd9000700800a970aff5080260800593007f6480160800a390afed8801408000890800823025851004864c7e001a415476800163b8f8c007e1da150007808089db003480800c08001fd054af8800608003f10049bc8024080009702cf1c803c080341900b39481ac08018ad01626481ae0802b970019f8824608005cf005b8c804a0800515185078800c103d300040029af0005a01eabc00180801241005b74800e080644f0056b0801c08015c100967880aa0804c8d001acc808a09eab000a00311d0017c,
  0x82ec31000380809a544dc40006287040000e0803c970038b48004128d0c002006860c003620d1d0019008001392bd0d081bec124cc00060923d1b000028800430d440001a092412300001480840801b05001f94810c15677400201c0d240226080052708fe20830201fdcc000c346d6c000603c3e80084134fb00076080092f1f872c804e161358000604c76400380800c0b08a55c800a0813d150007f8801e080059300e75480120800313056da880243137700008059960005a08ab0c001c0802e25001fa4807808021e9037a64805c0800c9d14c18c80b203e9b8015e08002590722cc801e0800833324d30800c0713380048080156711b8f8802808017bf001d5880060800277017f3480120395280090040878006292d0ec000a080063d40eb1080440a2881b000008801608008415182a4804451ae040264099c14009a,
  0x801b250678dc80069bb65800040800e35003150802c0898e0d0000e88022080403101f044801e13402800200219880004088d463000030800c01c72800541000017370b30801ea1b41c0036080207d006c188054080011508002a10465c1023a08000df1af574802008009c700fc74804232a6680022114fb40032042aa00090080118306df40855008040df002160800e0802069033e84803001b5e4008e080026b02548880620dc15400664630a8000c4712200012051134008a08e148006408008295ff460801807d1300032080025121129480400809f770092c4800c080015d02bb2480320800d81012c508018041720004c4d8fc80048a7296800967439dc004e080040f004dd080020479cc016608001d31ca8e0802608f3daf00005c836a4b66c0006c080464302d7088012080024119c3bc8174080016703e36480f008027170023dc803e0834ed300040080c0,
  0x7142b4000685780000d20803865000694805a08021e9008b2880482a0c8800400803e1d0013088080081a3090000f880240bc690002e0809fdf000444803008001f700876c807e7db18800420810237002a84802602345800d810ed78000a08024f7009fcc80ae08049df00e6e88120023118005008003f121ab8882ce42759c0146080085d412a2083e80801fa5063bd0801e08002ef065a6c803c08003d700da1c802c0800d1300336480782ac9bc000606269800221c551c00ae0800bf500337880240cc1e0002c0803b59039188802408d77b900004080240801229001bc880460801b3b024714801a0800c77002ff88030082392d00009880160896cf700003c800808033cb004d848078d06354000a09eb9800fc0382200012024084000c0813895000384828a080cf00078877b2005320800821273774821209335f1000028802a033b54002a12d6100096,
  0x8006fb07e4a080040803eef004248800e080a7650067cc801e080028d1199c0800408006f100ac688060080013d00feb8836cc5aba0026abbcf2c000c0800a3102811c80da08001b7208e80806008005d1005e40802211f22c00c8080191501348c804808007c300e50c80d6c8b410003e0352b4001208001e70a11708066030afc00a20800065080009d034f0100120800e7d00a6f4801608020270275d0804408c80cf000028800a08029d7016e54800808004b11848c480040801ec500e7248042080010108005e7026ad900560800a2100284c806a0801a870f38b880e00805e9f0054588546080206501790c8130080264b01b6cc802a080009501984880b40802089065e5080120800b6505646c80540805b2500d83c8002313340002e0802333100f2c804e0800aab01ecd8807a08000e9500a14803405b0740024080014b01d19c802a102cf0001246b774002408070e501aeec804408025810f3bb480c401cecc001402af8c00420c64b8004e,
  0x5afec4003008b6f8d00006c801e0800a9f00a15880060df3bc00ae080064d01e480802a0800fbb01020c800c080977f003eac800683f89800c00801159030228810e03249c000808001991889848082080ac61000378800204ca54006c1123040060388e14003a0803ad5003be8809604f0bc02fa834108002c124ab000780b1e60002a080123700b504805808001fd05160c8018080055d002d9c83d259b1b8000288ab3400120800265097d608048303910001208001c905c65c801e080285b021250801208006791fa33c802808026ef014e5c8002080006b352d4880cc080033700d6a0801e02c39c01d2080101f004b0080c008001e702b68080c808383530000b0801e08001c11b67f48010808a1c001424aa440016080007f137f40802615aa7400cc2cb3f40048024b84004608011d703ef4081080800517002cd080f605cc94006220b2800030,
  0x325f000360802e3f01022c80044a75c4000c272ff40002080568d00c860802a08001f302c69c802e08003f100393080187509c0003601d1fc007e049ed8001e5547240038080094d0041148036b76940002808029d501bdb080140e4e48003a01c19400060800071100548801808001610b7cd88008080008906cc2880280801d990018d880d408004cf012d7081c03d99b002a610832401461a6df800824e2d54010e08758630000d880ea08885400ea1361d0002ad32dd400260800e87550f30800a01fd7c0008080004f13ffc48004080026b45f21c800e29cb4800ca01bd8c005c8118a40106031710005608002a102509480360825c630010e8805401c4b000a208003b30171ec8390089e24012402d27c005419227c008c023bac0204080467f00455c809c0805dd700b98c805a08000df1c36308046,
  0x21ef400305f5524001ad8119000906f74b0001c08024670032288030081b0770004f8806608000713581948068085571d0000748108081068d003c048022046698005a0804393000504801e0801d4b0042a8802608086d10010f480041e441c003811ea5400ca0f5a6001140800bb90407588344080031302957080120d8604001c0800095069dd48066d245a80150080006b08000f123e7290150080296f000a68802c0800e59000fb0805a080059502438c81320ccc28001202a34c001c7d3dcc005a030408003c0804e050069f0800c0811bc70001f880f2028f3400280378b40080043eac010208028490044c080040800c6d012e88800e092cac100001c80040800d4f0408cc806211b93003be34a2d4001e063078000e041164058e455260001259c07400120800c3121efa88022080034708008ef00465d004208002d7bc34f0801808004c72d28208038,
  0x81cd9b00025c8006027b18004603bb5c005404224c0024080188506a65c80e008002b35139f480360801349006710801c0806efb004f38808c43f4e0001c03dde8007e238a7c005a08080150002288114229e3004c20800a6309468c820a080478700304880080801faf001648800608475570001fc800608005a78e56708048b93a400024d8752800840840c21000050807008005cb0059d0801e65dc84009e0750580030bed1580010537cd800260ec72c002a1139c800760800cc7001704807a0802b3100083880461435bc00080800493026e0c81ba080015d1a9298804e09d4dc000680a36000540800e1d004b488032080031303aa3c8064080580300d2fc80563ea6a00442026d2401640b3084011e080014b1937288098089278002403482000960800c250be6dc80180299d40006080230900546880480202d80022,
  0x8001370488d8808809b2680038c23f680030082afaf00008880604eaf1800fa08017d503060c803c0801e2f0222b4834e080014b080015b03b67104d408005cf612498800206af840010080fe4d001c2c8002080719501e460800a08063050192e480c208ea0a30000388006027d6c00040d15bc00120800dff2dad10806c080035f00bfb88008084d01d000088801608014a1029b448014083d47b00058c801892c4d40010082be6d000474802c01efd400d00800dfd0856a4801e7728f000080800fd1003980804e49f47400060809f370022a8800608098090109b4800c080277f0182448066412bc8009027a73801140801b7f035060810008002ab080058f010fe103e6080035900ef6c82b80a291c011e08002cf6bb36880120e5884001408001cd009dc4803608021d7071990801e0630a4000608005db15cc68801043fcf80030083b6800480800b6f066fd88092080a7d700328c800408086870003b480a4,
  0x2afe500262a8bf1c001201a0b800120803941018e94805c0818d8b00017c8064080009d0ae9fc8014dc6acc001cd81b2400360d5078006c08000b503d8608066173c1c038a0802db3000fc0803e080296f0005b480040804a89017dfc80080800761014264804e081d7cb000370801e08000a3080021d06a0f5003a080004308e0e081040806731000248802408074fb00d6308010063330000e080050b006b9c802e080092340ec7880140800ceb0079908078b15da00004488b38001208f064002680a18800520ad24400200474a4021c0870aa70001ac830a081d71f00178880a8038298025a50627c00b208000a7250ad0803609f49bd00000c808a9a815000080800347029cc0800c0a1e1800340800cb951da408056043d8c012c08002bd0069dc800a080076139c588806292e4e4000a06bf7000380d466000580822ced000090804e08006d9371d24803e,
  0x804ccd00b560804211ae0c002a140cf8003c03ba10001e0b8c0400760d61e8004808003fbb925a88044080919900c130803c0800989002858802e08005931c506c80a40805b87020e24803c02fd0400180803af3008644801c080f937000384801e0803cd105cf5880680829bff0003288058041bf800b61b04fc0006080024b0082a0805e0803c4f001fec801a0802add05f4b0808a023d1400a29e28e800820800aab19ca9480b626d218008208010e70803c482b408031c70005d4812a0ec7d8006208d91401ea079950001e08001014665cc8008080a9a300711480180bff84002a0800bb70fbb40801806f7f00010080413b0018f0808c08e9d37000038801e08008dd5398f4805e04cb60000c0800049159ca8806808007510066b8807e080068500df0c808a08001cd2ce948801008004812f56c880420813fbd00288c80aa698110008a08006d900cf6481808db6a40186,
  0x891770003608039ef00880c802e080102100dfc88018080dd89000138803c05efe00438080085f91f5308002344fa4001808060e9013cdc802e080157d01d2e080682e963000460800137026c348024025b84005008000b508cb7c802a287f38002a080baaf0009f4805808002a501374c815c080001f7f0b0c808c84c86c002a08a1e79000020802a08019c71a85f4800a03fa68001a080ddbf0003ac804e037828007817a238011e1f2b1c001a086d4150001b8809408013f91051208048080026b0116708014081c4930002f882d42b65000194080044905508880ae080215b05c63c802a0217e800760dbabc001e080149911d3008098049c30001c080003b080012506be0900f2208d2c025c1310ac002a0262c8001804cb48003c020a00000e080178d0057ec802a9ef57000640802bf9044e08804e0800e950026f4814a08002690a9f0881f85ca16802e4,
  0x469bec00469f04f800260804db301777c80280800a6782fbb4803008000710800133026e4500080808e7500cfc4805208000c1080014b03af9900720800acf0015b48086027aa8019c08001b1237300833e33953c004008004cf0052a4804262b380009e29dc8c0162080796900038081b62ef0540022277fb0005a025f7400360800529008730803e02ec0c005a9b48800142080052f077db4800603201000320ff5fc003c0812fe5000434800428ae2c001a080136905e028800c0800599015a40801c0802849024eb881220801421005c5c804841a94c0154080e7f100012c817409610cb00002481280800be100262c80060802029001b88806a085b4cb0001a48036080ab07005fb88030080062b067c688294080078d00900081640804855021e78800601b8ec00280ede64001a2bce38001c08008ef05883081b02ba9d0003e0800b9900211c804808969e50000d48042080ae05004d808018,
  0xcba6190000048018080469d0071b4802a080082914f0f08066083057d00005c800c01f0e400060afdc0005402aba8005e0e67b40038116b0c0468080bdeb00af04807e0801afb0021a0801e080259d00077c801e080824300042880340e574000180800301009210808c067d380076080024b123f248012ce1918004814b0380002080259300212c801c0802fe7000d8c800c0806c2900489c80a86c7bb4000c080037102559c803208078e5002758804208058c701483480343aa3c400480c462c01f408020ef0fd474815a080497302616080c6b9031c00020807d3b000af0802806e640005c080c51d000338806a08016130b024482ca08007270167a080560801241017644813008004a9047f348008080aa81001edc8012355c60008e611bec000208028db04a440816082470000260803a5100379480827f1c70004408000950800185377a5900720a42e400540e159c009c,
  0x81967500014480420825e5f000540800e08032f908e9ac800608007793c67b8800a080f265004134803808007db0b4e2480360801da70103a8810803f298009ab442b401020804d0f0005a0807a6c70240210068d9402640801a510018ac81b0080c37100056c8028080094f03d08c800e4a9a88002e2171dc0014102d8400402cac84005c080012505b16c80120a3ad8001008005f30a80d880120800b470287c4809ca439640078080ca7f0001ec80240561cc001e08018eb005f88802c080102100287080340800e9500e8f8803c154230002a0807159012c248164032b84003408012470050dc801208abd9900004880420bc0dc015c08005fb23e37482040801f97010e8480a2082c1110007808090764ca00038042950002808029e3001c20812c08000e34cace8823a0c4fa400e608006530053988012081af6500081480240801fe1005954804e080d0e7005300801005b6200056,
  0x80042d397bcc8044080139f017c8c800408001c10800209010045007208055e70008b880b608cf86500001481cc080003b0afdac804408011a735969c82c80800a990061bc805c0dab34002a01a0000010080015d00cc60804e0800b5703297c8006089cccd0000d880540804e19006b1080c8b825000010089e353000060804a15658c000c08006d301ff5480181f1464006a19cad000320800e8700ac94802220a1080006024e640012080013d3ba8e880b416a9d0000e08008db02131c801e0317a8002e08023a7003bac801e08001c10228008032022874000a0800b933525a8800e01b60400240949dc0072180000d30614082f80871be500009082420800427ac885c8028080013d9f66cc80543bd624009e0802eeb001d6881cc08048a102220080b4100ff800620803c850170d48004080023b060954806e02cd1000420800509030124801248d448000a02c9dc007208008ad940bf08006,
  0x800a9721c90c800c0800d3f005514800808316e700088c8022081b5bd00147080da08d0a4000c08005ad0a9c4c80240870a4007c08000c101535480500800329c65c9c80be0818cb90001f8807e7beb74001a0dc9e802260801639014e44801a08296c3000c0880a8110bd8003c0cff7003a83690400144063c5801aa6cfa9400820800335061f2080300800233016e00800c0523380030c34b48001e0801f0100c0b480021791c800222dda4c00188c04e4004408005519b7d6480040264b400e00805fc500028c8016d69908005a0800527008124804e0809ebf007278800e08334b1000464802808004070168fc803806911c002e0800313aca9108054080035b00c978807e080149904800c807e0654f0002a22a0f4001e52e660005c080728f003e78804e080026508004a300eecd013c080222100237c80ae08009a901f96882d203efa400065594980016,
  0x80be0700087c803696ff18000c080010f1d1ae08006222c840048074934004e0835df7000348801208016a90060b4801408002d70e1fbc80040800151a8b76c80808d9cbc027008002dd08008330069d50054646c5400823aefd8000607401c003c08003d199f5048054081405900057c803c080107303759c800c08749470000b480300804c4b004bfc8096080017508003590352810084080138b0018d8801208052eb001f74801e0802add034818800208731f300008c800c28c6240006044c90004c080064929da08804e07863c003008ba4c003040d61c005008001f738d01c80fca33e64002a13d9f0006414c4480098060d5802f8080b23f000af8800879a558003c847be0002a0800e7d03d79c8030bb43fc00780804ec1000e8c839408019a9005b7480c203bd10000629fe9c00ac08039910084e4803608004fd175c80801208000d342ca7480440800b2904e19c801c,
  0x8003d70ca1ac803c0800e270153248018c5e584002c0a3e8c007008636df00003c800c08039af0006e4803836459400180666dc0016642cc00008080001708002c51207d100a608013811521e481d6080792b014338843808004eb0fa2c882f408041150103a0800a0800fad00aa948018aebae4000c080037718faec80140d7794002a08008f50028a88058261d08007a0800493063a04805801c14c00320827ed7000f50801e080b3870002e4803a4f3320000201ba94001802771c0018080556f000a04803c1a986c000402e77c000c080033700e544809caeabb4002a0806c310002e8803c22b8a000120800a310204cc800c08356210004d4801e083e9ed0000a8801e0811b3700327c807e0803f67006ed08066b5cd04005a1fa4f0001e0800463578c9482240827c17000454830c11c9ec01b00728440034086fdc003c08175c007a452920005e,
  0x38c5500006082253100015c800e09bab8003c2e5010003408002ef0336d8800808002d70db2c8802845be0800800802c35093ff8807618ba6c00e008f6bc04b00811a1300037c82c40804eb3025864803c0cd0b400280248c4000c981ccc003c08f2f93000054803029f3c400b60800f47013b108070029d9000360357e4005432ad8c001e06ee200024080010f08001a3091129002a0819cd30001a4800e82ce0800100800065080008934a149001e086caff00003c80080e9bb400060810525000d108024080aae90004888072080267b0006ac801e081dcd5000298800a08092b90022bc803608006650a55b880020806ca100062c807008003df021f54812c08000492f778c81282cbd54012602b210014808003c7005fa0803c080188f0014288048a1b3f805700800a3900e328802611c2fc001208006411218f8803c3fc9b00012080018d038944801e080c2a70050908016,
  0x8042b5000af4800a0808131003060816402b2b8001e1d10ac000c4d8fdc0012220d2000646626b8003608010f119d4fc806e0800b8d01b19080ca080007105ed7c815c081b953000114820008238190010c48216080534b02ee88822808e15950000288096080085d0136dc803a0822327000198801e21354c00200813bc10001f4801c08003556f66b480540ea74400060801a69046800800c8b91880002081bef3000b74805808007eb003ad480300e00ac000c22c1940066080170f007770801a5dc92c005a0b27c430000088034080013308001bb045ba1006c0800c9103da28802008052130267c8801c1241d0005008022b70008f081800801345005510802a0800d2d09350c8556100001108000b53626d1001e080131902169c802a7a29e00014026a38013c080014b5af18080980833287000190814402b108001c080009708001671b4c510038037520000cc1d6080004080028302610080120802e39014a848096,
  0x802069038c348062080485b000520803408017cb014118806e29b2c4003408002f5035904800c046f5c001808002e70058448002080097707604880fa0802353006aa4806208060f5003bf080fa0e064c0068080199900fcac814808002b3009b6480d22e91b800ea20c214008cd9e72400060815e3900014080a0046c8000022017e4008808251290000848020080163d01d20480d008107db000cfc8212080010d48633880820809cd7009564803e7bd7980036160bbc00240aa834005a08000c505c08080b208002bd00f6fc804a080856d0003288010080052f015948803201b014005e08002a500d5a880aa0df6f402ec080743900a4c4802a0806c2b006fa880380815c95000bc880040800b9304011080b40e8518003c08006a101e810815c10303802ac02ee60000805d5b0007e08183f50000a4802808004d500894c80360805f110006d880020805aa900061c8024080023b052364800c,
  0x25b974001c1c1cf4000c080018d053d0c80062720e800540800ed15fe3e080de02b6bc00f80bf4a40454080061103b31c809e1c5a100006a7af740028085d640030080019900bb7480c81cac2400ac08191dd001b9c805a0800b8d002538829a296e2c002c080061f00ec14805408028ed000634803c080075100c2bc800a3db7f8003e1b529c003408003cb08a5dc801a053fe00040080147100efa08020087ea9d00002080d60b10b400560530a8004e61a2f4001e0ea8b00048080002f08001190bfe6100187df3b0001e1eeb4c002804f73400e008024c5003c5c80301985fc0078080108500d9e481480f7884005c14120c02d401fca40090165cb4002cda7f7400a608005d100f720802a0c231c004e1d54100006028d0403ce081764b0026c8800c0801369000b90800c080112d00cf28803a,
  0x8038d500201c807804bb04002c0800be1013ce480648688fc005a08243e9000228806c080260f01cb3080420809a13001bfc80365133c000266fd754000c081dc5100091c804c03939c00480805b3d01c584802a4e10e0011a185ff40072080954b000198801e03aaf4002a0806673001338802c0800755003ee08030180002b40fe808030080040922d9e080160a5fef500000c801a01db40009008008330620e0801c0800907034b4880d208016e100bff480483bf63403e6080002b08001510e639900902ce288003a0801f9100db54802426cae4002a0803d2d000438806608055790263ac800208001df08003c700c0c900600800e21647738821c0800f0748c0b08126119834002433863c00307c29040040106e9c00120656580002062ac400b405f66c008208000b50572b8803e071c840004085b2d70000cc804208011c30190e08006472a34004e0813b2b0000d8804a,
  0x91858400700800047080024b07d43d00e649e130000604bb6c004220c200000a084ac3f0001d4800608004a3004ce0809608072d900a17c80540ab15c001208005c913cf9880ba054c6c045c084908100009c802406fb94000e080fa1300177880180801d350109e8805e28281c001e08070ed000450815c080cca300124881d608178610010cc810601b9c000440803703013538802208094970067bc8008d0937c002408003f1004e94804c089a5e9000024806e1e0ba8001296ec1400060a63a800223bf3c400260800bdd0167d8803c08310090001908084080281302e708802a0801445002bb480ba1c6ba004441d7aa8001e21d04c00600800b2d001b74803c0810079002a0480a008036d100050480022ce2a000160814d53001074801214e830001eb0d18c003607e408001404234002340800955001b6880dea0efc4001c81309c000c,
  0x802da1000560800614e2040378095f61d00002c8034080a2f7003264802a08001cf01ec48801a2814a4004601b0480038080565f00d978800a08055d901fd94803051a764008c126eb400240808e8d00032c800a484e9000780800c8300e5e0807e08001cd1884e48038080201b001aa4803a08005ad2ee240806008000650d2600800605a99c0012080188501029080023722ec0082080014b016b48801208002690069cc81145b7fc401820807f4b000c088142080010d01bf3c800608ed63b000018801408014592fffc080540800ffb16ae78801e080076d08d244822e080037702008082460c2dc7f00000482260802e030b7fd8802a08000ad01599c8026080010f04cb98801c080082703327080780810073000d20805a0801b5505df848018080222b01c0bc8032080016708005cb011039003c04d7e0000608016a90098e4807615988800ec0819729000250834201cf3c000c08143950007e4801c080134900d344801a01d5a80006,
  0x406e500012080705700029c806c080bea9003c8c8190080001d08001eb0c6ffd004a080729b014c60801c02d55800aa0812a0f00092c827c48fe4400f60800a810035b0809a15518400320801ea102ec2880040a73d000a20807b8b00033c803807db04001c0301bc000208090df002da08028080494501d0108054040698003608012d100389480180802bcd0bb4948078097d18700000c8044080289f04009c8016080b629009c7880300800511c74e088084295500020002e7000166080d19900045c80023a87f0000408000e314c178800620c1cc00060806f4d01ca70802603eec4004008001a500f6b480060800fd11ff308809208f1340010293ed400860802d4d001378800618b7bc002a0801849009008800608017ff000f74800c0ab2fc002208000b50b382080600806731000d20800c082d58043a0c88c402080800fd90038ac801409c80c000408008dd00900c801a,
  0x801d4b002f1c802c02003c00be080614b01035080420800209044fac8032081681d001b0880040800b9b0063c0801858d0d0004205bc1400080800e3550676480580800bc32d675c800c49a2d400f6080089b13d118803c080059f043d708042080123707fa3482c4051594009814a52c00600800ffd00238c8070587e14019802de4c0248031f3c000608006df007558802a080149f00178c803008002d7080035b00a3ad00643ec84400360805639006fc080c66b064c00f6284d4800ba080020b00e58c804a44e9c0000683d94c001208005113e0090803004bb90001c0829159000138807808000b508000df038ef900aa08456850003c4805253aed00072080543b00fdbc805408000e901ad54816a0800bf50b42308022080150500f7a4825453a21402502cc5140074361d9c00160350700014084f987000398800a0810f1b0001a48014a3c94c0094081c93d0019ec801a,
  0x8fb140056080035f3c83a88072080009508000d3102c4d009c4153e4016608003d700af2082be9dfbb4000e0803c8900042880462edf340068827a7c005808009ef1f85c4801232f6e8004a084c0210003f48028023094026a080020b080025101f86102660800ab501816c80ba01df60000a16da3c007a083d4b30006388012cb32840066044cd8000c3b1ad000a81fbec0000a080673700c87c8020185e6400f40e876402220cb04000fe080aa170004cc8040035a3c00840800dcd005d24803c021fe400440800af107889c80280800c250035c48006080040f046860801e6be35c0020080013d08001df12eb8501263a265805c4153a10001802d9a0001c31db08004e35cd8400200c576400e20800971389c28810408008e9209380806008010b10259c0806c0801499192608801024c378000c0816d59000690800e0802c09001bac8088,
  0x84a0bd0000608188080f8e7000110829e083207500020480620419300024113308007201f31c003c14a10c0088032ea4003e087739b0000a0802804119000080e42c00010081626b000120800808030fd08531080b4038368001e080004705726c802a0800cfb049528808808002f5010428803ec30acc0010093b61100000c802c0801c3301a7ec8058080153d00288c802c279ab400a0080f67f004c1480b4029d3c017c1bd3dc0010081a02900021c801407e464001c23a2ac000e14bab0007e61f90c017208a37a70000908222080034701ce9c805603ca0000660802287013774803a8dfcc0004a080033d1964e4803608016f717f240808e080406d00d50c80a4082630500098c818c0800a638200b4809a080410b02ea1080d2080398300108c810e0ad1f0001404d0680010080042d66244880201114b80030035b88002a081506500013c8010,
  0x8099c700655c803c08072c7003b2c80286b5dac002008004492460948048080293f0035cc800604e1c000460a96fe300000c8006080073770dce880563a622c0136408f30006c668a48010e02c154021808015650a718c802e08008e902d870801408027ef006ec88036080003b22e81480640800209080028100abe5007e08006a1021318803c08027c50891c0801e49c2e40014080017f00c9f4806c080139d298724800a3c23d0004808007ed002b208020c55820015a082e3fd0000cc806e1fc4500078443a2000de081794d000e24811a069c700258080481301b100805894c7d0000808002930091408064080032901cc9880240801079001ad0807408051e3000578800c1b3dd0005806e28000320201ac00f01502d400ca080374900c9488030080040f1d92c88062777244001606af6802a69da9dc009c080650b003e34801e0800529abcbe8807208011a706827480ea,
  0x801eef002d688040b468e8002a0803a51003cb48002080074b3a6dc08010080a0390035a080180e4c90001e080013950fbd4802408c64c0066080178d10752080f8164c50052c09f6a0f000018800c08012730a38c0802608014a106c1b480160b72b8001a6d63840022a90cb000f6080025f009c548032080078d00cf8080a001e3c0000c0800eb900997880380285e80060080ca07000ce8800608000c10b5fcc80540800ef958d15c806a139c50004408000ef055b28808e4cd22c0014080018d080035f01c5d5000c0803ebd00137c806a0805e13006f488054b1f570000c01c0c80056099b6010000148054080098948ca3c80640800b2300acec801a403738008e07163400e60cb74000ca0800059031fbc8212081933f0014a880243a1ec000dc080245f00520880180805d4f0003a882ea080089f00592480fab8fbf0005c08095e30005a8806c0e588000040808ac1011b68804a,
  0x8016cf010b7086720802a970027048006080b33f00b4a0800443c15800ec1000017080002f185b01002808003d7009ab0802ace970c0014080496902bea4807015a68c00360803517000498802c155030003408062950080888036086464b000024806807b38c003c0801855000b9c80d209611000940800013080002fc573a9000c080e40b005f7080140bd878004804bd78001c02c520005c0804c2d018c2880224a33ac0036130c38002a080011508001610280ed00248cf424002c173834000a8f96100032080075501577c811408068d1001cfc84b01181cc034233ee400028432d5000120804eb300d3ec8012080202d061788801808003e508c44880440817acd0000b080480336a000120807771000a6c80341613dc004a08dc40000a0e5ecc0018080c1ff007764804e0802cff000960805a080032b5d492c800233d9a800162129dc001e08009a3297cc08014,
  0x352f4000a20814b01000e2c80be08003051996808036080327b03d34480740800655009f94803ad48d580002078c7c0036389068000c08013ed029f908046080015d073f8c804ac45bf0004021e61000780805df10008a0803c08005a7034ab8802a1e9aec00540800a851ebc4c8042638148023c071f50010616d0f403b63d1f98001c06bb8000382376d000041424e8007411966000460801145357aa4806e0218a800401a5f38011a080119b00342c8222025bc0001421e3c800220490a400560802c57096988802a3b97bc00520801b410f1470806008001073ac050800e085c219000074801c43a7fc002601ecd0007808003fb08b2e08018344a7000940800e750296e880980800c2f003e988042889c6c00be0e7798014a029874002a192b100020048b9000b808000a32bbfc08038,
  0x63845401560800d1f0c0b58802a3eb0740146849608001208005cb0275bc80480801bf700b93c83ac08000c543e66c81ec81ed9c001aca8040003476a0e8011c0cbd200018080013d00ed70805a0800e95001a7480360804627001570801008018d713ca10806e067c6c002208057c50273f0801a9333a4002222ec4800d2ad4204001e13d688001e08022e102d81c80800801e2b0de4f4806c08031c7000d24809a0800e573647d0804ebf74440014080adc300206c8012080183506e098807c08007e1008490803e09826c000a349b00002c0800d3d001d48809608001cf067a748088080095f07d214815e0801b2500d73080040805a2900e3b884d008006f75206e880040800b29004e00801e95a92400141318c40004080148d055e3c80186a1394007e08037f7018648801a0f3eb400760800da300772880480800425263a78806208057a9000a04800a0807a150002a08050,
  0x37008002a08010bb1517f48012080007f1ddba080240815f2b00085880060815695000aec801a08004fd002d2880b40806871003f7086c4080a76f001ff880020801d5300def4806a0804b850004b0803e312ddc0058080062f0086c4808a0800c2f014c10801e4a44140038080fc7900010c801202758000d00801e49000960800c0242b8006e60d15c002a03fc0800045b8db0003608048ef00aa04801a0800295019f30800c0823af10001b88046080048b039e04804e249f90001403f1580052,
]

theorem S0 : RSFrame.seg 52999752000000 52999752997552 0x410400000110510514404514514510514514514515515515554415555514514554504154505155154514511505545554555555115544554510555515155554454515510155514555554515555554514555515514554545515510555514115555505515154454555515514554555554505455514115555515554554155151415554514555554415555514515515504155554515155505154554555155514114544555551514155514555544514554554555555515554554554555514554514154554515555514555115515554154554155505555554554554515555514545555515554554555515505545550555554111415554545555515414554515555515554554515154555555554555554515555554115555555555554155554555555555555555555555515555555555515555554555515555555555555555555515555554555555515555555555555554555555555555555555554515515555555555555555555555555555515555555554555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999751991808 0x0 D0 7623 = true := by decide +kernel

theorem F : RSFrame.finOK 52999752000000 52999753000000 52999752997552 0x410400000110510514404514514510514514514515515515554415555514514554504154505155154514511505545554555555115544554510555515155554454515510155514555554515555554514555515514554545515510555514115555505515154454555515514554555554505455514115555515554554155151415554514555554415555514515515504155554515155505154554555155514114544555551514155514555544514554554555555515554554554555514554514154554515555514555115515554154554155505555554554554515555514545555515554554555515505545550555554111415554545555515414554515555515554554515154555555554555554515555554115555555555554155554555555555555555555555515555555555515555554555515555555555555555555515555554555555515555555555555554555555555555555555554515515555555555555555555555555555515555555554555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999752 * 1000000 ≤ n → n < 52999753 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999752000000 52999751991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999752 <= b) (hhi : b < 52999753) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999752 52999753 RSData.cov b hb hlo hhi
