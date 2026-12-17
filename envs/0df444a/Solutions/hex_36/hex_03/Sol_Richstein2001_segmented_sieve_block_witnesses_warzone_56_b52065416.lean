-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_56_b52065416
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:05:57.092336+00:00
-- url     : https://prove2.me/submissions/6691c5e5-e088-4f27-83b0-ce825cfd281f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065416. Every even n in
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
  0x801777028f78803608026b3002bdc80100ed4a4003c0f86c4005051f6940046c82f0800084c44b800244034f000280801051264fc08008080061714b73080160804a8702648480244f5dbc00029942c8006032dff8007042af6802e4080413b003e3083ca08000fb08cfdc802a2024b8001208000c501638c80080b5e7c0024080814300992c802e081177f0004b0805a0801ca30035ac8018054c9c003209ec737000008805a01d674002808042b5001df4810a02c510004e3a847c00725ce5500034374c58001e0803991000804800e5ac2f000100800d8d053d3080124c66bc0002059918005a080a0c900020c8072080316d00bab0800455a26800560b6a740016283a70004402a5d8008e7bd02c00180b060400120252780006083b1fd0003b4800608007cf253c208042080197903d6bc9492,
  0x802ddf0275c8800a1c0074002498196c002c2dda8c000608145210002f880160a8645d00000c802a08012af00c7c880a40400d0000402b398001208002d703ad7c80120801bd702dc60800609e1ed900000c80260801381003b988046083f41b0001bc805c1e61ac014808121b70000cc812e08000bf0d24e882522f905c01bc08003f100de2c8084b081d4007e081875d0002a880e8081023b0011e88038080b735006c3880161df40c00120821cc10002b8800e0e5aa400a010158c001208002cf140a78805c78d490007e0802597000754802e08004b103f3a880080800c5b059528807081e2f8005608006fb09419c802808004c703e36480360b6e800006d92b64000810de1c000a20c7f0002a080281f00990c81ce3205e0045c7a5a880024080001d082b6080320802e85005f2480280801d71028cec80240800065869cdc805a02d2d0005c71dcf80030,
  0x315f0003c045f780008086604d0002088070785c88002602c63c000a2877d8000219b1040028189384004e0801dd7001f68801808c48370000488042c4a3c400da09b390002e08014d5004c7481fa0d44e0028e080089b08009eb0019cd0238134e2c0030080025f22f77c80360badf8005608145cf0000dc80300802b970030dc80ae080b569001de08006beb604002809b6340018084b7f9000264804e080af990092b8807807a9b800084b8c48000c08001cd011da08018080c3e3004e5080581251c0000208019c7024d9480060800b1187e650801c06f2b8001416f31000a017aff0003e5dce9c019808042c5038d148034080029503b2a4804a0803cbf001e5884060824b8100008483265a28f0001c12c3780018080ee190001088020467758001c0808a5f0007b0801a08001eb0193f4800c087c0c100015480280808041000ec4800e,
  0x47f510000c08078d300042880180b604800c0091d48003602b4840042a0f078005808005bf6294d88042080008901f854c01a080908b000cd0803a144b34006640c3b000181ac0a0014005c560000609e2dc00367e73e8006a80be0c001204daf0001a02233c0060080037309194c805808003b900a46480ec7ef9d400a82aa084028c0800bf50020f48008081ab2d001bac8070080ae2b0004448018080473500051c80020800599c71a2880524104e4001208018e502b7a080720c9a44001eb2320000ec0804513000cf880520eced400208d18ac001e0800d8509176880241ad4c0003a0810d27000aa480545e751400ba0801d9500a35080141c760802be1018b401a8086c7130000e482fc0800161117ee48006362c6800364ebe7c000408017d5005bec803869a39c001608001150216d8800c,
  0x56ba4002c084add30001fc8016080003d03c780801808000e5183390803608012df1a1054803808ba440042080062b0171b081bc26def8009a0540e40024081268f00090c803008004490283ec81341a136404620269f000640dd1d80012cad3ac0080048934000608056230035c880040809521001f50805614a73c000a080058fa0af10806008018a716bed0801e429e4c003c08060cd023dfc804808b6a97000084809e03f6b0005408003d1026d28801808316f10002388022a663740048030c9c0014332d6400d008001fd0188dc80509101fc000c08005e72af9ac8010080149f0e874c808a080038f004e908006135f5400600a4664008a0e0d90000612ef34006e069788016c08b3953000030854cbd62e80012ce0d8400300801835001824801e0ff52800020288f4006a0807393000240805c080048b1a3308800c,
  0x80465d01b0b0801cd12ab800261ba73c001e046df0001e01c94c00100340a4008a08057b5015000800c2fee48001a28990c00340808a49002d84810e080004f074d90c38a0402fc00ce08095890068808088080006508001393e20b100845f9148011a08013ff0089ac804208001cd044f7080440800dbd6122d8801e79979c0010c531fc0036080051111b4a0801a080116f06844c80060357a0000c03e668001e08f29400282dc4ec000c26ff1c00080800d3f00120480424408f000a204f664002a5612080042080001317b6cc80961a406802aa08016250e577c8138080038f00c26481b80802e19000d94817408189ef0021148004082badb00006c807a0b6b7000160800773173a9c801e086418000808009ef0213b8803c2e6a800054085e02100003880048f4630001a081992700019480940802a6b00a89c80200800277166ef48118,
  0x812e690014a080de35246400444d87e400480800ed50342a480ee613b9001e80802fdd01d1e08022080009d053c1c800216d858001c080035b162ae0802a040b54000808003590093c4800c080065392753cc0061e24b8007c087a165000120806c080009705f53881020815ae100012c803209cd60001204ed3c00160800bb90c0030814c6ba478022803aac80144080079f2803a0818a07106401fa08060bb00a588804c742740004e08004070611c48042477ae00006af43f400180800445009a2c802a0801b9103a6b0808c080018d0183f88016b4d3d400c008219400060806e890012c0800e05eab4000614b888000c1a8c00008842c6f0006008005f321945081d60801d23055c7c80dc07a73c009c433cbc0062086bd67000170802e08072710027e480da08004fd0502c080c008007e1002cc0810c08404770000d881409af798003c,
  0x80001141fbe0801e045aec00120800ae51ef0c0800c69e358008c087ebab0000508102080b1f1000454801e09b59000461605cc000e08004c100b73880060807dcb015b2c801665de7000140814f4d0023c8801623025c001a2e36b800180800191038eb8800a54a4c4002a04ef9000240b1dc8002a080a1a500bc6480144e0be4003a08003a9ad31a8804e0831cc900054c804808006fd04b294803c27eafc03740802e0d013e748190409a7c008a08001a5080037302dfd900a2088269d0000e480262161d801fc0eaab0002004f1900064a135f80008080199916dc0880300866f6d0000f8802a0804aed016c248016080169f039c7880421067f4002a0800e95051900802c082e37f000098800608006f7362b6c80160802b13001cb080380801b470c140080480806bbd0009b080220811507000804803808000bf08000d3adaee500ca080095f003ee8828208000fb09281481409c439400e2,
  0x8000d3037cf880a80f793800b4084090002441b578003090b448003c080cce9000ed080380800eb9005060800c0ddb58001c05fc70005a081276300117c80ae08000fb04b480815c0ad4a8004a617c9c027408010f30018fc804402141c0082080079d3e79c0801e08022850044ac800e0240c800040bd4e00014364358003403039000320800fe9023744827008003470b107c807c610e2400680802573026a64804208018ad1e70c080420800985012244830c0800d21009e3c8022388b60000c060b58001e08007274f8c248032d06718000a0805b670006cc8018115524001a7e7750000408002ab005748803608008bf00870c808c0813d8100011c80220834d330007208042080001d166be4c0480801ab109bdfc80b408005bf08006bb002c4d0278080087103ec54820421ad4401ce08011c30831d080363a6fac009453ca9c0006080083f00f3908048,
  0x8031d500c3d4801e080748d012880801c080064d55bd68800c033ff000260806ff500f01c8006080065501fb68800c081095b000640802a085ac55000124804e025b700016102a74000c0803581029214802c025ed400546d79cc00b208003f50165a8801420cb0000760844dd7000084803c080095f6039cc80321c76780078087798f00008885d4080030501842080683c8e70000a45e79c00802b72840052080002b88ca28801e0c1eb400240802a250030fc802008240d90000c4806440e3e4003c08000c503e1b4801408010bb001a4480300197bc0018b66f7400300475ac005a0811f2d000598801c08000c1020c108014080aac9000b18801608010fd0067ec804409574510000148030080ab0d0035bc80160800b23053fe880120493bc0090084b937000084801402087c002e1e576000600800821007c208014090dd80252080ed370008bc8010080006b0229448006,
  0x8011d7010080804a08179db00073c800c1a28ec00a608054df00070880200804d5900fa1880dc0809025001a708006080933d00d02c802411b80c0032177e9802bc01f6e00044247dc804ae4bee5c000e080a8290001608024080095f0020f880040807f7900a8f0801408002dd007c2880362e712c007c42db84003008000171aeb548032356ec0000c08003a108d238802e0800233546dec80024b0a780004082ebeb0000c08032081c3850000c4801c080144d1b5d24800c08011ef004b0c800e0545f0013cb0eab80060617f88001e01a43c003208025cd0300e8800c06c280006008004c104384080720805585001b2c80ac0812eb300216c803608020c3002fe88036081872100032480240801aff146c7c803208003ad20c90080340804dfb02c088853a081aaad0016d4802402676c00ae0800c830067808050d1732000ac0800bb70236b881fe08091c90006cc800e0e2250005a,
  0x803167000bc0800408007cd1e4c38801802902800206c111800d608001010451a480c20800e71002888802e080240b037c8c808615cef000342607a8000e2d9824003c3f91cc00344325c4006801ef440064055eb4000608000c508001bb18a309002c0801091001390801e08088370007c4803a080089f00b6a080f2057cdc002220bff8000c0a992000480c89700030080ba7d001950806c080060d00ab488006080ffa9000e94801408078350003bc804c0801a2d177384806c08008230703d4802a0800191b956e0850401f008016e08000a706596480021e64480006121b4c000608016eb10ece080605e28600016068afc003004338c0020080b76d0009bc804208007eb06a6108024b6c64800061eba7c00184fd614009a240bb8001a0e0564004008e704000608003d100487880860814831000484803c0800c5b001f4c800a,
  0x80887b001b50800c0810a33002f0880520800ffd56a2048006065f580002080121d0044fc801cd988dc00180f978c00f80800871129d648046080786d000f00833c08ad7290000a88098bd9688017408111b3000130801c70546800c8019ca8003c0538900066080017500e8b4800c0968240046080032b38ba40802406f7980018081131d0005588006085d8cb00003c801226eae8002a08010bb3a7c9480020800151040cc0801601a01c009208029230a573080d00808d370097b0801a13c6dc001802a494001808087bb00048480240800f9503079482500800c2f2928cc805c080092f01b55484b63f2ed0000602c98c000a02469000180800515007f20803608051d30017c480020f17f00010954570006c0806283000948805a0801b55051da4801e08136db0006d8801a03a754004208001cd19c990803caca198001c08001370308a080a20800125080045d02c4fd000e,
  0x806475024fb480720808a2300d39880a40803b8900464082e00801aa706c78080720b8b84003209b878000c09ffe000222fcf7c00180800175055a7c8020094904038a08001eb0a2f5880820943a4004a08008f9002140800a8d7fec00243297cc007a4cc090002e0808a410004a4802a035ac00072884f7c001808030fb01f43480981556bc005408006b91aea848028080029368922c807804197c013245aa100002028e1c000608739430000208036d04714000a049c200038081183d000a90800a658f1400420800557baf5e880140575f0013649008c00c208001f7051580834808012470459b080840803a03029ab88016108dd4007a04fcd801bc9861500004080efdb00049880120cba0c0054ba11c40096048450001ed3ee64006c08015650bc3c4805c08071f5013384802402092c00c6,
  0x800c250732c08014026858004208003b905b04c80361062f80022080059f42627c801a028310000c3c6608001e40798c001c161ed400180801c13000e1c801e1cc36800480800259073e488096080009501c86c83f001f9a4002a163278000e882634001e0f829000042a2b080006080075155a0f4800e0800fd1019cc080480800c83073330804c2387280012080063d00735c805c4eb45c001e08000970800337027101001207dd04011408002dd1a086c80d6094038022a06f55c0028082ccd50004bc804408001cd269bac81ea080010103b44880683084b800ae0adc5c011e032220001a0b0a2c003a022368002407e5d000bc01fc58000a087ef89000054800608003f5011b3880a40e95f00048033dc0008a01f5ac000a178c6800660800c731d7fb4807e08077ad0002d0802005aa900052,
  0x197ddc00520803e3300a2f080323bf714012c17c49403a80bd82c000408029c300660c800c0807a0500084c805608077d50021e8801826ee28003c2194700012080281f005b9480160800fa3001740800602252400a40e890c000468cb8c0068080033700b7c4804804778c003c04ae5400820474a80090080179517abb88056080f2c003603113000169c79440068080bc770002a4809a082a7e10003608056080cf37002944802e080090701060880480804e790072a88002140bdc002208413b90000c08048662790000c024708004e0802ac5000564805027248c00820804f2d002328802aa889c400420814a2b0004808036080094f0a434c800c08182a5001c14805a1d6da8005a08020ed01617c80060802ccf01aa18800caef7b00042080013908004630103a501dcd6ea7c01c011ee0c00240800dc70187bc805cc06d04003a,
  0x802351000c248018a3521c002001c78c0004039b4c004208001fd01f2c08126277014001a080368f000dc0803a0fc63c001e08391ff0006308078086371500006080780c5eb000a2083a7db00012c80020806d27002f7880421955740048961ff400702194740032912d900016080274d03d224805406f2c400ce0800dcd002320802e6b1bc400540801a2300212482a20802ab900059883e236c3b40098080095900a3f4800608012d101209880042a09f000180831c8500006080320800d2d03cea48064080015b08001f300c7450024cf2304001408027e300761c800403120c006005e9140036080010101ebd0807a08008cba5bc5c805a08b334500002880540aa6000046080fee900089480140809d2d00410c800408000a704c254803808026270a258c80ae0802e6f0070288004080ca69001890802a08000ef0ee0ec803c0804d1b002664801402efac00060800fd30b0f90801e,
  0x24ad40006b17fc80176083fe510000f4833a080a2890003188014080024b007250800603f2ec004c0e804401200806295004764801401f94c007c080227f0072848038080e71f0029e48036080357d0293f080280800139031fe080800800f7f0182e08270080bf71000ec0800a080a4750012e4803601b3c0007e190be40006080004f08000656f4fc9003c08004d5260340801e08005cb02d12c80e0cff1e4018011d8e401d8081d15b0001a480500f832c001c080020908005db01518d009008023dd0019ec80060633f0002a0800ef9374754803e08005ad0eb1c08024d174e800287995a80018d4f9e8002611ecfc0012082975f0003b8802e080213504efcc80620809287000598804209745c00362882a800f60801cf300246483840808d0d0012bc806a080016709c3f080362d144c00182343fc00660801bd7022de880600805f57017fe8804a080017f04462c803620793800a6,
  0x8faea900003080740801271024de880d21e1afc0096529e580040080259f00c1f8800208000e5199b14803c08003f5004024803c02275401a808788d10001148092080009501a3b08046080cc4300030c81b2081a8f70016008226024b4c0104080084117fb1c818405bb840006082385d000138803205a39400160c39d800500800d3d018f38801847cd8800300802807007d188048034fb80010080047f0ac878802a080050b0459b480064650a80048080028d0800683009a3900024b5a7c000a080008904992080780828ea90000908092089facd00002c807c02ea94008c0800f0d00199c813608025cf00099080440800067080007f0cd079021c0da89002fa080a6c1004054809602833000660852c400223f8ca0002402806800785245c8002c9f607000040800b65004668800609adc4001a081ef77000428801c450e10002a08001a508004cf00b425003c080031dcdc2b48030,
  0x800c0b06fd88808e06981c00c608000e3045d8080140cfaa8003002ad8800401bf108000c08027af003120803c080266506de18801e1216bc002496a53c00da0800e7100a7b080b82f9c4000b0080055d0134e080663e3384007c02517c002c08000ad014df4802a086366d000050802822fce00062080538702bf6c807013b38401620801a2f1fc9c880060800265006cfc801e08002ef055b9080982c3740007003b0a000140d5cb8000a080017f078a5c800e080005302b2988070080001d08001511d6a790066080097101deec80060800b03023f708048082d60d000b4080440807303001cd88006080035b09f7c4807e5a235000cc082126b00059881c008018c7006a38826419dcd0006207e8bc007601cf2000804354a0000a3d99440072030948000808006c5005f78803403a59000020283dc001015084c009e0808baf0102d080a0,
  0x2485780138080560b00068883fc080463901d8f083a805b900001e080042700a384803a08ad2030000308036082b5d7000a2c8012080568900f3c0802c080068300af58801208002830291c4803a0800373040830801e080036d01c32c80200811129000bfc80101678140036d0d088003e02494c003aa05948000c057cc0001203705c007e1609200018083ce4b000090808c117ec800840977b4d00001081d2080015d02943c822a080023301da08802e080f86f0003fc801e02ae40008a780cb40032397828007827b21800821e5814000e0804903012538801c1800005080006d8e0b0100ae08002ef1b765c81dab9d63000e00800eef014dd080880800a6f0034208002053d2c0028080004308003010414250012387888003e478dbc008a0542a8000608117d10018dc801808001fd023c14809a08021b30336d88014080213502bd80803c0dfa68014a16fb1402a6,
  0x8006df06f018806c0800e211d1c0080240345480024039d50003e0bf18c0006080080f004e6880541bd540003008002810164e080181192d0002e08914ed0000b48002035350002408043a501b62880520800dab1cfa3480cc080008b080009704416d004a086faf3000088801e080d48100010c80840305fc00184c44dc0346080002f080003d101bf902c4089c10000e7e022c001208002d708003fd00ca71000a2d939c001408032cf00a1bc808a163960003008001e7011840800c0800449003c288052193f740030080299b0080ac8008086ef8f00003481440800ac107f9b48048303c7c000a08070e50056588060166cc8001208006f7032ebc80680800397085294807e08064f7006fe880340800137080029302571100320835e4b0000dc8004080010705925c80380800827124684802a022120000a04d8bc002a08002b300f048800e08009d900b17c8010080526d007374800608013270069f0801e08000c508001011067c5003e,
  0x80298300f268810008002230085988030065e9800421d0a0c003c0802fed006ccc80ba08000ad01d448807a14b36c000a16aa000024152298008c047de000a6080616f00c2648026080b9cb006fc880108c48b800200956479000028808408000b303f860801208151bd0018748066080119b0c5150802e0808351000624805404f7c4009608008055d1f80853a080118116aae4802c0805deb00b78c802e080cff1000f78803e0f3d1c001259030800280800071051018803606e72400445f0e94001608004e12709d8801a080ed59000c44806c08005171d8a24804608392d500009080c208002090080ec806c44c44c0040587e14004208068b100735080080801d1b0007c0801ea8ba34001607ad78002609f124002e21159000d208019fd00858c80960439200042081c739001af483f6970ad00108080122b0038a08042081abc3000dbc8038035e1c000a,
  0x800959001f1880180429f8001c08000b505b380805a0801d53020acc800808019ed0b3114803c080276b0010cc801e0c05a8000c09f910000ad58c94000c0a191c000635b998000c08001010527a080384a25700010052dd0006c080254b00cac8801230ff0c00b453df540036080004f2fcdc0809c1a902800540800a7b038ca0803203b49400120801145051e18808a0800e9b0b9fb4811a141430000a06890400660800e5908dab081020800f4709fb948008080004f0800089046605005e08305d1000660804208000c7080044903a41d000e080007f05eb408046a44bac00182e7dfc002475acbc0042026958004a080521300493c845c022dbc00040824cb3000abc80a4084a58b00005c807008015bb004d94800ca9917c006e02cc48003c08002778f4af08066174cf40010080207d001a7c803c080068525f83c80265b1de0000408016b522e9d88020,
  0x80332f002e64806a0800cbb5e9d28800e0370c4002408013d5151b8c80064539b8003a0802a890052ec803208eb327000010807c031c9801281889f8004c70d0700024080c881000168805003851800040800f25022b608086081023b003d94806604a5d804ea054da4002a7fc56000620808ce3001564804208076030033c88090656b88000c218360000449e52800260801d3f0058b480a00800c5f00e004805c081cbcd001b04800a08163d90000c0802646dfa4003c046e440076080602300fc30804e08000b3015354802408005170053f480546d5d5c00c008001a502a59480362ab8c8000e04024c00400802d6503a4ac802a09029bf000048826607a3e4001801b59c002e034a10006e7c30fc00b40825c6d00013482b8083ca570003c48112032a4800e08b07c8000a080011b5da47c806204e7a000180801b050318708024,
  0x80049d02847480122f05d800280801d39009cd880020800b6f0efd1c808a0803d75026870801803b840001c02bf980054050ee0007808005b313adf08056080009d018b8c8046081c8430019c8801201c2e4053c0826d05000af4804008037c9000d74802608001cf124f30800a080025702781c807808000653398ac8014042d9c002808000711abcec80440805cbd00064c80543fef2c00122eb580000427a4b8004abc880400700800c0b22ef0c801208006070139e0800e0800fef227044803a23ded0000e0805d3d000484801c0a1d6a900000c806208004cf00d408802808014e301696880ea0800ef91d1abc80380802e0700166c80dc14c79c032c08164403ca61c800012201f60c00062601500054083b45b000218802e08000fb053a9c800608014990d1fa080060800bfb3f6f24801e1623a8000c080061f085bc0800204ce7c00043bf2ec000610000359b86c8800e,
  0x804fd90002f080a6080127d00828c805c53d44c004208027e30018b8809c7531d006820f648c005c0384f40016152b68006019def8000e08009a90130fc805817de940006080188f003270802a05fe74002a62c53800aa08275d100047c800608003a1083d988070080011b03289880140460a0008408001750972f8800608258070010b4801e080762d00fb30800c080be5d00584880181966d8000ab32b84002c7561f4002a2eef280022d42554006c08004e10095ac800c109bfc000e674338001008008cb48418880080806e8901787880c442870000c0080026b3ed7808020080c2110001c080ac080008908000c1121579009266b6ec009008002a50364c4808a080377f0010f084de08080f500785481b2036a30002e22ea440032085bd53000130800401978800b665212c000608000c708001910c4c7100400e697000140801c271438888006,
  0x8021b5004cfc80064ffeb0007e0800e7d128e3c804e21e9c8006002aa88005402c3b0021c10b93800420829ad30008b481500800ae70021ac8052041f10007a0ae3dc002e605d60000e459adc00420805bd5002300803a08017ff000d8c8038112c3400048fc274001861d9f4001a02f9b0002e09c6240026084b95f000038800a8ece3c003c08312dd0002f4802608011470c3050800a08013af006c0c80180801115003dbc802408178d5001734801244898001405e310003ee1000061164c9483ce0243f800420c122c00120c3920001c080010d08001cf08d10900628dea04001008014b11fc77c801208076db0004e08006634f8c002a0803dc9000b4080320806b41006554801c197d9c0002080bfad0033e08004be80180042031c2c005c022994003c61a854003a0800355575fd0802c08015c10ccae880b4,
  0x1f05400460800c2f0035e88072080011908001af01dbed014a05d96002ea0805047033e8c803c054efc000408a72cf000024808a0aa268038c080008909d3a08036083d47100037c8076080fc970007688014082d0e9000a6080126c0c6400180da60c000a0804e2b01c84880301a6ef800026d663c0072080044900a150806008002770070708004081053d00019880140801feb00314080220801a7b011d848012032f28000c0818b35000240802a380064001a0e97c8001e0800d8d009524801608004c700bc10805c080004f0523d8800a08002a12b3d6480240820767000ce4806608079c90003f0835a08008a501d8bc80c608008ad012270825e09fd71900000c803c616dc400c26128480078080a493003c8880220801ab905586c8002057640000610dc5400220805413000b70801e08028d900207c80500e872c003c27a964003a85c4b8001208002cf07a364800c08003550ce9948038,
  0x800851003e348008156644000c08037a9008aec802e08002e7010e78808c054b000004080017b080017f024079001a0801e0100bbe480520c036000120807ded00b7fc801810869c002c080005303a6dc800c07d35c0064080026b4b92048044c664e4003413365c000c099c93300000c803008001cf070404807a11dea8001c0800655003c00805c2d06880066080dbb900083c80720afc4bf00000880160800cf701ea1480960817fdd0003c0802cbde66801140800f310e63c083d81c757001c2080044f501424803c0878ca700004c80240826db5000424801e08f0d2b00005080402255d000120c5cf4002a2614c800a8080dc85000828806c0775b0001408017f30013d8800cd39b50001c01c548006c0801a1100ca20800e080002f0a8b448052046da00080081ea63000ee0803a0801f9100af1480480800371006d8c8024080016f080017500b27500320820fcf0008f0800408005f30172688062,
  0x1a0584000a08060cd000558804a093cac000a0356d0001e150444003e0821817000a288066081d449000184800a171318003803e398005408057d101048080940800c83341a4880960804c0d0005dc80501eaa3c01ba02bc380048119e9800240ab540008c136118030c54ac9000840539480010080302905eb48800c08018d7000a50800e08003d100647c804c022344000e08003f1005c0080b808006f102d8d080c80800251066b0080f00800b513feaa0801627a164004a152ce000040888c2d0000a8801e0805f27001a4c800e08006c5015a00801e0802ec30166b48016080c7c1000b5880300800ad900ba488078083fa910000d8804824ffa805be082d69700078c801408027c101d8ac800a080154100300080440800ae5a09dc8801c7289400068080179b001870802e2fd21c003c8dc444004428be74006a08058d5003cc0800608000c7018c5480cc,
  0x800af300394080341984f80018081b58004a08068b1000674801e02b708007008004b100ead8809864fc88004c0826261000570801a0803bf5008374802208020ff01513880680830d80042a88aac008e0800239015f1881080886a7300004881580805b87006028837c0800779094a7080660803d750217bc804408009f5002ef480a20f1af800c608020c30d159c801208013873aa7688016080058108006df0043bd005a317dd80014080099b00b5408046080232900abcc800e02e5980022080167502ee848038057e0c0012080040958bdc0804202089c00400b748c0042080006b08000a3264319002a0804193000c6c81920800fa10645c080b408034f1009108803c08038d500eb208026080007f1578a4807608001c910f0c880b404df40007e027abc002404106400800f6a940390b02dcc00d00c95dc0038081e72d00047c8022083a95b00004880360818b530001d480480bc0640050,
  0x801ec500ee98801e28242c0066080d4b1000180807a99647c0012080064d006f888046080b8c700642c801a08002c5140a58807c08009d901c1d0802408002e702e5d88074080014b3da980807e0feeac03de0825921000208830c01a270004e1d9c6c002e2225e8002c080026904d6e08028080b3c5009990801e041c34006e100013922baa88028130ed8000e20675c0012080c005000de8802808008e9346908802ac9600c006c0e4da40054080170f0a113c80ba3a2a500080869ab0000a08007550465fc805c1a5d740040216e7c006802c10400460714d800362f901c008a4f9188000c080135d22b1b0808c080448f012da880d008003d7d9ee2882660802f0b018e2c823e08077ef0169b080180800443008220805c08016a913bab880060801253017e94803401f53c001a0801231001c0080427a566c0162080017fd3d8b880100217f8002c,
  0x6e590006004e11000ac7dd34800300800dcd004c688030086987b000138800c08001df062700803e556d2c00be08001cd007c08811618e7dc00b4080bb69000ba4811a23044000d80800b29025ff0800a08000b3401544801817586c005a083a0fd0000d8820a07758c02520800b5d016020803c0801fe7002da880aa0c47f0d000004801e0805a0100f5d88006c6ea2c0006032b40003408000d313c9988084080035f00def080120a580c500000c803208214b500009880060b8804002a0800a6f0953f88130081c805001a58802408031a901be4080500b842000ae0804b6d0229cc809008007cf313e8c80d60800949090228833e08002770959e4819606a650002a080008b0277a4800e08003cb00fce0803a253c14003c0800b7b0d656c8030080023b007224804808002f50e3a84803e0804255001808801208059b100146c80120802275002bc0800a080009d080069d02aa45005a03abd80026082973d0005448052,
  0x8000610e1814804605ecf800680800377073cd8806472dc80000c3704e8001208019c70013a4804208029e90caec0800c2ec548006e080375d00e6148058023fac002408007bb01041c8006080202707e79880320801567164d7480480809e51000f1c809c08087c500119c81000a5cfc022e0800ffd00f840804808000710a0bf08014080bd9d0002c8812008040f7003e38801c08263a10000f080506a0450003c0802a1d004cb8801874cc480046080029308002e30073d50014313bdc00040806fcb004cd4805a0814b8700019881e001c938000c08019db050280801e086fe8900012c8078081cab30001a4803e0800c3119b008803054dc88003611930c00060800139569500803c08006df1b1408804e15ead4011408123cb00019c806406ba0c013a08336310004b8837c04e570002a3e0a3c000c080032b0097d4804ac1ebb000100805b01002af080080865e5b0001a080a26ccecc0096,
  0x27714001e080058102d8408014082380900009880540808b130002f080b283ebcc0158064d2c006008aba3f000064805a080368b043738837e0802417001894801c08004fd0c37d4803c08001190174cc80d808c5027000024803608007730d3da0801e243a44003c4703dc00249f747c000e0801e89006de8802e0812f0500174c800e0803833001730802e0801e2f00f4a4801e0803f5f0141488006081a45300020480086d7b84005808058df0015cc802a02cc88001e08032990652748044080181d004664802203b910004e0801dc5035d0c8032179f500052750c6c00600801d35008b74800c02397c006eaba678003a08008ad1e5b2c80201b74e4008218f0c0000c0803c5302cc2880060800551005d0c801eba0720002c081316300026880120801f67003b5c8006092488001008098510020e88044c12cb000c608004c133845c811808001912231ac811006ed9400d8,
  0x80028709ed60851003cc000008080b8cd0072d0802408105d900437880220802807051d4481320800209260d0080180800c77006210804e4f6c44000e081039f000ea8801e05688400b8080061faabb9c801a1a1d4800400825a2d000eb8800283593c002a08002770c83e080d008097b10003c0800808004c1010cd080420915a4001c02fb8c0038080032b0541348034080018502475c801808006ad016df4817a9c6b28002662fb9c00121fb86800280802f0b05425880d408007c9004330800c22c61800240800137080026503b8f1008e07e39c042809a44df00001c82743c88140008026084000c5d510400420800133105df080181193000006080643900288480340807b010005dc803c082494d0000b4808c54a45c003a0800065027378800c08016090665d08012080642701ca7c806008005931e26c48038b28a7c005202a4c8002a08015d71caf94801e08003a9080051100a3090036,
  0x30964800c808004c70287a8823acedf74008a3dfcf001ba0800fe9159a14808a1348080098080046900e6c880ae0804fbb00757c807c04e41400560810e1d003508801806a6780018159188008a0676c4001c136fa4001e0e0e50000c05ee48001808004cf00c018805a080012501956c804ac6fc800060080006b080015d13c341002e080191520bc8c801473729c00840804c1b000e3c80d20801b830092b08190c9b790003c080010106ac3884a61c7e1c005a10568800160800b4729d30c800608000df1fd4c0803205995c00226eefc80030027978000808004a302b7c8800a08847ff00003c80120807087000450800c083679900007880085650d8003c16031000400808ac700033080aa02226400840800ad9001d0c807208023630187d0803ca8c60800040802e93005d30800c2d055800c61f1c940164080c1bd002a048082,
  0xbc73540042142c980024d5e1c0017a08008510cc7ec803ea1059000180805aef001ee0800408006c52cf7d8801801a688001a0802da100196c8018a522fc00a8080061101b1fc80182d509c00420800a2104d0808084048088001008e00f90000188036080962f0057cc802608009c700302080520810c1f000954803208017b903eab880160800ddb06ec34841aac8e28015e1197f400188ef0fc001806b78c00300812d510000dc803a1d1918001a167d1400cc01ab0c0022021708003c080226701b0c0823008070630068e0806408693190001c88056093c81d0000348040085b65700005480060822a6b000120801a0cd156300000480720af54ff00000880061a33ec001e08000b50ab100803a080113901338c801e0805a110283b080480805eaf013a4080c804b97000460198e40054080040f32d24c80540ba2dc001208000e59a803080360e73fc007e,
  0x8002410ef060821a28b3fc00aa2227580160453eb8004e080003d08001850ad8ed002c02497400660b61469000008812a25d40c012e08021dd0f162880a61eb07c0072380d180018d8d638002a036a7400260845bbf0000888082080059f00e94c80c8135cac000c0804c070085ac803a032778002a756624000801f33400360bd868001e6574fc001007ee1c004a029638009425a76001400801fe711b52081a8080048b0279f0802601c88c002a21da50001e0a081c002204f8f0005008024bb0012d0802a2fcb3c0054080344503ac84803a08024cd000720801a20f69c000a055c6800960803e57000fe480ae0803d1b0008d0845208005a706e2c48016080006d6484808078080010706b0d0802c039ea8005412ddf000160800c912cab64800e08c9c8001209697f300001c802809ac55d00000c8024,
  0x800f9500b724800218218000040802653009fa8803202da5400f602109800fa1e74f400c20805671000e508024045c68000408039cd00666080d80801ad508f9d0805a080013902252486060d48b00038080280702b880800c12ef08001c04b450002a0815ddf000e4c80120801df90020b88032080011b080014b0beb8d00240888640010080037110acac804a03c928000408000ad080013904773100140a107670000088004043aa0003e0847f400a608002bd00e8f8800e275b4c00ee080078b007b6080200252a000065f1af4001e080023b0232a8801e0801f3902489c8066241bb0002a05cd9400460801c09037470800808ce8ed000020804808002d70d6e50803c08004278d8f98802408c12070000508012030454007e08048cd000790800a23e374000824fa6400663eb28000460816ed90001d4801808011ef00c414805c08003fd004c048048080d45f006a84804e,
  0x400e40006080d7cb00032880841f3600001e0802b4f006c3480720360200042316154001e4ec320004e220d9c002e082748b0002888042080040700927c80080806037010db4800605ac680004152880001a080006b049e04803a083a25b000648803c08000c102a5a0802a0800b51919914803c080034714e62c849a10a6e0002e9d4604002c0363c400106746640014080b63900016480102511b40036082395f000468803e5b57fc0022037b48001276b2ac006e440b580006165c64000c080c8cf0012ac802a5e29e001ae080232700206481982e5aa400500801ea113e764801808000c1047f0c80b2207de00152080946d000ab480ea24d37801c035f41800500804bf1011d68801608007eb00543c80320b0e375000008802237b90c002a080029500a320802a89c51400064971c0000e9d921c0010,
  0xb8c2c00480809ea100ae6c806c2ba73c006c080121f3e837480680801aab108a54802408165010000ac808e08003d713f1a0802a11c964002625c1000048151e500066683c84002808008217f881c80aa076000017a0800ce50163ac84441320bc0060080018d03df7c8028085854000201e610001c01f6080044080016100b390802a095186500001480120826767000e7880280802c93001ed880420800eed0036b480260800773018898804e0807e2f0010f48084045c4400dc0800a9f01899c806601ad90005ad50edc00303a1dcc00240800ed50011ac803208000f1062c90802808ef58b000060802a05c904003002346c003c50c76c0036090a75500001880a8094cc8007208009ef0e8e8480bc241f9c021c08000492620f4810c08000d302897481080800d6901baa481e6c57c90009608008bd403a1c803208004c108005150038e1002a0800443004184803c,
  0x8028f700790c80062ed7a000b408006177ec7b880607a72d800ae080821500361484380805ddd027b4481f80328240052031758001e1cbc9c0036c9e07000185979c00020029480000a080a9a300969c802630d6a0001c08002ab0c4338801808cd8cd000048803808039af01074880300800283080038b020d990004071fa0000c08be78d0000a8801e0aa73c0038080154100125c8028ce8efc000e1b27700006080032b035cb48040247b6c009c019e2400c01a319c003202a0980034683fa00024048738003e40b5fc043608006410253508398081a7a9000dc08012026b5400540800a1304eeb480281584e4001a080067f0a477080280802a650c162080142b6bb8002e08013d501a2ec80621a0e88001208b241b0000148046080065b0073c8808c059c900018343a200040080011b9e6460804201b87c0024,
  0x803853007e84800c02169c001293ad7000a20805125007e54802a0babe8001408142db001250801608010b10086dc800e08001fd08006550108e90060084603900017880220841e490003cc801808079af010a1c80260870f51000028801c139350000ed7b7b4002a080017b00e5a0801008002c50b7840800e03170c001c08198d300048c801208001373d3f3880262b2fc400046f54cc00b61c4e580028080004704c69880140c72b0007615933c01ec08006c56bb35c861e0801655027e70801424cd18003a086f1c000c036ccc007808007b52a09cc805c080018d04c31c803008093e500553c801c08094e7000e34803247769800180a5928002408065f3022b408006025a0c00104f9b24000e0804ea100125880460801ead00084c8086080a0c900862080221d520c000c0801c9900531c8072064fe00024021918001a080002f0f0d3480940804bb302418c8068,
  0x8069c5005d0080480800ef9014a90808c0b71a8002408000490800067d53d11000a1dc52c007a099038000a080095f004374801e08010690747d8800c08243d70008a0802c04e338000a08002e30071dc800c0426e4000c22fc44006608005cf004f6880922206b4000a081e0b3000f00806c08030bf09db7882163e0304056a08000c708000df207619003676cd6400020217b80004080007f03e0108002221dac0022064458000808169330006888058043ff800180a3d8800062982cc00444fd3ec0066aa70f8001e080543b001234801c086cc850001d4801a19b470003c08ec48002215c39c0002cb5250002a080125f185a6480c687aaf000361567b4002208154430001208018080532302b3b080620801bbf1dcc5c80c60806179013520802a9fed2c0048465e8c001e58ee80024c080013d02a6e8853a03f1340154,
  0x8008e104c734806608000fb0782108020080538f0095f0800a4ccfec0038260da40082082414b000078802608011a501b22c809008000a7080016f0ed6f50016080006113cb90808a0a6f80100000c806008001f700ce9480a427470c01566269080004166380000207333400280803c01002a6c80360804207000540808abdf9cc000c080286101875c8006080bf8d0007f8800e247a2c0028080356f001d3480300e5a64004e036f60001e08111a300038480321be180002a05a7b4000a080013312f94880261e09c400280c7a4c0084081aed30000848012161610003008023c90226b080501d9bd0009a0ac6ec02220968d13000018833e08184e70001b4800c0888c4005239e4600020080010f05ebe0805421a61800700800a1f00ba1880120803a5100324c8096080013d0d9398802a081e6b9000654803c605cac004a0253180088a618c8000c,
  0x80229f0212a0800808003fd01beb08060031b10002808025ab000c0080540293e8000208030cb02d9c48048081264100021481cc083514300018c800203deb800ae080060d085dbc8016080000b3b376080303774c000360800161031b548102080a937004bf0848208001610aff848024d8773c00481ce5d4009401f02c004ea01c1000363cde9c004e10000173b46d8806288b3ec0028201edc000217e2b0004008044170225f080262341ac0010080463301589480560805d550003b8802e0f1fa40008081b5e10001ac804008564b300008480260800b9901a540803c0803c890023c8809608d88530000148096080235901cb1080a8c33860002253f814002a16c008008a082392d0009b481ac08006c511c4d484620807ce5010b3880600809c9d0010a8800a0800617052adc800c080890b0004748018080185500636c8042080092f32f11880120800fad001ddc800608015250010088006,
  0x800f7f059988803808038dd009838800a91a07c007e358ae8000808004070c2ed8802403655000520275c4005408096ef003654800680248800268b19fc002e311a90000e3749140060083ddef0001fc80120800151b39ef080ac08098f5003fd8800808001333b4508803078b6a8003408004270045c0805a0800bb904215c8098081fcd5001124806c08035ef005bdc80e412a1ec017e08000c708001150ad94100560805dd70007dc80180801ac900829c8058080346300d32c80480956ac00440ac54400901739d400408167d40072775008000c080049d007380801e080110b00105c815808053ef00766c843c0819ba3000fcc804e08000a7020580801e0596640002080444b009bc0805201a124002c08004bd00556c808409ed2c01c01e312c0014068f84007e2b73680012081156f0002fc803a08001c90c03008084080d7d10005b88042080454100054c802a,
  0x65d9f0002a047c34003c080037100cabc800e6596c80004ab2dc00068080035b0f66b0804e08017b30085fc8058088bb0100009c803e86c7e800120cd7b4013208005d10078208006300034001e1863e80016080038b38055c80427ba3f801dc0a117003b4081f10f00036880a28b7f440088674f1c003e0806cfd01d818814a0807fc90008b480240df4b4001008001eb01932c800e021a6000402afea0000c034308002c12a2100034ae9e58001e081387d000bf480300800b5d03fef4807219e5e800600808b21003d38801e0800dff005904806608d900001e02ff9400cc02bbb40044080227f047d0480ee077358000c6d7670002023a85000360801c27004ef48106084351100034881b6a7ab6403f80801cf3000f2c8036209890002208021fb01830c806267f4a800641568a0000c,
  0x4a3c1400120986d8001e0bc5743000004801608005db00e6d080260804a0f002b0480120c95e00004080010708002b30111a9002c331f00000408000a3021f78814c0a08e004fc1ab3c800180812bbd000b2880180805dd3000408805a2f1aa40042019e3000bc080018d08001cd03350900c008000bf08000d30341a9000608020330296e4803cb3879c0016081b1ff00196880081ff018001209ae940088080095500572480b008003010e702c802808003b904589481100ad89c00123d90f000184394c000220800dc90069cc80360b979000420801655012234800208003771dbf7880640b61c0001e06ba6c005008025b1000eec8076080a129000fd880c0080035f0072d8830201f8c40288080317301c5f480643a7f34003208040a900f99880222dc6e400201279f4001866311c000c082664500085c80520807655004d8880783ec3b800fc7f4b200018,
  0x718e0001ed6cf2c002a080033d00a71080a808016d90012c0805c04b4a800060800fef00374c80167f6e30006c08001bb034668802a03c03c0032085ba3f0001408064080116f0342d88066b2dfc40006080c6a100486080600fe760003c47bea80006080010111c13c805a080103f3bcbf880180800269430248801a043ef4013001eb9400442f653c006ccdc4a401b0048cdc006a7ec3300006080e80f000cb4801e08000b3042138803c08085a3000210803608084130034a4802a08214bb0011d0801e1ffdc400860d2cc802980808b570068288096080dbcb006d44800e080201101d03080280800529010740809202a1040084080009707ac74805e4b4488001484c19000042c8098000228d14c0040080b8c1002f04805a08aca3b00003080540800259018e288038418378001c0802afb033d2080d80800b510157b080ce0ecb04003c,
  0xb691a3000008800499eb500008081306d00064080340800cbb03a878805a080041924149481340800a210042048022080341901ba98800e130474001e2547a000480800ddb208ff083960800f5308374c81c2080099b14626080280a6290002411f0e800501aa4d80028084ac47000048800804d708000a0811a9500158480429dabb0007e290904003807402c000434340400860800641015790806608073c901965480480831ff700022c80161346b800e408000a716faa0803003a20000087e7850007ed4566401a208003b302439080b0058790002e16f35c00540803ca700048c801408022b7005074802808029110066b4828408009590065d482a60ce180003408000ad030be88002671a140006545fd8004e93a5340024245a74012a1a8890006617e59c00422de880008ad4b014003e080195b00fcd08028,
  0x800287005a00800c6fd3c8007a080153d16122480761448280030023898003603d1dc002601d990004808001d32f78e080580892c830000308006095d84002a955a10001e0801e4d0aedbc802a5d5640003e0805e2d003ae4808a044990005808028ed011580800c0800685847698803e07405c0004083d9c700039c80063eb0f8004e081774002004fa1400460d3bf00062080013708001a501725500060921667000020809c0826777000088803c080015b2f68708040080927100de90807a07df14009405dfcc00de6691f8003668360401e608000351d42a0846a051bbc00400800a39a26204801208001f33194888006080029500753c8068038f8400300800a971dedcc801e0ca0d000161a2a0400aa0801b6b001790806408000b308000b53917890050080296f0295488006417a84005201b28800780800449005a78800208131cb00016c8006,
  0xcdc78c004208000b5236270807024b6d0004808002e3018e408050080103f002f208010081081700348080543e3d1800140848a3d0002b080780801da7000c40804c0800e0977cfb880182d4a28004e08011f50d602c801e081195f000de0801208037df06b6ac804a08064490009b88004400fe00020253d20007c08120830023e881400a02e0100000880f618388c001e0800cb500b180809a080145904512c80081b224c013e6a25c0004608006a3009b6480020805411002a108094080068303bf88803015d818000208024df00c10c8138060664000c0836da500046480c6afa450000c03ed5800940804159021db0800608005110104f4800c02ac24001e082491f0000f080723f795c001402ad34000a04a730003008014d50141f0801e08007eb046b0c800208003cb080061700545101f8a955c002e8080eab9001d908094080384b0007f8810e080006d2129c4808a08000c107e348800c,
  0x80470f0354948070b5d0dc00120802291002940808c080059f01c4f88054087a62700008080460801f0f029ea4800e08000251499788034362a90005ace81640068b316940004080092300458480860804061018ef8801e080067f00a43c803a06baa8003c08021e50028508002030a940024ad2f0c000a080a279001050804208058d300048c823408006b912c62485ba178bb000060911540028209d9c00081a6d34001842775c0064658f8c007e080017503e730c00e080de7d000b1480120800d85002ad080040fd038004e29fa8400300498cc002c0809311000d9c801e08005cb5d4df880280bc65800540306c000200802e57000c8080280801ce1002df0825a055da4005208001c100d2d880240f6270003008128a5000630803e0800f17001c34801e0864db90000c8832a0800d7907637c812c080079f6a8e5c80722af868001e08010e709ece4803c,
  0x313e64004808021410c969481300824ddf0000e480240806bbd0167c480480a671c00200805c4d004534800408009350ce46c807ac32f0800280803d8500a0c880b602b58c0010341d24001a08bb0270000388076050ae400c0080017f01106480ea08001190b2ed880680805d190007b8802408023a700d3008022842eec00c00803d3300059480440802f41000c7c80a80809efb005564801c080c635000da480060804bcb004e60805608033eb0033a4805214031000ec0852d2f000068807c080139300e7008026080007102303c80b8080cd51000264824c095cc2900000c80021423b800220800c1100c21c80960812cdf0000d8807e0803ba7064734805602b7f000186962e000761898dc00ce080060d1415c88016080386f0044ac8062b014e800061d2f0c00280800b2d0037748056207920023408020e301b728802205c7fc003e0800137080028d06038900c00e28e801380a2a3f90000088042,
  0x3468fc0026028780004839d0d00078085f68700020080120800ae7005fb4803a0800869137e088024d63e60004aaa21e40036080121d4468a08078042d90001c2d5b68003e08041330021bc807e08001d3012380804002130000c808006cd003d30818c0826a23000268804c0801b3704bfc0806e080664d000cac82bc0f5d9c023a03c6a8014008076f100e4c8802208044bd0009548018080049d01c1dc801407d86c0012097fbcd00002880580813eef0001f88074080580f021460801c1a50c800300801f85097d88801211163c002c0861bfd0000f4803a02c7180044d2cd1000e20800f470c872480ea080b173003bb8802a08005cf002c4c8012080091d0882008002080013d01cc6480c0080063d02bcf4801208016a90cae68806608017a503788c803408727930000cc8008080f971002c84803a080028388f4a0800c080048b1bbbf8801208039dd04761c80d4b3932401e60801ff304d75081c2,
  0x33b358001a0667f400060282f800760802429001f8c80540801db7191d3c800c06072c000e08011390025a0800aa33c8c00fc0802bf90ada0c8032661cf0000a0801b65000834806608005e700c570815e18274400f6080028d007b088100080759101774881c803ec88003eb607f400522add280330080258108d978800c845700002608b372b000014803a080026b6a7f40802a01ea8c00261c59e000160800ef908e7c48008b3f5ac000c6e83040022092523d00001880967f698c00300800a811cc0a4803e082e20d00010080a8084cd0003c260ee80006045b4400160e5b00000e080a76500028480584f08fc021c0801127001bb483e608028810009b080040803ec9028ab88014080266f03ec008076080142f341814802a0800ddb0093c0809c6b07d8002008110c30000f8802408000f17a3b008034100001198767880260800cb900721c8040,
  0x218c68002e0309fc00142ec934004210a590008e15ae0c01144c0e9c01400e9d4400160829b070001e0801801f23000f6080ae710010a4815e08044170031d880042a0540021608006f7002244825a08001b71692208004080051502530880240800d8d007cb0803c076cc8000220188c000c080191b00091c801808001610547fc8018090d9c00d808ad54b00002c820808392d100033c803e0809e6f001720801c0801eef011e08800e0ab1dc0012065c9800a01f46b80110080289f0008c8803a080a3db003ffc8026d36ce80004080010f1785c08014a9c538001608029870017f480306a5c6c00d80817c590003b4800c0801949085a34804a0800511006350803c2e40f803be080016108002ab01cb5501ac1bb50c00ca0801f75000b1080140800035193b68803c0801da50f56f0802a4b85cc000a0800a3d013d88803848f69800520800fd9005ae48006,
  0x149cc00010019aa00020080009d0d11e08012080014b09347c800a0869b2300007880480816f3700022882040827dff000090814c08000b308001f30594e900d608017950033b482d80801d39000ecc80820801ac91727e88020163138004e082b37b00011c801e0c7b800058080004f08000670b13f1000e5fcaac0010086647b00003c80500a6fcc0082170f7000140804f7500b1f880040800761050f40809c0801813049ea8802608076b70029748072c2435802a408001eb01c950802a080010d0116ac805008056f30005b48028080201d000ec4800c08063f50003b4800214b370003a1a1c5400240800125080013702c60500142de2b4002a08001b10165f880960818e8f0001048234082be0700025481da0204b0000a0805cf900813c805620f3b000723dd00c0066081dd9b000dc080160809037002ff4806608304430002b880326c36c4001c070af4005c0252d4002803b3dc006c08006115206ec801a,
  0x8007d3032148813e093d5a500003c84081b2a54003c09fe4c000801d4d4002a0801619006140801e0802a2f021be480060800257058268801ed3ed9c003c080f9fd00052c8018080202d000de4800a0802f29000900801206a20c003e0817a7d0006a08060d77220003408002e782228880261d8dd40004023bec00d2019ec00014083c907000158800c08000ef04b7008028a1b7d000f008005ab01011080bc01eab8004808085a5004388801008006f7044b38802c0801d7d0040308024080aced0004d8800a08000e50229d4802008022750069d481c20933f2d00001082400810e17001f1081500c9470009608231af00129480107f97ac002a08000c736a6b08084197b38027c0802719005cd0800e080edc5004634802e05a07800268e8b0c000a080045d00b3b88068059318002860c79800080885c6f000028800a080004f080080f03a23d00147f4b1c002808000ef08fe44800e,
  0x804e0500b8c0801e0dd5e4001e0253d8000c0d63d000467ae644008c08000fb03370c803c23d41c0166080015d03dbd8802c16a6300034081b4b7000228802c081131d000110804c080321d000d08828408010f10e84508316093edc002408161a1001b24806208002f90093b8800c8647c0001eab9184002208152050000c080181c67700014080042520af8880580800b6f395d78805c08005d179000080842532e80024080f2bf0005f080220394d4002608049ab000d60802e6be9a40048080001f25353c80ae08038d50004f8809e080098f25799c81cc026ff40002080a09d000700806c080050b01b9c8803008529910002f8800a22ccd4002a04626000320806ee3000224806a08000e501f4b88006242a24003c1f9bfc0068080db31000184825e081b4330009c8807c0800313028c208050080047f4593808004734b3800020800e950013fc809a08017630048c080cc,
  0xb33c80004080071f47b1d080aa0800b1b03bbac81ec02da4c001c4ce33c007e0521d001080803d3f00630082280804ab10050d0804230f174000e08a44c70000708042080229f000d34800a05c9b80044081a5930000d0804641c0640014c7409c00481db76c0036080145904e1c080220808a5b00185481bc080017b00cf8481980ee32c0068080c39d00574c80221608c0001a67036c00f0a2d954009008087c700677c800c01a7d4001e086d58003c1331c0001c0245e80042080748d0011ac801a080002523e150800c0800053082c48801004dce800a40802485007610803a08034bb00bbbc80c6080035f0c423081ec082a63d0002588002049d8c00ca029be0000808009f7132b90801e0805897005fa480240dbba4002e06a290000808a4a59000020801205f564003a086b245000048800c080156b000ff0806208013911f283c8096,
  0x802c41001be4802003d544002408001cf08001eb0347a50036080006b087bf0808e08005578caad480363f23b8002a081328f0026348012082d7e7000150805a08018e5058b848074d5d12c00544ef9740024b82c040022283ce00050086fc0b00010081f80801d3f07c75082c40801567051f68801e0802849005a8c80700801669000c84801208026c9005e38805c01e0d000d208029050118548102080ebb1001c48800a057bac00540803ebf0006b480320801733001fd8800402cf400006074ed400080800eed0301ac803002731c000a081d0bd0004b0801e0805eaf0076d4801855ac3400303c2f4c000c0a43ac004e0800dc700b5b080a21de26c001899e7fc0020158984000a08017230073c8801808007cf0035b8809c0800049bfbf808030080fb7d00072080a401bf98006a5df86400a208e440008c0807c6700f39881482bf848003208013ff0a5a34801e,
  0x8004cd080079f00336d00180800ab50c41dc800c080353b0019d48030080031d00c6b482e22111a003b6080008b191fa480120cf0b00028080011945b4c0801e0800a1f029cdc80c202f78000066440d4007e357cb80090656fc800180802417000a18800a7dcd9c001a082c4d10000e0802a593fe4002208b0980018080035900e3e8801a0d6424001206a640004208031a90074b4802a08054c50007a8805e0800373027dec800e0800427003670802e080033502fc34804a09969d5000020800a7d9604001e080033722d79080020805827011c9c805e08000950b2410803808008bf0271a081680801885046ff08016080dc31003ccc80ec0bede400f0080006521ed0480160800c83002940803c0261d800a408008ef54050080ba0800af3003034835a042818002408000c5043e50804c0800133068268801808000f10f523880c6cb8584001e27cc00000cab0bb800063ca2e4003c,
  0x801ef70e1848805402171004aa0800943008d7480520abf18002a2a4f7400601d4fe4002c02e54c000a1661e8002a6f566400f00800c9101620c8012080019127dfe0805cd4700800041a12a0006e092790f00001c812ccd2854007008001150511448018094949500000c802415462c002608b2e29000098802e0813d810001d480084333e4000c0803fdd03d4cc807e05b568005404942001a808000f103b130800c4510c8002a0801567006fb4803808003d700412c800a08000ada7aea080c00804513001fe080e4080051bc5a43881107ed08805d0080397d01392880b808ff025000018801e0802fb301b9fc801430e1c4000a1c27b0003223a904003c093d7a700001c801c160a1c001e0800f6714a1e080442a9178001e06baa400c0763dec0070462dec00248924c4005c079a54002a0802141048958802e,
  0x15d574003a0801c4b0034c8807408018b300388080540800a6f0386488040080010f1517e880920813f550002b4810808040bd00104c824c86b21c00d66757200210247bc000140801a4d00326880300810c6900020880041f5ff0009008000e301c3b0802008000df080023302d5f14016a3743c001e08f5cbf00001880300f91c8002a080eb85000c54802008018f502c53c801006525c007a0276e0008a080d54900508c827a0801591000e58805021dd18003c0800e710245c0804e7db8f400a808006550e8a6c800a080007108002770210c1000c22beb800840211e0002449351800b40b5ef0007a38a66403ea080766901997880182c2768000a080064d00345c800c05913c0026080014b0512008016080042d00ea9c8002021970002808029f303fa80800602573400380806809017114804c08016bd00369c803608001df0800527009c01004a08005d58c3c0c80062841e00024,
  0x8000c502cd4080420bbf6c00e423f17400600819dc900118c801c18e2a4002a0803bd7001488801e080080506861c8024856254003c080074b0427d481f80801ae3050b5c814408001c11829f4826408642910000b4806e0808eb100023080b4ced218000408004a311286080440804c0f0003b8803a0802777000a14800c08011c500285c80300976bc00540806cf5001e24807e080061f0048a88026914264001808003010344848006080503f017a8080b84f1d90001a08005ad04af3c80060800e2f056870801e080799100b33c8004080536300072c804a0cbe88006c01fd60005203c6fc003e080028702150080600805f7b0053c081064bbf34035c23306c00340800b4709923481d00c01aa300000480180802a6d02507c801e080051b0062c880460800d3d046c8c806c080f2650066e4801e08003a9026c28804408000f10486e080640800923037a8880e005db1801000803b3900301880240801d950054f0801a,
  0x8046a9044228801c2c8980001405c248000425a070000608000b506a3bc80420820177000e40803c4ec798000e080283100d45480dc097a45b00002480740b611c035a080226703ba98829a80001401320802cef00a0c0800a08007cd57ed3c8024080de83000744803c2467ec0048080205103b82c805a024678000808f8b8004008001a30091f88092984004009a080096b21fe40805608057a900071c801c080094d0376ec806e080392300218080040800a571af178801a3a6d5c0046080541100328880921788ac00220905e9900003080360800821203b44818804d77c003a087ba004ca08000c70cc99480420dd048001c084f0db000090800c08004bd0662b880120cc0cc00b00dff2400102bed2c00aa0bff0000280839cef0003f080380800cbb44df40801e08002cf083af4801c305eec00383ce73400120816cbb0008688046a818fc00b6,
  0x806faf0004608052080052701bbdc803cd80abc026a0800b5d398370815c0800cf10072488038070f78000a0348840080d52324004c08002337fc11c80ce4e4640008a77c80c0142080a49b001848801e080007fbb7ae4800e080048101ac30800c1887380012433ed400ea080c0470001c0801e08003b31224948012205760000a080670301bc248026080002f053300807208008831023dc8064080154100123c802067766c005808001c10646bc806c0909840014100006710e6f48082756a2000aa08001511f4f3c801c0805e3101f9ec84621000065080007f048f3101760800a97a1260c80a60801a210009d8800e2430640006a874b0004e7b5644000a8bd100000e085306900002c80661f08c8001002cda8000e08b9c4500002c801c08012230e48dc801a08000c701c15080ba7032ec009c0a922c0016250638000601fe240110cbdc34005a,
  0x808c47000ab8801e08005b3047a34802e080024b01f98080149287d8000cc8d5c0002a03bf5c0084060c7400a60800829005898800e0817ac000a25a4d800620800b5d00298480127ece80007cd9b0a800300223c80062080152b01d95c80e8125d9c011a068820007e080597500120c8026080371b00b37882e60841d9100003c8026038800002808006171d517080140803419003c6880480846e8003a210f5400380844fd100032c80b808088d3003954809c0800a7f0d3f14826608115b10002e08034027588004a89f644001c14f22c0002080010702beb8806408079ab000660804e0802a890cb364808023bc34008e080015103c7c8803e080049d03248c80888e51d400a8bd446401382292b4011a0800b478644c8805c13b43000360bb236d000004800c08002a50139ac806608000a301be20804ec0e0cc006c28673c0066,
  0x4bbc4000290cec0008808000291c51b0801e080a60d002904800e1c4398001e0800b8d0086b480280801d9f0188c4808010000593beec4803a081edeb000078803065e518009c1443c0008a080137b02a114802008013690011d4800a08008ef02b87880300309d8007e0800685003e64808c3e9354002a790f900202080038b0577a480122505d8002a0800e5d0407ac8128082e421000424825c08010c90cb184802408010730694ec804a0800239056a5080fa080241900129c80f808002dd011cfc807e566d10008e081d93f0004ec804852cb6c004418ba14000a3accf800020867c6100002c804c0803d790057fc80ae089ba4900003080200800805295870801835a3a0004608014b711bf4480ea082757d000cc08014be2ec80060080028d79b478811e24ad0400c60800fb3028dd0827cbbae3800200801877011288803a06e1e4021208021f10016c0804808055ed023410800c,
  0x803a3100054c80e0139504002e31a14800060800dab0552cc80082fd134008213eb28001477dce0004e0800a67310e3480183e89e4004c0800ffd010554803e01a38000460800b150f4974802603e69800a8a834b803ac1a340000cc085666300004882a60800c9500288c80260443f00090080c27d0071b0800a0801471089eec803e022fa0000608eded700001480184a320c0024c24f34000a080003b233fe8802c3c4810001c080014b0b80f8806e05e2440030081d00f0001cc801215683800181653f80058080132701f33880540803f0d000390800e081458d0003a4800c01e80c0022080b2d30003a8808c080016f033080807e08013910d514c803a0816343000cf0810e0800a8b0035dc8066080e339000528830208000df12e8dc814a080085924c07081ec0c0488000c4512e000280801c2b0e151080620805639001d84804c08001af00b2148018,
  0x99d98900002480a47d05f4004e177190000c5961f80042adcb3c00a0080046316d07c80064867380030509118002a0800d3d1ae0ec80180a2474013810faf400c008000950800419085a6501d4999864020c18755c0006080081500228880840801021004dc080ba08028d50029e480040801ec7064dc48096398c28001a3a6bc4002e08063050004c8806e12b17c000408029e30a551c805ab889f0005088415000540554080094080000708005655be001002008012fd185cc0809c0800665003398800c0ee430001604efcc0062080975b00028080900720a00592080bcb70001a4809603b970000e491e3c00300800b9b3706e480240800419bd808c802e08437050003f080300820a29000450802408003b3323898803c01e210008c03056800180800a39be8218801c0e96100020175ff0006c5569280036087a4670000448004,
  0x800355004cc8801e087afe1000084803c2680d4000e0f8cd8006008007eb6d7ea88018084e727000188808291ceb4004e0801a6910e438801401a3b0009413240801041df0e0000a05967c014003aa8c01c6a146c000140806d0f00de388010080092b020ef8802cc80660000a85404c000608007cd011a0080600810895001440804a5617f4000c2cc054005208178df0005708020a28cb000960801d4b080614803c5fda0400060800151127a008054080069d063b4880408a4518000c0486c000b45558e801da1a8c7400120800c6d005b8080420801ad7002e4481dc0412ac00a009586a700000c82e40815c19002e24801e08002e3074000804608d140b0000248006089d78005c0a68e43000010800c08210f10000888096091212700001c806c56258c00300800b230d7bcc800c027a7c00d0afb2ac0066081bc61000cf0807e,
  0x81b883000134800a01c0c8003e08007ed0028ac804026a4ec003e1dace0000a0800209036bdc80c208008ad0115d880f001a038047a082097500033480700800fb5001a1c801e759a980024079b90009202df7400a819178c003a14cd78001e080855100128480661fe4e0000c1a30b8000e0848a3300022c8072080d655000308800618143c000c08179bf0001cc80221538a0004208008db2cd86480720800e7d0577c880ae0807d3f000e9480c20aa4b3d000008808a019a8c0004d955ac05fa029e98004e60b07c006c080002f0c597c801408002330165bc800a0a4808004a4a8a9c00220800b2307e3c0804a2304d40034080102100b4e4801e0801e07008bc8801a08005d505f924800c080032b00518c804208059bd007ca8800408008e9002130806604a0dc001208011a7026c40807a080f2570005cc802804596c003608000df0317d0803c,
  0x8016d3000fcc80560894e0001608018e50091bc800c082de1b00048c804201e528002a08002ef080079f005a0d001a0815d63000a70800a08004bd0064bc80182b253400023a92280024afc580008208000c53a3af480201a6dd400a80813c0d000a6480b211c658002a0806f9b00056480f064b39c01ecd7ac9c057e038780001809b290003c1b08a800061918dc0028080292100e964801e666b4000140817a13000128800c2125000034081ba4b00010880124a1fb400020583f000100803b2d007bf0803e087b2cb000154801e114838005813987800549ce34000320800871058b04801c0800ceb03438c80901a0d840062080ec6f000f4080780802eb10113908042080cb9f00557c807038a2ac007a019e58002e08039bb00114c800c136dac007a11ecf0003c0800d2d0b19f8804e0802dc50033a48022043ba80026,
  0x3bdf4000c273cd400300def74002a0408e0035808002692384d080bc01d7e800100800745057d9880680864ea9000148810e0818b650023ec80102f534400060800853197580801801bb10000e01d84c000c4e625400360296b00036080187108e07c82f832be0c00020800a630d5e3080a00800d3d00591080120b192400360804177008880803c2c1fa800447dbb80004ec76ccc001608000950271c8805008010c1107a9880220843e47000324805a0800a750a5c60800e0802ff9025e5c80360801980030080083f00854880460f1f2c005c0b0d44007e0805d950009988082082e3f90008dc802c0806c5f00bdd48034080262906af748044123a4c014808032f902e6bc8522080044f00f8b8802c0e828000c0081e3b900050080de08000b508001eb030ced005a027a30001208009490094848082044a4800126376d40050080a463000584804c,
  0x22ca4000c4206b4005a080188f08ea108038080260f000da082a008020c5000aa08022a60a1c00b0080033b047af48016230310008c081da95001618808408038c50114d080280237600006080025f0080ac801408000e508000e9339c1d0046561c60000e164ce400540319040070080008905de1c804826382c001e0800335342210806eaba6340094234f240366080962f00276080180804751000c90828a278a2c01300801b3700087c803e0802e9d011300802a152284000608049730013a0802a09892e9000014802a080046315ced880100805c1d0003a8802c8c8880001c080016f09ba78800e233e04002208068b100b77881820803167006db48022022aa00024080003d085428802c069100009a046d4c001e0801c8d03be5082820c4a4c004208033a100e538803008010af101b08802406a9200044065bd8001c0801b550302a0806608041210503f48014,
  0x81a02d000ad0806a0800119130e84803e0800f430011608030080025f1943808018737630003c0ae0639000008800408016af00a590801478d5580124080059f148020800e3fcbec021c25b6d40010085cd8b00003c80c0080305b00b9048060080021d09030c80b6080001d08006ad0e86c101fe080d99f001144803c0801e8f013c7c80040800a390023c48006080024b195438800808003ad30bb8880ac2d5cd000780801a2307152080361ec5dc000e08000fb080094900e619004236bac400b208004c7024e1080120800e5d00102c800c97b2f40008080062b016774801c087dabb0000cc80840d571400e60240b8005820f178001408004cf1c5dc080280221100132080011511279481520dbba8013e4dabd40022045558002608011d101289c80160304b0003c080031360cca88060082e6c3000618800c08000a308004690382e100060800f5302958c80180800d4f004f4480303450e4005418d8540060,
  0x822315000fb08010c48cf0005a080d9390004d4800608019a900687080aa0815401001984802808000ef025b9c810a08277f30003e8805aa4656401024e63a000424dd134000409ba84002a10e3c0001e0800ac102a06c80de2cd4380062080125309a72c807c0868bd90000fc818e0c83f0001608004c7039da4804a0ac390001e358b1400520800083080f7080b408000951225c8831a080fd0d000c4c803a7f89c00020050380008a1ed45c003c04325c000c084908100019c80220800be100dab880f009fc72100001880543de210001a048d1c009008012af04f2ac803c0833cc1000164801008001df234cb4803e01dc18001c080ecbf0053d0816207266c01dc0750ec002a0a3a20003408000fb01e978804e08002bd26468480cc080030508003b301f50d0168078b340012080020b9fa35080c6080071f0201fc80442dfbb4004c08008531c137c819a,
  0x6a57b0000c08315c7000108806c0801e2b002ca080ba03347400600bc9640026080366d0275e080100800ce301c8c080b408176e30000d8802c080096b328100800c60954800d005a408007401e760000a85f9a4019a054ce80072080939500bca4802a13f8200438080468b0020b0800608119cb000eec801c12dd7c002008003df009e0c800c0c659c001c08016d9015234804808000fb016554807e08003a10042f0802c0800527008d9880820800cc7032724805a0e9d00008410eb8800260815b77001da48046406260001208000a708001a501c585004e91dfa0003c080e5a3000fd8807a0822dcf000154803a0800a6300c780801a062b94001c01e5ac001e080127d009648803001c908005420763000e6080158f043cf482749b4b94007a16acc8007e08065c5018de480521657f8000c080452b014f70804e3968ac001208004cf00be508020,
  0x801aa700bfbc801264635800306bc6780004080079f00ca2080122189f4000c080228500072c803c080010d31407c802408001c90a6a0480262d9598014208010030051548018080095902e08c82a808004bd169aec801c0800071070c5c8006080648d0180f0800c0c5d780026113ac400482c0ccc000408207530001ec808a0800053077d0080500804b1f000620806c08000df10d30881d87dfc2802300805cdd01340880ca06a29c001a08005a70028f0803c0800407142738800c08079ff0004a080be08005bf01a7b480120801273025f80803c03c7f8003008001390320b880140808c2700058080520d686c004a0de66802ac01fc9000ae080020900e1d4803a08000a7080020b019e610026045dac000c08006f700f6a4803a080085305a73880c2081f5fd00171480600804e8500782c81f60827adb00007880b6328f9c00064a1160002e0536040036d313e8012c080178d1de0808018,
  0xdf494000801ced4005e0800061024c90801a0e9ac401da092dc8004e80ef94031e100151f005350800a2560a400242862b400063d73b80008081d3ab000a888040080128f16ebb8807e047724003208002d707b1488162081b713000e2c81ce01dba8001c025ec0008a083afe70001a4803c080202d01e56480300c6834002c4d0504001e2d704000ac028cc800060818f37000b048012081f72d0000a8800e081c41500036480a00467ac00140826aeb0008b48010422634000c083f7ab00003c803c0802ff508e4048036100003534cf6880060802077001914800808001d366d7fc804808001a313a4ac800a08332bd00007880720e65d4003625cc98015008032ad0049088078040518010408009f7070bd080e208001fd08002810087b5003207d52800c608bbefd00003480b8216d2c0062080035b017db8832807e64800b01590f80096,
  0x2f67400460801bc50025388150080b435001098829a08002331cc80c81b2080025f02e8a0800612e594002a029d40000c01ccd800d8080031dd49b5880300fc8d800240682f0003a08001a500b67c801e060f6000d208035e70030e480b40802b310b756480841c554c00087315dc00060dc3900046080d96f00015c8032080090701ee80809c080010108001a500f53900040204c0002a083af2100003c8072080022300abd8804e74c13c0044038554004e3c9fc80046081bf9100075c8098ad348c009a02986800cc0804021000840828202c93400a4521bac002e080064d013c68834a08013ff08880480ac4eee5c007219dda80092d661b40004970164000c08028db0008ac80020800dd3001c0080125cc3e4007208004270a7498805e080089b022bcc801a24df4800180804e2b0004788034080012503db3080361018740024,
  0x80093543d000800c0802fb3000568801251f5cc003c2e32a400400802ff9015b7c803c0803f5f03647480320924d0003c0817077001328801c03c9c000aa57f9ec000c09006d300002c8012ce4f1000e4080014b0589a880480801b4f05efe8814207ccec062c0800a990862fc800408000df020a0c805a08227050000c0801408008590026a88004080119b00b7f080020805c0901315480100788ac000c9e89bc004e2a1278000cd46a6000060803c11028824802c080ada5000a24804208005c90062a8805a0800ceb00ed34806a0800517006a50802c080b111001648809008439b70002c8804601ad3c002608015830019a08040083d6e700012080680810da5000d1080040800fd100469880141e5720001c0803941019de8801e026dcc00303db36c00180fd86c00260801da70027108036084a9c007e09324f7000028807808008ad03a408801c0807a9b00918081da080010d03471c8074,
  0xa9500008408014a1027b28800e37151c020e611ac00080080068399374080160800ae500792c80020215f000161c0c2c001a0879b2300005080280d8720010808003fd0057f08524089558010e05cecc000a11a648003e16667c0060080ef4d004cdc802408dd64001208009ad00787080280806a670007e0800c0818bcb00037880061324140008513fac00600800833003de4801c2a18b4005608502970000688046a16fdc006e3732e00126080179b0301dc803a100001f27b82080143114380040094cac70000188008186478002e080033d0c7a34803c0808c7b00f1d4803c10317c00480558fc005a01bdc802960805e070003bc83582f62d400ae0e11200002af59dc00060828411000410801e0802351079bbc808a080bcd500058080400800cbb006f008030080010d00f1e0801808001cf00d3508012080282101014c8026,
  0x10a20400242ee434006a0800815895b48803c0800b47017160803202231c007019d3dc03680e5e6400220463c80018083565d000048802aafb9fc030208000df01d780804208002a100c814805808002dd0854c480c2081d50d00026880100a0f98007a080025900878c800461d34c001a08038710007a880040839a4f00051080540800a3900274880060800d03006c248012080170f00b71880021afb5400580742ec004e080020b704478800205be2c001608000290a7598804a152eb4000c022b64005a08003fd080062b0097b9004010000b50a60f880f008000494d4948820c08486ef000040838408b8df9000058811a020bac00120884dc7000020805e0800a7f0ccffc804e08028670018d880120836dc0020082899f00008c801c080067901245c8020080438b00049c8034080d8e90034d48020813554003a0801ab10018908020022ff000760803c35003b7c805008019811a90a480e2,
  0x87c13f000034807009fcfaf00000c802c080abdd000374802208007e1009dc880b008522cb000058817ebb3cbc027e42754000283acb30000e080107900ac248012080028d00569080520800b6f00165c80240801ec1002ff48036080197903790880500612e8006c081d2850006e081a836fed001340381c80094080008b0241808018080031d00621080541aa58800320a359400d21cb7a0009c0a7408001c0f0db000060d6224001e08005cf0540a88002080092b00a474801208a0c0f000040809a08025970b628c803e02057000100375f0028408001bb03e3f882220ad87c0036080011517b778803074ba1800100ad658007e42105c001808300f500014480980a5bcc00480829ef30000bc8016080183510faa081d0080170900490080903c72e0000a44169c0020225d54004608003379cf3008056080501b000bcc80220802b99008370800e,
  0x842a6700003c811c081c4930000ac81b401e834025803cc6c01380806a69012b048192080675b0042c080c2428d74000a082338000e97a984000606aa00000a0800425057c848002026138003c080023365b490804e0220fc000c08002bd0098e480ca2f7a0800444a4160004831d2f0011a01d00c00062f8cd000120244040010080354104c35c80120803637004b18802408002390d51e080142cfcd800900809e17005db8804e03d84c000c080b58d00020c80420823095000b20804c08000c708000ef42f3190038080120d0011f880f008001e70416688028080040757f8288302799ba40054116d1c001c1a37fc00027bc9800012080156500460c8066072a7003a606e6c4008606f2680024225350000c0800e1d2268988004bcd750000e0802fd10008a48034080329904bb04801208002230a8498801e45870c002c,
  0x23098c00180800239028b8c802e08000c1026d008056be3ec4013c80802c000e028cc0016805227001ae080477d00651c80060b5068002a0d272c00200312d40012081328f001a30802808003730800517004f810048080bdd1007890803c2d457800301d5ae8001a0800ae50015c48072080103925780080240fce98064221ed64000a080079d21dc20802a081681100036c803012f174001e05d390004e0308ac00140812c6b00018480460800455125220814a43dbec002008014e3001cac800c080079f00b18c8010b5d3ac001e08e1c6b000018803e3cc79c002208131dd000648800608640c0048080042d0114e48060080052900309c801409782c000c08009850ec02c800a08009590332e8800e0f4f7c00040807ca300453c800c073bcc00020800209006cb8807005a8580090082187b000cd8800625bec4006207f838003a,
  0x2e13f4008629188003c037180000401000017601680801208000b303573c8012080010737c338802009201800340adc100060084ffaf000030802c080749b000238801c08000670477c08020461300000abea0ac0030080132d0024cc802a08004b103d8a8800c04b360001201d244006c08008e9036f2480508ee0f4007c08018df000a4482d6080003b355b6080a8080046300b97080020800a3d00233c803a073f6800060a386c0068059d04000608012470a17b08012080094d24ce54801e081619b00287080487cbac0007c08000490799f8822a0816c99000c04800a08007cd009de0808411b938002c23ea80000402e6680008104438004008010e701207880680807655000e4880ac080481d0003c082bada043401300265a400022957d80030042e48004208015830ca52c800a0806e450006f08018080017f2052c080060800b4702055c8014,
  0x3970f802120803d97000df4802e080215f1129988020080051515c508800c0801a0300c3108054080acf1000358800a5474f40038085271b000074802430e65c001608000297d0a90803c019f9800060800a7f001584801401accc002402ce5400820800b9b023268804a01d4f4006a080c8ed0005d0801206a38c003c06fdd40140080149912f6f4860a45c300000208000b51ed7b480160800815002e50803c0349c8001208000fb26bd94800201f69000421c6ba4002e8f75700042080083302a51c8012716fe80038080eaad002278814467cbd00084092205d000028803036a2f800342d5460000c080144d13f1e8801e080348b044c7c801a09c8bc300000880040801b230081f0800208034f1054d7c803c28bd94002e08146a5000ca88072080560f003d148038080153700328c808408000df0800269056765022207eef800109d26d800320802ed3000c5c8064,
  0x802581000de480643cedb40002052dc8000c0a282000ac53f9b800140978e00046097d640068128b84004c08015d7001e0c807408000c5066c74801202afa0005e0800035080005917153500200800d850856f4801855142c002a0bcf20010208003df00520c81fe08000b50800199055ca104980d8af000f00800fb31c1ff0800401b8b8001803b5980012d4ac9c001e0801073122a788020080247f0119a8801c080028d1abbc08014080620900be788052081b593000ad4801208009ad2a2790800eade45c004e7853c800301b1d1800700800f43005ad8806c08001510e2680806e08006d3006f2c802a6380500058080065b004ce080120807217000864800c080229f08954480843c959400da10b238005231d3ac01a44aa3cc02120800833001bc880120800ed10446ec80221a541000b00806be101da10805e080013701992c802667fe380160,
  0x1f1e0c003408525af0000548140ae650c04985a4f9c006609150c3000010800c0fd0d800f4081c5dd000270802a24f5f400542985e40024080003db3004c80440804b2500972480045baa6c001208004a30053e8800c0803bc300b8e0800608013d902bdc480020800709005ff080220257f4003091d49c00ba0800281c24f18802a08020650798248012080142f32da80806e2a1de40004080095507bd5c805a094e18000201f5ec00a608006d9420f1880f28175bc000a0826e9d0000608008080c347008b1080180ea2200040b4ff6000ea7ce60c04ec080047f012f9c818615a038002a5b85f4001e0881e8001803fca80074605080000609b8891000014804e044c0800420805e7500808c8028080229d00df74800e1547180018116f18001030277800320a7aec00180806bbd0057c4804e080017f08001cd00eee90012,
  0x45d11c003e08297800f6080a229002864802a080010d053c188030080402103cd48803a04e384003c0800b9b12e8bc81140813843001e6c804a02702000100800269007200825eb970e4001812b1cc000871e0fc0066081a69b0004a8805e08025730025a4806602535001ca14a3ec000608009eb0231108010080e84f0013b0801e08097a5001374806e080036d00566880967403740046080015b031920831e08002dd15b91c80180801ac9000b348020035fe40006470c48001e0451b40160a7322c000803d25c003ac15a3800180807db7001908804e08020b108d234800818767c00460800edb15738080901493a000267b965c0018671594001e21a108003a08015cd06a7f4802a0801f99001260800e080d7570041bc800c0800dd30049fc801e08046090066d0809a080431f01e54c80c60c5e50006e08028750274cc8114080028d0222ac80cc,
  0x38fd9c000e42bdd00018080051b01ada0801e08021590405bc8024080150502bd9c80060244f0006c0df47801d20bd8ac002419f1f4026c088995700008c803628cec8009a02f0f4019a4605e00028154ad00060081f435000cf0801ab05234001e0801feb004f608030083543b000200800a218b5c002008e3a0100001480181f8c5c004c050d84008608014212b692880ae11cc8c00360961fd1000010801c08cc5800683561e8002408044a500f8c080280886d010000f0802c019d080028080005908003b90c8c29001e080013984714c8240032b2c01f40797d40262080006708000a70e3b2100f2080259f0009bc80100b6b8c0018080139d07ff5c802a0800943003348802c080051119328080180800905b856d080123a172c001e01d470001c4a50c8004a0803ec900169c8042081ec4f0004a0801808070c701a5f0803a9d77cc000c,
  0x8088ed00030c80082b171400185b88d4000608000e930e8c0805402b198004c0800685004f80802a0807603004a4c80140800fa3151c2480960800493a34378800c0804b770007c0801e0803b59010afc80962869a800300803c17026f9880406a153800780800443028ae880540b7d20000206f37400dc080ea2f0006cc825a08156bf0000d0808843e7e0010a7a908c00781479bc02380808b130044948146080276b0048208060cfb4200064080003b080085903cdc90006c144cc0020080258d01a534803a01d178001e33a1940014a08764003a01a4c0002a14616c00aa080002508001252799f9008e02049c001a798f9800c09ebfd80058253ff80084080048b005cd0805a0800ed50924b4803e0a6d200096080d217000674822630352801f20800a75176484801e08010512a3bb8804a43a37400645547fc003c08254d700093c8024,
  0xaeccc005a080a0bd000a5080802eb310031c080042700f88880a802cf28009e080268300355c802a03cad8000c08277eb000760801808003a901975080180650000012c8800c003c528e9c001e07866800524ae92c021e0807a230003b881c6020ba40024080aa57005304804a0802f6f01742080109b364000260ec3d4001602e4b8005a0818b9f00105c80121e0510004e08000df0104dc80140800e6b0d72e4803c08026650066bc803c0800427008944809008133c30002a48018047da4005a080028d0066888022c6303c04ce1921c801e65e143c000c03eb5c0008081923700188c804c0804a8900117c802608001b1009a00803c0bb0e80174183820004c08017ff1bb3b8802cd16770000408077cf000228802052997800180825d7b0001788054080129702bb7080460800e1d017dfc800208001c9169400800c080614b00da0880ee,
  0x1fef00012863cdc0042080044f00a3f88254113b40041208012b502622c8122d33b88000603322c002a22d378001e08021e905a33480126553b800420a2f2c002e0800371044ef8800c080122b017ee0802008018f5016e20800408e24800240800f31000f90801a0a10cc0012134ba8006a08000e502b74c80180987a87000024805cb1056c004006c5dc00600800acf025bfc803c0800283029bbc80360800ad9b809388024080040f22ad3080901c1eb0004a080229f0016dc80ba01f3280054034ac0016e080a64900084480fa680a30001863da4000c00800175016440809eda3764000c0800c61003aac80b802037c018c0800f4f04581c808a08035e700051080380bede0001208010bb000ecc804c094fa4003e080016708005ad015ba9002860556800b40800185019d70800208b1cc5000034802433cb5c0042080143302e0a0802e,
  0xc4a2f8000207ed6c0010752a9c003608001bb0789188036091224002c0805675002cb48016080059f051648801808001fd0dc7b88024c9dbc000360e9c34003c08003ad16055480540805fcf001344808c05bcc4008a0800ce501aba880ea08dd0c003a08183b9002340800202864c001202b4d8005209d642f00000c80180802e03024d44807208007cf020fa0803c080308500097880c60961a402ac08c8ec01f406531400220800959007b78803c026fa0005613913c001236841000100820b00048b351a0002008c03e3000020808841199000242508d8000e093b72500001c802a0802327000c08803606ce5c00040c026400e0090a7c700004c80b423564c000601e25000c40801b9d000858801a0b5c8400283871ec000c080033501785c801a2a9538002a08000dfb1146c80160e686800e4,
  0x801ebb000c24802008013d9096e24805a0801f0f02b07080640801f97023c58805a22ae5c002c080101f002d7c80246f1db400904a57fc0018080020b01253c801e080b6b1003088800c08004490059b0803408000ef00ec888012081f4710004ec81080b49e4004a080dd35006700800a08341870007ec80b0080281f0030bc80940801693001944801228dac0004815aa70008c1ce27800e8080138b088b488042058c8c0026a46b8800a208012370f18c4812c0804a5d000d3481b6082b5b50009d0801008ff88100003080120801e8f001b0c806e080783d00421083000820281000eb081b6089eb2100002c8036090328000c06aa60000408011a5019728800c0803bf500834080180252f0001802b620000657395400360800f470080b880480fade800b4080616f023910802c0802a6d004318804e06b284017e04c50000420805e3900459c802a19a1a8004208023ad00a4f48036,
  0x8b8c970000b4803008e7dc005a05ce08000e123c44004801e86c00c442f93c00c26fe7a0003c0805f65012c98805a0804459003fa48064080003b08001f7375e0500540800a670e499c80060824be1000288806c06d0e0001a08bd04900001c805261c5d800721974e400420801ac901f4a08168045150015808000e505fc2080060963d4000a0800125152e8080a20803121003b3480120800443317ce88014019870005208078a1000bc4825a335278000a6aaae4001e45457800b05acc38001c329730007e08010690bac54800e163d78000a01d6ac00840bab1c00320800b6f003db880900a61dc70000088072037664004608000bf08000fb01285900b4080088301b42080020804d330092cc802a665398004e0f385402f80835c03000564801e159f00009e0802441000a348204080e2d30001dc80d6080055101b45080540974b80042,
  0xa651fc04d40802ccb001e7480820b9598000e052a3c003a08019db00ba1880d206a284002a0812af9001c50801a08000b3080065502554d0022080e8a9003768808a0800da32dc8dc80180809829001e84806c080696b0036fc8024080041b164ab4808404e1ec00300813531002c9480020800f5b0020a8802a0fa90c000ac48180002008018c7002740800a08f780d00005480300800649002ed4800808000ef02e61c800a02ed880026092fe8d00002c803408657400540800293080035b0068950012221568004408072a30028a080a002c6a0001e080167509699c80142b573c00220837e3b00004880240c8370008c080470500ff2880840a9450008208000530b6bec80960800de700b460800808a645700005080760805e07004fa480ea08659c900003080c008044ad00b79080360804a0f00a11c80681fe77c00f610ccd80108ad9de8001c080095f03b6a080120804e35019eb4800c2b36bc003c,
  0x8012471079d0824608625030001148038089955300002c816008000b508000c77e660d01c2080dccf00429080202f6d70000c03a8c800300809cbb008bb880300800f43002468804e080483d01ab34800a160ea800140800b3f4c83a080041259e800980802ba900c27880b808055b7001908800e08056e700083c80460800b6f04d7908048025500001e0803d7900048c80ea080028708004ff014a9101740807ced003f48802608141d9000ae480ae0820ec30004a080a0086f7c9000060817c04a1380096082701900030480520803cc7003bb88062080006d05a7cc805a050420003421f0a8001a08005db4044bc8004080491f03bfac8068095e04009031a2dc0012080016f0212c8802808002dd068088800c08009ad0024c080c0080001f080002f31ee4100a4072d28000a420f8400ba080031300ecd0801a08018770184ac80540803b3900415c80603f6664003a0804eaf0209a080060804eb30196d480060803d37000bb8806c06a7100086,
  0x8003c7094de880f0384738005c313df0004e080044500ed74803408006552c8c74807adb7e9801f608009f778df74833820116c001818d90c004e081cfa300163080300c98300010065790006c0800ce515cd08801e02f2bc007e0815c1900012080240c3cd8002476f890001408076c3001ec8802804e5e8005c081a99f0005e0807e0808c1d0002cc80281fcd940002021bb00082aa67fc0002080011912f8d880460b3a84004208000350f175880ea027e64000208014d506db20803604a65c00540802659007d5482c444c0b4013e0800151015c08808e08000ef04f86c803c08002412d35348014a233d40052080025714cbf880205aa0d8007e24e3fc000408373c0062081576d00272080be5ddb8401460806ac1002de8803c08001cf008e60806a3b198400122a1cf8004250cdfc001e0ae52801ec,
  0x8003ad01e3b480b408ba94028a551c6800068d16f400a608000430fd3b08026322f5400160800985060558803803dc48003a15671401802d6d8c022274ce50002c7bba5800640800fd3002190806033561000180800b5d04ba80803008008cb0cc7e0800211d6640070080346900045c8008080124702e72480665b35200018097f100036080026b472384802a0316d000040801a7b000dc8807408001b792a280800a0805deb001a94808c1863040036041f48001e0800a9f0f0f5c802e080025720d570805a08013df0788f48242031118022e0766c40216080059f0362b08006080ada1000f8c802208001df0234c0800e083998f0004e48016080003b0800101227569005a39d2e400363b37180068cbb7a8001e163f6c006a032958002c08eae00006080202900cdc4801c06a9d4007e07a9a0000c08032ed007e188030,
  0xacc039000008800c0801a0509cf40801c082248000608001250464f4800612cc30004e35c19c001a9c18e0018408f058016a0801e950dc1b4826804284c005c67823c012a08010c1043a5880265c613400408674a4003036171c0020081ad170005bc8010080480b0044dc80ba080179f0088388008080071f04cad880106497880048021d68001408085d5009380800a0803ec9038f04804e0803fcd000750803808875d500002080400730e001be080c371000d4c805408093dd00558480366a16b00264080207d05e4f8802208002a125fee48036080015d18181880740802173045910827c0b4688002202d984000c08001bb0c9e6480660800751003c30801a1a5afc0060659e84009c08002f91980d4801e080144d0111e8803a0800de7014c34800e0809c11000728804c080025912dbc080362c7e4c001205b770001e08000bf01c854806644a2b800d2,
  0x9a96700070080022339f3f0805c210ec803de36565c0034979284001863ae6c005006398c002208002dd0cae008024143898008cbe0120002e0801de100219c8060080233307f4048044080949f00ca24824a055ab80050083f22f00044880280800d2100af6880360281dc000c081573d0004ec80ae0805c87021648801a0801951004b14800c06538c0016080016f015ba08074080002508002bd18e9a9002808005c90813a88036080ec4d000cfc801ea998c0001a0805cc9000b2c80cc08012290014bc80765986f801a608004eb00462482e8024c1c001082e60c0038080003d050adc805808028130e01e48042088bdd1000048801a552fbc001cd1661c002a043788000c082f695000990802a07bf24000805d9a4001208437930002a8810e0800239b9369c814209bd18008a0800059080011b15c69d000e082842f000638807645669c00080c4bbc0012,
  0x7a1940006084f963000298802e0800713022a34804a0a8fb800e80800a49bd1cf880c2080300d082d44802ecacf3800d4080e17f00100080600f7f40031208003c700cc8c81ea05c748007e080298f005b2c80b63262a0002e08008ad0021e480420800611004e00803608095cf00b37c801e13e9780054708750001203dbe400625208980090080ad5f0017c88048075d1800060800a931eb284802808002515603c4800208001f7030128801c0806d3f00078080aa415f3c004e6537d0002e1f134c00da14a6800064a41c7800f208002e3051b8480540806a69007fb4807202bcb8006a08002cf00617481e003f15c002a08006651c5de0802c0828aab0002c8804c034cb000200a33677000010800a025d1c00b6080013708001f30fec5100ee08011fb006a4481042d040c002a037358000a5a12e400320825c430001008010081551b0001e08008,
  0x53646c00020800029080013d179af90004025ec000e018a00000880800035080020b4ed8f101b8056080007e080083f14d41c8034080a8e50023ac802608001df009a1080d6080dcc700017480540801a3f0d8eac801e4c6740009c08025f70010c8803c03531000a4021c98002808000ad080011b0b167900060d29e400c60800209080024100792100300801529001e0080540802ae30492d8800e0800c071d5f64800662b270002e0801a69144bdc807a08092030004a0803c080503f002db8804203ddd40010059e8c001a08003f108a890811220906400c608018e5188fa0848822bbf00070324bd001c2083412700009c8006027060002003a4e0003c080010708006d301cec900063429a40010080098907e78c8006080059f051f9080360800935063c0c8006081f2af000168800e0b38ac0082023ce8006e051d34002e0538e0008a08000170800107264ead0098722fcc000c08021c0078,
  0x6559000280f7bc000200803f41056200800c080032b02688880a61834a400020b676b100000880880ee87800600aa47800060800515002d3c804abf267800220a8c54008c08005cbcdaf848010081e9770002f48038084bb0b00008c804608063d90089d0800e0fff1c00420800611032d708064080001f08a408834a080015d05a3a4803c05efe4003a080fe4d00025880120801085004914802a080138708acf08078080274d0050a082de0808357001804809c08028810042f48036080030508003f501660100040808ac70001f8800c9de360003c08000611967e880d40803e0501f240804c076b4800503437d8006a77b3440036080edbb000408802008908b1000028801608001fd04908c8096107c1000209af070007208007db055f248004929994004e019848007808007610147a8806c2eba200002080055108006b900323d0082080029308003df017689005408018b31d6a3080e00800377d712508172,
  0x1409e400a25ed6480040080055d007ed882400817a010004388020038e18008809ac380018081703500040880080801d8900a7088078080015d2220b8805208001df10c08c80a2080028700a4a0802c2a1a68001e05011c000a08a7b3f0000d8805aa7604c001e0803341050f88801a079bc400b804c40403cc428fc4003010000118ea514803c1515b4004a07f2e0001e08192470010248012080056507864080361713ac000603b308005408038d50012e0801853eed0016c0803f7d043098800c080183b01ce008272225ac4006401fbe4003208006a10a2850800a8130e4002004930c000612d5d0006009d5091000010802e396da400a404001c001e08017e11781f0813c19af28006c08003f11241a0806608036af012f0c803cc2f4fc00121332a80048abac9800088a5f780004080026b08002bd03e4310080,
  0x196440001a0817f350000a4801803269c002e08014330d560080240784f80018080472f008a78800e0800a3d1df03c8058d4268c002608006d300413080180d694000ca0e9d0c00620fc1580070080183700c0d885ae1b2f6c002a080020b0d9508801c08000ef0800151016ce100020802c570535fc800a080280d0777188032081659500058c80e4080134501529c8016080006b028d70800c04fba80044080038b05a19080640801d21186348805c080413f0086f0802e080ff0700174c810a080005302e520802808c79000bcafa5d8001c08000b55ac8a0804e0860d550000cc80322e286000040a8b58003e084c73b0001fc80e223683800c003b058001a04b34400f60275a8013c1a25c000b4080215b004a88816a177c3401540800757002a5480260800f07006a90803a0258fc0002340af8000c1acf00004e0800be9004de4801608000a7016ae88056,
  0x8839a70000848086073ea000ca0801b5503d194832ca5c08c000a080010709b520808c101a980070087b15d00004880321711240024080247900ba7c80300835ab500029c8070595074016846e3e402d82067a4002e04b42000060800209046014801e0c9978000cab0f0000320800d3d0028e4805a01d428000c0802225009230801205b6040060080183b00096480285aaaf4002008171df0003d4803611cbd0004e080017500ca0c80be080014b08001991a23c9011028047800d208071690090148376080119b01b82880540808f65001080801808007c903a0b0803c03fb58004a08000ef10b6dc8030080003b08002390daad5006c08c8bd9000044803c111ea4004c08031610549e480308628e400c60812ac10000f080265ee0c400100286d40038081c4b30017d4801c086836f000024805a0800c5f001bd8808c081d93f0000d080160805d1900b78480480bce74005a,
  0x3bdd8002c081263b000850800408086f50002e8801401ef200030080178d00e74080280800107127b90800e047014007e3f7118008a5095cc004c021eac000608006a3002ee0804a0aabdc00540800653005bfc804208030b900112081b6087e27100001c81fe0c81980016028fec001202887800020933d4d0000348024080038f052e2c80300800e5d024a4c8034060c0c004e080519700139880204b1d380028649218001e20baac00480802345010d7c8080081fee3000e2480b408043390003ac81cc08004e115174c81d4587bbc007a019780001808031190023b08006163834008a37c570007c0487980048080037338d4c881143d608000d40859d800288183e80056080102b540e8c8138080025f0ed6d4805208001f3ac4b98801a0800fa32773cc8054080116920893c802a021e4800220dce84001a0957a000fa,
  0x2dfabc000c08553090001a4804a251fc800360800b9b01ea24805e034470003808032cf0012a080062bb17c004e082aa2d0000688012255f1c006c0241540052080011908001911e967900e67c282400660800edb1f57408016080349d0006e482122ce330029a080b8f90001f480ee080b00500042080ec08001c90b10e880100801b3102f14880da080160905f49480060801bd70f72e88006090fb6d00001480041291ec004208000ef080025701617100140f318800a008078e50007f880840800fa30163e0808c08050e30013a8804eaef6dc003c13d15c00342924f400d40800f29001c4c8028080700f00026480c608049e7009d38820008023c900488880be0f8bd40072080410b040818815e0f3ac4005e08006110790b08006080150b001e24801a4e7750001c080133740f42881a02b96d801125d467400081be37400820800607003fc0801e08096fb00443480a841925c0006,
  0x11655c004e080f293000150802c1a360801540801a2f002910801408024b508fe18824410000b37ce96080081ce350007c08c767b000018802408000d301bb70818008002810e8230819a0801bc5000e8c80060b9230005402ce7800420806ccb01327c805208000830fdf80800208039bb006c7480600810c330027ec80de2e9700009403eaa8001208000430b136c801403905c000a0800935014e98801408099cd000490806404c09800248da5c0002c37b308031c0b7d5000fe021364005e0228d800065d009c0014025fdc001008001d303e43c8044081d0230004f48006160070006603929c005e080023b07fde8801a08047bf008944802207f950007406a79800b80800b2305398882940800f6b0065108060080154900a9b08012080125f00678c803c03f45c00860811489000268806603e854006a080008908000e502c629000808006070f32f8800a,
  0x2b17c00b4380000364a404c01813c59c000c0800851006dd4800e0802b6d0007a0800c08059db003638803a4af0ac005a100ce000ce080146f002ccc804e2d48380046413c9400f8334b2c00300b99fc002a04c798007008958ed000018807447765000d60b2b84007e3f9588010e080008b5745b482820810d80008080011908001a51b9449000602a5a400100800d554fbb0480200804b4300160c80d019baa4006e084c10029e22149c00022c7670000a13b8c400140803079000e14801e0823f930000b8808a5a82b40072081284d000e80808a08378ef00007c803c0800d03082e1c80123a4f30000a08003fd310c2c802a084a02f00004880781ea428000c80a960000e0249c4001e3426f8000c66bcf000400303300030235950007e05e2fc00cc0cc5f4006e10ca60003a,
  0x100001708000a74e8a49024c57f6c001980f20100002080011500ccec8028080024b08003b901110d006208000e301ef888018a54748005811c628000c035b80001a2ae2f4002a710db8000c0252a0002a0813621000304806408052db00174c80ec0800a63006be48052080f96d0003a8829a4b1ca40014080c51d001dbc805a08019b1072818800c08022bd095060801808002e70c5d108006d368dc007c08001850313d48030080009503f5c4806e080a625001b7080c40800509177fa880cc056c10001a25db94003c080024b00d3dc802e08057a10102d8800e08527ff0000d480340806c9b0156e4805a0800685006bd0828a0802395006464805408004690f9adc803601e1d80018080100f00ecd8827c01a800001e5183fc00043d7d3c002a0800ffb00eec880a4080006b08001f704a8a100223b0cc4000808893d100008c803002cc440040060924000c06bc94004e076ff80006,
  0x39e7003ea08fca6f00003c803e33032000b420c97800128b179400283e9d9c00121f596000a2d3fa040050080392900ca1c80520e95c800140ebd90004e081fd41000154807201a210021c08019b500375880bac5b354002803c384001e1001580008080a2af0005d880100900180018083965b0000d88020080006b1c0c7880a808016d9012c5880280800133024a38800c4212600008046670006a0804289000d4480baa65d3801340571a0013c081db7f0001388176083de6100016481140808c270050a4806c0835a6500014c808208000c5080011b0290890042049c74002004b6040004078e7c009002393400240800e35001ca4801a0808587000410800a080028303bb1480301c8b4c00de05532001f8080017500c27080600368d0000e0808e510025f4805a0c2c20007808000bf038cb080a83600200064,
  0x27bae0008e02ed4c004e0800a930c35b8803c5cf010002c0800665192a78802408053fb005ef0803c044248000c08000e9d735c080040801a23011fe88018039ac800320be4fc0072080029302d4c0800610858c00ca080040f0af320820c080095f4558888036b90dec002819c7ac001e69b91000c20801105000d1c802458f604057408186590014f4806e080132d060e80800402b7b80002d53af400120800989003590800a08024b501b144802a080021d211a888054080094301bfc08054080019902eae880140808b910006b080220807b55000b4c800204cd68002e25ee6400e608006d34d0800812a08004a3278964801808008bd0029c480260801aab064ff0802a0845bab0000bc801c080113900bbbc80129eec800024031338002602b874003c0803bff00c26c802e080005379dec8802c215ec0000c08005651ea498802836bc88003601b66c001e,
  0x8192af0003788014080300d025f60800408018d9018888802608004ff09d27480301c9ad40064080b141000a44805a08017770039f080060ab51c000e08006df003d58800a082b685000054803c080005908003fb082ced0018080608500174c80c008002ef04c704804e89d7b002d85bb940005402f57801900b0e0800d20214a40006080c6cb00601880980894ad10000e8804608035c30009b480f87d5ec400fa083fc67000528801408337d5000280804eb2913c0034196734006e301060000c080341b0013b880701cd9e8002429b9e000180801565000db0800e13b2cc00400830109000054801a0c0e60000c080871d00039880120824767000c5c80420801849006ee0800a08001d3044e14806c080091d52f704839805730400c62cf7b8034c0801fff0877e0802404b5280030507348000c08041650500a0803208001373c56a480120801b730008f88022080f08f0001d4801a,
  0xa40750000c2dfda80004080028d336330801401d7280016080072702880c800c0800c5f102abc800208001b10ab020801c01bc48000608009f506bc3480a40e1f4c01060804fdb00076883bc080015d0139708108080017b080024b04b081005808004190086d080300800ce3006db0800808001e701d9e08024084a7eb000098807c08011fb00f72080420801ca30022bc806c020f7c006008013ed01be9480540800edb00e16c8012080004f08000c50541c9002a080173300630c80080f7c9c002aba7580000c0545480076080461300ba6c80f82ab96c001e080016f00c710805e08004070111cc80080448fc01423f4b000108080dc310037b08074080058100cb7881780b32680050080a24d000c0880463725940030082ce150007ec80920807fb500bc08840c0800c91021ed080081a38400004080644f005e08803801fc88001805f098000c0804ec102c980806c082e3df000968810e081bbc00e2,
  0x8019450008e8806808043bd02b708851a08006a300e40c8072080036d18d950803c266bf8000e1951fc0046061d7000201a2ed00084114698003a2a491400023313300006123ecc00220800047080006d13b0c1005608190f70001c480280838807000324812e08024cd119108814a0427fc000c0800f29011dd4801c0815cb5000a8c800c08004c70ed2dc806e10bb90008e080e43b000174800e2189f8002808110f5000f188006d85094000845b23c00b297e258001e080248500065480b60909e000100e55c00060074a00003810ddd00040080848b0021308074080013d181618837c08002b308002dd00d53100ce0b15b400b408015111f385c800a0dcf08002a080006108000b305a745003e08099290006f8807e077a5c000a029178001e080b4950012b4807e4a9100006270aa1400d06ce1fc008004303400101331dc0026,
  0x80fd0d0004ec80180801a170046d4806c081e75700042c806e0803f5f01e9b8804e94415c0064164bbc004a69fbc00046346284008a080028100a9e0801a080ea4d0002848042082922b0004488040044f88003809cd749000008804e31a8dc00580801357024f5481bc0800e8f035664806e023d0800765e6cec01be35711000ca0801ae3175b9c804413660c042a08000890495008038088c075000050805e08040eb0540e4801a08020e7011c60805a080111505fe248016b8d6400050235d60002e080a2290034d48038931f9c006008211b7000104801c02db4c003c01f254001a0810f03000770800a084a6ef000114809c08b081300003c803276840000760801b410bdabc80d2059d90006008001cf078cf0801428826800426d3db400be080121f1481888086080020908003b900832500a80806c3500393480b208d5b8001408004490114e08034088a65f0001088030,
  0x4ff074003c0c73bc00620800089444268810602fcc4013a09fc98004e58e93400121d4bd8003002f76800040847f83000120802498b2a80014080134f188d108022081b565000534801e05c310005a2b31dc000890a6dc005e080002f080003b2ffe5100a80815d31001260801a66422c005a036848007008009a300430881765a507401e008004452054d4812c08014330184dc8006217028005e08efd400e001d2c4003c1333c400460a4f28001e083111700009c80480e4e1c00180f2ed400560800ddb022060800a08007b5a5abcc806610000c506fd80806c0800f07053e08802008000e308003df0122a9008e26c7cc0008023444003c0800be1001a7480b208000ad080020b03d861007208000ef08005f301203d0096084b803000030809e0801931003bfc801c04d904011a08025730796c883e408002f9145c2080140be0e80024093f70006a,
  0x8029c300bde480061a2968008c0800cf10e6240805206a3ec002c08065b900b32c802202fb800014569d380072413aa401741471cc037e63685000e8080b3270003c0802c08004bd00d5b8808204713c00360801e25001638800c5614e0002a0232140038081c5130003648070080289f00c33c8176080044fa6f0f0804015e2b00032080469d0003dc811879c3ec000e0b58e0002808000e916f23080140817d19000128802408018d90090a0804608005db273bdc8018c7baa40074080042500dc34801608016ed000e10806e0de2ec003408021dd001b24802083894c0072086014f0000e8800a318714007a203aa000700800233007a4080480a9ef0004a0801d8700641c801608007130ca53080260802b1300734c8096082466b000b08801608000a701926c803c08000252a3d5c801475c5ec00a8080025908ec34802e080002908000f15a7e0100303bd1e0004e,
  0x3ae868006403315001a604ef740112083a68b00018080202713c0006c08196f3000548806408022a30017a0801e1a705400660859f8003608017bf000b94801e181b300014088bcdf0000f88030271628009c01d750005e0822a1d00027c80ce0800833014218837e073864015a080aac50003a8802a2d6c0c001408005f300256c80280800293498c0c800e08005bf205cc080580800bdd0a7430800c0803401027258801a0f9434000a08076df00843080861cc4fc00040800923003d8c808c04cd3c001617eb480084089c7000480806caf00f540806202b8ac00be0802a5f02f4008014080af990001e880f60804109002894804804d83c0120026c9c036a08036d101d118801e1b210c0026080006508001f302d641000403f85800300cb8080014080127100c9508010081348d00183081b80800943007d608010080018d0208808008081003f000ef08046,
  0x43fbc000c02e95c00440d3dec000a1975f8003203212c000c08015f7031dec80a806fd9c001e08004d557d0f08004aa5b480044081b7bb0005808052081b2050000fc800e08127f700214080181c37b000ac08038c50159d880680d32b8019e08031ed0007c4806608003a16a8460801008a840003c04a808007208017b91fc95c80b05ca9a4057c066b44000608000b3014780800401e0180006080397900de6c805a081e2570000788008120038000c671dd00004abb1a80012081560700299480c008006a10ce1fc805408009a3006b4c8006058b90003208029a1001da48076080305900e3a0800c03d2d8008c574c9000240815a210000c8804e02843c00de080d50d00019080340e45580006d2042c035c58fd840052080005908000e5045241008c0b21d800162bcb2400422689680048080006d0263b88098,
  0x8d9c94000403be74002605c150003021ad9000ea084ca290002fc809008f5a8900004c805201a7480018025e4800180800713009b5880540800ec30ba510802ab9bb540086022c1000541323c8001c08003590096f08030082e3000540d594800f8081741900066880820a1d24008c1dcb94035a080222b130b08820a083f0c100008c80362fe71800460803ff101eaa480240800b2955adfc800c04cb0c00501f0bf400280928db300000c808a11b45800480802267008ce880305ab0b80026b2592c0072081cf370007788052019d1c00263c7ee80016c58e84002c618f34001854da3c002808104bf00246c807e08010c9027be8809209e42c005e9ed4f802ac0800dcd0074d083c801d9c0003c0800a8507505880220817beb00009c8008080d62d00581c803408003b31d265c8012815d18004e,
  0xf2f100026080c461000b5c8010080004f04fb6c8156597c480228238de800249f2b2001b8080006d080010d1030d1000c3a3dd8005a024464006c08001cf019ffc80b80801c7316a84480563904d0003608005d5003314803a4e8310004a05b19c01680377d4003a11bb1800140801867000c1080120800e950157fc802a080b3a50002688010369bb80098080374f014d98800a080133724741c805c01e1b402fe2e53c0000e6dbae4000a295a70006c0805b67014118803c0800d8d00a140801208003c71164fc800205a1b80090095048000416e0300048080002f16bde080023dfd8c001c08001b10128f48138094bc2b000024824c03db6c003e086edad000020808401b398001e01ad8c0022082d5330000d8803817828800427d39bc003cdb518c00a206206800160803cf7001704802c08015b500be3480c0,
  0x82fabb0001bc804e0801de10008b88078480228005cb6234000d80b14900028044340001e0386940032a7b8e00048080f637000d90802e3b73fc00720850abb000030800c2614f80006064bcc00140806737002c9c80700800b150aaa6c805c07ace400464a2920002c0801fd30091d880162c658c000c516f84003e2efe580010080040f009df8800c0802c39012090800808000491c8e00802208013491c4604807e0806f2f0003c0805a055cbc000c080011903ae0c80e408029ab03a6ec819856571c02580800fd100432c825435d91c0010080025706d68c80200800185080035501519d0028080c6970028d4802608007cd0fad4880546b9c00006008299c9000140803008001f3080020b00dae10042080503f0016c4806a0800607019ed8806e19330400165f7d800056080015d00f944807c5fbdac003c02c7e4001a0b6690000c0801efd01bb988004,
  0x8017b902edcc801e3638b00028d5b82000062d357c000e02c31800b40800d69006dd0805a081306d000a6c80fa08025130056e8800621f24c008404cb6c0044c50434000a0800ef912b7a880ce080116913ace4802e8eddc0007a08d56c0016080018501722082a60800c9586285484583d63040012045a00002e08007092bffec80140807eb9000254800c080f4a300076c800403a62c00120801f67042be880420f7b6c003e080004908001071c9149000a2cc964002a0fd050002408000830f3d38802c031f9000661f4c9c0028080095900878480620800d0f609fd08034080037102d198801408005d504154082340819bfb0005f88054cff770009476eeb80152460934037e08001af0637d880121519cc0046080dc990026e8801e08006a100ea248090089ee4b000024805a080142100f2b88054080e3d100018080240806d7b009078800807b2680052,
  0x802b5502a1f0808821b220018805ef10036ab72fc40044080060d0059fc800c100001f15e7c4802e08000350783c08002445f24000a087092d000198803808043f9000d788052080346900155480120800151080016f18a8910038082fb0f00008080540800c250ee6b880340800aa90c8910802a17022c000c12db3c0014081adeb0003ec808a080854f0001e88064080065b004500814a0800fb312b7e4803811f384007c0817e310002dc81e208029830028c080460829767000a7480962de3e8024c5ae490007801e600003008001df08003fd02e4a1024e0800b2318a31c8018ca97cc003008020e7000e0c801c080122b00e8bc802609de70002803c120003c0830b210000a88036b4ca74004408064db006dc48012020590000693ed2c004e0802ac502b3e8827c0804b590018d080a208992c000c0b7934002e08d8911000018800e08087b300201480100801ad5037fd4801a08052a500cc68804e,
  0x80061f002c248052030690001a24fa4c0022080006708001330636a900f20800fad0243ac802e080059302104880620800773003c7c80061a5b38001208035b70014a48094080179509e91c80024be3c8001208162110002e4803a0f138000663d4f640032084561f0000508070080031d03e4f080780801a23108180805677bd6c00ae080026b0800a49005c7900580800013080009d4bac09003c087e5290000f08044080078b037568c042089e0870000c4804c01d40c00845c49cc056a2846d0000c0801597262488804a081e83f00040c8090afa69c002460c34c00360813fff00011080180800f590e0260800a080052f039ec48066080001f0800025363cc1003208380c0004080094f003b7c8144080374902b95c802608001a500be00808a08022e5083fb48006195ce000880566d000aa079aa4000a2bd29800200801f1b036f08805204772401760804f1901350880f606946c00d608162c70003008068,
  0x801e8f016e58804e08001c108002590184cd004202f27800ea03d90400660807f190017d88054235a9002c859394001340804d050071d8800408005574454108044058ef80034080049d08004bd0062a1005c0b057801de08004cf06b934803e465e5000641fc2480014080271707948080b4070138001e080560b000494804c04d45400120800665023e20802c080b2d300027880dc080025700a95080261000043d0550c80ee0800089144228800241459c0012083887f000340803c08047bf00b0788046cbae64000c080085d0dbe34802a75cdb0008c08003a9d5a67880340801e6d024ff080c20803d73005024827a080611b000378800204c18c060a1d2a40000808062e90020f0800c0800419029108800a08009710a0884802c0a83d4000601b7600094028f98002a362f7c001e084c2eb000168802c080238f0006508064080af13003378800e7f985c00042dde540008,
  0x401f9400260a4b0000900200e0007228657401e6092a50008254972c0014067fc4003a08023630009908014080ca7f00099880fc08004a901ebf081c8080d27f001ae0826a095e7c00220805cbf01b2b880b6080501d002cfc80220c23b8003e08472b5000064803a080668b00d1e8802a08000ef17b9d48018022b0c001e080ce8006c080041b14b29081a4c93c4801a0080061f593038807e085218700005c8006080008907f30080164dc4cc00500863e2100004c802808000b302787c804808030b90007a48042080485b001950821e08000890574e48012888650029e18557400300802e1900c54c80321917d000069e7814000a08001c90afdd0801a05f1f4000a0801e170008e8802003380800460e6fac028208005cbadd8b880440805f3501a4d0802e08098c900059480060668e8001a0800fe9497b048046c3a398004e09342f100000c801a,
  0x1d1a8000e080276d00061c810c080018d01395c80260acf48000608010f1003394800a080775d00022880084528580034080166f002790801802f520015608009c705be3c800e0806443000fb881f0588f18003e081e8330013fc80120807e79004538803037f0d8002805914800aa26b3c40016084fc51000078800c20d450005a0803f3704ea748048080059f004c14804a0810409000e68809c4aaf40002833e490000808001a50800283025ea1004c3b2e480024080085d0135008090042c6002361baeac03280804a890005c481a608a0c8004620595c001a6ae7a8002888b2880002033014001681f198001e080e0050065ac80080800bcb25d40480284b24b400060314100042080229107995c801a1b3b1800640825f0003e08013c3001b2c806614df28002e0800b6f005f64802a07aa18001208016f701827c8084,
  0x9f9e4006049ceb40024085bcf1000294803004041c0042100005349f2c0802408000b308000c50c78a9008002b0280066080151700265c809a441a6800080802b6f080878805220346c006051c5ac0018093527d00000c8018080215b041a9c80020800e57650ea0804608008e902603480c68f8cf80038080164f087c98812608044db000e0c80703e3b2c003e0801b050152f0803008108110034d0801c02452800060a701ed00000c800808093010046ac80b2061d2800120800595005b4481f4080083341fdbc80060809eb30070c080400800f7f0078c0801a6d16bc0004035f64005015550c004c0c43bc00da10a728002808016ed01c9c881e2080768b006e8482e008000a7029b44801402a5440028031bb400f2cbcc380046080124705b3148002407fa8001c080391d002a60804208016a9006f8480202faa94018008f77d1000034800408003df18cf248096,
  0x80281b0009f0804e080030187a3d481f40839533000064844e260df0003208014a107648480100a85f6500000c80d238098800029d3f3c003a01c7d0003208011a5187334807273a248002a082bac00640800c07052d34803202a518002e08003a90061bc801e3b7090003014be3000560800d79001f6c80c608000ad01cf18807e27b02c002a58e1480052080004f08000c7ac2ded008c081f9b100029c8166487920008608013f309145480b4058b2c00d6080001d08844080420800ffb03791483020ce5d80022080993d006b64809c100006d16f374800e0801ab90473e080460a32d0b00000c808608000a304efb880280822cdf000918804408000e502c330803a020d9c00540803f4100921c8080cedca40036021da8004e3d7e4c004c0800b5d07f3bc800605fec8003008044ad03c318801e0830dd900015c80e608094e1004a00804208005c9073dcc800c39f38c001c,
  0x80010f095aa8801e08004cf05cb2c805c08001a5019334800a08556d90000f080080802285001420800c0802417003f98803c080036d08c050802a0802b3300169c801e08010030296c080303891e0004e04f8ec0006080059906e318804208004a997b5bc85629e559000cc3aed68008a0800071080024108b345005a08000a308b2908008b3e3000018080181301ff70800608001af0333ac803408008e10024cc8032080044500476880a00805fe3001e78800c6b53e000560800529004354800c0800923007d3c800c081e44f000184808a08003fd01207080166c8ba400420800b6f015000802c097d68006c0802cad015c7080460802be700f564802009c224002a080ce2f000950802402b778001215b1f400420ab4c0002e038b4400140801d6301bb0c80520890e6f0000488024081b6e90006308014345ad8004808077cf000208802a08011fb003e9c802401c2bc00189ca9ac01560947e00058,
  0x80006d0503bc8010080151f000d1480a465cf2c0046173be0004808002dd0089d0800c080dd230003d8800c080055700336080060655a40002080079d033cd0801c34eb58005408000ef3f19508018080cf4d000a80804a080a079002c54801e0834de90000b08028081dc21000720803001ef0000fc080075701abc88048080013d080015100bb99000e08001d308001df01013d002212e988000830dfb80012081a6ff0002d48040080011b08002cf02bbb5002408000f100eb2c81e6044d3005f40843403000108800e35b1e40012080a86d000208800c01efb00010065850003c080268f071da8801a03c1e4004c0853a400142d2c9c002a25dad00058023280002a026454001a5f9c080024091835b00001080300807633000470800c0649b80036055864002a01fec8001e5475f4006408021350041dc805c6a3c84000629e4f000520807e43008f34808a,
  0x800d81029d98801c08004fd005550802608df98b000074802a0851f9b00005080660806b2d0020b4806415b6f40020081001b002fb48006080025f01b670808e08037df02582480c0093f9f90000248006080032b006e2880360877b07000054807408000f108001852087e5004808a1d31000044800a08007790032d0807e0841ef70000cc800208041bd00041080360817c17000aac80101678bc003208001bb025e40801ec2e73c00ae080c4870013588022ab3924069208000ad080010f0eefc1003001a660007008000f10b4f0080ae0800dd527369c80320806a4b01a0c080768ce9a4000608006cd003e28805425d22000140eae38003496a890000608007270f369c80020801d69064300801e080b06900ac048012a672a0001202e4a400ca0800397080062b004a89000c0800295008c7080960800fd90052d48056268048002808000a701576880563e75cc022e14e3a0007e080026b01ecc4840208002cf01cd2080d80800d03003e30804e,
  0x1aa4dc001e69c69801ce4259cc00785cf32c00460800cfb03ec70802a0849de3000264805408005fb009294800e0362c8000614720c000c0800137080039701fded003002b954005208015b5047c70804a0621f4014804f884028a36b138006a0800e1700450c805c08001d303c2e4806c08003472170ac800620279800cc08e3700034285528008c4792d00072080307902b1b4803608024cd00a06080400a3aa0008cb0e288005a4944ac0046020d18003e221bdc0042092068002a080029503815c801c0e4ffc0012074d78000c080004f080005336f601003c7cada80054084e33d00006081288b385000a808024a10034c080180801837007190801c0804ad50008e8806e0800061080008923ea9d0022056c280054080003d387c3080666a548c00620800737bb618083d6d1ccac00f0080788b0004ec80a89937bc000e,
  0x562e0c002a080025f014208802a08000ef8844e4801208012290248108096c80b2c00fe080bab500ab88805408012af00536080ae08006d90071bc83000e8ea4022e080103d0278d88004080016f09ac208002b64274001802b16c000a080378d0056e88048349068000e080015b090f14803aa7aee800120338c40062088b50002808000df18cc0080720801e170170dc803c55efb400a808000fb314bec80e4080194506d884800e08004bd087a70803c08002f5009ed8800a0800a61001c8c805a9d36500050286b7001ea0804e9b03a5b48024073cd40032035290002a01d45c005e08002f99f780080300800c5b003120803c0802fd100100883c216990400faa2699000968c37e40030ab513c000c0801ea100462c801a407c98003a08155d50034a4800608001b7014b988008418148001e080599f011264804e0800b7b01aef08084120e480012,
  0x800c73008c60821c03adf8016c18ea30004e080080f05904c803032f4cc00428c0c70010a144f4c006c9d453400180258d4005a083634d0004408016080427d0109ec80720801f0f06e2b0806001d31000140800139b0dbf880061f2d54001209ace8007c0208e0002018e6e000e20802ce300abcc80180544ec008a0802d6101e4c8801a0800a7b423c5c806601bf58000a08020a10cfe7c801e08001c102929880020800a9f01c60480a6080187d045a0882e42416d001120818c7d00186c82f4080386f00048c80020713e00078080052f0122f0803608419f500020c802808001a5081f84800e64afa8004602c52c0006084a2850001808008080065b0026308048080067929642080240803ba7000fc8803c08b8d750000a0807211d88c003a7fa89800b60d319c005e03afe00006379944008a4fdb80003e080262900371c8004,
  0x653900034034128002408000652104808014059d08002834a1480096080082902fe2c801e0800059091e60806c080963b000a6880245b8780000e0800eb902798c814a21a970004cb151a80078600fa805e40e8d80002a08e0ac00180802fe700748480060800185080018d03adb100821b926400329fb108003c080006bd834908006081cbf7001d24804607d2f8004e08049ab00530480540801b9108f5ec80500801fa513999c8048d64864005a01bb90001c019e7800240800c5f03cd508090080c5510017d0804208805f100006c800208005cf0cc9988064080071f24d560801e01ce6c0008080564b0028c4802e0801c81000a98807870c96800620802861086c0c8064083b1a300033c803824706c0060080132d00362c80100837d0300074480302f16cc001808001750dda0c8038080ee6700016c804c080c0b50015b480d834f31400022481e00240,
  0x8000d308003590297c1017608149cf000e54810008045610057e480503b2e14001c1f599c002c080161b12256c801c145f14000833a45c002208002591006c8803c080079f0246608024081063100049880028bde54008e080b07b00adb880081808a8005201c55402180efa940324082c5210000f4815a080dc75000d68802401eab0000e080b4c1004bec8042108170004c0800115011508806208003c713d14c80040766d4000808200ef0005b4801e08009e3b6ddc080542f6b2800d808019b5052328804808028bd0007e88030080044f027e98805808002411ec6a880420bb98c00744aa074002808002650d6d1c80360801ee300a260802408047b1005988800c03d74004c2080032b203c1c824e0800f473d90a08016080062f0029ac800209afd2b0000108042080031d004a9c801c08112910003cc804828788c00020a0b20000c04d6c800180801993003268804608002930a00a4800e,
  0x801fa5104b688050160328005e080085d0023f481080800dd30262748014108ebc00b808006074aadec8024543894011c08077ef00025c812a0821979000ff0805c0c8d38002808001cd59df18805652192c00d801cedc001216b328001e08006f7250324805808038a701ae14802a88d508002a082f3b700018c807e079e780122c049640040034e9c00e008004fd68d98c819c0800061080008b05f94d004808ecbc003e02dc1000822397fc002608005a700a8a080a80800b1b0016d08190080006b34c83081080803139007ce0810a3a55fc000c080c23f0007ac801208017f50bb2b0803a14cdfc0054078abc007a41b94000300801d6301cd60800603793400be073c680056843ae403960800ffd024f80806608019ed0096448018cb53ac000a0745500018567cc0008a0807e3500173480300804451000a74804208082d50003788204,
  0x8ebadc00280811d110002f480260800b1100a9d880180e546800a0c2a7f8018201c9e400fc48ed34001682c0b0016e08125050005dc8080080ab11000184803409a86c000e082050f00007080100a1e50006e08008599b738c800c0802291006bfc80de0800fd10199c080040813d8100202880b469fed0010ed9f73401ce67879800f20de7cc00160803ffd00049880500800265022e8880be1d7f0c0054080514900213c80022e9dc0001c05464800240800137043ec080140800a7f00bb4880220806ef9018cfc800e27c3e8000608001010a9d1480ae08000bf080082701be3101421824fc0146841ac0003626c57c00824000003b94a70c00808000b52fbdc0803003566000180820ab50013d080760800119080074500edcd00b00800209033fd4809a2aa77001ec020868003036649800080802d65001fb8803408025d900450080081446500064,
  0x800de721933c813a0802a0100223080280338a0002c13de5800240800a61006c80801c080050904beb8801e0f9a8c00560809ce3004ca0801004f5c000180806b41001f50800e1f270c000c10f72c00884ad3b400da0800f0d02c528801008001c90bf1d8801a07c394000a080049d046f50806e0802bf30015a48016080065b0064f8806608001eb159804810a45f3580502a77c0c00420803a31000540800c081eadb000168801e08018f5131dfc800208043c7001c28803c04faf000120819c2d001a2c8012b6f6180042157b64002408030910005b4801608024d900117080bc9a8238006408005171277d0802604db6c00280800bf55b2dd480420803a790006308014080087145299880889cc9a8001e081854d0001a4808008268870000f4802e958e00000807df90002e3daf3402d601ba9800080838a9b000328800a0818bd500225c803e0b68580012,
  0x4a2d6c003a0a07d0005ac583d4002c0800a39086494804e0800bb7008378802e082b5170001ec8006080199700210080300800e5d008be080801c7e6000285244f0000c068e0800d83e13d800060801b6b001134805607111000b23c21e40032c10c8800529704dc0066080fc430028f883a208006fb006684827808002c50e4884802808005db02b5e4801a20dbe00064aeefe80012080644901281c80423cd050002c0802e790491a8805208077a7000d5c803c0801a2d02bd7c80180a5ad40006081ed19000b408002080099b69e92480245639bc005a080122908344080181982b00042204e24004808000e90103c48082080064d0083b8808c64c8a0000a02394c00441b727401562507d8006408e8f0003665d6540018021d1400140eee2c034208611bf00003881a206de84007208008bf004c20807e,
  0x80467f008f848004060f6c0026051d1800ee080334101898480500fbd4c000a1d170800e008013ed3b1298804c0804831008520806c08014a1027558803640a1fc00300814e0d0007bc801e08a480002a17a72c00de08000c102f3d080420970a401d408026530c893483f6019d58001a080326f03185c8004082dd8b0000fc8002080552b00b5488012070a740028082f40d000174803e080016f0bc1e8801208051f5000b44802a080320906e71080100807211001950802601d8840006080050b0da46880760804a030003cc801e193bf001b008009f501107080240802ea506a338803208221c900076c800c7fa7f4002a5b9cb800184486e800060803bff003ff4804e080983b0005c0803c0801c1300b1e88084ada44001140378980450080365903c44880240800f2902deb080c6b993ec004012e4e400300801b83000bf48014080059f00d0348004080202d0ca0748008,
  0x4359000262c7764005820000075d7bcc802008596e30000448048205214001c2dca140006083e3b300018080540800119080039701093900140845179000130802408098b900b0d88006080a6f100b7ec801e08009fd01282080a604e264003e08009ef0c7d98819608400e100042c8056084914500008080580800bf513d910805642f0ec04f2030940002208017bf010b5480201fc804000408020fb006f84801e0d3b480056993f2c0030047704000c080538700141480a02d6c8400c808000fb07510c8028080010f08002dd064105003208000ad163a50800a0884dc003c1da984000c8a4f7400260837f93000460801e8e4914000408837e500009c8078080061749d10c80ec080cbd10066bc803686d7e8003c08094c30065f080100801feb03f5708036089fe9b0000548006080013308005db00bce9002a02b9a40012080010d080016102f7610096022ca400120caa1000780800167be8d208002,
  0xc5eb2100000480463a1868004e0800161014c1c80360803f37000b7080780800425022d4080aa18166c001c08003b306c36c80780801475036dec81920803091015c60803c881bf80014066200000408100b100229881264d8614001e0804a6b02c310801a02af14007208004a90175a8802a0743d4033402274c0170080ff0d004c1c801c0801b5900099c800204288000420551d4000408000a301722c802a08009e3005b20801808012b5029eb0802008083b900217080940800511011a78806e0566ec001e21391000cc080cdfd002d98807e92248c006008038c5001f248040207c3c000e080c56b001700803008000c708003fb0170210094080174100cc78809008044450031c8807e08252e90002ac8018080161505778c8002080a45700176880362f802400e802178c01700800265333b9c80340921fa500003c823c38b5640370501f9c006646f6800032086897b0000c48046,
  0x9e387400080803cb5000b2480220824eef00082880260800335050d5c803a4459c8004208005bf034e6c8008212b240046080023302e8a8803c082f19500033080d854936000020be94c00700529bc000804d2c40046019e60017408000e303f16880380bc848001808164ed0009f8808a08082f1000a648004080bb9100471c80320b22eeb000008801ecfc83c005a0809c5f0007488028080115f01ccf88030080ac7f000648803001d8f80020080267b001268806c16990000f010000e3181be08046ad7b040140063434012044c0d400963a8c2801d808000bf01bfa880620847881000034802a08035c3000aa0801c132af8002408015290025208080d008200048080250100bf3081da080138b01ceec80fa01f638001e135624002a915708004a13502c0004080108500147c809808004eb01d68c80166caaa000320801981014cec803c,
  0x269c80022b8d2140006942588006c080007f080009d04701100d40260c80006080bea90077ec80761f1190000204cf04005e083cead000210801208042c5004a7c800c08020e7027324823608636b30000288118080224f038ec880fe080bf0b005e3c806a023e3800622f50f400e208011d14012e0804408000e9080013307d46900e40801085024e50819804d720004c080078b004878800802f678003c092ec0001c7837c8000283c21c0076c78be8008608009ef003bcc8004093ab9700000c8024080a5dd00948c80080823d0d00064c804e0403d0001c0802d9d018d98800e0ea584005a0800061080011503681900420801f390d29f4810608000ad018ee8801208004095d7fbc803c0801d5d006684801e082f917000060801a0800d3d00863c81680800f2920758c81a803f1bc00180545940224038af4031817be940012064a00001e46ba54005e08000c74d04d88006,
  0x8099fb006864801e5d993000209030d0000a080085f0403bc805007afe400d6080026b00f6f0803204de1c00d01999bc000809e2539000014800401a4e40012080105106c8708056080457d00a5c4816208164fb002b0082bc0800fa30766688008080005365e708801c080048119b2408042d2af74006808007d309c3bc802802cf9400980806d3f0003ac80220802f6f00058880180803d9d00ac9880028150740058192fb4001a0803775062b30801e033b74005a1615a0002208008dd07ff8c80060802d71046b30801ecc3b4c006808072190001fc805208001370178e0808a0801c55001d34803c0801d7d02070c81e208003550886d081e0081a90300023080360a4044004c1e06cc000e2daab0001c0800425082068801e081f2df00162c80e492895c00085950dc005208002dd3a4d008134080092fc2efb880f608b2c4500005c801e0da27000401d2e3000ec,
  0x8f17c30000508016043d1c001e0801619026268801a0815d9d0021948070080002907d3348044043ccc000c080227f0125fc80782b294c0076309438008408006a1b9cfd080c6080088302d8dc801e080061f00da588024085db4d0002a08012b934cc008c04ff3c000a67ce30000c07c8d8014a085e3ff00014483260800ae700d778800a14d08400200800cb509f17c802808001fd3482dc800612feb8001408132f100100080400803235001c8080060404c4009208005bf16e910800408019db1d92f8800c0fe3d0001e0802e8500de6c806c080099b006ccc804a0800869008338800c08127a30007f080ae080ff8f004fb484020800e95438d108042084f4400b8219d74000601e690005a0bbddc00f214027801d4c66d30002808001a5080083f00bb81003099f060003813b170000615fd9c00042f63dc00e40809127000a74800608015d7004de8801e,
  0x641c0000408032ed0277388012086cf4009e080025105b6e8805e8bb2f402000846601000134805ac001180018080041b01f8988010080011b039048800864f3180016080008908003a10262bd00120807f3300d96880060801d35000e9480183d72ec001a176af80016080155f0878ac801e1fa9a0003008001b7009f0080b6b743b4005208001f702c4f081641f194801180a6308030208012732a3f7480240ea3a4000a18424800380ed3c8002213f98c002c3966dc000c08024f500b93c80e8080235300acd4800603cee800ba2f657400122b830000120800821009eac802c0843eaf0000ec80360a89fff000008802408008cb0238108088080000b191f40805408005770036788038231fb8000c0802f4d019310807603404401e203dd200058080007f497eb0806213106c018608072670007a081263c9994013808451e700004480ba,
  0x4fc38c002a0800a67071688800c53e770001e0800095080010d042ffd003e0832a6d000128800a136aac000808002b3594f14803c1383ec001cb637e4000e0871780004029ca0007e1ce84c00420800a93024ea0805a080057726082c80b40724d400fe02454800dc084d4730002108008304780008208020ab0010bc80c6224f70006c036af801a61e367401a808004fd066b7c80060e5a10000208033f10073548076133f80005a029f7c00960a4a60000808000a70e7d90804808005510055008016090144008c43b1dc001211df280072469834001059568c005c07115c0006080057700d370800a0810cd5004dc480482d189c00180810a030000e4806251d6e804567bffbc00120775880028058368003608028f702145c80241c677c003c33a91400a808005fb0034d4806e,
  0x802831003bc4823c0803f590189a48046081126100015080207595f0001c08b0065000048800208321f1000254806c6365440078416c24000608000b50622c08004082de2f0001388044215c500022080013908002a1023c7d00422c251800260800b0302c20c80342c9bec0116101ae8019008004434312f880960857e47000054801a08411b5000368804c0803c6b0022b0800c4b4938002008008db07142880300804e95021448807e44333c001e080b107005080800a082a1fd00054c807a093d1af0000288016080ca55001fd4805a0800e6b0154f8805c080c3b50048a0804c8080680050a04588026a4256ec0492080a98b000bb080240808e15009cc880040839d43000120805a08048470053648036080003d05994080668c1f8400540802911000bc4800e0800727014470800a080307908c01c8030080007108007790241bd0008026abc00520863a1b000078802a3004ec001408010fd001cb4804c10986c003c,
  0x1a5974001a137e1800b21d7204001a080bf4d004f00800613151c000610f888001208000c5345734805424992c004c080065b004ecc807a08025d9001a9082ac0802bf3071df88378080e4530004b88174080049d0a35a0800608152d700076c800a0dc8c0007a0fc994001c3315e4007255a7f00012080163d017ea4800608004196e79008002060d9c005a08027550b4c588016080a6cf003e34800608008ef008af08068022540002e08118bb0036cc80660820d71000438816a0800287a237b48160040d7c0042100001114820080aa08011f503f2b4800c08131c500151c800c0808a5f00459480400800e87080b4480ea3046c801e60c9cb4002c5efb7c002a080483d0215508010080094f6c8a9080a808002d70147c0802416b3d800cc0800035c10560c04851e190004408019810fd1f8801808b3d9100003880607506680024080170904ff30803c0806f9d004a1882c2,
  0x80268309ac508018082980004408036050074188022c19eb4000e08005d1016d68800a0804fcf00acec800618997800740807a23019ff080cc08002930250d8838a0df5d4008aac9cf0019c09a8a8001408002691cddb0801e0800647017ffc8040174aa40012091dd0001e080cd5700066c8080080341b001acc800c4fa9cc001007dc6400060800095080015b037a11006c180408006c0800049080012513e66100ae080f44b000aec801e081d8bd000678804a094574000a0801d69001620802a0800281080052700837d00506cb7a4001208032f9004bb8800408040310033008024218058002a29bbfc006802ff2c00f617edc80160080001f1739e882fa080f58d000b3481b61d51e800089ce8e8001c053dc00068236a10002a06730c006a0253c8003c0e3a30001401d6c8000a0f18240062065e700028036780005a,
  0x80a3f1000b1c802601ea78005a08036b90028b48120060f1400180800fa3001924801008047230004bc80020800b295299a080220802333019d7c80380808a0b0082dc802206a2a800300808777003e2880840887cef0000c0801840a91000d84ae92000a44ebe78018608d5d400160868b2b0001e080188263500060080059500e5b08050197cb00004080023b0460388026c881a4010608004b10ecf708014080074b01ca38803a198f24005a08014d50e7f608116080010707356481d4080a43b001fe4805408001c90319dc803a0801159035610806e080090703dd7480040884a970000548090080017f5b8594800c37c5e40032311c30001c08003f100a0f8801e01beac000c080028700c42c8030092574000e1324e8004e080024b080031303ebfd0016265320006c08001d302e248826608012cd0023ec80cc080247d014da48022080271702856080080284b000160800a7509cf2480ba,
  0xddd840036080035505d60083780800ed101d3d0804a79435400240804f7500cae48004081474f0004d480624b2528001e08054110095a480120ae9e8005e08067df0046bc8074485bac00d20800d4f037dc08004b544180030080006717fad88020369968006a667c2c003608002b3c3d038808a0816a6b00063c804408005a700a92480c603797002a415cd38007208005c900ba9c803e03bb78000c080608500bb108030080006108002f50cf711003c08055b70005c880181c0858006002406800041f63e000080800371059cf08058080031d54fba08008051f100006799c7c00044c4d24000608014b10c82b080241adee801ee19667c0136060960005408035c3001e1882a801bc580022080417700afbc803207e200006c6e3f48001e03217c003408055b1003e0480120800407024360808408092c500046880c80c7918000a,
  0x80020900cb4080020f48440064110f1c00c2035bd0028e0c3f0400ca122dc000361646dc000e086e5ed000088807e160e5c001008000b337763480120807c1900f468809c2e674000560802659000604806608062dd001be880160803761043e8480064fbc30002a51114c000c080a153000a748024080039708008f9004fed008008013910068a4848c08930c005a03c790006a08002b301f26c80600801777006384801a6246e8000a0800d3f14b89c805a0802a01000780802a02af84009e0205d0001c08038d704d6b8806608002c517d39c80620346a801c81a9588003c08019790088a0804e080201b026c2c8028045d5c0024047c0400420800acf011ad880060ce70c004e080003b09e7c0804208000e9463a6480380e9444002a289328006a080733d00663c800c0f837c0018080011501032c814621c230003c0703780076,
  0x80013308006a101494d006c081205f0000e4801a082d6f7000760804c0800a572f70d880c808001b108c9d88304242d30000808016ed03dd608076be4f7c007aa445c0003608000d3080025702c78d001e081bbef0000988004080156502a4b080385fab2000280800049080006b0321f1001e08007d34611fc807408003fd07dd34807008086cf000d8c803e080b659006c508058080ef9f004260802008008a5005360800408009a300a638800608002d702984480183d1bec006005ed34016e03cf0001040800dbd023ac880ac08000b5080038b01bde1008c08003df00a2e880700800a3d0068b8825e080006142282c820a1217e8001e0820c3f000084809e0dc82000120a8a9c001e3cdf0000ba0c353430000048006080629500028080820809d55001734800e0822e0001e0804135000764802808003350130a48042067a70007201f5b4011601c3c00006768efc005a0803379014f8080180800e75001f70801676edbc0072,
  0x158d7c00064a7860003a1adf6c0108080496300071481c40802291001b04800402cab4001408008db00438480181e2b54000c02f44c001e4b0ca0000a019d94003c89eaac006e08137f5000908805e187a34003608010fd0b175080b6081590700130c8028080166f0215f480305ed934001a9794800178082cecd0001b081160800e1d0028ac803c0815d57000284808a0809f8f0084f880783027f8000c0803c43004d908198080018d0d7d20826e0863f1900002480060805b1f0097f88098080010f016b98800c047d50008e0729cc004e054a98003007cd58003c0439e0002008018d1002960803c42a6b8003a08638150000b4800e0aa36800642f2e300024044598002c254ab0002208005ab1406dc800e398b3003ae0fceb40006600fb800160801b730165cc8042028728001a56c65c004c,
  0x11b70000a808044a503c0d080543f7328003a080065b005154802c0800281014cfc804c12636c0032a47a4000c00800611008ec0801e06b704004208002414f4500805402a428000a080114520339480264f9a4800522c0f7c018808000c50142ac8022080042d08e200803c035b08003e080010f013f24800c1c560400be0800c910099a881b602a864002033d6f4002801aafc00060803d1b03f630803203911c04241126a40038b46c4c001034191c000e33e968006a180001d191ff4803008189bf000b648002019d20000a080049347cbec80141270b4001608007b58173f8809808005fb0b7128802822f848000e6a8f94003c080031301d0bc804808046010007e480340800f53020d6c809e0800281293e70805808026290c9d80835c080022d6859a880229691bc021008002dd20c13c802c082c08900007480a8512ca40048,
  0x800905061024805e3e4af800027a39cc005a0800455003d6080061d063c003408011ab005a6c80302280e40032080089b0a8bd8800cc8f3b00046195ad4006008001c10b45f480a23b3940001408027ef00e67880180800e8f24c2f8804c4528b0001e0808641000a14805a08003a100cc6080860d23ec037e08004c72f2c488042026e04003601b898020808008830026b88216080067900e2d4804e0808bf70017708014080100f001e28802a06838400b407127c000a1756c8006208f8a91000064802216a8b00024080003d0745688032469b1400180805273001f9c801c12b64c006601d9100026080457f027c74800a4656f000060800f0702d5c48002080cee300014080fc08009fd0035c8810608004c712c60c82d60fcf30000c0800ec367d7a88014043150007008089230053d0801a1504b4000c08008690027a480060802c09027c98800c,
  0x8004c11821f0805408009ef047688800c7c6e90001e080ebdf0006e480740800a85006e8c8054086ae3100003480540630dc00100802ec30193a48086c3b5300022291d5c0066081767d00084080120807e9d0099e4803e9dfea000786369d004ec060c8800180bd8d8002208084af0004a4807435215c007c0803095003684803807d71400480800ffb028eec800a080002908005e70e01f100b408005d509f588807a30ffdc006c778774000a08324c5000078802a73e834001208001c90b667080260b9ca99000004805e0801237065e6880062f73cc001e01d520002407aad8006c080102524a8c0803c08002f50800449006319006c0813451002c10810408001cd1399588558080085f4796a88022080337f028ddc80084fde04001c0800c6d084dec801802e8e4002608001bb00a4b0800401edf8001208402530000548002080032bc5e1008010080285d007260801e087d5c0008,
  0x80008308001fd020081000c08002f93a4ea8811e083a7b700018c831805c5440026080030107865080100657f0000e046abc00240801da702129c803c02b474001e081975f000238806001b23800f0080008b08000e901d5d901f6080adf5000984804202f44800385cf108001008005d102eab8800e06c0dc001e080068502338080366d840c002227b0d0003e080011b73d0448006119798000a08004490de2c4802c1bb74400100496ec00320893c800220801d5d0750548044027b5c0156067ee0000a38c724003c2b18a4001a0800d3f015fe0800a080016f181dac83c208015c50035088076046f14024801bf5c00280f3fe40042080042d033b5880840801fd3008d30802a0944a6100000c809e02d9a00012056b1c001808015d7001114807c087b19100005480480828199000e4c80180d0e24000e031fb80004080189b0c51908060,
  0x1dae0000a08020ed00ca7480420cc288001823470800440819621001310800a080189d090e3480b408032ed00102c82c416fc8c042e080299b00169080ae0800d2b0249a480640804d41012bac805a081143d004b18804e02abac000e0dd0600040080040f1a5260802c08003b308004d500dbe900dc1566f000200823075000350801e0884e150000ac801c08009e30b8a3480320808ba3002818802a01d69c004c08eebe900003c8030026e2c001808055e7002694805008010c9001894804608038410387f08026080013308001c102c68d00360803a1f000cc8806a08a4b970000b4815c080009d080052902bbb5015e258dd0001092f8500078056d00017c08005b312ac58804c0801b4702dff0819e80b55400fe0802f7d000da8808e08096350035ac8018080136d0d725c804a1a8a7800400398e8008a08f564d00003c803e7909e8001208009fd0f1aa4800c041f54004220ada8003c2e2d100048,
  0x33c1c004c0804e67038cac80c20801529002678801cc8b89000620f0014004e75a9d000780800a7560c740802441be880036080043f00918480165317e0001e080008307dfdc804a088ce570000b0801c080009708000d30c13f9002a1e513c0252387060023008005f3042a00800c548378003a570b940002080010702e63080cc1899b8001c24dfe0012842ecf001800806fb50030b08076adea1c006e08003a1007fa8801655aebc00600800ec3001c44800e0800067080017b045b81003c044d5800167d29140036081d1bb001470801435ee98001e0800a311d1c2c80242236dc0012,
]

theorem S0 : RSFrame.seg 52065416000000 52065416997110 0x410400000110500114041154100011454411414411514104041441111445010414514410515045415004551404554404450510455551554555555511514510114555555554414554515414514511515555145515454555555555514555555555555555555555511555455555555555555555555555515555555555555555555555555555455555554555554515455554555555551555555555554455554555555555551555555555555555554555555555551515555555555555555555555555455554555555555555555555555555551555555555555555515555555555515555555555555555555554555555555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065415991808 0x0 D0 8659 = true := by decide +kernel

theorem F : RSFrame.finOK 52065416000000 52065417000000 52065416997110 0x410400000110500114041154100011454411414411514104041441111445010414514410515045415004551404554404450510455551554555555511514510114555555554414554515414514511515555145515454555555555514555555555555555555555511555455555555555555555555555515555555555555555555555555555455555554555554515455554555555551555555555554455554555555555551555555555555555554555555555551515555555555555555555555555455554555555555555555555555555551555555555555555515555555555515555555555555555555554555555555555555555555555555555515555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065416 * 1000000 ≤ n → n < 52065417 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065416000000 52065415991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065416 <= b) (hhi : b < 52065417) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065416 52065417 RSData.cov b hb hlo hhi
