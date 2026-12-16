-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_43_b52065081
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:24:57.849992+00:00
-- url     : https://prove2.me/submissions/d3f1195e-b5e4-4ecf-84c6-56eda28bc95b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065081. Every even n in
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
  0x8465590000e4802013041400361098c8002208004ff080065b004a95003208000c708001b71e5d1100521e0bac002c08005b301feac807201f510000a08000ef08da74801a0e9788000601c85c00040800f311708d4800e081739b0000e8802808b4ca100004880020a1b3c012664a21800524a6f6400aa080023925c88080702609a000ce08000ef0800241037d8d00241eedec0006748e7000360f7d2c005e08074b7000648867e08000710a439480f80457e40018083c08b0004cc8024292844000a61b5100018080413300252080020800443075cdc804607bc9000180801391000ba0801408001df0c0568802e080166f001224800607fad00032cb27e400280808ebd0010a4800208010a33aaaf88082080560b00321c80205a6e6c004608bbbfb0000a8800e08013570033bc80061239e0004202eb44000c17f294000a080801500033080201fa7d0163c,
  0x8e19cd000038801c08000e902ba408098379a90001c2b73580006080085d096f9c803205c31800a627840c003008011ab03666c8048069624002c0802fa500bac480f608014bd001618802808004a34b0978800e08007c908053c801e08003370151c0800a073f5c007ed35b1000060809d5b00021c808c080549100bc8481121b9678014409b9a0030808024cb04345080060583f40004357ef40054080232f0992c4803645bc88000c08007090777f080ae085dbdb00011480360800493003bb880141cb22000420801ad500253c80182c615c007e29e3f0007c080013908001cd0796c902421060e400480823a6500010c803a08008230ba270807a084d65d00032c80340801b8300f234802c08082b10001fc801e08014d50042808006080030542391c800a08004eb00d320801e08003fd054b0480780803749001f14854c43d76c0144080268304050c801a0800e4b01a4a0805a080004f09838c8034,
  0x3f5f98001c0804a45000bd0802a0b9154003c03cbf4002a081e263000090802a26da5c001e08013df000d8080440800c733c86c88094080020b01167081740801ab9000fd880bc0800cfb083bd080540810079000358810008006d90055c880e01b8cc803ac0252300006368cc40048080024b7fb8dc80060801fe7045b88801a0828dc0036148b68009021134801600cfc48001408005d501f7e08024233458000a08043250009248054080136d0f3a1480260809851000670812c080033b047438803a2c18340096080065b050c5880da08042e30088dc816e0804f6d001b2880b80805bf1001ed8801802671800061c08b4000208007d3095ee8806c080022301b20080520800d2b00972c801208006df008e98801804fbd8001e4ddaa400b40800fa316965c8104075b2c022e0e5100021c0628b800d00802f4100067880b681912401020abcc80060,
  0x801343005bb0828e02a54c031408e5135000064802208001330299b8802c080a985006d9081180804c8d000a20800c08011634e79388054127fe0001a2a93c400360807a9b002000805a080017f4833f480100830f8f0006cc804e080062f0107d0800283d394001208448eb000068803c38b3900046080017b08001910cec4d0066080069d01312880e6109fdc01d405833c005270a580012208063d90071fc80ea080048b006358800a0807c49003114802402100c003208022f702bd1881f6259bcc001a0a073b300000880780cb488000c08002a501ec80802804f290009008007ed0056d0807208000e308001b1015115005a2e3368002a08058270034448012021f00004a0568e40006731120002e084d1670002c480c208006a300a480858801feb0001808004b11001c0804c080040f0158e8808a8c0d9c00320e6a70007e082890700007480245fece4002208407f30004088020,
  0x2ef5e004ea2e49f4001e0800ae5001c5080320802897006a6c800608006bb1de42080049ab3d8004205dc24020c07615400b4058274000a03cc000066082fdf7000294801808005d500ce94805a08000df513450802c0800af104f6b8809c08003d70084408040057b4000380804645004d50801c084e0770001088002080ceed001bec80460807e670001c88036ac008c00660804bb30013b0802caec028001c080035b0080408096be8dec00aa0847da90001c085580801bc51600308094080127d22bfa88038081210f0003f880280926ce90000188050080016f04b808801008000e575307880b408000250800049407401001e080178d00e40c801e0c145800cc080109d0016b0803208002bd04d704800a610e48000630000034bcd8c806208007e10025b8800a09fc24001860864c000208000350999e0801c02f9e8003e1b814400ae09a882f000010806a0fc21c01d60d2a100130,
  0x949b8c00340800df300d2e48012080568d0009f0800808028ed01928080361ef61c019eab2d2801380801517248b78824c999a9000340800eb104369880180806bef000eb880080a913f700000880464ea1940006143c10001e0803703010a948042897030003c080038f020f88801812e92800723942b40048077f04005415c4d4000608010b1526500807808004c100b7f080621391e400760800139080041901c7a10002080ca0100205c802e08005170bee0080560806d7301010c8018080016f080057700b265007c081c96d0000cc806008005b30a2a8c80060800d2b1d9be0802408238b50008e8806626457c0060080f38b004b9c800608000e9a783808036080100f21423c807808036d1000cb4804208015370800a0804e04da9c005001afd40064284304000808000d328d804800a6bc6280020273c98005202211c000e5d065800f4084fba70001b0803c080042500829880bc,
  0x80050b226df480d4289204016808ebb8f000064812a047cb800360b706c0002080057701e658802809b9b8001410a3c0003c0a5b7800d608014e70424bc800e080e56d001000806408000fb08001013799f9001a080013308001af00dcf5002a1daf1000220836c2b0001d4807e06e3700068080295d000b2080cc08002d700d41880426dbf34004c05b734001408025730120ac80cc0801087010334822209e27800b80800071080044f04a329006c0e39a0005609dd6c00cabcade003b608001b708009a3008f850048087cbdd0000f480240805e8b00278c80a208000b30e157880580b5b7800180b4ee800423f48cc0018086f3950000248020090db9d000034809a0639f0005c0d4468000402fa900060080023b0121b0804808000b501a940803e624d4c01fe2cd2a802d009db88005403c200000a02244c000c080017508006fd00ae9d0020251654003c,
  0x469d380018080069d0078e8801001f968000c08001a500f00080f201ebb4000608000ad080012510981100d6080795d0186e480381024dc006608007eb024b08800c08024d90230b08034074ef80044144be00120080006d513ce0804608002dd2d35ac806cbe86fc004a08084af007258802808033790010f8802a08002ef006bdc80a408002810dad3480280800251006a14825808005d50cc2ac82fc02990c02820800d4f02a400802403d8380030151528002408065a50034908046080566b000bc4800e0801c450389f880403e60b8009c0742b000ec080e4d30023d880f66e729c002808000590fac448090122fc4000e0800b5100206080040807bf100cb288014080955f00b6f08070062190000624cd2c000c08000c10fe5bc80560809167000b8080363acd9c02740800565398c1c806e1129700070adb1d002c408005db0182b880802db1b800a00800e27001128805a,
  0x80cf6d00012080424155b4001808007510028ec803c04f11c00f6080021d1143d8801e08000a31358948020081858700109c806a3bcc5800842782b00018080020b3bd60080240801b251e64c88026081fbfb00009480400692f400201de83400940800b5d027b1c801e17cfe8017045828802b619dfc4004e082aa9100042080200800833005060802208038d500131480568743900094080ae13001698800c8d95d00038080bfa1000280801e030a0c01a20800d017158008174c36f180096080055d8f1984808c08001e701bdb480220807e41000d5080248298a800d406f76000240800dab02594880ea6ed22c00120801e3d0244a080120cd70c0010253d4c00500805c29010c0484420804df90152b88050604b3800420f4664001287355000180815e4500098080241f79d8006608001f704487c808e243a500066c79efc000e,
  0x81244f0001e0802a080149918288c802005f284004e0800f7f2829508016080078d002ebc801e01e918003208001c10587a4801003870c00260802077004418801608055d9000384800e0800ddb009c10804208006bb01e3d48112080cb3b000408831408154d5000b6081e6080025105b6dc806608000bf080015b020559017208000c709b0dc8036157b18000e080545f00c2d480343cdd04000c080fa970003cc803202c2a8006a096c0c001a09bea8f000010801e09765401fe181bc8004c081767d0001e0809e16a23c0010121bfc0024080037700b4b4800844b2c4000a08000bf04cd58804a0dbc340016082771b00049880540800f290671d080500815da9002ab0800a16e7a40068265004014a08012c1001f58830c0db80001a4080386f00ff6880a8080110501a428801c0800cf10045f080960f176400980801bd10049ac803a082426f0004e080380802287002ef0800408069710003188024,
  0x827f950007d4812208007bb495440808a08011c5038dec800c2f2b3400341c0374008c0565b4002806ee8c000608006fb081c1880a20800ed502bc5c803008005ab0033548030080017b08001d3064a7d029608017a5002e1882500803ba5014a488080040f8801ba02418c000c2d31d4002c8a70340004cbefd400200801cf900874c80760808e2500c090825401f988003c01b65000066cb974001017343c00148213ec003a080152b002088806608001bb0182f4801e07ab2000080cd850006008000df01d050804c0800a6704e7c8814c0800e1d003da080b42444f803824d3d0c00126dcad000180800b8900756080081000025080006110e051005a0414740022080079d0469c8800608005f30043bc80480af4f4002a1a3dd80050044d9800120801c270198dc80de0aea3b1000008811e0772a402340833acf00005480c614cdd8006c,
  0x80052f022d08800c0397900006141b9c00ac08001a32605d4807a080008908001750f126900dc081330f00030081c408ef4fb000068809a0804a41000c3c845808384c001e08017270289d8801c08032e9000c60801808014e700165080303f831000e0022ff0001c2ff2980020080e7cd00015880c6080399505212c80060800ab53ccec0801608017b9049944801e08011ef001d888066080668900042c8050aa7dfc00121ec2d8001612c8940048044454004408008c300c73c806058e2cc025202c4e0056e093901500000c80320800125080021d00c32100ac22ca580038c5889800545d62b00036020efc0024192a04001c0824acd0001148008080266f01311480161c6f9800440823c0001e2a072400a208005290578c080340801a7d01cb7880120800f4f068d5480a2080135701c770801e08022730e29bc80360a4058000c1a51d0003667d6f40120,
  0x4215900186080e131003edc82120800509079460840e0522c400160871cab00013880a81a3718002c08000290ac130807e0801a2f195adc808202cf1001200821bad00021080140431f8007e1e212c006a09dff8003608016e10063e4801e0800095088a70802cabbd08000a0802fe70019748002950f60000c08008bf2e5c68801608002230535448006614c7000680800a7b001e8080c494a0e800180800097020bc88062080009d59c444806616583800b80774a80290080009d07f1188514080044300f1808006ac9554008a08039410223208056100001762a4b4806a05136000141e01b8002808003554de6f8800c0802803000ab0803c08006830d1478800608027b900678c804a0803455000d1880529948cc0042080025f1ac0708048080002508000710dc381000835971000520886a9100002480302dfa140020096a56f00001c800c56ad64006017023c0096,
  0x801c4b000d108024a53818001c5df4500144080244d026c88801a04e5cc000c0815593000424801601cdd0000816c6a000521f6e6c001ed179c0003e0510c4010008000ef080089b015055003c023eec001e559fb0012e0766b4041a0800be100cb00801c08003a900bb08801809022fb0000188078812f58002410cf20006e2c57a40040094c8a900000c801a08002a1d41a7080a210a494006c080463d00062c81e092fa2c0144080134f014cb4800404d00400180801c4f05471480060804997034ab8801e08125db0045b48042cfc88800426e6964003c080035f5b6044800852b1cc003c120164004608b75050000a880020800b3f89bb74801608511ff00004880140800133205a0080160e823c0018080044358b60c8006080a7b9000828811603854c0030d4a314007c0800be90abd5c806c096bdc004e08001df038d608048,
  0x8051cb02289c81400800c830fbddc801692ef680018080484703b058809c73ffe0001a08049e5005294809608000a7632680800a0861afb00003c80540806b89001ee483a827018c01588b26f4018a08017a5007770800208017ff100dec805808001df08388c807a079ec800185526b800040533d00020101cb000403fa95000060802947003da480b63affb80096080570701ef2c8294054a3400340802d9d010e0c802c72d7b400104c8054002409a704005a080028705cf58801808075d10001f880260803aa50006ec80340700d40032080ed59001420802875e1900024080013900cbe880327f7ac4001e080a5d90002a88082080026b0e98a4801239f540000e292574003408023f906ecac80ec70e70c019e0875a57000068832e2197d4000e08013d5004f30802808001e70550e080080b72f0001c08011a10031688006080010f02979c806e,
  0x881b5100007880aa053a3400040808d0100104480720902e800ec0808639000290816c25d0e801da080061f0046ec80f001977c000c1374fc00181f1c340014099de4001e08388690000688004080512500b2b0803802726000dc08012cd1d8d58800c080a04f00a7d0828e080ca39006d4481680800a97001a4c802c3f8e34000608290d7000100801037abe000500802be7083a40801e080042581eaac80c008009a300835c800608000f108000fb2bd9d9005408005bf01c0d080e4080010f080016f0c82a90360080024117826880f60825b370002bc80b80f6a1400120800cf10029e88032083db2900016c8010080250700ed548042081b8750015c08030080002b10f7a080300807a9300780080d20804577000a14808c02759c0012080009dbfff60805408005c901095880c00c91b8003c080a4e100038080a608007db0034bc802a0828c25000060800c08002c50ba858807ecfb46c005c081861f00131c80c0b2cea400d0,
  0x8193ff001ca4802a087622b000048800e08034450009ac80460f60c0003808001a5008950802e0802a89018894801e0800125080017b019669003c26ebc000fc028e18009e05747c0192081d25d00009880d00800655041d48800c270870001e080128f021d1480300800ceb001fa48020080860f005a2c80c608eda1500002881b601b86c022c375d74001a08001c9080035b024d1100480802fe707d6c0805808136490000f08012023c64003c084ba5d0000e48032080cd310031d08088080064711598081760b77b6d000004801808b246900002c8076044e080032081799b000424805e113dd800720542c4016e053478006c0839cef0000c080b42151480006315d5c003c3358a4000e080c96b0029f8814a080010f3200548210080038f023a64802208148d50008408054379ae800b074e5380004080009508001cd07ce91000e09679c00300800d3d045fec804e034a4800a008002410893e88048,
  0x80a63d0049ac800a3ad1a800120972dcb00000c80140802ce9000d94802e04ba200018899010003ca156680074090b4b1000010804208406a300008c803c9968440106084b8150001f8801a080267b0023ec802e0bc8f80072080041b00426c806064047c0012b6faf0002408511bd0000a8802c096689100001081b408026290085c8802a0805815000744802a080003d130980803808005d101177080b80aed20004e080074b0060cc802a0803635001b90801a02a7b4002443d624000a0802e3305d72080180802773053f1080741877180082029afc00060e5f38003c080124100618080860b7fa402766fa438014ad50e2c0126c86f9802f40802cad004840801008003ad12516080300800859050f4080203c9b0000280800af1226d70814008000ad20f5d0808208001d302b3a480b608002ab0b0840803a08018d9013434801e0800065080015d5bce3100121a817c0018,
  0x802af1019cf88054080c63500306080240801a35001518805c5c5de000240809d31000b3880840801e4d03dc70824c055fa80024cb51f00252085240f0001e481602d8cdc005008013d511f77480ee08a6d27000030802c080033708003b9005df902aa08029c3000a2c800e0825b5b000968805229e1f4003653d678003030fa08000c08002bd00738080420804db100c15c80202634a400100582240002080568f0011f880520800a7b87ebec80f208169870000b0809441af18007a1520a4043208000e50a97508046644bd40042062280013208003fb29bd6480020d91a8000a08431a50001bc80664d2de8002408026590a9830800e76a65c003c0800737004f84800608007db0c869080160800e5745afd4801e08003290104e8806c1e3b10002008ffc2500001080340802c23001578819a0921d27000034813e4a9428057608003b9031f4c80168c5c200024591828003e,
  0x20360003005e4c0004008008bd1230c0806c08398801b6080118102259c80661fd370044a080044f0196a48050080021d479a8c80220c4fc8000e0e1e5c00540414ac00f6392de80004b139000056085d7070000ec80840804b2500689c80f00808ce90009748052080063d002dd8800c13cbf0000e0fd384000a03d98000fc080163d06c04880c208032ad007654805404e10c00540b579c002a0820eb50001a0805a08005bf068d1480880c06fc00da08013430fbc0880fa059fdc012608879af000138801a0283b4006a5ddb600080080b38700562083460844a401ec617e1400440e99bc0004080955f00270c803c02553c00147a8c0c0004080065b10670480900804e9100183c8008080a80500481c80ae080090705c5d88042080207d010d9c804608035ef0009d8802c02b3d0002474e25800580e13780048,
  0x8044bd039d04802e080baa3000348804a01bd4c004211e270007c304f9800800806d3f004d38800c0d8ee000d008062d5002b80806c08013690796f880085d7ef80004080035b835cb0805a02636400240822829000174801a0801f750130a0804243475c012a032a48041c0336d0006408000a712abd8800e081351d000274802401d5c400220803455002820800608030400020800617090e508010080e1bf000510807e0800a3d3b05bc8032081d38700029080780800c91004be080760730ec001e081cf690001988030080a76500061880440801b05000a70800c081640f0007a88028080db31000708806826b01802626e1d2c002c5a92140130080569b0004a480560841a130001f0801608000650800313043a1d0026080079f03f6b880100802c09053e6880180800cb5003678803e08001075f5c9480dc0800f2902e194804a080039707f1e080ee04eedc00080803e0905a67c800a080103d004ce08020,
  0x1efe10001e0801bd7078834802008005c905908c8088080013307893c80d208003d70040e0809008004cd003e4084d4080026b00ea7880929619ac009c01d1dc000a0800d2101a0b880bc08005a70198b08016080099b009bdc802a08435a9000150803e0801645017e9c8042db8530007c02f0b800ce085503d000064803c0800a8101a144800a08002937304108068080038b07cf40800408018fd05f0b8802416c77000140815adf00041880220800af300921c801a06fa30004ed24714002402826400226126d8004e080281b000654816a0800f315e34388198d7a1b8003a0801b650e5e9c803e080477d0011a880160b193c0038080176300683c80ae0508a0007044c7c000e0874480016815df3003f40697080090080073726908880063ce8bc004408017c901d864800a080080f00a2008020447640000408039a702f2988030a5ad88002408003a10127b08236,
  0x8005db1f024080c402ca18000808098c30010d8802e082369300045c801abfe7980058080ecc9000e28800c0bd99000440544b8006408002870411008008080ca690005f0802a036bec002e080130d00edc0800c0be8480186085dc1d00021c802a0e50080002703eac005a7a741000120a57640030101c7400161ceea0002408ef3c300001881fa08c243d00004c84608c7ffc001868e044008c0801c3d0017a4801808038dd02b0648012080028701a6a8801c0801c190024f08018080033d00fae081520800fd114756c800a02a55800020801093036bbc803c080036d05d16480480860aff00014c8006072470000a080276d001d4c80900805eb7027f0c8074080069d44401c802a0800d2b81cfa0800604580c00820dfe90005a0802e3700203480aa080735b00032880a208001f72917c480280515f400300804c570401f4821e730e880054081e6370002908010,
  0x8438c000a01d880003c0378480008249f08004c08128ff00012080ea0800c25003e04802c29b114001c0807b9b003e948008080357b00aad4802408041b7000cac808a08012370fa3d0803c296b8800702c64a803ceba5ecc054c0831f400280800fb300156c80188ac81c00666e4a38005c08037f1035800802a080221b0013e4804e08021dd0bea30802e08015cd00c9e48018a0368c001e664cf800023b1c14001827c76c0046080018d04f4b880480800a8b07f5a8802a08000df08001f712533500020877b4500002080c41e65b8001e1deb240048082e43300018c803e3eab30004c6eea880036080120d007d7c8168051a7402180800e5947c05c801608a70cf000060801e0560640002558e20001c0800b3f23bcc8800c06e970001a7d6eb4003c080a295000c948058d8b334011a08000c50800107255a8103e604b5fc023a,
  0x80040700f424805a08001d3030e80857641c674001e0803c8901b278801e25d65c0004080ff8b0002c4802a5ba94000140800e750026d88004dbe1300054356118009608001010978b4807808b4817000024806e08071c9018e30806c472e58003a33e574000201c520003456347800841d3370007e01e21c001e080c3650008e8800c239be0005c08113db000ba88006c2414c001608009c7140c70835a080025908002bd029965000c082a3850000fc800208017e90011e0801208023f3048674801c032ba40068080028d07496c802208006530124508068080e76b00026083760800f0d1d1ffc82dc08009078988fc800c08011e700c9fc802ad2de9000440800ae50113d880120828ca90000dc8028080841300021c805c091eac500002c8006080148d0b5d90800a0800e214b143480021000011aa70f8806c48e96001bc0a3b2800060c626c003c2d9b2c0036025f780012,
  0x734948003a05c91c00320800097019c908036080b62f0001c4804e97e4d80016214efc00300850e4500003c800c18402c007a61d2100058063660069608007b503e22c800208006fd1b2510800408016b50028f8801e08021b30037ec8014034844003c0411940012d541c800420f0e44002808052bb00162c8020604b04009a028260004a0800dc703c5bc80180a0114005808711d900003c8032080026508004c700fed9007034f428006608001c185cb9c8038080654d0132a4808a08003292b6b9880422ffb1c003001c12c000a080636d0002a08038089955f000070804608013f903aeb480500a6dfc004c53448c0018080621701c9d4800e1d4560001208009e360b6fc803c083256f000154802a0809d61001b10802a02392c0054083fb7b0002fc800c08001a302d6a4803608093dd000290806c0800509151c18802a02767c005a087ed030000b0816e,
  0xbcb9c049e076b08001c080002f166020802a080011b058fa4800202d8a80042080a1ed0036c4805808030e500c924805a037ce00032133bf40064080127d000ffc810ac41fe000243c1ce800040801eef008c708014080030500c9f880b22f3dcc0062080006131a380823e4f00d4002c04b7040054ab3fdc00522b9e600036080055d01b174801448de64006008000b5176dd4809a0815a5b0005b8801a91b254002e0800f31190938802a080f0cb0001d4804e022a8800fe0689e4003652255000060353e4000601dc180052056fdc002a84456007e802af10001608012d1101b5c8020080478300551c802e019a580068051278001c08005cf00c6c080d408000df6a90188046315c6c0066044040001e2f6e740074355bec0096080010114d6108012080e7e9000494800427cfe4009e,
  0x345b0003a0800071030b4c801e19de80000c0801b550f10c8800c0803e57017af080c6080425b00059484040549ac00040801d7b048f548014135c5c000a0819afb0005b88072082cd830000fc8050813ff4008808299cf00084c813e08d9055000018805c05137000e204ade401da02f658002608010250037f4807608009d9071700809e1983d4002e0800517009ac88038080098f0ba9c880343a06500044080018d7455b8820a0805aa9001afc811e080548f00517881f80548e800020802bcd092a448036022898003c080201b152e608042080cc23001ce48006080041b00b450800a08168490021fc810e08005c902076080262f2dcc001e040f480018082093f0008d8817204053c001208000f103a020806e15f52c005a08082150007d0804008000131ffe30822a0802ff90044a48040080220900192c8084080275500773480241b4734000e0509f0004008020ff001650803e,
  0x56070002a0259ec00242fc1b4005c0806ffd001de480460803a130082b0819a08033a101e7848006055010006001a71000e40802cff00a77880b4262f6004de08001f3012ef4801e08008231402c8805a0820b5d00090c8014081eec00040802e3300054c800c65b5540038080756b019064804e0800d690018a08024c9ea3800460ba9240030080d5df0082bc800c12a104002408024d90b6814808008002cf03db4c80060800493005bc0803631316c002e08011e7009b8881940346f0006a3d5abc02ae09c4a0016230aae400f44f6b3c000c08000f1080031d0459fd00140b098c00280783fc00480800577070734806ca09d1c00aa0809dc30001b8823a08057230145648030080160f0021148046c727c800383148e8008a411ea400600805f63006b0c8004032bbc00120807633004998806c0803ee700270080542a7f680014,
  0x8014450518ac8014243b9c00063c24e000122bdbfc00dc07179c001a0801d75030dd0802803c84000080803d1f0012b080160bdf6c001a2e8010003c0800407012c2882b60802db300269481a008000f10265348016080002b08001d33c8a01003c49eb880078083cd5d00004880620806f170022248012080018d01111081600804273002a308104080637d002d2880220800509084084804201b120010e08018df0ef1b4806e08008bf01bff88018080277700a628807c1a0a000042085a1f700018c8032bda9180054083b113000070805e080bb1f002a248002250f700132710e6c006608000ad080024107f8810082a48a04005c369d9c00d6301e18013824ad8800680800b1b4d1e788022080cb650003e4805603912800a0652c6801041f21a0024c081331f000478802e38eb2400ce0800f530557f080540b2798000aa476cc006008000ad0526148012,
  0x16b8880050034028000a0800a8b083e5c800601edc80006080bd6700012c805001a5cc00786044ec00480800bcf01fec4803c6a0dcc004e08010a50239d881a8268698036003e628002c1f0910000c534488009a02a4ec003808002a5254f9c8006080341b0051b8834804797801f801ea4800360d72fc00160803d2100a5f0802c080082700a598801e08018e5003ed4801c02dbdc000c1b39b4001209812d900001880320ccfa9b000004805836f09c003c0804b07009c548020aead5c0010358df4001e023c40002c084b9e9000418802a08009ad8a469c80b21200f0000203d3ac021a797808021008001b70273a8815285eee4013008007db00270c81e60250680146081751300013480060800443003610801608009eb29d6fc8044844144005a03c488001608001e708006b900d4c500320805c89000b488052,
  0x81dee500141480400a755c0026080afd500025080581528e0000808072cb000a1080c430e4a8001809b268005a0eee2400ce52a16800280835929000198803c0800397073d4080360800cb3023b74803c08009ef00dd34802acffeb8003c08001a5080022301fef100120801139007554805404dcdc001e0800f07022f68803e49b4cc007208233fb0000f8800408024a10206a0801208025bd00b61c801e08000970981c080da080762101b62c80160800257072420800c04054800123523d40020080240b0060bc80160805147010e18802408332330000f08062080660700892480400800f0d004f8c810e08005cf09ff90809610ee7c002a080187f10137081860800dcd1adabc82400800b3f025bfc84040bd13a1000004806a080149f2537e88012168534003e0312f80012080bc8f00046c80127e0a40002201cf8c0042080008b023c588002080a5770005cc80300809ba7002b0c80e4bf564c000a,
  0x81c17b000118805208293b70001d480140665fc000a0813dcf000b28800608057770004a4802002fddc000a08008ef26ba88805a087834003c0da91c0066080024b74a870806c080023b0146b8807208005d502f604802c08026290015ac807e080336b0357208090080017b090bc080041fd74800060803c710006848138034c740008080068500ad44802208008bd005ce880020b8464100000486c64081d8013008010390017b8807e78051c000c0a008c00500802209069604802a0ee310002a0839ee70000c480580803457001a64812265a5d8000c01b5500028080040f00edc08054076128000e080101f01a29c8070080008b03c36c80720800713021528809c579c0000120926b530000248096080006b05c730806e0803bd100e764803a08011c3000d208026071e9c01e008032e900258481ce080136d020e188474080de4d00203080046fe448002c9860b00010080003b0a0350801a,
  0x824f2f000338820808c746f0000488206080228710da1c80f60808f83000700805a082101900007480222bda48002a02058c0008085009500023c806a080035b03bcd0801808002230580e0805a08011c50a21148008080092b001ff4801c715d1c000602bcf8001802fc28003e08b192f00001482c401f13c0270b6f68c002e19a38800421b8a9c0006154c08000c0532800014080033b1279b880160801709000fe480540804db3001e6c804a08098dd00031080423597dc0040080125f000f54800c19e6fc0078683cf4005ac165f0007e080094d0a9a4c802a3871e0006c080534500a39882de4474ac001e080123100545080240866d1b00011880344bab600012080014b0298748050080020b0998cc8066085c39500007084020bd69400e826e92c000c08120790000e4801208050d5001a40800c038f28001208185f500012c800c07b1bc0062,
  0x800bdd054a9c805826f1e402ae0801cf305c2c083940800e5d2053c8809e08025270024dc80040803f0b0009fc801422e91400240801d390ddb04800c080348b00b20c801e0a9c9002162cd37c00240800751005294805e16b420001820e4d0005a080010d04623c802c080029505cc54801009b73c004201ec00001e0fbdb400b408012b300216c803607c05000a2080b30900030c801e080064706ccf081ac087e5ab00003882f408032630011f0804608011a701563c801808031910573fc800e080501d000338803a08006cd15b904801e080389900106881880303f800d8085ecb1000058803604341400c40bd8c4002c04550c01c0c2d684002a080014b02a6a8803e081754900025c80fa080cef5000648801208184df000a2c80066c8178003e0816439000d8480040930fb100000c801803b01c004a080524b001520808e080116f0871ec8054082ba8100090c801a11ed4800f0,
  0x426ac01b4105d2c00500834b830001c4805844db34006c080059502a0e480320bf2e800160806251001bb480202dcd34001e0ee3d003dc080026b080082700682900120b241c00440804fa501aaac800a08082610002b880560813e65000394801008020e7044cdc800e080043f3318d080124db74400a00807fcf00717c80240800dab0c69b480aa08093b3000430803c70e2f80070080037132c5f8804e11c3c400384927540550053934001a019e38008aa1c45c001808034e1003eb480581af4b4001e082f1a30001688050021b38012a3f3dbc01141aa02400120800293034098818608001f300c78c80480800f531da174800e08388a50002b0800c01e7a8009008007ed142808802e0807e67002544801408007bb00233c80121cc5b0004008021af068430801422ae8800060f3ff400220800b8d0ea5e88014080041b01c7b08006127694000c,
  0x80694701202480f20804ed1001c10801209416c00d808011a7016294805403628c0160080006b5d1f44816e0800425080051b005b6900320354bc01426c411003a212804c0114577c8c002a051090000e0d184c000647fab800182f93c8008808fb380014080013901df60801808068030022708064080bf870001f8805008691800103e5e18006e01d9d400904d900c0004075b04001a02f6b0009c080011501722880300f76880034081e6e30000f0811652ce44027065f074019008038c9007734809801cf2402fe080008b01fc9880c6080143b00264c80180803cf10041ac805a5484d800560400dc00360f4b70004e08002330080fc8004032f1c003c0d7c0400060801931184098800828f5b8002a9484b40052c527a0007a019a0c0012083c8d50000e8804c2859f003f2,
  0x8024d7025b5c847e0801565002df0800c0800d8500154880140806e29001ed080460813cc90022d4800806598c000c0800c8900236c80940804a0f0003fc803002ee9c003c3ade74003c080013702d9fc8002080007f080024124f041004e080b6c00340800c070022ec80fe5ba3c00022025d94000c01d0c4003208000e316aa80803c080089b37d63880040803d8500330080d8080a1c5001590800208006235208a480a24aa1a800285fffb800f808179fb0002d8802e42b43c006e0801f7b06b4d080786e0ae001ae01efe4018811dc9404901263840020155fcc003403c4440060080219700f4bc8038d35bcc002e08001bb19fe60802c080107312ef68803a2d216c00260802fdd0005788064baea000144080460100bbc8800608003fb03c1a4800208019a3001cd8804e08015bb00134c8016080207d09ea60801e89b3bc00320804bdf006a0080f6086866500011c8040,
  0x80038f063700802401cdc80054070150000c088834f000028802208009f7001c2c8018080013d07904480e008016bd000fa4801c08039dd0049d480f2065c7800340800ab5036cc08018080042500a470801e7f719c000e08033ad029288801003f1f80006c6f6e40014d8297400780804e4f002794804e085274d000038800c08000ef04354080900802c590647e080ba378b3c009a08024cd005808855a02f84c0088080815900ad9480543549240054080031d021e6480d4080160f0151fc80044637f4003c0805bf3000dbc80860930b97000010804609de8400500835ce700040c803a0800cb500537080123967a400061075e0002c08e4c3100003880540804e0b0033a0804c08000c108e8a8808608011e7004cac802e12f420010a0806113000344804208013270084588018093fb8007e080836500c9a480e4567f14011408005db00731c815016bc8c000a081a8f900043880e6,
  0x90410000408062dd0005e88020080095f47c7c880520852b2b000084806208008db008200805e0829737000774812009219c030c17d36c00f6080019901cb00843e4f45a40060080299b00e9ac80125940600074080042715834880240801c7301d470803601f5d4001208094b5001d20803008003c701b080800c0801c990034e8805a029c6c0060080538701b05c80280800bb93df9bc8006081066d000378803808002e7192b988040080001f08000b512190900440591e0003a080103d0011948062d5a2380010d7506800bc092e70000c0a30f9300000880540801ac9149c30800c080036d006428800a080007103d3ec806e0cc038004e0930cab000034802208007db0b9cb8804e08014d50473c4802c059e54001808034ff02ea3c802408045d900151480240802b5501357481ae0801517170ef8830e416bfc038208033eb06a6f8806e02e5f400282fdf3c001428ebb4000c0801acf07aee48006,
  0x8004bd45dd5c805a08004c100c658804003d57802f460df20001e0edf54006e0818f2f0003f8804208028bd0602248030080263500631c8066081370b001828809a36d08c018035dc9c03c8080062320a65c80220c609000060800175080030501656d00b63b7bc8003a4f30bc00081701a400245e29c4000608003df34a800802a09162400580808003000474801208000e9080061f0160390032020f1400060490a8004c0802db3000870804a2034ac002408816c00a008081c700021c82820800b290030908002080550d000934800a08046df04780880081b080800600802f4b0551788142080075126e2248098081de9f00034c81a20803095000690806e067afc01c2029b300118d596c0004806c030008a080b165002c4c804a08057a90029988006203dd4003008011d7068ce4806408021c7000bdc800e0809aff0059988060080a39700068880180800419018c38800c,
  0x9549c00620800233006dc080581f329000020800e2705b72480fc08007cf0063bc8010130b3c0002085409d00017080420320e4002e0800e1d338070806c0803cc7023b38801a773704001008032ed008bbc806e132f28008208020c303f7d4801a08004d5035930803a02c55c002a080151f0943688030580158002c0bdad000ca0801915004ee4805a25ed98000619d034001e080013d1e4740803008020b10d7e20800207033c001c080028133837c803c08034d3006594811a0801b6b0e7018803008014b129f268816408032cb03c250806a3a9a1c008c08045e3001edc803a36ba9000a20800287008fac816808031ed007a1c80aa02a87801f61925f4022408013af0268cc80ca085a5f90000c08006033abc004a0209200012966e8c0004080041b0e907c800e080026908002ab008069001e0e48fc00661422b0004e96dae4002ed465f8000e,
  0x816a59000bdc809808060f500220480460803551004cc88140084ee8100009881b4080009705898080b407c8a8010208450400026909b000300800a9f12fef0805a0214dc002a02f69800340800dff39f9c08002759d6c00180805a5b001544800c080405d0005b48078842d94001613d74800020806449000674809c04d74c010808002c5011cb482864003800066061dc4016a04f5e000f6041b04007608058a900724880ea71421c002a08000df080010d021f61002613eddc000a080082900be80805c08022b7009878804c0808af1001950802065dc7000300a2cb0001210d66c0006117be0003602babc003c15bc3c0052080062f0107e8801e08003350bc28c8044080051b0c2d5c84b60816069000a48803adc19ac01dc43d944000408038e1000a448050080279b001dd48034080cbd5004fa4801a0d24880046080006502925c8054,
  0x2632d80024bda9d000b84adae000540801b91010d2880e4080006d031dd0803c0809feb0009d880300199f800202716180004080017f05ee90802c2d38a80028020b08004a0800e5900845c80fa08278d70008a080f80d057001ce08108cd000374801006ef7c005608002650345c88042080036d005d5c84bc020a8c015c0801f750ab0a4800a080e767001a40801408007510141b8800401e27000860e9fa400721a0ce0002808000b57d50b0806c08003470c29e8800c08007f700a86080240800b1108f268801408004cf1b1df080726ad014001024ec7c002408b171b00009c801e0800ce30486d8805408000f108001cf0273c100060803f7d00324c80301cb9b4002606065800288c647800780800071182a18800805528803a6047b8c000812b204000a6c6d0800189d3ea8001e080ba6100075c80c6081c6db0014708026080421901b01c8070,
  0x8028ed04d75080341c00f8001a1c97ec0022080156703c270809e080033b00787c80420801727012850804006c870000208037f30004fc801c0806b41001cbc800c10a604005001a7bc005808002e70dc46480121b87a80140081e34f000c58800a08023950068c4801e386f58004aaeceec006a08032a7085a70803e08014cb1a7a9c80e20804a6b00765081f8082cd6d000060837a08004c102267c8042080015d0b345880100800cb5001398803c08003d10088b080ea080085107c05c8308080b213004fb48010080794b00021c80542a42e400380dfbc4005a47af400004080112708d588800e08002a1007cac801608002cf080030502de11002c0a6ef57000008803c0807b190004a080540815d9d0015e8804008238c1000a68805a176094000c5b977c003c080205f000da48206043028001e13164403fa080263502e7e8800e307fc401ae0803b7b011e80808a0aab7400920804ab10122188078,
  0x1617fc000c778af40012080006b0836a0808c200ed8000c08038ff001f30805a08010934e2134806047be040058da82b4007e1f053000060bcd5400720821cbb0002a080ba081363f00047480260800025b904a082b80a272bd000010812c08008153f6638812a3b88fc002a081758d000990804e125b14005652e4e800160800cc737fb54800e08009710114a0819667c53c002ab5332000a8096690001808f75cd00006081c804b0f0006810f58000060808ed300d0fc80161c8828005c1ca5d00004083e1b5000108803605fed4006e3f6040003a0801183005c1c808c059d44008208011631eba908110080773500c5f0816e153e7401a4080138b01abfc82c88e542c0030080430f001104800208003fb8e05f88076067fa4000632bf80001430d348009a05916c01880807c810001cc80d2080009d08002ab01b49140c0,
  0x80009d090ad4801e0832a790006f08020085cf0004008005650226b080141f7f780040080043f08004cf0053b900a408003fb116b00800a0ca4dc004e08002a132c2b0811601a1ac001804f75c0010080085960e694801a10e860000408011050b4318806e3e6c7400340802ba3019b54802c080068305b2c4850e08006c522ed2082de1d44fc00660203980028080028349b3188032590c6c006a03417000300824a73000270806608152c90007bc80f808013570cd2348022080085300dfb0801e08003df0252e480020806bdb002150803a03cc0c0014080359b000ed4800609da86b000008802e097ecc001a08006b93f67b88034089910001a18000113fa67c808208047ed000fd880cc08004c1043140808cba86d801922d61fc0090081080500103480a21000035505be0800a080036d08004ff006ded00486b1a8c0096080314b03a1d081348eacd8024c62c83000220a6acf700000c8078,
  0x8070ed00027c801208000df04cb3080207ad3d00076085ab1700021c801866fe640012080055d007ef0814c0837d95000278814e0800293008ed4823a080003d08001d335fe99004a114974000acde0c0007a7e095c0012080445100be88805842c8b8013a0800bcf2c76ac825e08009590088b880280806295002148802a08045ad0064d4800208d7a00010080040f00e100806c088fb8b00004880cc08069d300039080a80805035005640801405edf8012c080021d04cf40c028709b3000500800b29004d30801e105a5400a8080079f0218b4804608003f5003d0880420804f49012f2480080803d1b0006d480480747c400220809da5001a7080720800e7134a9ac829008022030055fc82a408215cb00066c819a080348b05fb108004081d3800503bff480028035aa80078081ce8b0001388032080edbb00109480c0185ca400460803c71001248800c080003d074fa080422aa14c002a080018d026d18804e,
  0x34a6580006080016108ff348170080350900ea8c80040800c2f087f5480620800641392bf08004110da8001208041f3001d3480ce0199180034080007f08001df116ca144aa0800d6901ef9c803c087d02f000054808c345d540022526c08000e080260f02fe0c8078091175100001c80d20801cf3002db8807eb5400c0006081d4af00160080540911f8002e039ffc003838fedc001208ffa800640800c731e6f60801825db5000080800eef0055a0808202027400961c6650000808014b704fca0805a0393340028170d3c0002055118006c080e8330016408066080a33100b28480366468c800240803ed700974082be0800d03017bdc808a0800065081d3082580800043185380804608000e50390e48008030284000a080f7550001508038d65820001c080028108002d700fa0900c009d548003221fa1c00420800061557bc0801808007db157d508078080d0810002208076,
  0x801d3f009864801a76cd080046080017b0a0c2c8002080d415000d4880b8c5dc18001801d92800180800c8303454880060852ea10000cc801a048c68000a12b874009c08008f5103d94800c7303bc002405316c00241787dc003c080eb0900018c8036080044f007e00806665be5400481ccb0c003c08269a100006c809e1ea6900070022b30007a01c6dc002e08000356b274080a43da818007e0801e8f00eb648090080018500d21c82880800a8b160cac80700344ac0092588b08001c08297a100039080560476fc02700803f910021ec80d80809b9f001594803c03a364001c0954b1f00000c800c50ae7c001223e638004401f220004008005c901c92081ac423e680016080017f08005a701143d002c0816bcb000bb4802201ecc0004e9901ec000c080769f000414803c080062b01bd7480080802ee7001c34803408133c002a,
  0x801163000ee0809c0800b99013c58802808dca8005031916800060800b3f008b348028232eb400c6093810900003080f801ebe000940800fa30f6b88810408018c100d270802a0800b9b311d3480ae0e8f00015008028bd007c60812a2d915c021c0800c7730245482d2303b30001208244450001248004021bac0014080a8c100199480ba080f3c1004e6880180804e91008918808219716c004e080036d09c018805408005e7047070801227012c001405dc1c005a09abaf90000108030462fd0003601f78c001c03e6940044470194008e03e8080012587334009009c8fc500000c8012082a4eb0002a080600810b2f001e608092080119b03c43480548e3f7c01da0800ae50113608132081dd61000a9c84080803c0d0006f4800a01aa18006c0806781004a40803c45fa08007808003e5063ca8800208025310fd99481f2088bdcf0000d08010096371d0000308012,
  0x1aa998004e080222b014cbc800a084cbe30000788012080595d000ffc801e300b58001e0801ead00116480200828213000514803a187758000c0200d00044080b3f9003208804604bc0c0140056ac402520b76c800e805005801320c3d5c000c085c5ab000114805a080098f001db880ec08003590a1d20809a13292403f20803bd7001be8806c080da51003c508016080045d00932480140815605000ecc800c6748f40010080064100459c80140800a6302713c800a08003fb0037c8800e080244d0395fc8042080438d002af880401e75d8019e04f65c003255b1180070080378d038a18801852a8f80026080015b02a1e4804e02bcf0001208109b7000b24829808002efa5c4ec82640a0786900000c8102080062f00e0d08110080401b0044f08006b469dc00460800ce5003c78808008014d50bcd0881420801537277a04803608001cf0800223024c19000ed78324000c0802629005924802a,
  0x80020b08004450070c100300800d81149ba08072082a72b0000d4804c72faec00080748dc0024a7c8fc005e01cb300018163920007802ed700084080027700f738802641be1c00420b52f8001e307e2c002208008590e380880265a30d4035a6108680180080039703d0e8810c98ae4000488adbf0001ac600a4008208009ad009dc8805cad5ac00004058ba80012080011503fef4803e084da31000058807c08000a738e1a0804805a69000da4cb5fc01325aac18006440359000420800df300b4b482120800eb15e3cd880702d5b0800d2100001708000a3496a05001e0800bf500ed188012085a3400c808034f100049c809601a108004008000e5654288802608002f502b36c80480df88c0058b9e284029c77dae40324080120d0192f4801801c594000a080c031000198802a080075700d23c8008c742540036,
  0x8005d512080c80340318e4000208561950000e080660e2f9c001e09d04cb00000880127c378400660805527000ff8801201d5e400100e9d6c001408068d101305480400801e3d1892ac800c0805c6f0018e48054080266f0024e4846a2b4d98035808d3c8b0000488036811674005608022f70391a080640800a57002388800808068ff006958806a01baec003c0926ac003c7893b4002c2a1f6c00161fec000026080563902fc8c8028082db65000084806e079cb8001c08000e508001eb0980d100360806e150180e48014043b4c0028083cd13000174800e76f5d0003414089800260800c73577364802e080d4930063c0806c0800c7711902880120802ccb00120c8012239fa0001e021aec00200800989017b9c808e209c580084080e2ab00228080240802351001f688206088c64005a08064f9003308823e0e574c013e080055d878e808210054de001d0,
  0x884dc8000c1dd22000187d30300004080465d00a878803e0b199400126c6c88002a080ac5700016c803c019d2c00420769a8006cacfe20000a08012292ac24c80e00800c25032704806c0803dbb02bd2c802a08043a50003e0803c221a38002808011c51bb26880e60801b91005404802e02e8300048080187f17b560804e08001df287cdc80840bff7c009008215d100075c803808017cb005d5c803c081b7ed00097480186c581c000402150400aa080009d2cff68804c8015700068082c72b000440806a0800359a01ea4806e35edb0005444f67800280804e37002178864e08005bf00b604810201e528000809398800480720880012085bda70000f4802a080152b0024e080ca0610a4007e082c807000630806e0a83640006031778004c301470003c08013493d08d8800e081569500025480a8080021d01748c80b20801efd018858809e,
  0x700dc40092083196d000200820892e8f002180802905005d4080100803d190032a0801e03258c0026080b3770001a8800627ca94001c08000c1080010101dbed000208008050a1e90802403cde8003004284800340d6ec0000208034a50009348142080055d763e4880420802231016b8480140258dc008a5ba6c80478080163329cc588014033ce000423d558c00824174c800b008008c300cbd88054080477d004f90804040dbb000385428a000040c8aa8000645ef1c00660808cc5000f00803c08028f7027d08801811e84800322567e40046080063d2cac78829c08230cf0000b080a00803c6b0059708012081f5d300092480320815ee9000118808a11a254005208002592cc4f080020800449005d7c802a08016bd000da8802209948c000c080002b080035b107cdd006e0801e6d0015e0813008037450033c083f60801d1b01268481c80800b7b01be64801466791c0012,
  0x2076d000100803fd30446d0804e080002b0800151adc485001204b2d000480806fa300660081ec080121d131478812608002090073d481260b7ff0024e08005cf0a712c800a01ba2000061df43c0002162fb0000c0e3bd80016080163d004194810401bd1c000a080122b01233080242c1f78003e236bc400480800a2100fb4480b808008151135ec803808004cd06d0f4814e0830083000060818096f4e00038080023307cf9080240804a6b000518805a080481301c334809008002b302a1dc802e08e2b89000018830c08000b3080015b0485a1001ab5fa2c000c0922f7100002c8006020678007002dac80002970e34004e04f2b8001201c8940028020964002c0800ec3001c4c803a08014cb0160f880260802c3900556c80520800ef9074298819a080969d004bdc815408003fb04167c809023196c0008087ffd300004c804e41fd700076080020b016b24821e08001e7011b488052,
  0x800139285ff080140800df30089f880c00759f8003a0805437024c84801403523c02b0080062b006f0c800c0800fb506831c804808004fd0a9b0c805607c0b8002e14ed04001a080043f0090388532102c3c004402be4c00183c2164002e100d700014210f58004c4b76500036080385705343c80140805d4f005b3480180800cbb01af5c80240e6b1c0028b006f40002090cdfb000050805208b228900002480a20809373004de88008082969b00015880dc08164ad002e80802401aa48003e08005f3003c64801c086e0530000cc809c082655b00008480360800593003f60807409e66910000088112080002b6d52c4806808050fb000bfc804c08008e10030cc800e0803d85004990801e080013900b7a480061148180024080010f09f5c0800a17dbf4004a115d38003c712b200024203d28012c08813cd000100802801d070003807724004501c53200018,
  0x800df3007ee48056083bdb3000098804c08030a902da508020268490009408018df0ec388809e5984240450025294024608078610003a080240801b23002648805e08033d300072c800e08009c70079c08022141084006c080421f002b5c800c08090950002dc8038080250100a0cc801008000890db264806e0800b2d3a54a0804608011ef2a28ec80300800d1318396c801e0811617001278804e0800c250025448084080046901305c806008673c000208000c1035390806c8afe1800180a1e09b000008806a312a5c00ecbb231400880df23c01da034428002603f184002866f66c0264080016708003fd01d8d501caa19ea0039408020fb000858801a092277700001c80180800dc700505c800608045e30003c8801208330c001626173800601bded800020d6dfc000a08b6e000f8765d90003c26db08005a21553400280315240084080346300e52c804e,
  0xc6126c00120231a800bc08003a1533950837e0a477401a2054990003246fafc00783c17b400ee88e3c000b4080038f8ba17881c4080f58d000350801608002e308003a901c705002c83e0c40004021b040024080007108005a70615b5004208404590001088036048aa4005c31699c005801f764000208012533e3aa08030080079d0034c080f403c858008a0800061758dfc806808000c704cf2480f610d67800524c99d4036208000c701ac60808e080c6230097a4805c235f54008408028d501d294803c0816bfb00059c80cc24e05400b80ef2d4020a262a1000081684a0004e080179f00292c800c04a9ec003a08006a300fd98800e0a1c3c001e01dc2000225056d40024082941100060c8024b2efe4002c06aab40054080a9eb00322c809ab0c80800480815079001de8826602aafc0060084c82b00016c8004,
  0x80185500e9f4803608103e5000330801414289800164ad4a400444897f40016080006d080016f06fb590048080006b024288801a08fe0c00cc08036af00b38c801606a740006c08042e300b4d880122b0aac002608003df034178801808002870107a880521d5584001e085387f00037880320802c0f03260c804e08002dd006bd8804c03261000a43bfd98033c080075502495081260210a4000a0800971216450801a051f2c0084080580d000fac801004aba4003c141dd401ee058280010e7296bc00160817e450020b8809c1a4000000c096858009e11ef7c001e9e3090005a0801c8d00141481c209c428002a081d6470002d480160800d4f437b3880183179e800480432d8004ea677cc000c0800283040254803c169a7c002c1f14140082080049d03d890802453e3c8002a0807b55000f6c808008029030175348004,
  0x7a5f9800b60e75a4000c080da09001864804608000ef08001a502c02900120a0d34005a0800223045d808008080028703f190801660e67c003208625b50000a08012080103f0b477c805a080025108005a70144e9004045f7980056ce95340046082390f00039080380843547000220805a7f5c8c004e032710026208021d70050ac822208005cf0566e88522080146b0020c4800608002bd00ec2880140963a11000010800c08019a31fd7b880280801e8f05dd6880787e9ca8003c0801247305340803e081e697000e1480240c79e4002e08046e5001ce0809e05f864001c11a06c0036a78d4000120800dc9001254801a0815b290000f8801808286c1000268803a0800f5b00a08c802c13354c0036329780000c174c3800900801a3f001808812068b22803401164780194080003b1273a080ba08006bb402d84844808022e5003da480020800313016808800c08355550004c0805e221c4c0024,
  0x80026b0084a8804408000c71023508004080a231007cc88024080009520b26080600846667000420811c08062d700050881fe0c9809700000481da0a8a86700000884b627f29c00ba08096fb000c988040085470d000048802abbaae400140cae04001c081b97d00033c800645d8a8004e0801a35000e948008082e21d0001cc80280803f3d00585c800c0814fad0002f48080091e74000a0539d0003208027b90032b48034080b4f700051c802407f32c000208005abc47d68804023e78800365b46ac000c0800e09003b4c802c08085cd00cc5c805a02837800420353cc003417955c004830876c001e0856d890000308042081cd290000b480080809d61004c6c808e08009490050a0801e0800dd312350480541800cc001240f5a8003008003f5028c088008050038000a0d9284002a0e5b0000a80825d810003f081400e0410024a0ae2dc043e081d18b0014a0815c,
  0x6f8384001003783c00549a3ee4000608000e3d8fe588006025a94006804c5dc004c024f5400c6d2310800360800989036d5c84620800067111a08808c08041930004c0804007d1c001dc01e1d800cc080008308002e3024b91002a08008f9c5b174803c03dacc001807174c000a0800049b312a0804e3597fc005608496250001a88016080004307d9c4800c1890540134080d40f000244803c08007570067fc806c08770350000ac800608007c34a80f080061a31140084c7bddc000c5158e40054b3e27c00641379c4000cb0e62c00620a5cc800d60800d4f1ed794847408805c0012080008b02b7a0801404bde80018080e003000da8804e080062f0045dc802e04233000142135c8002e566a3c00c808009590025848012897a18000c085eff7000040800a0891ad500006c801e08000430800577036b710062495734003a,
  0x87eb4700006c80240807b3b000bf480c6080040f0673c8800c08035e70004b08036080502900f2c4803808001f304674480ac08024f704d4b480b46a3824003205f7b001ae2e140c005c0801d75018ebc803a08faca9000018801408034f10011e081364d39ac004e080470f015888801e0bf43c00025cf128001603dd040044650dac0010080241700071483120a72e0001e0809c2f0099248024080d9b500092480184db1ac0024080201d039ef480140800977003f5c80280800c6100369c80080821bc3000094803c3fe5b40072099940022ecb0e6c050403b99c005a190b88007208717cb000094802e6a06980006c73404000e08050ef02b540801c84fa68008026c6680028cd94e800120805803000774801401fb8c00160801d950bc3408044c022a8013002b30800ce08692c0054034b740034080087100c0848068,
  0x8020890c8fac8210a60a7c009808014bd0bf7148282080170f23f39080e42d7588012a0a689c0018026f64003c08187d9000b34801407a9bc000a1b99900014080043f049a0880060801d09006914803c0803d3f00422c801208001c903e140800c080133711b2c880b80801741062568814a0959ee3000024818c03d4dc00660f18c00038081ad490000d080180594a000120805a7f0030d480d0431ea400020802e5b02e1f880842009f000660c4924003a08005db083850808408006a30284b8807e080cdc1000a1480149856ac00d06af26c00f208001a500a46081da05c39c0268176e5c00260807771017ad080280ac2c0002017a70000d00806a00032080247908ffa48024081b1ff0008a48036022e88006001d7080022080384b001b5480ba08003b301d370813a01f7b4007c08008f91c6c4481283337dc00400831c79000174800c,
  0x2ddd340006080040903538880180e76d80026080a7ed00026c80280806b1100a26c802a0801b650155e8805a0800097024b4c80206b170c001e08075b50061b88060557a08005a0816d7500033480c0079ef4003a08002b30b3a60800c80b9f80048080568901b078803c08004630f930080360800ab5a7aec48150080db11006084812608008ef3888d880ec0802bf309919080122df23c006c0800685031ccc805a5f5be00012080cce50002b480460800a1f09507080244e9978007e08003df00918c82d89193dc027c12aabc003a08002c508003e500d771004e08005fb06b81480500b183c007210e2b0004c080475d045c18804a080006108000ad1059ad014e0801e1700190882ee080632f01923c803e01a81000280801183002580802c2a51680006080280300b66c802208002e708c77880140806751008cb0802e08000f108a0fc801808946c00b00527ec001208044ad0025a0800a0556140054,
  0xa9cbdc000c0211340592080002f080013d1146a9019a04b0dc00120790c0000408168df000dc8800608006f1023ea4806e2d8090000a08652cd0000fc80020800713008c78807c0800029112a40806008029a7000780800e0281740004081fba7001674800e5e7440002a125ef4001c08016150021e480a256d69000620803bb900074c80a052a394010a147b08022c08077b9002400800605e254007808016bd000a8c805a095f10027e080095989d73481620e0a7001c25b4da400100f5bbc0006080bf6b0076e0801a08001b700f1f480460806fd3000960804879f650000811be8000582b8e7000247995a8000601e99c001837070400069b2bc00044070c28005a03598c00180811f4b00122c848023fecc0058080fe69005cf48030056e8c00da080c3e30002f08442103fbc002a080033d011f58802a,
  0xda214c003e08dc98000c0803d9d01ea30800602f4dc002e08603cb0000a8803602b2240084080008b08002d701a16d004e04627800540af35000b601b86c000408009e30347648060080036d3163a48044201254000c01fdbc00040806df70014ac8066080005902aaf880cc566f10004e08002cf0e0db481208abde40356da7db800640801efd00114080320fe684009a041ce801e60800b3f011514801aa507a800360800463011494803a080436900aa5880140760a00012080b5ed0002bc802208030df011928800e09659c00e801b60c003608031d5000ea08008363af000340801bd900c0d8804401cd200084080048b116d08802208003df00ae6c809208002e709bed0803009247000460261e400260805171029d38801c080051b025c80806803031000be080144500393c81be08173a70018e8802204ee34000808006170fb9b48048,
  0x397580006080028300a5dc80b8080725500024c8014039664001208029470005e080a2039cd4000a08011630268388062024f64000c080156505d094803608005f31130c0800604bd2401a20800d850d4370808c0800a3d0f9328871203fdec009cc07e54005a0802fe7000978800c080008901bb708030080177b002d90806611ef2c0018080084100c4bc802c0207140036279770003c09ba680012080102b13badc802a080146b00a420802a02637400060809d97000dc0800a031ac4004a0803bcb001e088042093e50f0000148004a70424008c08004eb02c6ec801835173c00160832a49000258800e04a9e400f608001b700b59080304d83d000341d90e800800d92e800e20805fe3007ca480e008040250005e4800608072c70008a8808209807c01460a4038028e4a7e44030008015c1013e64802e2253f000508567b00046,
  0x74a9f000201b65b0002815102000440803775020558808408065ff003230807846fea000ac080044901e5e880b00801f9704c3d880540801871020740802e020f940018080031d27daf4806808001cd2ae59c828c080006b16c344803c08000830800233027f2500aa0800059080015b3a6601012409f9a80032080189d004f7c802e0800047180c4880020800a991a58c48018087764001eb65748015c4c5fb0002e08025e1000894803608006f74c9ab880b608041ef04cdb480720df58800241bfc50001c0982c800060b7a2c003c0265140078124df4055408774ef00011c81ae0800043193bc080081099100082080020900747c8090080103d144474801e01eab000360d935c00429a0620006802461000fc0932713000028800410d8b0004a0d6d8c005e314dc0009e096e7400300804fd90002ec8040d4ef14000628ba980038,
  0x50cf4006608000b308006230302a1000e08007c901b2b4806a080313903b790802a08769c01325ef9c8011a1ff5cc01a4080a0fd00189c8294080349103708c8072081de6d000090800802f92000100805cdd0024c08072d077fc000808390a9000104804e0b147000545aea28000c0801777004610801808006fd1013c0801e0800ffd001a2480640834f7300011480e008004c711593c8288047b6c01ae080165504f650804453399800c407f5000096080016700f414800808026d50857e4801e0b29e8004208453d9000074800c080f85900143c8004080173301c6d4804225aee0000e080645d015bec80040800f4d39621c802a080062f0146b8813a1360e400c42bffd4001408005b30797fc80120a1c6000400801639050e2080300802a010308408030080017508001c9079f21001e08003f103855c80480b412c0012080036d2616308348085012b00012082ae60d0fc00360802ce90b5e388034,
  0xc8422800382076e800ba080138b008ee480dc08007b50095c4802c094d79f00001c806409892e9000024803608004bd01c8c0800e08261c00060867cbb0000888060080e7890009f8800a01b80400426d4340000e080e2430004cc80100801ecb004e84809e080e02d000ec880101e6438007e51a464002c05e454006a0800dfd041a00803e07c4bc001608001df02215881340807a59004210820a08042c5004a2c855611c970000805656000040810d810005b880260bbcc4001218bc38004c081a869000510803c08007130dd598803002cfb80008429e38001c2c34f0007e08131b300165c803008058d500129c8044080107301363c800a08002d7024d3880a462c510001008003b9010b308018080006769b52080263d20a400126ef050000c0789e8004e64ca4400782cb58c0004080d9f1001524827c0954fc00080673640028,
  0x8111df000ac0805a0490dc00ae314c30007e15df540010080431f015f0c80720e08b00036080061f0024b480620808a190002808022080276b00104480080806785004d5c801e08001bb08001f7084d11002409174800100801c4f1d4eb880c60812ccb0018fc817c080371b00250483b40800277a6bf94803a0800a8500d1e8807e080ff71001e0c8068019d9c008808177b3001314801813aa84002a08000d301303880261298ec008e080268f0e6820805a021e9400d243ab98000e037f34011808097eb0037a481160808eeb0002908028080055d064440803815c730007808073ab0013a0801818e8f0008a0800dd3072754801e08037df000e60805e080090500a67480260800209064dc8802e0802947000cb4855a1349d801ae08007cd00afbc80381376ec001cd1ccc4000809d1d400be080063d005b68802a0801b3b0072fc80120800095080009d4518c1000208002b3145cf48010080071f008094805a,
  0x800f471432f8806808057b50007d88010080205105e338803214a1fc001034dae4011408331a5000384809603a980012003eac001380802a73063e7080aa0800371cf77cc80cc0800fd1002c84801c0801cf90ede948228080014b08004c7011a5502a6080009501fa7080021ec8cc004201fe28001e08b1649000014801281cbc800663570dc0034080316d00c90c801a0801c45044cc0800408003710079c880140802287000a9080a0080188f03a650800808672dd000140805401f62800dc04c3e001082c07f0000e08003472cfb7c800a08095b90002a0801a289d8c006603b060003cabd448005a08000ef49bc0480300801f0d04453c80420803dc10026f08004080631d016668800ea96aa401488c97cc030c0e0394012011f94c0074102e2c00a0080035b0c8b74828808040eb0006e48060080194500336c8038033164001e07f0a00012043e74007e,
  0x802d89020508806e0806209000a3c800c080955700d7a4801632db2800060388ec00183c677400747c9ad4000a080008b50f190816a0803023000664859808005a700cbc48006080076179c7a080320800a210019b4800a0801ca3035958800e08014bd01d24cc01c08009850a9b9c80200802da1023fa4802248b550001a165ebc003a05e6f8004e080a5cb00882c809e0c0b30000a0800043344c7c8036080026b047790808c0806fd7000c28809408008a5024090809e291fdc00960b511800c408ece00086087f0eb0000c480360813df900320882faa43c5c023a1d228001e608056170002e480a2034b50001008001a55f0b5080180ebce0002a080116f002ff48054095140500000c800e08030cb0006e8800a600834000214d91000a0089fb090000908026080921500091c801008117df000b1c802a080016700b4f08048080217d0329a0810408016e514c0c88034080078b007bf08054,
  0x22268000c372130000a0804283000d2c800c0e8e0c0042080003508000df44e801003c0804c330219a8802c0801f0f016130805a04f6040010093c240054152a5400902741ac00381ac56c00f40805c330004a4803e08000a71186408004080007f08000e9039f190036551d5400380800125080041b013695001810f3e40090080187100094481ea0800cf102dc48815c08004cd01d10083e60823add00019c80ac0800095080050b02358d00180800d5531cbcc800808011d107e86c803455a754005608004491a5ce880ca08021a110cc5c8050208cf4001ebd6ce8008e9832ec002c0802a130023e480180266440028821afc0038080008302180c805a084ce2500010080de030d04000a57f3f000e4051b8800060800c6140569c80180809bc50019d4807408009ad3b666c801c4e045c003e10000830ce69080120801d39001d54810608000fb0bfa60811608025010007fc80120823a1d000b908064,
  0x80051b09f120804208268eb000ad4801a080a1410004b880f6040b640210081125d00038c80a6081956b00015080260805a17024124800a19fe900012b1ffe400080832ff900019480162076f0005a080091d07263c8096080016fd1c4f0809e0802bf900638c819e0802c41000da881cc08002513d48e0823a02d68400780345b400129b110800020ae2b4002e080039701bf188042029a0c00e0bae434009008001fd2cfcb4802e086c95f0000a8803802a11800040811ce30008408036082f9a100027c801a0806037005f6080d2984e54008e02292001ee08005ab0060bc80220800b650a7c40802c0800515086458808e080064d0031d480ce022b5000ee080055d03cd44801a516fa000540801025324cc880040b8a70001a0458b402b2083cb8f0000588052080b4c7003cb4808a08020a107e9608036166dac003c084b3fb000054807e0802e370510c0809c08001af08006a100ae4901a0,
  0x80356f000d04804c080457f03b4cc807a2fef40000c08000830800419040149003a58398c000c0cc66c002605a55000220805ca70011348008043a8400160aad30001a080008b15340c8004175614003208017091383d080c4080169f03a09880c2080e0f3001f3c80cc8057a401f0080ca0900045c80560811c3b0011808018080019900c230803c219dd802521cb5b402681fb0b400260801085041a58801c287b200096080149929fc34802a4e4e60001e080276d0297248012103b0000c0080040f03bb808014138fc8000c0802db500b740804601ab5c000808070e50005a4801e080c59f009878808208079d50002c4806e0f0298002e0800cb900624c8042cddd4800244f2ea000300800d8b00210080f20a5e9c0034603b94001e0803cd1001a588044c229f0018a0801d99005cf480f801a8b400fc0801127001f64810802cc0c0022,
  0x1f1dc000215dac0003c08000b308001850158c9006008001370485a8801215e18c008408512402524e849801a20804a03015774813e080013d0273a88002080486b0012ec804608014a10262f880381d702800720839440012c1f7f000221531ec002c160e44000a08002770081c0802c29af28004c08069b30002708168061c80029404fff800600813d8001a0b5c8400582f436c007a080002f080038f22f9c1009a0800e57001224803c080524b032cdc801a0800067080010d35a521000408bdf41000048806202da0400c602b31800400950280014080a3db0090a0801c1102f8001a080025708002ef005ead00360803ebf00aa48802808005db017568823c7004c000a00800043080033704f501001e080020b080028302250d00440e1a1c00060801b4f0092b0806608050350103c480520339c000b408000c7b965388564043a7000de08154b5000264800e0800a8103c8188036,
  0x80007f01c38c81d608025f700081880300814707003938800a0da2a40066081378d001a288062080efc5005edc80600800ce303cefc811802d87c00060a22e8001208004bd003d5c806215ab80002808002f908d0908002256f54003a08036e3004308806e080025f00ba7c804610000e937f5f08014033d8800180802fb300761880280800d8d0ce2f88054080004f0a1700802c4cc468008808029870a5b58820c08003b908003f500568103a208004073b90a480e4080260b00071c800a0802653005460801832481000921004b4003a4c5678002a08001bb03a23c801205d960005603644c0040b2b234001e0a1088000209cf0400180806ebd000364807c0800047080096b03cf0d0066c696c0005008003a909f2e0808e21c27c0002028300000427838800181c61880138080a3010077b880d80809a4b008a48804409464f100002080a008000b30d6860820408210b9001308808a,
  0x80295d003354803e0c0a70012008008db019ff0817e08b7625000054835a080064d30d4a0802c0243c800184baad800663aa1c4004608000fb01dc40805c719018000611a37c0016a502d000c008010c90158d08014080187f001ac880105d1608001e08003350d56b4801a0801bd100810880ea0e4734003407cac4003e0af52001b07abb80010e21f25c014a34fed000100800ce50368d0800e0661f400d00800e6b06c21c800208098e300f650803a03891c00260802027023b9080120805dad0003c480a628d4c000aa5bcd5c00d6080035b0705c081b0080336700a32080140804be5003f98801c051f00007a08009a900305c804e0806593016c708028082d54d0001208056080be15000754801008001f700a4c4805440d1cc00600591b4002008038c900098c807e080684501f2b084e408001850ec83880a813d388002001bf580022,
  0x80275f004e0c800207178800520801e9501b81c80086750c4000c06176c00120800a670189f88006080153d157e2c80229822a8000601fa340002336508007608199bb0001d480680801cf305b1d4801e318f400082080b647009aa48056137ab002d656c7a4004e080be2100017880060801b6b02ec6c859a096b08000c08018f5003bf0800a0604bc009008ed329000054805002712400a07b7ac400180391ec00020800b8d42acd88022083034100080480060cadb80024063330004401da5800220805ba30051fc8066c2a5b8004a08011d700884c8010049bcc0030080139325a514809c08000590574d4810a082be800760800949001f4480141168c4003a0809073004830807208008ad01b0b480420804df901687880480803335000c78805051266800dc582cc001160d7884012402f784011a080160f004ab88006,
  0xa5a7f800760803db50068f4802402c514004208009eb004ce0808008199f30003a0806608023270015a480400800977704e74800e050ae800541e5390004808002a5013a8080060804b650017d4819e08012412405c881aa0555dc003a1b0ff0003c0803c6b0178f8809232d62c046803ce540076080008308000899b980900120801597001df480540801565006b7c80120814bd3001428810e05b28401101c7174001c0801f97000b04805475c39c0012080011900e1d8803208002e34447ac803a0208500014306178001e080060701ad4c8052080085d005568801460a0a000067981e400167494d8002a08009ef0a5bdc807e0802683001b188068537b0800487d45c801ea112374006808007370228dc8142081123f00195085701007d0008c264068003008005d5700f588082115134002a0266a00060124c20001e07cc8c000c,
  0x805ffb000bf0807620274c005c0800de52b6a3c801c02d6fc00f024a4c400440927d4002856b1ac001408016ed10043c807818e854004e0cf90800340801fb50320a0805408002f9250638806209316c0058080259d051e648098c64b9400161216f8007e28e98400d4058d0c01a20800137cb6880835c16cfd800960815265003584804e047f000042086a040004302cc400060800af1019308808c08161710000b080ba619edc0028053c6400660801cb70600c0805c0801723062e7881aa0803c65002e54803008006fb0057a4800aa1064000060f16a40012080152500e7f0809c0488b800500819db9000ab8805e65f454027c8f022c01d608003130388b880d808064930005a88058085bf390000488026058e44005208005cb8417e88138191b6801140801feb02cb50805419531800301483980008,
  0x63e4f8001206a4d40018080015d030f74800a0801471003e10802008d7f0b000070801e5a86cc00540853d1f000034800c47c32c00960801bd902de388034080011904ad6082ee027504024c3babdc002a18c558003e0859fd100019c8004b86ecc00a20800a1f159a50800e0800a630184c480062ecf48001e080008304ee6c80546ddbf4014e08fcb802d063bb3800240800b99001980800e20279c000608011fb005df88024080023368d530806c08001677bba98801608004d546143c8014576c8c0018abbe9c00be080503500bd488026100008b0c6ca480dc081735f0003248002021cd0006008009550bba30800c641f98009608000b3080019107e725003408135d700048c82ba080007f01d4508024080cab500014880100800a75010728804a5c4f8c0046080539900451880146e9fe0038e0803b5f000534818802f8640058080662901992c800e0801433001148800c,
  0x80026900c8a080f208016f9000b1482b8080107908f10480f6080004908005030cdca1018a0808af5000aec807808009ad0e925c80020981d15000028808a06b3e400100800d1f009f6c805a31e0f00042080121d005a3c8102174708012e0802a6d0061e4801e55889000720801c7300296c807c11d45c00241486140030028e0c00600350dc00060800581006240801412230800462bdc4c0092059fd8001e09eed2f0000148018080073707180c81a208003a99272e8801203861c0014080033751019480840800e35003364829208008bd6156c08018b94b70004a08152630003ec803c064dcc000c03352c0034080ea5f00039c813821ad1c05543939a4003c0e84e4000608003f537f6d8800a094771900000c801808001c9018b94800276016000281af6d0000c6d660800141f0b10004e03131c00aca2906c001e0881a00044,
  0x80bd8b00079082940a5ec8037008007730a38488006d4d99c0012149b380092085a33d00003480224a9550001e6e2c44000e0f5db800ba0805da3006bfc80f61d85380040080c7d5000a38802c1ea1c0001c08005f32e00688066155f640186abd410000c0980b800603b4f4800020801855008f9c80068d72e80004087540009e08c85b100008c802804b3840014080085900337c804e080025902e55080d208108eb0022b48144080432501624485ac12397c0100080035502952c80540838d0500005480140800db708a64480ba915028001608016eb06051c800c070c2c006008030ef0770c480020800425046420803a08003a1003f0c800e38b690007808002f924a760806a03db6c0066077b8000300802b6904a2e0804e0aa2d4002ada0250000e0c1cf400ee089e29d000018800894fc78005e080081553dd8c8006,
  0x800d81001548804a080a09d000164803c080364f072ddc80663cdd90001e089ec770000dc809a080c18d000c6080442919380250082f3a700010880ec0806f65001ae0809001c28000e4080024b022c2880120800071052e2c800408000c10800409065485001e01fd7000960800a31001cec804e08001c108001eb047239003e080fa97001b1481660800be1370440815e0804f7b0004cc803a080106915dfb0802008007c902ae5080660802921072e2480ea0a23100106a088f4004801ef240044083ad750000dc8016080010f08001a306d0e100c004c620043428fe88001c0800955002f40805a080468d00e994800e08fb5cf000010801c031e48001206c3e4001e9b68c8001e0800ed5001ddc803e08072e300032080400803d210167a0801801cef0000208036b901f32480480997da700001c80060800755005ad0800ab2d184005008002b300a84480247acbac00a808010c9002b64803008002a500ca1c80fa081c71b0000f080e0,
  0x800dcd00945c8012025488000e0801d4b0a66f48052081802b000198800e0801a05001c3c80240256dc0058080a4cb00548480921338e005a4080059908bd888050080006b080010d0a2459001c080061f01be40801e080062b00902480180f3d8c008a09f5400012080976f002274808a16c7580014082a1c9000160802a06c76400180801d5d1be95c804c042fcc003c0ef5ec00202000007cb8ec4802e081bea700027081a00b9e900010350bb0004408d4183000038803638bc6400760803d2d0476d0805004b550002228c62c002649474000460cb31c003210c79003644a5c680008081f5b5000c98807c08002e74d0400805c4b998800820c933c03f002ce4400b4084b37d00009c80ba759708000e080020b03cfc480120800d8d089fa8805e0831a810001d48024026304001235bda00060671ca0000e08daecf00004c802e,
  0x40728001e0800f4f006abc801a081714f001dd8805808023f900e7a8802a0803d79002904801201a190001808019491a0e20801e0287c400260801c330015b88066187c9400781fc27c047e584ca000382a029000160811821000294806833f5740058080091d010494802608002331af608800401b810006e08167d70000c4800408005d510c89c807803f3fc001e08000b50191a0805408003019f70c8801e0840f850002048050032a0400062af7f003e408223a50009f8808a77734400340927cc001208000df2d7e48802436eb2000720800fb31aa9fc8012529068001408067130011308034d8bb68004479c48002e208009a918f5cc81bc026b9401f0945bac000c080009508001b103672d0036081c2650003608008080017b01aa50801c14caa800540c6150000e210d1c00340827ccb00012c801816a16c004a0867c6f0000888016,
  0x3a5cd800420801d990126248002082112700053080161597d4004a01fb70001012963000800751d000420802da904cd3c80420814f570000b880040228c0019a080138706a71480ca0fade8016a23b17402641376cc01364d9d30002408001f33d7958805a08009c7001fa4801e0801723002238802c08028970018e0804201bddc00460800c9503c8708140080001f088db08030080063d084d308028032ca0008416dc58002a080041b864c6c80b6083678003008006a100ac4880523127ec00420800047080010f158b510012080036d0343bc80600807efb0018fc800801d53c001c0800cbb0ede7c80180801feb0025a480600807703003ffc809619e58800200335d804440800679809740825220d304005a01dc08005220bee40008075e8400b80801c73000804808c0801c190027bc82e6084644500012080060802363005e74802a02b680000c,
  0xaedc98004408135af00014080160802353002304801a080ba7900016080160830049000294805008007130ce234810e08043390041788228080af27006da882109068980082054024003e16b57800b20800101080033b02f095000802e59400161000065029a18803c08239390000f0803e08025ab0646fc809c08013453543f48070c27324004e080f52900504080501cc520001009f1800044081825d000e68802e08002f96bff4c8006094ef0001218138c000c08008bd0106d480121a9a30004e17ad2c00680819bc02f281e3a00042080061120fd6c801e080006d0fdce08014952e8800040800b3f0a7c7080ea01fc8c005a0800e3b165d98803059f268005068a9980184083ea4d00006082dc1608780054192f00001ab883640022080013733bf2880080801df5002d8880b410d5f00042053594002e080022d06bc70801408b89850000588028,
  0x802b690016888070080023900ade8803c1f3bf0055808006fd006660800c0804b0d000d9881ec08009ad00f810802a5c181c00c2c54668003c080061f003be080040597a8003884f638002ab1a5bc0022080202902a8108030165330001a08010e700239c801007b7ec001408047830006c4805428e6c40006080135d04028080102495a0005c0800e5d147118800c0800859006710802406cd18008a2a43dc000a08005bf003060816a080296f0064648012258358045c0831ac3000530806c62cb28000608027c5006fdc806a100b48003c33a1400012080074f39762c8084080100302ca3c81680807b7100045c817c08009a3198754801c32e9ec00262a375800041cc4400132637d4c00080a7c54006a082e3270007c8800638d4d40012080189b039228808c022f90005235b9d4002a1b1218002408024dd007ef08054,
  0x27c15000244ab278004a13be84008409004c00ac934e6c00300f2bd400126860d0001831e420004208072950060fc8104348af4001e08018d700e72881501176e800240800f4300bdb0803608078e5002c4480720801ec706b2a0804204305400366ec110004c94444800260553b4003c08020770321c480060800ec30086a8804808016d904ddc880f4080041b008e5080541381f8007a08019b10020e4853a0800175093400804c08002a500e5c8801e01d5bc00268e736000460ffb640006080883d004458805c0800509051e5080540803f910025d88042033a0400a82613040034080003d041d84806e030a700046080125f05274c8110080881f00031c8078086375700004c806ad195e0000e08014710029b480060800e57005818809c29f000000a9cf444003608025bd000a80802ab3b4c40054080035900429c800e,
  0x800bc3025394805e0801c2b02fa48800c080003d05e170806e110eac00f0093de6900001c805e4b52c8020c63a0c000284f27b00038080cd9f000700803408006a13d5c488002a0de9c000c080141b05b3e4806a080042500e53881580bd338009a2461440068349aec04120800d85001530809c0810337000168803ed84b9400c60800fe902b7508040d2e31000060800d790016bc8084080468b033f0c802408009f500d88480140899e4004c080f7730024fc801a08000f1012ac0801e080179b03bfec800a173310000e0806fbb00021480c408037df022f7480142a2a7400e4a6dc8c000a14a1f800242047800212080fa3f001024801e02c5a001bc08093dd0005d8800a0876d1b00014480680807aa10029bc80ac15fe1c03e6023ae001ae080094d0055d4801a080012592e8d080040806df7000a988030158178000e0227fc005807f5540006,
  0x3dc6b4000c080c3e90005b4801608003d704762880380802027029038807801fb880036097e4c000c080a7fb00032c8036437a9800042f2cb00042130a1c00140801f490017e480540806139000f74805a0800d790196288006080064908c5ac80de0800bfb23f9608028080746b000870802c076708002808072ef009b58804450c960004608177350011f480c80803a4b000a9c81fc0818afd000564800e08046df0318b080100800829030ed0800821fec0004202c96c003c083ef2d000364806008002cf00ccec805408100b10003448036209e3000880800d690079208024082f28b0003488050095d51d000028803c080322903d400801c0804903000b28801e093d5c005682ed600024023758001ea10284001203051800241032b000b432e888001e084b1d5000274803c08ff9c000408070e500ffcc815e05c410023408000df272588800a080025f080038f02787d0038,
  0x71280007e0299f400240e211c001408014a10011bc800a21a200000c04e978009c4b2d3000020800463003c14803c080099b09518c807008173a70009e4806c16c254000e4f85600010080085129f7c0807208003d7d62ccc803c1e42840042b5fc20064408000352777d880301ebdc80058c343f80050031cb8000c08173ff000130800612effc000402dabc009c14c19c007e080021d1c636880185a5a180002909a8400340371c400620805a2f0127788012081857b001f9c80040960c7300000c81340801e17003fd4804808013af0c58fc801c081b4b70000b4801808040df04eb7c801e11fa6000080805f09016bb080760800133043044804e08051490077e880cc0800dab1b71708456021024001202832004324af6f40038113a64003a0818053001d58804a08009d90163ac800a080329903c9308024084e19d0000d8806e,
  0x59250003c0920e8001a086f76f000164803008000e50fd754802801bce400d408035b7005e0c80c608002e704bd60800a080b99300537c80442479e400220825165000180803c9c1548002c080819b00bb1081d202fff402940a9023f00000c840e0800665242a188014075f20000c08006d902c9d8803008012710207e88012080084102ddfc805408096fd00031c8046450f900032074bcc00062a1de00034081f2ef000138808ab46fcc01028446e0000c0306d80036022494001a0800977237b98803cba8c9000704bdd700002431d9400180802a830062248060097f0ff00001c80ea6076a8001e1b70cc000c0800f4d0134d48004080073701ff8c8026034a2000c4402348008601d9e403fc0800ac1033bcc824602cf4800061a20ac00908db2dc00060c55d00070081d5ff000b108006080021d5d4e2480d2,
  0x8007f7b397d880380808aa3008d38800405694000449c092800300444e80004080453100d5f0803008000c5024bd0802a9dc20c00267e3830001c22c1e800360cd4dc04a608000b3343ae08160082bc97000060805008145b700020080040802bbd001b78809808000672d9bc880040587400042080c9050032dc81160801dd70ce350802408054df019cb8803c0a9eb0000a448f8c0036b1471000b02e58f000be03813c008a0800035080032b0a52a1000602988c002008188c30002bc8090080f7ff00061c802408013f3002fbc803c1a7b2400dcc316bc005c103dd400ac08015910046d48182215e5800360800ce30029b4823e024f00023c08004d5080078d002f0900d008008bd151188800238755c00660803a2b0032a88070080009d0a76588024080521f00087081a608297bf000134807e0800313160808804c08071330083d080060801ebb06da4c806e06a6a8001c,
  0x80006b28f93082b06225f0000204f93c042a0800599996198804808031ed03d158800205d71c00240801d35000d04801e9504e0001008002e70213c080325a721c00040aa452900000c8024080004f1869e4801e0801d23001fb08054080041b43dd1880360804ecd01650c802408501a7000264802403399c00801596d4002e080128f009f90801a08077d5000764803c08056b100068c800608001eb02ef1880709dd9b8001e03d4c4005602c030000a0800fd32b70c4801a0800d870014f8806c0808fc90010f0802801d16000922e59ec0216080084100275081b408524030000a8800608002590168fc801a1e2738001e080119b00d0ac8052080753d001398802408038e30009c0801a0803b5904efa4804608002cf09168083320800617007414802e080025f242f40800e16fd0c00ca70b0f00092080006708001b70ef255026a08000970767d8807c08001cd010b60803e308d8c0072080364d019c408004,
  0x80785900057c8032081ffc1000188805208009430413ac800e0808a350002c88072081140700182c81362812c8000208025b100850c8030956bc40006447e4800040821e89000480802ad2353400c00803ca70553ec80260803d7b0013608076092b0d700000c800e01e4280124080359b00381080ce18db3402dc2c609c040861cb44007e0806c59003a70804603159c008099af6400420850b9d0001608040022020000c08001751413d8801e20394c001808011ef12b6f480360875c13000090805a0362ac003843b254000aba5b68000638e6a4008442a7f4001a0934f6f000010804602a30c00245ff64c004e080001f0de540801e4bd04400604f13f4003c10a034006e0801fff0049108042220a2c0004053e5c00021212e00046086fc40072061bf00006080c8530015cc80121f70400248,
  0x80e4cd0001b8802a124ec4002e1a4f18020494fd1002f41fc908006602b8b4001e2915a000300800653067200801e08158b10003fc808008034f102ec3c8022080a5f700228080c801e7900006081314d00012480900fa4e40012080035905c8a0801c0800dff00595881b244536c00120c1de0003c236a68005a080894500026c8084084468f000044809c08082df00389c805208000b5046b9080082bb1400064080030100901880c20841e3f000094801c10d7cc0018082379b0004a4800e079250006608bc563000014801e3d5ab8004e0802f290429f4800c9a7f2c004e08722b10001d880900a6e24900000881b0080044f00806882040800655222b3080824ab3d4001e0be5f00036080086916791c801e0803079002628801e08005d500e4e4804e029c1000620b5dec00a008000a707b9e4806e0604f00118080103f062ac08252080f21d0002348018,
  0x828e0d000060804e08a9e230000b48020025084006c087e4fd000064802a028c28002808015f7000b58800802e5b800160836c4004408d0871000014802a080f4090053f080660800337080055700e0fd005aa50250001c61ca28000c08149a50015608008691c300012080ab0b00042480ee08002d708c8b083382596600028080059902c070802438bde8001408047ed00b1e0803c088178000c080234500181080282aa080004a0802159131f5c83a60800c830688e08054042a9800080807af900b608806616982c003a1f18c8000e64bafc004c03b8bc001408150a70007e480e8080502901aba4806028e2ac008c0efd7c00400f84b4002a0800445303c90803808004630073a08030080044908004bd00da81034c080263f008448804e080015d08006850104dd000c20c79c006e09c238000a7bb82c00320801867001420801c08008f58a5688802608061c900146c802a,
  0xa1184c006c0a1e8c0066080025f14d9608102080003d277c5c8026025730002e0818f370005f4807e080587b006d38802a3286a400060801505000c1880a20242ac0032049430013608000490b7e9481b003eacc0026080277701e48880283b9a48005408df60001a87330401c0080eacb00015c849208b7fb3000018800208062ff000a3c80160800355012fd88012080184d047f7c80260bc158001008007b50031f8803c2f6c70007808004cd00a020802c0802e07001c58801e0327ac007e03e2f000247d67e800222a084c0044997c04001e0802fd1000d4080840b64ec700000880dc028200006e080069d0c60c480c6059b18005a131ef4001c080844f00279c802a0355f800c604743c0014085f65f00010480220251a0000e2ecdfc024a259c50025e080019100af8c81fe080046928642880080811f89000ab88004,
  0x8015650337708322085deef0001d4839e08003b9049150814403fc680118080de41003fd8803009ee0800728ee06c0038065af400042cac6c00260801619007af0801e04a6ec001c081315300012c8018080022d00caec80063733e0000c5adb18008a0802c3900155480fe0801f510047d8801e080134f05366c80280adb44001806faec000c0802dc7009eac8090080157f01bb4c803cdb35ac002408073e5007c7480080667ac003c080045501da4482fa0806f4d0101f8806c49925001b008006f70055f081f808010870030e081c249585c002e08002ef00bb80801e0800aa900ed6c802a08091450094b080bc080008303a3b880120804b0b001c54800436fc9c0002080b3870036f880221edf2c006049a6f4001e0801a05019c38802408018fd158c40800801c150000a35a0b4003c08001a308001b7026005000c0800c730065048020368f3c00460801843011040801e,
  0x80623b0009308006059604001a4798d0011e0a60a401680c266401220801f0f003200807c080001d08001190c52990012080cc59005d9c80080801a2d001004826e0802d1f00166880080800059035048818a080092381dca480f0080422f000534800e07b1b800340800b8d014af0800e0836d3900007c8028080e54b000204806871e0cc007c0197340062080041918f038801c0414c0002082eb0000360b9a3e5000004803a08011a10011a081640bccd800100802fc3001008801e8538fc00180b6034003208a11802160200cc012a080007116e97883980851f190001b88030335e5800284b84d800920833a010006d48058024d1400200815ce50001ac80b80db42c007e080024b0684a8801491eda00024081d1c5001a68800c08141c5001100802e08016cf05685c805a211530000c08010c90125e8801808393df0000a880180800e71002d188024086519100003080b0,
  0x54eec8000608158ad000174806008004cf03d374803608171f500012080360800133080039700d8b500020803995001e5083d60297cc00020d9400001804efb000160800d8b2153f48018904cd4007208003b318fc30801e32a42c005c452a2c001e10df60000c02246800280943f150000188006083e4d900011480320809b510002388004103680006008003a165544080420800cf702085c802c069ff4005a01b4d0000c08237f7000a78801808008a5026488803a08005650036cc8006071f8801b008001bb43933880f808007cd00e5e8803c196be000b808104a1001a70825408019b508fd08818609cf8c02b62093d00008080095f00230080dc08001150190c8803208001a3020b0c800a035bb0000217eb7400ee08008c3488730802a70eb040002080079d017d08801c081473d000420800808177610005f080a808000d3013f00803c03b43800343368a00048,
  0x8119e1000520803408004816ae25880c2073d5401ea08004630136e0806e243db4000408001a504df34801429ce64005a07d7a00006080a691006c7c806c08020e700fa2480060802e030046908028300ba0004862025000180e0be000f029a3000050080bfad004fa082740955c8000626c04c00a4957d54024429979c0188080591700b7f480060851b9f000280803c080c77f001ce8804608001fdd27a9480a40683d4001c08535d300008480d40bcecc0004080030506bd24800c0800b15766e8480da0836e65000080823a0e89fc000608008cb38c600803a6f699c000608000fb080079d00e581002a0623f400080804bbf002eb480882f997c001e026b50002c0800cfb052b38805e08014990035c480800821521000104801e08012d104948081189a0a10041c1dc94801860806b95000b0c8028127bb400629b24180072080083f00ccdc805e,
  0x6466f8003c08004c17a6520800e0804ded0013b480240800655096014800c0803ea1006e84801e08019fd0498e88096080f1150039dc805a08022210ea428804208038b700a07c80401ddd74001408000e5017794801608040bd0445b080740801ec700750880b20803ec50014f48276be55b8008408010791128308026a4039c000c027614004e08e810000a2cdcb400020864e8001c08002dd004f20804818213001b0052b3004b00801bf7003ab080240865f8000c08000b5080037104e93100680611e000180c01f0000c3b4b38000c530800001616680c00380800083080017b149b6500221807200026080254b000d7c8012082f609000050800a080059342b5bc800201fe58006c80b9c0003a08002a508004270095050438019dc401dc0d940c0010189e1c000830dd6c002e084c48001e08014bd0020f480620827f3b0000e8801c08000430800595053ca10080,
  0x1746c002840800d810633e88286080260b013ac48048080010105c70c8032081d13d000418801c0805053000f0080029d354c008e13d82000128b6c14018c081603d000bdc8092080491f027580804e06466c00840b9cd0100000480467d7a50003208000d306ba4c801e0c4ab000540801a351337f8804c158850001e0f0edc0038a517d401f8060e0c004e5c3ba8007006e9e8001808000fb0607088158080b1190003f880e816aad800f00406f8012608027d1006f3c80020809445000a28804e0800fa702d2ec805e069a20000c056448001a081f7400a2080062b27c4d08042081a7c014e0454b000a8080077907c92082760800acf00e2a480de8bdce800ba0d8264005c083828100008c800408019c70043748026080014b080019104c859000611b10c00160f12c0002609f94c0006080c0d70006e8815408000491a58c082f4,
  0x28e9c005408054f7028374800e0689a8002e4a256c001a080025f14561880a20804819000cd48328080006b022ca4800c0824dcf00060c803245b288005a85b98c014808041f3007f4482e2020cd0001a28901c002808018c104728c806e28ba10007e0821c83000a6480120801c19025150804808b9e610000a080341799e800f615aac400020804aed022fd8800c0801e25001f7080a209695c0018080094d06f484801002e6d40008080014b0964048046396f00004e08009e300adac81b802ec34016008456d900041480de04c66803c0023cb8000e080843b012d648028d74d5c004808031610016bc803208e5b1d000028802808004cd0eb2a8809e5d6004001e946f90000c39ac88000c3c5ea0013202f5c400ae0883b09000020800a080051700b364803e08007cd0117d0803008000f1080015b177c51000a13f104000c11d8c40042,
  0x5f9d000062d3cb400780801a8700774c80120807807000930800c14de58003c080074b0295e0806c0800aed026bf8801e039c5400fc82cb840284080016708002d704fa55027a0800d2d007278809c0801085001f20800e0be7d4002a082b17b000190800c08080db001418800a08020e30012b48066080045d0bc808805a080362302571c8080080fe8f003ed480160801e71029148803c0fa0e000c6035b44009c07e8dc0002042a18001207113400061f410800223c5bd40038086bdc70000bc80b80813fff00027c81ce0803979000d98817009e8333000008802a161a3402bc0802e03033324802c08002f900988483ac08006d901115480900802bf3006bac80180b433c001a084c40b000218804808064ab00057880280800d2b15727880726145bc00420800c5f05988080140d0fe8000414f490000808005db005cc0803c0801541019228815a121584007408012c1004ec48088,
  0x117e2800088935e8000a156c54000c080040700a074800e080013300ff8080100a4b20009c027678000c9806d0002a0496bc001e080750700b880804e080b8cd000204805a036d50006e23551c0094080107b512ebc80840800ce304416c817a08018c70d5390805c1613f8001c0d764000200802593000700800c341528001c0f9b1000fc0801d9901a1d880ec0b1ee005160808c1d00468480480800251080049d00f70d00220839b8d000120800e08f2ec100005c806c0dfc64001c08002c5009b3480060c68880030a5de18003c24bcd0003c04360800200666c8005a080f44b00220c810e02cba800040612c0002a083b7fd00003c807208035710477a88092080152501313c809605b8880034025050003008000e5013fb0802a0801d9f0a3fec807a08030a9016b38814a060754007c22f7340002b192980004,
  0x613e10006454517802760800199976a1c80500248ec004e08000d3014860804c1c42c8000802a0b8002a68e954004608024bb024558806c3c09c00008080050b2bac5080226cd1c4004e4e141002a05825d000060a9f74012e5bd2a800340800a6700414080060809ca300369c80900f83c4001a08008bdb0bb20800c02ccc8006c08009590072b0805a08031210661fc800c0827389000304824c01a324021c0801c8b05704480e808016190013a4801e0806e7b00bc88801208010870017ac8030c18c3c000c15d59c0012080279b0017b8801408076b7000560803c01ad68001e0800e17002d348018c5bd9c00700800eb12765f4c07808004a90281ac81760cde400366086a04300005c800c3a6a9c000aced0d8004e049a7c002a6e70a800362495c40042228468000e080008908000f10d64cd003a1713d800c0,
  0xd910ec002a080403f0331d0802a08013431778748006080568d01025080a0057ab0008601b9dc00240d5e2400460804a230013508110080059f098530846008000e90fb8b0808c080cce50056188238081436300064880320b9a4c00100800ce50026f4802408001c12fe19480081fa78c002a0820f890001b880300800c0b470e8880040803b9f008490801e08706bd0000cc8020087fcff00012480181fbca4005406f97400340810e8f0001448092080019902873081de08027e3047ab4804208005770072908050080366d000670812615ddfc009a038f10003e03c3c4004608008dd03e4788032a6a8cc0004191a6c002a0424c8006e0837dbf00008c81563c84a0043e09109c003408007cf1354d48050080489700058c80160801b3703e6d0800602ee0c00200801183001b448022080016f04d2e0805008006d90023c0801008001af0196e080900818415000600801818a7d00020,
  0xd24f4005808015cd02e3748026080b249003920808408e9f77000028816008b19490000a8827809482802b8024ab801560872daf00009480c0080c9af0037ac801e08020e70342d080404c3230000208004d50704a4803a080085924a668800699b8ec0012181ae8003c081cc81000150805a06042c007e08000e900f480802033dc40004e080143b00308c804808004fd21ae1c802808003cb93ce34805a054ab0003c351a380018080061f60c7f880268e29ec003408010910201cc801808010693b32d4800c08069c5000564801e08019450024908002942cac00061a8760006683a07c055c14e20c00c60800dd5005af08036080857b000c9c818ca4741401380800e6b07382480b60802a250040f0801809958000880bdff0002408003590057a8802a0807a4b0002ac80020800cf1067150805a44a77c0006138350007603eebc000e08020ff0296788042,
  0x14f05c01f00803cbf000b34814a0802897004440813808003a136b37083f20cc254007802371c001e084fe79000140801c080016106d90880c2022564000c04ba9c001c78689400669d0428003c480870004202790c000e0d29700078bd99a0001c080038f4854d8800608000e9041d6c80180801e4917a3fc800208009ef00db68800a086939700002480260446c8002808018c1007ba8805008002a102349880305c93d80054072710019e083dfcd0001dc8286080003d08003cb0799f9003608019cf07df0480562b3f3000580801a05231d80802a46634400ae33d77000e008202fd00167080f006f350029e08c3dc0006080183b00094880b60800b1501e71c8028080e6c50017ac8018080738500ae6c8024080281b000f3c80183bff7c00084a582c002a08013070971e0810e0800065211ce4800a0990f000b01000281008a708118c3ea600002,
  0x8ce5c00a4080bce100352c80520800f53001338803c08002ef7995f0802a08000130bf12480aa0807e29003328808e2f6b1400060729c0001e0803347001284806201b2c0016e08006551801e481a4111efc018408001d3204dd4806608032cf079b188090080119b048ca8800636c5ac00062a477000081c3e8000cc0800377009638801083a73802a85280f80084068ab0005aa257740046080006508000c151c1b1005c29fb880052080044500ce4c800811b84400124301200028080078b0fb6d080020c5d1c00460e76c0005c0801273013ec8830c080079f058e108162080044300617c81b409bbbc001a080094d00659080cc0869673000098801808001c15dfe488054036be0000a08144ad00015c803c0e931c0014080325907e6148016080006508003b3045e41001811db100084080ef9b0018d88002080041b11f2dc810c08030cb062cdc80360e32800026,
  0x7db540022080193100bf708014080650b0015c8807e0800b65a2f04480840801d53002474808408001cd0157dc81cc2d4cec000e0199b800224d30f4003e0f9118002e080310901babc80b60800463176a20863c080251300302880fc08106d90004108016080094369a674802a3951f000180800269810300800e08001070122a4801608032c9000738803032a3a8002a01b3540068690cdc00040830cf100008480480811c1d00054c80300a6b3c004e080001f13e660802605830c005a0973c65000020800a08009f50132fc80020a8fe8002a124354006c080105107617480a8093eea100001c80ac0802d43063114812236f830012c9783f80154080e42b006db0802c0801a170052b8809a0809e81004a648006082e12f00046880ea93a7ac00b6080134f10d8a8838e08003c708006fb007b0d00200c26ec001c052b840036086568001e08039910004a48068080452b004a5c804c,
  0x800685004948802a088cc7d00001c80d80bada8f00000481f608000b5026d18830c0800907089d00800e080008301e4dc8004080220f00ad6480c208040a9000cb8800a01c4c4004e08006c502e1588020045c98001c080014b06e9108008d0f42000720800257032e54803408a0a1b00009c803c19aa6c00e608007e1005dd080b4081875d001c88809a028a34005a08006fb4272c080aa021c1c00ae094ead100001080a2033154020208003292cdbb88338080037304e12881a208004d5daeecc80480800acf0af5e4800c08080c900023480080801bf70f952c808a029338000a030264002a1cf860005a0801db700cb64800c35fae400181c080c000c08000494d367c80c60803455046a408032080a0b5003d34800c080063d0419ec800c6261c4002408160a90004fc818008085a300241c8082084084d000120802a60be5c005a0802485009228801202c10c00440801ead05b6e480b823e98c0074,
  0xeac94003c01d44c0090080bdef00022c80de7d1e90001e451a44001c19e1bc00e40810fb500021c80f00801127116fac80e4156264007e083a489000510818c17b3f8003cac9c200062080654d0054d4803c08012af009c4c80420fd6a000244035080078083a18700039880040c402000320840f7f000194827a925218023a044e74000613ec4800240801bd7000f008012080085d00270c803808134bf00032c8006061ee0003c08033eb00557880180801ea1027f2880300800fa700470880b408006d90744708066620f6c00540292540006080632f0027708018059540014e662004001a080015b02edf0819602183402120800f1703ede0803a080021da8513c801a82f88800180429e800306e7d28002208039bb0240fc802608011ab024bc8801e08845f5000074805208008a5041e98801a080122900105480160579780008,
  0x80134901cdf4804e0807b710049508032087614000a1f6758002a0808eab000bf4807a0801ad50886f0803c14247800ee52838400180874ef7000084800608000250d23c0801e080004307d5148032080014b0380e0810c6ad4a803a803181800260803e0500ef5c803a080001f080028735464901260833640158080020b22dc4481f60b53b000182212e0003c081e58300181880a4080474d0454a0800c08002e7032a288036086047b000034802e0803ba7049d40800217089c00a60228900014080763d0007b880880806ef300a2d8806244f224004e080008b02a878801808004eb012488806a0800683073f8c80141237ac003009d0f400542443e400d2074c00027c0804511001d78806a08052c700750c818002505c0036080169f2425088042037f4400547a6cac004401bae4002208032590104d08050080b9dd006bf08012080015d0e452c80120800b475cdb688102,
  0x80161504ec64801605b4e8000c05c3d000cc3de378010a080c6eb00302c8030080055702d46c809c080031d017f74807cb90754005aba8d00007808049e7000390807e08000711faa6c81320800b57003150852e08132eb0015cc802c080c8e700047c807e080008b0b59008036080fcb50000f48004080675100090c800c941c7c0030385854003813d494007c0802c41013d64801e0800e5d023a90809808002ef0184c0805e080023b15f90c808a244d10012020283000080800283176aa08006080b381000a04800620b5e8004e081c5bf000464800608000430662e0804c0c5d78005c0f8530011a080de770009f482a608003ad00ecf081c006da1000440814b5b0001d8829e25bd7400320804be903ba28800a08023c900426c800608004b100d33880a808096a10007c8804408de719000050816833f9a000780826c33000f5080040803eb90004c8804e08007c90dece4801402a004001c,
  0x3749b0007814cba00336080006503488cc0120b0a70005281ea0c002015e5c400160801e4d03a6808090080011b03a1a0800c08002b300a1b8800e17a20c003a08003df9d0518814a02cb2c001e0f14b8000c08001a3570570803008003f505211080020812347002b64800a0801e49006e8880080802e2d0343a8802e0803f0b060294801808130990009548038501f1400106b670c007e3d6ad0000c080035b02227880323d75f40136087af802d201fbd4003ca84bec002208013930e22788078080098f002a7880d80804273034b7880ceb7c3ac03423a4228006c080050b507250801e859c5400ee08012730202388036080723b00123c805608005110c33208016085b1ef000204803e080076d078ef88040080050908a948805425e930003c080c18b00013880384ac03800160800101012da48032934388001e3dbe54004608274c9000690806e,
  0x820c4b0001f880500a56c25000008802408024fb025af080240ca978003a083e45f0000548038080207702a28480b405c17c003c53623c004046bfe4001e0805c0b020ce88020080efe9000338801e057dfc00b208083a70159d880060810f790011dc8020080283f034c248094081b29f00045c804201b27000420d0c1400fc3a71b402ea0802089015b608124d72c3802a630018c000c085dd6700003c804823991c004408001b1443c5c80180802b69000ecc80060370a0003008002cf106b40800412ab7800660806ff1000e64801a0899d550000288004080033706c2d0802608dae4008201c2600060cc7f20003808055e7025f10807e0800a6f00a12c806408dfe2f00003c801409996c1000014804e0e5058005a0b752c00280800aa91179b4802c0bbcc9f000004800c036f64009002f3740180163a6c014a0d238001de080463d0006cc80da,
  0x809c4d0005f480c80789340042ab6af00028080011b08001d3067081002c0814d0b0003888010051af80038100001f2f7268803608163250001848064080007108000c11b5bbd00240816c8b00137482826990a8026008005cb00c9b8804808005a7009928800a0806f9b00024c80c80807e43000fbc80fa029670003c0818da50003a8800c428d60000808009710d9190806448e718012c08028db0013508026080c71b004ccc812a08233210010508066368bd4013a0811767000130803c8de7b800060804c67001cac805a6f96b80030410ea8001e126854002a08004cd00d3b8801c080017f0261308024080017502daf8805a19e4a4005a02b0800018c57c30007408002dd006cc882c419b9e00384080926b000b78816e4694bc00280802273001764806608050b70009608008062690002804728000360801e3d01f7dc80300800cf71ab38c805c2bd95c00165bb870006c,
  0x4ebcc00043c3b6400900800c7703dd94802a08062db004758801a1145a40054081a6c000a0800679068b68805621544400520801db3001c38803c44913000082759c0001c0804645024d98805a0838d950002dc80026b5f3001a80815145000180801803a470001a08030e5030d4c800a08016db16f608800608022250a6824800c08079d9000c0c800605ef080006dbc60c007e080d3eb0086108050050d70007c08003b999b508803008041f30006a8800c080001d8961c0800e080020b0401d48004080071f0a33d480064d4ed0001808031450496e0804408001f707aa08805a705ecc007808dda2500001482c408007f72077b4819e86735000300eeb1000482efd8000589d7d30002a0806d730004bc802a08000290800083064159004208005d5087dd48012073680001808001b1b9b6b08102080020b04ee1c805ad06d58013a036bec01c0080399b00324c8060,
  0x80008b0399e08282095105700001c815c08040f903517480040800a1300abe4801208001f70088988012080158301eec48018080222100081c80180802da901f674803c1fa364003e0c9f4000c60802c0900086c801e080130d075bd880280801ec110fa5880542d9180008c0818b270001888028090e7c9000018801205ca6c003c0803d190006cc803008152f300023480780810601001344817614fec0021008001a300d2a08036067814000a08fc499000060807e0800a7b0f99848012080010d074580828a8d23fc01060800185080031d0261610068027a90001c08000fb015078806c08011633dba80800217cda4000c0800949002b6c805e096f991000018801808003cb10e7988026080481d04469c803408088d3000f0c826c082554100027480e408004d513f7cc805a0801237001a9080280801a030023a0801808008bf00c9308012053acc003208004bd01f238808408000a728d260802e08000df4d7984818e521ba80034c0dc8004be,
  0x80055d0a32f08044082e237000178865408000833426e0809c7528280012080088318bb84806a01e33000900858f8100009080385030e00018080997d001e10804607971c001e035c580048024f78007e08002ef2f0094804e080038f008a008048080116f263c708062081f2a90014ec802208097a500cf78805a08009c7026cc4803c44670c002a08001eb014388807429ea0000180902f00004080051b015618804808000a702b09880180800dff007e7880120803235000d4480241760ac007208000b30800823018cd90042026964000214c5d0008e08027d101a82c802a81354000360800c910e2f5c802a08000c134170080e6080206303c2e48028100002b1a6a6c8054b08eb4003212330800400f8b98032c080061f014500813e037ccc0052076f20002608318b5000224802201f8f0000808002c5016940800408012d1000c7881520400ac001e0838353000538815c,
  0xa75d5f00000c801e08000e50122e88038255068000408045ad022170807a095f8c0042080050968a628800a8756f4002a080e40b0015f080080841c0002a080358d00d48c8016080348b000fc0813e0eed64018801a26c002208053b90007b0830e080017b08001a3062e1d005208017b90b895080300805273008f7080082327c000640801f9d099ee880141790500036080050b01de94803a04ad3003980838b8d00064081da080386f001e4c801208003050682d8800a292e54004240b9900020615e900084080035b028bf880162c0cac003c080033b016584802c080005908001cf02d64d0016080002908001e70619e1000e10ce7c00100d62540008080044f11f34480ac0800191080019914beb5002a08004a301c578801203f5ac005c08033f1000c7481c8172aec0016080079d0eb050803008010a305caf0806808001b18a87a0803018b8c0005208234e30000cc8024080538f00243c80660838d31000348803c,
  0x80e4a900030080b410a3b8012608145630002f481a4273aec0420080166d00feac800e89847800060358b40022141fa800a2082c5ff000bf48002080014b032650800c0805bc9005af88006466a54002a08000c102a4d8801c080189d0010e0808001ee20002a080103900b02c805a08023b1003a488012080b90300363480c40804e910004d48008080bc1d00118480060212300046080011b2710d4816e080bd35000be881160800d130807ac80460802753052d1080d2857904015c080545500e40c828a0800cf77a08008036080c46f001e94803004984c000611ff68001e27811c0070080758b0116348026186940016808001330800425043b11000408003b917bd88804208082b50002dc80321b9a0000a6668b44008a2a3720008a080313900b1e4800201f988027406432000a81c0ef0000e0894b950000bc81a21e573001bc07fbd80014080058100de108076,
  0x1baec0001e089214003c08003cb0081e4803220d51800280e8e78006e76fd0c00a8080353b000a64802808003d114eefc802c0800af100b30c8004037a94002c08003f50217948078080cc91003704810c08000bf0543e4820a0800ec30032e8806c0801733008430803224a43c00400d29fc00800801d6903494c8024120e84004c88bd2c001816bb34005c9ec3fc009608001f30436488040a6fb7802661f6d6c02a0c7eb2400be027e70002a0800c1100537c809e080032923f3c080480a2795d00001080240ee898002408003e500e6208004080048b00b7d8800601ee340026080089b23c0c080960800e57002384800c080226700c25c805411f2f4002817475c001a0bdd70000a0801a6b00225c80080800425080068500442500ca08c85e700001880c807a94801eabed00400062877d80020084f127000298802e08051cb007cd48006,
  0x800233010d4c803c080033504b99c800208002d7466d48804e0a0fa6500001481a20800c410a8bb88312139a94004a116c60000a08008156dd964800e0829d770001308016038064008a0802ae30030f081920800f0b4a08d4823a0804c7f000e58802608072a3005ddc804e08002cf03c910800c082119d00087880060399140006080025f08d70080180851df30000d080ba080061f00319481480805381000a7480020237e8000608047710029548016239af000260800445003dcc80d00a770c000208007cd08cd2080c004a12000061e8dec00420802ac5003710815c0881c9b0000688256db630c018608000c53a8ea0801808002ab0057f08006201444002008003fd07e634803008c5057000014806604203800fa08143950003b480aa080082901dad0800c17c1c8001c0800f7f00552080a2080017b02559c80560804cf3017a70822e08010930025ac81d2080103901305080f80800d3d041b00807e1a6d740022,
  0x7d5800080593f80009404dd48017c080ce65004160821608240a1000a9c80960810bd70000f880b208042910005dc812c03276c00140d811c001c202dac00540800de705ee6c804408005bf00ec54800a32d408002a083083f0002c4800608017e928d238803e0918ac0004080006b7885ec80bc2a48940114281bac02940a423c000a04bd680018080f0f10014b88024491a90003e08bc04b00001480a808112370004dc82dc082dfc007c0802a5500884480303fa4dc002a07014000380801ecb0039d080221046940032080205f001178802208029e30007d4802a08005d5002fd08018019920003c08008ad05de88804203a2b40036081a5a5000198804e080195100aaac8020080b9a10002a4816e08000c108001070b89c1012c0800eb90020f880721e7354001c9a32cc003e08010a500be70806c0800a61053708801001b8e8018602355c000c,
  0x80026900b0d0800808001c14513c0803a03c774001808337490004d480088a940400460810b25001680801208d579300006c805a0802e0d0006788060082cb010000a8805abef02c000e081c9ab001d68804c0800a6104fc8080540810aff001c688002080d74d0003d480340800b03003d74800608a120000c435468005a35de64004426fe3c011a0800713015388800a01a3c400de080235312745880420804a7d01c3448066080119b010338800e09d410300001c801c080484701245c8044400c5400220800a756d2a98821032e33800bc0800683149600803008015c50012e081080805aa9002e3081d4027178005e080327b05b80c80300800eb90045b480080803209001f7c80041390bc01681027d400120bf34000c608003971b696c80800809f3700020c80900b7e5e900000480f0337a2401320801c99006bf080408d78300048080009704d640807408025cf0009388058033a380054,
  0xda30800520801d390024cc803e8dc5c800fc080009d08000ef26f4a100460803ba7007974801808327d30000fc803881a69c0018080193300267480040800805002d9c802a0197880054080010704494080021031140058746b74000e082e8eb00011080be8e03ec00560800e953992a8827aa488240042080015d146d3082f40801a230fc01882043e30a000ae24648c0044080279b00088c80642b85ac003c080881b0005f480560bbb100052082f9750000b4802001dbac0012080026b016b98804608000ef0e0ed480bc03c19400ca0800cb966ae90802c5ebf58004208005174b8c3c80a808011d10038fc800a0af170000208001190156bc8040080134f327c6c8092080730d000b6880d2558df40084080cb1700019482be18112002d008158410007c080220dba5c0096059a9000d2080027700a464804208010af001e4880241c61a00030080827b0057008018,
  0x136d40002026768000240800a6f001b08802208005ad01056c807425cb8c002808005fb46ec54806c08004a30d191c801e4733b8000c080015b2087d0800208006d300514c80a21ac7b80172080895700401480960803cdd012c188086080128f001d14803408063670005648186080007f02bae8844608cc9b500007c80dc08099950005c48012083f1000240801e6d031de880020803775000b54803008005bf484dd48042c9a6600012080d48100662c8060082f1f500038c80ba08070bb003e4880a60800f5303000c80300803c010089ac80060dfbf0008621239c00660800ec3098a58801c080009754a800805401a898003c08023b1002be080b6080690b00098c807e080150b002e1880d20800469009ed4801e080161900237881d40800049080010f03a4f1002808057770016e080201135a003480345d00124080136d008418800c08013490deed0803c08000c104b588801e080526d006e1c803c415e54004a080da5d000130803c,
  0x84f8d9000384801e081fadd0007f8802c080328d00bad080186ae3a0004008013eb16c6e080260800191099fac800a080060735f34080480800eb1007890801e0803a6705e65c8134087caf500008c8244184d7c027e08514c10001888022a64e5c012c08000c52662448044028ec40040080058f0136ec800e221ba800161e13ec000e088ccab000080805408090c10027c8807c5d4b60003c08053ef00d7e8807e0800a1301356c803c54fc3c0036141df800440230000022c9d53c000e044d20001608001bb039ef4800e080095f008b588054080298300c0108090080119b0174b0800c1bf1b8001025d028006808002c528a03880100801b2507f3c880440800b4706f3e0816e080f7790000ec8402bdbf00034c91a9b80006080004705d17480860a64817000010804e080005908000b503c14d000a08002393cf2a0807e080076d1fc2848048084abc00080800bcf00172480162621b8000c,
  0x9804c0018a4edc4003803c7cc01186f7c74016ed61d4800d4080067f003a60800c2fbf8800300b554270000088142246ce4045008005950046bc8002080277f08fc0080780ec630008a089584004006882c009208743b70000f880060809ca30099bc80d0affac4001208026cb007788806c0801dc50908708018080069d83cb80803c0a8948001a080037308003cb015b0d004208a410004208006df0022c4806604bd0000ca0206dc001a01aba8003a08011d7018c2480780800347039eac800208002570c5990808e0cf114029608003ad04f6e8827005f368019e080098f0048048058080122b035a848002080b501000238809c0803c2900ab80809a0979d4001208013ff1263a880b66eaa9c00b208064db00034880480914e21000018801a08002bd017bdc8064135b1c007802898c005408047fb02e314803008062650051cc804e01a538002a,
  0x91ff68003808ba889000038800408000a308000c19f5401009c074e38003c0801ee305aab08180080011b080016129871101462209f400a8080038b11225c80061733a8001e01cf6c0054080071300b4948006139928000c080006b0263e080a0082148d000960805a08003df116b74800215b8b8003a2d4254008608087c500ef1880880802b4b00061880480804fa90004088074080144d002de0800a31560c077c046cc4000a08003290150c080ce15d31c000c0802bf300ea2c80420822ae10000e88088080043f00727880300cd7e80006080402b00c4bc80602c7c24003608007c30692a0806808005db0b9530804c0b878800243f981000080800d2d00fb208010080078bb65380802008007eb015f408084db32480010080003525cf08800c0804603004b0080020801183000d3c803401f13400a813f44c009e080009d08003fb027b790004080397900060080ce08002510131b4808e08031d501eeb8802a,
  0x4fdec006a08001df02886080060802a010256bc80784567a4003008007c9046ddc807408017410037fc806408017cb07557c802409968fd000024803c1e86dc00126d5a500012113154000e080babf000350801c0802fb30241c88006080035b13a1cc8006080006d08006d3046021007e08003fb42a37482fc03aa2c0040d29684001a080103d053bb880043ac1d000180800517003540809c0392e8003608058ff00350480240808bbb000f0c809022f6ec0074080232f0c1d74821c01da6400160803023000618800c0838b19000570803007869000322e041400843aee2401560804d65003238800a07f914006e13c258003c1487b000280801c8105e620804e080008904569c80300878ecb00003c803608007b5002658809c03c780001408172790000c8802808dbdd900007880320800e35003b24849c080045d16df64800c028d64012004fca40032080001708002e317c7d1001c,
  0x802b55010e8c8040080028703524480080803d9d006fac81d4081b20f00015480904e710c002213ed5000023a190c001e54c3100058062f4000c00807baf0003c080184322d000540e1408000c0d9cb0000c2c2488000c08015d70064e0804e08002c508003290153cd0030190cbc002a0813c39000390802401c788000c10df1000501833500070080c70003c0807969001d28842c08013370023a0827e3d9e64001e08016db003c3880420d9564001c08000f153928c807e308b500032057d84005aa87318008e0824e510001a4803e0801d09189a0080520806b950013148014080419300718c802e0fee980002080326f007d8480880445ec001e365298003e08052ff000e7480d208077810012e880b408001eb09ec0082be2a40e40006080315d0325488204af9c10004c7e3fd8008640096c0022035808004a,
  0x805d79005140800a08011a701ff2c8044087b7b1000034802a0801345000eb0805e0800049080017b7c09a5006e0ae748003a8b9e54001e0914be1000018801a080098f013fb4811808013eb00449481cebec2d8031e13c5fc00600805f4700395480ba085f6c300016882e2080043f1c260c801a090387f00002080122c6234000c0800107010b5c809c080746b01165c800a0800aa90081d88008a66c1800a208164ed00085c8012080030108003050147e1006008000d302bb20804657951c00144b7fcc0018509dc4000408007bb00249c8032c00dd0007ed830f4000a126780000ea99b64002a1ff490000603145c000408560b900009c803c025614007201c4a0020c08012b3001dc8805a09f2bc017a0801229048b20836003332000780800fa30272f0802808000ef08005b300f36100120802fab00390c806c0808365004bb4801e34cb78002c0800293051850801c08000b513aaa88026,
  0xcec138005a13fccc01ba080017b05b020839e182ecc043c080554f002424806c06c96c002c080008b08001a502f7150018223b14003629c960003032b40000481f3930005a0804bb50107e4806ac7ae3800680800f9502ddb8801c0803577028aa080120800cfb06ab3c801e0af6800020086240004008008210078c0806079770000080800a9900c1f0806a0809fc7001014801408006b9040654808a08000df08002ab022ae1000a2452bc003e0800aab00a4308022d4241c003626046000240804c9300cb58801409bdd0300001080ac1d2248010e48d80c02d2080022309615883b20801f85004584803602c0b800960802089008f648012570dc80018080444b0011b8800e080076d85cbc4801808013370033c48012080003b08000479f92790004084ff3700003080e00803d97007370802201b39c002408011c503057c8104080376100646c802208014d5003a38800276052c00ba,
  0x2f518c0078080c4010001ac80b4cd958c00607a08ac00280ac95df00000c800c0801ef700d0d480540806bff00195c806208009430a535880c4080018d01aca080060321e40012080dbb9000d50801a3008d4002208022310017b880028a39f4003001e5ec002a0524c00028a61eb0001a0807bfd01723c800a080024b00f3488072080d4dd000a5c803008001cf0259bc8096cf562804980816b7d000f18851608019fd002274801408003d701304c807017436c000608a7e6900001880140808cc500b7a0801e080066503980c803c289784000629e3a00010080028131e0c0800c032b38002a080055101ce3c8062080906d0001d0804806cb00001e048d9400188dee64002a01c3400046048864003c08000f10800a5700eb8d000e3485600004080166f006618811008002d70ab38880180802eeb000bf880060ac8dc003608002bd006a70801c080026508002830077590008,
  0x800f5900c7f8804e082dac900012c802c03b294007e25e0b8000c085a12b0000b0806008029230026b080a60802ba50376ec838003b704001c080009d0800265097345001a26d718003c08711670001a0806a0816d3f00102c837a0800c9197a51881f602cc1c008c08002dd00a5f4802e08009712a0fd88006409eb4002408634690000b480367cdc58001a01f7d4009a22e990002c693e78007e063bfc014a02d4a8006008003133cfb6881e401fb600062b6a52c000c080154318aea480360800071022318804c0800a7b008a0080060885540072a2b6d000420801619017fac8002084cc800100df698003608000df1e08c48032080038f666bc88034133470007808002ab0165c0847005eba002440c7d5800020f96a4002408003b9073774805409c25cb00001c8084082740d0004648024059a74001e03338800526d65240050,
  0x8000a3024f1880a2080d4e10001ec805004a93c002a0bb840002e08001c908002c5012ad500ae492eb8000608003fd01b4a4808c072b3c00ee044658038004d5b8003645ddcc001808010b100133c80160753c00014354ef80030080aa950004a8803008068e10020a880760805671001e548056080df9900664080d00802b3f001da080c805021000d008023ef00d6b082100800a57005010806e08016e1052a8c808208000c70c1530801a33d384002e0817edb0005a080500517c0005e5fcdcc00781e43ec001a080024b4acae0807805b9f0010c087a98020a4b102c000208015c10010c0804201c63c002208004fddc1a788098080115f27ff58811230c06c01c851579c027c0364d4002c08000ef0266cc803a080298f0633f080021ca01400c606b740002e08003f11366ec800208003a10123e080c60800aab0f21bc800a1b5f400054,
  0x42dc28001c02a120005008005295d4a8080126b1f1c00660800175080043f00c2b1005e080089f006dd480c60801ec700661881b809c2080328080213506862882e2078eac00140847def00041c800c0292fc006c0860a7900020c805a0daf6800100800bb9001b4880082f0ee800c4080010d2d90c08002083b66f00008c800c051adc002a08004279e753080040807b5500226880ba08032290030cc804e01cff80012ad40e40014080007f070a44800a08004430050288050080037700435880beb04e4c0170080326b004424827a081251500013886aa02ad9c000408003dfa5af448006080092301d40080782209500014080911300a738800c4bf9b000180a91600004080065b01ce18800e2ff944000a08016690134288024080ab9d0002a0800c0800359083928802a1d6754000c870d14000852b6bc002a080015b074db8808a0358fc013208148630036408124,
  0x8002e3011df08122080ca9300035c80d6080016110a82080ce024af4001208b476f000020809a108cfc00082ed72c003c74647c0022080038f006c6080060800f6700128485f0200d64006c085f015000194816e79c240004c341c2800180802a250043c8801201acc400200807f3d00055c801008205ff00012c80186a9b84003008005d500dfa48014080800b003d34802a0800ab501d7f8800a08005b30e65bc8026081f7db000178800a0801de1008b2c803c08006a30155ac808c05ffec00a804f09c009a05b26002b80d2c300030092ee2d000030801403728800d2080127300174480b81462a401a4080169f12297c81ec0802dc701409480260830d510002c8814808004eb13d238802c08010af003d00801c080c8530014e880321cd12c001e083773b0002688010080149f026718801a036c34001801d87c0006080035911bf18801202fdd4008808004cd017d6c8086,
  0x801a6b00f168800e04ef7400181823840060080336700967481540800b651e0aec81f408133690006d4800a0a4f5801260402e400ec42f5ec0256080006b04b2e88026080011b0800175011045001e081b18d00014080040802a8b000e588050080a543000518803a1d77ec001e019d580062080023b08006b900bbe500364fea28001c0c7800006c080031d2c57b88012022ecc000c08074e700021c804e09271dd000030800e0802ddf00d2a4800c0802f7d0048ac8060080855100715c80701cfc74000c24888c006829681c00460800de514572882c00801537001d78833608005cb13219c800a037b48001208030df0347f4800608029ed04a4a880140803ffd0003b0807c081bc61000f4880122a6cb4003208058d501577081620801a2f00e30c805e08012cd13653081760800dc71d038480f6080a379003a7880222ad7dc0012100002fa985d0801e039b34004408008710d7b1c8028081b149001bfc8066,
  0x8fd340072080107b0352b880880808e1f00a038807408001a5009290800408004fd0063a880060800133080017f057a45000e633d40001c2b960800140329e0000a2bd994000608000b5080022301d1c1001a0801b370574b48078080240b0a4944800608000d30800581023a51001808000c50800107016d6100760800d030246b480b69167d80040081151900187880aa08002dd022d0c800a0802287082020807a08161a5001fcc80ee08020691089f0803201f6cc025e080383501669081b40800be1044ef882de085f3d500016480540ae23c000c90239c009408001cd01218c800608171610001988006081282d003f84803608014e7035fa081bcbe1da80014080061146a980806013294000a84d9ed00034080064700f7388038080690d01f658801c01e8a0001802eb90000c0806e8100127880181347a80002080af33000e9c800a0825f000e6453184001608ad12b0000188030041c58012243b41c0136,
  0x814321000c7c800c380cbc006a080038b010d88800c0800151330e40803803c710003c035fd800340800239009c90800204e61c00122e74f800120802a73001abc809003fcd400ba08006bb0488b083cc080095500863880d009007e1000018805c08016f712a2a08046743ed4004402f35c00060800a85001a8080040800f1700d2d8807808001c900b5c8800e08000b302f17c803406bacc0006080adc30007f8803605892c002c02e5dc0036080008903b9f881020803c17001054805a9acbd0003c08012c1002a0880360539fc010c05f78400b0175d84000408592ed000054803008007cf0ec1e480a210ae3800a8080cb1700106880120803cdd0270e480180801777000f6c801416beb406dc08012bf0617048068080468b003424800c9f0fac00be080009708001e701dd6100260f53cc001c0800a970de3b4804a03279800100fd098000c08024f500a2f08002,
  0x812fd700307480180cfee4003a0800751031830800204846c00520803e2f016218804e0974ac0024080051106c6cc808c07b9d40106080259f030a2080d427c038001e3c583c0082080033d170dd88026081f5dd000c94801e08103a300041080480822a0008a022d6c0046734c40004e0800c2f3898bc827c08000a30ad5ec8486080338302ece0801a27041c005e0854059000030802a01f7f4004e08018d900ccc0801a051f9400361834600010081f2a100018080560800199415b3480a804ff94004608003f50055f88014091d685000010800641f9b4009c027b24001c1eb24401560803b9b014b088008102b68000c08001b7019880801008017b9007620801265ea9400140800869054314804216fff00024080006d080045d035639008408025cf001e4080283f123004204ad1b000ae08009f50591e4801a080143300a8e08042094e7c006c,
  0x8003290b8538802a080110b0040e480460805c4b0002e8814002cbb800465fbe84017c080075703cb8480eec56958001408002e3080040701bf8100f0c4ee6001368672ac02d80bf2040010026eec00360800cb900f768809c08003136384c080623d471401a20800e590efbc8800208033b90055c480700800be1167ebc801a0800fd1027a6080f0080080f30f5c0800c082b3d5000188803c0812341000470804c0800c25001f388006080669b0011c4802408fc64900003c80208b208c005208003b902a0608060080003508004fd0659a1003223576c007208029a7032288800404f890006608191ff0004ec8054080065500897c801e4007a0001a0801807001e14805e0807589007470818208000a7027bb484ae9ae21000200809805001090809a08070ab008c4c802420000059b5d7cc02c15fdb4001c0a65a2300000c803e0a3e8eb00000880284c2768001a3427f4007208406f70002608004080051b3057d88032,
  0x80135d2221e0836c08003d10e8c3880724910f40038163ba40052082c239000150800208047e100041c801e08000c5022fd0804e08001c100b56480240443d4000a0802a4f00ce8880541bbc7000fc080005305401880b407d430000e080606500047c8042046130002e080142f0ba1bc808c080120d001acc80d6ba7b300236071ad400cc81605c001c080035901338c807e092d4801be0801efd003614801c083ddb100042c801a08001a302a07081d80b6d00015808001e741795080600809acf007990807c023f88001e08016db27be14805008245e10009948058080ad3f0022a4806208a10b7000028802a02d13c000a272820002402fda80024080022d0353d080420802f51000ce48032,
]

theorem S0 : RSFrame.seg 52065081000000 52065081997780 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100510504010514514114400114510110414410514414114514004554150155510555554404555544155115555155515555554555554545545155555555155555555545555555155555555555514555555554555555545555555515555555515555555554555555554554555555554555554555555555555555554555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555515545555555155555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065080991808 0x0 D0 7634 = true := by decide +kernel

theorem F : RSFrame.finOK 52065081000000 52065082000000 52065081997780 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100510504010514514114400114510110414410514414114514004554150155510555554404555544155115555155515555554555554545545155555555155555555545555555155555555555514555555554555555545555555515555555515555555554555555554554555555554555554555555555555555554555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555515545555555155555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065081 * 1000000 ≤ n → n < 52065082 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065081000000 52065080991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065081 <= b) (hhi : b < 52065082) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065081 52065082 RSData.cov b hb hlo hhi
