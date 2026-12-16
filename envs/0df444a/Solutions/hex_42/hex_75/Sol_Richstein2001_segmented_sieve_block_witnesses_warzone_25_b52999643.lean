-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_25_b52999643
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:32:02.781333+00:00
-- url     : https://prove2.me/submissions/693388b0-4643-4bb8-9c55-3aba247bba89

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999643. Every even n in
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
  0x25e8d8007c111270015e080812f001744820e2f4a6801ac023a800132440ce4003a08000e508001750187c9006c08007cf088ef08048be5cc00012080012501755c808c5c9fa40064080dcdf00030c8014070ef4005e0800c9500a0688014034190011e080bd61004efc802c0f7b1c002816d4b4001a01b328007207b91400100801c3302565c8014634a5c00765ee000005a08009eb0057b4805c27f3bc01bc0a8c9402880800815009af481f6043560012007272001520800985027b3c803a07e738000c01bf30007808001fd043bc08030023520001a6cbb0c00241879dc003604452800a808003ad0b0758801008003a1006bb8803e091b2c00828c6a1800200e5d3800343c4860001808001752d7e3080020bc0d400165dac800026a7731c003a6915c01624,
  0x80017b01c0088026027704000cc48d3400465ddb4800a8080009d0258788014080170f017de084140800a1f003838834e0834adb00024480524f2f48000817a63801ba081602500011480120807dbd005eb0804e03669c001e08004a3196ae8801a4cf1a40022080062b03cc0080560807ca30019048036080004f08003d106839900040801e4f0007e0801a07d04400040801a6907cf5c80320800223006dc080760299dc005c5183a4004c080015b65a1d480020800025080009d32c8010120089944f000040807e26332c0004080006b080008b3fa20d004210639804200805fa101cbd8812c080178d00942082be080160f00287480b6080063d13b068803007326801240800989003030800e11ede4000c08ca1c300008c800a0796f800a8082ebd70000d880027d72ec00220800137080024b00f5d10008080401b00c220809c080015b17d058800c04e6100058910da00048080496d00cf3080800a63300174,
  0x839d6d0000a8802c0294400016087dab300003c81380813edd00078c82420800fd161a4e080b20803d9d032acc811c08d3040120080223102fa1c806644e1f8008a1ccc6c002aa11e3000520800aa929982c8006080018d03b6a0800c0201a80012083f7b70005dc80084c06f4000633fed8001201eb84001208114c1002bc0800408001af00c2b880421c7fdc000c1ef57c007808400f30001ec8024738a2c01760800b1b0e3a9880be08012fd00933c800808011d717f69c841e080004908000b546a2b1013e1222d40008154514005e8fa198009c30f75001d4080074504fff8800608002e701e41480080c302f7000004801e0800c110d11d0802e04599c010a080096b0fd1c0801e09aa5c0006180000d535d688078080f755000398806410d4c0002608a2ed700005c803408003d70cc7a4802c08005650046fc80100b679c0026070e28003608024fb03ccf4800a,
  0x717960005c05d57800646c7ce0001408028810005a8801cde2100000843a5f001c826f62000281b35100006080017502798480a20800b8d0f09c0806208007cf001c848066243c1000660801229001fdc808206fde0008c02d158025e0800e3b07231c802a080326308924880100e1468009c080003d2117a0803008270a7000d8080120800b9300989480360857b9f00009080240d9878007898e608008a0f0234001e3929b8001e043efc004a0b45a27000008801c02b020002aa06e0c0092d7b5880046080dbf70026dc80e60809fa30014308106065d24006808082b500b4ac816203a7b000c4d4ca180126641f6401b208011a100396880241092b00070080003b051bd08032080824901174c803a0800125031188804a0f69bc00061f4c38000408033a30057f0803c08031c300aab880b60801e890030ec800a,
  0x8003cb00642081402b9ae000d8080023902e15080eaa2e53400160801aab0089d0801e0800821001eb4801e14fc5800263829ac00ac0246e403b6086cd97000028801c08007bb0e1450809c3b42e80080080de9d0003c8802a09664c001c997ddc003e44ce7000be0f7d7c02c408024bb01acdc81b0098a29d00000c804a0a1318004812950800349c00c0002a08002cf0800329005e2d000608000e501de20803e1ab87c000c080109d004b74803c080159700f0bc80ae7d1898000a080594d000dbc800e155ff8004e5f120c00ea080020b01c078824c080356507e5c081781bf0f00078080017b284b20800651ab9c0092090f10004e080b633000f94801009e8e9300000c8026080af09005dc8802a023c2c001c080477103b60480ba0800b6f0a6a88803c0889f0500003080661b795c00e0086474014806789c0140085a1af000074821a,
  0x8234610004c483b8080013da98714811408004e11fb78c807208016130900a881f4204fd0001208180bb0026fc801e9110900046081af690016bc80260802c1702f758801809ffe2f000008803a080387100468c802009b9cc0046080d5c1005a48804e0800a930047f480b60a3c6000822b74840038081120d00019c8066080015d8e7420802808001e7080025701725100082ead40001008002e700e46080d2083683b00078c8006080008908d27080967eb724001e083042d000168803e0800fd3001264802a08007eb0226e8803c474ac000880802dd30204908050084d8fd000190841e0800f4300591c83c8085baa100011c80700c056400060800aa939c588800c09234000781db83000022a058c0030085411b00023c803408011a50f58a4802c4ab364002a089931900002880127bbb84003c082ce1500088c8004080079f004494803008005b308008bf0031ed003e05fab8005a081a8cf00020c805a0636d00088,
  0x804a03000d2c80960cfb88004808005994317a8817c346e2001ea1ae1dc01e008003f100455481c80bbb84002c086c87100002c80040438fc000e050bc0003a086014f00021c80208169f400286f275400020327c8006c0802da1000520801e90ecfc00300804f25014294800463a50c004a2a52780048080045d004d08802a212c2c00f03e4844000a6d4fd000800800185080044f031511014208173b100045c806003bb2c000c08029650cef04805c6e9084027c0802b3300073480a6080064700ad5882fc080037100568080ca080dbc70008ac8110138b4400460800b9323ea40800c4d8308004a01d8cc0046080a99300d068803e084b2e3000064802a080521f008f68800a0800655031b548026080033d0800347023cf9001c96b820000e0457c400600807e55000efc80ac0803bff0005dc803010aebc00680800f4f001b14801c0802605012bc480c8,
  0x80016f00f138801208b883b00003c80620800a39955270800402c5680014080079f357ee0803005b7c00058dd6cd002be08001b10dd9dc829c08004430153d4800a0802f7d0006d880183cfbe8007e08008f52d5bd480c8080078b0072a4802e080011b00d3508012b1ac1401ec08299ad000b1c8038038a7c016c0806b750004d480cc0808bd50121148038091ae4003c81490c00060800bdd014e608064966018008645370400f6080016709f6a0802a083a2bb00016c8070084e04f00039c80560816223000140805280f4fc000c2b9e2400440803e63000e5c80dc0805ba30024e4802608003a901ce5884320bbe51f00000480a608a78f1000078801e080044500c51c80a208001a5076f68800607b4a400ec02effc0064080b8bd0007ec8008080c51b00081480120283e8005e6c2274000678762000fe094355d00001c8004080025148a494803e6f2f20006c0801529018d28809a,
  0x5ae1000503c7d5000466cf78c013411b00400045abb5c007e0800b8d3d2d38801ebd7104003808099470010b480581f74b400bc080016108002dd02f60d002a080035901aa10819803476000cc080137b0059c882c4080059502218080125b5fa4000a080017595ba2880a80801c4f000b5880500804f8700b99880ac49b60000080e1f1002ca080010f2ab45c808e0800293015b40801e07cb0c00140967fb900002c801017b344001e137b80001808005d5069ed08012cae684006025695c0024080193100c89480ce08000a710218881a8083c2ed0005b8801841cda8002c2904d0001c08000c1068bc8805a0800c910430bc815808000e308001b7188df500420800a850036b0818a080040f014f7c80081e1e7c000625f220016e024f4c027c080906d00026c80ee0800a93cdd1f08092080ec6f0036dc80d6364920002a080050b00a2e4802008069d301226c800a,
  0x80052f349c988008323e88008e081ea45000a14805c484304002e0800827010908801808043270015488060080099b3a0f38803604f83c000c08009d902dc0c80260585680030080049d008f98802aa90e2c001e8d972800be0801d53000d148350080a3210008fc80760800f0d004320803ec489d400faa6a13000021a312c003a08bb259000078801208053ab02d7ec808403096c004808138650007a480840738cc010e028ba80116de211c0006d49420000a2789ac00920800d1f033908800401dfa0001808004c706a6b0803c08001df01b2588012082f1400626c91f0007e7214fc00b408052c9012e8c80240d2f64024c2281dc02700800c89005d14808e080050b005df0804e5ef92c00060d6bd8001867d538010e6a1cac003c0800bfb05b23c80080800971301e5c8070080279506a7f4800c08002f505d90c8006,
  0x371274007865eee4001a08030e5004598800601ea6c004208001fd014438803420b77001f20800f4f239e5c80320800d2d249fc8818404c740000208005db0035fc802a01dff80010080023b053b0880840800067080007f0a17c1403c2a14580176234ee400240800c1100de4480480803ec3004a14804c0807b55005214802008005cb012fac8034081d7bf00009c80080800a9f00718480181d83c40042080017b1a9f0080a20806ff70003dc80be080032b0063c0801e08034ff00089480740806e1700048480540800c5f00743c80de0211a8058006fdf8001e08d08400600818f73001524803603c45000083ea440001608015c1002b148030080001108000950ef48500189491f40012080079d2b2720802a0807a1b0007ec8008794fe40024025e4c0034080b58d009f9c80320806305000988800a58776c002608004932058b882640809de7001040813816a050000a0365f40012,
  0x8007450163f481c84d19bc0022080a837000678807e01f6bc0026080006d080008905ef410010080062fc4e7e0801e0a56aef00000c80240800313080062b005d0d002a072c48001205049c003608000bf01540880300803a1501f878805a08018850f36b481ca08013af37811080300800653059410800c01bb98003023e3e800340800e1701167080121417a400b408043bd00771c806807f1ec0006ac46c800360802c2302cc6c8016ce5e30008a082694d0002ac804e782ee0006c17731800320800d81001ebc80280820b9f000b34805c08f1caf000014812c131bf40028665bd40296272fa801320807f610007ac802e2081280012080c9370008648044080082100337c800a0800a612042e88018082e06f000138801e080ad3f00053481520b3638001c08002770396c0801e080191b000bf4800e0804fff000ad881980807f19000aa8813c9d1640028a36f08c0006da1620003a,
  0x8584ab00006c8078308724006e0803b2d0278988010559b78005407bb40004408001c10509c8813c581040007e32fde40024021534005408008e935727c80e4080077303d5b482100803e7700434480500802cb7003c14800a92ca48008a080f48b0004a4843e0800ef90ba1c880240800ce50014a08062085792f00003480660834b9100005080300800cb3004cf0800a028d04001e156ba0001a0808eff001eec8004bda89c00203532fc003c08002091b27f4803015cfa400ea2b1e88012c080cbd50002208142219ec40086d32bf00060132650008236fc3c015c03afec00d8479a24004248b5e00006080001fa7ee3c8084080003d089304808a08004452b5228805c08034e1001a00804e080002907600c804008264e500051c8074080067909cf7c810202c19800f62b0864001c060354000256e6f000541a63d805a6,
  0x800a6f007fb48066116da0009602f894000608068690055288016080164f000e34807e0800cc7019e0080060805a9d002b44801a08012b50071c080221409ac00ce48c5600028080014b014190800e317a64005a08084ef002b40823808028c10026108026096ac710000148076050b08002c08ef935000040806c08069c100ed58803c0802203050f508064027b2801160800137080031301522500520801aff05683880180803e5700f858805408005bf003900803807171000460803f9101e06c8012082832d000060802a144924006e08014cb0049f08022080006d080018502fb7501c408014a100277480e80815163000f9c802a0802903008f408446080027702fc8c8282080023b3de7d080180b2f00002e08020ed02f724800c080f19300129c808a08000350444a8804a08005ab01d03c801e08008210023088012080c8b700073480b2019e6000205f10a0007e3fd7ec000a0804025011e50805a080c93d00018c80140ab6dc0010,
  0x2c3cc00402ec1dc0038486514002e080f941003fc080020804adb000f4c8034080141b097f148038081a6b30002bc80280800cfb5cf10c800208018fd0169d0802ad3e274000a05062800d808075f5000f788012080378d03047480840803cb500cfe480301ff88400020e5d0800462b758c003c080e4eb00029481d0531af401180801091001a64800e063de8004046f8780032080d10300047c81183cb30401e6a1ee78037a12ad44008e037ed8009808014b10076a8801e6f99ac005a0823099000248801e08003f5024c1c80280c03fc0098087173b00010c804c0803c0101683c802008082f90011ec800a0801c270035408078080b0e100b0708020080015b028630802808149e90000c080b005d7a0014808006f717a330804a08019c708791c80c0419c3c002206424800560801df9000cec80a00800737004dac8420081eff7000e4c8108028a1c0008,
  0x3d17c00021740f800160398c400320584d80070080a10b003978832a0804261047934803208084a900040080121add9c001e08001a33c27a080824aed1c022e0a6a4000d232f8d4003e08003b951d1e0800608051f7014344801e9cea38000c4036c0003c034f58014808001670b5ff8801a08002770800425006c7d00063815f8001c0801f49018cc0802c81bee8002408010f10014e0802a0806c2900a8ac80300694cc003608017c9009080802839c6900002080edd700187c80400812c53002bbc81440800a7b019b0c80380803c4302e63c80543eab9c004608017e100a38081320de30c0038080385300c4ac802208010b10057d8802a606c9c00440800b9b0061ac823e08000e508000f11814d1033003b070034a032ec4003c0800e3500481c801c0801997006dbc801e08004d508055080029fe1c4002a042c28003c068ae0000623a95c0024,
  0x8016b500445480360803cd10077988010611ec800060805b0f0002c48038080562301c0ac802a080c433002318801e0cab1c00061dedb0005208004933ac88480620803e11004a78824053d26807560ecca400d808059bd00066480160800257130560802c080c46f0013188004044100002a03a6ec002608001cf0fc3e08010080486d0017408006a7c844001e080003d05f11880549deff00032cbcf2c00420800ceb14651880340800a31019200800608874850000e4802c081260d0004e4806c081c44500134c801e082a4870001b880b80800a9f003eb8815e01f2c4002e0800029080009508700103206895c0004e080187100601c80160801ab91fe07880fc01b900027c08000a30795a880380805fd50009088028085d6b9000108801a086f74003a080024b0238e080323ba64400ac080169f00c774801e08002b3080061f00a5790044034d2000420802fa507f1e48006081223900163080369c2d5c007c,
  0x73e368000a0800f590016a4807e0800a2157d128806e081ef1f00007c801008000953aef84802c1570b40010094c1c700000c801e080a28300d9688006043d64001e080079f3823e0803e0801ca504c2948012024f40004608007370021fc80720837b67000270804416b3e8001c0800fb5053d908066d2f51c003c08174d1000144801e080429d0024f080500e4490003a0800b1548993c800228eb9800820801d1b04032c81a61080c800286124c804160e3f6c000a0803d9d00340880b40800071054e7080441ed4d80010080013d030858803008011fb3294a88042dd805c00360801df5003d08804208002e79c5fac80180801aad0185ac808c03e83400a608002bd044220802c08093dd000248806a0800e7d002124800608ea979000018801408004cf003040802808000f11373d08012080048107104c80065211c0005aad1a14000e380330001c86fda80020080016f00a4088042,
  0x802f29009164804e08115cf000a70802a08080cb00427c8028086b0ab00003c80c60803277000600804ab5d22403160815913000cc08024202458005a080048ba75614802a0962d0008c0800f4301be18804008001af08d858827227ca04008a080227f0064608016080007f1c25dc801e080564d0003488044184f30000608086cf00e3b4804c026afc003e084deb70000b08016080049d0050f4800608000491d5a88807a084309f000074814208006490099608090080024100d68080360ab03c00142cc03c002804b5c40014080b07b00028c801c0b142c001408009f700544c8018042fd400120721c0003a0863da50000b4808c09501bd0000148064080258d001eb4808608079cf002060805815927000300802e7904a1f0805a080317f0035ac808c08021af008df4814a0b1fd004e6081890d00106c823a086ff23000070802e0c8a3c000c080017b016e9c806e08001b706812080280f05100014,
  0x862f4b00003080180805aa10017a0807a0800e8f00fe2480a00801d6907731c8018080326b001614800e0b25a0004002d2a001a048b120016e01b1cc019e0800bfb1328188174081d8f90000a081f2080052f67711c81ce7a1b6000220a9f5c001201a7a800240817ea900033080a2080102100558c804865a69c007e131520002c08b569d00006880101d5518000cb85ab0008608000b5027f8c800a08001df08002e701d0d1007e0525e4003208003b903bbf080122008e4007c030bac00380801f01001eac805e08fdd8018c2997f001ce0800b65007bfc800c08019150286bc809869188c001208025f9001028819608013ed11b47c825a1000025be098881a81ba248000e08006c502e1b480460800679002a9080740812dc100126880101b1098005402586000440a5b989000008801e08002f9012a64803a931ae800360800e6b003b94802c08001cf2f31ac800c,
  0x3b844000202d1a8001c0800059051360801206d2b40002080085300e3f881a208005cb105444800c08000d314402480121c20480018097a079000018800810fbf8009a01e9fc00a8081370b00015c80a230bf70005a08001f700866481ca080624b00030880fc080203301dd708018100003b04c940802e04e5f40012080024b00f0c0805a067c5c00ba14a558008c08007c901238080ea0877d7d00010c803a26dc480036080bce10002c48042598878001e080091d0af3d4807a081a2310000e8802e0906540248082b9370000948030087c37f00017c801e1cca500046080035f005f64803208013d91794e080220806c350037a4816e03b880006608021c100a23c81920a7e5001d40800b1b25b2e8802008d5deb00006880460807fc00560800d2b052030806c0820eb7000ce8801802748800308de1b80070067008015e0800bb7052fac80823ec778000c,
  0x18000118c44fc82aa0b2ec0002a080013d09c24c80260251e00010080001f145800803e022a9c008a08020e3000e308006085914f0000bc800a73d4f000060802f4103e2ec800e08003fb00e368809a080148d0068f4802a08009256da6a0806608027170017048078367ddc00505e51ac003408003a9073e5480260c98300048a5e5000058093bc6d000030805a08185f90001ec806608029a10099908294031c98000e081aac005208002f93ea37881b008001190d369880740303200234080dc3f0028a8825e88456c0016080076d003cf08018080020903e82080060699240012081a2450005d08048080ded7004560802c4dcd680018080632f0019488064031a7000020877f7100008c802a0800dc900cf28804c37d8200018030c900002080164f01a9bc8042080260501a51880360f39ac001e0778c0049808006bb1216f0806c081f08008808e7e5d0000488006,
  0x8006d9002dcc815808001d3007c1c80ae08012b505777881783b0a18001e02631c0048080136900c51c802c09ad14004c080010d07040480aa0b06f8000a03e4cc0090b95a7c00c60976a91000018813e08005f3002db4810208041cb02cb08807a0c853c00e45f258c01800802501003dfc8006080416b000490804208007f701c6fc801208012411b39c8808e080078d005364800608070910014a0804a0800ec3004dfc81c6080016f08001cf0162c10186aa56740024080305b028b6c8036080122b17e200802a080325900ce7c806205f1f800480805c290148e880484cc528004808727f7000058802820b7b80012080f877003b1c800c080de9d00014480740877c8300017c801c08016d318afd480060803b53001080802c0606680054cd648000ac08021dd08a498804408034450005e0802a080686b012e0c80725102f800be080129700374480f20801b83002288811808058ab00070881d008063f50005688312,
  0x202b00068085760002e0815bbd001554800203a280004804f5700006025864001c0811aef0005ac80ae0829a890001b082420944d3d00001481ba0d1388003008016af00cfa880e413449003b00befd00024080013d19a9f8800a080824900045c800e04f8680058083a5b300007880121c1f64007a080074b049d9080300801c3d001c30804207a41c00284a80d40024080004f10db14800c20db640062193e0800460801d9500cf6c80cc080ff85005d24802c083b0f300009481620800a851098688060080298f02e1d8800c0800cbb015fe081200800e8f0b882080f64d6104030601c5f8002801e0d8004208004d501439480780800869cfed54804a08017e10afdf0811e08b79b5000084806002c9ac00140802f11014b7c804649d9a000a202c3c4002011536c009408009a90656ac8002080009d08ca1080045aa3c800ae08dc03100006c8084,
  0x80163d07ea008028080018508006fb009f91006008001eb034ad08012094b0c00240ba30c006c080020b0382ec800606a620001a07febc0042365498032808011054e22c880e60809fc70019fc80e8441d440014080134f01ce948070083899f00006c801208007ed21bd308066080094d879dd4803e07cf78001c273510003c08000bfcb75888044080071f0280f0808408d4a8004c080c42d000330801e0800185027edc80141800bc000c0826ee1000f8c80400ac16e900000c801401d644004210ea28007c35ac30020c0807993000ae881cc080bcff000720801a0811401001a5c800608142b500032080180800a6732711081081554e001b00806efb00028080f003c6e0003a08028d900609c80380812779000184803c2913c4004c0800e7d018dbc8030b34c9c0042d30c68001a30b2cc00d6030df8002608004430bbcac801c0804633001e3c80308a35dc002a,
  0x80005312db248008082e6910005248006090578006a08000c108000d3018c0d006808108d90001e4804c08008510df4ac803c0832a8300009c80185f72dc000e08008cb1f5178801e0e429c007e6d5f200018080a511002810804e0803401020224800a21bc40008c0802479120ae88168448bf8005811881800540817a4f001f8080e60588dc0024088388b00001c8022081321f001f08806633fda403442b6b8c03282577fc000c080f0bf000834800e24b0b0005a083482f00007c8082390678000e0800a6300237481ea03b50800ae6798e40032080d5c70012b8803c0b1370000a32d774001208042190052088068139e6800e4080329900176080300802629027c4080585362b0003818ec6000180800a4901a3308004b9fbc8005a08017c92b4fc48182be9850001808016db0af300801e06be34019808057e5000424809027f5fc023a,
  0x8002c506b85c81b608000430369488032023744000408007b5025c8c80b00800b1133a004806408032ad00c60c832c021f1c0262035e38004408000c508001e7028821001802633000040800a9f00bad8802a169a0400ea08003cb00ccc08018203790002c8345f800120806b0f0008d480120800871023650806a1c64f400440806217002fd48078089846b00007c81ba01e1b0004a1aca7c00781450fc005208003f100f078801210af34003eaac28800d20800b1501462c80760800239080074f00871900aa080013308001b7068ded0004db98dc001e0809c3500024080606bb680025a0808687005884804002c73c001a08033470018888094087fa05000090801a08045f70123ac80180a174c00401f1acc0170080010d010b1c826e0800511084e70806e08000df0f428c8102049cf00004043f98009008000ef8d8ec880900800a67005fe8807e0870381000024802a08020a100b1a88072,
  0x2b1f3801fe066a9402f230dcf8001a1ad95c00547c2094046e08036e90063d0803c045b18004203151c000a24ba6000240805b790038b8801808001f70173588024080021d1784a08050080008b0e9d4080180b3350001c0803a2b04aa78803c48e82000780800277009990803c0800065287298800c01aee00012080181d00e994801204dc88002c080392f008240808a080628300392c843008010b10b841c801a080f6670001b880ac1d49c0000c080175d053d7880180385080048080606b000ac881a60801f1b0009a481de0ae4200086bc737400220813481001050801408daae900006881380801529001a68801c01bb40000ecfd18c0016995e380090134b980002080045503a82c801c19dcac000e0803fcd01e80080480632500042080002b8e538c805208002f90e6dd8805c080025108003f100e391005805c8e000c608262390002948048,
  0x4393a800160800b3f0388a48036080136d00b0a0802c18fb98000c080029301a1b0802425a788000c612e9000ca754b84001808004e12e93a48036d730a00116406fdc02aaa9ce60004e080002b0800185125125015c02568c00926cefd8000628120c001c070d1c001a66cb300030386290003008000a704beb08048c3476000b2080059f010d4c809044849400420415c800540807d6301245082ae028bf40096081721b0011f8801608005fb123114805608038c9012a908016c2ed7c00541acd0c017a06c19803440811d53003dc0802285b51c0012131118008a124a0401ce0e9958000212305c001e04baa8000a03002400200808fb70019548018913b14000612d6b80004035370011403a668000620e824000808004c710c364807c05502c0026,
  0x80d6d900153880061ec9a40004029fc400240801981002ae480481000017d82f64c0a808014a1000b04802a080d28900013880c80f2df800060b5274000a0800edb0733c88002080004f04de5480b219aca0002004042002f80593d000680800335005c20807608011f500411c808001cdcc002a0800d550050e0806c080025700cc88801c080123700333080200846aad0000508052599754005c084084d0004348030080127100106c801e0812d0d00030880700887a9d000048802608068ed00086c802808001df0a0fec8020573acc01180801af300669c8024080030111727c804e080004909dd588024080184308af0080620554fc00300800773424eec832e08222df0001808176080018500db1c80520a05f000d42b29c800f6080283d0293d480180800c0700433c80d22ad74801b00afd78007c08017b300edf0801e0801a3f006b7c80600b982c0012082028100075080600801ab901f830802c,
  0x801231001f70802801c74000b608011c3021c4c80c40671c40018604e0c001a0803497000de8803454ac80002001d840003a08000c708006830236950062080195b000cf882fad1ee04010608000b5558bb88470080a291003188801c6dd130000e08144c00240807c6700115c804808001f703302c80161e9b10004e100001d4a7cfc800c0805a110002ac800808002e70aba7c8052080ce7d0029e88014022540002e080068508007b500357d003c27d17c002a0801f4911a46880146d6c30005a08095270088f4801e080c3a7000a008034080007107aec8809c0803191094e6081380cc6f0012c56d948003c0a0aa000da082508d000074800a3eee18000e49cf34002a08006fb005068800608069e500042480dec10a60006c0800e59101738821a080422f00831c815e26c048001e0802627013bc4809a0800de5001998802044fab801bc152fb002a402c3e80050,
  0x83639b0003708046080011b08002bd034bfd003201fb8000523c72cc066e08000ad08000fb01c30100180801b650b38f0805201c524001e0f9a5000720935ac008448d6a4003e0ab807d000008800a0a05e401aa25032000840ef718001e081658900012c8080021a04000a0800e175355188038082c28004604ae4400380a1797f000014801e080004304c5e0809008000c71c910080b20800779011b8c800c0a0362f00000c80800580e400600e2fdc0084088acc0028080004f080008921933d003c0800fd901b684805a0800e5d0369c080da3d10ec078a080008308001990348190090032fe8002008004450d2728803c0811f39000ee0802e625b24003008009f5024744807208003a9021f00805a16ae14000213a288006c0803d7b05d91080700239d0000e08174ef002324800408024b50056c480060d0620000e024db4001c08017ff05a74480089873dc0036,
  0x800151836524803008062ff0095e480100810b13000d7480600808c1d001df48198080059336f30c80c8340fdc0076081436f0000f0803e0c4ec2b00000480fa08010c103090080480c2f70001a17825c00181cdbb40004080175d005ed4800e08e79250000388012a28a64003a0802f4100f750803805cf20006c051fc800b217f4e40162705960032a04bd140294080017b00b8a480320800347136c00806c8788780030093e18001c0801e130241b0801427cb180072048614001c0800925bb3014802008012fd0691b48006069b000066105c5c001c1ae89c000603657000321871ec00040811a4d000b9481b812beb400b40800329010f2481f80812f8f00055c800c0c93d4003a0dfb30008a08e299900003c80a208016f908ddc880063169a400202be79c0046080134f377d00802008050030004c080823ce4540026,
  0x16008c001a080e25b0002b0805808002f9015f0081a00800151080015d01a9c100f63f9c44003c0801f0100a34c806c0cbbc1500000480b208000490ea7e0800c0800269006b8880140b1d6000300800e1701ec8080ea080743f00041c81020ac7bbd000008834808199af00029880521a3b440042083705d0000f0800c080605f00058880240872a2500003080c018000030800047baf4514066080b59900903c8030120d2c0050080e0f9000244804e0808023000268810814178800520fa4ac01260bee480006156f9c00440800509bb96f4800a08064f7007b008078080018d028bf0801e08011d70081b48044080a59700026c80ae080033b00d990803a07161c000c0804b6501ce3c8072053b80011a0800edb02b5fc806208005e7012718803c10085002e60381e400cc17f1e4000808112390006448012130ee8001e0244b40036045d10009c0800a751147e8803c0a0be000360827a4012c,
  0x824c370002608024042428015629108c001e080025f01f43080100808df7000e708006080a5fb00054c802408008330bd63c8044080aa1700514c80045d3c54001aa2fad800100800239080033d00a6390024082a4d90002d08066082fd83000444819208040f9011820820c231f38005e0800089124a4c80481000025089d5480120808995013c088032440b3c00700285fc001a0807e2f0105e0807006588000060802b3f0b2f14803c050afc002096e95c001c08000df029f348066032a7800300893b7b000108841a27d2b40068083301f0008cc80240801d21067664806008004cf0111ec804e080348b030830806a0801273009ad4807a117b78002808005510093a8805008689b7000028805ad037d4001608128a1000fd880f2040a5c004660139800ce1171dc00040834fc00442b51cc000c082a5ab0000a4800403e9c4000e0800a67007fc08006bf41c40028,
  0x7ff1d40076256ec00006b98d1c00084c0ce4000c1a76bc0022435c1800b40800067080016f29e8610066080051b71064c800808001fd01540480480802cad000a6480300ad5640054032cb403b23224e80138082f4eb00025880a808009d907e94880aa0813b8f0001248070080827b00d41c806814ac340058082a845000084827808083b9000224800a080091d0e59b0810a08000e916a22480360f2c3000ba08155110021ac800a080080f07cf3880300801b31039678801a08092870003f48054c312dc0078cb92f400c435c9dc000e080244d0ffbd8804004984801020802f810ab7d48090080011b9b62ec8026630838000606302c0072080020b4b1ac882c40801d9500bb3080523e68ec0038080051b0034dc805408002b33a264c801c080020923033480025d744800ac107a000018395c70005a0800a5732784c80ae081bab10009c080ce0b6d1c0402,
  0x80384b002d8c807208019330147e8806408001750381008060080001d08001250dd7c1036e080008b08001bb2cbf4d000a080310007808002cf04f3e0801e10965c01440bad1400420803f7900073881fe095573100000c82465e0dd000a409531800120802dc7011d5c802a0fb0b0000a6e0904001e0800107118080800e08047ed00082c802a03f7f0000c8d782800a808ee5af0000288180050af8006c046c7001c008003c706243081440813ab70001f8800608008dd0022ec80266c46d000400801ec10463508008080024b392420804e118bbc0022080061f00c900800c08000290800a490598c900080847881000068800608b79dd00009480180878c7f0000ac801e72fda000480801381004ff080a60800083080019123d805004408074b7001e0481500800449013f8483b28d40c800661a86a4003c08002950071dc808c080d65d0020b4801c080109320ebe4806c080085f014c348156080011b040920815e080074500b57c803c,
  0x2f076c00020802c410037e8802808001c900dba88024080050b9c63f0800c080a8e5000c4880320801247002bcc803008012c10044fc801e0800d0101b9b880d095e758007e0808d4101311c8024080061f00288c801208003df010a70800c1f18c8006e080016f01912c806408000c508001510fb0050048080017f040be48084080035f10aeec800808003b90275e480060aa0e00034028ed80032482eac003c0813af3000604805e304ce0001808002dd05c7908036080023304b894802a08001331602308116080ef9f00185c80120218e000b40800e4b0232a880700804d8100127880300d171801ce08006474cc734801208000fb011058850408000718239b08018083a5ef000300800c1a40780072834eac01220817299000a408012ad6d4c00d808016150013e4806667f660000c08005cf0a0cb880a80800ed132a66880820801b371aa054800237a750002a080c65900218c804005646c006e080346d00c100802a,
  0x800647006270802a6e8c74001e08002d70061e0809c0808a49012738804808006230080e8803026d1c8007202ee6c0096081a53f00028881a40807b01001920826c08067cd006fc88028080059928c2a880140b7cb0002408b138001e1451fc002e056430001e08069b300122480180801a8904c1348434080a7230061ac8018052ffc00c008504c5000104801c0a7dfc00e008059b100083c8006051b3800161997f4002a080078d038d48800c085d433000030800609b85c0080080ed3d00322c801046a004001e0669d8001e2c553c009c2914a4000827854c007201fe80001208008051538e480a807cd0c00822a0678005c0408d000ee10d994001404b83c005a0ab18800480868d110000288040218988004a27f34c0294081103b00039485222d53d80078033208002e08018d921aecc8018,
  0x80a207001c9080480805d410132e0801c03c048003220fe64000c1bebe40040087f4410000e4805a0800e570b7fa880361d6bd4016208091c1000198830008001df83e2a880b4080260f079fe0801829c6700062081e9c0006653fe0001835941000305197d0004e53932c007258fe50006c033298001e153a4c001204a138007e0800373058a24800a0800481012d3880e6030fa402c447c24c002a08026810009a0809a036d14002003be84003608322b5000340807ec048ec00048c5824001a080002908000c50ca7d9001c080079f0da6d0803e13e12400400800a7f04d3f4801a08029bf000be0804043c020003002e1400020081451300110080dc08061cd0006a882c608107e7000c3480ba38f518009008045ef037108800402dae0002008005a708e76080580803d33000450800e080013d08001750e8965007608adaf1000078803c,
  0x55c8000185e52d0003808172b700226080b40800427032ca8817a04533402020b3b800042082818700009c801401f9f4004c082169b0001448006a56db0001808030d7003900804208008e100731481b2486f0800100805c7501f6f8800c080032b7b3120806c0800d4f5b7d188012080010f06c6e4803c040f8c00b6080222b0014008210676c60020a090225700001480280ddb4400cc06ea24005608001f308003fd010569008edcee1c001e08006a30209a080260310c400340801ca50025ec80620800335030f98805804a328000c08000251591e080021c8d34003c03bbac000629a1d800100801afb0238c8809e1e6fec020438771c0034058f5c008c080019903820c817e08025ab06bbf880d804c2d800c208000b3080096b013dcd00760c6e58004e08146870000e4802a0e5308002a08018b3000bac802401ca0400066622800068,
  0x9f003c0084080445301fdac801a080043f00a7f88018080181301374882e808006f70514b8806008005bf0119f881aa080028104798c841408002411c468c801c10c62c002a08001f700a80080120802f7d0023f4806e04a5000034cbd3a80038299398001c080271900c510800cafb888010e02987400720800529002ce880500495b800123dcc7c00420fec500040080e66f0006308006080160707239c801e08075070087d8800c021750003c0823b79000708802ab2ab5c002452433400aa08001611ab988802e0234fc0312080102b000f7880020971d40046084f577000048801a041074008e1383780014039bc00076080050300b30480e0080015102f2fc81ae01f3680006021894003271fbb800f0080023300b8a8809ca45030029808003cb00db00800e73528c00240c65bb700000480060800cb50120b0801808000971c9e208070,
  0x3d3ab4001e10000e5068878800a63d7f4002602a1d8003401bdb000146149f800786e20e800460801d750010d48018020c34002a08000f105b248801e08011c50af014800c0eac24009808930dd00001c80180504ac000a16a280003c0ec718004a080102b00afc480b208000e508002f9021931001e7ec3cc0072085a1000360c35ac005a040170005a060f84001804ef540042249b880056080e93b0003f481f2047098001001ff38019484c35001ba0ac8cc024273b958011a22bd940010080006d025d648012080008304c020802a0813df9000fb4800c2bd844003c1e42fc004e080006108000a704aa61000c0800b2341fd7880060800f7f5522f4803e080061702f300802294053c000e2271e0002e080097109708c805a7c73d0008a13c92c0008083c5c001c0559d40018,
  0x1bc4001b00825a00192081280b0025f4804202ea78003c080017f08005d5009f41000c0802e0102eec8802808027d10073c8802608005cb003784805208000a74143a88030081bd93001668803c3da97000721d9a54001e0839dd30001b080d208116410020ac800c596b8c007e0ee278002c0800e7d0027e0800a0b988c004208000ad08f86880627dee7c05b0093e640134080374900097c804e080160700faa0801808002cf2582b0801008002870121b0806c053f88002411e8f00006194934001ed2ade80012080015d080020b03657d000e08061570005188064080416b04e7e0801a08019330011fc800a082575d0000a8802008006cd004d088016080640901815c809e082824f000410805e080caed00881480c60801b05011838806c045ab0000809158bf00004080d2080189d002e3c80be4cc260025a08006790086ec826a0800287018b48802a08002b30ae13c805409014c013e0800b930028608156,
  0x8004c715e0c4801a080004305264880b8080044500781881141556d00008080058f01a000804c08003b900cd088006257934001e080014b080017f02382100260402ec0046080348105a3188018994ae8002a4bde9c00120805aa30002a082ae100e34000408021e90bbc2c805c0b7ac4004e037dc8008a894a7c00ee26bf0800026df13c0012080718300e11080720c79b2500000480be192510017498a9a8018e08004433890a48148080374f025fbc8156c0c1b000080805999003160801c0801480014080008b08001f71aee4100280527700002080392505cbfc8018080066518ad9c800a01dbf8002c4b40d000289b8080003c08003ad025728801e08038470099cc80180ecf4c0024223adc0096080787901b16880600801ee3060eb881da05417401be083012b000068803c02dd40001e082bf0d0000ac807e0802527001388801808002690442b880cc,
  0x16572400305787d400286453cc000e039700000c1214f80054080092b033bc0816811d17000820633cc0240870b64038c72bbac02080b282400441556bc001c080121d0036cc800208008f502e40080540bc6c8006a0d4e2c00080802dd300565c80180800ab5004ce4801c080e9330001a48096080d631003de0805c01a5d8003a08a423d00003c800e06c3f800b4080413b000e308046022cbc000808010a302fc448012b74d50003697d39c002204cd4000740857e990000888046108e1c006835a74c01860800fbb00b2f083301554d00040080130d0ea630804a0801709000e84800c080b7050001dc802808008e116278c806008000530b20d48068838b7c00043251c4003602ac300002469f1c004001ef24002c104434000a25ffe000ba0801d990087e48038d8dd9c0370,
  0x80011b015f2480ce4347f8020e0812afd00087c81267ebac0000e08003b900677c80660801e6d001d18800404af700018080008908000f1032b2100aa0806a9301eb9c84ae02f490002a080946d005acc808002321c005432786c005a0800175714c40800653ca8c003a080005308003b904eb41001462b438007c086f83b000060801a0f6244000a2119f8001e08224210000e480360819259001a1080120800623582384802c0808233015044802408001fd2610ec801c01a19c00b0080abf1001bf48042080013700d430805e08000bf02b1348012ab8310005003d3f00010648090003c0d8fd801da0803259002e448222080013d02ba40805a080042d034c8c84c809174c0014080048b5e5ebc802a0804c0f004f008078080e23d001fd0804ccb563800320800a8500ae4c809008008c305b3f48064134b2c0006081006f0045608008082e1770001d0801008002bd038f10806c4a51e80026,
  0x4e774005a3a9458002420a66000140810ae9000698805e08032cb00090c80020955d8001c0804db1007380801812993000d25ab40c00300808c9f000bf48002080b999000e48804808000c108002ab02e4a901bc0800cbb004ac081c229adb4005a11d098003408080f50001e0803c080008936ed18802aca6194006c08000ef11bb2480841f1d8400e608011a700af58820e0800517008a54801a080044305a9e8806a0801a930065f48032080006b08000c1077561007c27f6a8005ac10af400c80248fc00280802abb00080480d808003370a39bc810e080094925f3c8802c25a570001c117d3800600801bf7002fe8807208007570d898481680804739010b2481fa0802011075ef0800c080020b0188f88030339a48002208001c98647a48006c2cf28002008032ad000938800c0804bd9013f3080840804ee90067d88004081ce010002a080600800139080016f2084a1003233fafc000608002f5077ab08016,
  0x69749c000605cbe8000c081e77f0001c080460800167c6f924809e077a38010c08036f70728a080980805aa10009b0800c08059f301ba78808e080642700069c8032080a3210004b8803a08006fd05d54c80061dfc88003c08007db0055e0805a0802ddf07992c80980e1c1c005e0801a7b02d30080740a97680018b3b918001808002690112b881b0080008359bf28821a080eb09000174810a080177701c67080540800f7f08da8880466f44ac001e08093e5000720801e080052f00cbc4802008102290019dc80300921e3b000034802e081c30d000dc8803c0497d0002c0801b8300b468801604499400b6080fbc300070080966963940024d1e27400a05a73d4005040e4fc014e08002ab4e2c708104020b28010e080f9b90025dc800c0653bc001c16896c00845380bc00ec207d1c026408002a519eb7481321950d000c40823765000a08803008a6ab10000d88006,
  0xbfe23c001a0472c00016bc2374002a08003f50507c0812605d3e40182070b100198080007f08000ef0716c101ae08024f7000774802a0ae990006802cb400046084eb2f0002648074080007f04096c823850235c007e6dc9e0003e0801b41005dd4802a0801e4f0926f080420808c0b000dcc8024067e5c001e080116304f318801008001913f54a8823064f4380136084106f00003c803c4485cc001803e49c00da08074ab008ec08096026eb400ac081737d0005c481c20811f890016c880440800409010cf0805808000d30df200801806f210001415b938003a0816f1b0008c4802a082c83d0000608032081f2c100012480103fa50c002608076210036d081000b9f70002c41a51800040803ee10055b080fc277cc800a4080062f0112f0801608033b9000fb4806208000a30800101016d8101420f6aa4024808f48fb00002c813c08062ff0004ec81560809f2f00f3d880f2,
  0x804c21004ca882443180c0029c0df5b8008201a04c0254080c8030001b4802a01ad88000c10505000100800c5f00d950800c039cd8003e0831d2300005c803a08009ef01c908801808000fb4e2328801e08012df001f5c821208029c3048e988148061728006c0881f110000f0800c08449a50000a8803ec45bcc002e083c0170001e0809e08007c347992c8034080004708001bb046f8d004e02ade0003235423c004008000e563039c802608003d108006f10041f1003408075d900037880440d6100001c08013f9004de8801e03b6ac00ae04ac10001425fb680024080035932bfc081ba0811e2b002ae48278080149900158c844e080cd490048c0815802da1000060801ad5012134800408000651ae3bc80560805bb1000f1080426477740048080059900541c80060800fef0369108040080006d029eb080302714100014100ce8003c08001012ca3d0803408004ffb1700880067bfec40024,
  0x800be904aa308006b9094c003003236400e01d1ff4009409f9fc00f008002691c032c813408169f10000c4805a083d003000080800a0800dfd0066fc80182b0704001208000b50228a880200802185010d1880160f6c540026080049d024ca08010080402b0273c0801a1a7d3400580986f4009ca18bfc000201cca0001604a16c003c08091990080dc8008080064700a4748090797734000a1876380608080116f25cd48800a0e9f0400245cd72c001e2697f000140800b3f8eea48804c08000890678908192552f840066080395b00a0e0813e1f6e9c0014080006b02db0c801c08000a3404994800e2975a800540873b3700004080180800dff0b4110800ca49998004cb9ffa000360805d4f002e8c800608000d308003ad016d29003e080d943000254804e080021d0586108030080122b241bb08024081929b0000f8803a03b3ac001a6a3180009c,
  0x1300f8018c02d8a002a6080169706ae5480c0081556f000414803c080fcb5000b3480c67f13700006075a5c0014080244105ce9480280800c773fc3e4801e125310002a038784003208002ab9f4958801808006230027c880423a208c003c06645400180815fd90006ec801e20bc4000ea346dbc023a0346880384088a6a30000708244080008b038ef8803ec557ec012601be60002220181c0018066aec00300b64cc00260801e2f040b80800a0802a89008b44801e0800f6b2d3c30800608014bd015d5c80444d8bbc002a08000f108001070391890054080a2790012e08022052fa400800804ac50136b4803c0885f6f000064800a0804efb03e0d0803c08003d70061f8803c08001eb00bd6080140801a21006c9880300cd0b8003408000470647d081b837d48002a608005b30184f483543512cc002a1a4248001c082278f000f00801208004450718d48006,
  0x32834003009cb84016880700400ca080009702320880b60805eb701121c80760803ed7008e808008080020b00b0b080540804a8900b038804618a3a4006008133010006248006080018500ce708036022644003808d74c00d2144a70001c05c538007a08001a3079a248058080095902eb2480de08060d902413881d01f0f58014e080220f003c6c829001c77400060800175024ad08004080b58d0093d8803608018b900e1cc805a08110e30006d880380cb8a800240804c9900ddf0801c0800d4f01960880080805b1f00c23880482176e8002e0401f40054521454000c0802ae3001aac8008080ac5b009c7480960667a0005a080002b25af2c803040270c00160f4da0010a610d6c001008007cd008cc48006080013d080019100ee21004e085daf100024c800e0be7d80010db5a4800020800b1100314c814408ff2bf00002c826208a48a90000a8815008000a7080023303ce890030,
  0xda027c002ec63b880054080454900bb20818266752c00302332cc00580801b3100477c80080807a6501501c805eabe340001275aecc0054080092308df9c801a0800f43015040802238000038aefdcc04208007c3002aa8803e0dc5740046098af00170080031d0baef084140800cf7001288806a080045501f734803e0806d27000e988024220d9000040457c80012080098f0107ac80140800eb700556480400376d4002408005ab00f47480440802f5700144483f4081204004a2476900004080273500472880d4289600001c08127b7003af8801a080521300bccc801008000e59d191c80080c6b9cb00000480060c1108003a083c4df00024c8038080007108000c1260d450004080021d080036d00849d011608017f3217dc0801c0a51c801260801877042a8c831202b66800722bc92c00080b4a3c00120804751000880802a080a35100eb3c809a08023c9056b98809c55b5400212,
  0x933a59000014803409eeb5d00000c803e15b2c0000a642d44001408028c101966c80f6075a58000a12ebd40014080007f08001cf029eb500903284240018675544003c080366b001eac8096080061106914880100800595010ed880602d1e78005ca8b810004e02ffbc02a6080a187003b0880ba090fbc00d8375fdc000485e18c003210ea58001008003970183a8809801ca3800461f52dc000c2bb924001808003c785d76c801a1ca900024c657f3801ce080080f5a5054803cdb9adc004c08002411f2ad4801802021400182849dc003e08004a9080052f0042e1008e1c467c00420687c00024080003b043de8807e08042cb0015cc806608002a5395d90800c14a9180012084032500015c800c08025f700381c803c080062326487c80789a6aac00ae080ed5900013880980973a4d00002881ba57da1c00f8080016f09851c8030,
  0x2f9fd0001266be74002a052a280014c729b0005a1446f4010c0808baf000f9c85d2082c9590002c081000813f03000fc08066910dac00440802ab90016b4801e0864cdb0000d08034080024ba67598801e08000df080013906cd2d000c0801a170557f48044080a2290012d4801e04d3f000ae080657d00031480240800137080036d01b72500960f226000720244c400403fa6d40020080160903ada4801cbc7dec00504a7064007e2671e8000a08003372fb9a4801a293ce00070080009701ddc0821008005650097e0810e08000c5032c1c848c02d39c001a0825c80034085929d0001b0805c1544f8000608001c1278d1480460801b23000f00800206488c0016358e30000e13587400420801297081ef080900a237000542c05a8000603796c0048082b085000c9480580806ef300069c80ae0881c9b0000c080e60b11c4006c08001fd008f84803c,
  0x81651f0005c4800c0804681033fb48012080094d0bdc7880200800125a9290880107a09b800440801ae30019c080520858abf00003c800c080321500059480622b08400004a8ab7800063748bc004e0800c6d04acd080fc0848c25000078806c2d2dc0004801b030004e2e0cbc002a058d400084080683b002a18801e08007eb0e460c81dc0801da5009cac802a0800257008390803a08041330018cc8068620ddc0028a3e80400420813c0d001bd880364b1e540098080224f003904801208026270007488012080317f000b2c8078080028d04fb8c80220800b511b2ac08018081a5430005708104075668011a0460dc0270c162d401f215011001200a26700064080fc6d001068800c08f8b0000c0af36800060800089042aa4804e0800fa10b99d0802c67d70801cc080213514b5c08026082d3dd000064805808009fd002244803c082f77f000054807a07aa580004,
  0x8071630080cc808a080076d00269080482edbc0004e08012b30077a480160809da900cac880ce02fc74027a2b54980230080177b0047f883fa081625500015c80080801b2504a2cc801e08004193ff18880941db9e0000203d8c4000a0800eed0132188008080035909e46880248a74f00018044600005e080058f3995348078cab74400300904d7700003c80200815b29001334801cc0c4d4003208001e70868588084576730001e080034746433c80940808e69002544803018f2640002080051b0af348803a2e9494000e08021fb009788806623efb40006080074b0b3f608004080059300445880384901d8007215d92402a60323d80198a96988009408001e7014760812e206ad4008482fbac003c096e5c0336080017b02bfa880420800463005884807c315144007e06b76000361c55f4003609f789d0000188054031860001e,
  0x7f22b80162260e2c006e203888005804d988004208090850105fc81b227223000dc080bf7b0012788224080fd55001c7081fe08023a70022c4819008053db006aa480d2080119b11c3d08012082a8e7000774806e63a7b0006604aca40028080135701cdf4801e082723f000ac88008197b58007c0885f0001a319c9400340800871007a1c8012080025112b310c00e13ecf400480807ebb0038b4808202c0a00018092480100003080d80f0240022a1b4304048a0807f6d016f08812c112b0000080800a6107fbb08010080017b1106d0c0262f316400480821deb0000ec80b808001df0097ec807a01ba300064129cd8003008063e90006a8800e080191500106c80160800d2d826920801e12567c0026080030524c718800602a0d400243ed914003a1339b0001411f408000c0a09d8b000010804608bf5c001e080249b10f3f88032,
  0x807ca30006048004109344006c0520d400f80e8274008e08a29a7000030824008018f501a2b080020323fc0040029ab4000801c924002a10f7a80010080073707f4b880261824bc00042dfd8c005c087da4d00016c808a034c780076082cf930006cc80080806faf00056c80102e946400440975c400462186b801560829b150000cc801e0819cff00063081640811b1300179883060842e7100013c801e080003508004ff046ca104000815a00036080ee09005664808a08001d30135608032080120d030f34805a0e2298000c0da8f00052ac5d2c00061f9c8000262f64a4004cae492c0032088f0e100003880120599740030adf1c400a21bdd3000523a8bdc005408001eb08003290256bd000c0805ddd007134801e0804be3003750801221858c000e0a2d30000a2b3b0c006c08007b545e19c800208001f3008ea0801c,
  0x808acb006a5c803008504bb00021c80500840e77000064804e082baab00085083522bd184006608000b30800301034801000207130c001e49aa40008409f395b000008808208009eb00ef348030084512500009c80200f5864002e080155f1b7e488048581148007a0e942c0132080044302a17082da2d5d0c00080f637c003c4fe9c4011e541f9800e40d413000260c6cdc005408062a50005a4802e08002590459c080260801051015d5480040813a8f000b4c802a84b3280032080316d0006ac80182bc25c03660841167000328801e0a891400280800829007cbc809025358400120214f8002608000ef118aec802e0800a97019a4080423f81e4004a080276b0015e8800408004b1005a6080a40d6198008808021c70c82c880b00804c4b00cfc8841e0802e7f08c4b480380800a3d0070c4807e227cc0001cadd2580018080092500e86880801df128001e,
  0x8000e908001cd163e0100ae0828ecb0002dc800802667400cc0818c9d000dc4803c1795cc00fab74dd000aa0a98dc002808000431f323c809c080ca73000294800e02a548005864cde800d20801a2d04953c801a080010708003df00e9f1000a080fbb10000fc800608004cd1afdf0803008000d308005a70161d1000263b4bc001803f46400160800a99036e708030080193101d190812208089570122bc807c778d94004205fbb000541a90b8015e085281d0000c481000800a13098afc82de02f0b00010b2509000020801843001e14803c23d6c4001c1004c40024084c387000264809e080100f01b51880605a918801ce0801d2115c30480120801a931a8fb880547924f000be01b72c000c051a1400540802ccb00333c80e029ee1c019608002810139f8802a8743bc00187cb5ac00060989b8001401b710002808000e301914080a2080ea43003d148078,
  0x804b1f000324808cdd8304010c08001f305d1a4815c5c010c000e088cb8001c0571800048080abc5000210802caea688005e0e2b0c01ac09bbf40148080044f9acbcc801e080669b0059b8802a08018b3059754807828ebdc000809665c00420800c737c0de0800a8a281401080809c35000624815e157f0000608872c0021c08009ef1257f880ae0923e4016802878400a2a81ee80004082808b000090801e049374004e0691080026053b2400340801b370023048012122be0004407026801f8088dfaf00003881aa080872f00199c800a080bb4f001b00800c080042d0972488012080326f003bf4803609a100500001880420c85bc000c082b11100021c805c03ad5c025808007db00ded481b60ce2e8009a0866e750000cc8036080035b4b3798801866187800a80801537054498800c3a119000c8278c200010,
  0x26825800840805dfd019d90807c47947800900800dc900bd788080184d6801d8388338000808413d10002a88054cf33b0001e1daddc001e0220e8005e08128d5002574801e0802911001380801a0806b9f00d09c805abdcc380082035de401f20800c5b04eab08050aee7d0026e05a93c0240080102500236480262d4838001001d1d80008020bd800060803b3903304c8060af1ef40022080233301870880660b9c94001450a26c001209782df00001080240802db5059a58803c0ae2b0005a08003fb08810c80040802f7d00cfb48096080285102aac880547ebf40018c06019801680801843000e58813a08305510000ac80de0800dd51a06788006080050b1196448046080205f038c7080620801cb50a7fb480220474d8004408007570a5c80802a080009d02dd7c817408021f501874c802409462401f20805d19016ee8802208054b30002dc800c,
  0x88251c003c2792940042080000d08003478f8e0100120800b890a0ca4801a0800241006cc880b40800653526f408028080188f005850801216d87400440801c27001e148052080028300e16080560ec5340042790cd00022d73784006611efe0000c08dedd300004880562494e4003c027e2c01ba080043f01239082be904be4029a080d321001500807a081ca03000eec8018080085f13fa14801801c38400de08009a3da77d0807c0f9438019a05d11c0024479ec40058080083f00207c800608297a10009c080180800377080038b008eb1004a726a0c007002e61400080802b310011d4801208028670050c8805208032750009b4800c0800097050004803808000d301eba4802a080038f005198804601d78400420800d2d002fb880e008031f70018e885a60807d77000e8c802e08b1bbd0000908008a95ca0003a080045500e40c8030080269f00159c80060800cf73d6e0080247f27680020,
  0x802861001fcc805a08004fd0186c88028080035908003f50119b9002008431dd00050880060824a99000a048046120f60000e058abc00300ccbb4000408019150fd5e4808608008e18f42f0806a1583c4001a2735a8001608028bd00168c807420c1ac0004051b6400c60800185709c20806e080e6150003ac820823ae4c02460e9178001a02f524005417d014000608014330132808024081bff7000628807c7a6dc0006808012bf006d7082e6154c14011c0801fb5005bb480161881c00020b42c00001608006fb060ffc800e0a7730900000880220819b7300183c80d809911400060f6588001a8071f4000a08003cb02d690804a066f4c00040800bcb01a604803608ef79700004880740801f8500aa808174080021d0e2bf88280037c08020c2f3a8001140c9608012c08005d5003700817204923c002c3ab8840028081763b000da4803c,
  0x8013910481048018bd9b5c000a0803ec90053d08008138620001201d98c00660801273000f508064520968003601f3bc00ba080843b00acf881e20cb5f5900000481a40801669002d7c80e40800b4701de848322054270003208002dd17731480160dd760004a03649c004c1f751400960800a99002f88804e08006475eacac80060b12a000ba080055700abfc806e0e8730001e083f5ab00004c8018aa1c8c003c01cce4001e0b52b0008e0833ebd000654803021e1cc003c0804285007764803607e3f000ce0807e4300aea4808e08008510064c8802a080bbc90005ac8014081c2e50000bc8076080028700e1f0818818302004bc08005e709714881121e044400601656cc0054118c74004208014b1006438800808003fdb5b098804c0807c69000ab08066080821f00030c803c08001610766ec80c2045f0800280800fd344c1788042114c84008c,
  0x84456f0000d4801c080b9030001bc802a0801b051e98288032139cc400300b9dbc00280800e3b008b44801a084ae8500007080060801039002b548004329364007a080915100e1c8802808005db2062c8817c109280005250757c001e0805e1300c1e08132080134303e22c800c0801b2f0013ec80260ce2280072080074f151acc812a080038b037aa080c208696fd0001b481180802fb3011c6480cc0d211400c00807e6700828c8020b10cbc002e08000170ffd08809205e21c0022081d08f0000908014082457b000088801808020ef00209880c0389d58025c0802141152dc08020080010f08003a9027101003a09a6c9500000c80140d07bc003c0803871000bb4802801dfdc00563b495001301fe5d002280800191310ec080180800935954690802c0c7a6800ac0809aff0005a08026275dec00480800c11008d7c80be0520f800e408015830024c0808c080037701f6e880060802b33001e5c8054,
  0x801bef0707b88014080047f00490080b40779d8000a080083301500c802a08000830548d08018080b2bd0003008024068cb8011c03518003a6080063d17b0bc800219cd50006c08052150002c88384b0a07001c201fb04002223fe9800240800e8f04af40807a0764bc002a08000c57f2398801c080264b07e54080686122b000240800c73001298800a080122311475c8018038ba40032080004f2d8000805e080c7a50002c4808404851c00540802309004c8c8012030ff000843a0428000848887800a6080815f00d9148084054eac00a40807957000314825208037070193a880101fe31800920804c210214e48004b67a140012080035f0340c8800c08003e5007410803c0329b80056022894001601a4c0001e0803703030fe4804203588002dc4867c802ba0804681007d84802e0809053000f488038080006108006bb045b79001c1887300056,
  0x800a9302eb84805c08113170000dc82e60806f3d001710805602f47400700aad0c00d413256c00b208123d900061881d4080024b00c09080200801c2b00c170805a08058f9000f8c81a2359b38005a0dbb4c001841ff1c00080805341001a2c8022080062f01434080aa08026c900522480180804b85008c848016080042500c03080800800133031b708016080006d08000832230bd0002080023b074ba08024080d537003c5880100299e8000635f21400a20800a6179eb2882e41e9da004a845ba3000720800fa701452c801408073bd003ba4809a08003fd00f99080120800bf5970374804e0df770002c0810aff0035a8807608001cf045f24801e020670003c0803095004c68806e7d9bdc0016080ff07001cb08002321de4006a0805b25000ca880080a82d80042080465d0210f480ae08007e121e128805409e9e00042080b8b70008ec809001d9a4001e0dedc0001009f5a0003c,
  0x800025299800803a08001eb035b5c801a058c8800400800097080033d01e9190006080405d00561c8098aa2d3c000a0800aab00f70880140800e4b001d60803a08006df0179ac803601f08000920809efb00070c81ec08029e903172c810204748000720842fc0028080058f0058bc801e080145900111080960618840012080187f004ec0805a2deb8c002608000a7382cc081ec080010108001c9045449001608007c3004374807e080006b1dbec0801e18ea6c00960807e9b004908805c08005ad00f820821039fb8002d0080357b011e60802e0818c7f0008f48018081985f001c4480200801537009484800a16080000780800a9799e2b0805a61a094000c4691040026121808000a08001e7080028301638d001208000d301b3c0803e4f5614005417e69c0030586144007003f9cc00bc0800125c57b5480880802e03003f54800224f770003a0269ac0006080440b000f308054080017f107388805a,
  0x20118006008092990019c88084080047f01c9e08002081089500037c807664ab50007a09ee34003089d8240058080010d01334480660800f4f001260805008004bd00d78080ac825318003c08000290800089265b9101a4ab805802900800d81001838801e4c322c000c0b8e63d000004802408024dd00460480340802a89001a04805a08006f100a050804822f200000207622c002417fb4c003413a60402720806d5d00c4e880240802c9f0009e0802208006070373ec807a0800a2100d228804014f5f8013408007cfd99000822c1bc3780038100588000a08032f9008b8c803008011a500432c803e0804cf3000b38807608001c10425ac800804ef5c0054080fceb000664802e082f14f0009d8803c080064935223080440801d35005ea880180800c0701520880840577f0005409d80800880800827002d48826c080563900358082c208057b5003c3c803e080035f2b1a80802e10f5e40092,
  0x8007e112f5e080600800773002da0800a0b09dc0032021638001243ed940022023f40001e17d2f4001a86ebd00108080096b03544081d208033b900fd2c80360802ce9026d30807e53f8d4006e08011a500bfd8809612e2ac004208004a305e828801204939c00062ef4a80040080008b556368801e227a9c0048080001f11255480120800b5105e578802601d4ac007008118a9001d3481700bc41c010c023994001a0802c8100c6508006957acc001eaaac5800ac08f970006c1423c8009edc5cc4000425ce54007e04702801403613780432080095f001a24800607af78000408006c50858008050081531d0002e080b40811e2b003088800604e064001008071f501d364804e0804625001ad080660800511038d5480bc080386f0039d48070080384b001adc826608001eb068e40800408070ab010a88801408013370142908034,
  0x877f090000708022424ac400ce08009d93fa7b0800c7c530803de0225ec01120830673000468805420d210000c080089f16a6e880620802c230007dc800a0804ab1002dc08006080070976cecc80140813ccd00281c8030080b6db00598c805208027b300145880305e34e8000c81a17000bc575f7800420802c2f028c9c8052025350012cad72580002080075103a8ec80be3b51b80060081509b001638807a0811be1000604803408356030005f4803201abb800e2037bb401400250dc03365ed19800340805ea5001c808026080023998f74c80ae7c55c80040235ea80018080485b000ee8805c0800355162f708012080067f2cfdf4800a0801835180c7880080800d550044988018080009d08001251bed6900100234d800260865ad9000044800408003593aa0dc801236f06001a40801f9d0017e882b2080283d00f654819808000c505cd24803e0800a9f2ac6288034081ffab0002a08020,
  0x1ea288000a0802f6f012edc805a080079f003ae0800c08079ff000f78801e0803c85046adc803609216000380800a8100aff0803408033a1009cd880147231a000700803b03009fc08018083487900033080600bee3000ba080006d08002810ebc45008408095ad0006fc803806d8ec01428999a0000208007f7de226c80deaf82e000dc0801e1301b43881bc0801cb5000d50836808000a708001370e92a1001208032e900092c804c069e34003c08003c7080050b0076ed0018080281f00339c80021b2858002a08022910425bc801c08001bb036f9c8018042eac001208010fd1315388002080028102cbac8028080058100561c8036080096b0040c8837a080095519b8d4807208008bf0037408010080e9e70002a0801a0806a9100178c8010064cbc0048080538700cfcc801a080a5850002d8800addf73c001809849c014c05c96c000a08001011fb258809c080001f3409e080140801ba700084880b412aed000d00810bb3003a508140,
  0x4da480007a08006c5003bec816c075ccc001208015f7000bd080020353d40058048144005c08002d70c401c80a66a9c0805a808028610069f880240703400060080004f0800053039081000a0800c7700bd9c800e7a1fd00012952e2c003c16cad4012a12eee0006e1dda6c001608002c529e818802608924c000a0280c800b49d37d0003e08023ad001954803cb038c4008e080d727000480812003edc0003c0801e49002f288020041798007604f3ec010e080006b080025f058681017008000171900a082ac089c9800400244980024594a80003041fee0003829c290003408025ab015d38803cd40fd00014082ae0f0004d8806408006ad00aaa0804a0f31640294616a2c012c088c03500004480c608080ad000c40802e0803127009e4c800e082ad2b000328804608024410025d48080b4373c000a092fb80080,
  0x8d9a400060800139018d6080100ad340003208000a354923c801e0800209151ee0800a080042d02547c801e080021dd43af080f260c47c0046082b35700006080f83f00700030dd083000340800ae5016968803c08008bf00915080d2080202701ece484940805ad300586c80460800e9b02c9888224986c50000a1579bc000e080040f0299e08006082362d0005b4804e08160690006c880640802597000750801e080042578cdec806e08168110020d8803608001cd052f7c809608072d90004c080420803fbf00386c80600800d7902492c80d0080e6c500399c80c808000a301a2e4802808060ad00273c80060a3410007401e2c8004c08c7300066080110504c8cc80f64872d8001a08b685b00004487080947ec001e08007bb001d08801208005810030dc800c080a423001c1c8006723710000408223ed0001988050080022d02f70880540810f0d0015a08024080079f0e2d48805e080006b0800089083c6500c0080058f006c0c804e,
  0x80064d0643748008286b94001c08043a5002fdc80428e5798001a08000c10800191047cd5001cd20d2c0020080b8a500260c803a07849800840800e17548ee0802a0800665007464805a08007d3619b48802608000df080045501bb0d003c08a5d400580803599000e7c804208005ad2deca08036118b0c00ae0800337012768803ed9a32400222467f8000e0811dad0012a4805a9499d800340db3600014080bae3002a288094080658f00def08132122ea40054839364003204016000662fe3ac000408baf4003e6972b00046067f5c01ce080022d1393988564083a27f0004e080120801e6d04a84480145452f4006408017a50022ec8002600fc8003c51e3f0006a0803a03009864808c0805563014aec800608227a7000c68800608140990008d4805e080d7a70002108068080049d2bd000800a08000d30fa02c802c4a46a40096120c5800463b33f40038,
  0x632b401fe08049e10144b88190080008308001b1082639000e7169b4010e166b80006001c4c0038e0801025022764810a0814959001330803a021b94006028761c004812708c005c13c4d4001c080163901cb248078a9679400260809cc10013a0800a080035f080e2c80541dd8940012080605f003840800208441df0000bc802408058df000b6c801e080477d000f88803408001eb080036d029311002061039000dc328cf801200e8b480044080015d14a7f081e60d80140220080048182fdf480740800071080033513e11d0028c444b40134238b5c0006080175d16425880f4080bedb0085b080505dd39001d808001b12956e0801a08000891a8aec80520842f010004c880b6081f75d00128c8010078e4c001e08101c900078080484b68d0000c0802fdb00247880560800b1b006a04800a1cfae8002035e4a8023a07f4e4020a080214106431083ba0689cc0004,
  0x8063410026c4800e6cbae0007808000a701747080060800815111db480720800de51c1680800a0b6e14002407a78400300803a1503f72c80f801eadc002a080015d070d80800c083e8bd000448807e03b2f4002a08216af0000e88084082e771000b508040080041b019b3080380b37a0004e08004551fabf4801e0800a81001ac8800a082a5ed000504802603fef800a20800b7b0196ac80ca0803a2702745080d808154d90005a084a01254e0000639b87c005208004a90cd17080240213a80050089e76d0000f880043df3800020080aef50001c0807e080083314db248034080065300b4fc822808c544001a2de85800c60815b690001ac802403b7ec0010080068500f99c800c08015bb003b9480623f3338000a080020b0cee1480bc35a2fc0036187150006c02bb88003c01ff4000040800c0b1ca838803c0354c000429e25b40030080026b0447cc8104,
  0x800d4f2ad1ac802c080004f127a2c8016081afe7000f78803e0800a990020a485fa1dfe78005845346800260c67f4000408211e1000aec801208053fb02a3f0802a080340f0445a4805a080024101be58802408015b509a8c080180ad73000c608005ab116afc80da08001d306b15080cc0808447001f48800a08011fb0103d4800608cddf9000018802a110f1c00aa0d7870001c080368f00e41880180801c2700d7e880980e1358001c0d31a000480801471017370800e44f1bc0054358e4400461f9a4000560806695009aac802e08001251053188008794998000c0803c35003f50801c08006410d14788024150990000c4afda8002a8b1454003e0812ea7000178801803beb80040080093500bef8824c0596a0063008001f303540080240802a550a1dd8802a063b1c00486a383c006e080035b02c6d8803c0800c25001880801208046390352f4804808008219e53fc8028,
  0x80038f00b7908042080d4950048b4800e4028f0001608001fd0080ac80300800511185f04803e080481900999881e4080259d10ed8080a87d2a7000800800577dd03b0801c028f9800420931e7b00000c802c20122402f208001370a0ff883aa080127116457c80b80802527010e9c80360802923001f08801801c0f8002a0d0e8400420803d85004b00805c047ee8002e01d2ec0036026580005a020784000c08049690058bc805408002dd0800815006d15001a03dac8003cc0d420002208032cf006ad480d407644402160808f6900ba9880044404c0003808011a5004450801c08008bf007f38803802886800180804a7d00383880580800d0f0ee9f8804408029650118408010389ee000240ab2e800a204cd1c0044080179b06dbdc800a08000ef4b7b48801e0800c9d026d54801808018d702bf8c802448ef7c00442ab8fc0022038088001208015cd0143348054,
  0xcddaf0003c0ee30800080807b190018f880ca18083400440a0aa400340a6cd6d00000c80423426000068083617f0001f08100080008b08003350609f1032a08001c90800443015a2d024e5918c002080e8350002601fdcc00060805b9700044880064f036c00b412dcfc00ac1ed8fc000608000df08003d7012301005a07b234001e080002f3006308002080e48f001dec807213fd98002408001d308002bd01fea1001e07484c00183324ac001c0842f0b00008481380800869005ae4803808018b3006874802a080cbff005828800c01ae700022080363b01f494802c04321c002a08002775aa600801c0291d80030080099b124e18808a038f94014a08005031008c080f07edfe003a808279e500009081a008043f90266b0814eb831c4001408151b5000704801e0303100006081c83500062c8012081c6a3000ca080720804c6700083c800c035f540024080048b01dd448076,
  0x71ec640022069420003e08000ef0b15fc813c0800f292c30948186020ee001f83f3f30001a03bb6400760803037002070807e116784000ed146c8011e054abc00063b691000263301f4001e710eb8001608001b1022a4c800816cd1400ae08048010230308046093dfab00000c807a08006df004af0805e040eb4000206ef50001e08b548d0000648022191a30001e082600f0000fc800e080014b01f7c8803c080c7c1000b00835e0325140014080e7d70009ec803a08e5b83000018807408003fd8defc080546b7b38000a08002ef080040901e3e500420d0c8000aa1ba7b400ee08005ad0c69f081ac4da2d801360800cc7270f9c801208000c506fe58801a0800ae501b68c8024028dfc0058a548b4004231bcd800500330e801841bcbd00008080813b009b008016943c1400326503300048080266f0387e08028,
  0x8000a7209b8080f8080a39f0002f0800a5f7bf40066080486d000870807203c8dc01941ad37400a00805c1d0020f4801a0800cf700df90802262211c000c080091d00eb1480aa0805c8700d480805eb265e4001205e0e0001a9f79f400280264b40002081f55b000b188096057f1c001811ebec00764704300024080037140c2a8808c58baf00250080003d08000bf303811002c0800a7f022a78801e028e44001c244a4c00aa03f010006023d5b0000a08131950008dc801a02e53800b80800049030c4881380a3908048808005ad08006c5005529007008019b51c4fb88002344bb4003a0808fab000ea080060801aa70062f4801a05fce0001c029688003008006530066a8802c023ad0003a0824785000084803205e05800d20800607af429c803408001191c9d04803002c154000801c00c02d02470ac0028080b25b0001a48044,
  0x821a001a003da60045c0801bc50070488018a899f800280a2768002a08000490794dc809608010730028c8803e08d47b900004c802e0897aab00009080064c12d4004a0a705000040acba8005c046310003a0d3a1c00b60b17f00018080017f0800301063821004c08003f103da888024334140003c0800edb09dc3880480819f51001a2880988b58c801981e5ee8004e03113c003c0aefc4025873fb7c03220817d73001fb08006032cf40074045cd400280805c8900050480a845dbb400024487f8004c0807d450001e080080800a6f00e93080968ec57c001808009a310ffe480700b19840050080035502140480460375a80042087c17100003c800808006d9456374800405063400842b4244001804ae8c00ba085070100006082063456f40136090ac15000018837a0c1f24000c0896a01000044802e,
  0x710ac000660800c9d00219c800808023450033f4800c54a19c00ee08000e901d970827608020e7005e74815c047eec003c083d00f0000fc8276080004f08005950348a901084bd2d80056080d489005d4c800608029a1008ba0802408000ad16f05880120823f3f0000bc8006021ed80030080649f007ef880160942711000024808c08018350a5004800a07e0f0009233142c003a084c7150000a88042434a0c000e5d16b8005e080e6e30001bc80ce08077cf0007a081da319204031c06825c022a08000df08fea080580808119000e10800e080ea350004dc800408122e70010bc8048035ebc00360803d0d002370801417997800d808000c50893c8801c0884d8b0000c0807e08003a1051c6c801e08000499594d880300800959059d7880504f2ea8001608f22c004e0800293374ac080260800557008c8c818421362400027a9c98003c931bb0006c03024800720b4cdc01ea,
  0x1411100082080136d000eac807808015670052d4800e08982c700004081900800d8708bfe081d6160f340100080049302073c800e080a0610008d8807e54c664002e08004eb1d268081920800305270b34804408015c50078dc805804b45c01320801d63026dc08074080006108000e5060c99402a3606740046080160721a33882ba0800d817b3874800a047c70002c09d2e8001e0804307001eac806a0802d0702e33882760aa3ac0080b33114002e080d6e1006b40804405d50800120818e4500080c803607166801c8080376105af288022370d6400360801edd024fd88032676954008208006832bf8008180080001336ff008074080800b0003c880344706d000260811fa50005fc802e0801d4b003dc880a408001e70a24c0824008169b1002540821c0234580024080007108001197f06c1000408000b507c9c880e008023dd0070788082081048d000984803e098136f000028800408018df02e9b0802608001a31c200480b2,
  0x81af9b0000a882a026914801f408de0000300411200024360b6800e2686244001e04378802fa0800115027594818c538fbc000e08002870466f080340811767000d68803208005bf1e78f4800a08031ff006390802c679c78002a080dae70006a480520800515018000800208098fb00a8bc804c080062f2307e480da1126100064081dcad00088880200802bfd007cd8801c6d5b70003206490c0048074dc4000c0800b15032efc8012077740001c0802773000fa880ec03107001300ad85001580803bd705036080f012e9c0007808001751f60f081fe3eb9c402ec16ab5c001208000ad0160c880f008367f10000d8800208006ad03517480346e35bc006e9b1170001c346278000e08011810a3a548018080453100c1e4800a08022210052c8804208a03a9000024801a3dbee0002a080933b003004800608003cb004780804c08069e5004428808c,
  0x88d4d900005c8004080007f077ff480020802653007d48801e0802513000bec801e080116302a7d0802807dd60002608024cb01092480e22df51000485cb2000054459f18001411b030004008008531e2eb08006087a32700002480420646e00054080327700e238800870958800101bd6f800360800db700441c802a07f488002602003c00a208002595e2ae883e80807883001d588054080a3fd000180800608001510b9fac80f605de580012080390103b964802a08002d72d861080320602fc001c08003e51b0bf4815e1eaa68011408027c5001030801041037000440809ea1000a488036035704004e08004270078a08070080008b0b2e008042096186700000c80240800883009684806c234c840078118efc0020037844007c08039eb0398f4808c080020b00be1c8028083f3cb0000fc802c27f014001005496c00240bdcb4003608faea9000060803c,
  0x86f84800547f93f0002895c760000605735400140803c4f033ab4802a6543e8005829c928002c1535300042080062b2700bc810e095f13100001080dec1b7cc000a04d3a0001e08002ab03f44480183a365c00260800b4703768880240f5b60006009c520003a02355c0066554b200096036c6c010a08006cd0038e081a203f5dc006608002e30348f080c608080770014f4828408058b50120bc803a0826ad3000168804e081a5f700059481f811832c00020806871000458813e08001196a9afc80a008005030256a480c008000e504b87c8014021f1c003695fcc800280905ea1000048800208000b3080014b08465d004622eb8800265234bc001ed5b1400024080011508002950155a9002e05256c003c021da4007a08000df11ab5080dc0933af50000188122080ad4500325481489b11bc035c0800095018254810202cc38023a,
  0x80006d77ad8084c4091988016ca1b7a000d203a20c01500a2fe4008a0367380068186998000a08041ab022c74803208000430dc480800c031c580004520b6000023e17b400400800de5136b0c804a0800ad9210cb8806a03eafc0038080003508003df11df6500c0080fcb500154480463c0f18006202e5f4002a08001150803208058080042d2337f080bc297ce801a401da500036081eff700032c8442026880005a0fcf0c0002081b4e70002c8800a468c6c003cb7966c000e081b20f001ee08066023cbc0022080010d033690819e080023900929480d208001670a0fb0803e08007090f04c4801c07854c00600801f67096ffc803c080413f00540c805429e7f4005401e50400380521740024056c54002430c8d4002a080017b08001c102d161002a08001f70455e480823c30d806326723ac00361a34080090,
  0x80059362a78c803208019c70c9b80800a08104090001a4800e4d4bb0000408231bf000d688054080220f000a2080240800b1b00a5a880362c8464007a105278000a3bacb4006008001154aa114802608005293a067880400800c5b2c8818804408000c179ab30800a080039731176c803017b05c000e53a940006a183b1c002a1244b8006207c96c00b4088273900004c85ce86c67000140258f8005e08007c3463704803c0800af368c814805a08014d5024240810e08009490dd6c4802a01b7b0001e080006703305480780803119000744804e3f8e9800b61dac04004608323530002d080026ad96c00123983980066b74d0c002e08001c1312fc0802a520a1c001e81e070000e4e7954000a2f220000e00802d430038c0800a1a418c0002080227302c3a8801e5c69e4003608005270137808082040914003608002410399308048,
  0x8006a1520b48803008007e100b4a8801a08004810b48e4809401cf14002a035538009226438c0022080063d374f7080f004ef9000064026e4003003a7c4039c080bb6d00abfc81a002af4c0040080394100212480020800923001e38803a0805209003d7480260aa2580028081370b000258807202841c001808021dd000bac80680b9684000a085e1fb000180800c08004431c08a8813e08001b741be54819208004bd0300a8806e040324001008155830000b480d20800ed5001ba8807a08a0a8900004c802444cd74005a01b638004005329800500801669009f98803c080489b010420801c13d2380062021f9400060800905020098804c080b0b1001e00807204a2140032080040720d268803a080006108000fb072805013408010e70018ec82820808edb00042880067993c402640801d750144c4801e08006df0fd2c880b4080360501c160804608007cd064b54800e09f298006a,
  0x819769000200810008023ad047400813e080894500072c8042084690900030080740801ae30359a8807c6a28a0008c27eb58001815d59802a008009e30434188058080025900ac988002029374000c284b7c0052080064704969880060800d1f001cd4809608028bd002df082961bdbdc003a080f1d50000f0802018c110003c084688b00026880120814ffb00015480400800071080020b1edac5004e0804c2d004ff880382a84f8038e0800907013f14800e08010c913cd3080240800095058da88060078f68001c029fd0001208012b500fb7c80c008008710034ec8060080011584e88c8048081367900012c801405981c00b4080037300fa6483961f00c0018c5610b8001c080008308000a390d4d10048080074b44e1a080120816b3b00048c807a080782b001238802e796bfc00660800a610386a0804e86f7cc01d60800859015a1880fc021b2000060800eed003acc802208029650065d080c608008418f0cdc801e,
  0x83a5cd00006c80020802f290022408060197080003c0802b7b0904e880043e1f0000720800827007a0482a008032d1063d4484e20818cc50000c880640b71b0002ca2dbc8003c0800dd5300680800a0b6a9c00120801bbf0013688056080abbb0001848034124c74001e0788e8001808797470000a88062082af19000b0c803401bccc0080080922f00052c80e8082e8fd00006c817602626000a6080300d05925c80a408107ab00028c80d60800071045660800c0801915029d78801408276df000b20804c08005db02eab880266404bc004608001c9080020909249103e095e9d0029e080619301acac80020801327089e10800a08000bf054b7c800208121e10006388028042bb8003808851a5000118807201ea940040080011b06c9cc802008003d7003ee4817e0a477800aa0801fbb000d4c8082080005908000e5108961002a080033b08003470187d500140823cb900013c803c029bfc0004082426900018c80240f0d8c006e,
  0x864114006c083cb8f00012c802c61ad2c040008c8a4900006c81e6080221b02d8288008b80a1800160811f750020ac80320800a1f1218388010080050b293538803cc141c000480800829097bf08030080095500267080f2080363500106c8024080878f00b0b4802208f6251000060800808001510848508064080063d013308803c01e0f00054090b3970000188026db9c34003a08001a5029388805008008ef005258801e0851e4500006480660807271002e008058175c5000b4080008b0800115072499003e0738a400120805873001b588018aede58007208029a7010e5c81b40206c4055a055598003c080281f027320803a080015b0223d480246ac8fc0090093728d00000c806e3d2208001008012310173e88038029218001c1c95600056080af8b0005d4819e08032a70163b8804c0205e0000208044830316dc8012081a5e70000e880042e0b90003c080538f0010988030644088002a,
  0xec2ec00c608000c543348881b0070e4800260ece3c0012287bd8006608013f300b23481b608008dd1288f080f4080201b116aa880fc100004308a690825e11466c008a03c4e0003208407c00240cbb6c0042084d92d000190804608010b109333c800237eca00096080763d0159f48030026df4004008006a301062c80260ed988001e03493c001e080c8f90011f08060049d30001049f77000a8080025f1d8aa080800800e7d017020801e91c68402f208035d500288080783cb070011c0801c4f04f6b8805a0827ae1000074805a080570b00169080ae0bf62e3000004805a0972e00190080009508000b55bd7c1008cc467f8003a08b77c004e053f5800060800653057294800e08000f197d5f0801618000078fdb9480180944dc00120801bd9000e708042080d4270004a4801808020c3000d2c803e081ddd3000a408148d3cbf0001408006a30f2708800a,
  0x9b58f700000c83b608008bf00715080040801591026da88006080003d74b59c804201a5680014080045dd4d91080360800e95001cf48076080043f003468804809a9cd7000018808009fde800be0800269080085f00732d006c03f2640002080033504b1708066080cde70007648036c2f1680060338af80004398430000208006cd0800833003305001c080be79005cac802a080017b038d6080080a2374d000010802808000df46a34080fe865d84047408001a30109c481980247fc00168ab7000042080030101c4ac810a1e9098000408000a305a12080203a1ce00120080828100b660800612e99c005e081ea6f000498802c1cf240000a058a04002ad43f580024080006d08000bf2fc011001808000470800515039721000e617bf40034080b3a50005dc801208035710241388144289ad000381a65c0005a0803b11008954800a0907c800200801aff001e28803408016af001a7080240800065080045d089ef90072,
  0x64d390002208064a300141c80180801c4b0987cc8006080092b4ad570802603155c00349ea09c00aa0825bfd000148800408059990015c08050080008b0639a0800606ec2400725589b004e408002e703b268800c08011a1031710854808004cd01e940800608089c300e6b4801e08203cf00165880040802681037170803c09278f10000188038080139100237880340eee60001a01a3e400040de5f400060800edb0101288020080184d0039f8801c08008ad0031e0800c080103d09d2d880200800751003538800a11c58c0006080564d000678802c09fc1000580802665006ea08026021e0c000c0b54b40072080817d0065f8807e0809c97007954803041d614002e0839e69000060806261c55c000c1585fc003a938250022e0802fc30071348044080460300d5148010080206305ba6481dc08000fbbbb8a48012c4f3900046600d8c000e080058f1f5f9881141f51a000e2,
  0xfba84000808003fd0038a4807808008bf013de4813e0805689001d988010080013729749880241791c0001e080135d007e5480261427f800480800337634a98803a0800fe90413c4808408002e30095c4805a0800d79013f388002085995d0000c48034080949f000f0c80420fbbf80018be279801f249161c044c4778b400060803d850074f08078080251900076080105ac0c0002408001910e85a880360803f590101ac80240bb7c40008080189d00c5a480821062f00084080033b06be688014081bfa9000500802a04367c001001afdc00182c2c2c01dc060e9c00a60800b890db2e88056105b6c000439ef4c000e0743780046094ef9300000c819478396402be08031db08945880d81a628802a0211ce800b208006d92c3cc480140346ac008e08055c9000540803010482000120db6fc0042080079f493a888054084e8510002108020,
  0x99d53d000010802e05d72c0032b6cc500058080b00500030082f408001fd198978800e5aabd40502c0e4a800ae1a039400020446380034a5a0b0002601dc2c001e0800af126ef58803617b964000403042c001a08003d715700080120801d7b00238480280d746c00de0803cdd03663080d80803e570005a0806206987400222ac228000208016931e2b4c801209883f3000010801c0868afd000168806821c4b8007608008ad0095dc80260803e29005f50804601e3840014080173300139c8034469584000c01f2cc005421f4ec001a0801fe707cea080c408007e11e7878804a04ee8402ca080a4d5000770848c0428c8001211272c0018089345b000074807c080327b006c9c800c08118bb001eb4801e28000036b0788815c096180000c080018d00fe888026a3cc0c000a0234a8000c0800151080022d011a31001e4a23740048,
  0x8000890800599039fe500fe0802735026918847a18e94401c2092b300076080047f03d62c805410860c0008080178d003ee4804808011e7001184802a0801fbb065998801c080183b045570804e2e79940002080004f02dc10800c3c38480058080008307b948803e09fa7c004e0801367042bf0802a080385f002a8c802e0800ae5048a80805a40ec3c00540f144c001e6d4bc800e408010e70011a0807e08001f3080035f00be5d02040964d40402b4421802be08ff94005c26de2c000604b3e800ac25f380003e0f91fc002e3a03680018182778005008000a306eb28c00608051a70008d480220dfc08002c03e650001e080788b00b8f48028373434005608010a50010d880100f6018003218a13c003c0800097025c4c800c0801b2f0020fc801e09b7680006083fdcd00019c803c0802b3f003254801601e168001e09b2bc0026,
  0x3600100046080042500783c8350080033b0f6f94802a066850001c0da5f8009808006530048f8805e20424c0032c3dd3800420b3bb400ca08000a708002f90570f100963c49440002133900000418796800b0022d68010e57cafc0012080191b0014f8801607923c009602340000d2080089b0393e48012080038f6c1ea88080080a0c90031d880280800ce500796880120caf8c008c085adcd00002c8052080004f0d3ab8814023796802940312e0033c0800c312cc1b88006431bcc001225e868000a0877c5f00006c8078080cd6300087c8014316814000a2d7f9800120760d4001e080035b02b548800e0800c61002dac802e081c92d0009608078570b70001e196dc400120aeff0004208003d7004f4481da080062b005b08807e166d640026100024b0081d0800a5e0494001a080648500210880100800dc90027788042,
  0xe3dc0067a08000591aa58c80340271d4009c080006d03bfc4809e0dae10005e080160f01380c80026ea5b0001c08467db000198802402b830009631cb8400980800a61005794801e65ae780016080c61300039c8014084a2a5000094800a080060d110d908026b03b640016069048003203cb5c003a0806a930014a08026080cd9300072482ee0806bef00ddf8806adab64403aa0804ac500769080de085bf330001c480060801583001748800c081530006408090430003a8800608018d70913ec8042080481900031880240800cb52b73708048038d00009623cc7c0084080051708d06c805a080e621000a088032080a5c1000cf480b4080022d0b8f0c8004d73f6400b6082f6d70004d8800a089f53f00003c802c08006b9249b6c816c0285e40086080013908001cd0132390030134318002802aeb8009008004eb0c985880420e586c000c080224b07ff2c80aa082418033c,
  0x80490300053483c208036ad00081883660802e070047748108080768500307480100805579016d1c807271b608001e080067f0770948006080526d026040801a7cbf14003408442670004a4802a5cbbf000060801c1300198c80780808b130096b4806891711400120f6ee000662620ac001c02ad2c008407c734000e080d8370063688072d36084004c0c3fcc000e0804409000f20801c082b69f0000788012094cd4004808136c900012c800e08045a3001b2885920801e0704322480020833b59000430806a08016eb0061a48084034224002a0800371022bc0839e031ec4007c080236b00ba8480800800175016bac8012080078b0ab358804c080512300bdf08008080017b02da4080160805ad3008ea4801a2cfba00018a89250000408046250006a8801808023f3000fa8802027e4880004080028301bf90807eb2fb0c007408539d10000dc800a080070900a0c8802017d088019c,
  0x80002908000ef07c4c5001a055190005a6ef8ac0030025ff4001608000e30d04d0800c075e280024122df000a24b19140260567e3c01d80d79c4001408002a17a993c803604adb8001e826a1400060332c0005a711b8c00e81cc47c001e08012cd0be980800c08042050167288086084486100029c800c080a223008f0c8004080033d029724801e0fed00001e049434002c080024b080044f01fbf5001610b6c000c008003df0177c08150081036300342082c00b3c2003ac080cc41003d98808a080444b000834805012cd840058135084001a5f56f00012c83e54002a08009d91369b8808808025190e9c28803c080e40b0004b08008400fa000101cc68000300805471001f20803801df500118080189b0f1f80803208026c90760c4801623db100032080017b0a5ab48036080ea19004b2080940808483001818808c0d702000fa,
  0x8004cd005eec805c08008f900290c804e090801100002881ec0421c0001c030048031408001bb0ae5208234080003b04e3088034080031308811080300588f00008080044f8e13e0811a0858f550000d4803c0819ecd00014c80460801709011808806602de340008080188500182c80520807f4b000288801209097e3000024801e080003d16e288802408012b50291c08024307b7800920b890c00280396fc0072490e60001208008a50066fc804e67e120003008100330033008066080abdd000bf4806e08000b308004c7043aa901989c99980046145b3c01aa58b16800320800a130145848006bb73a8001c080061178072080ae043e3c000c0807877006f9c80262a74e00030080010f080025101f181003a06bed4003601ae200060080072779caa080de0801cf3033fcc80980800175080022d00d1fd0286a114c801ee3656ec00100e99dc000c4f6b5400080657c40010,
  0x800067073c8080a4080291100ca288076080095f061824814011d5d400e8080079f001dac8032082731d00047880b8c5af480066080003b315b648032431a98006c297da0008408000710ee2c8800c07bb00001c08002dd088518801e0818dc900198c80208a33d4001c0800b6f00eb8c80081c198c000a0805f57000bd0808c488e480072080708d0089748208080406d007f8c802a153690001a08003cb03e0bc801608026f50b8ad0806c0801ebb03f8b8809e031bac0162036f9801f00816df30003a88380080364f00bc388088081768900214880087d018800060814ac1000314801c03f7ec0008080addb001cac80040801bd713b39c8018b82204004208308690007c880cc7e4830000603231c0038029dc40004080b6d700714c822a0800119019e68803408003fb006270805a08007ed0a32b480c8ab4dfc001e08001390717508052080017b01b714802a0802f750040988006,
  0x80045507fff8802a080427300c81c802608b2b8002a12d1240094049d7c008408039e50497c4803c66099c006c05e7f40002081667b0001c0805202e8540006142710004e0801f1b066e64802c961f6c003a0dafe8008007fa9800420d4c140022080249b00882080840bd2b8006664eaa405d808018a702f2cc80a608002690488d08006080412100074480147e83e4002a0cdeb8006a0248dc001808157c003eaba7f80042080052f146d4c8028081c3b50001a480800800a4901030c800408005bf0d40dc801a08010910047d880407412e80032af5d24001c5b0e3c01d608d3b0005805d900001845bdf000020802ac5020bb480241068dc00e411b42c00344cc494001868316c004a100002b0e64d08024080ff0700024880540802c1700272081ec2b1e48026e08011ab2f025c81b6,
  0x8001bb08003e500db8100c40802b130704b8820a080010708001330295750038080a59700148480249a4ccc001c0811abf00051c804e09328800146bce700030082dd3f0000b080bab7c41c02380cdb6c034e0800eef02133080203ce3300090080069dd3b0b0803008022f70f7570802a080462500c8248054a5ffa4000a51d080002c0802e1f0344088034305640001e01a934007208003fd823e608056049b8c0060080794b0038cc80b8165dd400320bf0600018080134f07f2508042080071392ad04801c08017a50140f4800c0800347018b9480560801cb5004d30804008011a73612f080f808017b31eb5c0804c4a302800b00248c8002e13248c019a0800b8d002e18805a08032ed00148c81f20802d49051f20850abcb034005e02e5f0003208017d502adf4801007341c001a358b68001e21350c0064025c140044123f9400ca0800593687e588060,
  0x20ff0030c08001671edaa8845001d8880010083b70d00046880180c1c6800480800fe907db08802c080683f0004a0802a11e07c004008028bb000ad480440c879e1000004809c0808b93011074800a02563800181d63880006cc6b4c00b60800e271388f080720800239080025f00eec500c6081237f0001a0801008003cb01c4408006025d7c0006c5f418001e287094005c1c6eec01c0080a4d100030c808c080580f002d8c8244bb6764040a0800449027200803a080055d0713648026038540001c08021b50007388036080059501d88c801a237b380018447cb8002e080099ba7d66c800646fbf0006c22fa5800321f136c000c71a7c400a007b81c00085e807c01aa080493d006fe881548a1050009c0f8bc800c27d89fc00460800ec301da78801e01ecfc025834beac000e1f79e000ee08010a5270c5480c2,
  0x80e66f000800802419e358018a2c2a3401b208005a7074b40827a08008db001f14801a08017bf09d3e8803608001eb0396dc80424d94e800b80801c330803e8800608008cb13b27c800e034690009408002818c54888012080132d1b6e7c80420822c2d0000c080622ac19c003008000a334f79c803408109db000444804408001370722a4804e098c08500001080400803455010fb0806205440c000a08002950071e880480814e7b0028388056bb6fcc002808014cb0031a4810a08018b9000bd8808a3ed8a40250080219503a6d481fe095a675000018831a027364000a0854107000060801a02389c00dc5b5e0400360801e070b81888098080094d0058e880ac01ecc00008080004716c5b0803c080ace1001888801801b0e8001e11da9c002808065a50239f4800e08002a11688e0800408001330800241050239001e0800125b9031c804e0800be1013b00802a082fd35000054801408007b50035748066080fbe30004188054,
  0x8030e502542c80361e4918000a5e506c005408000350d002c806608000df08002a50771f1017667837c01c008019b500f9b48146080a65d000308808408000830fa870800408004550ab288801a0801f51064fdc80b8080012528ea148018080112701e81c802a0d6380005002c56000de0804fa50075dc80d00800301223b84804a0948f01000010821c0806965000ce8801001f42800200802da10022788012080c7ff0001cc803403510c00a87b258c006c0265a401860832e0700088884b00822705000ee8801410b01000660402f4003c07158400160803f370004e0801e0802e030b685c80260803335000ed880040243900030080014b259a10803e0806b27002a74809453b53c0002029858000a0800d8b0023348096046098000808009e301511880280569e800801fc408003c0750d000be080064d0bd09c80da08053ef0007c0801808061ff00f7f080126da86c0036,
  0x8001670800371023af1004a0229b4001c08003e501a754800208002a5009e00807608005110454ec80480801fbb09dd9480260800b6f0020488012080016f50fb7c801208188950001f08040080fa0d00063080c808016f71f17208028081f33f000150805a29f4fc003060410400da2c6458005e035c4c001e0800e2f08277080060810007002acc801e049cf80074ce4b60009a117a8c006608006a304cc20800808001d309f7f080e20a24bc00083f4204012a0800a750a78c881c405326001ae080110b3bcd54808a9dc47003925f3c9c004e0800b6503ae708030022150000a2607b40008084ce830000348022c46908001e082b0db00024c8074276fac002856a30c00184d4b64006208005bf002a80801e14ff3c00960804fb700b10880780aaed8001e673d24009a0802cb7000678803008022a300f6788012080671f00a1f480a80728c40020,
  0xeaf38003408002b300552080240418f800c2b1cddc003c927db401ba08005f30e4d3882ea0800a9700c6d4803051bdd40022080793900e67084021f61f400320819a470023a8804608256bd000ccc80920b4fe3d000008809408b35000120ed77400320801087010ec8800c982db000120801e4900143c806408022ed040d94800818d154002e08004bd25f518806808063f50066c880faba1764002c080f3d10023bc806c9165040034b941bc0012080033b080050900f169001e0a1964008a270708000e08134d7000964800c0803ba50022ac80c601cbb801b008000670984388018087b5ef000058800a08584b300006c8122baa88000fc080008b026b88811808017ff0610f8801e4781640048082116d000114803e0804c550006d0803a14b2e4007e08000e5080055d0152a10048080c7bb002a30808a08010c12e758c803e02af8000ee08005650a4184832c0800dbd009d6c80be,
  0x803aa900a9888046082492b0001a48116612fd000280801a2d0516c080182231d0006c0801f1b00caf88104138a300016080242900e124839e33ef9800ae08012c100446c8120265bc40190084602b0001a4802008129c700460c805a080a10b00846880100213d80068053f180010445c0800380b21e39000008800408006c52b4550808c0b1b643000008802e1ad15c00441a04a40010033bdc000602fad800080868291000188801c08030cb009060808008000bf0177e080480800b2303d31080f408012df018978823057e3c80076080386501d6c4861e0a632000ec0801d9908d6b88004080062f185ac0801e08000c131b4a480544387d400084642040016080348b0034e0801201d4fc000808019a308b6fc8048061e2c001208005e7029b88804c5ac7e0003c01b948000e0801c2b0130dc800a48b6b8001a06283400609d600c001e,
  0x8a4d80010080167501f6c8804e3c4914005a080195b0019f880302f2a88003c08008bf001a40800c0801127001cc880925eb75400166c973800ae080181d0037bc800e0800463051320805a097886b00002c80820398b8021801f538004006c2b8003209d4240052100002f08000e508b651002c02df88002e031f7400180800f0b4026cc80d2083249d000048805418c3c00066080062f1595648026080173300555880163f3f5400140801073000e9c81b063628c0114135554029408006170305a48004055dc4002a0897fb1000018801420a5e000100802fdd08d180804808000df080079d016fb10024036f18004208045f500cd2c80902e326c001808006ad2564f4812208436a900017080580800a93002ee0803204aaec0036080b05300af3080fa080ed8b00080480c8080144d00262c8028043e8401040802db501a104804c08003f501485c80982b4ce40012,
  0x8000a3080017b1e8ce1001e0715e40030080013d080033502cc550040327aa400420396c000a80802ff908c310801e086246d0000cc80503c2f2c000c04d9540012080050b007ce8802a08000bf08001011d5755000c080094d01259c802a08135590000e881901e2ec802ac11a720002a08015170017ac8134040d5401861f42d800a2080121d00247c809608000fb0b28688058080045d03b47881740805fcf007e908032080008b0205948076277c80009801f9f0000408029830dda48801a5ec87400160800e21002c5880200800985011c08800a08016d30a7f3480383925c400040801f4b0ccce4800e0806227007100803407e4c8005c0842a5d000220806008006230039e080de081a2310008fc80e408034ff001064827a05ea58021887231802ac08157d3000da0801603435c00780aa664002642f328001204306c008e982ab800020c252c1000004800a049560002c,
  0x8015432e9560800e024944000408046e50005f4801e0802a010d7700804430b49800360800e5d0020748018848bb4001e0800053033e60807c035bf80024080794b000ae0803836bbf0008a176a34022ed0d18004aa080023303a424809608006fd04720080580800869169cb0817008000df621830808208007c900d05c801e080011900e1f080082999e0000459cd1800020800dff6c8a14800a08000ad019b0080129fb3f4008c01aee40028080416b02fb8c800c35555400142e56ac0010ce38440020286e1c003413a64c00143af70c0022080817d015600800e0d82ec008409278b500004480304bff5c004e0800509846020805e16d61c0060062034007a080602f02147080a006867003c20801d3504528482ce08013df01f47082d008012d1018cf08006082f563000144807a08002410138d0801e763d24002808001fd30438c8002,
  0x8000b503bb80c0381b0470002808000e304d040804e08bd74300002480261d594800d0081bd790000a880180803aa500067880ce08045c70016f480ea033368035407a950002836f66000300801565001140808404aa78012c02cd6000f808005cb5710308120027970002a08878f9000034804e0800ac10b1bc0800a08000f101e5648030121e6c00382dba740064093e4c002408001912c9034805c241714002a080040901dd4080a0085f8000e4080555101d568800c059be0005602669c0012085d8650000b080ca0802c77000744805408022090356648150080201b0120fc8528081d18b0003fc80e008017090050fc801e0b3047900000880cc0802e250010f0801e081e38f00067480820813cb50008d0809c0803611018648801408002c50188b0801c043e7800120817acd000654801e024c480002039ee4003c456b6c010e730040003c1b5f780034,
  0x178254003c0801d63000aa4803004ad24001208000d3036510803c08006f7a7c53880360aa3dc002609d9c000880801085006ff0802a080051100461480a803b4b4031a0800a856b6c488132103c6c0142088b7b90000f08080100f700028bf7960004201b4bc0062081a0cb001538818408004271d7bd08008090140005e0e22e40020080715d0026cc8036286d1800040faa70014a080489b000c24806204c388009a314424001e1e8ad8000815266800060800f0d5556c4807e0c01d0001001ca70003008007450bf5508042d64154004ad387e801ce0800a13001c34836608013f3050e10827430feb8004a080213500fcc4806608002dd03f478804011eea80072080007f5a6d8c802a08017770797d0801e0800c4100153c808c092f9c006c08023830039ec8058080906d008dcc80181b2154001404c94c005e,
  0x807a69003e3480260746f0003c2914e80076080422f002364812208035e7000b6880f0080065b05d2c88090080067912ce1881fe083e6a5000344802e0808ca7011a30800203384400120ec018007008811df00004880264aef0c000408270bb0005ac80ec2333a401ea08005a70038b8828e0800089028ca4800608000bf0bec80805408baf47000048805a0e511c00060800617002c88803209725c003a08001194d2bc08014080010f00fd58801608041ab005a3c80300804c0700dbe4800e020a10006a4b99cc001a022f280234854f0000ba0800d4f00220c819606a0e000bc0a30a8003c0776b0006408006d3003648800208006a1042c5c8076081ad430002b8801a0c58fc010008000a3b16cb48138081443b00240c800808000e50800199037295008203cf00000c08011ef03ea188114080027707c440800ebc3c7400300800e8f0091b4804e080a85f005d5880e80800a1f0c95b88036,
  0xb753d0000e34d2dc002a08004c10419e0804004e5a000fe590e6c00280824ac300009c800808002d708004a300a2450004080258d1110e480180a806b500000c805a2a0a38002a45dbfc000e09b368005e080007108002f902d57d012208053f5030608819c07e630002c0535d8004e08080e700082c80160231f0005063ce900132080014b2a763c84903db66c003808014d5211b2c802e8b97a0000808001c908001df01bf11001039fa5000242214d800680804f7501e7b88012db3b8c000a08000ad080046303ac210006080a3db0005c4801408024d9045c8c80e208000892a3c7880904dfa18001408000c7080015d31de6100100255c00014643be8000a0801871052af480300800af300cce4807408397b700041c80460800a61215a9080600418b000720800515004aac81400801bf7004504800a01e82800060800449010a4c801e049230000808076df000260801008007130130808042,
  0x80892d000628800c080cb65007300805408000c107b9388004184d10003c080050900c258804802d438009808014e709e2a8806408090170054f0847408001610187088032080c88f00019c803c160484003a080094f8819b8803e01a03c0024080f94f0024c4816c2c9d84003e0251000018080080f129110807e1300640082897ed00150080011508001cd0197d1004a06d2d400ba8ed1680168208f7800460801c99001be4804a0800dc900fab8801e03254c0190080134500843c8006080050333fbd08062080025720f53480240802a1d048c14800a0802d4900aa108056081924700088480a01accdc0078b72c1c00320802d3b000b908058027fc00042080004f08000d351558d000802125c00a0139a64004472671c026e0800b1b02089884b8080015d27fe98802a0220cc0010081199b0003e4807e2dd4280044045820000a9cc81c001e0b4ed00060,
  0x8009430fd4848096081d4050000b08448097a4000320826f410003ac805810dbd40006033c6000261397540012080694f0005508054083bfb30000e880b408018df000ce080cc0806c6700366881f00752b80092595fc4002a0834ecd0006b0801201c8a4001c0804e2b0164ac80540800b8d01b024804808000a31dec448096d5aef000e440d7a800426ffc24002c08000c501d9b48012028e38000a0714e4003692dcd8004402906000ba0a592c0400027714005c0801d7d005fa480463bbff800860808249000614804608056150014d08042083363b00063c81d40bb464026408061c7018594803208085eb003fb8804291f064003ccb2fb40022ccfdc8002602f20c007608002f53d9c80800c08008211413a8802030d2580022ca50b4000e080022d4e02d8800608001012f824c8018081a7d30001dc80280644f40092,
  0x27731c009008301a900066480c4080d5f50005c4807e02aa500018483ea0002c3204e800280800fef003ac88050024488003c08007db007e20804208076f100232c802e08009f5002640801a08006d90d343c80040805b19005b748054087a3f300009c805408003d101547480300949bc000e06e4b80078a590e801902b3f38007408009490283c08094085ef61000048801808000e308000e95820a90006080030105d1bc800e2c1c40003c04938800780422a80010080016f012348828208000ad0955ec8174109584036c66459c0002081d2fd000230801c08009070050b88002cbdd240046080006108001391dcfb900a873bac80020378fe8001208935d7000034802a0824727000aa0805e6ef6dc006e080069d0058b880400800a9f01ec18802c0fc77000102ce1d0001a0800445004ce48030082279900130c80340800fa101a814801a080067908d5e080585595f0001a,
  0x8057e50008c0802222088400ba08003cb060c4880263069140004080e7f100513c804208000ad08000e5914a3100840807d3900115880bcc9c7d0002808004fd124b6080360f91bc0002c4eb50001088ae500050082e349000af0802808026d50023a0801e60dac4003e080fa4300603880ba080dae900120486ae0bb6b800160500dc005a742db8000c0c19200006020b2c00020833b4500005080480c344000820800aed001b54802011fd0401a808a6aed000024800c080cf7d00387c806e080122b02eb08800c181360001208033a100323c8064023a3c00141bf74c00161e372000a2390f54001a0803e0900aca8800a0802443077b14804406280c009c0b852c00a8084cbbb000124802e0801c2b07d3b8800e01e16400460801e6d05e8c0805c10377802622a765c00bc080856f0054ac8046080de610015c0826004ee8002a6,
  0xc9ea4004e63e0f0021c8a80c800e4080006d2a0c10801e40ba3c021c080016119747c8004068814002c080595d0013fc800c0809a0f00399481120545a000a40801b4f0585c8805208006f110bb34800278ec30002e0800611011334801808037d5050dcc803c080c8a10037ec80602bfbb4000224c68800641f1b200012080842300081c80e073d82402f80800d55004e6c8030080787900021c81b6080223100174080860489ec000a4a4f600062681adc00580850ce700009c801401b4e4004c08003f509e3ac804e0804a2300081080c003e8b0000808010f300efc080120807ba90001cc806c05a4f40028080014b022a04816a0800409003b6083040be18800321d8e4c00fc49160c023a08021dd0009f88036080004f080031d149135003c08177b50000d48040093658f0000248006080041b004a58806e06d4e40048212dac001e08007d30ecf908078,
  0x1ae62401d20800089040c68820c25438000d809a970011a080836f00050c80d011547c0036044d30000e0802a250747a4804c080283d004f8c8032023ea800040803457000f90802a392c7c014a0801e4f19d5988162ad8fd401863cd96800180da4180038080268101077880040800095080022d1fcad10020080102b029db0804e4b97dc000434e1a40050080b377000ecc81320801c5504f2e8806405bda00180080091d0026a0815008016f70465c0800e086b54002a080366d001550801e0801a7d1d0e648024310a9c007008018d1077604802aa648f800a808001334e733880ce070a74001e39d270000c080034704d6488022081a5e700050480380a4bb4009a0805077018e1082d60801f7515ec94803e08000df016bb88024080058117fb00801e08023dd00974c8024080f60b002254800408001510143dc801847955c002a08016f9025f50800e081a7af0009dc8024,
  0x8001198be864800248fbb0000608008e10c88fc807c08093a7000d1480120805507018078803c10e030000205e174006a0801ee303766880140831d8d000050803ad93d940002024ce80040080a9bb004ae8800e0801c4f14d04c802a2848a800e8080160f073d58804e08004cd0553d4800e08171df000100801004dee0002a0add840060053664009208005d1062d88801008017d500e808804a080298f0070048006081458d0002f8832e363dd40332042f9800460802ff90004a480800551cc005815645c00660493e00014080092f0041c8804e08040430034cc81f60800a8b002a3080482b8de0002408004259fad28802c080007108001b10868c1002e049adc0018080074b01f44c8008083f4cd00017c803008048b90070b4800c08008bda378848012033c280046080007108000830fa91500962d36f0006804f580002808036af001e9080269fdc4c001e08001330589588036,
  0x80013d01a92480d8d3352c0024081bdc1000bec80fa074a7800fe08020b9001864800661f060001206b024001008000353442ec804808031c7007b0c80180932ac001e543f60003c46b708008a08018ad001a9480022995900046714d740042080006708000c70cbac1000e203a34000408119e1000204801e3140a00048767eb001ce08000290ac074836c0801a05013374801402fe6c000617352800c4080bde300492082fa1b08340026080f241000460805208014b71fb54c80840bbcd4001a6b260000180cbdb0007c193a580006080899500036c807e08009430080708020083203b0000d0804e08002b3115b5c803c080470f00049c806c082d35f00086c801e082b1bd0007488010091f0800800444e8003c08002ab16cfd080460801da50270fc80804d7484003024cd8404c808002834d239c83fa08001c908001fd0108610032080022d0283ac8034,
  0x194a3c02c6330c1000ac0800049080008bab94c9010e0802a9d000c3c8030081b9bb00009c80323a0e2800d808012b303d73880e2080073701aa848032080125300b42080060802e3705b07c80460800b7b07474880080b6370d00000880420371fc0036080010d5a03c8809a0803feb012aec80f008005db0214d48050a86f8c000c08004d512eedc802208001333d63f880200396e800760803c0d00144c80fe01b0b004a80801f0d001c80801e0355a4003209a3cc5000020801219cbdc000c6d3f4c003609ea68007e0c8006b000004801c69ab24003c24e91c010e03b910013e08071c30044ac810803fec40062080871d00fce080280809da90003908044080268f000f28807808000f1c7bf28805a05864c005a08000b3080013d01a3b10016082fd4f0006fc8066080539f0015a880503bc488000a03f18c005008056150002d4801c386e440026085d4310000a083c008000df2def608246,
  0x800b9900231c8056042938000a109704002c080017502a9bc800408288850007ec805a08007f765ca00802008006851b9c40809c0882980034b800e0001442cab800464b42e40044081405700332c800462130c0026560350001cc4df88001240826400204485f40070482214000829e3fc024c080926b004004807c080043f4fbc9c809808006830037e480e2b5068001880806cfd0056f0800a0803e0f017ea4802ac02d48008015494801ae0800fa1156f8480d8080373f0004d4815e080ba55000f408052080586d0228e48018080062b16d6ac804a0801ab9000f88809c080251300422080b45ba91801c208003f124c89c8010082486300030c800201cb70003408012cd13cf98801e087a497000024801a080008b1efe388082084560100003c81941dd06401ae0807e610003f0803c0804f8500178880860804fb702bce4803671f8c0007008028bd0ac7a08012,
  0x80669b0008dc804208076b700ed0081622f5d34023c0800e570b32e4816c0457d4001408035810063648048414ed40034abd584000802310400a050ee0c000254c7180060b09518002a040d44014e0823b930001f880140800c2f00bda08022082fcc500060c801a0803f67010448805e0a3ae4d00000c8236081489f000100812608012b905f584805204bc30007208457ab0000cc804e0431100030080214f00d6b082661e15ec000a08058c10266d0801223e5fc00d8080017b08001f305856d01048ae2ac010009195c002c16265c00243a6a0c006417d60c00da062ee800b20801de1000e4c80121a70f0001a0802b9900e8fc8078080396b001c248004192f84000c04d6ac000c059364001a08d15df00004080780802a6b0605b08018080007109e1a0801e08192b5000aac82aa0801b9d0cc9f080e6711a1c035887ede40120,
  0x83c92c0082169fc800c607658400021f6958002a17c83c008808008a5026034802608017271c244881eab4a91400ec0805a13004724804608ab40004a01e664002a0800d55007dc8802a0800209060224803008095170011bc8028081d2850000b4802a08002833c0d808044080122900999880520800257025434804408204fb0000dc85f80802f050885b4800c08002f500d0d480aa0217f0001e080d97300321480180801a05002c6c800436addc00a20801445001608800816098800243960e000407f4460004a06e8c40078082ed7500005c8034080262906198c8006082ed9f000078803c081b26b001950803008003f100dcb081322f2e9c011447c9940030080152510d2d4811a02a7b001f2153e64000208000471919c8805408002cf08fc60800608367f300015480180801b310171ac801201af00002e24455400380800ad901a20480240802b4f003cdc8034,
  0xd3c54037e1f7798002a08019b104832c803a083d0c1000150800608023a700852c803e0801073138418801e080107b4682b4801e1cc19000165936c4002408017cb06c8dc800e08000a30446c08046080064d0069cc805ad37880009c09a3be700001880fe0316040244dd117400840810967004ee4820c0802e3902c67480be0801c19003168800c08000a702b2f0806615ce6400500d952c002a04a390009a2bce0c00180800779003bac81c80f44f400020802d1f09a0d880c627f61c0040669a7400ec0473840006109658006a080092b00ecf480020c03d0004c0801bd901d4a8809c08000f111964080320801471000c5c80ba140a28000c0bc330004e0801bf701d81c8136430a58019a9207ac0112134d3000c6080642b00fb34829a01ddf000240801181003a6880ce0801c3d07c7a4802a080a931000328801248a01c000c,
  0x800059080055702b3e1016a05dadc004e0800c11622eb08012020f1402440803923000e048038ddc43400785cf7ac003603be18001008285350000a880180818f37000e288002080b1f50073b48004353a6c000807148c000a3d3ae8003e20796401c008043b5003834827e080238f001b808112080020b46086c803c0806c5b00117c803808006fd09525480dcb0f34c0066080038b21b2b081d60800d2d56da948154a9c8e4003c08053db0006fc803e1e79e8004c0800ac18777108068080008b0800161320541000a0802615003294803219c1c8002e026cdc00262d37600022020c6400200806e150023e4801208a7c0300003880420e0bfc000a0800397010ce08068080006b08001150429b1005201d5a400f69fb28001a42413c802580ccd08013e546a740002080df87000118808e080350901e4d48026d3e820001208047510005bc803c080006d714a048078,
  0x36c000038080009d0dfbd080246ef1e800102ae478000e8b868c008a26b328007608051710006cc80c20292a80028dafaa8005a02a84c0044080015d00fbb4800c080035b09a39c806c7c4fe4002a572de8003a08249070001bc8014080042700649c80c60262f00226a3dd9c00c6dc3158001e1146cc00fe08002bd4b8d8082e60800eb900228c81e02ff8ec0030100009d063ffc805a3e4ba000266734140030080183b006014803c081dba30000a4804242f898001867cdc8000a0800aab0063e4805a08009c70144c080ae615dec00020813e8f0005e0802203cc240006a06bf0000e0804135039754801608008bf176e9880d20601bc00029779e000820804d83002e74821e66692000fa24492c01346113b4000a08019a303a530801e033024000c0807d8f00024c80500aca84020e,
  0x80003d04131c80ec082fc0f00017c8066082059f0000f8801208018b300d19c801c301e6c00141e77d400488974ac024442ccb40018030d8c00083d1e1c000608759d90000808060080007107c940808a0825c2d0006c48024082d9190003f4800a0809bb10002708060080028108008150091b1015c0802cff04aa1882900e57c8028608004ff0037bc80380800301004b64801e080009d09b500800c5c5e080138038c68001e080892700a9f4804604cf5000424ca0f4001e04d0d0003289524c000a08e27b70000788030244788000e062abc001e0812b87000c4080129750f4004808024c50014248012080055d8cc28880580800053100638812c0800443080047f0053a1002008003d10d93a081440800851009848870c08004190c8100800e047b0c001c0801003121f74802004f15c001c27a9d4004408012fd010844801e8d05300004080bbcf003d38802a129f9c008a,
  0x8000e503bd94801e0806949000820800a07092c00440802351005b9c803408008830052448314345a9c0010021b3400120802113000b10800808005b306752080580800133073e90801e08050a10244d4805c08001f7022f9c80120804bb3000ce8807203215c001e02de98006c01d42000348e17d8007a082cf5d00054482f82314ec017c0846f6300005c803608870890000d080545f358800640800c2518198080140802b6900288880ee080616f00030c804e080134f029be0800c08020ab10a478800802048800100801d530073388032080139135035c80dc0817bc009e08001c1173fc080d8b5877000d6080789700ebbc804e0802ba300c46880bc0800b3f008830808408ae689000028802a08b3b3d00004480e40ee9e400702a9474013e085e1c90000f0808c2e23b800e8080029306532882e2080c1ff000bf480080801625002974803c0801b2f000fac801839284c002e080f95f0002108042,
  0x8015c510628481560802b3100430880f00800a930ae1c880f0085ead700007881340800251007d808040100002f6e5200807a080202900524c802408056f30054c48030080007f2acfbc800c51bfe400280800b5d098db481ee08002a101e7a081029cbb94004e06f680015c293fa8014e0803b2105dd14803808256ab000ed4800a080195b007db88002080dcb700143c807618f10800185954b8003212340c023a100df0001c086888100016880867ddd1c007e08001b705bbd0803a04e384001e080451100084080060ac1ab500000c80720811bf10014d0801e080026b16fa4c801e350d78000e08057a900babc80e4024d4c001608062090060788030081e3cd000078803283471c003a1c81b0006008003e5056610801208005b31a765480a2c0466804c20801bef002484801a0804b31000c508090080079d89a59080420ada14001008180a90012cc805a0800095107bc880b046ead8001e,
  0x81ef29000414801872cef4002408e40ef000054801a08000fb016bb080122d3e9c0046080002908003df0613210080082c26f0000a0807c0801ca301d41880ce0803dc9004cf48004025ee4002408cafcd00003c8020041eb4001c455fc4003ca2e5a4003e01f490004632154c000819c9f4002a335da0005a0800377017b84804e0800a21038810801c14b27800963cd08c002a080079f4bfe88806c08394210000c080560800e170069bc80780800e6b01454c814a085fff9000070854cd243a8000c080009708003a10592a1003408e4d2500001880060d302c012002f5ec007e08001c91424108018080071f1a4c00802a04bec400a272ae7800a87322880018d26f78000e08009c70b58648028051f0c00320596080066051e3c00781d7734002205bf38004a2072740036073e98006a08009a3b125bc804803bfc40030,
  0x8010c1004864808e08001cd01945880740809c9d00073081200dbf5000dc080033d00c2e8803e68abb400780f60f4003a0801e8900c8e8801a0801c4f011074801035756400128517000006080f281000a44801e42e0e8003cb0d3c000b0c1dea00246080085300b51c80940814ae90001a4806e08011a101ef50808a080017b0214cc82940807aa1002984808402fddc0064080114718a9d4805c0b6a2c00ac029cc4001a4f240000ac0844f29000108803003f31800540801e25002d60805a08086d7004c8c8024080010d04f074800c033ffc0020bd29e400c4080006708003a903fad5003e080e29d0001d8805231362c006c081dd590000fc800c02ae94000e0803a27001208800408087cb005430807a08079d9000554804c17d414000c0802975093f3c801abe88a800280819817000318803208007db2894e487ae08000f1014298800e080016100ef54801e081066d001570800a,
  0x81fde3000ae0802a5570040072082cfcf0005e8807e08002c500df74801e3d6b3000b0084d135000050805e08001f708004630086ad00362aafc800aa080348b0341b480820800a7f049b30801eb77464000604fe78006c0801445060e108066080009d080019111ed950060080a37b001644811a091dd0003e080003b08002811b4ae5003008011d70032bc80163b6ef8002408006d309b46085fc080a3f10010a880a00d9cc8006c0800737006bd0809e55e1f4000c19c954001c0800751003f54801a08055b7007870802404800800360800eef023b34804208008830070a8803c08019450a74e0805202732400b00829cab000124805e08020c50026a08008034a30001c08008f5130b48801e08001e70463bc801a08002b308006f1005979001c0816a1b0003f080de03fe6400ba16b0c001940805a7700a138805a08006fd00281c8030c99ea402c2080125301e600822866f21000b6ad4b9c001608085fd007f688062,
  0x800d217335c080c6080675b0009cc807808000ad17f25c83fc0be34403cc3cc1d40008081bb95000eb4803c0806b59001994802e399ab0007e102c3c006e1a9b18003004286800040839b8d00015080020802395005734803608022ed01e3e08006adb6cc001808061e1025844800c080048b152f5c801c05666400920837cbb0003b0800a080018d10aea4802c0802c8100c22c802a080028700e650803a08018b9004944802036ade4001c040dc4004a05edb0001c30a458003608003a10201b480321456a8003008002650101c880600576c8020eb1206400420800161112308811c0eed5000a808000a780ffe0830003412002823648dc0028044c04001208008f91c82e8806c084a9cb000030808602492c004e0881a8000a0804b77001a7c802a0800139080028d035b8100660804c550027b480142eb70c002e0800025063e7080140850eed0002f88034,
  0x80006d1f17f0807408eb08002e0801091054c5480bc08b599900007c80f408ab7c00e670ff00007e08f5e2100002c800a0603300024080069d61288880800802195001738802a080065513fcfc801803e27c012437da84000e080685701184080ae5c0f7400820803ea1001560819e0245c400380962a400100d524c03ce0800eed006b98804c2b54e000b40800c2504a47880440804ea1001a30802408000bf404b28802e08180a30000cc802408032f3000b04801402a4540082051d38006e51aacc000408186250000e4801a080015d00dac0816808c9673000050804608001a3085df48062033460008408007d300b1f880284cf7e8000e30748c001c080000d1af184805625a6380064bba700000c0803565029928800803998800541bc550001208004d509482c806c09ed4c001608254170000788078080227300151880c605e3140066,
  0x8000a70800125197c6100660c5f3370000048012089a0870000508004173b98000e3b32ac000c080cea50003ac801e080026531d46880180807ca3001088803a091af4003cdc158c003c0810c4b0002c4803209f5c0000608001991eb1c4806a0800b29006ba0810801f65000380806475000b2080ae2f1b8400480b2b4c012c08008530a9574802a088069f000058801e08003c70497e4802e080277700cf9080a20800b1b72144c815e3c299004e008dec4100007080220f02f400203ff754001c0800b5d0124ec805c6dad1400541c239400240800755004c0c8040085ae810000e4800c1db5b4005a0809b45000b4080140801ab1017ea8801801a638002e461004003c08050c9000b04800e080cde50031488040080025725bb5880c2037eac00a0078d8c01d4082104001808598c00361d8b90005a08005151dd2948344080387100164c800a0805491005ca08018,
  0x80043f6d04408026080499700350c801c14dce4004a05c8e8001608242ef00036c802c080556f00679480ae1c7338004e08006a3004aec801e08009f55f4a10801817f3c000a6080095f003e1c80024d0470001c4c15f800080c8588000a04baec000c081c5a3001be4800e0818e0006c080018d06dce8801c0559b00020084d987000070805808057a900b5e08030092280005635205400cc05d4540054086f16300004c801c08106910014dc804e080010f02a54080eab3e914024c3c2a6c003001b5ac007a080013901f4008048c0cbb000d2358dd4001c0845a610001a4801e04ed680026021f4c002a0802d9d0101a880f00813aed00011883820801d210a13dc805408056330017dc801e171cf0006c0800199b7af98805a08affc000e080017f014948805808000e90119e88008c4ec58002a080773500041c80240800bcf063d4c8066,
  0x8001b71dfb0080041bf8e80024080012502625081daa91acc018c080009d08000c50a8ffd061a0a9cd0001c0805c1d0129a88002084875d0000ac80120803d43006a9080280800f5b013b0080620d9ec4000a080179b003258807e0811e930016148038080026926b04c801c0382a4000e080a98700b90880160801e3d00b4e4800603db30002c081295b000218805a8f066c001003177c00321cba60005808f6700014251b7800160807dbd0021fc80140802e9d006d9c80122d86900088080006104554082d0080dc6f0019e0803237c304004e01b8600084c84028000616b7dc001608001a3008a60801208001370a4934802608e97000640800191076c98800208002cf3045bc800c0c570400a80d431404ae080184d005a6082ae054fbc009408096cb000e1c80380800101012b5c80101ce69c004477bc0400126960e0006410c548000c,
  0x80021d46db80809808021b30e5fd080101dfd300002080d597001ea4801008000c702f604807a0808e51000208803608132af0001dc800402d8f4001e033198002a082411f00030c803208083ff0073f080e408008270043b8805e0828af30006e4801477e3ac0006080277302e778804c05832000cc084a1bf0000488006029a3c001e08000b308003df02448100ae0257dc06bc20719c000c0783c4001e0800df3003758800402f5b0000c0815ad5000e8880020800347cfab6480160800209009af88072080004f080021d037b85020c08038cf01c934803001e06400160801c1904b480801a0802669001e1c8024080023b03b21c805a2a7250001cb43168001a12dea4007e0804787016fe88046152de400600800329053fac8054083673d000054806c08039b301bedc80020233f8003c0806e89000560803c8729f8002222c80c002c10784c006c0807225002ef4804e184748000c,
  0xa40ca00008080036d00d190805a194ec400161a97f0000608000b508001bb05d175006608007b5004f98800817856800344711e0005684a42400700803be3016bfc80d4083323f00013c8094065b4400a208110410051c0801408003350309b88492084dae500005c832220bdd00018169380005c051248001c0800a9f01a550803e16f454005a02d6e0001c25f8d8001e0809d1500024c8056080010f01ffc0802e080ef45003084800808020ff004cac805e0af8a80002b7d954002408002770800581007bd500f408043f90485dc80900800ceb004a948060285a5c003008002ab010a948012080001708000e9205f8100020b5eec004608135c5003ab0801e07200c00622fe4f0001c08003d1066fd88056081bfa700177480fa0804d41041aa882de0800f530b0c148070080132700198c803e07ba00005846203003aa337f7c00ea080026b0096e8802a08047bf000e3c812a,
  0x7440000008080aced00bc90800648770c003608088ed000878801804e5a8002a080986f0009f4802e5a412800448c3050000c08000d383ff6880580800407007ae88078089d5f7000018801430f73000c008000833e1890804604b29400e011fefc007e065c98008424d1200276708184020407e59c00fa08036050041e8800c080a91b000d2080847de6380030de244800140802e6f002e90800a0666fc00140806b9500067c80c0713c4400be08011150010f8827201b554000408001a5080075500ea3d0096080009508000fb084481004e01d394001208001d3080033500c8410092080390100110c80062ec9d0000a04c824003e08001fd4afe0080a23a48fc00d608008210029d0831a080c47300025480640803fcd04632c80b6b35388010e080032b0186ec8028080023b120594802408023c50006cc800203bff000460800b7b002ebc803804c03c006a,
  0x80034709a0c88302080410900043480060b0518000c058cc0002808002a100c630801459a89802500804717000be8806c08041f3021d50801208005bf68f2a48096,
]

theorem S0 : RSFrame.seg 52999643000000 52999643997880 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514104055145555555145151541115155555155145555455554555155545541141155555155054145145555505155044555145545455414154155145145454551545505555155155105555155555555545505555555551555515114515154555555555514555555555155555155555455555555555555515554155555555555515545155555555555555555555555555555555555555155155555555555555555555545555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999642991808 0x0 D0 7556 = true := by decide +kernel

theorem F : RSFrame.finOK 52999643000000 52999644000000 52999643997880 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504514104055145555555145151541115155555155145555455554555155545541141155555155054145145555505155044555145545455414154155145145454551545505555155155105555155555555545505555555551555515114515154555555555514555555555155555155555455555555555555515554155555555555515545155555555555555555555555555555555555555155155555555555555555555545555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999643 * 1000000 ≤ n → n < 52999644 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999643000000 52999642991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999643 <= b) (hhi : b < 52999644) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999643 52999644 RSData.cov b hb hlo hhi
