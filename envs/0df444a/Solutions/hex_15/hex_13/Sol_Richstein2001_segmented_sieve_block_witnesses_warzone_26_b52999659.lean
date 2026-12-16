-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_26_b52999659
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:33:56.904479+00:00
-- url     : https://prove2.me/submissions/10fc45cb-de6d-4925-8f3f-b58cc2c2a8ff

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999659. Every even n in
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
  0xddbbc00023cbe90002e6105b4001e356988001e0824ef900015c808c0815bef001f8480cad41b100048080011901c62080aa0800167080080f00dce501005c1f2400740800277005a348012080bd8b000380805802f670041c0802543010718842008003b300779880101bf5b8006e083a87300004c8064dcd10c00540800277013a04802c05240c000a26328000600805215002dc0801808007eb36657080067d8f1400023ed280005208424310000848012cfeb08004a0de8fc002208000a7090d20800c080018d0412f8802c080153d0015b0801008000df055b9080180801091000ea080380a27100030c90890000c08000670b4208800aaba4640032427fc0009a3c60b4012004ba44003008006df1a92bc804e0801c190182d0800675fd2c0014081fd03000994802e08000894329c0801408943bb000028801c9b9d60006608004fd00db24960e,
  0x6253b0000e0868d89000224800c080280701198480f60802795097bd080702967f000420b487c0050984cf400780c04cf300000480240fcf4c00b821cc54000e703ec80030061fa8000c0bbaf0000608b68010000a480062915d80054085b9c10000b0801e080af7500383c80180800bfb0156ac80a6084c31300010880021aa98c00545bfe4c003ca50b6c006a0800b5703f8408078080038b60eeb0805a0800283ae3c2480020eef18002a080017b1b4cf4807c03d164006e0800e4b00a6708240080169f0378108064076fc8000e080085f02aefc802801aba4003e2da640001c9a363800960803497007fa4805a3f6eb8002408000650643e0801408016e505a8a8804e080189d007a9c815c0800e8f00c1ac82ee08026c90b52988184082821300018080c20800ef9244fac800a0805315000d0880920805179002b94806043058c004c08002650102fc803c,
  0x8002bd00b720801608003470a49f4800c08289910000e4801a069578003420f2800008080035b189d90801c08002f52473f8802a23274c00d21002c0002a0800ae511d2dc804e08000530d0e3080023b855c00d00805a13002f1c81ce095c8e7000030839e0448b40010080028730b094802c208f1c0018796e74003c04d44c005208003b9ab09308038081942f0000a080be08000c50615e480aa08005d501a3b08028080003b1ed98080300598e0001e0800f4f171174807208001cf037e0080420800fd30020648002084c06f000208801e071e94005a0802da9014ac8808a077e4c006608037f3010bf8824408051490014a08014081565b0000c8800c8597e0000602938400460800cb3003e88803c03297001c80801871075cc0809c08009f771c4d883c00861c49000078801208012d100318c80564c5a58000a2f6acc000808167ef001334804c70f14c0144080017f05a4bc8132,
  0x80049d094348803c0224f0002e080013dd8aa9480ae01d658006808016cf0c28888588080004708000973d0139000a023e44003c0800c73006954800c0829e1500012c802a08001251c560080560800cc70f72ac80520800599014730801e08003df0084e480300800517002e148018080d7fb0004148012080dcf9000b40806ca31d78000c0801da5078ff0808c08001eb091208800408a7db5000030804e08007e10105248014186c640006080031d007de080484b7d500136080067905d69c801e148278005408005f302910080a808002f90f68708008082e5d9000aa0802a0b9e39b0000048082080a0fd006af8803c08052eb0126f0803e2c2744004ec721e80106370d4c006c0fb604017008005e70159148012391c30007c0808b210009a881200842821000078800e08005ab014c1481260801af3124d9082980800d8500180081a65f8e14005a19e40000400800419003d808038080013903de708010080045d0e03d080c8,
  0x8096cb00432080382b85b0004008008f9015b10804805f8e00008037cf0000c0801c3d0beef88076a0bfb400020322b8006c064f30007e081be2d0005d4801e0836427000418807808040f700e55880361753e400240896f6100005c800c34880c0054114364000a07b54000a8080732b003c9080b008000430ba1f08084cfadc8032abff8c404fe080775f0002d8802e080038b005ea4802c08013810ee49c802237fbc00060080154100a08080780219f0000608016e108ecd4806c0581dc00060501600006048504000602b638005408031390912608014d1b6d80018080042d00396880040802173002880802a0812c950011f48026058ba0005a284a8c004274d578004c1a9c100060acd190000e0bfd9670000048028080122b03e93480ba08002e3aeb73080120800653009d14802a080033da3d478801224dbe400e6,
  0x1a41c8000e316a5c004c588bf4006608033a1006c48814c081649b0001a0802e08260330006e480020800053080009505c3010078081adc70009108066020d1c004c08304ab0006fc803e08005f33b22708028080143b275e208012080e471000a2c805604567000401c7790002a06507c004a0256b8005e1a8e5400380809a9d00c124803c080017f11e36c803633714800160c2484001208006df01b678802408002ab1fad00800e0801c8100d1bc8024080156b1643d48054bc22ac008208c25000180815c950002408060080015b0b94008078cc003000ec11a638020e080c775002d3c8048021b6404f208155d70002288078081181f003948801a080012508003d7028215008224ca800014080bee7003e18800651f5cc001c080051514685c80060804c9300dff88036116c4c002c0deac40046add1380030a9c33800bc49bfa0003602e574000a,
  0x8111b3000ab48016bde29800aa524eac005a237b3000100407d0004208138b300020480420800083094f9880e00801ea1006cf88010080af6d005f28804808001bbc51c18800208006d3023a04801811fad4000a08004a993513080200800e0914e8d08004080f13d001e48802c337f100016080003d08000ef0422350068080025901b934807e19cb9800300808e7900023882e808003a90800a39003f3903360a6c3c00d61352d0002a08000673d7dcc801808025e10009fc800601a9a00072a085f400448c17cc0028dc377c00260800fef00255881ba08079d90050f4812e08085fd0009c8801c1621b00002029f3c00103be1c4001e0bc0700048a4dd20006008004a3c424e080020807ba90002e480160800047080004f17cb51000608192e50001ec80183232a400020357d00024060c98007c081a8d90008d080bc0803469005998846c30b22001fa05bcfc003a,
  0x54a18004e08021b30012dc80840800f07047c7481c82d5cbc00407ed1c400a41b6cbc013c0aa80bd00000c802608b4180060080065500357881da02ec94006008018f510649c800a080042d28b7b0805a16eef4002008f48c50000648058a316c400b0080be5d0008748166080017f028bc080320e764c002817843400147aa22c0012080038b0b7340805e080098903180c803c080032b0800683006d45001208000650c7518821e08029c300190c82080800ce306188481d6050ad0003009095ad000010801e071dac003408020330138b4801808010af006aec801808002f903420c80120801cf3002328810e08001cd075d148050080429d000c1c80b2351738003e0800af1028a8c800424609c001a0800d79051e508018080a6030026e08004080250102c2c880ba05f39400ea080056506c330827c052b7802fc01a320023208037f100099c801e0800067080083f032a0100440808fef000298802a,
  0x8000c102c70080020bc08400a0080051105346c800e0d5860003a08001bb10fc8c8002080e6cb001a7880f4080025f0075c08042d8c4a4007408001cd74692c805a08043ed01e6e08054055588004c080c037000960800811ac5000100800595045270805405d79800060930840012531d680030082a2d7000078800c041ca0000608021590021b48006080227f00094880440914e21000040803a0804ce1032ab480684efc3400540805a9d002c44807005b374001e4a65c802c038d1a80058080009d2ea328801489702000300802ab9012200801c02a5280174027f6000844270680024080032b004e9083cc080602300ba18803e71959c004c426e1c0074022804003a2853d8008c066250003a080060d085e6c806273272800060d06640046263e200018c5e11000a47d5e28001e08035c3000614802a,
  0x81965400144c8d0400160800fad001ef0800e0812ae70003a4801c080013900c45c8030081b8030000b4801e0801f5112b6a0809601b7740012080038f0f5d9080021027640016080094f13a9a0802408008531096f8802a0800bb91d8f4480180802abb0202d4801e089d59b0000188012080015b01203c801404e194001c080047f00a4c4800207483000dc0f9f78012cafe900025ec8db6404562111b8018808071cb01c0e8805e30c6e4000e080064d00b6b080340806b5700ddb8806e069a6400120801bf7005cd8809c0979009000010801c0801d5302b2a8801a08086b700020c801608001b79bb33880140601300054082b24900006880180800e1d00161880180a41a3b000008801628b42c00600800bdd00ec04809ebc54e00070080edd7006cc080260fee54001619ba68003208002a501bbd48052069e40023c239f0805883f2848000408fd9730000308018,
  0x8084a9009fb4815e0a523bb00001085c201a40c000e2c2af0002e1ab71c004275171000060801ef703c4ec80080804bad0004f4801802ad6c000c080539f0036dc809a0800b3f005628807e080049d0593f4801e08003fd00d380803813ed90004e08000e5023984804c087663f00015c804e0800a9faf86c080260823ac5000244809a250d40000e0812f8f0005ec806a0801ecb02efb081080800a85168240801a0815bb100016c801e080036d0200908018066220004c082247b000138801808050830005e88054080002f06d59080603fc450001e08000652bf8fc80b608008e1bce5f88004080006108002d710c741006c080006b0348a880140800f25255340803c08016a904eb4880580ae858000e0200a400d010000253139bc8062080037303504880fa0554c400f805df6400de065e7805d606079c00305a9814002a0802351005788801c265260002408002570369788050071a88000a,
  0x800209016e9c800608009a90271e0801a080041b3a5b6c801e08024d70b0170802e72da94006252c0f000c44fe198001a06034c000c08011e7001afc801c08030df0190148026082f1eb000058802e1cffec0032021698000607fa44000a080078d47a1f8803c0800af15a9ba080b41e985800180862581000048801408002cf08005cf0061a100e208024fb00201c806e021ac0006c03f6280022080046302cdfc837a0802e19003b508010080b1dd0003f08038240760003a0822e31000a5c81ce49a310022444475800960802c93097814803408019b502f40c80500bc3ec00040805dd30009cc80200800c7701a02c805e080010f0345f080500800853005990800a1aee84000e0804f670020c080d6611e14004e080900d00034880500800b576ef70880840812fb30038b0808a080452b002044800a066a0801380803d21007d58809e07529c00480818629002794800a04ab980066,
  0x8054130012188038080199301b72880a6080028d087f54802402ee3c0008081d8910000ac807c080064900f0cc801a053ff800a602244c0006192d50002a0801e49001aac803e1c0ba00040023220005c0852d3f0001188018c1e8380018086664900005880844000002996448c084b01188005a468cec0030080063d052184837e02c7980010080760f0092b88026080a2310004648040080051501608c802a0825c1300019880ea080a56d006894801e0818b270000d8803e08000c708000e3023d35034c0800a3923d9fc804a01abf000700800529003ed0805c2818b800100801ec504753880060823df500018c802408000bf0435e4801e08007eb05f11880021fb0d400460c3d380050080018d31d9a8802e080099b8b535480c2080963d0032d8802801a208007a082e9bd000124805e04de0800fc35cbe001ee08051df001484803a0800acf0058b08602081afed00085c804e08002571d7c508022,
  0x8002812ca51080020d5074001e0b3d50013c11bd58000e03f63402c208002f90dce78805c4d04e000580801ac9004ad080680d8e200444083e96b000058802e081ffcf0000b4800e096e9ad000020804c0d6e4800807bfa18000a084064f000054804208bbd3b000030801e08118fd000264803025fb24002a0423c0001808024850ac590802a0850fbf0001a480b6a4d7f0003c0800ed10054688006055664004208ca680036080040720e3ac8034080002908002a512663d0018080016f00ca2c809c2ea3c400540800599080062f0028bd005a01e750001a0800ceb003034807c6df62c005a08009050160b0809e56211400d2080fe63001e7081b6081e5cb00008c802208011c50051c0804e027504000c05d1d40030d61bec00601800011712b9c809683e5c003740801d35000d58800608044db01876480a2080003b0800805056e2902920800f070016a4809802e25c0016,
  0x2a6d4003c696b6c00a20a91a9f0000088012992834047808003e500906c84020822a530013b0806c088aa49000048802408001a300c57080b008382ff000050801205231c000c3180bc0022072f90000e56effc00460bdaf80068023c4800106221e800500805d17026a58803408004c70078f080082546c0000c080241901736880760810a6f00036c8048080da7b000ce4800e090370006008001f7080020b00f41100782eb9e000fc08088eb004b68803c0802add0045d0813c0801675000b58809208064f70005448190896a24019a0802bbd0c9e80844808003d701ce3080020800aa904132480282166e4004407ce3400360800bc3001768800455d2e0003e0803d75004a2480220343e0004408000c1016fb8801c080041b00aaa08036084ec6d0001ec800608c9f0b000078802a243864008c080acbd004fe480481808a400c40800139013f74800e035d28004c,
  0x1b9a10006c0801f0d001478803408003e508004cd005e51001208000c5018024806c04f224002008000df5344f4804008dea9f000024800e8fd54800180342f8004608019450af6748006080f8470005d080240b61180096053d3c0012080348101f8a88074082fdc10000b0805aa83a3c0048025454003a0a7628002c0800e4b005d8080160800329011b14800808035990084d4803a0357f0005a6abb34013a08019cf0065c880ea0568cc02da03bee003981f9c90001e080312700055c802e08a31570000d88024080009d08001010348f10032080094d56485c80221fbf780012cbf0c40062080dab300028080d60b484c007e06529800bc1968e000066b8f84000626dbf8000a1633d4005002114c00040813ddd000ffc800808e70c002e08fb1d900006080607697a000080818c7f00223080160800a9707baa48030080ed8b0040d48080,
  0xd3fd400c80d8a6401c20395c000700801cb7040920805408ccb8000e81bac4000c08014d5354f94809a02e6b0008a080032b06894c80e408005cf005f64800e081721b0001a8804e08007510247f480de080041b00c380815408001e70fbe98819a0822733000a0480ee206538004e3f7dac002605dfa0000408007c91cb018802608056ad00076c81663e70c000a4088f52d000038802e080035b01ee6480540805b490004a4826008012410015048054283bdc000409ad04009c080047f08393480b0084ae4001c02f574004a08009050111e0801c08077590016f880200a98e8001c080013705d39080023e32fc004207a7f8000c0259900004080d4930010f88032080017b08002b305067500220805d6d000c608096083bb9f00005480060800059131568800808000d3024148800601e9a4000c0781cc00d00806f85000354805007192c065a082aa270001c080a8,
  0x8007130d300c805e054b10002408018f5026b08805c080082900c2b080580d8a2000a40805e0d0003b8827c080051b0800611003921011408e3e8026a13fbac01c20804c93029d20815c8ba2180022242364003c99221400060806409005460800801b5f0005a048d9400041d8a04003e08000b508000e3038a5900580800a8b00163880421c179c0024081136b000204804208df4c5000078803002f0e800900800035575958801e0814aad001b8480c602cf10001808012b521f960801a01fd240282188fd80010b8ab98008408000a70294008062087131b0000d480287444440042143e68002c94a3f0003c4f46a8000408c0d0003c35d34800380431d800100800b7b006bb8801208006830407c4801208001751101c0800221649c000608151750036d0806408062a501e1c880500371f800a659b5cc002c08011630a90048028,
  0x80013d020fc48002080011900dcf0803008001a50800259036251002e080fc370025a480922adcd00016080337901c7f4810e032e6800260805dd70008fc8054083b4b90000ec8004092a6c0072189108006c08061130002d080020d8fac00765cb7a0003208010c93a267c801e302f00001c06f9d800b69428fc004036c924003c080007f2c24f480960801999005bf88054080229d000c908066080032b00506480b40802969042144867208008f9018df8802a08011d70031d48024080015115ff24801a080dabd0009c8808808001f300fac8800c08056f301a2808002080af4f0048048036080011501a650800a08ee3c007408b4763000094803c034004003cc0cc1400180801df500763c800608052130047d8801c0805f3b000750804e688ecc0002086604d000110802a2666fc00400800cb3007c14800208065e3000b18805a10052c000c08000e5080017f01513d002a1b3808006008000490a25a880c6,
  0x80236b07e0d08016021da4001808004e100dadc8036023ec8002c080071300a090806c7330e80004087122700015080180803775000420800e0c78d4000a0823f0b0001b0800866f760003c1363e8034601bc5402ca0807beb0046088182080415900668c80223a99800060080003d127a4080180d6350006608000c50411248062a4db00000632db0c0036022148008a0855e7300006480c003ba4400c60806f8f005ac8801c08040df00c39080020808db5009d1c802808018df02af6c80200805fa10003148010080a1ed001d048014092cbc008e0811cbd0016f8803e080b0cf000fec801c0800a93001824800c080183b02de34804e08004ff0aacd080e00d8af0032408025bd0028588240073e0801d40cef60001c08000290a4cb880a203f414000c0801253033b64802408004450b01e48030192534002412c2f40012054bb8003c08094450001808006,
  0xc735000142de3d8007e06478c000a080013d010cf880bc080c7f9002c0080ca08001a308002d706542500e01962ec019c0833a8d000474804a0807cf700a12080a608012d104c374821e080202702b4c883787de448000a08028db0044ac803608191710026b8807e0801c4b01b2c480841f42d4003e060de8001008002cf08005e7008689002619decc0042080c0050008c8806002a8c800343350d0001208fd21f00003c80301a93dc001e22a6d000f008006a3112e30801e080061100ed9c800e0771b8000c080083300a9c0800a080010f0b8ecc804e09edf00032050f9c00fc081127f0006648166753df802f028320801845e0f80001e075dbc008c0800d8b025d2c801c08055510004ec80020800bc3027df080341bf7c800b480c160000808ed90023806b3a0015808056230020f08042080102b1bcca4803a08013191249f880020f59240012,
  0x461ae000280803059001b3080080800119080046302308100be441bc400200da674001c0833fbb00006c81ce03c2d0003208030850229348034080033b00473480120801c81112b0081d0080039702092082e0a5a6e00066097224006e0812839000538805206eb8c000e5dc1e80054602710014801c2000012080023906882c80320a87141000008801e100007f04238c802e31dfa00038080421f007210815405ce68010eb087f4002a023c8800020959e2300002c805e0801b41008ad88186080774101413c83540893f4100003c81980801feb0399b48072561330000c0800107046d58801a01d0740012114fa0009c080283f00da688018049838003c0802221000b8080fa080059505e3a4804a100001fbfa08881009f7908000e0801e0b15bb6480120800083074f68802adadd6c006401a214000c028bfc0026080220f005bd880483a5988007c,
  0x98efc00160805123007bc08012080059f264ccc805a080010f05a82880ce08116030024ec827c15d81c011a0800107010120807e0ad26c00700802c59010af48014d263ec002a03d228002e7b8724002402238c00960865a0700004880360800e5707710c80720dd358006c085f42f0000f08044040e6801500c80f802206b380800e003de58002a06957400760800097080031d043999000c0800c5f0ed5708060089670003c0800bb700214880260a07cc006008078790019f480cc0806b41002d74820e0800e27003fa880a808005ab01bee8812c218f700020b7af10004e7aeef4003a080008b89d5a0805c189d880046068a6c0014081dabb00181480ac86891400680802b4b000844832a0800a3d01947880700800ddb143d1880140b3ab000660802b55000d54803c08032d107f82c803c1e73540034080023b070c5c803608000a301f6e08200,
  0x8037f700544480280803bb70092ac80660800779106ff8800c080080f004d40806212cc9400040801391139404805a08113810018c080304a1a2000060801e131569b4802a08008510115808018dd93d0001a0811905000424809625139000c00c683001de08001b708003b3012d2d009e15bf980330137eb8005eb366940060080166f001ddc81e808015970353fc80060800199ca3fc0800c08001d3c1b178803ad57584001a0805567001300801008000e30578a0808a1d4c6c000c080c9370001a4801811af0c00301f7b2c001e123d08008a08153af0024cc80500800d55003f5c814411680c020208010510a48688158080a1c30031b8803a0fc4a40044030f44002804ff44003601c8c0003c95fa1800780e0b38023c60fe6000640800161080033d0169c9024205fd7400580410dc0036048bb8001a20605c002a7e2a100042,
  0x8064c70007f881d0082e17700009880c401f4a0003e080f11b0040cc80340813b3d00168c804e0803bc3002220809c0807669000d68802c080017506e210801e044d74004252bfd0004876304000a80e4eb0017248ac8c0002081437d0003988012081ab9d0001e4800a1b957000060736440044081da4d000574807808037f100043c814208005a79e647884640802c410b6e00815a08002e70ea6e48006afcbc0001208069e3011664804a515198002e08005d102ed1c8014080501b000fc48006082b8800580808717014748801e029c1c00380805cbf00497c805e080058106b220803007a580006c243138003208057d300126480402d18fc004e1ea1b800d40800269052e8080a60803ff10072b48020080062b07d8348018080735b000734815002cf9c06600b78fc00160800f7f0022c8803008023f300c76880c808211bd0001588096080d1030062b480b20267780062,
  0x80016f08002410367c10030086cebd0000a0802a0809ebf00041c82564faa600120080015d015d2082b4080274d03b1288028080147100985880b4080004368a600808001d30002da2362a401380802287000ce4800808003cb005cec80180805c7702ab44801e01e2e0006a1306a40024bdbe5c00080973fc0012143b10001c103a28006e3fbc3c005212bda8005c389720000c01d758005a13b124004e851788001e9c9b7401f0c9063c02340c22d402be071ec80036ae501c000208a57c3000028806c09ec900022080d195005124805c080350900262c80600800709c939ac806454e214004808000f1080030505f3650032080af09000c98804e5a13c4000c08004cd1189e48024025aec00240821e2d00077c804e439648004c094e0001100801a9307382080b8022ad002c41c63c80050080280300b18881c0,
  0x54ef1c0036080754d009138801a08006cd010204801e08001750930e8801855fc4800062c14cc00420800665003c2880040801ec5004cb080540be128003e06e474003a6aba38002c0803ba70040c080060da3d4001608006d9003e588048085de80012311a3c005c08005cf055cc480120805e49000de8806408024df0069f0803609478f900000c803808017d506322c805408000e30da71c801c03fef4007a080036d028e80805a08135a9000164812a08114c50000d882d00ae528004e1933a40030124f2c000c080161b00a8fc805a9eba100086101a04004c09090c0036668700002c481ca800460802db5000e6482ca1286e800b0085117300003880d80803653084a48802208087cb0011dc8006080206506730880140801247002500802e080004f293d6c8018185acc0006080151702faa88008080716900530880a001f848000295d184002a,
  0x80118d12b69880040a00b00066601314001e01ace800de08008f50033b480260a2f80002201fefc0030083cb830003cc80da080135d027a88800c0291b0001c1fc2780002dcf5440030080011508005cb01f1450028080010d4d270480260801b9d004e38810808000d305102883a8741458000a06720c0006064bd800780903ddb00001880083fab28058c0800161016140800626a2f4002451c894001a05723800400800eb9000f48805a02532c00140839d5d000044804e0800a815e61c08012081cf8500008c805a080496d0123b880222a0144004e080011b59f238800c08f6d0001e01e6e400440803f670017a4800a0c3af8007a02bc9c002e080007f080017525a5090044058240000408001910800a13009a69001e146f9400320807a0f00f03880104599d8005a08085a5000fcc8252020820004408008ad018c68874e06d6140054,
  0xa4e58400a8295b0c011c33685400c622a5d8017a028b94000a0469e00038b37bb00004308178005021995802220f9df403a2080220300c6408006081264100015480940d8924004874c3f400780800d870e7d74801e0805ea5000a508018081d8bb000f60802c080521900d1c8802808003a9030dc8804a08025f7003ca4801e08001a55c5088804604fb54003008006110636b480120800df30061c8800c087f0000ae080014b22ffa480300800c9501c56c80b00800b0309db448172081ae51000900801e080009d06db9c80062277a800b007b4580016080b3e1007ac48032080a373000508803a08018430b0874800808443b7000094805e0914d0300001880265101e4010c82418401dc0800683072a6c818a081acb7001fc8803246e94c001003831c00540824bfb000174800c08019ab00ac448050957d9c003c08084e3001784800c22e1340426,
  0x808ba300202c800a0800b29004680802a2be2c400964d5800005c08047830021288024125500002208227a50005c4804218b6580032080980b000524804603f34800d441852001a22baae402c609fe9000220822e8500017480ec08001b100c1b4805e0822ccf0003a88020179fc8002e080028d007cec81560802047000ed0800801ebe000cad1900400da0801159234998818a080030508003d700f63d00380349040016c1d7a8000c0800b9b297db080320803bc303f53c801807e73c00360918d0000608005cf43fa3c809010f36c001c08001b13be0d480200b815c00c4080085901bb4c810a0b2cd0043213c274009c11c21c002208002d727e5b080de025ecc009008001fd0109ec8078099564002603fc580006107b1c00040800e3b12e52c804261914000183b83b0001e590d2400560827ebd0002388016,
  0x34ea800248709c000180800af30ae570804e0b636400260801e3d163c2880a2080a0df00b75c801c0800f2901bd5c80020f0de800040801327010020803808006475072b0810e080006708000c53d44ed002a0605c0000a25752c003c02d2dc00b40806a070008c4809e08017f5215a7081a40800107018128839658cf1c0216080018d01e11080a607e3e400180921ab9000024804e03fc7800260c6b34f0000048004045e9400060800b11005148805a08066e30009fc802a1241700072080191b0021cc804a0c8e780046080263b0072cc800608020ef00c72080080801f0d01ba10806c08438f10001188018176108004c08065a501ae5080200801fe106a2108046081034f000f2485a8318f4400120800517002f90805e4eacd4008001a3740064728a6c003208021a1002c38800408001252d6780809c0800907010ab8801208059bd0003e4808c0262cc000614fe000036,
  0xcbd90002c0728d8002e050c94004e080001d08000c7081f0100500513a0001e737aac000608016bd004058804278ef2400280801ab1001644801e045858004a0c469c003a3348000006094194057008018d9035a84804407ea6c00b439c01c008208005274f67a0802a035dcc00020803db5037ad88006d0de540084cb816c000a6acb6000360999bef00000c8092080006d080007f0c1251005a0813bb300067c801e08003470ebbe0801e08008cb0996ec801c080463900063c802a08001f70ecdd880ae0800679025aac80f6081b973000690829610000254b86ccc00ab39cd0001e080075500a05c80200802467003a04803c2effb4007e04966000f07c970000be0922d40098a067440232080d0bd00099081b805dc8000f008001c9115fa08058081ffab0005d0800c08041b702b4e8804a08075d9010c6c800405a9cc0032082b9370001e88028,
  0x82245d0001dc804c021e04000802391403b8058fbc00380801d9f001acc818a08325c1000300837a08108cd000b148030080293f0271e48016080e893000d80808c307a380042080031d074a048046080016f075738806e08e9cc00160800dbd01e510801e0803c6b00f66c801e383fb8000204630400a6c7f3f80044080440b02ae008006d7e594000a080fc41000ea080240800067118cf880d20800337260d54806207d45000822e24d40090542c04028208001eb0800709008089004a214c64003c10405c00480805e2b01af54802a2c76b804fe0afce4017408034d30242cc8046b91fd800060814a950001748024080048100d68c80240800a6f0029f48002080856f007078800c08234f50000b0800a098a3c00060800407093f30805a080cc8b000dd4800208079b1001df88028037f08006e22ccf400e4080060d0154b4819c08002a1062bbc8012080059f0035e8803c,
  0x992c1c00da05bdf8009608004693296a4801e08004c7007900807c5df648001a080028d0918ec81ce0e5c18000408002a50122d0807e0f59c4002a0a4ca0012008008ad02e860800c3169c803ae08001fd0690fc831e08143fb0001508066080013d57dc14801a522f10003601e5bc000a08000a716f290802c0800067b2871880480a60b8005a0800907005d34803c39b5fc000a3a09f8002008002a500bdb880a20802db50042448076081f9b50000d88030080003d080076103b9e9000808438070003288018080043f0c9e68801c021c00000e1341ac009008030790264048118034e9c008619a008044a0372bc0016028e78001e080010d080026503d85500f20800fe94a4478800640af24006c34d4bc0066394d38008e0e385c003088e12c001e080236305b2c0802c08002bd14fe78803008010854c81d880160800f4307f01480d8810e340008,
  0x2a2f9000302237b0002a089fd4005a5e73780048080008908001911c803900060803c1700058c8022b1b1780054020f40001808034bb000d5080f20803d7301ab3482ee08295010000b0847a2951bc000401fac400440812f2b00169c800a02da68001407cc10001ca85d18006e0806f79000e9c801625dfd0001202be6c005c02677c001c28844400f008229970000b4801408170ff00080c8096080277f065608802223169c000808000b307882c808e08088910088c8804a2bf63c004c08003a938943c82d608001a505424080e408005ad010db880ec0800ed100ffe08406afbabc00121a5ad0000808b8e530000a0802a0804d51000854803a08040b100e628803208000e501b7248036034d980012080597500028c80606b1fec002e295458000e9678f4000a080181d042288800e08000e30800199011075000608fe9f3000010801608106390001a480b4,
  0x3920cc001e0821bff0000708012082c9400fa080138b11758880a406c0d0001c0800265190cc8802a0801ead0b62d480300806e030003cc80240800095080015b0e79e5000c01bb340002080025705e660806012382005dc0828a1d000058805408005e701000080a8080c1490005f0804e080062b3c235c805a080a5e3000fe0800c08060530002a8800a01ee4c003023a75c002408021fb0012cc8122027c98007c0801d7b002610800c02d7f8004401d090002e0804c73017d9c803c083343f0002ac803619bc900018775bc0001a0806c8f00511c80ba3d695800600800d0139a0a8812408069c1001ad081fe083091100084c83261019c8000a080023b00b6348038080127300f0ec804201ff40004008016a9008f40803c080002f080003b0e0ce9009002fc28010a1494a4007c0a7ebc00720800119026208803e08008270e666c80780800fb503829c800a0fd6f8000e08001cd7aca7c8036,
  0x40d8800e4080121d12e7908008080062f017b60801e7bd7fc00360ef6980022341b5c00062bc4b800500800281592228805a1423fc0012080402b000c1080be0806ca1002b2c81e6043d5801f4080016f043fc0800c08019930021e8801c0805437033ed08068090ecc50000208190080004f137100809c08022b7002928816a511e7c001e0896bc3000028808a08243370001348042080305900c4a0801c215c58002a0800c5f00f0fc80c802e8f4002e0534a800de1ef594006c0a4f4c003c08000430438b4805c26cb6c0012082761d0008c080120800e09000ff4806005e9f40196080526102a030800c03364802ba03d2d4041e08003ad36f738804e09e10c100000c804856ec8c0014bdb944006a080062b11364080200800ad985ec80807801c1900034056f88001a175f84002238a4b0008c0330880006093351300001480c0,
  0x800dc700c11c809c0817a4f0000dc803401f1c4005035d154003a3d849800360800493009fe481fe37d97000b408434c30000a88012081ab4f000114803e0801e4f0cf548801c0ae75000500805db900079080be1dd66c009208046030035308028080055d08007db003b4103b00800607032720813c9ca5d8000e04dce400940800067070404809e080ed6b0002788016063984001e08000c701ba80800c99a758000845e18800408bcd58005608002b317014c802a08000fb08001151436190042080028100b43482320e7810000808020a10183208004080dbcd000108803208d47c0034d5f83400740801e6d00404c809427a794012e0801297004420800a0802a730b7c3c8050744c9400b4c6a354019e080e8a5001198818a30a374006608001df1966088008080122b008b18807e080044f009bec80fa3e7a9800f80805047006f988064080249b00e070803c0801dd701bc7880c0,
  0x805b9700f51c81400801b6b00604480c6082635f000070801008002a508008e90063f1000c080002546615880540f94b000260942eeb00002c801c0801369035cdc801e16a850004a66f3d400120804627000c38801608013bb05295c800608001fd631e60800817b2d0000401ac28000808002691149c880122e41dc00ac082a0250003fc80201652b4002a0803c350050188018086c4ed000098806a2a4b24006c72a7ac01740800a9361235483f23b51c0000408455930000d8808c0803c970130a080162d07bc005c01eebc006608023530013f08042080490302425c811a080af5d0006588012081f84900026c807c080f70900045c800e2e3a00010e08009712190a480cc08002953897ec8052080271900181880380383d8008e160c14007412b29c002808056f3008ea4800e09fa18006c0808951003bb0801c103878003e064bf40040048cb400b40801343022c5c8014,
  0x8001156d0998800e08036310006ac801c0800f254b6d2c803001e294007a09028a7000020801c75faf8006c0800bdd0061b08020080003d08003f1145af10004081b2710002e8810a0806a7b0008d48076272fe8000e230d9400640856a91000054809e7f8f280054080fd6f001b40801e3b255c0036047eb8002a10a11c004ed61f98000652aa2c00b41da3ec0096cf6fb80024080047f35d040800408000c5080028d0d88b904f4080184d001e1082ee080092b0122a4802403ba94007c080f635001074801e081ecf70001c8806208b96e3000014800c080080f006ed48042085da45000038800a156ccc003c08b2627000054803e08000ef03a250800a0801fbb07f5e4800c080eeab0006e48030080045d89bc148050cf9fa400cc4e25cc0090080d973000c5c8010080026b08004250072fd00420802735002e68804808252a70001f8806e109cc40232034f38028a0800481046bdc82ec08001190a9a7c8048,
  0x80bc83000444806007e53400ba41b9680342253b84004a08000b50347208066080710500248c804ebd06e80024080566b0210d080602cc1500028080043f45f5a080120813a17003b1c803c08002a53ee044801ecaf608023c08024a101e470802401f0b80048989458007e08080ab0003448006d2fe500004b48ec8005c06937000120466ac002a082d059000118801208001f3129acc802208038d5045db08020027bb0000a52a31c005a080269f039798801e0800dcd00153c8024081806700146480623427c000ba0803bd100214c80940803c7100293481821efca000b8055a700156080016f05c21480564a0308042608035a100070c801693426000320241640090ba13240028080035f0065c48078a73e2c012c08000e330dd04802c736c24004e09fbf0000c0801aa7004cd88012411f7c003a2a79e0000c,
  0x800eef005294816c080a83b004b24836008065ff000324805a080279b069900802c08012bf084098805a01c99c002e0ef3e8003808007c318a64880101eef88000c0800ae50a1af080c015003003ce0b6f14005a08002e31c92e080220811087000174800808006ad00e68c800a08001b7018ee8807a0f1d44001e0849db1000248801c08001c90676b08048080050b0360c08024067668001a02a2b400045c343c000c9e226c00020800d1318b12080a241ce3c00425c9518001609e2d400ce0f1190004208926a700002c80420800277192b988292080413500132c801e080662900028881820dad94013c7e4e9c005a354cd803b6080083300355c807802e16c002a080107b000db88028080003b080011504c189001a0803775002c14801e4311b8000c08009e30ba590800a0bb92c002c08045af00aa2c8010069ec400620800a6f08abe0804c64a0b8004e,
  0x80b54b009760838408017410033f88394080008b044b508030021db0003c080206901e97880420815a550002ac807443f004000608119ad0024e08054080ebed0003888030500288000c08001b10ca780800a13182c000e382c9000720379fc0046080014b00d9e080380800cf1089750802e080cdf1000d1480562cd418003012c65800700800bfb0018d881800831f2b000048816408003ad1bdd20810e0828d8f00008c851c01a044003c4a8ec4005e0807721012af880060804f6700195c80360802cb700b820801e0808cb10009b48048901b6c003008065b90033fc8062375370004608849290000b480b60800b290029488034cd4550002606cae400283fe42400060800f17007758802c0503f0002402d96800542198200010049800002a1af9640084080096b0f31148038511e94009a25b90000380b8b100088110e80001a,
  0x81519800180ae23f5000008801014d6a8001808202ff0000d8802aaa9e14008c080277f00232c800a0e0fe800242a31e00030270b40001a080352d06001c8042104618008e035d240024080ba610004d48002080003508000ef06cb61010c0801e95002e9880180de25800960824c790002ac807a0812c1d0032a880a60800a937238dc803c083212900012c8026080001d0a6588814e03501c03d40805f9500176c8052b507400024081173b000ca8826a024ffc001a08012790053308096058e3400220800067080008b0bac01000e024f14006a186630005a08467db0002c480ba080165504b8888026080812f0005ec800c080c9530041748054034c1c0006092ce21000010800a080d88f00147c8038d4bd54005808002dd05793c81140803577004be4800e0e3f18000a37326c000e080120d13e088807e08095ad00037c80345be6cc00089428cc000c0800101011fe4813e,
  0x803d7b00090c800e0803805008078803408004eba34d00808408002690282488044082523b000550804e08141d9001ba4802408019b1000d9c809a2710f800563a0514004c0800c07033cfc804a043d800060080384106f04080d008015f713a16084640801139004ca882b0080501d002c8880020cbcdbb000004800c0333dc001c08000c74679c48032080035b008240802808001fd00add08008023960001e082d72d0000dc805a08423b900005080220cdd94002c0801607001b5c80460803b4501261880180800ce50347b88008021098001e0263cc000408652c008a0802a8b097830801406087800069b0bb4007203b368000a08013c3004cec809e24fec8003a080268f007a7c803608000970e10d8802a14f52c005008077ef0024ec80d22aa5b0030c13a488045008005a7152578802206bb14014a0800449083ac080300823e210005a08026080227f0011ec8034080009708001af01b06d0062,
  0x8035d5024be08018082ab450000d080460931d79000024808a080083f664ef08048080006508005db055981001e21cd2c0006658ae8004a0f55cc004c0232ec00840803c5301f0a4804e08003a940fd28803618e5ec001e08cac0003008027c1022ce0801402b958000a08008a503cce4801e083c2fb000258800c08000610ff33080265f26fc0058773c7c00ec063cec013c080010707667480c8084653100033481980d0fc400040806b2d01f56c80480a4382300000c80422a0dc800020ab9bc000c7e9434001c0f18fc00660260b80060080015147b878844c1c74b00012084b0b500016c802a08013d9011b48800405e7d0007e081f1ff0003fc805a056400007a08245ff0001b4822cc864fc01d002fbf400f0745ebc00282b809c00265aaa7800960802485111034805e252750001205748c007e08003d1049830c006,
  0x80118d04b8708168324f6001bc082c38007e0821b570000b4802008198e90006d480be0800ce307b21082240866bbf0000288070418d58001e6fb9c4005c08000df0ee7cc809a08010fd00f360800e0440a400480808233005764801c9becbc00500812095000494800a08018e5036a98801a0a2f34001e080704f009f9880900a45780048046c28007208000e9013c348064042f0c0078040b0c0180080645d00132c821808378c013c042ffc0060080221b036d4482de080063d02a8a881de0e2ca4001a09fb08004c24df200038080199923753080300293900018080a673000c2080e4080303700084880460801ec7044afc803267ef58005ec3d19400120f6be80014082b541000220800a08928c004808004bd0071dc80140800b93014ef4805e4184e8002c080218500218080300800f590235a0846e08567d100004c83c065c5540072,
  0x801af3008264805e020610003008001190279908002080107901cde48006080059908df40803412fe8800800801949001ec88022081bacd00014480cc093ebf300000c8048081169f00012c804e08000c193c630801e0800aed00f06c8020083bb9d000154805a9bd020000408e81d1000018804e080017b08002570130a5002008006ad3aed1c802e0346200078088056d0000f0815ea9036c009a0810a83001800801a05574400a250bbc80124146c40049abc30fc001c08008054eb664806c08017f3001b3c801e027cc000cc081072900139880260800611227b948018047584001e719ff000f6080a4cb00058c80a2052c40000a2a28ec00240821bad0009548018080509300180c802001b5b40012081c513001d508070080157f02e8308096080490d0013a480060817c95001f68801808000d302bc08805608d3a2100008c8198cc5f2c000a0981a8008602237c0066021c400268,
  0x9abe0800120bfdc4002a08024f701a4d0800a3c3bac00240801a3f017364800e080035500506880120800cfb72c4dc801205d130000c08002e713fa38803408000e308001af01929100444f36e8008408036ad0034c08094080089b049818815e0802795000d0c84680800b5d57297484200801583003d3c80042d2ebc002a0801e250013b0800253db84000a0800cf7008808806008003055a15a88002d55da4000c08006d3018b0c801e70fb40001c12c528002003d3a800283f391800560800d790030c4802e08000df080019115345100060772a40020080136d075f8c8042035ba0002e0808ec7000bdc8050080118d019f24802808169b1000c9c80123168900014ac2b380078024458004c0866181000180803c0800c6147daf88006086552500002480a8d11354008a0800025080015b2242c9023c058c6003a208068ed0016fc8304080193100519c8014080671901535c80360800683003dc0802a,
  0x81f0e70001b880840cdb1000060801d71005174804011a90c0038082202100025480100819f7f0002c48024030174008a08004275f4228800e080157d0383148082035a78000c0800259db35408074db24c8000a0802b3304d36480de080016118fca883780806fe90026e8805a04ca7c005a08005930800611006bd100983800002c0a060c04608180a30000fc80260411b800a8081a3050017a8801e080cd570012148036092ed4f00001082b80801039103f4080ba08001eb23791c807205bc5800060551bc00220801d35002ce8801808011ab0035b8806e17e0cc00c608002d70723808028081afdd0000f0805408c7ab100004880262e92dc000aa8db180002882e3c006a30dd1001f808e3e2d00006082840800bf521c3f8805e0803611000d4482d608006d90ac050801a4e908c001c03b09401b668a85800de46af1c006c080009d0dac648018080020901478480080855d3f00016c801e,
  0x80010f26b3d4804a080fbb70054708274081b8a70006188080081612100065880060804bbf01b55c802e0800119591d208014080c9110004d88052c85b84001e080067f012f78800827c1a80004080002906fe4080140881c8500008880821c7e5c0528080038f021dbc80120800a1309096080267108cc00d20800dff58bd30802a082c9fb000214800621049000220515dc004e3e4270000e0808a4900203c805a09570c700002080120db3dc0010080675100d53c80d208004c1019d888336080015d00e7548002080a23100a35880b408034e1006f2080340800ae7184128808c0800745061420809c0801b73039d28803c080b947008a7082d40800565008ce8800e11fac4009c0803daf000754809a080003d381c0080b4080084101ccf8811c0831a1d000920801608014b700165c800808001b1013e8c80100800b3f3db7448018080327707824c800c0800d550313d480440261940030c0c6140052080e1ad000270824e0f73f4004e,
  0x8036e3028640809408000b313e7388042614ed400ec0801e3d09419c812c027fec004e0809e510003b880700800049080022d04378900ae0840a5900011480d808006ad02178c83fe0801ef70339e08052025d4c001e080071f00420080240834aab00007880180803e0904e7f88024218f400002085d14500004480c61b5e9001444a7578006a0800a57029694800808006d32601f4801013017c001220c400003c115a28001e0f6d2c00c00803bb7002f0481162d1820006c082a7910004d880780800595004da8801c1c4fa0001a388294003004e31c008e084c8f500003080740dd3d8001c79d7f000021ac14c0004080008901de2c80420800a75196a4080300805f470188a08248080467b00d7b080ee08011a100c33c828808005cb04f5cc80d208005bf4962c080021075fc0030080683b0009dc80b40c48bc000408002dd0d63ec803e08003f5081ef0803059c23000a6,
  0x8000833cfaf0800a08059e9002724804a07ab18000603a4e4000c08008bd0045f480ac0800449447c0c803608009230c6f6080020800647034abc805208007cf0104b8800cd8ada00008031b70000a07c224002a080079f94dd1882220894cc0002080f60b000a60807826a950001038aed0001a04852c001208000a3080018515c899000a41cc3400264ce5780022b3bc5c009208a337b000050800a080010707d9c4807a08001eb39be88806c08001c94cdab080dc02dd98017408001f70c1290811003ad3002bc080078b0258a880f6080187d08f91c80140848b690003ac80180615040180085b1ed00005c801e08001517d39688004131a300030c940500078090d80001825b9f00032080006d054bec81a4121904002228bf600018080364f00cc9080200e5cd0004608020e70118ec803604aec80002080f2bd00015480302189e4002a,
  0x8133e7000a44825a17efd0002218d9ec00d208147d1000ee8801a7674c4001e2217f80118080817f0008e8806c081e425000210804a4cb17c002a055ce8003603863c00360479b00358074520003e08007cd00616c8028081e61100128480320697d000820804cf30008ac804408007570231dc801e08006490e90f8803408004fd04614080204ad500008e019ecc008a08000c10157b080980801fe7020c20800a08073810031a4805a08002830243a880363d0ee4012841933c004e0829f2f0000808042083bd1f00005c80ac080ed2f000d5c8096271fc801560800269010a94800208004eb5da118801e4bf38c000a086263900019880686e1898001e08015f7001d0c8016a80fc0006205896400ae0810b550005e0801c08338801ac0803aeb0034108438080392f0013a08054080490d045338803408000c70b3c708012080226700930c803c113b5c0062,
  0x8007610086b480b2a82c28001208028610069b480440817fdd00025c800613207000100f9e700054080061f006b8880081b1a0800b406b0b00010063930000cd97bc8004e1a1414002008009070035d4800a080503f0055c8805a61f65c0018c7a514000608000954af538807814ee48008c080003b13709080340295c80030cc562800180407580032266a5c005e0801541001638805c1dca4000222fe7c402100800527259c8c814a1e40f8018e080843b00dbec8262080162503022880540804bb300bdc080620800b8900f584804283dff800960802f29002c0c804c5749740102080084100543080620298c4001e04ef70000c087a6a1000128802a080684d0026148024020a1c008a892378000a01b48c00140800aa90125bc8018080abb9009974801c080017b00da34802c080be09000ee4813091377c00b4,
  0x8005a717a21480540f38ec001208009250b1ac0801e02075c001c0831a770000b4803608021c101c32080183f555000060800bf50e80d4807e0800d01159ca880180806e1700f3d8801a0801d9506960480660a6c03500000880462164bc008441e32c007203a0800024080055127424880380412a800787b59a800120c1d44007809ebf4009c01e70c002e08001cf0744f081e208e5b1100003481c00800b3f002ae48192080062f0062588210080064741f5c8812608007559d463480560804d810009b08052032db4001e088cb0001a0803f5900ecb48060080029503d2948004385ecc00e008090c1002ca4800a50b800002008001070419c0807e02600c007208006a3002aa08024080033d004fd88058080071f0bf44880723cfc24004e080006508000bf44e4b900622c8e64006462f934002c0fc82c001c08003370085d480bc080103f0055848330247d9c0474,
  0x80a1ed006b5880661a5e9c001a1d0878006001b098001208002bd008344803c0715f400280802b9700075c80800800fa10050b4801214b1c80054cfa2e0001208004e100f58c80183ceb6c000a0800853008058803202868400420801b6500203080480433400060a83980033408f79b500001881dc02876000dc080035b006d9880120800dfd002f7c801a42a2d0006a08001cd04944c8158101974000c0801b470a4b3c8054081a45900049480460804327000d80802c486788000c0264d00004da58d80024080665b001a40813808013af00efd0805a0801d7b00081c801e080fe9b0007208062080296502c5c4801e08006176a6b208034080371b00f28880a808069d3020aa8809608001856df59c80305c0de40002d361480084067c30009611386c01180f3fe40686080035908008db0050090012b01044000a080042703bb50802a231b4c0008,
  0x800265098454805008005ad01246c8016873a500008080008908000a3195a010012051d640040082d6b50000cc80329626780276080961f005324813e8f4a30008a080629f00bdac809008003cb036914819206d3e800360802c87022dfc81aa12a238000a0801ff300bbd4800e02114800403662e800080802e9d000578801c01ed80000c10d9e8003e6bbae40046080016f115020800c01d4a8004e0e6a0c004204192800de080359b004e8480fc080048100cccc815c08013bb001194848001ddfc0008084aea500008c801227e888008e08aeebd00003c805ca92c04000a080018d6d84208008084c96300005080460808c17004c2c8062ce9cc0002a0352b4005a08012d1002be8802a03454c0012080007f9905c080040486a8003201f74400d25749d000c60decdc003c080e7fb006d6480dc080169f007fa481b025fe6c007e,
  0x8372c5000324837a080cdf1005698848a5e593c00140805455005464800a04e5580030022668008c44a950008e0805fe301da3c80060801af3003408805c080d085004610804c01bf180002b694dc00460800b5d0037c8800218fa54006480004c002a08016d30012a8801401b7c0005a3cbd340012095618000a085e24000c0bdb7c00562f25b0004e0adaf4005e08006f7008f28802608002dd00e09c803608000950f1f008004b9365800141b25f000160f756c000208003e50d2f20802ab538ac00b2405be8019a08408b30001ac80ca39876005f40800557210c18803e08006f1015a5480820807577018c1880e008002ab00f788803c08309890000808018120590003c08004eb6911d8800610b34c00280626ac003001c4f4001a084de190000988028720b58002c0800257062ec0809408285d3000078801e,
  0x16afb800cc080280d0047d0801e087f52f0000cc80900800fd1127b848002d3aff0000a08000df08007d30106d5006c08000950800167062f4d012008004a307911c802a080152b0042308026233854009601db78000a6c5ebc010408001d308003290134fd001c08016d909195c804207dca00038085215d000190801e080394101d434803a283c80000c080078b01c45880ae10a2a4000e080c28f0026b0806a080bdcd00350480241e7d6400620800a391bc7f080880804c0d02400080da13ac5c00f0080295d01432c800c0f997c004c08009a910c85482480800779010cc485ce080004f07aa3080140819df90000c8801c25c710002a5b0af4002635099000340800e3b0227b880020800de504e4ac80100804a87004974800e3f63c80064038fa0000208872810000f480040a44b40018080065509954c80b016309c004294f3000130137a6000980800f6b331d5080220584040030,
  0x8002f9019100802408008f54ddd488012386b040010319a6400300806f0d01ba2c80262f04b8000c080098f005cf08010065250000eb6843c0052080064da37fd081160801df90340fc80c407c1ac025408005ad0234bc81c6cda0b801220849bc02ac2f017c00a208001014f4bb8802e01c23c000e0803bd7020ed0804608006d30300b480265f8768001606021c00187cef9c004205d078001e0803581045c9c80420805c4d0025f88020080015b03d5f8801c01e5a000120801acf0008c4801a0802b97000628806a08003f529c37c80140d4fe400fca177e402800e8df4003017ada400320f9bf0005227c74400020818d150000f8802208010250020648068d4aba403cc10dfa400541a6284009a0801271005ee080a808053ab001b30800c0800ed1004e18800c080191b0101a080248539c800140694100004,
  0x3d504000467cd4cc001e080139f054df8800c08100b1000360800808002cf08005f30091f1002a080a28900dc84800a08004273fbc5880fc021e10003808001cd00af00805206dbfc0012080001f08c2f880b408001af174d5080620804d6b00197c81a4789a0c04260408f8001e080c37f00529480ea080204d0b1398812c0afb100046080009706e07c8044080152901a72c801cc512dc00120800edb65d1e0802c08007db0c6c088034080022d4df8208062329354001c6662dc001808002690592ec805a08024df0c2a008024672d98002a0a319c500000c800c0800de5001df48012019f68001a08d411f000044804c09a459500000c80f61e69f0004a0814f4700034c81a2088e7e30000a8862037296800460801d690260ac80503f84640016116100007a082ffab000134801008068e1000924801e08125650004b080022447a400780803f79044614803c080d721004fcc80a0080062b063e948002,
  0x3dc90006c0802e8500e9c8802a080026504027480040802ce30a62b4802a0dfea800360627e4000e0800d69011900802408003fb0052888022029ebc0050066ff40066080013d0a0f78803011e3e80136469c44026621fe90004e08020e7003764802a0a7180008e67be94001a08005a70cf5308228627da0009c0804bbb0003088022080037303936c80300800e7d006c0c803208008cb029860807008018eb00e04080260802bf30006048168080015d00f80c80c04fc60c0058080010d5c81f48050093e26f00001480220cff9000241631b8004a0b375c008282a6700006080e2c100210c804e0800b2d2c8668800608007cd00312c806008004eb013a4c805a65c59800b608c609b00002c8372953a28023a1c97a40060086253f0001548022080f403002640805a082cab90004a4806c08008e901160480f20801a6b016910806002369000ac08034c9011dd880bc,
  0x8c00f1000054800c5a9fe4005a08007db018a08801e2c8be4001222c57800380c6c580042cdbc440076080050300ae1880143a04f0000c14ec78000408002a5012e10800608008714c859481a499ebbc03f809ce3c009a0811401002a488012051c9c009c18825c004a0800fd9021ed881c00a53480026080856f0112ac80102e815c0014021f4c002408007c901d7f4800c081e089000644801008006f7006d448038080565f000364801c4540ec0014081a0ff000124800c082e2d300005c80880805d790004ec802c0800089036ab4804201cde0008e08009430b063480062b3d58003c0800551cd8000803891c0f0006c0a1a55f000008820e143cc403600800dc900d11c8026087643b0000508012080460903e144803c0287d4005a08004250041c0802a08034e10163b482020800ceb015078818c08472b50004b080440800c31002a28807032a8e8002c,
  0x8000490800175103bf100a8199bc000902bdb2004d00806e7b001c0080ae46b44c00ca0803cb505109081ac0800419144a4881ba08008ad0032dc801e0477480032080036d05a26c803a080adf30005108002081cfb500008c80520804043003438801a080044901830480060800be1002138802408001a301b8008040081c1b7000d80801a0a5334001c02fa5400020800e6b002030800a0804a8902da14804a0803be30051c880c408004432b34a0806808137050001708004023b98007a027f74008428b79c0028083868d0000fc808002c36c000a080cbff001ba8805c096a67700001082c40801085009178829408bc4000cc031c4801f20805815000e4480c00cdbdc00100802ce9000564800c080009502d57c8006136e00002a02736c00120804d8d00c708801808006851ddee8802602ac4c0064268cd4000215ea4000660821149000bfc803a08004a9006f00800608014e7031fbc8018,
  0x7fcc400ac069534000808025070c1cdc80b80800029080013d17fb8d002c080391d06365c81380953c19000014800408018850c5bec8024080015101f6bc808c09b834000c267efc006a0801127002f10804808000c508000e90ed30100480813c250001508056084072f00019480520802c350196e080540800709585078801a01c2dc00a03b76e4002a09a7100014080448f006f08802e0651fc000e082ca530005b080300b72f0000a4f5d440020081cfe50000f48034080119b0877d480780800443005c6480d808002f5b6ea0487e8281fe40030080cbb90023e4801e0cfe780010066858000c0801b4f00a9b08014080025f0269a880040801a210b5c8080140800c6d0018c880120d9c7c001c1fe7bc00a4080a7b9000cec806a080078d33efa0802cbeaa08000a08094e70022a4800e273338002a0801a8700b46480480813ddd00365c80060800c951fccb880400800dbd06e7488050080472f000638801c,
  0x12d250000c034448005e080242903c684803e0d408000640800d3d12abd88032080155f00eb3c805a0827d390000a08078080035b00b95080a203892c00280279b400060800745005bb0805408016db0f51488008080075100dd68818a08027a7010ddc8050089d43f00002c802e08000593f32e8814c2eccd001ae1e4b24001e5d1ba80044d7c1700052081d14021c058b3c03080807969006d54804c07a7b40038082514b00026c80040bccc40012ac7df0003002319000441a70c8004208000fb06f524813608016eb06b1d88012080e653001134800827716c00400818ead0001ec800e0800517015da88024081caf900008080460801da702151c8024083415100038480085f3d8c002e080018dd3fbc0803613a25c000e0a24437000008800c0800713302b608028025230003c0800aed0041888008a87dd8006608025e101906c821077404c042c,
  0x8050ef01ae4480480803dc9005ba48008086e8150000948022100009d63456080a208011d1000f2480380807a4b0009c4807008029bf0caca4812c04e45c003e082551900072885bc08059f3007b008008080035f3a6ab0803a058bb4000c01d7cc00080825d6f0001c480642cd17400381c379c00d88a046c014a084feb3000398803c0835aaf0006e080a00800f6708c0a080181d4990001203e604001a13a318001e49fc6c00166bcd30000e04d4d400100c9edc000808058ff00e4f480d2136940005408001a500e6f880a004330800c6080276d001554808a0e8b18024e08004bd22f3dc80a00804e2b0394bc81da08002f9174168800608003c724522c807a08238330003e8803008007eb05049880520d9b8400900801835003b6480c20800a8136fc8082681bd4d00032045f44003c105b9c00460800409249c78801e08059f500bb8c803610aca00068,
  0x8004cd0066fc801a01df6000e401b7e800063a982c02fe080f4df0000f0802a080394100240c804803f4d4016ec4f95001bcd3a86801e608d05e900003c801e08000473f309080f205005c004208068d100d388802a08045c7000dac800a88824000962b28ac00906a814400082656b4004208012bf1a8fa0800607cb5c0076080098935614880060bb3bc0006080009d0aeed080540313c8002a02fea40032080227f0025d0801e080ef9f00134c804e080624b0002d881140805b01001910803c106a6802a6080129725977483cc5acc5c01b607ce8800160800595022f44803008012cd00108c803c0f7ca4004208003b3165960806608661e700003c805008001b125637c805408032590893fc80820800133059a78805a08008db03837c80240803ec50017ac8018b1a68c001e0800bb9008e2080620c73309000004800601e950002e0801fb5000ad48018,
  0x817b990001e0804808000ef0edcf080b608000c7080022305455d010208051df013ea080120846d5900006481fc0c06cc00f235d860009a0801391003204804208026ef006c48803008016130063a8802008006d9609a7880781784780120532ee8001008039cd0050b8807201d37c001e03dff800920805cc90257cc8216406a1800be0a58c401dc0c7bc9f00000480060801915097888800408001f7377dc0801a108614002208011ef20ad98802440ce0000200749c0006a0d995c0056080215b00e8c0804c06a51800b4080089b005dc08080081744f000ec080469b9c9402c08586c402b208003b311671080280808fb70004808048080130d001b90801a0801639000eec81260278f0007202faac007c080c77f0009b4812e07b2d8008a0be9ac00167b0168000e080116903a39c804c0800115080019113dd850030221214001e8b5618000608033cb0009cc8024,
  0x801c8b0584bc800a080055d02a55880080800d3d00452880343df4a0006e08007cf0ae664801c08001b109db6c80860800e57003d00802e3a6a0400560800f4701dbe8813c08003fd0142808116080472300bd7c802418467c026a0906b8000c0b5ca0004c080b4b5000258817608012d10016248024080017b0385cc803a0865917000060800e2e4414001608000e556fbc8801808006df0607f880961070c40048064dac000e0870700018080122935176080900806b9f0005c08124080685700166880780a25e8001208002b3095904801a0b53d00040080f0470001b0808a93dc4400cc08367c039604bf48002410001a3038d90800e0806cc7001c1c8006080931100140880960801271002b5480a6080abf5000150801a03be84000c080d86700055480882e416c002065534c00ac08008f52fba64816a0800f310042988040090a7290000188020080098501740880180e2078004c,
  0x8001df03e83c803408f33490000248014023b84000c0817beb001f6480060801c8d0230c880120803401003c5c8022080002f080006505c2e1000808001eb0575308066080044f054f34817a1472b004aa08101890001fc801e52694000467c5e7c00080800d4f0025f4800acd48b000380267e000347b53b800cc080016102b260803c2577a8006008056ff00151880540800577003e4080da08655e1000074811aa1b2f800b41aae90006c0800371035bb880600803841001258801617f28c0002062ff8000a979764004e08008ef041a788032195e9c0094983dcc0006082a45d00006083a22b200c025201b43800f65d7efc00140802d07027c4c8010080023b00d14c800e08219f1000368800408001250baba0801a1367ec007208000b3018788801608010c915048c800806b5b4003408030a90004ec80140a3f0c003c0882015000104815408099cb00396c81b8,
  0x835dad00008c800a080043f0736e080300800071792000803808043ed00097080580361e0001a08007ed00848c800c080ecf5004f248018086f6c00a62718480032080640100033480220800d812077508006092a54003c23265c003208005150133588070080c93d000c78805a6cfd140114056f1c0246080011b06b940810402028801c00f9ac8021ec79b74001801d83400820283c8006c08064c700f150803c0801b410014588038ac8aa8001802964800060808dcb00910c801001a8d4006c0801afb0008dc801208011a11b7fb08002080031300a79c800c0800de5011bdc805a08001cf08003fb02222100220805bc90022448036063ff000980875af100008080f40ca5d802f428af1000ea0800935024474816eb86e0001b608000b302303480a80800c6d01098c800ecb7a58005408001f77e4880800c080015b08001a500eb7900300804f1900ca488004080018d0150008062,
  0x8d16c0040080157d01407c8008080658d00324480420800eef010ba080460800bfb02de7c807e01a7d800360800aed001e84801e5d16b000b40805d0b00892880360f4eb4003e187760001e080083fc34e7480a83a4d4c00340c18fc009c0801849000b0480182143d4006235f680001008008cb075d20802a0802ff900639c800808008c3045a0c804c0e8ca4004a085648300017081320478dc00f40800f5b00f684811c080030102814483948db58c01a48869d400922bfcd8001c080039702478080800b8d80008208002830a0884802aa294f8008465736000261708dc00520800acf716fd080084cf160002a14a134003008035ef008f3c803a123b5800900860e8f0000488038053ea801f8080c2b3001bb88276186dc4000608017c9000c8080040d9ed80096081bf3d00096c801a08010a303d74880b210000d302e7048020,
  0x2f1f4003a72fc1800a824a66800c801b4a801e402964001aa15cf24011a5e25b8004e022d7c003e08003773e7e20808408043bd00cde8806001c38800180802275001be8802a0822a1b0003048012080046908005c900367100840802753000f588018083f8e9000068809c053e40002e0800029080023905cae5000c8656a40026236e000066024fac00580745a4029c0803a87003d1c8040278c940012080040909a6c8801408278000120bae240004120e4c00200219a4001e081f38500030880cc080f599004b40810e0829d3500007480480256fc00161eeef8002a08005290200348012080011508001251bb79100d2080064d02ad2c800808000e5015acc807c080025f02780480500816a81001a0c80880802dc500ec04803c1b01d4003e080c29f0005e08370862d4000f20800abda435f483d008351410007bc804a0806c35001148801808002cf0787e880a2,
  0x254dc002008050d500734c810c0801ecb00240c80960e29f8006e096a28500001c803008013ed00184c80400800ab500ed3c800608006ad08c2808008a82a70002a08088d30003d4801208000e906a088800a0800029d02a74812207df600054080ec1b0012588184c80cd000141165e800306f6fb8005a082479700106c80460801b6b0824b88068080d43b000e48811808060f5000558803c08017632185b0815e08013c300202c80dc01b6e400660804291036b1080545958d8006e080f01f0022fc802a2b9af8029809f52800aa0804eb50004fc804608e9621000048806205803c00100813c870015fc806003e70c001426489c01da08038c500bc7880720831dc00be08002a508bcc88044080055d395260801e08159670003ac8012080130d0196c080be8e413c005a08000e9080010f0cbcd101320800f0b086ebc803603b7c001320824499000e3480120800107080041904ea09001408356e90000b0805a,
  0x80006508000fb180331002c0814e7b000218805813c728002a08057d10011dc801e08d45d90000188012087e655000084801a080aa59003560802a080597b0003d4801c753aa4004a08977ad000040804c02cef8002a03249c000208022db00be3081f60803ac004a08dd32d0000708126060614000608001150800223018db90004080ce7b001d70802008014992bd0308072080b43d00041c80ea0807bd3000c8881480800cb50949f880fc08370970001b080b0080013d022df0800427bf5800a808037a3030e58802c081d2c10015a080101773c0004e664f44004208444c70000608012081c47d000444802a01f9f800260214040010afb624011c0bb5ac0070080166f00dfbc807408009c7002a94810e2f846000c0080f977002020807017acc0027c0800d8b0353b88014080683b000be0807c1d1018012869fc08001c0800eb900e3a0805008001b7027d00800a53e68c002008022e1064a8c8070,
  0x8002a108006a3005dfd001e08001f7066fa8807808000f106d1288036080064100744c8060080112700585c804e7213b0003208016d9001ffc80060801da70a580080cc080051b0941a88046080035500f7a481fa08234c100012885080800ce3004bd881ac080017f0bf68080040800cf11840f8809608106070055a4801809fec40092a479e8004e0816ef500040480108aae84005c080215b01345c80040845a6300018c80145120a4000a084c43f0000c080069c525c002c080076d0030f4802e5b7e800030082c513000660800c0801d35001068803c032550005008003f102a850800a03d98c00260b1ef0003c06f5c8008208041f3037d7c80360800223080027700b2f902ea080025100cf74814251d470057810dba0006408000b508002690417a9000c080011b080020b0b77810024080003b08002412c71c9001470b2900018080ecb90011e0808e08006f1009c84803877293c002a09370000100fa0e0003608072ef00135c8012,
  0x801471000c0c8026080074b0120208070080177700af80804e0801d6300a794806c081239d000a7480b608108b3000be08192082211b000464869a080a54300dd8880f00a50180002080135700338c803a0801807007e308002035adc0004080074f011e14802a0591f000540803d0d0007c8802c0d805000460800f311819a48006057fd800180ea3d8001a08021e90106848010080b8bd0049d4802c45b96c005ed43b20000e059abc0064a2888c001408ba20b000094807808e8ccf00001c80060ab5fa90000088024550ed0003c0800d2d00a0b88018094f3170000388090077d28021408086c300162082480800517446530823a0801ab1004d748342035dc80028080151f04a20880080800a13014cf8800a080043f1ae2e4804e08009f76057d8803e08003e5015dc48016080184d0103e0800202002c003c0801c4b003634802208010a5044a60803608064f70054b4800208001e708002cf00ad510076080038f4c215c8030,
  0x804fcf000a7880182c97e802b20800fd1002da48406080044f00c7088254080011b11ad00803c0809bb70002a8800a080060d0321548078299604004a083101b000110804008000830d9fb0801eac671c002a0800025080002f6cf2a1003610d634002c0801a21006adc80060800a7f0076f0808802d00000483828f000080800463097d60801602c8ec0014d5e1bc0082049e180012080012501728c8014080071f00436c803c08cdd5300001480700800cb502d864804e0800f2500205880f2080094f3a8bfc806492148c07c80803cb50437ac80120803a870008588038da5d4800d868fab8000408000610800185033e410006084913500009c8014071d640006080012526570080123be1e4002808001f308e20c801e084bc7d0001508020080024b115fd08046044b74004e08055a90302b8805c0d39f00036349d2c004c09969c0026080684d0021a08018080039703f7108010080160f0407708072,
  0x805d47017a0880a80800971001ec880ea08894c0040025374001808007cf1ee0f480620837ab700064080160802cad000b4c81b8080b15b00037c800c034e7400a808050ef0022e4807023a8c400060800b4700e010800c080e84b000e28803e5260c4000a5712a800f808006070028b880d004ada80018080092500bcb8834e0801d4101334480320800a57011dc8806608002a508007c30097b5002e05094001ec08000ad0415c8803219ee840066dc9f58000c9588e0006c0819c1f0005f8806a08040eb0091ec81a001ac2c00040800977089b8c803872ea8c000a02aee80038045da8003408012b9073e308080081088b000f508018080137b000d60805e08e48bf000024802018be24001e0800557008ea8807808394f70002f880120802bcd0bc33c800a080052f0090c0803808001bb008870804c08035c3000438803ca5f3c000200800239d82600808a01e7e4008eb247300044,
  0x80082903fa208018028dd0019e09915c008608054e9009bf88012080118d3802fc806c071b0400060800c9d0058a080883bc310001e08004cf00380481e80835e250000ec801008055b7000bc4800660b9b8000e399aac005401b1b400ac080006d08000b314b82500680aaa04013c080017f02bfd484080801a7d08559c800608096d10002b8800246d1ec0070083d88500014482100800c3141dffc802052df6c000c0828c87000e84801c08026d50009548020080240b0586ac80280802cdb00ee2c801a080004708c780801208029d702a8fc806a0804bf700145880260372dc0078b777fc013608000351b16208008080065b0050f0803a080078d0216b480a2267e88002c86aa4000cc0800665004a08849eb9d5fc001e3c4d30000a08000c708eb0c80180810bb30001ec801808930d10000e480660800fb50086108036080013908004fd02138500060801b59048fa8805a084f2cd00003c8090080268f0006fc8026,
  0x800049137d30800203875c00766b7480007e0800e3b00114c801a080276d014230806601e4dc018608000e9067c58822eda8e8c0234449d4c008208002e70095d0801808010851b1c80801e0be2cc002a08001f708002f9012b1100721348ec0030080363b00489c8024081c6450009cc801a064a90007c0800053c005b8803808008e90fbd28807c080038b11d03080140aaf81d0000088018080ed3700026880281f59180044080005304eb60804e0801b47000854800a174810007a29f734003a08028130009a8809c08052a5002370808a37da2401c4082835d00023c82264cdd4802301863f800d6081182700179481d008634310002248084080254b006404800a0802da901a160800658929c000e055e58003c080243d009e00801e0b9452900000480060831a2d0001b880528f309400f20343d0003008012b501255080120302b4001e0800de703ceb0801e11ffe4000a,
  0x21633002c0276830000419d898007e080973300e42480140803853000764803608123eb0001888004084b727000030803e08119ed004c9c8046188fe8004a0811a25000134800a08ae40000e0806fb500742480a8d09774003a08003df031020810a08217ab0002b4804e19d5100078080421f00de4080102e09e0005c1628f8005408000711c25c0801c0815fa30016c880d808018df0662588254080024b009e50833c03681801600801ecb003288809e80167400a6080110b016290803608003c7005c3480300f765c0096080085d010518800e08545cb000034800408007b5041214803c08010910028ec805c082b837000104809411f85c00240804a0f00036c80362dbf58004208000ad08001610c279d00a4055d54001641b7700002d4e934004e080089b2ff210808208038990173f4804808016ed23010c800804a3440082081c8bb00061881d00a21bc1000008804c08129830000f08030,
  0x81a6b30013d4802a0f762000e602d24400b40809e4700143c802a0800d03032a08800a080041b0093cc80840a82f7d00000c80780801e01008f04800621f48000e0d12b40001008006550727e080185baf7000d87bcb400078034170000e183a54001c0800d21004fbc806c0800cbb404304802a0800517985d108062081400900015481426a97e801a071aab8004602c2bc00500800b2d01509480180800cf70b947c846205b508000402f2e0005008001150800641024501002250c5d4007a027488000401d7c000600822d7700030080360800371005034802c0c98d4021c080dc4002a080edd7000830800409a398000c080c6dd0020d0804808087dd008d00801208002a10069b4803c080068500b5a48014080efc50053d4806406bea400cc081518d00051c8038b101fc00400d9ca4035606e9c0000a08002dd48e4e48066080689f01f4a08168,
  0x8001af1f77008066080464500321c80b408c863900009c8026080016f00c080800a12d6440026080803f000220805e082407f0005f48056abef98004008003b9005f58803e08007db02116480100800f31180ccc80b401f194006c080ef1b00078c81c20800137020958810e0800bcb006da48018080b4403f87dd24400460801b410dec9080140802f7500191880040817fcb000ba080b40f0ee801b0af429800c8081563d001b98803c080ac39000490804e08012410035a4803a2b2f0000080727d0007c08059d100118880020800fad005f44803008016cf0054048028080387d005f04801408058f1002914806609d09000ba0800b47005ec480c00800e3b60b4ec800a0810b5f002f88806c0800c41063510800c2bdad800ec08009899c9b80803c0803e1d0065f8822808001b728ee98805808003ad0ba31880240810fa30009c080300801f99036de080a20961ed300000c8006080028101e2d08036089c0c1000054800e230968000a,
  0x814c650012ec802e0800089080061f02436100aa10444c0018080016f25ea1c802e0801d2300a14080960805fe7000e4c802608020110011188028080035908004430049f90002080003b080014b03febd001e20bb38003c0800bb7001f4080180802e7f09c610805826f6a000562bdfe401f60804d590360d884fa09f60401ae307ba8005a0807bd3016194800842fe5400480233240024080063d00800c801607d2b0000808153c50008208058080018516fa70807a0800821176894807008034a500eebc803c01f4c400020800ffd003da080be082207b0002c4800601d1780030080440b00f5b8802a0f1914003008013f3000ffc80020803e770005008084080021d01e158806a3dceb400140804b0b00127482280807b170003ac81da080a09d00050880d808000c1080013701fb59018003a5080144314b400052080016708005770212dd00022d96880028080030500a068800808000ef0badd8804008242090000a8805a01b7a40042,
  0x808ba900035880240802f2909de1080240800a315b209880540864d8f0000e0802808080ad00e1308032081023b00040480420800599050d9880286f6be80026081778900266c805ea52910000c08626630001c8800e14a12400f4080022d030c248092080aa5d0024b0813608001a3080082900afed050a0962d57000030821e08005290051a480cc0283dc002e08000df076f208020035c60001608176a70010ec8012083949d000270808a01edd4003c01c94400022699800042080014b014044801606f63000620839d6100018480160295e0002c3b83e8008a5a982c00100a2778300000c803207237000360ca5339000004800c0496dc001c08010bb0011f48074080092b00254c804808004c136874c802a081ccc7000328805808001f70128b88102026cf405dc743ff402d6730ad000084091c0000603604400104e777c00420800ae7003750802a6d857c0020,
  0x80510700fd5c80080624c40048080036d036844803a08000b50dec4880020806d3f0055b480cc084dae300023c8024080003b0754f480460c5b98004a0c6928500000480ea09cbe0017e020544005a0800b5131f83080a20800e4b02d08480320805fcf01cec88148675318036e0245e400fa167b0800f6081a70d00138c804410654c0016080035b007db880140800e3b0367a0803008010a53e7140804208002dd6509d48004b878a400200800c731c37148022945f90003c02263800020801003003b7480b40800db70098bc801e8fa2f0001e41d944004008002b3187adc8056080a59d00a43881240804db3010e60815c0800ae51235b880360800c5b5a752486e004ba4c003654db10004008006bb06cd5080244ee778001a080db17000724802808005c90030cc800e0800a9301905880340801bbf005dc080026fc074001c099174007208001b70184e0807e08004c70553d48026,
  0x81d3dd000dec8002080046300494880220808465003dbc800825c7ec00480804c7f00083c80360800b890049b8800a442584002c025dec0010080005982d7fc8038394d4400ea0800511052f78823408006851906c080520800cb300276c804a7c13d8000c525490005a0800329028eec804e081a2730009a08046082ec150000548018080175d0011ac8078080636d000b4c81529c4c30035280721c00020b10b85000008800c08001af1467d080240219f8009a0803857024204800e0e29b8005a080263f001024806408004551a6a3c8098080a85f009c2c8018261644005803948c00ba0804c0f00112880cc080050b054d20805a0ab0e1100000c80301ceb34005ccfca9400a60800d870520c880180a1b9805425622ec0042862510007c7dbcc8002a084db0100030c80c608002b305f298803804862800540573e0002202c52c001e08001af0172e0808a,
  0x804b070024d8819e080079f998d0c8006084b527000060803603b4b4004808002b30eaf2481f40824ec040008005d59ea33c80360847f650000908048080518900ca8080960228e4001205aed00084080044936fd08800205233400240802b4f0098ec8036080031311a4708010080010d08001f3017551005a03879c000208031db014938800c0800b8d006080803a080a56d0001a4801208004cd17a198802c08009234b7bb0801c642fa8004a080017fb54cec80dc081f4ef0014f481260812d610000c08020345f8000840888ec5000068806448a950001a0801cc900149c800c08003ad05693c800c08adc3300005c80941ca91c04b0080aa590013ec804eb71f0800020800c89002fe4800c03552400460801aab190680827c038a780234080045d00b46080a2080018d016c8c80260802681000b30804ed14fac00520800eb9128190801a2c55bc00064e353000060c5f6c000c2a41cc0010,
  0x40cd40030080089b00a944803e05b9d0004e0802b2700bccc804e080cd250005c8811a0808d4100504480ee080050b004c6880f8251c0800280829e090000a8802a0803ffd003ffc80120802cef0018308050b72750001e2f384c000a0f42c000240a6b48001a752a4c001e080076112e4b880160804be30390848050091dec00100cf29401aa0859c806540808bd500f4208036026e8c001a08003ad1106808040bc3a0000020927ac006c47f3b4000c08000ad08001253a5585003401ba5c005005879c003c0bf31ab0000048082041e98008c08029d7000770808a08334fd0000dc802a080260f01ef388016080025f00789c80320e853800360fde34003c06616400be080115f09d128801e0803e77064bfc801e0801ef702a7e080200800d130dade08030080acd9000800812626f254002e02c6b800180805989000378805c0839900064,
  0x8000891435e080aa080f9310001fc800408002a10d4fac8060080019904f71c801e09e5477000018800803b608008e2bf02c002c0800bfb01934c807208000e508004cf013ca10030a913c0000c0801af30ef2e88030098008003c08007e12d4970800a08016b50583a4802019e25c000a2bdaa800604ff668007e6e520c0018082723900035481800800d0f04f56c826c30ee0c032a8cea50014808011690012c08012080046300525c803804e6dc0006080d603001d608040084ca5d0002a0803024cb400026080a74d002e048052081d4490003f080ba01b504001401fc04008210767000ae0800f4d002acc80440808e63000c44800c080028703af64803a080166f009240806808006bb2ee310803009543730000108066082204500073480220801acf0615008002048f94007628c6b000f67e747c015e3d9c18042a080581500b07c80da080f2230001a08046bd783c0024,
  0x80073700b3f4800e27c5c8000a2f38a4000c150054000c100002b872394806205537000a8025b80003c08033eb0007e88088084138005a1ad474004402326400161f977000081bf280003a080048107c434813a677f1800cc087577500010080341019b8000c08001cd21828080920801d7b1101f4800a1d0118009c0800ceb72c87080360801b650121d480b4080037300bc0485be08000a701fd40800c180000b9e1588805a08005c913f0ec807a080002f16c700800c0daeb80010047298002c08d6b00082151cbc001a08139db0031d88030025da80088718308008c01ba9000180800101099280800c14c918003c08027530005f080160802ce104f92c808c67072c00ac19c50c009c0d5354000e0554000636094c7c020408016d30108c4803442a35c0030cb3f7c00021074400070,
  0x80730d01c450802a08154f1000c8c802408000fb0f2bfc805a0813a410001408018036fd0005e080526100041480c8080008902014c8006040cd8000a08000c10800133024d15006c0801529023a848002195f58005e0a821c0104091e60900002c80fa0c64b0037a08068690060648190083419f000084806e02cc60003608002930067cc801c08000f11e030c8018301d4c001408003b30ae63480461a4f4800560800d1f04aefc80ea081cabd0008f880f0080015d0239f881502d6fb8000404c8300038081251d002c60801608155f30015fc801ea46bc8001a0a74bc00280938db1000024806e084ab4f0000688070137fb800780801741176da8806202ab9c00100800de500a4dc806804c744005a08044db0015a0803608063c5001ccc84c62395f8003608006530074dc80aa096b7801320800d03007cac81023ba500004e080012508003a90178f5003a30e610000c07f2d80072,
  0x82db2d00023c805202e4d000140834d510002c880068510ec001e08003fd0240408072022e8c000408403c00840806c5900945c814c0815eb70000a483ea0803bf5000fe081900800035076740800e080e53f000d04803c2d4bf400e20800cb9001e18808603752c00668c0d70000a0833bed00083480a809e8bc01620800281012a088002080109d01d05c801208a23310000408034080137b27a7588012081093d0002048030083c48700030c8008081109300019480040800fef1054a480b602fc50002208018fd003b3480206a2304004e03f050000c0378e8002a08014d5001d5c801c08004e10052bc817407c65c013e08001b10090d880fc08351770000908594080025f01f7e880ea080044f01293c801808078fb00020480020800029508700800c081093300594880120825c43000f8c802808002bd00954c80020909b85000010803c52a4f8002a080018501b8fc8012080143b021880801c08001c16a2228805c,
  0x1ab100004c08002330126d88020084e4610001a8800c080b8b7001490808a080413b0585bc80240d95140022093434b000030823c08414d700059881fc0c2400038a01a4e40038080095f00fdcc801004ef8400200ab7dc001c12429c0002548aa0004202531c00a00800b6f00141c804a09d79fb000008806c025d50003008021af000fb0802838d0000002080157f0213a4808205eb78000c062ee0013408000e9080020b041489007202226400e2080013708003a100f4b104fa080082300386c820e080f257000b40803c0a39f8002a16cbfc000829f374008485751c00100800577055a7c8060080006d1da4a4802606c73000700800445057c90801479428800407d803800020811ec900215c801806de1c00540804e0500142c805a0816ec100017880102b90c8005a080739f00b04c80900801ce1144fcc80020816b950000a0801e080056507790c8048,
  0x8345800ac08029f30022b0803c063ee80054080023b07485084c2080017f080098500b13d0398169514002808029110493bc801e08152ef000810807a0801fff00359c801c5a015c000608018c7004c38802c06638000120800d3f003994801208fd1f900003880061ad2d400060533e00040080006d534de0800e08026c3062b34800c08101a5000d8480343dc9ec00020821923000100811406dcb80046038874004a72bdc8001c0800dbd00e580801a08001f704fb34800c44b31c001c080905300159c802c080db1100032c80a60802a6500097882be080029317109c821608022250037b082f6a496d40172080007107ce608030080260f00bb80802008009fd2608c0800c0807beb001e38806a0800b150061448086080230b0029d8804ecd93dc000a045a08000828dea8002a080062f08006d300507500420802263044710803604571c001e05060800642307c000125c6c64000e,
  0x485bc800780800d69450d38802620bb0400ac086becd000024802c08210670000bc80063dabc000c4217fc80008059ea80052b11d7c00083a0f6c003408000fb080027704e7150020d66ef4004602a3c0006c080006b080021d022a89002628a944002e0802e3f00054080600800047080004941af0100200d6fc00094149cb8009e0a9b0400540e2eec01fc2a885c000c080cdd9005cac803c08006470110c4807e080e42b0006f0806608079f700021c83e65ed7b8024a01eaec000e08015110a2a888024373fa0002e0801a931265c480a408056ad01b50c80064fc6d00064080305502659880180203e800140800259010490809c6678f8001e0801a05001004801202e1180084067070009ada1b94001238bc08004205d45c00cc0820929000da4803808082f1000ac480220808bd9003378804e27a614002a21a2480128,
  0x5537400d4080368f01741c80fc39b284002808021fb005664805608002e700760080420801c550077a480e20801529003b8880540d6b30026a0802263001b0c81d608010250ca51080d25e8de4003c0808e7500081480be2a4878004e08004d50083f48014080481300c044805408001a50800737009a65001e080191b264f7080881935c000a404a1380040080368b05641880560801b9d005594801e081b5650003d08006605194006c042f64000408082bd001ecc80120800175009d80812636129c00380807cd50055dc801201e56000de16eb44003a034230003208016f900955c80700800a8b0042cc80ae08008dbd822b0800609b42401b80800097030c8c82340802eb10005e483c61ec6200168080a39f000410803a0804bbf0044f48036082e5fd000390803c01d958001a0827fa9000734802203684000481f44900006080183b015c84801818e1e4000e070f180010,
  0x1aa14800063588f40010080378d0210cc800614c58000320404d4002a085c9e9000248803a08005273d011c803c18000050800095bc604d006208025310145a88084080032909d2b080b808002a1007e60810811ec5004ee0800f590033a480beb829780018080219700d7b88008474e98002a1b2f84001e485998001222f994000a080022d07551080f20800287080033d011aad002e0800101080026501b3f10026084980100005c800c24bb8400280818cb90000b480140800419003c14807c080158f004ee4800e080480700f8008028253cb000720b3e44024c08020ef0095c4845617725800c20835af100007c80180804f81002d2c802e0801a7d0022f880140814ad3000170803c080729b0046a880c60800d03126c34800a0800d21004ea8801a0b35dc0064080156b10218c81863b5770004a080058108005ab0055350042183ce80016080950900605480260376600010080064103b580801a0800095040a248058,
  0x56cfc002ad0667000101bbfd0003e05ca1c0016a4c0e8005c08f512b000010807c04c12800740591d000060a0fbcd000014814a08002f50073f080280800a392ede20804e08003f53b601c800608068d10006d8802c67a4a0000a0820bab0000cc800e0800985020a70802e062de4001e3c943800740ca3700024ccf2180058080478700055881680800c3100b32880680829b5b00006880120b00a4009601bff8006603166c007e0802d3b00110080040800aab0015a884040807211004ab082aa08ca81100002480d45bc66c000a08016c30b93a080060800ae5002a6c801401ee24009401b2640068043ed400068262380034080007f1f11c0800c080015b0b6e088012085a30100003c800e080480b00fc8880100801df90008e88008080039717e61880162b7dfc00440274f4000c01c0ac004e08019511d39f08048080013d087dc08084,
  0x1f98c033c2347140036374688004208019790020dc800c0802291002a6c80782293a4000c09e636700000c801a14a1100052080b0ed004254801424c0d4000a080051b190b9080d2080004f14dc3c81da0806b87000768802c02f320001e6b26f4005408005bf00b0848024203b8400842c3ef400c00c51c4001608002f57ea500806008008330ed6c08018080042d31b9f0809e0841b550003f480de0803c7100351881bc080366b06bc208390080008b04da808046080010d08002d704ccd5001e08010250147a8803634898400361433a000387d09f0001c0800e27001ff8803c0800709b496c0802a66efac001a08006d901a2e88054080139f005710801ea7ee9400a801f1b4002805da8c0218080023b05eebc800602a338002408038d7000730807c09c34800c808030290119d8800408060790176a0804803705000364205dc063c0800cb31ed2b48014,
  0x800cf100782082fa31d42c000a91cc38000c08016af000cc0805c0807e9d00f42880ba080078d005b7c8022023fd0001e05eeb40060080da0f00164480020802f4b0018d0803460d9c8004a085fe6700025c80360801f0d009a28802ec039b4002a082f1b5000078803e0808c0b0008e4802e4441e000b00800fad03b680811e0807ba90048e48002db1ac000e87c1c1000a80a902000060800b3f060c24800e1390180052085cb1300009c80cc02d68402280800407016ecc82fc0801e4903137c80ae268f58009a3e7c840050093cac004c08001e7147d5c801808002f5010cbc800c0802159000c9c802c3b30b4001e08051a10016908004080003bb0ef98816408001cf017500802a09d814017408001c9063e9c80240923e2f00001c80228d3348006e23aff400881416b40006045b400032080013900b7a48144080835700586c816e21eca800a6,
  0x802f0906b3588032cef1f4001208001d33d55e0805808009432796f0802c52241800e408005ad00a730808208001cf0c7a4c82de68ee7000d0071a30021c08020e3007218802a08006490731648054082fa400020653d800042d9db00096028ca400927941e0000c082774b0000b88024080444b02f9c080160801b7310962c80080801ab91171e4800c08b61d3000014801c0802b6d00233480329a1350006608004091511fc859a0804f75002cf08168080059332120081200803d330037c0801c58cde8003c0805d6d0026708014282238001c08005090818108018080023b6b0e808002030b8400280800d2d00258c8030818a840006080017b0de5408014080df090008788052080006565ddbc80a80d9fa4001e0819309000108804a0803e65001e04805208095e9008850808a08022730e700c802601ed7000760802a89011f64805c08022ed000f8c80e802e2cc030e61f2400270,
  0x82d3eb000b8880ba0803c01002b5c817a05a5d0019a080135709817c813008002ab01a8d480300886bc000c085e8d100005480c618e4a80002aa9f5c000c0816b4900145c8004080008903534c803e022178001608a2bad00002480784f1844000c0800527873e34802c08001a509a8a4805a03f9380006026b3c00d8080003508000831715ed006c0800805007f348138023b0401da050ce0005e01fe0c002a14361000bc5138380096080faed001f9c81ce68231003ae08001e70393ec80c0906754004c22cbe400180852dd500036c801e517e9000180804813000a80802002c740001c080169f0979f88006151c5c0018745c44006008000df069f2480060803c3502a300802c080094d04ff488010080008b133d28803608599b30002c480860801fff0065b0806608001a3066454809a4073d0001e080091d0193a480cc15d1c4006801d3840082,
  0x80025102109c8068089df790000748022736ad00002080018d09404c80580802089078ad48044043d14002a537ac0003a19e024002c7acf3c0030043bc400760ba88800d408034a5003d008030080009703d9a0805851b6d00066080564d000474808c0807ed300026c8078080061731dc9c84aa080e1ef003a18801c0801a2d01209080b0080377502aef0823e082223d0000cc800208009fd0027d08088081c621000960805a187a7c000208023c5005098807808861800c60801fe702ce0c80a8080766f0134548028045bc4000c09054cf00003c8080080238f00190480100800cfb00377480061037b8004e0208bc01ee042d30006408e55df00004880ec096902b00001080b809e4000050023de000c6080031d14c1ac803a08002c56ba72080187f27b000080800dbd001d6080f008108f5001540808ade01b40070d9e234003008008e14af9648048080041b30e2748072,
  0x2ff9c01f00803e0f0303cc805005f1f4013e02d26800ac09ff6000300465c0002a0803dc100210c80de0848629000270807e41d9cc000e7b7058000c08002c501ca00802e080032b1a502c800c0afaac045c080006b045954802c090142b00004c801e080026b1790c0800608018eb031924801004b024002408a61cf00003c8086080043f08008a50047c10054c286a8005a0806bdb00a60c80be085ab390001f8809208079b70001e480b4080032903876480a608071630022b0813e0801d9f0103bc801414416c00407b38640002b306f8001e080183700118c80540801517015484801608002c50357788008081b9c5000088808408003770058c0801c08275ef0001c8833e081d63300171484de0800c831e7830801e24e814001208faaef00003080bc02d0280016090fcc00120800e950875288002071284005208002830800427013681001208027c500285c8042080610f011808805608006cd046a5c8064,
  0x80038f0070f8803c081bfe30000f080480803745014c40800601d85c009203b0f0001008019cf006810800c08001510157c8804e08002d710a2d4806e2dc6200028055b90001e0252240080080017f1c7ecc804c0800d850051e480540332940042080142f112ef080d8a49160003601bd740018b316fc002004d1ac0016080040910fb48800c080044906f0c0809c0af6680044080010d0e440080360814b5b00032c80d2080144d023cb082149f16380144080036d6bff40810a08008bf004334800a16576800300801039006be88026082920100008c80820853a130002588086c6f7e4009a080003d21c0a8800c8a7230009e024164002e08003a1087a08804203ea6c00ea0800e9b06a5608254acaa58000c080066508007f70026e100100ebd40000c08fef800320801733003ebc801608095f900451880020b838400a0953d0c00bc0842bd700029c8174,
  0x800305005dc0804a0239a4005a08023d504e388808a08c9a6700002c800a0800a81022e9080140802351018f088066163f6c001e09a5769000020805e09b43c00fc0806b23005064811c1546e4015a080001d6c7c80800208131cb00079c8012081541f000938800c1a7440004c540a08004208008db018e4c8032080015b00de408196080108700e40c82fa08015bb0166e081920801fa50041c4803c080004f046cd480360801faf158aa8803815d928000a080403100212480266526b8003c35e730004c08005dbb7e8f8800e0801e3d00924480300be294003c0810c4002a03aa50001c169068019a38129c0034080fd6d00465c80b06b523401aa0802f11012e988004101fa0001a4b05a40252042e0800640339c00200080975100244080fc039428004e0f3764008e08077d5008010807e05e4f4002c080701f01867c80280a7622700000c8012,
  0x12e73c00aa417338000c2874500030628a30000a422bbc003808019150d7dc4800c161a340012080029503b4108010257250001808c5149000060801e0800ce30097ec805a0880fff00003080c20801b230b498c8084082b001000cec859e0d9338002a038ba40014080b1e5003b84807e080076d114ef08028080047f099a2080a4080892700d018812c080457d0137008012028174004e087b35500014080120813f4002878a1c400d2080013d08001d307a80900060801c4501313480440801f9d00a2d4806c3649e40036138890006a08000a3206afc808007fc34001608017c90f5af0806c448fc800aa1343e400be08004e106ff78802a3f31bc0044089af400283c7f1400f608000f108005cb02d57105000812dbb000250804008090310001b080509ecfb0012c374758000c0803347006e00801e08042f100152c80583ed93c000c146ff4001e,
  0x80067f05a92c80041573ec000801ba6c001e08005bf01a6a8801608004cd3d2564800809f86c006cae08ec007c0800dc700389480b4080d77b00248482540800c61061e14808468482c0012080079f004de08004080024b041f88800c13bcc00062080074f0c1324800a080715900d48880bc0a5eb001a4080a5c10001b8824408017cb01f0e0806c08001251b8f8880381deb58000a08009c717a51c80420805975000b408080024dc000180800751008470803c087bf80042028ef40064db24cc000c080220304572c8030080011b080026904ee050024083f84b00020480560803379029fe080480800239199f7080e2080fc4001e08002cf01b4b0823608075e500379c8154037f7400b40800f950d01648008031ffc004e1000061a6bb98813e0ec78c00ae0a293e700001081fcb941c80288080094d001ea8802a518c040014080131900e36c8036080f269002ae080a6181f14000c,
  0xc42835000004806a035c5800c80800fb501f0d881b02ab9a80040080026508005ab009529007811be18001408005c9d0c70080a00816c000f601d4fc00120800305053eb0804a080040f048ee480160910b0004a02f174000a0800a1300b208801a0806e3b005084800a096c00003011946000560800e7d049bd48060080005308004a903692d00a60c4f68003208006b94ec1f4818608001eb02bb3881ae0e2c5c001208003710f92e8803815e4f800e4080615700b8c085e60811c1700033c800808072cd012304801c0867625000024800608020ed006a20803008001c1c351c0805a03ab8400020262d800280800373274578801a0800d01053174800408108170031a4806e08056b101b160803c7d58680004081e44b000ba0800e071dc402e047109c000c79fa7c003c471a4400140886b810001548064080011955ff8c800208132a1002ec0805202bd34018002be240050,
  0x8000890a65c0806e02e7ec001608014b7004e48800e08008e90019f480424fedb8001614808c00020848caf000328813c43f17000120808d410031d4803808558f50000a480300800241021d3c802e08000b508006a302cee1005c081e67f000578800c1b7ed0026e08002b3aeb7cc82ee01bb88018c0800137080014b04a881005c174088002e080c757000444803e080067f18fdd0800c08000a702d3c880b408018551a6830802a0801e131245d4806013964c006c080a4b9000464800a055ad0005c2282380012084868b000484814e13c7b8004e24c35400d21a092800120e2ac4002008003cb103c7c802a2ab3000084480578004e08010c900435480100cbcc400320744e80084080e1f7004510803c080167502e658801e08000ef03b0ec81ec080ca5500047c83be080ab73001518800c15bf70001a082a64f0000ac80180968b400160802947001620804a6c09140018,
  0x47b3cc00d808014d50db0c480360a2a7f500000880c4080f3770003c080269e39e40022086ecc9000030808408018ad03ceb8801a23ef2400340800bb90089f4803222991800a80800089389d98804008185f50000a880142a2d7000820aae2c0012080030117a9d8800604028400244071cc0062046e7002920802a8b01881c82e808000c70800133019e0d00f6025e900014277e2800040bef200030260880001a2370d4006401aea4000c7fd154004a0800b930ec128803a28043400b42511b40188081405d00016c805e080025901d430812e0805fd50129bc801e0f9308001c080238300b6a0800e0bfbcc003c08533c5000044801c1b579c00140800fa706115c802a080f55100012881e009531803e807fb18001e0800d8d02e88480260800449005000809ab6b2e401640803bc303730c809a08059b1000c9080ba08063ef008f34804e,
  0x41dd00040080112d00549080a40800043047fd8800a03a53c0012081cc970000f0801e100004796245480860800425004a08801c082ff7d000090800c32956800180800a39033b28805a080179b003b7c801406ff640018080c76700197c853408003b930d48480880804ee9000a8c801e1dda0800140800095080032904bc810046080618b002ea4805a05fdc0001e080041b0511bc8230134d04003a1e6d50007e08223cd00015c801808a984001e02e4e80048082b80b00007880e4223dd0000c0800083080022304dc8900680803d75012d78805e080cbe900500480380812707000e848040080032926d5dc802c1167bc0066c24248001808001b1064fb8803646969c02680807a5700414c8014d6fe74007c08007610140f4803e65c95000240800017950d08804e03f70404e401feb4008408022ed05682c800601a8500060160d100060080024b0084308008081c69d000760807e,
  0x8b0f2f00005c80300815aa50000dc801c080061f00906c801817490c00560800d2b39354880180804efb000838814a0800ceb0013e480b208011a500b5e080320804d5902d2e4800a0800dbd005b6880a40b6ae0004618000b302cacc8036080c59b0001f880380808f45005d6880760814b0f0001ec820a0805873003b2881fe080057700f7a48126080202900153080aa0666dc00480803b7b00107c8036087e7a9000020800603c6f4001605d348000c09d89000a40a4b58002458768001d2080813b00173480800bb7cc004002fe14002605fe100078080263f0d39a080040580f800561a827c017e022b90008c0802f050a1af8801ca3a160005a08001fd4d655c8008080221b01a894806608002810432b0801204a2640004050394000827a90c0036080051b2980288042024b6c00cc080290500874c804608005f30c72c0831a080011500d43c811a0d1c180054,
  0x19eb9c000c0ba80eb0000048012a81298004202a394001808009e303661c807008282a100080480da0801271196700803a0800223007cec800208b598003007b2c800187b5398005a08005fb25bbfc820803a2e403d2660bd000c8b38600002401a5480046080096b0097d480740804c790045048022080002b08001fd05580100b609a347300001482148dd5b400260b4fa0004e02735c000a08000ef019950800e0808491007c7c80120800a3902d73080401d65b000306248d0006208017e9144fec803a080010f023f58801a0872b59000074800428455c002a08002f908fc2880ea08006fd028fd48024080a5430030fc800e0806d99000a90804c022d58022408031ff0008f084e42679d8000c16137000080809f89000c80802207d07c001e08000957065008044045a5800780800e8700baf880e4d1d440004661f4f4021208006df19e0b0802a,
  0x8004932127d8801a173a040028438fb40002463150008e02e95c006201c87000060323ec00285a9ffc005a237720000e02ac1c004e080569b01bb98800467b2a0006c0800281005d18807e86ab340054081858100087c80300809e3b000294805408001752729048072080038f080043f008f5900e60823c8300025c819e0460d004ce1c876c010e08007e101a918805208082f100500480a4080092572722c8006084654d000080802208021d708e6148006a15290001808000e333ed008014080de3d0027f880040800dab1652d08020333f50002808096ef0042c0802c08000c1033f088022080130d0b8f8c8006080c15b001bd88048080029349a2c8803c080011908001b706ba31017a8fd15c005c080006508005d104991d00be239718011c240790022c01b73800cc0813db3002f4081aa0800a9900e6648018080a7b100339c807e080440b0102c081b009efa00042080c937000234802c,
  0x8001af5bd3dc803608000fb03d74080067896cc0060085c8f300009c804e0800eb1082068803c0fc2a0002a10ba5c005a4b06a80396adcb74002a08005110040f883e4080015d5f7990802c02d12800b2080011b080074500e7fd0014080357d043fc480242e8514000a08038c5013890803201c1bc00a2080e9690049e8807c08003590119d0800e0d9cfc002a0802e79001f4080640809d6100025880080c7898001608048e5000b7c806c63750c001e080005903fa68802434416000080802089000d90803a1ceef4015e0808131008f20804e74500c001e08002f500ad1880a6aecfe400e64a96500498080023308660083840df958002a0826d89000ee4801c0e31840018080615b001d04807eddf040001881fcf00036080035b06d41c80182cd14400200821e400b802eaac002c08e39cf00001c803c0802d4d0478fc801c0800eed01557c8072,
  0x8010e700143880600804fff004fd8803c0800f470ade308130080132702ead080fe08010c90241848192080114504f970811a024b740012089809f0000c8808a1322440078054a0c00820924300038080032b052cc08010082090b0001e080724a691c00fe0800481d8d940815a080935500234c801208001390195d88044021f20005a08217b7000b5480a003096c0086080097104f9a080580479d000c02812b0000619ba2c002608780bb0000988028208d8800200800a97089788807c11a57000320bcb59100000480ee81ed3000bc08025cf080e58803a084317b00005480480801f510236f48248d35184024c080094d00183482a60819b250000a08018085c56f00007080221abeb4000608004c141f76080c6080051500db8480500803c1100098c80160801459108fa8800e6de95c002a0800455004b28803608021af00fbec8094080078d02f46c80d402c4bc003608002cf03de708082,
  0x802b6909bfc08034080001308002691a5d89004408003050071b080700802add005af0800c08020e700f1c8806635a30c002c385b7c002a080660014e08001b7cb517c807408eb92100001480b8080170f144c3c83a2032cb8006008018b90047b8802c101b10001c1ba368002008004c70082a88036080068506128c8054080034700cf7c812a08052ab0019508030080051b108990808c080620900f658802ac059cc00e8b2e09c001a080a331000520815aa9b42c006e0805707000950801c080be7f006cd8800808059bd002008803431d820008a093b340032080c5ef0002f8802a084e5ef00004480e817accc00440804627008ecc826208002d70055988276080371b0007d4805c30a43c00d204757000a6080485500201c801208001f7022f80801a08174a900200c8046c6a8c00014080440900b5288042080010108002e3062aad00461aad38000e0808b13001fdc80900809b45006cbc802229c2680020,
  0x114f10006c05dcb8000c080159b0010a0800a0800b51308934807e08001fd5cde1081d608001b7862f7c8022c580e0001e080317300090c802c2ce3b4002208089f5004e7880381519d80004244170001e0815dff00069c805a0ace60006008005db0215a0806e026eac004208015bb079600803a0b1ce4015c0800371006234842e01ecf8005215e55c018ece3d58009a0802cad00f93c808608009a3017258802a08013ed0b40648012080d5910004008022080c3c700045c81108691a4001c0895b7f0000e4800808003b911e2d4800a0800aed033cc0806e08175f3000424801c8d82ec0050055784008808037d503156c80aa197e48033c0805c330005b082440dc8d8001a02517400cc08021f5000f04804c4bacec0084080060d00bf04805c992d2c004c1938b400b00804a5d003c2c80b208001f708002dd02b5a90002020cfc0028080179f00d44c804a,
  0x8001b701bc2080be02102400540803001004e2481b608006a104ad3082e20bec74001823a1ec004408445e500008c805407b92c00120810d350004a8802408023c90131c0803628c7540030080006184443c8108056b3401d406832c020a080160f14d12880040799200018080086900aad08008601b20000a3cbf7c006c082085d000084800208003590088908070111db000062a4c8c007e08005150079c8806c0801fe700723080740801087068ba8800c0800223388c90804e08020330b2b1c803c03fefc00f408020c500204c8066080011500ffa8801e081f313000234822a02507800be08002a10333fc8018080abd3000354802608098810055a0802808008f9434c70801408002b3044408801209ac940036080b74700108883a801a18803482066a800060803d9100a444801c068acc000c0803bc30065648014081f2a10005e4800a08088cf003ae0805408c7480074,
  0x34d63400de59952000c0080004704eea0803e0806b8901846c804208005d10083e080940807597002688803c0800265080028d010141000c1e2418022a05363c01020801d7d039c5082040800f070011c881a4bbbb8000ae0245bc007805a284000aa376a0002a027c84000e08002b3005b108070616e30005c01fbb8000a0800db707893c807a08624470000b0801c145458004e094c8c0030073ca4002a08007c3171fd8803205161c001c08015bb0347ac816e080279d01701080da06f0ac00460809103000390835a0813af50004ec81b64115100096084147d000054801a02baf000400831f13000210801a08113dd00059c8022080107900301880380cc0c800040823ced0002a0800e0802f4d0337b480280800fad0010ec80020800067041450801c080035931e348801a08000c508000e503095d004005b614002008009d9004e148042085173f00014080183634d00018,
  0x341f4009208007730020b0801c695688000cc1c9e000d208169fd0010148042080009508000a7c0e1a90048080c803001bd8806601af34006002538c00260800355017a108066080098505512c8052037860001a0804f3f00290c81ec08e68f100001482520cdfd0000a08008692d3c8480180801b591f8384803e53363000368e3214000a06d4d00006024a2c000e09acd8002808017d5003a68809008043b5054b88802c0800223006bc080ca1e429c0198212994001e08026ad00b9408012084a20100003c800c03d8cc009c0800fa10018cc8020b8ed7c02d408011050063e48054082395d0000e4807a0804b85001978806c718070032e080033502427c80b60800ec30209488010080058103c528804a096ebc0018da887c00660809829000fc880340806a37006ab0801a080021d1832e4801e080061700526080181f30700046babafc000208034ff0107608022,
  0x82692f000180801e16394400f2655ea0003c0bbeb8003a0b388c004825326c013ec13398012c0800bb73cf270804a08022bd02e244804808021f1005aec8060a794140090080181d0018648096bc0d20006c33a058007e12ac7c00a2047d8800340fdc2000140800503003338822c061ce0000208002b38394c4808208e4a5b00007880081da59801600805ebb00c828803003430800200bd8a8003c080017f01c930804608000171cbe34803e07553802c80a6b180060080311904a26880200837987000088801c0337200032466dec001e3fbd8000280e7bd0002a08010bb001ddc8206080011b087370807c080169f002628805608007570078dc803c12190c000c01aa340058080047f00b07c802608125050039a08336080704f005104804e01cb08000a080617900081c800c02f454001e513330004e,
  0xbf53d4003c1f569c0006088d3c1000030803c2f24b80036022644001a07a4e8011e08030850065c481d608001cd022810847aaa32b4004606c750002606790c00160800dff002418800e080134f00197c80360bb430002405706800b22465f4008a100590000c080653f01e678800608013d5002b4480ae217fb000485d06c0002408004bd0129a880a21749b40080080037700afb4800c08010870eb184807e2428a0004608028510ad8ec800681958800b4080051711aa208060292f20004408023630017d8800a5f8b0c000e031be800ac08002590cdd1081d41b3798034412b0e000040802479055f0880380817a4f000148800c08000431a9a50800c08141af00017880100331c8006001e558025808000e30477d880c608084f700e5148020bda69c00b201e5e8003235b694002408601c70000a48046,
  0x44100003c08003df012648801e081f7bf00033c8002267578006c932b3000cc1000011701d28806608010c920ad54801808008150052048040104f040116080085dbbf850819e0839faf00005c80ea08008cb011ae0803c0801c1300b0d88004080011b08001fd0922e1002008000a308000b519b9e1000a0bc7cc010a731888001c0800c0b15d200802a08010a5000ec4805a088067d000168806e04da44001e080060700262080120559f4000401cdac0062754bd00186bb4edc00d00802fcf0010448042082f6170000c0813408019792073c883a005827800ae47b49400260804c15000590801e057af4001c080adf50004ec804803d32c007823b6d40006a06710005c08002a119ab18801e080011904a09c80120b694800ea1daf5c01ea7f72b0002a1d54940038080b7910002e4801207d8d8000c76a57000460800c414b8034802a0802fdb018090801e,
  0x8001b700cd5c8018028b3c000208005cb011c608012140d8c0034080007124e51481622a80d000b00801597001a90805210c56c00380b82ec00d808037f1000cdc83a60801ce10071a080aa080102103f4b4801e081e4e5000790802e0803121003cfc80600331bc006e0800529005f78804808001af00d3288034285420006e080037344af1c804008020c300249c80b6080e453005938802827eb38000c08a30ab0000308038039f400240226c400120053380001c08023bf0acc388036188a0c0062048a28004c0805d79000480806e036a3c002e0800d010367c8805a080a2a9000174803c080100f3cc80480560800d870bce3081e408000b502101880e00848d07000068807e2a79cc0196044ac0001208364c001e08ca253000060809803d630007c08006ad008d48803c0de0c0011c0801145004148802e7b738c00180812afd0009e48032080359b008c3881cc,
  0x8135c50025408046080621d00f444800606bef80014101000008e051a2c000e9725d8001208018a700232c804e080188f000fc880180800815001df880066c4a44000c081bfd10003c480160b6718003608428950001d4832459b05c00620844e2d0000508054263bd8002e080edfb00029480320823987000118805a080025904c8c4807c32a77400c20803be10081e882820d22bc00ee081a7ad0000a8800e0808771012ab4800a6d672800840802719007c20803c0800dd5001278804408180af0006a0801e080374500457c806a03d47000680801ff3000f80804c08a7e3f000048802408010bb27e82080260831cf70000a4803a0800d1f04ede0804e1b0354000e088328009c080701900317080a0085e90010401fd0800520801d69036ccc807808432cb00003c8026080006703a2f880cc0ad29000060800a3d80dba48036a821080118223ae800f8082ce01000b188022,
  0x6ca7c004c0627cc001445c5d4000a132b10010e97dcac006c03102c005c14122c013ea8a268059808002a1009bb880b074394800180800e570022e88006082c3fb0002e4800a080020b0073c88044080484700e840802a080112701507c803a0831480038080079d2338e88060080050300f2f88034532c20002670bdf401eaaea740002a4794b4004e08005ab3446d0804e79c44c0014080051108008410039150070589a1c003c08022ed0060cc800c08000bf01ed7480140800925031e64807608224bd0000788020080071f09a9d88034058560002474da38004408120b3003710832e59d6b402f406c954004808225550005dc80680802ddf0013dc8012074cf8006008004cf06a378804c01c35000380800043b82e00804008000b501458080600827ac30003c0803e35570c00c0080052900fe148012080013710dc20809646fbac005a,
  0x47a48005a0800b5716101c8108089d4c300009c8066080003508000ad09c64900b408afe37000090803682914c00680800c910f24ec804e08e3280018103be800a00804bf10060488102914c6406e60807e010015c880181256c80066080d4b1003efc804208085fd00bba880280804ed7005208800e08002ef0bdbec80040812a5b0027fc807a080068505a19080480800f43043dc08046080fb750010d48008096172500001480221039e000180807ba9000cf0802a080025901d2a4800ec4a240001208ea50f000034801c0809c0100a2e48002082ebd9000860801c080018d080035b00b38900b4080071f06c840809eb699a4000a08001c90b643081c8107e2004043a3f4801660801b6500a80c826c080e5450003d4800408009d90362c48006080112d0b50e0804ea70b2c001408013ed060a1c802a0800ab5003278805e08037c900096c803808005d10882ac80281d84f4005c036be4001c08001390b9ab480621fa618005a,
  0x7f40800180795980016085af9500003c800e4b62f000a0080010d0a03b0809c08000291a2728817608b5dbd00001c80dc78e0f400184fd034000e08061790009b8805a01ed5400ac080a9070009e480e00800f5b366af4800c0acb5c000c080015d01505c801e08003cb173e70812ad98924000c0803631000aa4802008004b100a5348006082a6d1000488800408003a9027a50802408002e301e9d88002338f84006a056af000140800eb91761e88046031eb4001e080ca930031e08090080207d01254082361abedc03600800bb70de2d4836c0827389000de4803c36a55c001077604c00420812b87001fe08048081d7550008d08060080100f002430800c08c7a8001802329800300800095080015d210dc9006201d18c0028080357b0004ec8036020fe8007e080281b002544800e205070003c0212a8009608058c701db54809a093408004a01e5cc002e,
  0x255c001640301d8032e087df590000e48090086cbf3000084804a080824500c8d8801220a904000a0efb50000803a5a00066c1ff0c005a08001f70fa0a0800a0800eb921735c80360800059080009d06c5a1007208004c1245334807a023ac8000c01c5b0001011955000200800871002e90802a08b3a5500002c80a808008f500cea4801208052ab00e798800a0807aed00042c806e214e88022208000b5015f8c82560c68e802a60805bfd010a7c80680805d67000be480ee08007515e4df0805a08006d3057204805a0802b13027eb88050636518008a080013d080019100cddd003a0bcfa0005a23ab1c003808003fd00a46c80060800d7932c2108048080033b8cefa080300ca30000840806fbb001318801c1730400054080a6930026888062730c7c001e0800139011fd8804c759a8001320802e0d001494835c080014b1c96cc801cc9c7d4008c1be674004e06c3b80018,
  0x187aa8001c029310002a1c7394007e01c1a00018080010d08001cd10f5f1001e0800029080007109a08d000608000d3080011541bb79000e080d23500386c80660800fd300f4c0802e0800ddb132b1c8002080fd7b0007a0806c85ba8800287a203800780850d23000168805a02a3b403420897591000030801808007c303012080a40803f7900054880164e2f9402240cdae29000004804606d81803480801ad700418880140800d2b006aa080280813c0d00081080260801087001dec80040800713002a24805a080018d080024b04afb900620800cb32f60bc80160800281006138805024f45800300800b4701aa38800c0845d1b000400803c02c878003c0a6df0006c080175d004c5880300802f7d02e7488018cfbf780238081a5690002b882300800e3b033b38801c08006410032a080c6414dec000208007790d70f0805a67be0c000c07e45400606b9ca400040a7770900000c802a49a148006e0848ebf00034c8046,
  0x309bc4000202cd80003c188a08026a03cb3c00a608292550000d88206a0a704048a08189d7000108802c0807af50159d0800640aa1c002408163150006a48004080118331c8e4805408012470eebcc8090075f0c00144404c400240800b8d0033bc800a08001e7010cf8804a07270c003a1cf5c00008045670002209eda9b00000c804808016db0018b4806e61f000001c0800d1f010ae8800c86109000900800053070470814a08009f72e4db4800e033fa000244e1b8800226371ac006e0db938002a46e0d4000608d0b80054098e107000010809608005990057f4819608066b5000708800c08000b508001af017d0105c614bb9400283f393c00440806fb501bf7480c0cdc33c0090080028701292c800a363408009e080b9a1006c64803a0779e80002080374f00118480780800d210b26fc80128d45a000ee081136500060c800e,
  0x800da3020e408018081d2850000b080105bb5d0001e081a3090000b4801406953c007608007bb01272080240808f99010908808604dc14004608432bb00024080f20804a7d0006f4806c04d41c00243587b40012080024100cc5881ec08001f308002950525410030c76de005520871c7b000094809c354634001608021410653b880320807b5f000644801c080009d07029c803c0871e7300003c801491ce04001e08001b7271be0805a0802e010018c4801e02f9900040080ee810041108024080069d066558801808cc2ff000048809c0800455080051700a141003c0800377029bf8804aa43df4000a0817879000f60801e129f84009c039f6c002a035268000808048310042b880585572f8000c0806209003c0080360eac0c0018080c5ef006e7c802a0800a570040b0802008056390088f0802808004090b2080802a40b50400080854dd90000748016d921b000060852331000294802a08003d708006530062d10006,
  0x807a650159c4800a7a8ff80042080020b3952748026080026977eca8800a08059ed000fcc80aa0c187000be0804a4501194c84440800f5b001e3c802a1027f8003808024cd000908808214da1400380808a4100ab1c8018080280d0013048006d2800800185268080004080008b0800347057661006c08058b50009d8800208034630012bc820a08015c113075082e00803d2d019d70801808030df02c7c080800802b8d04acc080240807b8b00ea98800c08054910042e080160803b030004bc800278c5b00006a1426c001c08000610277ec80544b978c004e073758000c085350008c0800fd900150881d408123d900055081020c3ac400ac1800007d79b148012c6a8f0005a0e09c4000608000a706501080808fed300264080958f00e57881cc0950fa3000030804e080555b011f4c80660803b1b0050e880ce0808a85001d7480820b1dc8005408000ad19548080e408051f5006ee8807e882cfc003e,
  0x80480700048c801a04f0d0002a04efd400220802fcf00715880140813ddd000250813c0800265af3098800c0805d19022d40803e080147118faf480a00830d6900086481b2080947b001a2080c408003f10682c88060080017ba0273881340802aeb001730804c143e380092080016707a29c81cc080064d0c55bc81f8080017515ad7c802608002a5029b6080c4080048b4a7c78802a03ca8c0014399e8c00360802329000c1080c69fb48c008201b96000080800a675aa3708018265460004e081fea900013480fa6e10f0005a11b7c403440801069001ef4807e1000017293068800642fbbc0004080135700b064801808292e10001d48036552f480024080f367000120800e080427d0004ac81900801f6701353c83f0080501d005c1c800e0684f8004e0805c0b007e1c801e086dd9f0000b0801e0801f1b0010dc803a40b1e0000e026c6c004c086dc7f00003c800e0630d00046c814740014,
  0x293d400060800445012188805a08037c904bc44804815e024004c08005ab0b2a648090080c9eb0030e4800208012530041388060080820900a988802a4717ac005a0800ac111f680800c0cf908002208f3c4003e31b3e80016080cd1f00351c80f86db35c0028023ab400021cb1480066283a5400040389f4001808010870dc6bc803c52181400e6032530005808105cd000b4081382d60f00230080991f001f10854408009890018d8801824883800260801a8901df5c8006080d8fb0003e08010080098517e140800608001f70075e4802608035810007e8806602920c000a080326f00061880660804043048c54809e01c70000040f86b80014340010001801a2600004081ef29000af88066080010d022adc8012080042700505883260809ebd003ecc81b01e358400ea38ffc8000a10c83c0026051d18001c0cfb700066,
  0x8054d1003598801e080064701b044800a08012b9150018800c08013d5053460802a080283d00b6f480120805d6701b70880620800259020d8c82162f5b28033c0800053081bc080100804445000a20800663defc001a08056e7000320805a080b4b50001cc801649998000c60800bfb001464800c098b04500000c800608010910025b0807a03ed140120080758b0003ec813807222c001608001bb0800233008401004808001a50b2b90802608032d10084dc80284193dc0012152430001e38ca0c00960800b1b02c9e880620ba261900000480360343d8002e09e0e9300000c804208563390000a88006192c9c00080b89e40046160a70009208003f10049b481843d041c00020823d83000160800a067f440006080099b022ec080360802681002dcc8006770ad8006c08005cf3fce7080180309c000800503c00202084a5af0002f4802c080ac9d00bfec82143451d40360080251300663c8014,
  0x8000bf0212d0806c01b64801acdb9da0004626499c02960805cd100dc28801c52b7b0000208011ab001144803a080013700b718800c0800c41833a60809e08009f5625c9c81e404cd64002024b05c01e008001610824e4804c08000b3080010704644d003e01cfb800880800ffb000ee880c80aea0bf00000880de080008b10ff7c800c4e8944000cbf4364001c0815b770000cc80240538d4001e0800c8305c400800c01ab08005408021590027c080300803e81047a6080aa0800107080039700fa6d43ac16d4e40048039444000817b24c00842de78c0040082f2b100006c802474ed040042080085d0e0c4080180dc0b0005606e104019c02a8940134080986f0009ec80220801a930247808054af5b58000e1940e40016080c27b0002708024080019919aa7880807c4c0801a45cff00005a051394008808008e902d1bc800802296c0012,
  0x1e22dc007608002a59b4ed08024080d5ef0012a88020125548000c0998145000010801008001150252908002080747b010d24814a335d88000a33e85c003608067c102242880860837b7f00004480520306d80068080046300869880180802851003d888028d0f038000e5c07ac004c08021c1073fec802a08005bf1acd908080036eb00192080348b001acc800a08075a101a83880cc024b40013a080041b18f85c849808018b3004694801c0d7e8c002008089450109ac809c10f34c005e0800b990014d0801e08026f5012edc801e6a8078007808013ed00148880120800b2904d55c801e1b51180038025588003408001bb0800373009c9100f00800013080004332fcd100720812f310000e4800805e8ec006c02ca4c004008068ff00039c800e0801693001228805a5c6b540066080413b01745881120965ac0024081302700021c801208004c700cc78801a08005db024a2480045e82040036,
  0x2bbab0008408011a7003d98804e080024b02001c800c72c45c0002046f10001802ee8000160800fd30010a4805a0a24e00012087a1b900008481aa025f9800240800565015ea081b808041f3006a9080720801c4b0009f48030dd14c4000c22e9140078082a025000184801e080d8d7000b98851c085074f0002f0807e080098f005774801808000f101972c801e08017bf0b1e78803408002d701c62080421a7da40014080075113c05480520821997000150803808004c101466080460876fe5000054801e272628006622b99c009e8ffab0008e0896c3100003c8062080025712b8f08004427848003808177b30000b880340b469000141562d800d23a32d4001c08c9d2b000084805408179b9001704801e085a647000288808a08002512c469c804801d7b4029a08000ef62c010801808001d308004250130e10026113924035e08009597efa08818e08000d301453c806625c4f0002a,
  0x416ca400160801fe10c7f388044ce43e00064080006b1365d880140801f9100eb10800ac9c054013808822c700003c805005ed6c025608012af0343e0821614397c0002db93b00024b5fbf80040738948000e2984cc000c081b27b0010048018137ddc002e1233d800c221773c001c0808e73002e448006d9da600006220464000e0800b0301b20882342951b001b0544c90005e080314500eafc806608000c10279488020080e2570009088028080296901fea880260336bc00463d8d80003208138ef000bcc80166adc7000564b8f9c001608001371f24f8801404c31000180800c2545d2408022047bec02f0080440b0406dc802203061800621bb35c007e05fea800184de6d8002a01c9540012335e700066080c75700216480040409ec007a08ecaa1000028808e9c18e4004e,
  0x8004fd006c248002a1146000180801cb509ceb08036080017501719480347ab64400cc0594b40050088cce300001c8064081405700051c822a3ae838063c055a900006080062b017fe4802e0826f03000168804a0800fb5001b14801e08198f5000098804c2d1680002c0800c890eec88804c081564f000ff08002080074f00b7a4806408025bd00fe34803c082d8c900017480260800a81050500803a080262906338480967873e0000227db5c00280800e9b0387fc801208049630097c880600800065080011b0d8c19001e08008f5001a1c8032895b28004c08089b3009150804459ad48028e914b54027415d704002a085afe3000090804808133d3000480801202132401b038190c0014080016153f99c80780889fb300001c805805b494007e409de800841a33d0018008001d329091080aa7fa504006c0932bc000c0801a2d0031948012080025f0a37d8801008c5aeb00001880aa,
  0x8000a70668408024040f38003208004cd08a304807c083b7170000848008460e7c00522ad218001808000c791d56880020225ec001808002cf02ca5c800608006650eee08803008001fd080023300ce0900900800bb7001378806c04a7e000be2567dc03d20800107080026b087c010342080227f0b4f84807e080016100b580804208015430bed048012032598006208000c508000f101381d004e529b880024080bfdd0004908060087f61500005080660810f790005cc8006080004f030038802a08001df0189d4803018d6cc0016449b98000e08259610001948022080d99f00139880b41d91f000320800e7d01b8fc80ca03cf7800024198c4001e08004ff00be88801e080625f00089c806c0800f7f007ea4802a080233508de9080303886f000a80a9760002471c91800300348b80010791e08003208001a30175f4804c0a2e94003208ea8e100003880280801fa500397880d2080038b38cc1c8030,
  0x400a28000c08005cb005a00801e080281301ce6c80321764200004080028318469880740703f0001e0800161010144805408d46d1000034808881b2440188080040900acac826e0bca9003de08afd6500005480ae08005e72ba928801414dc1000244b2f7800941ea620000c3d261800240800e7d32b680800c08003730139f880b40806449004200802006ee40007847a550001c08000671f6cf8803801c7a8000c0805e45001310801e0802a9700517c8034060f84001e5100f0000c1ed878009e082646d00032c80060800fad03c310800c034558002a0886b090000a480160800eb1090d68801a081d1430000dc805a080098900edd0801e1a5874000c08042050147148042ca6eb8027c020c80052602e1340032080051b00475080c00805701007ff08006080bf7b00053c80640801993007ddc803008016a900389480e00858f1900002c80820445f8000c,
  0x800cb980f4008108080d343000db080d216f6bc049e08102fd005970805608005810396d4805420b204002e339d20002c1a198800040800d8d025500803808055ed000fd080240801bd100a118806408011830ca080802a04e3e400ec37f8a401900800515011b14802c7fddc4001653f970000e08002dd012dc4803c08079910040948036167810006648e72c013c08002d7023604800e080035b0098b081321b2704049e183950003a08455bd00003c803602b1d000780d3e6000061ecc9c00180803d3700207c800608078bf000618804408001b701e310805208006fb006d74801202d738008608001cf08e31c801c080008308000c702466d00723f10e0006c0808cf3005148804832e338012292b37c012a0692a0006e0b252c002406bf8400280803b2d042864800c08649df00003c8032074950000417422800ba083018b0000b4804e,
  0x8715540018587ae4006c1bea2400260800d8b0f83908090495e900396082cd3b0000f4806c17e0e4005e0a79d000861c748c00181b52e400940801619005a3c806808026b3000b1481b63d3550004808001fd05d7c0825c0f2088000608138c700011480549ba4d4002a08060cd002580805404fc08001a12b6b4001c0805cd1000bac8006025ce00030080035b3c5d00803c10129800300801dc508c2f8800e028e5c003a033cd8008005e948006c08001011e5e4082e808006fd00697081d808000fb080023303ef4101b20800509075bec8042269bd800a8124f48005299fd5c0036080062b04399880200800623032d98801835d878003a08001b70167648006ab0b88001e4aef8c002001dccc01e4080f5630001748014080364d000f4c801027c14400140831c0d0009c4800a080033d01b6c0806c1b3a3800b4,
  0x80229d0229848054118ffc00180d1504001608000e9015540801201a82c00020811501004ee880ae081ed19000644840208000591dd4b880820847c9b00003c80860800c5b03111881000804531004128800201d2fc0012191e00001270318c000a08005519dd80880d208242ef0001748054080884300f2f4801e5667c0001201b33c000e4e05000004086c9dd000048809608293e90001bc802c0804b31037f6c802a0474e0002208024fb027a5c80240815fa1000da48120080095f2a36e4818c0800d55003b7c811c0808ac100066480960a23ceb00000881780de978038a0894e79000114817a0805ffb00066080200800761016960801e08003f103f3bc80240204f40054080624100416c8046652578002cbbedd000160357b40014080014b0288d480401d7684004202f238001e08007bb53f8a4800e3d3de0004e25085c0058080b5670061bc8032c9c2500046,
  0x358f3800a408359d7000770806c08060850125988058080125302119880020ca9040012083df370005808082087114001406e8dc0004087fa4b000084803c0805a1f001b248002385af0004608001c9040adc8008080ad6500061c80960830dff0007b8802e080028d01f9ec803e3aecb0002898b020001e08007c3c3b874805a0329100230080576100217080760a8e7c00c01800005d8eafc81d60804b7702a50881fc0800773015480814a08004cf0fb46c804808003a120dec481c40803f8b00555480280811f8d00018c805cc6fecc0030080c93d000164800c080060d04c91c801e0302180012080770300074c8006080234500cea880400803f6701fa8880300800a31021e58811c08012c10095f080e20edf6c0036939de00194178828034c0803373019560800636156c00541230b4000808001b77628d4800a02c808006e080067905396c807c4016640014de0e6c0024,
  0x8000e308003cb06fec90090080055d062518801224167c000c08032770021bc80400e8af400321ce988000a08001a508001cf0113c5000c0800029080004f0a599d0048058e840042097d58000c0800df31db7d0800e08022ed003e24801208002f974abb0803a0801c4b002ae480d20cf46801b60800a670099b48104073c0c02340800dff00b69c8516080152b0c5050804202c204001e0802b3d0057d08004021528000e08007bb5728c480ac08004b1133d6480145cb37c001c080aca900087c803c0803a6700825c800e09d5a0002808001756ac7d0801e16fb24001208000432436f08030083316f000270800c11a64800440779900006080040f03834480240801afb01124c801c0802089036c0c807877760c002a080010d0230a0805a080153d000b048078080b91d0003fc81da042198027c0804115001950822808014d5012e408398165f10000c0a8242100000880061a0324001eae7c70001c,
  0x80139100d4c8829a093f440094080904f00771c807208012af001a58809e20937401d417155400a605e668002c080bb1f0031c0800c08006530101a8800408004b100d9e08090021d80004808dbd000300800ab59e53b0801e2e4ae4000eb0eb8800061ff33c013008324c50004a4802605528000360850287000044800a08010a32e8000803c08004c100a7e8802408000c1080015b16b8410072080148d0026c480260cb510020408008f5125708805208012b5032dfc801e08000bf015f1880b6023fa40082a09788038008173ff00243882c20ab8f4004e09766800060284f40002,
]

theorem S0 : RSFrame.seg 52999659000000 52999659997640 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414004104414004510004504504510510411551404514541500554504550414155151454151550511514411510450155455415555411514514414015554405505414450554514510404555555544555505155414514154455541550415555555515410511545515155515454455554555515555554414550554515551410554450555555555554511555555550515555555555555555551515555555555555554555555555555555555515555555555555454515555555555555551555555555555555555555555555555551515555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999658991808 0x0 D0 7580 = true := by decide +kernel

theorem F : RSFrame.finOK 52999659000000 52999660000000 52999659997640 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410414004104414004510004504504510510411551404514541500554504550414155151454151550511514411510450155455415555411514514414015554405505414450554514510404555555544555505155414514154455541550415555555515410511545515155515454455554555515555554414550554515551410554450555555555554511555555550515555555555555555551515555555555555554555555555555555555515555555555555454515555555555555551555555555555555555555555555555551515555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999659 * 1000000 ≤ n → n < 52999660 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999659000000 52999658991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999659 <= b) (hhi : b < 52999660) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999659 52999660 RSData.cov b hb hlo hhi
