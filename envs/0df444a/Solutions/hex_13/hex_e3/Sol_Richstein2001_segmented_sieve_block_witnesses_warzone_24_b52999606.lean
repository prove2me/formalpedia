-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999606
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:52.457631+00:00
-- url     : https://prove2.me/submissions/e55560ff-38e3-469a-885e-cf7ab56b9c70

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999606. Every even n in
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
  0x12dbcc0048080d12d000a8c801e08085a50011d080080800329183680807c0b13d80060080011b14bde88006073c140038057454000419de2c00628d958000123da3ec00169bb9b0009608008cb06f6b4809c0240e400320b4936d000008801008004d5043428808608040eb01cc9c806008174290004cc80222e1748002c08000e902086080483a5df002a65ff02c02641cd08c0402080006702f468800a185fc4002a039330002a0801d4b16a004801e0800209027cc0800e0800aab00d8bc8018313624000c0b8b27700000480280800251023b14804a041a38000408003df2002508030273b70001808068ef0175e0802603cb9c0088c8edac00203923bc004608003f12b1088802a0801e4f01ee0480560800fa1007b5880b808004cf7671d880621800011219fbc800a0800de7263310801e08006d90058d4801e08000e508001192c2c990044080be2500065095fc,
  0x8009f503b7e881320805f47002254834847e64c016c7492d4001e0801b0510daf0803208015650012f48036083c7b1000220802818a6b0004e08020ff01278c80200800c0b0137d480880e858400060dfe480008080010d029b78800a26fdb400120804d2f034350801208471290000fc80020800301051dd8806401ed20039002a3c0036c08011831082e880680807489006a58800c08069bb000580803a0b36f40026dd8c40000a0808bbb00030c80a20800a3101414880bc089501b000050801e08030fd00e2f48072080568f0036708010032eb00014080a6f70011f8811a412f9c0082080011b0b3190808c08000ad03ec18801e0802983000ae4803a08049e7004308805408003a9004260805a0802bcd0077f4802c0801d351a1a7c800a080142f04cec08020080006704718080840800529036ea8808401bd70043c025278008602eef403d2193b880004c41dc000060800029119a54806c,
  0x805441000b5c802234872000120837c4300021c806e09e3e0004001a0a000063b829c0014080038f007544807808047b100116c80160822ab7000090801a080032b00e174806408015b500354c800c080332501197c8008ad610400dc0803d85017a54803c080317f00eebc80067ed9b000140c8b48000a0801085002244801e0800c2f005dd881700807877000748808a0800e2703820c825008009c70222b48020032d94007e0de058054001bda8002204887c001e02440800060800fad1fba7480183b2a4c003e080091d01d3308072852d64004608000290800035078c01007208000df0f20648056979bb0005e08001af00b81480202801a400282b8504003c0bcafc000e8acd10005409a3d8006a8de70c005008101590007cc802e08000e30bb3c88014085a6eb000050808a3f7cdc00e2111d9801c806ef2800e0080187d0236c88108,
  0x9d0b24003e0817e33000a2880462d3264004e4c3230001408044c9016e88807e54b8c4002e0812ea7003ed0820080c4500046080e87900024c807e021eb801ec08047dd013290802608007ed0366ac803c08001a302096c8036082728d0000e080061db93400dc0800d3f00b3948066082e8b90000f080c23cde74005e0800aed00261080ce080083f01eb84814a08015c50071e0818008001c9060a6080ca08023290877bc8036079920001808029f3013530802c1a136800120800b4714ce5480160856c0f00004880380801391000f38823e080895100cffc823008034c900a324801e0f3140002e0d251c00d4765f340030080048b080058f00452d001e08003d10b4e2080225f69ac005010948400066292f000220800161030c0c800608000df29c6a0801e01e2c400607cedd400300893c9100002480060814b4b0003d88338d6c9a802a008174b50006c880c6080e95f00506c836c,
  0x80812f000210806c022218000c0809133001f8080420801d8901eabc8042080020900cca8800e0494740006021a30003a081732100039c809668c37000142d0b78003a04fe84003e82ef280058ca9428007a080640301855481fc02bc8c02163b1b10000e0f730c006030aa24002208071870109b080180ed480001e0807f610002dc80440236a4001203b258001608001150132cc809608013690a17c08014081c8e90002a88036027f14003a0854869000048802009cd7fb0000088094069930005a05169c005a080b6b10027188174080b5bb000180800e0800fa701f744800482e4bc001e0800287080033702ffa101b82b6a30026a0809e2d0001cc802211056800080801a69004108800c080089b001a50801c14cd180152171c2c0034080f517005d2480d43774d4018a0800089060ff080c85d11e000160e68d40030,
  0x525dd000ae08732d9000034801e0640d80010080abaf001db8804a0800ce51342cc80160800aab00523880180809de70001f88074029ec000100800259009ba0803008164ed00024080385af1d0002e0800a8b02871c801282d6d0007a049a5c000c080058f002f248028098225100000c807802f66400de080672700022881220801525001e4c8076080444b0027a883fe082159f00099483c4080644f001e9c800612ffd8003808066f5002558803029c5880018080351d000548802e218b2c0002080637d0011f8801623bfec002002af1400040800773006bc480240806b050015fc802608137d5000220809406b7d80048080118100d8488008100001f31c74880341ff9b000bc0801acf06fab8818404629001880800b1102f9e0811a63becc01ec090e3c00040879b07000174802408006cd00680483f208017e1109a2080361bc1c400040804067000b4c801a077f980004,
  0x800f0b0b584c809a08027c102268080440804dd7006a8880e4a7f990005e2a2eec0006081588002603fcbc006408099bf0002c48032085da2d00017081860800af32a802c809cb5b5cc0024080193313d0bc8022080083f0038a080302847c000620800b2304a18c80640801a23000a8c81040801b3100a49c81cc08098f50015cc80a217aab001320800ed503bd3c82360802b99035d808010080071f0a28a0802c0807a7d0002d880040801a4d00c60080a406aa7800462a1ddc020408008f50265a4800c080642b007b8480180803f8b0003e4800e24dcc00016080015b021f0c80b603f2d8008808006fbdde4b88032081da2300011c805a4738000066080002543376c80120800ce3026f308084082bd930000c881ae0802f6f003d2c80140800757025d14803a8ec530006e0800a670065b480063714f8031e5f8aa4003436f99c001a080e43100019080660800d1f0844e480d00801ca51076c481ca,
  0x804ac5001a3480320805ed9010c60801622effc000c2ecdc4000c057e1c0024080026b07b9e4801274f2c800200833a7300020880402ee6a8001a06197c0016b63aa800421c03d4003c08030bf01f67480182315c40060046f740002682f1800acc72390014c08010fd00a59883d81b62f80022080065b59e86c802a08002ef0094b0803c0808ed30083e8800e3541b400100805b19006474801a080011508001df0953a9000a080614b0003fc803c22b3fc000e021940002208001f73f56dc805a0aef18000c09cbd0008c08097930001b8801e0959fc034608052150010b080fc1d3328001207e78c002c08023f30027dc80240ad984001e08536c500008880160802c0f0035ac8036080008b0552c080260897c4900001c804c053ae4026408000b50d6c2c80c60806719024318802407f8c000e00803167023680804c92bea8001a,
  0x5f8584021e0801aab0f9d4081ec08010af01ca38806a1c2564006c0802fed0009e4803608003ad009c30803c08687fb000048813408011050987b08028080076108008f5001fe1000c08000673a88288026080052f0056cc801208010912bae48804c080ec1b000180800e20ba6c00b453c3ec020e080137b040b60800e0800251013d3c8024080d98100495480040894bd90000cc803c080332f00318c807e08013df018f008338aa81f00010081768100093082d81196c0002808007ed00a71080780800371045a80800608013f92a152480d462b22c00b808044a5003f24801a08f7c8001c080cd970003f0800c08072f5004128804a3c67f40040080e3ff00131480180866cd700009c80601157ac005c878354005a33b968005e08000a321efc48050080307900149c805e080017b07749080066c08c4002c080025907e8a4800402951400140803f9101975480160810cb70006f0801408035e702ed7880880801d9f0052f8808a,
  0x81819d00019480460807c4900678080500808a85006820800a080038b0a2a8c80240403d4022408020c300221c812008027b304973c808a0201b800b4080405d00548081380800233061c10807c083069d0006d8800608017950402cc8018080002b233bd4800e01a240004c0800089021df880b41272c001820801e89051b44819808a951300001c803c0784cc0016191ce800301273c8000c0800a7b033270800c63e17800660800029080011b154aad006c2395140014081fbaf0003bc800a0e2758001e082065d001674805a2903b8003014d1380168063d0800c22d3884002408007c30165bc80160800d556b3160800608252cb0008c4801808043af0051b480140dd52400600808d91000ff481260800a570024b081ea1fe90c006e080043f3acac080660cedd4001c080122b0065c4806008093d7000dbc801e08006110ba6c080061637f4000608004550085988048709bd8004e,
  0x8003130051d8835008001c1226bf884c0c325680108080006708000f11392a90032084a873000124801e080008b10ba48801604343400300246fc001a27f7580024080cc890013d080180805e130016c08046145af4005a08010fd023d008090d3d760000255bdac001059202c002a158fb8002a0800af378309c802c50c374001029b7f400862281d0005452565800240802f27076d20809a080368f00069c80440801bc5001054828e080082347b0e881da56771c017808001df08002950118750260079b2c003a1b99f000fc3414d8002acf6774003011d42c00320819a0008a08009a9008764803a050bc80002025f6c013ec33628000c0350c00052080da5d0004148014025dec0034100bcc00b4124d3400120800119060c008012611afc003006e75401260800503006b70804e2e83e40044,
  0x44c5800600802ba5009fa8800808003ad030028809408044a1020c108030080033b005df08002080005908000d372af9d00160805abb01a5208006080018d0535ec804a01d7800010022c2000180346b0001408006c56792f8801c080048b006450808c0810ccd0002a8802212c45c003654a1b80084080d4e3007800802c08184df000148804c0800043107f70803e08013f3002914801053a41400421fc59000ae01b7bc04ec080027700bae482fc068804001e087836d000058801608004c1009714809211d3e8000c0bdb6000062cad0c0016080ca4b00034880800802b31005968803408006df0c5580802008006cd0020c0804201ab340040080157d00351c80080804c730082b4801215bf48005e0800ab54cf1ac80fc080348b01a4fc801228d310000215391c0018082cce300031c800426859c001a080e171000a408018058670001e0802b4b001a8c80a808003f1030304805e,
  0xd07d400720801ab1002498801cc9cb1000480801591039780806c08038cf001068803e43a95c003408004ff35ab348038080f7a50013c48082080708d0004b080180266a0006008002e36a4820821e0802c570b06b4801241e600001c08022a3025db88072120fe40210080c7d5003714833e397358007008004c1003c1880080764f8004808004ff04e20880f00803e33036a588046080276b027a4480ce5cce4000f00394600028501ed000060809749001c2c8018080469d006294802c02b12c000c0801fa517a2ec801c0829f2f00009c800c080019113452c8006a1e488004e08003e500f00c805c2c1adc004e082c2390002388010021438004a0aa31401c808151db0010ac86ea080aee3003580801e042584005a4f693000040218e8002a35c49c00120801727007950803e1f8ac4003a0800f0d0532e08014080636d0060388022080047f1e05948006,
  0xcc35c8034608002a52290a480060800133338ac0801805421000200800397a42190802e080094301b42c80140a96b400c60800d13012ec0800a080a6030001d480180802581016cd4806608000c7025830804a0dc73c03de100003d4850208006092ec11000034805802550c00202caeb40030a3766c005808002dd0094d480bc082006300007c816013248c024e080092300b180801245a0040046db693000363549fc0024afedec0048bcb77c0018021f240050085b6d30001ac80060800653006a9080360800859211b74807608001e7016d58800835a3b800f008024cd006248804070b34800f6080c1810004ec822808037a903639c805ad6276800320200d40070082eebf000aec80260800a7f004a18802a084dee100014c805ea6a53800d4080033d0be2d081860800e3b0cdfb481fe452798003608007611d2d14809cc33b9c003a08458090001b08032,
  0x80014b09bb80806e5234e400340804ded0008ac80c008012473320c48008097883100001480040800acf001e84800e06249800b8082a88026c08053ab000a40804c0801e2f129ac8816a0a1f96100001480044f3d04001a20a8c8003a080119b02fd84807408023ef02b5dc80e223e3f802fa82374c007808010870bca54800c0f852c00564c405000546b28980024080017fa3426080a8059630000613e6a4006c080b201000574802a0211b8001e027e24000a080013307e9d88012020874007e2ac79804fa18a37c001608002330095e880120800cb90012248002080c455000220809c08003470059d88004080206304eae08006080011b080017b07586500180801ebb0054e4801408074dd01bd4c801e0829c00018060bf0000c08049b50014c8809a081ad3b0008dc809c0800167227cac801e0803b3900159080140213b80058080ae490094f880c20806fe900048481ce,
  0x18d69000580ffae00368080033b06e5908040080015d0124b0801e080039706095480542c12dc000808172330010cc801c5f3364003202a100004c08005fb0055088086d7bd5c00f408e4ac034a0800293033b20803a080136d00231c8026080219506e6e0803a080092f02c0f4800208004a3239a38802a1f55e4003008000c5656b84804008005bf4b5b7480f008010af0ade8c80b4036924038c0800e2f085c54800608002832a3b98803408000d3080020b0682e1000223768c001e8e8560002a0505ac004204f8080046080008313455c802a0812cdf000c78806208009fd0055dc800a1aabd0006c0890b7b00010880189be90800aa0808fb7000454848a02a42000185124f00018080062302bb00800204052c002e0ca620002c08323ff000058800608003fb03c1cc802a080cbd100591880060800e7d025784800aa88988002c08053ef00a090808808084650076e080f0,
  0x80017f01a13080140b80d800700cfee800b408040df055260803001a7c00020b90680000a1d91b4001a08053f3023cc8811e030cfc017008002cf080031301704500060955f000540800d7900a56880de38e09c002208005e7019e48801820ab28001408008ad194ad0803003c5f0001c080def50006a880ea0c0f54001abd5e30002403f62800581e013800142858300034080043f01f8488068545dc8009c56b16002bc3b08980026081a34b0000ec80c077f75c011802ab1c02ea089f3af000028800a4d187c004e08597af000048801808002590f6b8880200ffb98007c0806485003a80806808006850053b080300800a630027b0800c1f59b8008208094090001bc80300800ae5155d9c8050090f4f9000014802a0809c0100b420802e0800a93117e1c805011a16c00b408016ed005494800a0802bbd00088880c057f648002c,
  0x157e30000e4e39ac004c080023b076ee48036080032905a330800897fd0000100806d99000c608036080e6390016148012080040900b130800208025f70250f480a608010c9009300805603f67c00360eaec80250065b0800147973e00022080084102de34807208be18010a0801c2d13226c80f6443c98049202bfac004e0810be5000968800c08000fb08b4208016091194006e0800337022e8880a006dbd8001e59bb9c002a01ac58001408001c9068a20802208023a7019524801e0d3320001e08097b7003774803831e71c000443cfa4000c229a34007808ceec001208001f34a4240803c080481d0004f880023582d400be081773b001d88800c08f073100003080300800cb909e7f0803e08006df006f4c81ce0804a2300bd28807208008f900b63c80c4a7418c034e081b3d90000f081f2561714004a080094f0472a8807808808a5000128801c,
  0x8020770371f48026080092b013f008054084bc7d000178801c08005db00492080a26a8f6c000c047e5c0036080975d001218802408003e502d390804e0801b7f079ca4808a163e6000900bebc000ae0f5a6c000e0800b6500de6881203090f8000c0808261000290802805496003181ea2f0000e5479cc00ea081c1710013008030080191b001ae080162b2624004e0800251137ec880a823dd980018041c88001207f74c006208017770519108034193818017c035a700214080048b00664880080800b99a19ac880a208009c704480c80420800d2d006250800608005fb0044a480240867a17000244800a08019b516726880e6d64ffc002a08015410f00e8800608011152973648010080fdc90024fc8074080002908001b708d8750046080094d8589788012081def100039c806e1f1db8029a1687540210080065b15e6ec8028082337d0002f4803e0800b151f89c8802801eaf80024,
  0x80d169004d08826a026e3c005e383d18001208002cf005a3c8084054b9400121426980062081230d002e3480160800a7f00160880081203f800540811c9b0008b08016071ae4000e1387b8005a0f4e2c010063cd14001813a6040104080047f02674c80cc1b7f7c03a00ce70c006e080360701f5b8807c08002330800449018b1100060800089080011b03fcb500a80800e1d004a1c800c093676b00003c82de08964b700008080300597a00066081c4c009a0289e0000608290570005f480240800eed2fff9480121dd4f80050080071f00e6088004080055d53a90080140801f01022018801605115c0018080008302a3fc800e08027b301a120806044b3a0002808cb6a700003080de080002b08001c10fcc2500960800095080013d01c909004e0c072c0104080943f00098c831808004690099348126080662900180881fe0800de77c33fc80d808035ef0058ac800a0800089106b488002080079f01cabc801c,
  0x8000b5080015d028d11009c080031d00ade8811a16c56c00ba080ef71002af080321d627c011eb646f00302275e7c005e67c17000c00808d5b0002d0800808000b308001c9164a8100042a1a8800200805c09001ca8804c08015671d3b208008080adf900413080180811abb001c6080124aa22c00300c58e400660336d004300ea0f0001a0802a4f0055ac80a6080166d2fba1080d8080004f08000c7063d81003c027678005a080bec000210975000063d567c002e08006f1029cb880602099280032082dd03000334803008007c30085b4801e0803067004b0880360806be100022480ac85443c01701874cc022c0806bdb006d2c80360802d65000540814c15bdf8007e07419400044938cc001e0800df302f178806201e8e402f8022bcc0032100006705ff30803a15cc3c000e083d6330003408024d65f88001c0824b69000240802414c2c800b0,
  0xc697890000048022a54a7000142c2e88000c080296f00311080580febe0001404eba8001608000bf01fa04802a0a7b38008c080048b006ca08052080022d022be4806023c5bc005c0800acf345394801e14b858001c046b90004a1c8b54002465cd0400306bcecc002e0298980050080012508002e7018d29000a08b9953000024809008025cf0065ac802c080136900d2ac806408ac9c00080800137093b0c800a5bb120007208018d70366fc816e080024b739ce08276083028d0001a481020809145000cf08338080007f0800101023441002a06e6740024080797300260c801208005e700958080720587ec001c08024dd01efb4805c0871545000034808a08036bb05b0b88162085c3a100021480060dd518007c080020b0aa3d0801801e060000208046330017fc80040801981003564800e02c398004634a00400600fcedc0054080151700644480b0085230900003481ea,
  0x42f5340114ddd3fc03a80801c2b0015fc80800b9311b000004816808000c7080011508194d003a0802e85056568802a42c99c00060371e800963a5594006e0801273001b2080340ccd080008c8e328009c081395d0037d080900825361000110800408185170005e8804407abc00036080134f005d2c800608cca8002a7eb4bc001c08001e7055794809e33f280004c25c7e802ac080483101839082700800a810fd59083fe66383c0046b2dda8001408000c71a6e008030082ea5100052080600afee000221349dc00780811953003c0c809e080d2110063b08018d5fc4000600800df309718080280cfd5000080806a93000c20800c093e853000028800a11aa44000802953400040800aa901e23480120801105006c4880121753ec00f60801c33036d98800802ade800e43a10b001a803288001b808000a3080087101f691056e6693540050,
  0x8011ab050a84801208014b70023b8801a0800be199da74800a080016103dce0802002c56000160803ea1004d34807a0802add02bd80802e083876d000564800208068c50045a080522bacac00a40800425011da4819e060cf800a602748c0024a086540068903e44002e080bd9b001d28802408000ad08001750e9071007a081ac0b00038c804213a90800e808000a331369880807b9d4801ba080090701352483ec080085d0a2194808207f9f80038089ac87000028803637b64c00220764b80078084378700040880600800827168df880740801a4d01f220804e04e58c001e05cb78000a02ea34001a05ab80002408002b3241238805406dc30009c08005db55a0c8807c0839949000420800808000830c90b08016080005908000d31ac5ed006c081f7870001d4802a06f828008608001f704eae4801e17123000165032140054080289f00204c80600805fb300b69481d608023ef0084d08016,
  0x78ab540002080e6d5000148801c08000b5080020b015451003637a6dc001a056bd000160802c9f0035c480240465cc000e0809df10001c0807612ebd401620804511001d7080240800565009fd8817a28ff5c022a080008901a48083780807c070045b0803608005bf046e14801cdc0284001e0800aed00b5b080440803e0f01713880483c7168009408505e70002d080440253b8004c0800dcd0e47b08080028610000a08001bb023754803808016d902324c802a08044450007a8802a0920ebf00001c80582fec5c000c14e14c006008014e317b35c8006081068d000390800e0800eb9002cb4809ade05400044080aac9000898802a588a0c00645fe0a4008c1b4d4400606da8fc000a0802c77017370803c080062b6e03588186194dfc03e01b565c014208000b308000f101f759000c081c2c7000090804a08002f500534481141d47e4001ec950d8001e08002b3627c2c8028,
  0x5db380142ca4dfc000c1aa4a4003c08000e90261fc806c08023ef0361748006109920003c0800e573b9898802008002951f952880900811eab0003b88004083b4b90000c0810a08023290a250c8018080da3f000b44800a41a4f800ce02b36c040c128c34009e08421a90000688064085ea1d000030823c081128001c084bd63000180801410df0800540a3673700001080600800ec301dd508028089e20001e08023270110048042082913d0000608008080a459003b90801e620e3c00a608009fd00e2088072080156500e514802a0b9c70000808002e3dd7500801c081e34f000348805408006f7a04ca0826c0802519003088820408002cf3f28c0825839a2b002fa080067f0030dc8028059fdc0026080002f080010159b001001c080003d0849a880960815ffb002ed4801e08054490086a0805408151970007c8800c9ab120002c09218800640805ad3029580800e072f5c000c0802777027dac8010,
  0x800419290b0c808a7acb40005a0800cf700f5248030a4c93c0022080035b004ae8808a1304dc00020801a21018430800a08092f300dadc80420800c07013d58802c08001010800287011ae10072049544000a4394e8002c080141b003f1080de0800c2f001a1480120807f63001ab080dc0804f63012978803c0800ac1023700800c0800a6f001968801a08016ed00169480cc0806b2d01e5d480f611d9100108080f82100022082700801c33003140821c080003d080004f1230c9002e0e439c00080802e85060f8c801c1938cc008c0801a7d007a6c82ce080092f0a8e70801880b080002a1164cc0030080136704f49480269f6c8000041eb4480012080955700171c801a08024d900f4a0802802ea70000c04ada8000e1a1d1c002208082330002e880360acb83100000c804808001e775ed6c81340806ceb006eec818c25450c019e3bc7a001f60b5fd4008a025e600020087c200024,
  0x806db10036788026be1b94000a080009d01f6f880080802353020018803408073bd00078080120b0ebc004a2f7fb800d24b26e40088080002f08002391401b5005608013870d59288018080553d0220288072448ce4008808000a703039c801408008c300de74802e19224001da10c71c037208000490a3638813a0f8d14000405352c007a0801c4b01e668803c0800ad98cec40805808167d70020708024028248002c080025957b1708084bedd680028080064192c688802c526e40001208025cf05c9bc8058220ca400d4c11aac003a08008ad6fad10802a46b21c0122038dc800640802ce10027f081ec0a0f38006c08054eb00054080144291d8000c080079d1d0500802408012cd02be588078025b9800780801a3501470880a0080b7cb00025880200804dcf00366885981a40a8002c0911b0003c0800de5055478802e04af1c000e099b4d50000208006,
  0x80028108003f5006fa90024b16570001e080040f00576c800e11cc08003a080068501dcc4801403f44c0082081d37d00187880ba026694000224770000161e327c001408000f11a48ec80161b1f80000e08223ed0000d480340280140026058a9000520801c33001554800c2eb69c000c0b05d4002408bd05500003c803e01e38800820c4bb4030208167f900149080ac0801c4f00ca9880140800407003c10803a1ca5bc000620c6700018050e20030262767400c60801edd0d01b08012573b5c000a03b4a800180df068001a10c67c002e2f01a8002c01a200001e0800a1f021e0c800a027210009c09f102d000018801a3361fc01483410640006093392d00001880861f3ffc00ac08012c101c94481d09fa2bc017893d1f400aa080020b080024100bfe100e808005cb004cb0810a0818efb0000ec8112,
  0xa1a128000a0a5c54004808002a501a25c803c08000f108001c901f02d00260800cf7557ae080540801a3f03db38802e02310c003659b590007a39da2c0030109684015a080484700049883720cb214001e0803871000438800c4b3510003c0800f5b0081a8803801d3d8002808034810102a8801a08016972e1974824a080018d08002cf00b31100e4080006508000c521a1e90096066444012c080010f1cbdec800e0b76ded00000880480242f80036080090512b99c80286d40c4000e0c23e000f60801979003ff4803c168bd4000408001fd00a02c8096080a39f000f1880200230080036b219ec006008001df01f1fc80880800dff110c4c805a0804ce700340880aa0bf2fc000c2ef67c0078788d34001609087001a0532690005408005990f61b8803a351e4c03686efeb404202d46dc002208000bf08001070a1a61005a0d8c3c000e08051250080f0804c,
  0x439d4004801aa8400b42a60cc001a080855d011da0801677f064000608b35b7000048800e0818c9b0001c480060d47400010d5bee0003c08012b90130688042049c8c0066080085d020dd88056033a2400521073b8002c45fc700010082a983000690802a0807b5f016c8c801208011c30091c880800800c6120e7a8803c08024cd012460805e22f914003201bc80000a0806a93003a8c8020080546b00e71c8022780dc800b00206a8001211326401de233868004408025b10027e08010082ed3900030080360800241059bbc8006080030500d2d88096080051101044c8090280a9403ec0245bc036408080cb0015cc80081df1c4000c08006df0a85d48012082fe970001708016084375f00003c8096083a18000c0800d3d66a8608050080006108001cf04ff41002e08010875824bc805070502c000a4eba90000208000e5069bcc800427a854000e,
  0x8000710aa49c8002064288002e08083ff000aa48002080006d2de6c880042476200038720fb00070080125f006990800818dd000066038b0c005208094a5000750811c0804d8d003a88801608023510858cc804a0800e7100210881980807ebb0005f880d00800115080023902e8d905ca0949d7d00000c80020bffb0000a8eb72c003c243b1c003801bb84005201d610002008018710033d080420800eb9378994801608003b9040e60814a01dacc001eb380500008055640001208da94000c048ddc00220802ab90033c0804467bc8800160804e0b001584804a08428c5000038804208d10d700005c80540828f31000554803c08002f9018154800a73b6c0000206d18c005a01de4800180802cb70006c88082080c3130028ec80080800c913513048016080274d0058f8808603b5b4003408000590ea024800e0803ae50026a8859496c320033c08005fb4f3328808e,
  0x80064729cad4803008003df01a354804216bbc0001e3a967c001e0800b89015e48801e64700c033403dc14005a15129000240800a9705e308806eb775640252080071f054cf881980e5cd800ca6b082c001e0938e8002c08000e90b0ab08034a98dc8008408313b500036080985ae0f0005808000d304680080268e27cc003408085a5008a9c80080cd5dc0052b1ac680026090be87000014802207a68800240801df50b7fc080300802ba5000c60800e080035f2353f4811ed9ea98038a48f834001a339dc0057001d9e00064080472f0089b8802408013f90e54d0802045cc700012d87144001e070ab0000408316790008b880505d80c8003c08044fb004030804c07d4780006088271d0000cc800e55f630002a080305b0009ec80280856ec001e0808957011850804e0824e81000a5c803c08005511138748048,
  0x1b7000028080015d097050800eb59214002a0808891006040809a048dd4001a87cff8044a0800955018c8c801e08051230049788016081ff9d000834805008067df00062c820a315278002808014a10286f8803008023e3003408800808e20800282b1958001402cef0002808002ab08003fb00f421002a1806b40054080041900b22c80e49e50bc006c08000678644bc802c1c6a5c00400803ec5006f9c802445a584001a08002391036f080120853ef70000ac8004448cec00120c5b20000297457c004e08001d3080047f0170c1007807db90003408042b5005358817c14f1d002bc3f0258002a0801fd30012e480782a0a5c01c20803ff104653080300800095080013304e6f1006c081cde90009d8805a1b12b4008a02e650000208003a187c63480301e9fa4007808021850015ec803408002cf08d75c8002080fd970001f080b21cef6c01e0080092f0035ac8014,
  0x80b393000de0804e02bf74000608018ad073428811c273280034802e75001b008002d7019f70803c0802141096428801cb4c7e0004e081212b00201c805017bc04000c459af40034552c3c001206e100001443dfd8001676fe0c002c08849d300005c8070083363100030c80300800a5700df44802428b4d40050086460700005c806a0648480068123958009c01e91002bc0800907184ea883cc08060df01c44080320827257000184806c5876a4001217f1a000100714c000442718b80084080013d0800355010eb10030080014b08005bf0124f10010498ab0002408007510028f8803008020e7011e088168080108705059881141c11900002080017b080018d02f4a5000402a62400380804b5900242c800c5ac8540082c737b8000211cd7400fa0804739001c80802608002954120cc805a1d5180007008012af011ca08044163b58000c,
  0x801d1b0009f0802003c8900082080003b09b2ec81620804d2900058881b24e781400c420111400ce081041b0001c082b80803dcf005d70801c080683b0004c880180800a75075fd8803c080058100cdb0801208006df2368748044080303b00083c80160803067000d98800e0808e630040648012080a4c3003b08810c0279c0001208003f502d5f4801a08031c3000ab88072080376100629c809a07353001ec4028b8000808017b3020ea8805a057c5c015a08002951c4280819a080dd0f0009948294081824d0017b480a0021a2c002a9bdb10008a080d685000414807e080092f009480803205038c001008009c702f364800e080422f03aee0804c4a233800120804ac300036c80360800c0b003a68801e080fda90007ec804408002a106ff0480d20315b0000a08746b100003c8072081e26b000108808c2705c0023e080658f000624800e081a5330000b88012080127d00bcd480780970cc008e080018d08004cd0136f9000c,
  0x802afb001f68800e12e9e4016659cd90003c0306780272080014b01c1bc808208d6ead000030828a1628cc00a20800683787be8805a0801d690488b480488d817c001c5aaf8c00362b047000441f356800c008003fd0048c8800a260ae400260838fcf00041880581572780032080015b0485bc80120828085000110802204d3f4034e0e8fb0002408086a5000c18805677603c005292e30800e4080004308001a3285ff1000e15373c000a5b32600056080dc6100026c80040e4d44001a02a2d8001e0801a2f00ba04804e3789a0003c08040910036e880486b5738006611210c00e41619e4020208000891afdc081a4023cb8004285b63c001808007bb21885c804428e82c005a06143800961c9cdc0028083279d0000e480020800b2300330880240804a1d0017c080520805e2700108c804403affc0322,
  0x8007d31bb450807c080026907a118802408d71cb000030805a861d440006657ed0000e08072d7002b0480a8080188f0cd2a480be202818003c035eb000de080b9b7000ccc80143b0b9c01da0534e801ea406a7c00fe074eb8007601a874040a2adb58004e10b9bc00a205b07800360801ce10019fc80160800f250011d0804804cf800008080012508002f50266b10046080078d0032dc806e0803bb90030e88016327d44005a08000b308001b1015379002a084de3d00009c80129485700008080326b02b2a0805e03aca40030084a6cf0001bc80441709e400ea3e69c8003c2f94d0004e4729fc015a080016f291ba080060800c5b00630c8038050dac0076801258002408004cd0094b080121f8d2c00120805b490003488044026e60000c0800b1b006f6880640800f5b21de0080c608001fd12d134807a02a5800016081dcad000234804e,
  0x800209c1a100801a080148d00607c80161a88600020031ca000240386f8021608b816b0000348046c322e0006e0d7c9c002e08002230072d8801e1e300c006608000e50469e080f25996fc009008004a30800599005535010801b5cc003a5f7a08008a080023908003a900d65d00020801c2b007a80805e02b134006c08007610274bc8030024c0c002a08001b7046e4880140803029001a3080fa08005ab026f64833c080138b02ea04808c0800c8901e3d4801c509d3c00420802beb01b5108014080205100542880404c79e8003e1f2f340022557988003808097510001b8801c08020c302b4408078080002f08001850bb411012e0d8bbc00ac10000fb01bcb48110080026900757c804c0800a7500c2c480720800481014e80827c039fa800320804e19004a24800c24b9bc0046080174104f980802027bd40000aa5426c001e08000d308003a102097100080ea4a000300803bd101d3808018,
  0x8000e9088df480605fb8b40252080c697000720801a0829d4d0002cc801072822c00b0044aac000a20401800022b9894000c08005770292f4800a0801b731c7478806808030710050d8800c08060650058c0800a071214005c0d255c0034359d0c007813a184000808003710faf84801e0829c9f000070800c06ba280006023f140040826794017c080686b00c25c850808003ad008e14803012f87c007a58319000460800b891e110480380807ca300029c80780800cbb0067e4809a97c590002a09c55dd00000c80187145f4000e08023e3043db0818409472800d2db548400f208003a108007cd0053010006080a5f700226c8022082ebd9000450802608019cf07d10480183f48a40022048570004a021cf40030080093500d64c80660801597008770805208133bd002afc80140800c9500381484cc4363740008024a7c005a08010b1272e288004,
  0x800fa1002f84810e08000b5185020802a39d84c00400800a6101b48c81fa1c8718004021625800c2067f6c00820a6f50004209db36900000c82fc0801aab005d8c806083384c000a080002bb52000800c0856e7f000258803c080071f0ca5308044080434f0018b88060050f48004649e4740092089c53300002880a2090986500004480280801a3f17499c80e408001191483a4836e08038470301c08006033fdc000a0a7e2000302d9840009608017d506b07c80260800de5002968806408019a3002580802c080214f0319d8801207a614000a080793f003090809e08018c70009ec80367a0168000a082e1270001bc805a083e9a70001808018080035f0b3670807ac3547400b208000c101285880140802905000d10808201b534001a29d0f800220802173018a8c80c808058b500813481ae46132803384ea118004c080bd8f000ae0800608130450002348090085eeb90000848018,
  0x224ac002a0806e45003c30803eaea0e4004c08012731629fc8032aedeb800300ac4db7000008801e73f88c000c080a4ed001c0c8022b821e0002408006ad647aa88030080028761a5c880c0080044955ed0880440875fd10000d0821c01d8d801c6173e2c003e7cca3000100800ceb1e00f0802c0800557d1867880122b924400103385d40024080645d0005f4808608001cd080030500ae2100360800851006d84811a0802f5101d180809a083f85f0000fc82c60802653010fc0815008002cf025de0802e0803d3f018b64801e08137350022388090041658006c182bb000666d5edc000e0610d8001608005d50d97c4803683cfd000540bed580138555e880212176eac0030db1c040022083850002a019f74004e2265c000e608004fd00c8fc802413d17c0040088ef1f0000fc810e081f2df0000908002088208d00002c8024080051101976c8084,
  0xb4b58001424e4200070082140004e081079500023481aa080006d0800827030c31000e86a9040022080ad6500027083728cd05402b808000a70363e481080800a8500921c80740806dc100224c801208009d9451d00802208012710b70b480449a81340004080164503b5448042080006b0c6318800e11eaec001e0800b1b002890809c37a618001e080ff4d001504801212dfd8000416cd10000808001f794f520806c085348001e080114707ac84800c0806a6700166c801208003fd03a19080280801ab11ce60080380c1ff0001e09da0c004c080038f004e0c8008080b03f0012bc80420800cbb00590880180cc2c800f008caf81000058800606cf4c00420800a75001928800a6cf624007a0812f0500278080be08007cd5329bc829634bed8002408001d3064910805a228cec005a080064d00a118805a68c5cc021c08000470800185089ef5030a080648d002478802408296b9000060807e,
  0x8006fd05b0bc802608000250800049617b0100044f2768004e0800d1300195c809c0cdf5c032008004250050a4816808305150008ec80160d19e800320818b4d001e14801e0801393004768800a02079c000c3a7c4c00027b3d28009a3c48fc000604e7f80014041e3000643630d800b408004cf08005a7002e8100620fb4d40064081a57f000a5c808a08001330a6fe0804a708404008208000e5050148829c93d43000a60804193004eb48158080146f04a6e4849e080085900ae98803a8c016c005a080013908001bb067a11003c04357800125e08e40012081dd13001830800e0800bcf2c31448042080001f111cb08006080083f012dac8024080544100071c801c080048b019fbc8048437934003218925000046521b8001e08002830396b480180244bc0020626a740016080081500eeb0801e0803335000e348024080121f01029c807e08017e1019110804a037aec000a,
  0x800067080022302b19d001c83666400060c75a8001203228c00380810f6100070480064d9d98001008079b7000618804e636e340002080a2a9000c08801e0828bd70001f48040080015b00f17480240808bfd000a8c808408007b501f77c804e0800175103b008014203c08003408006a1003990803008020ab002c10803e083c1c900004c80060d3d08000a0ae96c03085fd97c006008015290c9e3c812a01a0100218d28aa00006d66b2c0022085481d0000308038080b8b7001d60805208010c100c14480260807c310005f080f40804e19001fc882300803b890003f8805e0800fbb036ef480060801a890010208044080023b00c188806c080118d19f000801c0766c80024d7ce800008099eb000703dd370001204c97400a81a4f3c007a080467b000a4881b6080058120545480d0080090500b634807208008230112c88048080f93b003b5880680800c6d0247a881ba0255e4000c,
  0x693f0c00866aa218004c178770008437b9d8006608383a7000054800608080030002d080cc0800b11278fe8806e76f18c001008013d9019bcc8026080017b0104b080400800be10061508422080132d0a00b4805809ddaf700000c800e086c1ed00004081b00ab3a000f40fc948026c08006fb5ac160802a465424001c081cd9b00093c803e4d59b8003639a304000a03cd08000619071c0012092808002008002c502a148800a8e8744003c080178d0037148072125178002c081a453000ee0801e080120d000df4800a01b69000020804bad001324801e080283d028af080660fa96c006605523804f6080b25b00528c804408218b7000964847a08013f31115508016051d740062084ba3f0002608042081576d0002b4804c1e0b7c003e08018550033e88010034ab80036080033b1c54ec802608000e908002e301d65100701d61f000440373e8001e,
  0x2031180036080009508000e506696d0090080026908006ad00bb15000c399c0c0044080b885000454803407ac4c000805c284006001c684001e175528004035f808000e0268c4002e0801105077be0800601e9b4001e0800443003ac88012080109d008f94801203ca500020080e01d002b1080ee030a5c008008082df00733481547f890c00660823869000f00827e080138100daa484a27cddc000068a2e74004811280c00441806dc000a362478003208dd3cb00001480040801931000954801408003554ea6348004679d1c0024080019900b8148092080006108000c108b881401c0801ec1021dc8805c0814e09000af0801e169e14000c0819f97000134803411ff4c000e080009d05a36880cc0615a0016e2d4fcc00a609e93ef0000188024022bf0003c01a478002009c3909000008804e0800a8501ad4c80fc080103d53df4c802e08008696cc3d8802a,
  0x46564c00ca0856425000078804a080616f0003dc8012ccd960004c0800b8920fb38800c236c70000e3d112c006c0800e351c9514804604e81000120800d811e32dc808a0800f0d002ad880320273c4001608001af07aaa88002081ac5d0009ac800c242ccc000a489318003c08062e9000c00801a08014d50020bc800c0800a4900f2ec8048172594007c08004cd2b8b648092084728025835ee2802021222a400d408197750006a480d00800137080015b0e499d007a08000e3025c8880d6080306700488480b4063954005a8a89d0002408006830027d8804457398000062489ec006c085bcff0002cc80ee08190f30003c0801e080002b126ccc80141a6a94004e08020770036408010080085301f320801808000e9026010803e3acfdc0016163788008408000c701b24082fc0283a8007e08029f3003fa48006080004333e140828e241234013208046810042408244,
  0x29fcb0026408003b9009d288012057cbc051c08090730001f481ea039828000c4d19000024080092f03b658805613c87c001c0dfbb400660805dd7004698800e31e6940022037d58000c080009d08000ad280bf1006008000712c637080081e49400028058d10003e080191b01322c80120800a31010610804c0800419003e288014080025f0084b0801c04b3a80044651e90023402b768000407d16005f00800463004300806a0802141001884804e0808e8d004590802056f23000060804bcb01a5cc800a08075bb0004b08050080094f0064f08058037020000c0d45f8003e025b7c0024080396b0068b480102ee06c00120802d4d0008408062075db400120800b1b0032f8803c0219a0000a02b4040006d9a7c0001801e51000240260b800300802f45050ef8802411e92000786a0650002a0802be7020ae480f8,
  0x80169300a060801008004271479c0802a080023b0113648110080042506fe54804c1cf824009c08047a5004a94804a3553d8001009921b700001880560800c5f01e1cc802208b4b2f000018806c1aa300047c3a8388006408048f70003c0801e082cd9100012c8084081964900108c812c0bc79c005c08005815c084c80280b7d8c002608065a50010d080780800c112147e0806008122c900052080280d2570004a020504004250838800460839edd0001bc805a1676e8000216617400360805c8700072881a80801c3301e82885c408008710513308012085fec001e080134f09357080020804d9b0241f480420a42b800122059e40052080058f039300801808001750131d0801a0655cc001e0800eed16f3a08046080da0b0001a4803c08000a3037c448026086c41b000070800c080011b00f0c88036080cd9f0005bc80960287e00006081f09300044c80120800985bfa710805e080561702f3c48032,
  0x8005db4307f4801e08030a3016200804a08045ad02732c859803e49c0240080033508e40480680800fa300a31c80100203dc002a0ab8b800422ee2ac00020800359004790801e080022d558df48004080f071000324800e080015d018a9080a208026ef000ab480729cb108007e08fa16500001480a0b9dc3c010e0bd8d0001e11100c0002023f30004205e19c000a080adff000198801e2d45b40066080b501000870802c0800a1f6a256880dc080316d00f7e082840a92c750000088004081406f001fb08044097700d000028805a080addb00033481f20370d0000a4e459c0060033f840038080413b000bcc808e0801069404eb08038064ae0003c0804ecd0006888150080048bc8310881aa17341400e408048a10074b4802e08008db0c303080240803a1503289880309e503800780800071b1ec88800208031610045748090081177f002c2c8046080be090089e88116081ed81000094801e,
  0x27e34000e08046030009a0804c08023ef03d068810405b54001fc89c688013a88018c004e021458002808000ef080024101114900c076b288003208006f73ebacc803008006a102ac4c801208002dd10750080480800f6b005f5080361a52bc00400a32fc001e319ff80078227aa801c80808ce3002bf880060802d1d00443480200804f250127e480a2051a78001801e568013603e00401ec068a9c03ea07b330003e27277c0072080b041003190801608041bf009bdc803608050710007c880060e75040014c3c0bc0084935204006077de5c00544ced4c00061ce488001651e58c000c08001a306528c800808663c001808000f152d2dc801202dca000124f423c0084043784006001c7540072080665b00025081140800821245308800c165fd00084081474f0003f880460bf2ec0060,
  0x7cd54001c080014b0318e481740806c7700357c808c0801615049e04811e080044308c970807a08001078c1fa480641a29bc005a51cfc0002a086641500015c8062080463d0051b8801e34de240004031554004208000a30385e0802a08018ad03ce1c85884b28440168341acc003808008cb003574801c057e4c00021000035a32980802408008bd3d1a5880040805d31001410802608f954b000044802e18c52800200ba4780012083785b0000bc801e1165280034a5f7800044055148005a0801d1b001f3481e4080139d000e1c802a081cfdf0000a882b83cade8004a081c05d00182c80642b998c000e080094d01354080100800097a61ca0801a07a51c003c77d7c40036080175d0a218880060825dc00be0ba180000e0640e40060068f9c00de080864100114880a808007f7005438832201bd74000c01c6440054062184000c,
  0xfd74c0030080628d00c8f480963a7df000b00800e5d098230815408001fd08002dd02bed90138080085912f9a8816808000b501add880c00800be927cdf880c601a694004a0800883016888802e08045f700f744803e0801c330089b0803cb9e6d800a208160b1000b7480ba5f7b2000720c5e465000004801210611800de08054a902707c800a8abe3802484c61780004118a10009c055bd800740813a03000b30807c1d5ed8005a65a8f4002407a85c002608007614483d0800a0804e850232d48008876acc0018080011b02dc7c802208004cd0051d880c208006bb055594813e080003d09bca8802202e95c013a080986b00058083e8081e3a900033080960a43f4002c08039bf0005a48070157b3c001e1a32b0001408005cf002d68803a03c72c0014080147100164c81b00800dd50131a4800a01c128002c036e80002a0800c6d00977c80641a232c0020,
  0x826f3500011880ee2136b4000e7ff8e000060800943107c2c80180801b250084f4800a08004fd7018b08030080048b007e90805c0801ff30006f880585a15180158080102124b908802e7e660c0044080436900b15c836a0800a7f002be082be0ea1d4029c0810b8300290c801208004a900bab880762fbadc00382fb76c002408f88a30000148040082d6c1000054800608174070007f8805c08000e30bc120800a26d834008c089d40b0000ac801e0800edb0c7c888010080049d021438807a0804eaf00b0cc801846d30c0022080d387002f1080c81556e002460804ab10023b482a62dbdf80096355b4400240ce3fc00a008012b32fbac480120800281025b90807a0829a71000374805865ab640002082523b000ef8815ca061500058759ea0005403661800420802e2d014604801e080009705a1688134080026b9c87b081180a89600036290ea400080800a971100bc8004,
  0x90e2dd0000548038080e525002e7c800a08028070108608002476284004e08000710841c0801608007270d9c5c806208000b34fbb90807008018070c4cb0802a080051b6894b4818e080018d0c4d00814808014d500a5f0820a0800617023184800808023350c171480220c229800a40c164000600800101d25600818c08037c9009808816c0800823004ad081a02bf430004e08084cd011924803608485b900036880480edf8800100253c8004e09440400060800dfd036870800e0f61f400180800a3900cc2c803a31c3b000540800b6f2a985880423fd6440012bf71200002080a0f100b464804e080002508001b1b8904101302b55a000bc082654f0001b885266a233c006869c394004c883c74015e08f50bf00005880040232b0000c0800239013098801a134354000a4533f0000c22414800e436a0b0002008019a9124190804662a5dc0014080341307abb48012,
  0x80018500a500815208139b50006d4816c0800b9b00519c807a0801c27003f10804e05a07c01180801b2f15941480a2080096b2d8580800e06925400220800599002e2080148441180024081abff0002b0806a08000b308001cd019375001a08005577dfde880400800aab011e0880421fdde401b60801a8910a89882a0093af80032194894000a25f080006e3fec9c00f0078d340004134c3400720800f53001cc8806808009d9003c0882920806b0500102c8020c9c94c01360800653012ee8802a080598900042c809c080059303861c800c080177b0423cc801a08144730018e0802e080544101215c801408095b1000ebc801250171800120292ac000c041f84009c0804d83001ae480d801dbcc027a108c60023c100000b3a0a988130081cbc5000558815808028d5001ef88028080007103f528803c41a3300084346368000801a948002e08002f5013b248026188db00016,
  0x87da5000900803a1f008ff080060800305005d1c80b408f80c000a379c0800420800e3b02556c806611efc80062160f94008a08022910d4360802a0800dd305143c80ae190790001808006bb03e900853e0801e4f062c64802c10e2d400600805341002594801c0262440006786318001425630000040823ffb0007388014083b1f10000d0802ea81884010e0905580068080033d0132f881306cb478029608011c30032ec802e08058ab003de0800e0802ff9043b4c802e03a098001408004ff00730080ac0800377006348802008004070b9608803047bdf8001c08016bd00573080b6b8d66c003008013df0072ec803a0800043080006d08991100060801d9f1a1414805a3779d000382af3a0031008003f503c540801a2d4d6c004034b12c0044080c9170031848070080d2470054cc806e39a358017a07687400640801025005724802405727c00a2,
  0x589d400360800f25029bc880360801813003024807e089fca30000308038080001d11aa608054511b680142080055705a7bc804a080031d00a8e080a808002e71175f0803a0808edb00f5dc825a080085f019fb8804225819400780b2b5c0028080047f003ec480ae287da800385afb48002a08010b10020e4802a085ea630000b08016080382100b91c801e080049d0eb6c8804e0ad1b40060080077300255c800e07505001fe565064019802ae2c008a08005c901c6d08052080078b010c5c8050032d5c00223ee8a80018080015b0e32f880de0813649000294800e0808acb00098082f80801a6b0043b08012080187d08accc8030080774100371480ae08026b30b92b0802495aee8004408000610800137442061001602a684001812d524004208000490800347035701006208010790c8584804c080015d014cac80120800959002e8080ba08016eb0e868c80c80758ec013608211b1000450800c08001b70109c880a4,
  0x80bee5007334801209340bf0000288004d02d8000f008000590d2a20800e080d3c9002bb480100800ffb01f704809c08000c134740c819209eb6800a20803c8900069c805001bc8c008a08006c5006eb08010080d1870001b080f20802197025cc4812a0f9978031a08017c90028ac80be08034570089288146659ee400280809e47008f048066081cd6f0001e0800e07561c005a08806810000b0802873fa40004208019cf0010a48008080675b000524802a080013301079880820d5804001814901c004a0800d3d0015b0814a0800305044a8c804c08bb540036080044f00343880365d2db400060800ab521888080181a48100224080151f01065882080892497000078803208004e104c52c807c08760e500006c80620801c0901d63880480293f8001e080059f029a14801c0801d7b0e6a548062082fde9000050801c041e08003803ed88034c080037708003d7006f31004a080049d014b34804c0805afb01e3e48060,
  0x80085d021430800a08001cf0b877c8020332314001e0575e0004c0800ffd01a98880062aaf5c000e0d8ee0005e08000830426cc80126441000054258c480122080bb3d001ebc82162891a801181e5b9801921223ac005c0c57a4018c08000b5066374809056aefc004808001370b191c81542ad74c00d8637fa400a208001f308002590117a900126b900400860803b53049e288028043908006ccd48e0001e080089f1fba1480740804ed1002644804c08089b900b094805608002830377a8814ab0809c022608013f9036fd88002080bf4d000f44802e073548003c02e50000200800cbb002440804e08066eb00106c80100800a9700240c8036082135b00064880c2269d1c001c08030a904ddb4810e08003b300a1408102156c84004a080395b0080f8817408004eb00f5c0813008001c946c920813a080c3cb0001c481560c4840006a17b1dc0020,
  0x2e11400e2080232912d980801e08007e10112d4801a0805ae50087b08058633360002a0800049054aa480b0080092f01d90c801208001d30800593008bb9005e08021b50108cc8012080049300aa28801835092800720807d6300e274801e4aa7980050136fe8000a27a7c4002008002f5208dd4805a080036d2788f0802807dfa000480804e67015990818c08161d7000a0880b0028c4800947603b00030080002908002593d6711000e0203d4000608002b300575880540800283080033b030d01005e0802ab90a7f7c8036697e78006e0372ac004e082e5250000a080040476880108083c0df000408803c0f0f900002067034001eb5bfd000940805b87002bf880ce0804bf1001ed4822c01f6bc00440912f7300004c85aa7d8f0800020805eb700687480a8080028101276c80040404f400060275d0005a02025c001809f62400560801b2501d260802208006fb0926dc8116,
  0x35520003642ae2400080802c7703abf48016a7b87800741b9e5000281a61c0000214f4d4002808001f3020b44801e713850001e080e53700036c8006081ea390009a8803609b56c300000c801e0803419074ac0804803e97000303cae90006008002570ac470809808368ed000320800a0800d2d002364803009eb440002080213504fb288084646ba0001608008e96deb1c800613fd580014026980013008008a5b11860815208043af002bc480ee0803afd05e92081ca33adb4004c01f2b4001471ae8c00e404cdb4012c01fe7c013212aaa8007e0272b4001808000b504567c805208000df08000f102b549003694065c02480821e4500007480880808641001d1c801208f3a3d000048800c56a030001804cc80003808082fd003410802e21b4fc004808339400622dd2a001800802b6f036aa0804c514ed803c2,
  0x80bdb3000dac84c2029200011a08001cf15df9c801e076570000c0800a81015c388042080069d011edc8016080e449000528803008005ab006be8812c52d130000609357c00ae0802275051ca8801a080201100890c804c0547a4005c5c9f84000a0801855001e90810202a60c003c080013700c594800e080026900e318801808005950207e8802408079b7000200858c18ce5800120a7514007a080019152f43081fca981c80006092ccc700000c800208005ad00359880120804417023df4804c08000e50159548030a3f38c000c08007cf486abc8054080646700135c802c080afbb000d9c80520802209000e70804408359cf000278800c08012af1ac27080100800da300a05080020ba5e4010c456fb4000c0800b231f3974803e080605f029980828808032ad03a7308240080281f040130831208374e300047c805e08001df0806d0802c0802f83001f588010080007f024a088042868f14007408077b900373c8046,
  0x800287013fec808a037650004808000c59c86a0801201a424005608032f3006fb0803c72c668001008019fd0173b8804e76d5d400661bd7d00012084905b00005480140800ceb0011b480160800013080017b1aa5b902ca0aa70c01aa2013900032080118d18f75480b40ac88c00300556b4000623dc0800882e984803020d67540082076b60006c081cf69001c088036298af400020807eb900036880460285240026080021d00c50080b481af78003a080033b02441480260b35971000008803c08008bd09b4e080460db8c40038125e7c0018080567500ca84804c080fd0d000f9c80f8080043f004964801208112a90041c8802a0804a870047d4807608003d7218dd8805aa72c2c00c0591d4402540814927000344802a04ba78001c18b520000603c0fc00080803c53000614800a080094321f51080500805c09000610807e080061f013ce48048,
  0x449900066025454005a9aaab000c6081509b000c5c807c0800a6319fefc803208021410152c8805a08022b7000f1c80e41e8c8c007892e21c03240801079000fec80f0296cbc009a080f827000480804210000259218048006025cb0003c0805921003b88807237d1cc01d008053ff00659c812c0803d9d036b5c80460802a8901c71080780800095463fe0803c0802c090081a880020802eb100a244807c08000c1031dc480920805bb1004e9880160801f85046f5c805008001a5095d2c80f008151cd0000f484b6080078d007270802266c12c0006032160003c08017b30aa68880420800061080017f0c0445006e63f36800220224c4001a066890001008006d31c7eb0806c038238007209d1f4003e0807ced0005d880b22e95540030080002b100007f22ceb501102703a401ae0800eed12c5b880207a7338003a08013f902b524802608023a700089880ac0b6820003201b5d4001c,
  0x800647b4bad084386afc4000582fa8d00002087cbdd00002c801e05db50002e0800ab5007bfc800c01d3ac001a18ddd8004c080082942d23080380662600028080064d00c3f080180ef5e0003c2bc6f8000e080035900873480480800e7528819c80400802f0906e84480544ebd0c00360801b23008d78800c08013430241508012040fd400a80800e2f25a01c81ca08001e70e4518810e02404c005257c3a800202de4b8000a05b79400060319c8003608008c300af7482042ad59c00e00f475c03049d46ac007e0825f150000f08086078efc002e08000c7018d088018127db8002608024a1003de480060813af5000200805a08039e5001514808e0800527046b90804a081509100115c800a08035d5044b6880c210e274020289fa00001a0967340016080004953a660800c0e1108002a08022bd0053f4807e080138117a0488044,
  0xb6804c00580800bfb00e1848092062d2800a20a30b3900001480220cca2000300805ed902100080560803ec9005cb4801808030a90167bc80660b49c800240801087089e90801e08011630052948054080077300365c80220331c8001814779800420987ac500000c801e08108ad002568800c0803e11015ea0802a0da85c005c08029d700d51c80dc080019106f09c801e080187f00a7a0811408004631e502880e0713438016ed99ff4052039a23c001451419c00960802d3b00122880c408018df12c9008018080010f01c4708006080004721291c805c08003a1017a348012508118000408021850038a08002969cd400c4080040f00c8dc802008093e5005a1c806a08010a3002ac08006a085f40024318594000c080227f000e7c806e0804729000ce880fa0908dc00200f980c004062f3ac01221591000138080030502afd08096080782500024481180c03b400c2,
  0x8003a108005d1003e2500ac080ae4f00225c80240807e9d0005dc8026058018007008018430010688050891278026e0800481ae31ec80a2080fbc3004ea8865c08003fb346f60803a0dac64002cbc06a400460e2668000e20de5c0018080a4d5006b148028080094d00c1a480200801241000f04804208001af080028d00b9c9002808079d90029b8804a0803e0f00f5fc805e080018d4812d88024080010d038ac080060801c3d00c7748048080013d00bb1480c6080276d0016f88062080004f033ba48066083816b0001b8801608011c3001f7480140805f090011fc801e0808b5d0074a880420c38140054362bb4002a08000d306389880100800a8b02df78817c08003470460a080c0080229d0135a0810c593e680200081826f0000f883f408007db008d60801203156c0024081a5330021cc800e042448000a08003b3005c04808c080125f0095d480460801e130a00e0803e0729440028080022d0f0bdc8054080035f01f9a4800e59ff30002a,
  0x80013708002a101cde5009c08023530008ec800a35b8780020996e480052080238f000ad4802a08013f301f17080380aae6000220800cfb02483480120895c5d000018800614933400481a07fc0048084e0350000e48012a9936800300801cc901be2880320800293052eec80220800d3f879ea0800c0836881000738805a0d4acc001802cb5c009c164454001a0822085000de8804807f13800300f980802100801db301c2e881e4080029508003010181e1022403df180082082f545000564838c080b3810010ac8010080cd63006d8c800619947000540802eb109bb98803285accc001c08201e90000cc800c080072701a7b48036078c78001e054f540086080f01d000100804c087beef000198801408013811d264080160800fad031fec80500801a87094ebc80548237a4000402e97400063ae04800240f89d00134aaf79800066a8584004c7604940020,
  0x80534700e3d88024080229f003d70800c777b0800d60806073006e7c801809ce15d00000c802c0815a99000274801c04ead40018413fdc00904bb484005008011a7055a5c804c02a2ac00ea784e3000020800b11019eec830c03e83c00fa092f40003c368c8801c2081f69d0008ac8258080271900585c802619878800400803cdd006dc8801a0800bb90053cc8036080008308007790280a9006c080021d02cbf08054081ad4f00032880360e201c000a080006727f318802a083784009678d728000202974c00642226fc00323bf57800c408016f708e7d08090063f3000620800e8f001e8c8084080082700370c803cae0ae4003c4ce11c007e0aa306b000008801008df48900001880301e9c7800140818ed70001d0802a0808a5f002e6480401b215400383ac3e4007e08011a500e650828225881403ae08027c10034f0803c080501d00d88882e2,
  0x810bd70004208006081735700099c800c08001f30800241023e8d00ba0538980014194c20002a1ab51c00a808006b915ed948016714b70018e273d34011e26cdd8004e0800f6b1bd8248014843c1403582faa1400020ad200000a08003d1007bfc802005352400c0084fe0b000044820e080118d00195080500806191000410801c0cdb78017608034d300c4848034852c3c001a0801c450a7170804e22f82c008ecbe1e80020062698004c867960003c0b30e8003c08005091d6250809cc11a18002c6135e0005e08005a700f8048006d6c48800720800f67002034823c0e0e24005e08007c90045c080140800925021b1880480805047006ec8807008410ef0001088288a4698800bc0804723025360823a2ae7bc0006080a3a90021e08028080023b7526d08036080652f000ccc80a409697c0010c5e9a4001e027b4000a4,
  0x8064ab0008fc803042133400240bac45f00000480220800e95004bd8800c0837c7f0002d0806c35d6180020294c580018080049d01fe8880240800de500a460807c081aaad00148884e0078588004291ec9c0074080080f007a5c804e08000530999e081181ea4d002100800493035d90801403851800540808e75000940805408137e1000298803608013eb0ee9f480060801475004c6080461b57cc0036034fc80002133fb40006080215b0557f8804e4a9e0c002209232800240800277047790802006d6f00078080001735584080dc0800ef9005f28811aaeecf4020a3165c0001a31f7cc02440807673001e3c80080803f65001e048006080022d080023902ee6900c6080220301731480460619b00006cb1bf400322277e0028203d0040072dd4db800c40800eed35b290805c0309980024087df0005408092c50078f8802e0800c0b793e9c8006,
  0x800185066b4080a412dd1800640803c890007b083680800a1f366b60803602dfc4005a08038ff0005c0810608001cf034bfc80c80800e9b40f13c808a0658300022081f229000534805a0fd12800440552d00018080011502d160806c0b088df00000881141894a000822f36640020033734000a096078003e08f540700002c80e4080671302119c80b80a53b7100000c801808068990010148002080098f003f20801608012af013e3c800655513800788bde38003c080006128b00080ae08008330dc8b4828a0800101140b30802e2294f400427ab2300036705c54000234864000302df3e0001e08002f9b8fe44800403270c052a0805b67001cb8802e10a43c00e440401c002a0800859002fd0800208006a1037e3480a0081560700018c8098ab092c000404f73400a2080085f02e59080120822b9d000114800c080003d08000e50b609500020824db10001f0804e,
  0x81e9550001a480ae1c1a48004e03b73c00141a6f74002a08007d3002a208006075bd40016080116900196880780803d2100b86880ba08077e1000204801808000250f1f8cc01a7270a000220805381002ebc80fc08020e3013c5c800808531910000ac803c080178d0f83e4803c0d2e0c00a608072710021a8801415a0100304350b38000c0806e81003ff0801440137800120751ac007c0806c3100093c804e259b9003e60801b4101a98c803a04a850005c0803659006bf8802a0340640078080043f25505c805208009c7001710809601e00c000e40b54800282aefe8001a333d9c00b80802ec3008fdc800e02b25800240ba850000408001cf08009f5008989005c0818f25000d308028080008b02c5208054102588006608082c01260804135029b20801208008510f603c802608eb28b00005080405b0f500102031b840092385a080064,
  0x226b680058080049d1a7468800c046230007208040bd050c4c801a078a780076050ea402b8664c740012080aed100136880080828d1d000c08802a028cdc0006080349d00392880160607d4005008000e902b5d4800a080016f11eab880120804e0500a7f4802c88459c00100804111005844802c083abcb0000948166080154303f8b8801e59354401e2080a7ed0011d88172080873500a1dc807408023f300522480fa7d4b58004a021c7c000ad65c60012c0e644801100370d8002408086a7001d60805a1169bc005a08549050000c8807208002ab0800347013e7500600800cbb361a8c801c0806c9b00084c800c11a7ec00020800089298540804606b754001e0804c010006a8807807b588001e0800c07002514806208000fb024928801e02c9fc0220080079f29a1d4810e08016e1003e7081b80800083080013d438081002e08029ed053fac8080091cf2700002c823a0803e05004310808e,
  0x12873c02c00952240016080004f07b2b8804a50575c00780f3e0c0054080136d002af480241ec754007c08004e101d55c804e08000df080022d0fdc5101ee02176c009a98556002581f1d90000208012af0016e48012150e680024568e8000180323f00130236370008403730800440af8a000760804b1302efa48080080062301f11480180800959002c8480820501c000022959f4002408057a90002bc801e24a6a800de080a30900055c80300803541008e94800458053c000e08004eb00c0c880100801f751057f8808a0801f91008f04811a08057af00f0908008080d7fb001700800c0800ce503da98803008838b100005880be02bd94000815c19c008e080028d080050900afe1000c08006d932b878801204b4bc0002067d6000ae080988300039480048eec3c00e603d5b002c86fbbe00182080011b08005cf01688d008408013df081aac804e,
  0x8002b3007278803210e5e4005208005d100ed30805a0803c35002b5c801e0800c2f01b6c0803e01a2e4002a0800be94c34f0800408003cb087e58853c8a8690034c10000e9076f6880960826cbd0000cc803207aba80042081627d0002fc802e04858800740800067080008909dd010004181ea800c80805d0b0002788024040060009a0801115005b4480442028f4004201e2e00016149a9c0018088e43f00006c801808010c9005c7c803e080023300d9588016495864005c080018d06f3a4800a0803b23002fa0803c080157d006468802c0804339012490806008001cd13423080540be538005a82462c0066080061f008c78806608003a905ed24804c0311f400202791240090080625100200c801008fca4b00003c800c08009a9004e6c80660800445049c20804208014330060cc805a1e62e8004ed69314001e100350002a080621d00d67481a6148b70008808056330007e0801e,
  0x80146b211e9881600800061080013d0d168902d208383810005a480302ce7840058022a4c002a0821605000090801eb3c76c003e05e6a800060800a97001d748052053cb8000208032770011ec801808091450064cc80280824703000a7480320df5e0009c0808ad7000368806c081d70000a079854000c080087118c7ec8026080161500113880a616c38c03120800a8b03652880320800a612d0c6480fa0800137080035f04095101800800ae7003810820407705800380819759000208801e04d06c005a12bee800040809f43003720802608051470132bc802408016cf0050ec800c0812dc10013c4808a08150a700142080700be50000361bad9400c608005a7004e1880c6adf82c007808004190e88b4800208003fb087f58801208d031500001480940568d401f408599c900004480e8080bb2d000834800e08001a3040e68807203af6c00fc080321d06bfe4803c08003058d68148094082e9270000fc805a,
  0xb791c002808002b33d14cc804a080076d013e50801891a9e00096080c91100106c802e10b8b800264f55e4005825998c000e0800a3d001c00801e422414018c0f5f8c01660811227001ce0800631ddcc00b45d8f1c0030096d1a700000c802608008bf027c4081a2080042500462c803808040db00cd6c8022080042dada6a8802a08006b900ec7c8020b6eccc016e080d5fb000698818608006851251ac80540831a99000134801e08002e700707880be0800175080028d016e9d001244b6c8002a080010d00decc812208fc9550000108096510d7c002408000ef60ae94826e9edae00020081195f0021e080b20800f43089ae480360800de7002c708008021dc0002e080b4e3002034800c08004c70d45bc802608002ef206f00802202ba4c004e080bd590005a0801228532400ea8f66b8005c01ffd000e202b14c010e08120d700177080020807c67005cb4803c33c3d4004e,
  0x8212e9001308808c0800e090351a0809c0cdfa8001e2a2d740046159c60000e071fcc00480801b590936d4808a080121d0034a080966aa5dc002201cef000447af8780078080074b0cfd28826a0800a85007444802205e9e0008a08050a101c05c804e149c7001ec86b2a801d0081912d000ef8803601b67c00360c6ce0000c0803f590020c8803a080062345d7ac80780e769c000c08002e30223748006080052fc4af40805c0cd7d8003a080207d00074480320800047553390808e0801499286b248026080d6430005c88036081301900286c816c080078d00759c82ca080024139a7d080a803c960002c0800ae7019498801008002c553a22880aa092d0c9000014801e05d368000c0c6c80005804605000680755000448080ad53007530801237e57c00240804483001ddc80384df74c000c0c8c8c008a023cf8004e021c5c000c,
  0x21b9c000c1db804008a0800a39015838809a08002690e41a4830025baec0002076730001c08141f500010880480801505078a08805a20db1c004e08003711d2cc88062080092b071fd480d6bc7318021c033ff0004408055a9001f58802e26958c02841ac9b400e2517da0000208000b304a9fc8030080118d12806c80be08003e51b7e008014080b39b00032880ac08003fd02418080020854b530000f480340a91ecf00000c806e08162c70027c8801e086a3a5000124804e08030a300f9e0802a0802987000b24800a25ab68006e080655f008f9c81d2080156509805881d41aff10000208000ad08001cd03749d000408007130ca11c803808000c5b16e4480462aa1e800541bbb20001810281001640813c80028081d861001b48807e0810b89000384804808007b51037ac81d60809ce9000260804608002cf01e4bc800208acbd7000070805e0ae3fc00c81bd6fc001e080cdc10001288028,
  0x46e00001e0800eed00117c806208000e303110080180801ae30033708040080016100dd1080240800da300d2a8801408026650007608022080373f02f934807208003df02476880260905c55000014802226e3980032dcebfc0096080cbb9001168821a0f1e54003e08042dd0005f8804208015910d294c811808069d3007b0c8012063bd00018080ab730002a0802003bde001140801ee30753c880460811a3d0001a4800c02d3cc0006080564d002e38800c08004250d3d10801e38c12404440825505000354810208009fd4a2e78802a1370dc001208221d10013b080141ab828003c114310002a0800305008bcc801e0800bf5002a40804e08018a7022f9c802202f5e003b60803745000f44805816b9fc01e20802e9d024580800408014cb001398800258bc7c001c080015d170b1480aa0800281008848805e09495c00420805a3b0004f8802408085e100ca20801889af9000140800f2902a4d8802a,
  0x480870002415a5780032a441fc0018078ff4006c080843b00026c8016d7e4100030196950006808016cf1d03c0801c215da8001e080026b3fa46480bc0d9c4c024c0801609000b6c8568083507100006c8014080da050001948016177e58004475ef300046a5b0dc003c0807fcf0027fc80260869c0001ed398d400283dee4c000c47eac40050259aec00c40733ec002c095dec00a01d540400060800c252d0bd0806659d15c0002080003b19b200801c02f7d8001e083ec1d0000b4801808006f7003abc80680805cf902456c803c053f140054054f5c02564403400050086aa4b0000a08028080020b012750805a01c6ec000808fd6b100001c8052080010f080041900f349003e759e84001e0800ab50072d080764cd2a402d20821c850004a081320802b6d03ed948040080012501b6cc801a0800f250095088004,
  0xd4121c003c086a81d0000548066064a2800441b99100034421e180068b99d9800240842e2f00055080160800bcb037494805c0802d43000a9c8058082673100081c804e0800043080025f0ab9014012080106900197480de0800281080ca080a801e1b002de080016f0b268481020809a9d00037084620800397020dc4803408d567300006c8024080016f02916c805a080f0e9000168800202e53400ca0800f29016dd0801808002b31d65e08048237210001e0806fd700099c800c07bc24006208795f1000028801c080029508003c7008041003201d224001e767de00004080224b004368805608127150008b480060800f953816e0805408c548002e0802807061254809c418a34002a080349d000cf080082dab40001c081dd590000d88104cf9200040008000c508000e9179a0101226a3a44031201c5f80046082915900006c800608002e315ab008006080016704e8f480a40b97a4003c0b0d1c00b2,
  0xf3bfc000408017e92aa05c805a0b8f50001401d33802100814f8f000208805a22036c00220807f4b0009f0805a12bacc009c09423c01443011f40006080fc9b0000f080128ac6b400420800359015ac880080805c890036b8800a08079b100795c80440802ff500143c8066084866d00035081c008000a308001bb0881d1000e9610640040032a84002c08085a300c95c807e0815a690000e082f8080008907533080a2099e1c0030378b940042081085f000888801405a6a00006c76e74004802fca4001c080194906014480f2020548005213ebf400aa0996147000010800a028bfc00fe08038c905d56080100801499062f4080aa6b447c004604e1e000da0cfcac0048081caf90004ac804e15c2800166080004718f72c809801c99c00122800a00034080457f00037880b0a93b68032408327bb0000d0806650753c0004,
  0x80006d080009530d789000204a674000a3aea200006080081500254481101318c400a20800d7902af70807c0800ef9007e48806609621c002a15f3180008080315d091898805a08018b9032adc80300802cef00091c802808014330053dc80380800ad912b7148022080006712b07080ec4559f800d60c58ec01880444bc032e080103f0018008134b49758001208075f50107d480164722d8002a08001a3090804803608003df287118803655e9e400840825cb700009c81f208000651106d0803c01b4f80038023b8800160a2594002003fdc4001c080219700e8bc802008049190105d4801c080a3fd001a7c80140806073006fa48004045bc4009e080644900464080240801cb7006b68809608101bd00020c80d2080e4550022e8802a08edcd90000148018080008b02851c804e0804fcf0092c8803c05525001c00366f0007211061c026c082bd7500019481b40a2b340080,
  0x800851008b50805008013454046f0800a080c03b0023ac803c0800f0b005fac806e08001eb556f78820208003fd06fb4c83300800977002ebc802c0809e230038d4800a94bf780018020b68002408010c100bac0806e06a664001608017b30307c8805c08d424b000080804e412094008a6e959000ac10141802120805afb008a5c80fa337f20002c080f6eb00305880820c3444001a5ed99000d008000e3016650802c080078b049f1880820e640c0032080042703ea50811abc584c02f80804e5300384c806212d448004c08008a5001dd0808c080201d004c78800608002a5005b9c8010080029318f6b4805a08001af027d0880e4084e265000030837a0807d3f004c4c801e0801e13005800802ad74b3c00523613c8000208001df05b7a480c40800c410016bc8036080fd310012f080240801faf000ac880500a04d8003c087db1900005082802924d0003c14b518005c02ae800064,
  0x19e1c002abdf2300072082072f0004e481ae998430003c08000951a0aa8810885795801ca080266901412c8288081f13b00007480608481ac0010080124103e27480080802f6f045b2c800a6bdfc0000c16d988006c08010870018f08066027f24001808000970e931c809c1278840002053a38006c08000c11237c0803612493c002867bb04015e0800d0101d34880ee082c68300014482220d294800b69ffb3c0082080001f0de828802a0898d4d0000fc801408d5ec500007c80ba031b5800900a452802880808609002a0880eebb0a7c0048080b17f0005dc804a0327380030212c78000c0801aff00f5e08042080071f40a984816205d9c8000a2ccdcc004208081df0003c0805408003710ae7c880240854d0006e0802c350095ec80120800251022bb080522b4724014008115eb0028b480acc76584007829e98c002a,
  0x80060d04da308072080097100a4648026080179b004d208016080a7650016748006080a55b007e18801408070f900898080dc0390a800486d1e98006008007e1003a08806008049e5002628802c01cf60002e5dbd5400442041b4000c0e44c4001e082b8b9000188802e06309c002ab877a8004e08003d1053b74803e08025cd0c0b6081680800833dc3990805808179f50001e080a8080152b012c3085f60808ba9005f5c8196086db13000168800c25e7e000320801b730037f480121b2498000a5a04ec00b60805a9d0083f88084082270b0001d08042080155f0153ec8084080016101eb3c800a08019b103f3f0802a080004705d2ac809c0c06fc000809136c00422506300006080003d080006703df05002a01ba90002409c753300000880660803173004b8c8046423ab000960a67ac0018055c140012080006b27921080140814707001288809c55b9700088080073709c7e0818e,
  0x10000170800097356d01005608029d5010cfc804608022bd003c78803c06a950017c081f8b9000a2883900800eb9007348801cabdb000026c4d4ec0016080c2800c60827a930009b48006a8fe10001a0801ef7000f8c800408732430000fc803024e61c002608287c90002a8804e01a63c008e08006231a71b080480800017080065b0a65c140484c71f0001a10a054001c0809a8b0002f4804801ee4c00360667f8002c3d4570001017b2f000441d2618008a435ecc000a080075727ff60801e0c777c00480edaa4002ac7de80004208002ef01a9648018100003d9e1edc804e0801d4b06ed30804808008212c17e08054902628001a080052900533c8010080dabd0005dc80080916d1700002c83a60634380182080917b00cb54807c01ce9c004408125d70033a4817401c1bc00340816c0300039c801e0b0e98008a0801319008acc80420ee5600048,
  0x800c5b0c6d4c8172032d900002080035500b1bc806c072404001608030290006188078080002b23a8e880206d6178002a60b0ec000a08001e708b2f0801e08001af1ccf4480500804cfd00339480d6cf4f9804a60800f6b4987c48018246a04000a1a1528000c08006f7005f408014080387d00bbd880b2291bdc003c0b2ddc0024080c3650008048006107ce80092038af4000a2ea310009801e98000a0086e2b10000c082b8080309500b250801406c2a8001603ec4c002008009492c97d4802a08021b50c9b988028286878013e01ffd40008a81f4c0046100001d080013709fd81002a02904c000205fab800060a948400361bacf000c43af728004a100003508000951656750060080048101f1bc801e07fe68001e08f2b13000014804e3fc440000aba711c005cc7692400e40802441000afc8186080009daeb5608010,
  0x80403f01a47080600873b00052340a940014260494003421138c00020801517008b58809c08002812993c0801208005c9017d4c800c08f976f000014804608000ad2304d8825213b60c00560800ceb0290188048080465d0008f8801c08031d5000d2080a40800a5702138880220803a630286ec80f04797fc0024081ab8100075c80140801445003b8c801e08005f31516a8801c4b0e700008080009708004a306e781405a3a43b400340800e9b02cf1c8062080181d0024e080360803e8700c4fc80580468e40290b4654400ac0800239080029505ae4d024208080a50036b880166927240048080008901ccd48012080024b05ea88803e08001910f03a480480801ce1000ecc84366a6b30007808003df00e3408038dc65d0003c0802c9f000e1880702e0ab800180213d80014080010d05a8e08010080008b0a0500800e04077400a0244344000608037df000f78806e081658900044c803681257000ae,
  0x6b38380020081c19b001018803c08004b1008b10807808fde0002221b34c00060816a950011d08012080003d080005931380d00e0054724006a0800355065058836201d7dc00a008051c100234c80180818c9b00078c803e080094901560880120801849001604801e1217f800f60f2854009011c89c007e08009fd00184080123ee68400060808c27004df0802e876bdc0032095d47100001080240802a13032fc880040801d7d00090080c20800bcf001b7480101a3dfc002c080dde700039480ae037a980064019fe00008081a10005401da280040045078004a6eba3c00a85e0114000ac8a4b0003e2e0eac00420806fd7000d3081bc0802077001ac880580800859007f08801e080298301ad24800e080fe03005ad0809a0804e2b000f8480600d4a24002c08436f10002b48112085b4e30000c082240802f090955d8812acc0f6c0186080046306d6988194,
  0x8059b3014f44800a0b32800018080131900219081460800e35016b0483ee0800c830164b8800c708bd00006080df690003b480781d778c005c04603c000a080003b03c7f8800234e9ec000c08007eb1ab6048006080eb85001720803008027b3000680802e0815c6500122480420800223940b6080365b22c4004e08ebc93000048800c660480001a242264003a02b3c8000243f684022808000970191e4800a0800acf011130801208b2ff100003c802608008e11b4000804008004e10f0d8080f808002bd0228d080a2087cddd00002c82400c90a590000048330080383302bed4807809677c000ab75e380006080a05b00021c800c0800b7b00417c802a0800139080025705e9b10036080026500cffc80183a2c84007e09fd0710000188006256e24003208cb801000068801c08008410ee9b080060801e071589dc801e080566b023e98803e0926931000014807c5d5fc4002c0807a7d0094b4826e080458f003fc0815c,
  0x801c3300173480260802519005c98800a085cec001408360850001248040080189b0072fc806206add8001677592c00e405652c00d4080685700059c80d807dca40118d7bc1401a00803001039e1480967fbec0002e0802d65003ffc815208027ef0098c080660945ac000a08003b303fa2080180697b00038080008b1a8240807202f2cc0324d85b040036081460f000298801c080177b005730801e0800061080020b02cc05002a0fd560008a08022db002e2c8030b819dc002409fb27700000c80060803f6703d8d88018542da800262e56f404020800df3007c48813c08030a907ed20801a080f1a500044c8048431cbc002e08000ad26118080d408db0801bc094667d00002081da081124f004264804c049f4400120309900008586a6000700803e0500f600800c0ba34800180800101012d0880240803a1f0021f08008b63720003a08001d3018d44802c,
  0x80317f01845c80620c8648007208005ab009274808a08045f5010d60802208084f100042c81825340f8002a292a440016080227507c698808a0800bb9099e04805008045ef003154801008132e900087c800208002d72d4240802a0809413001e2c80b2080029312577880540804a45001260801e080ee4f0046a48036090e88000c0801069003de0808402152801a02cf6d8045c0803607001660826206ff0c000808483a30001ac801c0803263008dcc80e019e1fc00060813b110002f8800a01a8ec000c08006d300233480120801d89005c58805408bc35100009080184fe4200068c09eb0001604a124001208003370dd880805008007ed06e26080e20800233723e1c8006080246b01eb70807408649930000c8800493d9e00054080007f0d288880540801073006510804805a840000e8560ac00360eb0880006081e7570014848046080469d0092a0839208066e3000274817257a1580012,
  0x80e2430001108024049c180040080041b0f5058805a52ba44002c2afe5c006c0a7c7400a2080061f01b6808010080109d1b0de081dc080b8bd0004488234080091d00934084b6080121f05c2cc804619aec8004208011fb004344803c080003504520480022231d8006c0800b470055f0800a0805f650006cc80480309fc002ac6d9f800300800a81005c288006080020908c094802c0a82bc00d20ffe90003c0805aa3000338809c080055d00aa60802808b3789000030802a080ac8b00a4c480e01e03f400220803e2f00e2f880384e05a8003c0806e89003950800a29e314002c1761040070a3587c013a03c07002e8148c4000fc080a37900b3388016187adc002a8a4818003c080013301a85080424ed89c001e0802d890185108050025d5000a20856cdd000164803402ab04001804af34002c0809881000214805a095a580076,
  0x21a0c0058083f76100060c800608003b9053a9080060848ce300003c80da378a9000105b75b000180aaee0001408da48000a58539c004856d4d4009609d3c8004e2a6eac00c008013bb002274801406c9940028080017b2f66c4800c086a93100018c801e07464000260636dc003c322abc0016062a90002a09b3cc500000c80ec0550dc001208007cd002d80808287bb2c000c080092f049e6c802a08006bb05a3f080ec0df85800c410f710001a08010b1002c24801201adc80534037c3004240800b655e9ae880487ada98000c21f600002c10000c599c9988004080012500daa0802a01f2cc0014a92e54004008008050040bc803c36b66400240805cbf00057c80080810e4d002794801c01cc8c0002080386f0083788076080018d03b9ac803c08012df012534801803b64c00320800751026aa08018,
  0xe59c8004a080155f0032ec80280829b6900072c80021662a0002808138c70000f0811608419bd0000d48016080018d00b8388030080020b01c8d881a616e11c01c60cee8003a20875e1500002483801517ec004e0808ba3001f6080100804e3d000d80801a08b1e330000148012080035b1556d8805a7679840028bcb56c001402b72c000a8015e800140805bd5000940802e080022d008f04807409273400160802ff9001110801e0260f4001a037d60005a080010f080011904db65000a080080f115f38807425a090001808012411a300080247a54c8001028e2b8003008161f900127880240800067023c70807e08013d50a0a6480141f214c0094080051700fcb480724d40c0000203f34c000a0801f91033618800e0800419004e8c819608bdaa5000060800808002b30cae7083cc049a08053a26a7c4001208001fd011da080040829221000c7880380800e570518d8801e,
  0x89e9b900002c8112086de41000150803e0baf2cb000004806a049d400012091784b000024808608001a30a403080ac0800c25001a2880fe092748f00003481141d70ec00e43e04ac036c3ca6b400660800fad003ef8806c08001610adad080226d3524000c080f8590044c4801e08064150195a8801808003b9004cc880660850d40096039d50001e080002508002691cf41d003c08013070025448030081b9050007ec803c027fb4001a300fd0005e0800511159b94805a0800067080015b02682100480824c3b0004b0802c11e0880036bc041400a008014d5080f1c803808018d703ff0480102d99fc002a5523a802b40801a6b09200080060801cf300116c809a0806c5f00c0c0809c080008908001c90235c900b6190de4036608005571861d080ca1d23bc014001ebfc0010504f24002a080146f003e288024080006d0c2e80800261e874003a08000b30800709016ab90038076738001808009f70029c88010,
  0x80683b001c48805405f030004edaa484000c08008f522dccc8046080169f039870805608049b50006a4806c08025bd03bfbc808e080015b032190801e081518d0002948078080018d0bc28c80140c3c4400122ae408002a04cd9c0082080058f26e9e0801e0f49d400480287ac003e031eb803129a4e94000c081e45500007c802e08015f7082ec08074080c1db005f188028228e880054aebee0000c08001d301f608803c080143304dfd0801e080664d000d5c80200800f590024bc831e0802303002c3883781458680004025aa000300ca440005c3c7d98002403f1c000220c6edc005a0800a3d13177880200800dcd1dfb88801e0807b3b00c94c8096dd1220000a7032fc00060805e85002d00803608002d703bdcc8018296e8c002471804400b4080006d0800125086cdd00541d9b44006008330c100005480c60824fd30000c080de0800cfb02f64c8068,
  0x808f150088a48122080037307c510801c205ae8005408315cb0000908008080a9a3000460800c0be088002a35f47c001e080462700e1f880640800d0f04bed0804408c6c1100003880348fb200003208213010005e480220807f33017da8801ea6a04c007e08002c517d5a08012080055105f40c80d20803c430092e88762080fa7b000d4481ec0800c610047ac8014081cf5b0005ec803008b619100007c80120800175086510801c080150b25f8d88066047cac001208008210bb90880061482cc001403859c001c080c7670001bc803211b378000ccf8900006c0801d410c2518801208039bb036e84803408001a5008cc480020801e0b15453880880810be5003d688044089200001808004e1029e10808a0801ae300454c805e194400000e0c88f400640804ee9000c84800e06d70000d208011ef00358c81ea08000c722081882c602d484002e080019142b9a080360802345011b2c82040800c5b25e18c825a,
  0x2bbeb401c201e65000a208023bf0961cc824608000f163406080820800061092ebc804218dbd8001a08136fd000274804008012711ebab4800c07c434005a1c39c800c01f789802a008008055d4488810e080163d0135fc805001ce4c00600800e2700224c8082080006508000c50b8c69005a080a3c7003804802608016eb002578803608000b308000bfb8141d022e030d9002a602df7c00528835600020055de0001c65b968004a03d1a40012c43f70000a5549dc00322c01b80048080adf90002c880220cf6cc000608104e7001758804297e47400180801d890235bc80420813bb3002b20800c4522f8002603b81c001e0571c00034080010d080040f02227900b40800dcd04df1082600801915004f10800a0841ce700012c85dc3b3f940066907c6800261640cc0012080737f00134880220432e400200803ae102c19480641704fc0024,
  0x8005db0034388006c3f1ec00022408d8007c0801b73004d10804e05c0ac00aa1282a000343be5a800260cdb6cd000004801008011e70066b48128a2022c00dc13ce0c0078080004708000490fea0d00422636d00032082930f000b54801c08004550099b48164080016108002cf012135010004644c0032032618001801ade801f20801021363004804e28ceb800d60801d41000dec8044057a8400061cf1680022080358f0092648348080009506942c8012025260004a0800685068ffc800a0b72b8007e026afc004a6a413800d001f2a8027c8219700054080025123a9a880140805d6d00040080122251dc00760801d750063f0800c0e37d8005a288e94004aa5c7900028117540004408049d30003c8806c514460003608044a10079c4805a080035b0425c0802808030e5023850803808003d701ea008096080018d03fc648030,
  0x8019b1217690800c080b0bf000c28800c0499600058081eaf70001b0803c08001eb080035f01b7f9008c2fa020002a080387100148480040860e47000054802a080010fb0cd9080aa066b0c010e05dac004800800679004ac0803a08003d7004fec8002080648d000968801c0804165002df0802a080091d7fa6f4806020f1b40020653344002808032e90004ec804803aa640012099b8800080849b7d0000388064034f200038080010700f01081da9a6174000408125d10000e480240801183007464802c0c3724001e5c33f8001c02e4a0000e01bd040064acc1f400360956043000030802a56ccdc0008081dd6b0005d4816c080114707302c8048080201d003fe480b00808bd50007e483d8080008303074c80c62f9948024603321400ae07ac8000100800fef0d3260801205c07c001e6e340000500809600016080080f04dba480420800347007e90800c,
  0x8003b35dc15c802c36be3400360801bd706311080309d85f000120800b8957898c80640805a0d001614802406fce404c211ba58006c0801a4d0012c08002080c2a70007f4806408003131a05bc80200894b8b00003480040807af500318c8038080024b18a2ac807207e4a8001ebd2e6c001e080b6db0001a080060e6c8c002e0800107043698829c14bfc00066080247d000dfc82020812adb002f108044080011508001b7083729004e05ee5c00341cb5ac0050065e4c003414b74c000608306310002d0802c0809d9f00be88802e03942c000e024d00005a080099b02581c81f208011e701163881980800d790014788076081807d00291c805a080151f000eb8800c08009fd008e80801808006a3004b90801238897400f601fbc0006663e12400aa04196000280800133655590803008003f50046b080b4080008308006fb01d1190048080064966ab4882d8080280d07e728809a10ffbc0062,
  0x63034007c024e4c013a01f4f8006608007c904ce1c85e2314818008a77e904015410cd4c003203e7e8000a080095505a15c80060807a27001038804e0801e8f16cd7c801e080051721e8b0801408058d3000aa8804201d66c000a089c700056084ed3d00020c802e3dee88002a5093c400320808d8500305080460f66840002080157f0041e0801c080028100928880200804c1b0089c8803a123624000c3938040042080020b5da638805c037c600012080124708f05c80040800049080010d0d8c9d006c0c5fc4001e790aa00030080001f09e34080982de21000d20585140436080a4ef005a00800c18b448003008000c50153d8801808004c10b5c38801a08060cd0054c480b2080002f496140818c42ea18010208025d90007a4825e0361f8000e08175850000a48048552d6c00061caed0003a122acc001402186c0010,
  0x80037303ed18801815e658000222d944003c080079d004bbc80120814863000158811808074390056288272044bcc001608551ab000348800e30ae4c003a0800f1700a5d880320f203c006408000a3025344800608008db01a10080b40804efb002b3884800802029028ed8817401ad30004408005150148488012083dec100013c801e080024b0443f8802808032a701a3b8800e080003b08001010945ed002e08006230c840080320801855044f44802a33f748001e0827ef500006480662f53c00058080071f30741080300801d7b001050814a535dc4001e080024100b2e0803c88eb8800500845037000458802e0818a3100036c801a08000fb0b187880481022480060108ba8003c388090007c027228004e08000c71f84d480120f2da800560801459096224807808004c721547c802211a768000e0800dbd268ef480480268ac0028080021d09293480420801357016a58800816dbe80042,
  0x2405c01140e5dbc028208056890009e081d408015430117888120ae3358004c08490fd00006080920812761000d34819801a4d400220316f8001e0af2cc004e08004c100f2d080301e8910001a08003d1008ecc800a081babd0001f8802c020090001608383e1000474804e01b94800c00801c4f05c7d8801e0290f400de08001df0721b080920bcbcc004008017770805bc80140317ec005816ad3c001e25d4d8002a0801cf3000b94800208029e9066c2080460808465007a64801a2921600016080022300764480a208000e926be90846abea6ec009008057ef01a41c8064080201b000abc808c08028db00163c82be0820a4f0012208022aeefdc004a080008908001990564f9000a0216fc003e125228001c08001b1008a00802421607800bc080032900724080c403ebc80024080b1410001b0800604ba8c00661cd7a80030751f980030,
  0x38e0c000ca42f34000a0238f8006c0800a13006300800808087f7001090800a08008e102e734801e0817aeb000960800c084ef350000a8800602738400240800ffd001b3c8006080730d001ab880180cbdd80018344538005a08073bd015384802c8c7b74002495792c000a080009d08000a3389521002408000df1a9fe8803204415c00249135ac005e08008c300b1f0804e083c05900057c805a080004708000e3057ae10066080074501155c8036315e5800d4081de15000280836a080bea900528c8186028ce000321843e400300800083075b2c80120800abd0021e88048059c4800a6080aeb900858c82ca025c68019808006477a479880c02315580006080016708001750711550002080594502e658801208111eb00034c8006080590300a7788040080015b078738808408000a34e9b70801201ec9c000c0805ebb0003fc802c0800b15002734800608003e500ded080d208bfd43000014804e0810f510006b08132,
  0x806b9300849c8056080011b0dcb688070081b685000c188032304dec001c080028108007f7005ba5009e0807091000200800a080014b06f2dc80020802eeb001298800a080044f01244480020813b6b000670800c0cbbe80004b28930005408008bf067ba8802608007450067fc803a03b508003208007c91cb33480600800175080056500b0b500f419ab8c017c6a89c400240801b910019fc806c2e94b4029a13ae90046e8b6b6400940805a85003e1c80260800c5f06d520805208162a3001b6c800201ba18000a08071050002dc80060841c6b00031880360801d7519c05c807e08000ad43a910800c08003010afcf880140812f79000190805e080010f080016f01302d001a03b74000040f5fe8003c08000fb08002d701a4c10006091675900003c8012311bb0000e0a2cf40016cdbe580014080017f00ade0801e080121d0010ac8130080413f02148c80900317dc005008396bf000134872c0800e71003f7481da081f69d000268805a,
  0x7eda4014608111a300416880060410bc004e08000f10800191021b0100e42e74f800700f14e8001427a6d000480801d710057e08004083ca6f0003a8801a3ce9b4010208121db000d6081ba080135700135c800e08024850015708004080108700154880446babc0007c080006d02197881a486c7000300080007f020100820a086dab9000024800e2912f00004080931900028880140843e0001208027af0015048054aaf8cc00100800a2100b25c804e527c88002a02e7ac009e0810127001c5880180a9e580076080a64900729c80aa08000490f23c88018072a1800a8080bed9001498800a094889b00000c80b008005cf033334809a08000b30aa43080240804b0b022548800ede05b40042080074f069f98803c08fe90000c066ff800400800b8d3369a8806e1655b4001c08b32c05e403c1f400360800b99006a7080ee080052702877c8102080037707b3908036,
  0x8a05430000208016081219f00024c826603bc48017408000a70212008040cc618000360804c1b001854800c0800dc711d0b4800e0803199022c60804c080036d023028800c08013ed05c9d080380801a8716ebc080468dbfac00f20801b59026ed081b0162310001c080189b0142f8806654f80400202a260c001cc386f4004808bee5f00009c801208024c5006fc0800c4b96d800301392480008080f425004948802808100b70027d8803631c0bc00300b1a74004e03048000ae0855c1b00014480cc080af7f00669c807401c94c00280800101080010725ec55007e080022d7797788066053ea4000803e3b4006608009050037908010c438900036080005990bf7c800c1315d4002408006f701908c8120080049300c1448068080903b004f3482229997f0011808004e10045c0820c08e4f3d000058801c08128e30011d0802c0803ec9021c8880120800f7f00b3e4807008004c100333c8030,
  0x8004a37133b080720819963000b74801c2cf8d4001a049400004001c68000481d28f00024087f78002c080011902f33080100800565030ed0808c040498003603baa4007e080092b160fd0807c080008b08001910e10d9001208007e16a39a4801a09962003700bda800036081e0d3000e04802a06bc4000d8080157f002c10800246f2d4000608083330067008024086423d00014880220dcaac00ae0800cf70df998802608000b506be7c8046080007f08000df03cb410002ac8a0c001e01ee0000340800a1f005dd880600800f4d08e5a88084024cf000f0080314500297082b8080025111b3808032807e54004c0801a2d00eeec80cc0800c61157e24802c0803581001cdc800c08001017c42e480d60802d71008f10806676032c00c2080101f001480800a22794c006e08016930038b08042080150b00ccec81c609f18002840810d210014f8809c085c40001208e8bc001e,
  0x8036110557d0803e08017d50acccc800c08007e100d874809cc6d78401741101440030080dac9000154800a08032f9010e78800e08003a9024bfc81780803079000d5c805c4b805401c8088385700002c82f4080020902b48c806408147070000fc80121befa000620dbc7c001c0c51cc01ec02f724003004ff44000605fca00018080011906f510800608001512eda548030080539f005b74800233fb00003608006ad024934800c08004a90800a6f00305d005a59cc4800347430a0019a02afac00121aed98005808000bf2e4cb8805003303800a2080008908001eb0720ed0070080085f01452c807a08020510e88e0841a0652cc00180807d330003bc80165507d000540805e13003528800608001c117774480a20800e9504bd68801a04d5c4016003da0400440841c5100034482ee08544b70000408004768a08002a08058f9002b14804e02ffb8005a0822ddb00015c8062,
  0x837e0500013486660803821014d98800c0801e0b000f20801008002ef08004fd0088810072032b440008080085f015cd4800408000f1139614807409029910000148036025310001207847c0024080055d3f9e448010080040708006170056c50032080082100ed408018b6c410002e080041b013f8c801e48a938008a3e8734001208000c50189c081dab57acc0006080be6f000780802c080125f02d6c880125fe39c001208064150087a080660800137045dac8070043b3c01c808001a311eb6c84440800d030046bc803008018d7002184802c0800f530078d480060b55680054080458f001330807e081825f0001048048944644002a1fd39000183469600010095280000e081d23f00011c8028080e96300252c802a3eb5c00062080008902ea6c8006c95e90005e03a1f401c808002cf0211d480366a69f8000208016a900224c804e0800017604268800a1c707c00143c61040016,
  0x73d80001c080082100a578803608051f700116482120800fef00335880241071b00040048ed00210080e34d00057080d8540ae0020a080236303e10c800c0800199035e14816e2ad278001a3dfde4004e093688000c0271d00054080429d004838801001d50800860801e8f00076480045cca0c00020800f4f0071f0801e080406700075480ba0803c0d000be080720800607007ff480d60800943001ad0837a0398cc00060706f0002e0806641008ebc80021bfc5000480805d170002e0806408004cd4d485880262119b40096041560002a3a1ec400580800b1504f98c8044080058f19d67480048e87ec004208008719e89c880680800ffd001778800a08000fb08001df02d7a5000809553c00100e3604000e08002a11288a8801608050350024e4800e08010790218f0802a084eded000064809a41317800380803bf5005ed880cc080f7090040c0831008547df0002a0800e,
  0x49e548032a08060df00663483820801ab100a17080200707f0003aaa0394000808006ad316334808e0819c1f001e90801a0800139025dd48022080158f0ea8888024080036d009ed0802008001e70c1b10806408039410314e880300800511983ef8800208002652a556c802208006650087c0804e0800509169f14800208000c708000e3012da100289520b0008c0802a55004b08802208008a5009f0c801408057a900208480463bf34000f00fcd200140152ea000a00ce82000d8080020b00edf080625c648c00a2080031301bc9882ec0808e75002c7082540435680052c29034001e0d20780008090778009c100001f33ba40800449e978002408005bf409950801208000e316d5bc807a01dc0800360b5d6c002a0629a8002a56e39c00168992c8008c08006c5015e8080a80ff5b00094029568005c6f8770006a0c9d14009208055fd000838806c,
  0x43838002a034894007e85545800ac0800167077f7081be0800b7b04fea481360808a85000b5880b008008530631b8800a080120d00501c80260800de506dac880280800e4b1c0668802a08006490afe84800811c13400f00934bd500001c802a08071ef01d500803a0803ebf000c0c809813e65c00100246e400c60f67b001d01a209000a6028824009201f7e00042a78ab400a0241b84000236dd48008e08031db00735c803c08151cd000534812208014b700200082767e298c006a080060d0729c080c80803a1300299080e43447b800a22db3ec001c08001b100dbfc803c0813e6d00086480180803dc101ee94803008001338424fc8018095904000690ae480014080002b080047f175c010120028f4000c00812ec90044c080ee241c2c000c0802f2701d394801808001b700e964809e0801ad50020608010082009f00024080963857dc000c7bf8f4004a,
  0x8abe5700003c813a08bb8f1000040802e080135d1a5cd48018b7d7640008081d9f50006dc80840a35c400404ab89c005a08016af0367f8819408003f1022040815c07e338053a08013450523c480cc08002f908d97c802803b4cc000608001bb080035f00a1a1002403f078000808260b90000e880340801e01001920804e080386f03d0148002080017508001cd028041001e0800c410038fc803c044a7c00180800f7f017a1c800a08565c9000048803c19c0b000840c5058004e08000c501d19c80180800a9f03faa4801e0800059045540800c080152b001398803c08000890566108038062fc0028e080b8210002ec809c019fdc0016080031d01ac40801208000d359b80c80840806809003bdc800c0803703005ed48054080440b0008dc800c34b3cc04fe083c9e50000c08072080f421000c3c806cc182ac002008011590040648064074904003e2a860000724e379c0036089d100012032fb4002a,
  0x46c3fc002403afc4022e4a9990021c27c0f803be09dd6400502cd92c00220800f7f0071b880e60800bc3081104803008006a30027948016083d000054030378001821d4b800a80800e576766c880181a3e38002608027950dc90480c608008bfb3be10802836b2800014541b680076028164004808000a301f6bc80124e3558001a38d094007c080c07f009054802408016ed0016d4805058d8b401d2080003d06bd008054abbd1800680d8a7800480f34a800520804c610011ac806601fff8001e080416501fb3c80fe9158b0002817550000a21df31c03383576740082034368012608007452a94a4802c080024b0219c480700802d430273cc802c08b244000c507a940090080010d1212bc804e8d9788002a2984bc00060238e800180819c3d0001e880100b2458005a,
  0x81172f0000e880f0165748004c15dd10006208af64008e080e21900165082907f8190004808013d9002840838a080097701249c805e0f42f0004e080065b135c54802a080006d3b2500808a01a52c000e08020ed0029f08006079f040046080a42700016880500fec68007008014b700c048802a080044300579c800e0910713000038805e0800d850a6944815e03f8b000e8204000003808003d71a7070809a08023dd00393c8032080a0570026088004080259d0d2f9086e408080cb017ad8801208000d30123cc805008009a30243ec801c0817423000f0c8056080110501fe80804008000ef151e00801405df5800a0023778001e0800a7f00258c8002080079f02f198808204b384002a080134308850080b60847951000164800608009230b4c08804008001f300901880240e4fc0000c01ce780014784780000a08034570036fc8032840ce8000c5de650000a0caf7400a4,
  0x8002ef00b000837608663b300012c819a4c5220000415205800240a587000780800c73017160811c02b0b800c4148b60006601dd5400084afbdc002a241b10000a7012bc002408005650067a4800e080024b006ad880160801ecb00e004800808b5bc007e080152b001a0080ae08449a500022c80461000011d39998805c082a4a30001608036031e7c0054244e0400963da12000ca07e7ec018c08000e30139d4814a080015d00cc6081ec05b5a8021e201bbc0220056664001808011fb0acd0480560800cf100b8f0801e0801e130118c4800c185c54001e0800301065fe0802a080179f1c43ec80888f26d4001e080022301128080661a66ac003608000df1703288042080387d0006cc80147b4724001e08758bd0000a0803a01ed14003608066d101968080b608068d1006f4c80884c278c00260802ddf000f5880180643880060,
  0x386134002a0bf1b800300801c3d0a18d8804608194bd00030c802a0800b9900eec880b0080316703d05880240800a630b7f80800641e894004e0800137080016f021f29000aacdc04006608079d5000348801408002415ec310806616729c00e40801741000a64801c08021590017f48006af53d8003c0800c6d10998082240589d801fe08002e736a7d48060081d0f900043c829440aa6401b095a2a400280a42a4001208017cb001380800ccef1a800e0d6b098001c08014bd02c430801e080eb390005ac801e40510800240800b7b1814d0800e080040f00691c80280804807007a04800608022bd004ed8809c080495500f600805008c96d7000020801c080094d0119e8800c08000b35d3150804208018fd00c774802a1a8d88000208038e300397c801008abc4006808c64400940801c4b0512648222310ff8000202e57c007808000c102f4a4803a08008cb1a67f0800c0541c8002c,
  0x5a2440012062240005497d488001e084edbb000034806a20f298002405f4c000302216a00008032f50005ac5f8dc003042fe6c0054061654000c0b88969000004803a087768005c0821e6f00059083c01866d0002e2b481401f40811bc90001f4825008005b3008274812004f614002a1893a80042080013976725c801807d70c00744ab1b400c4a93764001a08072d90019008048080002b08000e50bb55100100441300020094390005a0800e7d0f8bc480820800a75019488800208004ff115024805a08018d10096208030afba40000c0a4e58001c08142b50006908014080763f00165880b4bc2fa00064080040736d0f88368452bb801960800a8100b6f4802c1dab24017802a234005408011ab3ed054805670de00000c01cf4800041489e0004a04f7e400180870be900016c8030,
  0x8c010f000014805407636400062170a0000a08fbda900003c800e71aad0004603d86c00b00916f400486fe8cc00ac1e5b4400bc0808491000484812011ab8401da0d5010054008020fb03c8b0800a28d664000c08000c1354e0480800800cc7597704802221d5c0000c11cb68004408001390f34a0800acb0cf4002407a58c005a0800065032790800631aea400140ac5a4005808a6579000054805007096c00be08027170399308008080006b080052903f9810012080289f0077e4802a330a180004080e20300030080780837583000150806c08004cd018258801208026150391d480a80801025575574807a08000a3080043f0333b100760ce64c03ce0800e570358e880ee080069d0033cc835a0805491024ca8800c055e6000140800b570039088028a80a98002008045410007b8801204b4240040145aac00300513cc006208004eb629260801e,
  0x802b4b003024800c36359400260801eef0e09d8807c261b7000080e0740022e01c3b4006003bcbc02c4738f1c00a8080003b123464801608023a703a860800208005d11017048012080028101a858803c0800029080022d06820100280879c03000030801e0c50f4000c080004f08000e5046bfd00362f6d3000240800a815f4f1880140801cf9077c80803a0800e9b01497cc0600800f401d60808eeb000220804808007d3006a90802802d3c00014095adf5000028800a20ed4c002a080015d032a30803008008c30177f080ae14120403f6081390d0015d882b2081c3850019ec802c080244d11a754800a02ef98000c080199903e8e0801e080ac2700141c80b008000a3029d74803605208800360802417004c0c801608001010800115021c01001808028610cddd08006080597500fbf48090080214103f66c801a080103d073cd0801e08007bb7eb1348016029538002008026c3019d38802e17136c0032584738005a,
  0x80f06b0003ac801608001ebb3f0408030080003506996080900801c8b0843c0801ac500e4003a080021d08004a3009cd901d0080314b008fa8804808166990000f880280998365000018840e04398c012e0803a4b0193a081000803a870005a080260abae4000c08107ef0011bc805e51fc000012080002f08001c1051775007a080d0bd000448802e083fb3900003c80200800a93206ccc805a080020b007c1880460e562c00320827487000ff880106e1dc8001a080254b00fc8c8096080311900281880121cfe14002a080139d001d508088080143b011b20806c080c575001188800e080de61001dd4830c0c5529900000482e6b5dbf800b408000671c896081b80801d4b116e90807874c90000280e9c10004a4560bc00b408044510216f4800a0800e6b008e20808c08d157f000088801e0801ae315f05c808e0c3a50002aaf0284003c08002870b2bcc805a0dad3000120800679007e5480140800d2b886c9c80040800f950021e48018,
  0x804a8702c418805003d538003a080045501a01c800801aeb4002a0cab10004c080061768f9b8805c080bf71000fa0801c080694f004db8803c080011b02f250803c01c578000e07c5dc00640803cd1001674802a100015103594080c810e890002209527b3000024800e3384500024080052702fa288052023244000e080009d0299d88088070ff8003008a4b8d000018804a08018a70077b480a2a70e0000a00e694000f8083abdf000610805208000a30277ec801804e51c004808002dd1c1de4802c1b30340024080068509487c801e0801541031e70800c0801a23008d28820401d1d0042a09ab95100000c8012080350907c968803c080062f0e388080140800b931c170880120806341000c44804601b5580054037e0001ca207fac0046082723f00036080380851fe30000b0801e03775c0028045714007822d67c0176080cea5000628804608592c30002048008,
  0x800287029958804408018df002f808058219390019408045550009588208080010f02a1f8803c08030d10043e08002080d5fb00070480600803b59009a4c803008042dd00103480c03c96dc002808105bb000a14801e0806689000c30801208077ef00228c8020080e5a50019b4803627e1e0006a08000a301cdf4803c073adc003008034d3020eec804208000890e4810806e01cc7c01980800eed00496c828808002ef14c044843627d33801a4080214f000de080720800d8b37c89c800c0800ae506b424801208002ab00c000801a08033d300103c801edde510001808003f50063a080520800ad902fb8c801a080ab19000208800408001af013980801a0800257018fc480040932f410000248014642ba4000a0c22380006080006d2b3be48008091c7c00220813729000378812008002cf3e7fd880ae05253c001a08000ef171088802a0d28ec001e743cd8007801b9c801420801fb500134485600801763098b3480d6,
  0x811a4f003bd880f408001cd009a80800e0b664400420a3060007e02dc44005a09018d30000508028080064108dae0802c08014d526f00880600800805069cf8805e08000e5080017b0a58f5002608000532e444080a00514800002080059500881c80be08004e101ad00817005bca001cc02923800200801021004b88801808001cd080031d018b4900ae682f4c005847e08c0072083d3cd0003d880b006c868000408005998388c080c6084f88900009c803e080535d017af8800a16fe3c002c0845b810001ac801e03ac90001008011a700153080c809a8bc7000020800408068d1012948803c0801381004f2080d864f5900012b96064023608f7e0026808022e5090090803208018d100406c800608017950d5ca0815408003d1019938804e0805fd5001044803808019ab0d351484366ef040008408001a501ffc8804a087c4c000c671074002a08dd28003a7a7d44000e14a06800d0,
  0x9b8c9400060817fad0001a0800c08001370588688046080092b04bc6c806c0800259006a14800e02cde8000a320724006c517e6c002a1eff4800660b8d340024080244d0d52dc8002080259700da308328080003d08002810ed4e1002c6b75c803b40927b7d00002081fe085007500019480340888d350000e48078080036d00fa2c80360806e890003608002080abf1001f7c804e0800025167bc0808826fa300006084543100012c80480803e8700501c8042be5e70000615a77c00360a7478008c03c100001801b430000a0800af1001c44802608000a30800191030111004081e190001a74af7c003a10d6e800600801df500f91880562ee24400221000029cda3288104201370000a04c14c006208002ab040d688010080011b014088818808007c9076e5880940ce76000fc08004250048a8815c64ef9002700f303000a20495e4008c080413f02cad48006,
  0x8062170179c0802208023950006fc80f60800373171db0801a080035f00f3148018c9d3c4005e02901000380801af302e7008034374ad80054080121f28ab5080740801df90097b881c20f9c2c003c4191dc008a080da0f0008f880040803aa5017d308006080130d000f9c8006081231f001db8803208028130ded1c800a12b3a0006c0fc13800120ba23400180800b650368dc803608000d31400b8806608002770b787c80f00d2a14004e08181d5000a80802a1800007a8c12c805a08038a705eb788200023ff801e61abe64002e7391100108080144d1f5840802a0dd34c002004c9840058071a0c002608005cf00b4d0804008052ff001a7080140c7b6800283de91800420800a5777d5c480320260f0004c970a8800540800cf700bcd080660800b15a70ae480180800293016584800608078dd000ca88036084956d0002f4800608006a1048b70803c8b927800b6,
  0x21a5401780a79c40084080205f00ff3c806808434c300045480300cb9d4001003eed400a20800089067c50803606c3e401b2080085f0194e0805208001190176c480480803923000c3c827c080017503b7b4806e080383300074880b408028c10026f0800c90ff38009007655801309093a802360c1bf91000004804c080008b0578dc800e085918002e03e724003c02bee4003e08003ad029bb880420808f1d003eb4805a0802eeb019030804c0804a890177d8806203b83c000c1b811c001c08016250174548012080050933fea0807a0ff74c001c021d2c02a00882b400080854c610000dc801208006850344808082694af4020008011451ffcfc847eccdf80007a08110930000ec80120256480070028ba80014082718d0003a080780735d0000c0808c6f000458801c634920004408009a3001d3880300803e09026558801693ecac0026,
  0x8020ed0765cc804e0802c57001e4881504bb1d802760800985014ae481740800599391c8c801421ee54004802d724003a08004cd005898801205820c0318785ba400448727ac001e080179b00a9008052088184b0000b4804ad9d3180012080022d3127248034080006b08001b7049a4d0062679dd800280806a6700c6a88032080048b016eac8006080623b00bb18800c080667d0118a0801e2461ac0028028adc00140978f5b000014801215a8c8003608097d3000184800c0800d790015ac804e6f1ec8002441aca0004229ddc400300262ac0058024e64006c085817700020480149228c40174080ec4d00058c84803ac81c006406c1d4004e080392901f680808a0806b95003e4c81740807b37003714802c2bcb4400060f3f20004e080079f18767c8088080065b069024801e0b1d68000e08001cf00a394803c082a079000a5480100800305006d8c8044,
  0x80089f00f6488054068a00002642da74008208008f50026708026031ec4002e082316700055880440857971000080811a01fd2c017805ce2c008a08000a308003a1029f59006804ccd800a21da3ac0004080108503174c800c08002c500dd0480200800469226a5c80e4080326300193c80040845091000054804208001a52d9d8080909178e0005609131bb0000148198cdb884014ea65fa80026042c5c0022080039700e89880360df56c00485c3d0c03f6080018d6d4af0800e080253d00757c802208058f9011e50805cd6589800406d723800c008037f3015f1880c20809203008ec480e208008f91da8d080a413e20801020808dad000a1c800c0df334000408845c500002480920817fdd002380802e08002ab8165dc800e1e82e80060080061f0025a880a0080483d017c28802a080026b053d2480e60809cd90032a880101986780002081e26f00008c808e11f688002a,
  0x801a231495c8800608082d500e2a481021d6d78000c080009d50d480804a414b2c006a080016f048648800c080259f00090080c60800167057abc806808a91400580831d6f00015c804e94dbf800140800c25582190800a02e8240012080109d1bd27880540802fcf05f1f08006080210d00228c80540800b51005f04804829f93400f00804c2100adc48036444b40005c080010102b9a8803cb4bdb000940803871034c6882de0800a9f297ac480121277080022080071f026bbc80246566ac00300802d1d07257c8024a1ef74010a0840ceb00014080a808000b306bb9080baa0767401d205935800120801cf3002c0480325b68d0001008006830731708056080055d2598c48012a8c7600190761ac0003c1f5a0800240806209016c8080e0080017f080062b012dc10064902c28004a080137b09ac4c81661a380800cc080637f003000814059338000067b63440166,
  0x18856405e6080763d00028881bc080132d00f3f0802008001916e86f0802408001b10583b8800a042c0c005a02bf2000680803ea1002810803c03335800045f89b00038052e2000420801c2d002594805e2a61e00008208430004e0920cc008a01a260000c08004bd0a8958809606d90c004001d634003808379f30003d480180800a39009ea4805404355c005a08004cf09e260803c028f4801ba0614f400140b8de400344c1bec007e080551b00181880360800757002afc80260800ec301e5508022bf277c00080264ac0006080ae590012b08072080bbcf000dc4811408018b301926481a45b2cf403120bcd58006a0800a7500a71c8062038b0000ba080a7e30006ac800a08005a7105828803811c038000a5b395c002a0e7660000c08000c7026f28802601a3e400760266100012083eaf500036c8042,
  0x8008050148b880660814840066025fa001180806cf50006f08014081f97b001858802e080c7190019bc800e0806caf0008f080460806c35000d44801a08028df042a30803c0803cdf007708805a080c1cd00a324802a080023900901080e408097250003b8807e08001f72b7b6c805802106c005004bca4002a01ac18004c0803cc70011d0802a4c850400120800167249618802008444c700003880a60803d0d0172a482ea1d8c4800ba080686b0011bc806608010870988e8801608017a5000cb4805a081698d000108801e0800be107fcd480060801763126ab0808c080f06700089880480801a2100180880a809d55802800811a3b002e68808c0802ee70049c08040a74e40012c080009508001a501db99009c080d567000a50806e0800251ac8794801803e5fc0004080050b26ebe4801a08016d9006938804c0844ff90002d0800c0800d8501e55880321154d4000c0803dcf007f6480460801795099bd0804a5ea00c005e08717b30000608056,
  0x800509054520801c1c1808002614d69400360815f43002b9080700801c2d000b1080300800581099690803206ec24011e08013430643b082720809faf000374806008012310aa01480d608002ab09c840841601f43c013e1382c8002e1002b4005a08027ef0073388044cc3400001c01c81800fc85e6900012049764000208169b1000278800c03b210001e083095500005c800a0af7400050086e6000220825ea30002ac8002085d19f0002a88004072cf00050080bb430003508058678f0000500800be109a8e0800a2790b4008c5b48dc008a6915e0003601ac2c0126083d7d5000178802e1f701c032a02f9e800ea5e058403ce0a5e78004608043eb032e5c800808005f305c684803c080071f0072ec80046529a4001422a8b400100a493400900809b6300096c801a01abd0003a2576940032,
  0x8009eb350988804a0818a490002b4807e6c0de8008212e64c0014080075100a90c80280b1204015008000610800337032f6540f21d0e580178080013909070882300ccea800be0851ac005408000e301eabc8012080010f0c8fa080200805d950005208010080074f03ce408068a2eff0009408000ad01ace8818e080028d01030c815666b200005a08003013a3f7c800408003df00b76c8056082c99f0006b8803608044d7000e8cc02208001bb97a4188074020b000010080006108000f10538e1003694338c000e080003509d088c018054db80070089028007e10ad9c008a2339e802fc07b2c000100800755103b60808408006070f8a4880140cc83000364df624010c08354190001d480c60801145016260802c080268f03ad9881d2313f4401700802a2f0129c4804804fc7c003a03f000003e083b0d50001cc806c25cf7c00700812fe500012c800c0801fbb0030e480aa,
  0x89b95d00003c803291dcf0009a080130d0079d48060080293f00e1b480300815a4b0000cc80aa0800827002c18806608000598461c4802808005fb00ac4480ea02599801c8080050b0ef718805a022704003e0253e80028080089b15280880f009adc05000018801a5158ac004808104b30012ac802a0877f0f0000b080240804b85000368803c264f70000c0fa8e80058080509f000a68832a06f6b4037ea1cbc8003e080c5a100061c80420800665427318802801c09800360802f6f0041ac80b002858c00841bcf44003a0800907053340800e07bb5400040803d7506771c802c0503a400423ecd40002a08005db0b33448054041c84000604986800186dec6800100800049036ee880180807e05000b28805001a288004609807c003c02109c0014a55204011807913401d621c65000061d2c0c00302a415c002e,
  0x79f7100014083e1470000688004080022300c360805c08023c9003db88054401cc000220810d2d0009cc80660800107112650809e082124d00083c829e080ef4d0003a8818c4daa2000ea081208b00219c813801bb3403060800ae5001fb080a808054e902a18080080801f0f01a9f0802a5e348c005a08003fd224d38802e080010f3dfb24800e08000e352c5708010085e74b00003080320a74440082376e1800380da5a8001c5e4640000213d44c0024080bc770001f480161f3248002a027624006808021d7001b4c804247fce001aa0ebc94009a04ba6800bc04fd6001d47c035800a209475402ee092ae800700800d1f02f7a8803670e09c001832333400420801229061818803c0800bb700282080061295f400360803bad000f48805a08052c70020dc803814ff24003a080e7470001b080300800a81007ad0801208001af02efbc800c,
  0x800bfb003c74803a307668006e72568c002803cc6c0030082307500068480385ba7dc0028088b84f0000fc801217290800420800047038de4803620c0280032046fcc004e05a2a8006c5139e000349ec3e8005005f0c8000a1fe1a40014080040905d7dc80ea0df238004c0d917001021009ec00360800f59046b0081e00810da5002f408096080071f082d6483780801fe70008ac82162d745800388f324800be57f8640030081704100054c803260ebe8004882dea8001204c24c001e08012b9002ca88018acf718001e080047f0061648084080243d00221c80240593bc002a08032cb006268801ea4c51c002e53139000aa08622d500002c8006080c51d00013080420e75cc00e4080029301dbf480160806113023a788020080059f004988803c0961d91000020800a02190c002a0800f4d23599880b4,
  0x145d9c001005202c000e080e1ef000b988046081de9f00078c80e4080055d00db2482d21a9fb0000c08044db00510880180804faf01176880fa0cd2cc00ae2b0ba801521f417c00e40810cd50029bc800c026b9c001c197ebc00020800089033dd8809403c5d000060804f19001ee480780800dc900fa74801208000e5041b5080ce047dac00f408000a302229c800c08012af002124801e1cb7c800420800edb33a20c80aa0800419055960802a033274012a08000654d686880d4080023b023e90800a171c9c0302b257b800dc08005c900978080aa080efe9000134810208005fb07cbc8800408003977246e0801e0801cb5004e24805603cc58010e021a84000c080252700076480240b984c005a0220b800400800e2f00292880300800f31073398808a25d2a40006080006506dea88078080b6a5000498813e0ce6f402780715cc0216080105105f98081da,
  0x995280024161d30007808007e11691a080380806f53000770819808008bf002ec08016c945e400120808b0001208013d5326e8c80022424380058d560d8003005c958000c076f2000540922380050080cc8b0014a88054080314309e0f080a20800745002abc802abedcf800b43528d001fc080079f5b12388018513738001e08000a72839d480d206bda800d82c0e980026082aa390003bc805402709404ea0800a9921db30806227fcc4004c0809581003f24800e2f06d8000a3e598c005c080008301b724809608017f5009ec080ca08058d50004a48002080020b00c088816608065ff00350480020800b4700a6e8804c2583c00020080018503488080120804bbb01697c812c0a161b1000014813e091888006a0801c8d09804c8042080c7bb0002d080840905a4300001880660801f67012b1c801e89b920012c0800329011718810e082170d00039c8044,
  0x3a5b000580807b1d001aa0801a02267c002809e12e900000c800c025bfc002014614c003c8d8aac0030080164f036bb4807001cd1c00b60800907025f6081300801b2518b4c0801a0805ad300439c804c2279dc001208010b10758d080180802d6100be20801e08015b500125480800802089007c24802a0820d5900077085f2139a9400f80802da10077848034080085f023fc4801e180fa80050100002b148a18800a02502c00540812eb300036c801e08011810a4a0080541df328001e080349d02e29c8026080277701f810801606422400380516ec007e080116934b9288094080078d007b90801a02893c0064045474001e2dac68000208012bf3cfab480340806fa300c62480928640f800244c5b0000e20802a65084c9c801408e9f401d819f9bc01a6202c480492080332f017dbc806a080602f0023a0803208b38e500008c801e13e9800034,
  0x33644000a08065c5002f58806e0800581846aac8106045c30000c0800f6711fc58801a04013c0012b5ca0000363fb314001e1eb128002e072bac00b6100003b0e6f50800a088f70d00003c8030296f7c0032080051b0309b880060826b630001fc802208b29db00004880060216b4003c085ecb1000054813253fe80006e6b132c004806003400ee0800101080017f03694907640800eed02ec90803a080102101f02c800802377c004c10a6c40012080015bb5ed5080200800ceb00b1b080420916045000014803c120d7c001c0806d9900c65480902baa3c00060811cff000db0801a080035b02d0ec8036081f9bd0000d0800408006f70f9f48803c0860ff5000030818c082b4750000a8806ea1b69400280808bff0054cc809205954801001c95a800b474ee6001ec080ebfd006d088584080177b000a4080060801db300274c802a04e86000344f60f80014,
  0x8016e1000fdc80522365b0002408053f3000978800e0801f0d0037c4801208003d704dd288030054fc80024d43ec000f60800d8d0022c481ce1512b800700800e270067688018080047f12d968807408007d313d0c08010d08720007808000651774b0800c080029500f3a8804e080018d08001b1153d45000808004d512dd3c801002c28c002c0800907001f848054a8a63c0078080089f048d84807808007570b75e4840c022a04019e05e0c801c415821000a608001850c795c800c16707c0050080016710e7fc80060ef800009c08037a3001598804c08008bfb705708096080059302ddd4810208002a1080055700d501009c0804325016ae880140800cb582f2a080124ffffc00120800107030e08801204d0740022056af0006601fcec00ce33aec80054059d20003c050c9803a8b9b4c801cc080c4910070808242a88b04000a0c65b800180801efd0f76088026,
  0x8005fb3f05c4806c44679c007e08008db00693081103232f0018418d7b800141ac30000522a62dc005408010a31a487c8026dd921800280a0f08008a08008ef5ed09480140815589000b54804802d40400060ebcc00004401058008c1492a000c60827293000334801644512800560800985695d648024080a1410007cc80e41e8a8c003a73dc2803ce08000df0e33cc806c024db40028080082329f724803e080017f01f808804608664b1000024807831df04001a080060700aca8804003a6f800061db5b4000e3573e00190080204d000d8080f6375d5c002c0f7a9c00a8025a0c000c0800b290ac7a48004075984003e08036b9034210804008000970219f080080db94000a60800cb5091fa4805c1cd8c404ba0e80f800207a05b8000c080017b16b73080ee032874005a0808eab0019e08026,
  0x200bc0162188b10001208001910bea2482080816ceb00036c80ce01b1000226ccb9dc000e01f5e8005808011e71b34388032033a54001e081cbd90000c880a2061bdc0288080545f0010f480526f6810001208edbf500003c8054180000d6e39ac8008080977f00692c800a0834a8700036080060664d40006082418d000fa8812206cb2c006008008dd002594808e080037337fe788062080754d0002bc801c080187d26808c802c08002dd052a2480ac0800fad01bd5c8042020e68011c08049e10014c081f208000538cddb481b01ea97c0312082a22d000118804608004eb0111fc80361f94a00006080097792bddc80080802e3906532c80cc55df3c003479ef6c002c61700c004208001b100afa88076080064116437c800603fa50005a080010d080022305211d0072d9ea38006008049d300cca880500800b93002258810608004fd0051cc813e08000e9016410800e08005cf13a7c481d8,
  0x31e8e4000475fd440024080024b008d0c8092191b40006c08000e58b19088120080045d29a92880d608009f700354c808cceeb1c007851a3ac012a0802b7b001560806c0801b4f188418808a082367d000084803e080166901bd78801e08016eb00170c819203d6d8005209e53bf00000c801208002770105f0808a080f6530001a4803c0802ce9008dcc803e35dda8001c97ac70000e0817fc003aacb54000560802507007b44801e0801b6b137bd88064080c3b5000570805413e348015c0a25d005940810f610004c88036080137b001c8c803008005d501827c8008054284002eb2ad30001e08183b90001ec808608026ef00765880de081437d000ab48012446818002808015c5008928802008007cf00a8e8803408000b38ac030803e08215c007c08166af000174801405eab4003c05956c00181da7e400240801f490181348024181b8c001008025f90984548014,
  0x97fe80070080085300ee9880327b8c0c00fa0808e001e808000e901d2d0801801dde0008208002dd1a59ec804808074fb000b648512081328f0005a8803c6a4930006a096b1c000208007551246e880480800083062038801c0802aeb05c490802008017950525b0801005e4d0006e35b08400241a22d400280802ea501a7b480960803707007890803608006653865ec80180800e21029d0c8026080006d099908802a0800c31001eac8016034488000e08020ff0036bc807e08031a900143080dc08021f505b81881027a50140260d503f4001c0800119035acc803e52b8e0001808000b503409080360c784c005208004c70088e08002080485b00ec4480102213dc002cb16a240016059238018c0800a9f129c6080ea0ea2ac02fc0bac4b3000004800a08001fd007e0080020917685000014803c0800f17104bcc80460821f0d000078801208256b7000174803808015112959948018,
  0x8019b1004af081e40804d8d000318800ed7bcdc03fc01bb4400b2080052f002c10802c01c118004208021fb06e9ec80041b665400920815ae1002198801213e0c40004080002f05d54c8042080148d001a58803c01e840007a01a91400f00804b0702e4148004080cb170001ec806e0803bd7034988801208016cf2cf234800c080028305013480107a32bc002a08e0503000018803008000d3123e28806c08000950bc5e080540956b8f000018806608002f501695c81f80a1569f00000c82b40800a75d8a23482f208001333d1e5080c617b44c000c0800aa919b3e4802c31999c001e05ef78000a0800d8d0014ac801e091f62900001880a401a7e0007e08010b102d454804808117d10003d4807608976c900010880240800a8b008b2080620803b21014c9c801008001f3015804801a08000fb0140088018,
]

theorem S0 : RSFrame.seg 52999606000000 52999606997660 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500145450410111154415414511414504541451515541510414504104111404401110414504554514500110551114454050511111504410514115041450414454111010414505401515555414454155114554514055014404510144010405014450150455514501510504455514514114414405541415504544511051410505144450414411455514515504510415544511414514510514405545551511515454551514555554515551555515555414550415554515555555545551455555555514555555555554554515455555555555555555555555555555554555555515555555555555555555455555555554555554555555555555554551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999605991808 0x0 D0 7589 = true := by decide +kernel

theorem F : RSFrame.finOK 52999606000000 52999607000000 52999606997660 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500145450410111154415414511414504541451515541510414504104111404401110414504554514500110551114454050511111504410514115041450414454111010414505401515555414454155114554514055014404510144010405014450150455514501510504455514514114414405541415504544511051410505144450414411455514515504510415544511414514510514405545551511515454551514555554515551555515555414550415554515555555545551455555555514555555555554554515455555555555555555555555555555554555555515555555555555555555455555555554555554555555555555554551555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999606 * 1000000 ≤ n → n < 52999607 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999606000000 52999605991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999606 <= b) (hhi : b < 52999607) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999606 52999607 RSData.cov b hb hlo hhi
