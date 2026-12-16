-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_23_b52999597
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:26:39.364224+00:00
-- url     : https://prove2.me/submissions/1038e2f0-ae4b-4c08-bbdb-e7605feaa1f2

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999597. Every even n in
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
  0xa37d0700001080220802a9d00b484800c73cb8400480a3af4001a080f6670003508048080061f01108080fa080a2790002948068135d04007c08003d1cdeedc80366df368008a08000350685ec8008d7a55c000608045e30186b880040f1aa00014181ad8002208039410071c4804408008290028dc804e086a8530000b0804643977c021648b118068c09059d1000040801071c5e0002402eba80054b967900014083371f0001e8805a02cf2c001c04053c004e90ba00002601c2f4000603f8c80004080003d0e25608090135180006e026144001e6f8318000c080763f000250800422d178004208262c90002dc80060805171000ac8802a063c3c0006180000dd457e880021432dc00b408000df0247fc80300816e710024648024080a837000d94800a02301000268ef114002e050da800860b53341602,
  0xf721c001005e4ac00800800133079d2c80420a8d1000824e5364001a08001cf01af1880040bd990001e0801b9d000c9c8042080020900f2d0801808001d302a2408018080085fd052108050080319100463080a60806c770021248006080074f0074b8803c08016db00186080263599740082080448f02f190802001a6300220080041b08295081dc08a3b1700002881c008018f51607e88254080016108002a1057371020e8cebb4001808074b900087c80060800655496218804405fc90003c0a4534b0000088054148690001e0800443023b34802808004930b238c80140853e1f00004480460ac23000a80801df510cf20802004b160002808007790c7b90800c603f4800740802f75007850800a0800065080011b0f0385002a1ae30800321c1044029e75a24802d88bb6680096454534007c02ac0c00060805e570039a8803608338950000fc800e09496000c008049030046a08018,
  0x8004a9311768804608125b9000e1c809c08005a76dca4c800c2f98ec00020800257015088802808005cb9fb5088002c78374002e080015b13eb888054080061f1a7e70806c407cb8000c200000782ba80c042038f7c005a08b880500007881861455b401020801b590051a8837295af2400a432266c0012080166d02426880585be708001208009f5002eec802083020c003a1dc760001a0800e5d001f3480c408026d50308f48036084cafb0000488008154b8800a208003f100c26c80060230c8009a0804357002ab4803c0800fa100135c811408002f500729c803c0804291001554800c319adc000c0800209031cd480260249b00024030698002a08009a963903480ea08040a30006a0800a049794000ec592d0000a2364e4002408010c9090c84801e08149a50005b8807e080093501b15c81ee050e00001208015bb000c748114080223104ac0c82f4020dac021c,
  0x80f563001de880240859339000180805c767ca8002a0953d4008a080039702b660801e08f178f000014802a079490039615b06c0036080050909714880221c00bc003201c8700022081a5cd000114805c08083e90003f4802ea5a2a8004a0800ae500d90c8030080020b02ab748318021db4017a1cc9a000d80a365c9000010804c08009c7230e6880240801d711682d0802c128b18000408006ad002bb0801e3a2eac000c08011f50042cc8018080d355000a2c80144369640028080013300f06c80380d4fbc00b20800dc70ec1608018080dc85006030801e08000b5133d94809c22cee4003808028bb00fbe4805e6435300248081edeb001000853a0800607009664815c0808771007ffc809c1ae18c005e923d600006ad5bfc00120822e910000908012080019106f504800e09fe575000010801e093e9c002402cc54003008026f5006efc802e08080e7001ad08044,
  0x4e070005808030fb09ea60800608001bb023f0480065dd5180020b1a3a802f801d98800b613652c002e0800fa7034350803c08000893b6208802c08003050050c080ba03c5b400be3093f000de080081500d6bc8080080002507be6c81240449c400660541800080080dc0d000e80808441312801f0100338001208450e300006c8006495bb8000867c018002408000ef022190804808007cf004d808040036f00001208bd5d10000548294080050b08f9f482b807ee4c00320806ca9002aa0805a020d940054082b6f90000d4804c04beac002a080457d001f68802c16484000223a359c007204e0d800420800119039234809c051b7c03660800d4f0023708038080004f5a74e080123115f4001808002d703b8c48010080360700105c8002302488000c08026b30016f0800a080009d020e4480066f12f0003e0810c6700233c8016,
  0x484f100204082cccf0004d88198b4506800280801ec7002838800611c1e4004e08009ef18de0080120809b17006b1c801e477660003eb900a400160803ca7002688804e72cabc00988cabec0022080bacb000d08802c08001b10190708256081ee7700120c81ca01d890009c08007c30244a8804c08005d100bb80806c085dbdb0000a88002080015b080022d01b275000a085e36d0000f0805a0803533000564802c166fcc0006201908001c0830a190000c08090080006d079f208200080006517d920805a0803ba50555ec80be080022d230df0801e0a305c100000c82a60b0a48020608096cb00319c808a02d658000a21963c000601ced800380800ab519a70880780478d8000c01f61000ac080069d01cff8803c08017b3008d60805608052c900058c800a0800871d24ce0809008003cb02eb00805a0800b1102d0fc802c08004cf08a4548018083541f0000a48012b82d6000660846e2b00004c8102,
  0x7bde0007a58387c00242f342c01ae08006a3075438800c1a24d0000e080254f00164c801008012410b601c803e2562380006080db110002a4801e080834d0017308028d844a000249d49b80012080139f04080c803c0823743000594806c7d1b9400200805bfd00ac7c808e08003c702c238801a94d9b4013608002090b69b88414080008b08000df0c7e0103ba0a5e92f00000c800c080143b01eec4806c0ac0f2700000c8032080010f080017b017649002a08000a708002c501e62d0048081126900458c80240ade34000408600a7000054801a082775b000e90807e08028c10007848012080161323b390800c046b9800060802e1f04bc9480180a4294001008018350024cc800e449ea00172082601700032480080800b9b280e5c8034080003b08009a303d95d0056088c77f0000c880de080114700d9c48058134e44002a09a557d000018804411b610002a0827b1100005c808ab648d8008a02a794020a08030c701d2408108,
  0xa9b4c900000c80868e6a50008810d0a00060024ea0000c080131900946880300802ee702e158803618945c0032692ea800301d5bb800700817fdd00094880609f5bc8002a080491f0005948066072a680014080391d0099d080060801145002f6c80700333b401ac080149f141a54802208392b1000468815c0800035080020b271531008c452188033602907401c245de0800f60801625207fc4805206535800300832e7f000258802605d0f40052080003508000d3880f690018080097700d008809e08007c301bb9c8010080030500a92c803616353000560805471001dd4802808080a5000b1c805608001190800239065189014e0809a1b000bdc805a0814b39000a98802a080013765769c8008083871d00037c80280377f4000ca997dc0018de1bb4004e08008e10087608044146ba80106041db4023603a820045002c08000b40807a93015f8880120b165c000a,
  0xeef08003208c506900007480125de360001002bec000b04938200130080032b02c58081c80800edb00ed90801408010c94289c88012082252b000d4c8012080285d001180801e481bec00900844a9b0001b4805a0800e3b0eeff08108638de001a4080035b01aff880240800337005e30809ca642a8028e038fe40046080328d0016b080244e41e8002008001fd080028100788900c4100002591d7608006c0df2c00140808d0b001f94803608021e9018340805edd0dfc002a0740d0000608003a100a4c4800c8bc434001e08001154d0bb0803008003c7042bd0800c08025bd0157f880b61a1e7400362499800034085b8c500016880fe08051b900040480cc01d69c034e2130f8008a085a74f00010c821a70b2a0026c0800463005b1880120808ebd00115480720e30c0004c0719b8003208074fb0014448004080024100c66c801e080009710cc80806270eaf40040,
  0x800acf00188480060800a210f23888014a64270007e0801cc90afd4480a808299170000d4803c99ea64006a3c28380014080121d2e0f308016080230300cd1480660802419005d7881869beb2401a60803a6301636084fc0801f97000e8881b2b652dc002e1b86b8001408013671f0400802808010f129f6d080120209ac005a0e8ab8001808023ef002ad88008080872b006a18801e6cc10400461dc6d0001808000e50a3c20803202e4bc00127b4a18001e938e94006a0902280020251728003c080011b64fe10803a080064902bdc4802a0801273016f088002080024b15f9a480060835ac700014880707cbf780008c10088000c08025cd001f9083ca0800ab511538c82de0800f0b0bea2080fa080decd00051c823408005b30b95448060080021d13bb1c807e0cd9380044295e80000a080116300f60c800e09a3700006080205f00b6ec80040803c71000c0c802a,
  0x37d4a800120d461c004808003f1038e1482604fefc400cc02689404200800c11002aec800a08eb2310000188006080a7950003cc809c27a68c0002080271901ff6080580800e4b0def308018027a8000780800949014d30801e086082d00009c803805fe4c001603cb58002008165c7000928802e033fcc006208008e92694c880460498fc001a08020c50c4e6881aa08160f700157c84ce0804d290004d8824c0810f1b00557080520807c3100189c807a080010f3f63c8802a01bacc00180801c5508de2c80a0080a28b000cfc802a080040900cc60807207c76400260c90d0003a0800419004c2c8012aa2518002a082996b00099c80020809f7d00164080100807d1b0004e0802a02d4ec000c16eec4000608071cb0097088072061974001469226c00160cfed00102081467b0005c480de080016108001af04a0d1004a0807dfb005824802410d5b4000a080990d0006c0804e,
  0x8ae00049808001a5680890807c080fb47001848807e0681e40014080123702e2748052110fd000088b5e0000540803ee7007a988010080006708000890c8ef9001e0c2b5c001a2d302800821ff10400140800acf0a3a74800408007c902e5e4802a08004555184c0800e03d684003a081a197000ab080020833a3300014c8040081225300023480660800301009ba0800c0800d8700295880120fa71c0014044e9400fc080671f018f2c80460745080222088d7c019ac9fd00026808094a50057f083d808017d5051d80802a02853c001467bac4001c0507b4001808003cb0fb6648050086f113000184801c041c1c0002080003507da40807e0801d9900c074803621b0c8000a0804e910009fc80240940e6900002480142ee8ec0048055244002208000b357660080c808007c900bbf0801008065ff00735080c20801aa7003eec804c085b8f50000b480020802ddf0065308094,
  0x828def00040880148792f0000c190d18001008005810eaee8805c08004eb01cf0080100800fb500b2e0803e08007bb03578c80b8080158305a984802608032d100ef088088231318006e04dffc012c45d40c007c0800bb91e5d9c802051cd240072080156705c438800a0805deb01b87c800e0800025105668806a06d8b4011a0800161108330800e083c26300027486c608133390003388022034eb400121a8b0000080800d85002c308006080360704545480404762440138082acdf000744800c080002b08002392533750020877754001c08030fd00b79c805c080378d000e8c800a3d810800380e05d8004e080008b080020b0a4bad0028130d4c002c0805e070023ec8084085a1f100002c80180805a85002e348040033a8c00480800c9100b6dc807e080116f0187e080120802ea30076bc80b623da7000e8609cc00122b89844004e080049d2fdaa0802808f07000808951f00108,
  0x80387100551481ec530de4002608d928001e53599400040c681c00080800061b198e48028080c34f0003cc80060816b83001c08802a0855aa70002948008080025116c82c807e080544100768880220831fc032a08005150077d080380806bbd000f20801208016ed001e5c800608032b300cfb080841e8cc800be08043bd001dc481160808c1d001840833a0dbc2401b6080092f82c4a0801a08000b5080016103d06d001e065e900054283f5800120800419010cfc800a581b50004a08175f900192480180803bff00055c80046dbf9c007a0e857000120804205001304801c08008dd1d7e64800803dec4001008000d30bf5bc806e1981a8002410a4a0002a0800a57006de4804c074afc002002038c00be0800c950334c8810238fed400a20a07d005640800d8b001338804415b4a0007806c290003c080c3bf00026880520832b3900021c8032080016711e63080ac,
  0x29f8000024081171d0001d8802253d5640006080008350e0f8803608000f12bd2448002b042d801a40dc610002408006492a54b880040e2920006c0493980200026ab800180800dd3003ad880c0554d0800be907194000817a0f4002808003778a927c800e7501a000160801565006294801e08001d31874b8803c08001a304da00804e0829baf0000cc80300ad46c002a08003b30071d08024081de8d00010880980801d21004b2883de0807c930001f482160a41700004157b7800060800095039edc804a01f6e80028adf8f8002a01b9cc00140bfbe40252d14bc800a83d27d800840801efd01bb60806a08002f901c1c4801e080377f004650800c080033702971880242427900006096e67f00002480080e486c005214f490000e7bbc84000a08009f50d6c8080680800959416c9080be08062ff018bf480c60f8c280366,
  0x810dff0003108042085e2eb0000a4805418e05401560801da7149cc8826a04255c036c0468bc004608954790000c080066eada400060819d65001518826c3a0bb0013808605f300022080065de194002a0812e39001b80800a16146c000c0873da5000084800653ddc80002665134003a080046306b61080420800185061be4800e023330003c08a3fe5000038809a08004cf071d6c802a08016ed000bd0806c080042501f2a880240800c1108cf10801e080107b0866c4800c080075500ca44801828d3c4000608018130043808054034998003c1d2aa000784c569000b0083ad3f0000508082080eee1002bd4800e1bb330002e08000f110bd8c804408008cb1c63f481786e6a6c018c08008bd0174e48086080485b01e878859208056b10005dc80663c2088001219986c002a0804b85000b1080144d060800301963880034560a600042027e1c000e,
  0x3a8fcc001208002870800407018e29005c0801cc90030208012080067920e274804c9adab4007e051888002617a704001608008292d4bf0806208009a30078a480d20224680004398940006208046f902b62480280806fe30120fc805c0239e4003408fc7fd00002480080803fad052d84806c080585d00044c800a080002b0800133089a310050080026b006c70800c04f4f8008a08046e500134c801c08069d300d7ac800e08519fb0001f08046080025908002ab0114e500ba36b4f0011c3b4388001602a0fc00386a4f3c00840800b6509e914804e08008530095d880045eebd00050080127104c43081cc0805bf30034c881860802615000da4846a0673e8000403bdf00048080007108000b501fa410030041b20002a08304330000b48002356408001c08acf0000e020474006008016d900922c80220b40300090025d1000207fb6b0003a0b760c00320715a80054,
  0x106fb0001a0807a0f00851c8018026e840048083951100017c809001b5b400400800371080052700849d00b0080156705dd34807e0801a9302b1608040080048109b3a0805482ba38000c0277e0003201cb7400360805b9701ef10802408005d5857708803a0802c9f00a23c81088c46cc03cc080092b0e244c830c080303705079c80e4094f4b300000c801a44d5d800044c7310005608085a30004048078dbe884001e0e0608000c0805afd00992080300812efb002cc0801608000a3080017f08c605000e081288900050880420800617003d548096080011b012688807808098a7001298803c080058120b2a080162b85c40056d8aa78001805af98001008007550021188038036878002850e9c800b008259ab0000c880ca0824a2d0007748042081b2f3001980815e12184c00244848d4002e0800043053ca08032080042d00c2ec803605119000cc526b08001608011390f7fbc8528,
  0xa0e1e0006e099cf4003c6d12fc000a2e8eb8002a0801c130033cc80d2022ec000787039b00002080023b020944808e0802dc5093690809e08784ff00011c805a0801cb70057408016080ecbf00192c801a080e369002da0800c080be070003b880461a94fc003c06300c00020800185080020b01c941004e08006530545cc801244f480006c0815d2b0002d880840800805180a6080ea3741a4024008012530075bc80180821eab0007fc805a0d9528002408000d303c6e0801c025c68003808155f5000b9880300802a01004118800a080277f004194802409f7d2300000c80720800f670756a8808c0800bcf0019c08244509f580084080033d048ab082d8080058f0b3f80802e08000f1159d2c80420800241032ca0801e11be840024cf6da4005c0245fc003a08223002be081770d00015c805008000c135c954800601e7780004080048b05544080c608044a100abcc80020803b390058d08010,
  0x801f0d0de9308018081b0e50008a080145b3d180048c992a801021ba1a40016993e280036cc6e04006c0862ec0006080062f07baf8800e02a2a4004c0a1623300000c803c080150b0032ac801a9d6978000408004cd0127808006080a38700042c80060802a130233e8808a0348fc00540803f3d035cac800208201b300041880601aa7e8003a080047f0b585480365ed0b80056090b827000034809c0844869000034809c080169f0dd3748046083d9990005a0804e07698c0018cbcde400fc0e09dc03440801b9d001874848001abac0016058698001a08005f3035da4800a080074f37e42080480800151558db080442c02180048342ed8001e47a094002a0289b8002e08001a3080033d02ff95000cd27a34004e0215e8001e0807bf1002f948012080749b00ae48801e0802ee700180c80667c0830000e0804f81002da4806a17f70003f0,
  0x14543c00cc080d4b100029c804e027e20007608418c001808024d90bea94801e0804207000378804e08005c99c87cc80e001ae7c00a0080024b022dc4803c0e5c8c018c38d7a40020da4b14000c080292302462c8022080003d08000435847010068080412100265080060286fc00a20803c11005d2080d6100007f04e12c821070125c02d2085d3350001f080064354cc001608ab580038124f8800460812725000f9c80240800fd301851c800e080017b067bb880360813f6d00236c80dc020eec022e39e74800360fc1440090080434f04eeac800e2038f0000a07a034004208000b30cd03880240800959586ef0801408000c7035c08800608016eb00d0ac80160800641004110807e08002330507cc80fe08011450057b8803c080874700dd00800602d22c000408089b300b184801408003d102ebd4806a53c250001a081772b0003f481440801de104dccc803c08005112084448736,
  0x3bd0c00063e4750003203112c00340800d0102907c8020080b91500239c80100800dfd0555e48014080480700031c80340b4924001e7a27b8001e0801c7307b96c802c01b674004c0801aad0e25cc801e0803ee7007cb0801e0d18bc00c808005574a3ddc80820801d3515c8408072029eec00360800259367230802008003e5077e70808208246550000b48210849f6c02ea0802bf9002588806a0801d7d005dfc803e0e9de8001c08005f3013fb0807808000e5016440800c659f58005c769b1000100494d00104080692f0014c8810611d1740138080008b08000f144e0750006081b7130003c0800808000a301d8f0807c1c5fd8001a5a366400661d6ed80058080016700f738802c51a39000c4080c61300763881b80801e8f079468803605a6dc00a80801b73010f54809a0800be137cae880aa080321700c19c8004080050b00af2c805607edc00370aadae00086,
  0x31f7b8000e080030144d4cc80760c4fb0003208004fd0292f4800608009a900e3c080d808447b300035080460395dc00260a457d1000008815c62638000483e8130017a5dc8fc05b802106400ba080059901e39880180807cdb010648800a86f52c00140864a1d0000bc802808073e5001164807e0fbd60003014490000ae080010703cf0c802a08016f7008310801a0802ed301677480461770f00018083aff30004e0801401c0d800043854d0001e113ed4001e0f4338002a02dce4005a0800e75000ff0800e6efbe4005803240c0044080351d00094c8030238e7c00840811b4006608001bb08a3288456351ae4034e08043070238a0804c3583c8003836fa8800700818c07000e588008080021d01448880f0080006b023578803c1220f0003a0a808df00000c803608014210017d080080825d2f000fa0802208001f700cda48030,
  0x800bb9001b9c826ca4ed84000a0807b01000330805a0deaa4000c0835f8d0003fc808602885800c4085028b0000f0801425c448000a1436c400a208000530430508026080076d006c5c8252080dd87002f2082920800abd042e4c802608007e102f03080120571240054082124d00057480280801393003c0c800cd2a4ac0006080587b0002d080ae0806863005934803c06144c001e6d7e2000080821e75000c708012080163d0024a480120c3d18004008005ab0310c8805c2eae1000940809d2d0005e880140800089033740804c03592800b0072ec800460805c330005c480a408016e50e5624830408004d5011e2c83b408009770585e4826408019b10029f4801411092c00120845cfd0001708066080078b04603c803a03867000140800035080038b16b029000c080016f08001b701d511000a080010f013e84803e0802c39003ee0800a080046302301c80020814011002bd8801c0be770001a0a2c8c0052,
  0x843dc90000cc856a0800119080015b2aa459002c3d8590002a08007cd008944801e0805b1f0157c0806c0800175080035b0105f90010082d2e10000a8804acebbec00480811cbd001a54804e08000c705d1e88028080043f148ed880020e342c0066080074b105d78803401b90000180ac7d00014082600f0002388034080668b003fc0800816ddd00024045d28001299e05c008e08134050001988008086fc47000038800c0f9c800072080b7ef00047c8004ac9164004216bf900018080052f01e8a0805c02def801720819b79000804819a200ab0013073be100014525f9800ac064410005c08000c107ae5882b2023d2c01740807b370044bc80128859380028080038b023a48809e08001df2eb2ec801c2165dc007e08009250694f8803802af0800720800b470cac54802e100001d246fa8802a8c7aec00420800aa9009b408042453a2c0036080032b21ecd0805a,
  0x9c98c008a080ae49004348808e02135400cc08037f3000f9c8078d81794000e13a2a8002a0801229006cd4820a2c734000dc314da800ec04b9d0001608011ef3417b48036080098902e0c881341a7ef0009c245c180022ba0e1c00a2be2ab000f6080a03f005a3c802002341400d008127c9001b6c808a4f059000d4377b48007808025f90110f88022ae79bc00e408001990dc5fc81ac08005c908000c805a0807b55001720804e951f440106066828002a0801139000edc821008049e50131dc804457d20400b46f1354002460310c009ada54b803a20802e1902a564800e226d18000a01a15400023427a00028119190002c08063ef000d58802ea025c40014047224003c0802b4b001474803608001b10bce90804007bab0006208267770001cc803610dea0010c028d580006,
  0x2f1640008441411800040800e3b3b0430802c3ce78800120801b6b0011bc805ea79328001ad22e7c000c08593b1000044804c04443c007a034c60003c086f4390000288034080112d0c7d408044080010108001a5021729005408006cd006a3080d8064fa0007605edc4001e0801d75001b788020768d88003c08000611c0e80804008002392e6e00809601b984010e08001df0cec28804a081fdf3000f5c801e0a81ce100000880d60a811400b649cb5001bc080151f02070880540838a910002b082100800a63077330805808000e3022620800602c9dc008a080019100fe40802408002f90079c88042093ec4003617e6c801400800757024a8881300801d5d000e28809e080018d00add480160800c9d0020408008839ff000220804c2d011c04801806573c001808011c30bc16c80b60805bf10050e0823a07988c005e0565b0001e0805d65001bb480420800745531cf0801a,
  0x800869139f0c802808001f310dd6c80c243f90001ae08012af21af448012100000b735480803e4c37e4001208001b7061420808801f8900038082b9bd000ca080109a4ac0001e08245bf00012c802608017cb01c438804608008bd41e44c811c08005ad011a8c81c0738cb4020a628b600152c78814010e0801feb104d208162080021d04f8f480a67c9e30003e2a142c003402b074001810000119f50dc80542864ac0032058a50003c0802a25000658804203a1b4002a90d8a00064029658002a3e41ec001acb645000d6080574701b4bc802a08008410052b080c8080018d023ec0829e08016e1003fcc819a08de9000fa064074003608028970014d0801e06b22c0036043d880060d7b57800600241c80312122b2c00200d1f5400764c3c6800120213e40014086c24000a3da6e8002c,
  0x29da5000d8080020b4a9ac08030080010d01182080480804bad002490800808052db00cac080240807e2b004a788004089d30004808011a1001fe0801408268250000c8821c0805da300730080700801ef70e83e0803008001370a08c080080803a7901f3d0801008000e3080020917b3b100a822d7c0014c0800a7b0040588030080163d013f4880520807d450002f4804208000a3080011b101761012002682001860834b5500081c818c080069d17b83c81623d96080066100002fbf8614800208007f7028f8881240e1ea0006e3e449c0024080c99d001d2480469a0470000e0803ec30019cc80460d43b80032574a14002e3ebf98003e08003d70077b4804e081399f001630801e08001371b920c80fc2a00f4017208008e101066880920802be70006dc800c08086a7002e5480282433e401a6080245f000740800a66a8fc007e08d6f000360809e8f00aa04804e08030fb000618817c0800641025030821c080033b4fb84880d2,
  0x1b91000220cefdc006e080201d022130809c0800529004238802207ae8c0042080260f0082b0808a942c9c005601b5b0002e0804b6d01ee1c80320801871072e90805a0800f2904726484fe0a5c20000a09a357500000c809e08000a3025990800472e2f8008a025f740066035508010a5a689c00ac058554002408005a7048d74807212b190001234bd2c00120800d2b2e01b8803c3fce70003eda026400760801d7b0e04788074080599f000b80802808024d9042ff0803045b7f00038080bbc9005c60808e73ff8c01040325b4000c0800c0703581c807e0800a970018e88034025bc000020802fd1000bbc817804b53404a6080565f00038081f60323340068080028708003550091c5000656f158007042e268000808092ad000398803408014990056a0807e15fda4001808055ed000aa480300b82cc00500801e1300e90c8022,
  0x80028100a9d081a208000df1c964480c808a4cab00001c80520991ac100001880360803055002c7c807ab6c7680018080368b0332f8809438250000a802da5000120f7b6c000e0806ddb01d8108010080020b099f30805c08d32b900002880ee0803ae10125dc83ce0805d3d0022a0801c080dfb5000f78803008022bd0103f8808408001016907808044189148000c08004a308e8a08030416080000a08019a9010584801e08004812be570806e3abebc0196122058001a037a1400120806ccb007450800a0800b8d042c548066080049303093080180804751001d408054080a5a90001c8805c080052709b32080301e890000229d57d4003e462dc000d80800ab501ba3080b8081f733000a2081e82204f00034080005308001a506a939017c08000bf433e5082860800065080016743b08501ac0847cb300011c80fc8f36bc0012083307d0000708022132cb40012275718001e080006135e4f480080802cdb0031cc8006,
  0x15818400ba0801f7b003e10800e080e9330003bc80240800e6b0016dc80ba0800ae5296d28803605dc740012080cd810008d880a8a499f8003605ba14006c08030fb001084800a2e5d80005a034554009e080d7fb00019084120801c8d1328648024092b0b900000c8014080c317000ee480106154d40030080341901bf548020084db0100014c801c080cc0d00606c80481f4814001a7f60c00030080686300326081621f6e5c03760800bb74e2c70802449b618002c08022b7006290801608002dd02b5fc805008116ab0001cc8076080b9ef0023b8800c080a7d1001a40800e0800ed100104c80461adf78009c08002c527f7e0802c08021d7126488801e0812e050004e4808243c0c80006084915d00030c8048080033504f2848060080dff300045c81b002e734004a08567cd000088804c0807969005820809e7db1cc015408002a502313c81920d5e5800802135c800c00803f37000f288054,
  0x92db400023737c8002a03085c004808007c3012ba482020804f850003f08018a21e000056080085900505481ba036ba000a40802e010021b8801820a2680054c6c04000f64cf6ac0028367e8400147da9ac0004ab7c2c004810eb1c001a08093a7006b3080580800223080025901326100020800fe901e7948396811e700004080015d03df38800c3ca770001208042c500b604809805d1b4000608000b3027dd080b20318240036080013d0149a0809c080055d005e988018085956d000288813809d3bc300001880188f9988001a082b96900091480d60800dbd0ecf88805a03c51c02dc080026909d65c806e0800449012e30803008011ab0029b08078088204300002080100b22c00072083a547000084801a08000ef776ee88010080d5650056b8804a23b4bc0004152b44003208023ef045b38804208139d500124480b408029d5000db4806408001a302e53c82e8,
  0x1147900064080013702eae885520a76040032080489b001420810c0877daf0000d880de082da2500063c800e326ff000600329f000100782d0000e0bef9c0018b3d62c0024080078b01664c805e081170d001500801a08027af068584800635b9c00040083f0eb0002408044137098000608068bd0007dc801e080c3e9000130802a0800397d5aad48018244aa4006c74e06c002a08040a90046c0800a0738240042292bd8004408009230079a0809608e1f9d00002c80180800b1b00153480301be4dc0084081893d0004dc800a08004d5368868803c3d2f300510080042d008eb08024c6871800b40803cd1005b808036499f5c00960a5048003803d77800b8080024b0ce5988054084f62b0002a0806208005f3294ba4800a3b5c680032033e8c00780bcad4003601ef3800300804f250045988042bf4754006001a54c0004,
  0x8777c100006c806e080136903924880c40801c09000ea0805608344c50000dc800a199560003e08005fb01447c802a08014b70df6f0801c080aa470006d8802a080119b001974801208006850176a080200804eb500062081260802a8300a00480ea0801ec5007480800a01e6e4006c0fc2c4008654d748016e10f43c00fcdc843402082ad3a400ce0809d5b002018827c057d10004025cb3000060801d87002dfc802c29377400100801669060e7c8042080013d00c918803608003fd014bbc80060801f390031b080a804bfc0000c08007bb26a9a88018080002b080082105e4b9004493295000a00d5f90015e0af51c00de0803f4100fe48803a0801fd300417c800823a4c4000c080008908001af01ab4d000a0800833011a1880f8080035b0d3d38807c03e2e00162027f54003601ffb00024080364d059bf8807a08268ff00044c8040080201100078c801a0801271008480801e07786c002a,
  0x9ae170037008002e30f9bd080062aa5e4000cddf5bc0002051308002408004fd481340803008034190150a080cc0b1268004e080059302173c808a08008c304bce880420205b4000408000970b2824800c080008901f11c802c0fdfdc0028110c64001e08007c900b1908038080122b20c920800a080705100021c8054099639300000c805a0803ebf001d7080bc034018010c080340f001c2080e008017e1001160835a080700f00066483c008272c500016480fc080181d0071bc804c0800b1b02718c807208449ed0000488018080151700ac9880420801c7300e7e48030a3190400382391f4000a4bf660000c080015d080057700cbe94026081c7390003c4804c0804f7501041c8006bf7048005008028c100057880120dce34000601c5b800120805c09003e3c80d208000430d0400829208325c0036084e21b000030800e08016f700271c80100802b99049704809610c608027e080018d8589ac80c4,
  0xd9d5f00034080076108d738801418b600003a17c49c0050080042d0082b4801c08457eb000054805002d9940024080089b091b14807e080ded1000d70801808002d701a320803a04ffbc0012082fa31000078809e0800de7002d04800a0800101949308802408301000060803217009e3480323c28000070080098f027de0805a08a193f00002480505bc85c008808011d71c64c480de0800107022b0082000800c6d5def0084600215400276086f1ff0000248006199ed8002009071800300800c31008ab880166ec2ec00180800b650c19748026080038f0da000800c08001cd00a68880540800c4101c040804811a350001208197e1000f7c80720808951000548808e0302c4003c228f54001e08006fd0151c8800808000b33fe6c880a65afd2c024008000e37d32ec806e0800a6302bfa080780a229d9000010800a0804be900057c8036080013d044a90808c0857269000038800c0800b57a5de8081f8,
  0x8048970275048018080010101adb48018610f5c00b402dc24001a081e23900159880420800f4322a24c805a08295ff000970803608549b300005c805459f224002e57b2800050d3442000163c99fc0008d7d28400220c7e6000020a0cc405a0080e1d100179c829209b9353000018809208043b5009094803c0705040034080138b397e84801208000710dce30803612122400600b6964005010196c000405c934002a4966f80024080486b00672080080801c730396108034080113909c798802a20f124005a080e4cd003960800832ccb0002808001c904998080724723ec005608000c11f9870801808007450d43c0800408a143100001880500804fcf007df8816c08630c500024080fc08000c74e2628808a08037df01f2e4815e01d4b802be13019c03760800edb00d1108008080059552ed0080840804783001888803401aaf000480800af35a51008038,
  0x2969f4001808007ed20a45c803038b944003233804800d02ba778000e0800f4d52b34c804c08035d501af04801808059f501077c80060800409024c4880660802c9f009054808009d3dc00840800e6b0026a4801c08009fd0321cc802c0800a8b001afc806c0800aab86538480120873a81000028801c08010e70268b0808c0206d800185f31e800127917ec002a080aced0085f0802a2224cc00400806e7b00039c805a08007cd00481880cc080046908009770033310048080319f001b0081284f489000340848a9d0000a881880a1c7801cc08013f9022e6080860bd17c002808006171945d4800e03a92800b4324640002a080380500acc4800408008db5cab6480b40801709056d54802ca910a400ac0f5cac0056083887f0000a081f6083f8ad0000cc829c08001cf5477d4805a086e4800580e4f780048080033d0205f880480d31e80120754ab800f20803ae5002a4c81d8,
  0x800e1d6bb098801208036e3000f6c8060afbc6c004e084644d00004883840b613000a20808bfd001974801408279ef00005c803a085253d00021080141cb1b8001c08000c104029080140803275001dd880e406f820000608084a90052f4804c072f9c001408516e30001f480640803c3504a7cc800e01c6300078080004908003ad123d01002201e60c0038119834004c0809463000f3c80146b4824002a03e518005a0800295006bb484ba080420500da10816a03072400961c7fb00024080567500084880e8084a9e10001c880780339180012080041905a5dc803c1e936c0080080026532e88c806608590390000a080520bbb9c003e88a780000a280000308000c1904c5d402480fcdc00140817591000154804607f71000a808001cf08002390283e100320800a6712de1c808e080078d126420806618c3e4001a080179f208b20802a08002510604b4800a08009e308f5988152080163904145c8304,
  0xa6943c0024080afd50001b480040504e400d208147dd0001c880560801b25006394845002300c00367ce2c0003c0a1a880024080071f829c008004bfad0800b42c7c90006e08002cf20c0a4801608f195d0000188012026ea400140bcd34001c4ba014004802a54c001a41494003d0042ba0003c02db2800860803b7b000eb4802e121bc0003641a81c000e3f5d58002a01c1fc00223c85e000f08ba9400074059bb8025c08001af0acaa08006027474001e05a2b800600801e8f0017e880b608013c300287c80845d97f400580800cf10f069c80200800d6973ac748060373dcc00483db88400420db3e000040b4018001408049b5000c1084d408009550045c880e208012730013bc803c08777f100018c8018173994000e08011a1034880801c08009710019c8803c08015410e6730803c,
  0x2aee74001828eb4c01320800101101c4083260a0c94012a100009510422080560804a0300037c80060800eb96b3438805e072ec4000608026dd0010e081b606135c0108080141b27885c802008003d141991480ae0b43b8001e084dad1000044803c080827b005504802408002c50139dc8076080040702a420805c06d568001e0800107039794801e96c910003a49491c00a2080052f08007bb00307900560805147000e24800c080253d022354800a06cf60000c09af8d9000018801e0bf3dc004414437c0124083afc10005c4800e08eb895000020808e08000e503ab9c83c208099d7004d00806c574f180372448cf400ca024e70001a14b5f4000a081e35300007880181e2f8800420f918c001808003ad288c0c801a0802383033a908022080116f015d2c80cc08002d70d50cc80320867b0004608020290020c480140b82e7d000004801e0800a133acb20801602d9240044,
  0x8006c5048440801c0802c7702de28821808005f30800971002e2901cc0801e0b06dd40802c080013d08004fd00f7d9002a08001af1219ac801c5014ec00ea080179b034338822408009fd00adc0803c0666e80046080055700d674804a0256780046d65ec40044025a9c006021cf4c000a08008ad001bc080660801b73005604804e080742d0184088078080657d0119e880f009413250000188036083da7d00009c802a08000fbd660088072080010d0e355c8018100003b9c7f7480200800c890f41a4803604d2a800c0080085d010798818a0606cc022a27a4e0023a08008e914383c800a08039ef013758800212956c00644ae05c00260800871044f00800a3e20bc0084080cdf10014dc80320d4f8002320817d1100039c80260867529000050802a0e09cc00100805707007d94809008001cd185bbc807a06a7780024491600000408013bb045738804206dd94000e0b1ae80042235e740040,
  0x8009770027ec8160026ae400380800407642bec801e63eba8001608002cf00891c805a080e1fd00421880089d8b780006093c4f3000034801e0c83f000284e3060006e01a77c001218c8e000843350780090af637802ca16814c00c008137fb0014bc80286794dc001208143c9000150808a080092b067fd4803608019a305ea7080620801763024dfc801608006f1005580803601f044002457fd2c00bc080067f003ab483aec00208013208000b3020d1480160800251109188800202053c002806860400060802b33077ad88050086e89700011880587f111800020801d090dcd0c8076ae90780036060e940002080043f00779880040801525006930801816b7e000066a27bc0006080b4b5008ce8802404b3c000b40263b8022a8b2eec003a0800869015b10812e08072a3004c2480360849879000068803408001e700aaa08050,
  0x80808f00d9a88310080025f00c04880ba0800c8306587481682000007756bc4809e08003ad00e608842a08021d70010d4800808001bb0189dc800a08008db002bb08080080a4cb00037080160d656c00200e72e40054080321700a184800408001a500e9f48006080010f0420a8802a080052704d88c801208003fd1afd90805604696c00060800649008368803408023c900f5708096027e7c00ba704bb001b29b26c4019208008330162e880b8080023908002d700763900d8084ef710002b88050138638000608189ef002404800a080007105c8c88002080cef500221c80a043d82c00140800b23002f54800c080a62500032c8028de1c2c007e0803dbb000708800c03af80016e0823d950009fc83daacd270001c09870f7000018800c08066f5000c608008025910001ca4a2b8005c430ae0002a0804739020efc800a080005303f1f880180800c111ad9a8805008146870001e8809a0a2124b00000c80d20d2f90027e,
  0x51f3000062af3b4001808061f1002fc48024080085d0b034c80320800a1309f178807c01cad00096080074b229b6c804a08066e300ff708018080045d01000080120b840c00340800a3d001fec80063def48001822d1d8003e1c0414006a0d4418005007226800a0234498009e0800c5b0015bc8280039b4c0050b4af9c05b80865a1900003480300a83f40022080e311004ba8804e083f8dd0002c480600800b5d063f6c80060edb10002408033fd03af98802c0801591002e10802e8a348c005c054a6c001e08020fb010c40808e095e440018082c61d0001d4803808305b9000094801c03944400424f48080020045f3800a21a942c003a08096a1004470800c65fc28001a107af4000a0807b5f0009908036080290303417c802408012cd0f2844801818d2cc000c0865b9300006c800e0801583000aa8803c080029508005ad00ce61000c,
  0xc0de5000a208382d50006dc802437fc6c00220800dc9023580805a0801d5302598c801a0802d4304562880040801231001bf0802408004e10f8b38802a07875c001a0371c0001e08264a10000a481d202bda0051e0809557009d3c80120805ddd00b980803008074390033e080340805a9d00aea880aa092250700002c8016080191b00ae4880140804045006a10804208123fb00094c80040514440068080b53f00025c8040080519700192c800c028b2400fe212ba00054080080f001c58806a022f140078080384b00072c807a4fe5c000520802813000594802602f5d000580f4f200020082984900082080be06749400120204c00074139f880004080e717005130800e648fc4008e080266f00a5a8801e083455b000054800e0801b6b03e3c0804c0800047238a88801a354a9400760ca5d8041080039803ba08015c51f742c8012080a3010054b08028080003d08000fb03fc010018,
  0x7d51400260800d3f00445080541b351800f6b84fe400820802a9702e36880420449c4001a0804f0902bca080521b3eac000c3a13ac01340800f6b0c359c831e080af2b0008c0839c080003b08006fb05ebb9002e0801d7500ab548030947c64002458ad0c001808004093b9f6480020800985004d30806c0807b710001e88070080017f00b838804e0800281006ec4803e0e240000400f1c8000a85c2f50004e0800151012264800c08037450014948006080011508006f701bbd1000c08b2f45000078802cc70f000036080150505b87c80de080048b004da880900ab6699000008800a560b5c044621c008019e0bce4d1000004801008016a9185094801a1ebde8003a020a3c001a077f20000644936c00c4100006d10d57481e0667254000c08000d30800283051c25006208016e10316f0804008005ad015b70805408024d9001fc88074080032b005660803a08001a317dc3c80020802b55000698806c,
  0x8f9e3801460803a670090ec828e0801b3101c0a083840d823800e41839d001687de780001c08000b30172c8803008004cf00a87880544805400026080008b0c100c803408293090000e4806601cbc000780801c810015f080540f427800320805cd700118c802208111ad00018080060806d6100048c80242f2cd400900800067080007f14729540200800301008d04805a08035b7001b08800a080017b0a968c8026393f6800040800acf0036308008081131d0015e0800401e1c8005404725000ce0800a63005f0c804c568074002616859000ac080007f080008b061a5900842092b000f608040b1001fec855ab11df000b829af00004208005cb5332a48020027ed4008408017b300412c802802025c002a0d599000680814f530004c08066080b6e1009394801c08004cd055194804a080006b04ac988024080064d00626080060407fc0004988a7c003c080340f003ccc800c,
  0x80068509a48480221fa0a0001e0801e950008c48014b0bdcc008ab77dd8003c0979255000010803c8b30b8001608009550b1c3c801e154b30001408206fb000218801e08004930342a48060080163909381480042c6994002405d87c002c0809815000ca480a60800fd9042b588030560c28000c08005f3080079d00348100440e4bf800040804291011a9080240330a8001e1a4a7400de0802987002c108090080005308004d504bb71007e0528b4074608000c104abe880a008006110069d88026083bca10000dc800414357400426d083000029b32fc00160800be100264080600800a1f004b0080aa09a9f5d000014804e09e9d9d000010800c080380b0184e880220781bc003c080022d285714804a080959b00027880280805567003618803299c1640040689f64000804ab3c001e0bf9c8004608000a308002950e4f8500147b51c4002a3a9a600070abb4c0003c,
  0x8fd8c100002c8030c406c40096cc10600078277b7000e40ec06800d2024874001c456f0c06f6d434600018080307d039150801808003f516608080248e10b8001208b866f000024802499d35c0002b6f5a8003c556bd0003011e2d0003c0800593002b88801e08defc000a0800e17335bc8801a04e22c006a08010a5005fa08048cdebd0002008000c13326508042080d1bd000154802208001b705fb98800e18ecec00220805c2f000558801a0bfce400dc4c4e8c002a08000e303ed7880a208b17e10000248092024c80001e080010f080020901d3cd001e0d0328009a0801fe7000f0c801e22d298004208039eb000d7480b45b12bc01e00801271052344803c080a4b900216c85de037988003a0992db5000024800c05cb5c001e0822bf70000f0800e53e19c002436eb4c009608002ab080058f00dca1001641c1540008,
  0x6fb23c0012080a691002a808072329e7c007614061000844912f8008c0804cf10003d0809c08002d7009088841a0313e401f2d009c0011ab2297400a230c928000a025dac0024082238b0000fc800e0803f670004d0802a080030100a9348064822b9400da05e280001c08003df1a55188012080017b107ab4804821690c004a0e1400000403556800725982fc004e0800ce506bf58803008003f10103988056248e0400285079b40006080059301743080b41f71d80018044b0800082bda3801ba03dbfc02900800d0310a41482940800dbd002e7c801c08005c96d1cf480020800313080033b025d51003408000830800397024a39001ea1907c00061607400066080492b021cb4805c080fbe9002d7c80f69340f00016024c840008080204d00bc7480280801b6502c244802a0800773035f70807220f9ac001e6d8a500032,
  0x9fc1800fc08010a30a9b90801a1b0b1400360803cd1013750800a165c0c00060800a850673b0807e0813f6900036c801208035a103a2308020080158f00d2b0804c2ec45800aa1b0f44001c0ddb5c0020d1996c00220f1c68003008019ed049248807e07ab44000c080044502fe2c801408018d7001f5480b407bee4001e080137b007f58807007ad48002a080115f00bf648024022c2c000e06835006a0022470019808004815aa9208018287790001e083815500035480502b1c8c001e0800017173ff8803c01e620003048ad00002a080363b01904c800622456000100ec280000e50a4040036080d15d00021880420812ea500041c804063adc4011608b86f90000288034080085db28d208030080009508001371d10010018087ceeb0000308042085828300003c803e7ee890000608058a90013348022192780002a08108d9000cfc8044,
  0x80050901ae2c806e08009551dc5708060080030501397080160ae48c00020801a21099d00804c0452b800bc108250000a08000df0245c48038080eb090006748028080024b042ef4801e1d21a000068c7b340126081e60d00010880420801f4b001c5c8086095518004e76de7c021008247a300094c81bc0d598c00220800b157cff8080660809401004074805ab25c0001400800c9101888081f295b804005208000fb04f998808008005bf11d548808e025b0c001201c158004808004ff26473880480ba948006008001d392b308825a3bad94000c0802a730026ec80341daf3c0038081ad05000ab4800a080003d080035b054f61004a6962ec002808003355783f4803008020c3104a0c807a48227801d40801c09002540801c122a78000819208800160c4284000c0800b6501f884801e2ff718001e09b8d0b00000c8042bbaf880032c973b40016,
  0x3c1e4014e0800761003c6080500800407024700805808021c104cb30813a0800b6586e094821c08000df028dbc80283832440044256f9c00100804a410195fc80f608016e1000cc0803601eeac00065e26d8004e08159e3002754802a02e968003622c8b400987b1f24008208013d5029b08804808062d5023ef8833e083a06900004c8010077d54001414bb640046080269b0034c88054080002b6190b0802608003e5153a4c80120806be10056c080220800647005cf48024080009705b4ac806878b18c004e05e53800ea08000fb15556c811e100001fad2c08819e08021af003e0480961d59b000540d32a80050080b569007f2880b408012b5001d20824a0800d81029f3481a0aa970400940800b2d0d0cec81943ef6bc000c0d075c001c151ee4007a08064f100a9e8801e0867559000134806c3fd85c002e08000ad08000b50e4be900660819b2f0016bc800e080043f006520800a,
  0x802285000810807408012c13b8838803602e0fc003a15bb980078c75fd800a42d6bf0010e089494001208007c900625082d60442e40054115d2c00460813ed30037b08024040878008408047fb0122a0803608015c10019ec80181cdbec003c06afd400480853f8700021c8078793e84002008a29e900001c8034179e1405780ffe8400060863f8001cb39fd0000c08000ef078ca8804808003f1004ab8801a12af4c000c0546dc0030081595b0000bc80be08000f119f56080aa0b01640042196d6800181248880046080c85700162c82720800305080044300708900100228a800de08008f908ea64814c080efe90035e4803a0771c0004409067d700002880f0030e0800f00802b2704553881fc08000470493808006080010f05559c8062021a300016080013302f55c80680c2bac0010080873500c534801808010f306f3cc8014,
  0x80002508000612a2b4500501f6a840004080b52d00b31c802a08002dd01377080063aa5d40012080059f762d80804a08a52400100cae0c00b00802beb00389c8006081101500316080120801a3f01591c84b045745c00e8055f14003c08005cbd0a7b48050080139f30eddc806663bba802940800251533300801c08010b1003228803e08022b703692c8010080172700588c80920800425009988802808000a30a69688012080a0750041f4801408027350e8eec80660381e0003a0800b5d083eec800608030a302406080e608027e3004a5c816e8742f8004033c168000639c38400061e492000a407520802a6019e5c013c080277f0010bc80180f3eac007a260c300022b874e4001403bc8c004608019a306ef888048080575f001518806ed09ef401de08000e30800641016b3100ce0801777002e6c822c0800119080020b06cc3d0008081d8f9000ae4804001b0240002083e6a10000e8801c,
  0x80138b00b230804c076428022208002a501b9b4801e080009d5efbd8804408004c74231d08048080017b08001bb010701002408f9f800120751cc008408015b5001d74813608004450d5660830008bc88700006080320808fd5007a3c80540c19185000004805a08013d505ce60802e081113500078c8048080080f007a1c802a4aa660001a08007093496dc8084030944002a4d89f000a80800281085340806615ff940034080071f015f24801a0800a1f01a6088018276ab8001e063884005895b68c00b4080025108f58c80080800713100a2c80160818055001098800608004093373d4805c2d60f4001c03db0c002008024bb01780480dc08098bf00335485d601d0e8032a080003d08000714821e5002c01ac2c002a080184d0edf08801608030df0029c48008080660100404c804e080492b0020208006083bac00100800095080035b084c25008a088492900006080020814899000334800c083e66300004c800608007b50032488046,
  0xb5780c001e0800a810ab9b88138080bdeb000f58836408000490d800082ae08002a500bb7c80ae154a48003a05b5cc00360801499015408801a08009ef23ad848004080033b9eb56c80060e20e0004e0806c59000f6c806e0b3783500000880b80800dfd22a7d880500800257032548807608194e3000294802c0801e3d0083d4800a0802add04a7c080ae0938c4100000c802008022f7015cd4801e0984e6b000028802a6ca58c002890d104005c1160bc0028080690b001d0480547d9694000e04aa0801c008004090066a880a207f77c0206344f18001c0804b1f012e7082b208890cf00005482d60800209d0d0a0801a0801db300b7ac804e2cb7900016c3bf040068196c0400360818d570001e8802416bc200024040f88002208005b301e84c80180d70ac0014bbd3ec003c080560f0099a4801090fedc006c06684c00020bb11800540800aa90cd8e08018,
  0x811b81000b54801cd517ac007a08005c906cca08012080c70d003ddc803c22520c004c0800989004cbc804204e7c8003e240cec004e02daf0015407e6a800180872d4b0000d88284080790700319082be08003d71030c4801c1e642c0036084d6a1000030800608001fdb0136c803e0801b6b002c388004080055703d5c080300816781001560803c393498003803411802fe08004fd01001480a808014b10c81248032030a180066085b74b00003480300e1fbc00480819b17000a4c80d647c0a0014c92f338007c0806ff7000330800608009770577ec80021e0d4000060a34b4001608081af000bb881d6080605f0028b4816608008bd972ab0810a09019c0018087ddb3000074800c05995c005a08018e5000a00802207e2dc004a0802c9300224880e8080008b08000c705c419003c0800065080006d0ab72100120801c13125de4801a08005e7008668801c0d7850000c3b43d80062,
  0x9461f500000c800c080045d049aac806e4737e0001c080020903aba8800c8d38d000140647f80162364324013c08000ef02f6ac825208005ad0b8e7880b03bd4b8000c0c26b00070087dc4700003081d0080bedb0092b0809a0ae7440002052f78004e081c74500013480100800185d108a481580a4554006a0447d800485f5cf8002627f6940036080b281006350801eb84ce40082080240b06f6f0800609afd4000c08430c30003fc800e097b549000010801e14bf84018a080ba2b0024c0800608691c0006089d50700007880440b4d60006608000df0fda5c80040807969005484808c0803b3900061481c2080038f00dc308436020f64000c01d16c00720812c6b003618802489fa0000f010000bf06b5e081167bf07c00420802b4f0042d08022a748f4002608c14110000a0802808007ed3754b0807a08331c90001fc801c01bef4008c,
  0x814c9b0001b480a60800fa35e56a8802c0805e1301e430802e080050b002c9485940f042c013e01f1d000020835cad0000448024047114009c69b99c00221a6928003810ba18000604af7400120655e8005428ccc00028080009d080010f0dfb31001a8b03cc00647e207c0036085e27f00004880e408124750003c0800e1d00fc00a61071d80068081c2010000888018081960f00158880728b79a4000c040924004217f63800360805a77011354808808008690b313c80663f8010001e10000437a0394805a447de000e62a86d4010e080037704221880482eddb8025c09045a9000030801a084a21f00005c836c0800aed03ed1481205d84ac00160803835002b98802c0811a4d000ee0800a0aeb7c00420801d21092928802008037a9004618801c0800025080006d15da11001e27e124004e0800d4f0881b8807ea3530c002408b59c0030,
  0xd9293c032a0810349000588815608001e700af2c80382a3a64006c08008ef09332c8006080420700500880960801de100a4b48088080079f05b374814a7724280050080230b080cc8806c6141e000d60a279ab00000c816812908400300802b6908451c806e0800f290c4fb88028080018d1bc6788002095b9c009c0801169000d548006080fcc500347080580800265006120807a56ec240006080510b00032080280800133627690804403cc3800108266c8008ca2ae1000220d2624015608008c328a0a082a008b106b000060801a12298400c02b546c001208029a1005be88090774088008221801c00080dda04001e08080ab001fb8803a08001a508004e1009f0d00b008015410540bc80040800be90065648002080031d00fde8800c161fe000c40800989020868805a08005cb00cccc80386bf9d40060645e240094082bc7f00009c813202da98011c533d50001e,
  0x8837c001c0801b65030b1c81e60801105000d5080380800265045a00803c284d68033a0801835037bcc8012080017b00b670807412440800103b305800860800ddb00171480420802cb70011f8806c080014b02b580817e48dadc01b86a47bc002805670c00620800aed03b80080ba021e3c000608e58000480800c0b126250802e12083400548b75140096035640003802f1b00010080011b00fab08036454c2c00b4080012534a0c4805a0801d35013ed881e008ade1b000018816a0815fd3001004800c62cd1c01ae0bdc60001a08016550033748078080a74d00902c80a67ec2d003c82f776000243af528000c08007c901b94080343d70b8001408001cd015790801c04cc9800bc0801f67007a00800c270e98002816ee28003c0800097625f2080ae0804ecd0006fc80129496e0001a08007e10050748048080013904a45c8070,
  0x807b7700659082a60c54dc0010080a603002fc4804495882c001006894c0038080098f1cb08c80040804a6b0045cc8060080025f737f0480060260e802b202b7dc0078080101f0220ec801e080623b009df880ae0225cc00440591f40012080517100d660803a0a5673b00000c80560800a970064c08078080026913861080ee0be4f40372080023b00bfd08036080055d316d94806801daa4003a0800089080010f7cd3a1002c08004c710ffd880220802405006e4c802408000c105c754801a10e668000c0817861000130808e07c794001409065d9000044807203d7c8025208002ef01a77482b81bce74000a0890a000320853bbb0002fc807c08196d300050480b4080b3450005948080080970f00051480960807957014ff081b60806e1701c9b4800a08168110007508078080315d02d3008006084e54100006c8024082135b0000b4803619f44000180800a395cd03080060800b3f0f720c80963021480032,
  0x80003b08000670e11d1001602aa2c006c083f23f00057c80fc080033b16938c80fe088cb8700012881625ccecc037002706c0012080003b107f70800c080e1770003d88038080016f1d2238800a08007eb0615fc802408115f900141c8024080085da5a1f4804a1b5cf000540b19e80048047c4800760deec4002408034bb0125dc801208001cd00e940806c0804c0f0006188014296bc000300800b6f006fa080d808009850a18f0834c0803ebf002d48821808233210007b8800a143d6c00d205b4d000302ba3700050953110000a080341b00108c80745e3c340108080321d00d75c814802d21c0026083cb51000368800a0807f61000504806e0800b29007408804614115c0020080538100238c81842baa2400240801df500330c80c67bf7b0001a08008bf00e0e48052080016708002590147a9002c084262f0000808036080166f096f44810e2f4bd800060b346401e0080baa10004cc816e,
  0x80033b0f485c80660aeb78031808005cb158f48803a02f9f4001808c5a6d00008480c608018ad008928808a1c0b24001e5bf0680044080f4030014808006025f3c000a0d5720004a4c82440018080089f045bbc8010087a785000024804a08010b104b008801c0d7370001408003b30cf058805a01c9e4007608e0581000018803204adf400a00800115080040900e70d00140801e8912eb1c80041eab9c002a151d4000320d9c9400c4080032900d05c80440812f5b00010c802a02c21800f4087515d0001b081680a464002600871087000080838a20871400c007b0ac0156d003c000160203f4002c08009358f78748006037310000a0bae940008064bac004c080435700570c800c08132ad00120c80440a057c00228ef770004226bf8c001873a10c002403c72c00d408002cf0051a48154080078d00756c807a,
  0x319f5c002c10ecdc001212a99000060e20340022080078d00f12080140802f7d0127588046249cfc00020e483800540801997178300800c08003e569e67880122dccac00040235ec0050088434700001c800a08d288008062b8f8000c0807d3b00df1080a23525bc004e0800aa9003010857618e41c003a0802ea303195080680809c2f0002e080b4081ba010000f880f60803e630005bc80840801607011fbc80640340bc001e08004fd154c808062046864004608001cd080033d00ab3100ba1385640038080b1f5002864800405853c001208003b302a0608026085512d00008c80187023640064080cbd1000f84800e080003d08003cb0e51c100041951380078080038f007158804ecbad2c0096c6840000022b432c0042d1dec800100800eed1c6d2880ce169f7c0016080b04b002c70809c2a4ed803fe08dee8d000014801c08000e96685d48050,
  0xd05db00038080006508008e1023981004202e5f4001e0625c000c608009fd0060bc82aa081300f0005a083180803b5f001cb081f40803847000958802a3d8aac0022080d199001710800628076400320805e2b0208c0800409baa800420803ba7000b64803c089217f0000e48038080020908002d7007a4500040800757055a4c80120b0be0007a080043f015fac8022134aa8000208002e31226cc803008013c3000d9c81e608044a5041d58820206096c002004f7cc000c0803c01000bb4800c29daac002444faac00d61edf5000900806fd7011cd080180804165025b0080206ffac0000608001cf2311e4800408013d500501c8090080135d01a3ac800608000fb08f58080320ca874001e0800923003620811813767000e408cd22f00001880c008075f500082882fc07e550004808592f10000a080780807bf10005f0800a08019fd000c6c80e484a7dc0138080004908002ef08b345001e068358001e,
  0x1db60006a08030710485dc803c048c84003e0800be100296881c019678800ea0616a4019803d914000208571df00029080700815a0d002310806022a0100002419e4c00f60800bcb75d30080221faab4017a332ef8000808cdab7000038806605a53c001c08026dd0149348038089e7010000f480286706bc000884a60400123028c0000408003fb3208f8801e080169f005f04800e0800565002ea08024080032b70c8988046201204005a04b1f80182080001f08000714fd775007c080094f1678ec83420802987008238818cbcba40000e0800d210011b480ca08000fb08004cf027e7100540a7c5800740802f0b00050080900457a000246ba1e8000c0805ebb000580808e08057d10004bc81220800e1d02506080e2083d9f900003c80120b5968005a0800a13002d0c805c08060e9004c7c801674f7600002036ff400180805803023b3480720801a51007ce8804c,
  0x8018df005fac801a0800b997117d0804e04ebfc00300cad14028c080035900686481d40875d6700003c832c3858ac01205edddc01060800bc3035e50809e0862f4001c01f9bc00060800dab327b108092080070900399480280801acf00dd7c800c02e3a4000c08874c002602e4800016080dbcd00024c800e549d4800280800b7b768768806815ab9800a2080263b0cffdc8046080403f000be8800e0543ac001e030eb00066080187100cf1c802808003972c829c80961ba2d8017c080006b12ceb085e834c360000a09a165f00000c802608000c5024b80800a13a66400d2080a987005028802c08013f90125b0800a08005c902577c80680bb70c00540839ef50006bc801214b7c000480813eef00061080f608608c0022058500001201e1a40012080012505f4a88024058d70005a08000b50e0964805a3aa178001408007f703ab208300,
  0x340f5000440240c8026207f59c00d23413a0000803e210003a27c36c000c5c51ac003c080055d0c4374809e08061870052f082d61e369403487e93ec008a055cc00052080159b2c7654801a07b688001e080045540e8cc80460800125069d20801402370800160801faf004b24801404e4c4001c0cc63c002a079398008a08138cd002ae4801e1488180050a9a998008a27f194005a080082101c060804c0800dbd0270a880560800bcf03ad2c80645f8854002a08022a3000c00826a080239502c2a4830c06255c000c080011500dfbc803e0800a670af18080dc3792d803027b8d2c0022729d8000321a081c002a0832191000118805208051490044c4800808040f70013c480360674c800460810729001884802c0e1c64000c29e744000a080038b29b8788044081a8f70007f080100c57300036,
  0x800a6f1dc5148050080444b0038ec801c0802e010008ac80140801c1900f424800c08007cf40f3dc8042080020b014800801608029ed009bdc80aa080016719438080c643421c000a08000f100eee08048083da210004b0802a0826fdb0000848008a8073c001202fd6800460347ac001e0800c1100ed0080426c5c4c002c0802c8105176c818c08083d500a22c822e0834efd0003b080f65ed2fc0064bdd6740048038e8c00660800fb5007c20802a1e82740006080001f080013d0c60c100081a39f00022083ed770000cc80144af0a405a0147d84000c080d94004008044830041ac802008357710006f4803408058df0015b48006086182b000048800c0802851078d2080262b84c40052081d5630004b08018080004322c80080128a46140008b7c67c004087c2f400c8133f7c00180800b9b09efcc805e098370002a0803277002fdc803c22b3b40042080e800018,
  0x8009ef007e5480c2080028700fca0800408016a90017b8801e08001f708bee4806e08035b7001ac0804008018d70b2140806608016d900116480aea363c800ba09ed9c056008001f70b7c8c8004080f06b00141c80143ec7bc000a17262000060800af1007c7480bc3937840028080edc500606c801808e160100002480480764f4009008002572ca23481a003178c010e036050002208002390a5e04804a0806d7b0002688006080009d08b49c802e5ce4d0000e1598b40004080f82d0000fc802a494ad8006c06e58000e4d024380050080008326b8088018cb64b80022080e1d100093c801a89c230004e0d747c000aaa7b40000c080005308107880ae081959d00009c8144080002b080005316d6ad003211ae60003a0803517005c9480da080048b00d8888054080810d003b9080e213476c042805d6ac001608477c1000090801208000c508000f1412375009e08075910145f082aa,
  0x80022d1581c880d608021b300c09c8294b53794031208011d714d1b0832a08cc1c007a0817a8f000a188006a851640040080100f015804801e275d60001a09a414005a08004190159088018080da0f000188803c0b27b00006081aee700048480240820bc1000344808a0800139080040f00c179000c0801499025c3080040803cdd024078801e074cc400060800683039000803c01e0d80050081282d000cb880040802ee70766e0802c082bef50003088010063a98003203982c0028080222b001f74814a080074f00d260801401bf9801b4080092f029eb0822e08003550b436c80da08000b5049e808036080496d006a9c8006080002908004450fbd8900840800fe9002000806002b6c002b22f1ba401920800bb7010bf8800a050ab4001454b08c002a3c2e8800880227580066090d76b00003c800e080195b0022d080107e22500026a7dcac004608019810064688018080551b0058f88012,
  0xa5cc3801da39643c0022056ac00038054370000a08006b904a1e48050080045500980c8004085faa700008480180804b1f033c24800c2433240042b8fa88006808000e32ad928816208328bd000074800c08014e70126c48084080214100244480be9bce380060791e98002a08015651b8a3c801e3397080050104a280016080023907eb04807e08002f9080041b006a810018080009508001390287110006024d5c0162c1878001a6024bd4043e08011ef0acdc8804e05635400040f9c6c001408528dd0000f48010538044002008064a3001c34800a475338002a0a0464001e08005b3016ae8808408025cf0344a080387cd0300076130bcc001e08009050cb65880740369a0004008453f500012080780809bb70005d0802a08005a72675dc808a080275500be088056038c9c005e080091d024660800e080eac700203c800c08003f500d67c801e25dd100024,
  0x80059f004b28800ad6b7bc003221bdd002b608002577a1ec480360831a9b000048805c76e1c000c0080d493004ac0801208357890002e480222f47680072081738300246c80a40804357001b14829a08082cf01355881a410afb0001008003f5485af080240828a11000348801808063170004f8807e072984003201cd68001c43b600002c0838de90005f880c4a3cfe00074081e7af000b08800608078d9002ecc801c03543c00a219ff50012202d17c009408007bb0443ac83080628fc0114080023904c0048016d132e00012082c011000b7c801e2e338000181f9770001208002f9080035f01161d00320ef34800161f998c006e08000d308001850568c100e2080d84d0003fc817c08009897463b48252442220004c02d07800140fa1e0000456fc88000e0800ceb01e19480ac08000ef02475c802659a2a80010112ea8000e080420500bb848372,
  0xddb68000c1395c000500b95a0023a0800449023a8c842ca650d400160800329407748805c08000f102281080ac0801369008e9880180804b0b03e658803c0201f0001e080060da7d894807e694ae8001e76afdc004a3d451801aa0a46740012080092b157510800a080463904e6fc80321b52e8001008024f703988880060811081000d44801e9a5690001a86081c00360220f0004e4bef6c00dc1dcd0c00783d3ecc01ec08006d915501c8186057528002c080094f421bb08064139f38014a061be40032081073f000350844eb74134002a4f50c0006e080020918679c801208001bb014b4080181c0e70001801ea600034080287500070880080800cb900b94880421314dc00124ce9400060080321d018980807c08178df0003d8800608004cf02957480906fb34c00440800a57023bcc803613ef880150,
  0x1235b8031808004eb0048d880480802f2901f0f8830052ab6800380800e7124a35880060828cc90002cc803c54742400be08005150385f8800818ff680046317b74002008006d30b428c807c060a7400c2080637f001f60804808000ef080037302b03100180801c3302b4e080060808cad0016fc809a0810127000120802402b1e80074718db00054023ea800307481a801f0080031d1949b8800699566400421877e8008a0807e6b00df2c80c8080ca0700073c813c21231c02a8087d24007e08244930004108156080477d027d7c801e10d57800640800355687a20806201e51400b2082a79d00067880205e96880018080439300e338801c0800191038d30806c064c0800300805ced004098802a08007c94fb654802a563130003e08008231cad4c801cca0f5c004e0800b030126608008080022d02365080a003cd50000c0801039030a98801e10476c0012,
  0x842a1f00024c807202880000082693f0002a0871cc900011c801601cef000421793dc000c080059504233c801208007b501ac70806e080014b3ee144800a08045ad000b4080180807dfb0073b08018080102501926080a208011fb04e69c80540804b4900f8f4804e059ec8001a08ffca900005c8034080074f04590c802a08002dd00d39880066cff5400028e36180094080021d08002e30146d10014080e94b000d188004080489b01e48080300800359008160807803dd1001520802ce1000acc80e810000171a25fc8104080092f03dc3483c47d258400381d1f140004045504000e8062e8001809f3c3d0000088030d43848007c08032cb0010b0803807ca600064024a680044350770002a08000c70173a48004023ff4003c0447cc003208000ad0432e880b4087cb1f0000d080100803127001590807808001e7075120802c080022d0280b88064913f8000602259c0012c,
  0x426180004a08000970f604c803c1f95bc00240845f590000348006086647b000220804201f004001e08078bf010d60804eda993c004211d2c0004e08028ed015bec800c2f2804007208924800e2080128f010b8480da08005178524f08094081e007000ac882600b3518040007ee8800e6043d240088920064003e083c5b7000050800c6e8928001c036420001e03e454001804a124002403fe940026080040f01a2a0805a0868f1b00007c804c5701ec002c027824000420b08c00800800dff013754803608012b53569f88022080038b0599c4805c1e3a340004080006508000e307e1a500443d6c0400a209df11f00000881fe5e5afc00780864c2d0000ac86180867b3500002c818608f98ef0000108004c0e62800480811173001248803c080037318948080120daf4c0006080c325009690801e0800107020c34800e151c18000a,
  0x80e567000ccc8186081c3df00013880ba080218500102c826608029d502001884a208011150238d4800e0800737002fd880241f3a6000300805abb00e680802208003df00483c800808007ed03e4048076080065bb1ce40802a0801e4f0922d480541e3c54000e081533500087880040811cb3000660800808000fb080033b05573100040b9658002c01a750000cb01c88003008159e300146880400967725000018803208005ad00799c80845cc1c4001c4be5bc025a0800641adcae080400803ee7028020800c0800eed1b19f8805c08005d57a3b30800a0e2ac40006080123100e9d080961bbe8c00f66c8028023008114b9001f7880542da790019c2a7e48031808004cd080087100370900060803a2b00108c800263e228004022dfe80008080100f02e20880120278e4001c0800f590f5694801e0f92700054122c88001a08d7b400400801aab0104ac807a08000a7078ce081080e9db00028,
  0x5a6ef00064080011903d42880140804a7d00c58080d26f151c02b608000e9020250808a03a47c00780e978400140f8834004e01c138002a086f0bf0000ec804cb3859c005c0e50240028080227f03807c802c648bcc00d2051ad800540821f0d000bf080100fb5b0009e07b07c001e08004810121b8801c08194210003c080840257e800e688ceac010040000035da08c8006079f200068080142f20d0d0800457cbb8001a0d7a040028080e98f0008948002080001f271a008360080588d0084408306080154305811480fa080078d0060c08024027138000607e0cc00780803941004434808a08012b305500880060801e3d0019bc80da098a88000c080485500b890803a0804045001974803003ad0400080464e4002a045ad8004e080082300cf5c805a080109d0202a880360801c4b0ea8d4803a37c5a8007201ba5c0078,
  0x36e64001408012b300b5fc8022080033b183ff0801ac3394c004008010af0130a4818808051a301bb5c80720ff4780030b40568001c1882b000c6080047f079e0c800e08001f7064e98c07e165754000a08017bf00259880200803a87001298800a5d735c001208001190fd500809c08235c70001088012080027700ba6c800608023b101a4188032cba40c005e096c86b000018802409000df000030803c0800029080002b1182d9014408001610d95f0800808006a300d160801e080393d004934802208004cd017fa080d886b9b000480801b3102e560803e0837c7500004c804e0800d8d0019e8801e027ea4017805a35401be297c20025e0800139080052f020fbd000a5f0eb0000207769c006608108a7004900800a0dade400240800161054eac80540800f5b0262d4800808026ad00a8c4802e45b250002a0801475013e0c805408001330112d480186f6b9400660803ec3007c388008081885f0004e8800c,
  0x853aa9000068800408064c70005d0805a0b2f2c006001c10400240800c6d0099b480c60802897002298828808054110004388018080007f02d4f8806e01f714018408083d70006e4803c08078fb011e5c80060805b4900504080e6083bf7b0002cc809608222d7000248800c080a42700613080220852efb000084801818c9e4000e0384e0001e07b92c0096080069d0114c883e42e9f90004801d42000360800b030d6c6480220843d57000330806001dd9000381ce800006682112c01d20800c7300189080020857b400acb8c614002602ae18009a9fa134018c0357b40048080568f009774801e0eeb900008080031d04c0408072080020b020fd4801801b8bc002867dd84001e0bdae0000c02875800e0041978000612cd340036084d3b700007080580827bbf0001208050caee8000c6080007f08000f10977fd031e08000950beda883ee,
  0x801ec500a8ec800a0825ca30001b080900971100002116bcc0030080f7cf001cb480a2021da800be080014b0c531c804a097ac8000a1b67ec004a08031c7003770803c0801741013048826e207f84001408125470001ac81c6298cc8000201e6040012080247d00d5e081000800649003c60808001e8e001a2080a76b002274800c032694000c0842cf50002c48080080327b00357480e2080041b08004a900742900c00803a1300052882000800907013a48800a59646c0006080004f08001fd0e9c590032080040f4836ac82c80800481029acc8002080118d0c36d0802a0800ce3002c148006080038b01a450800a08007556f165c8050080112d006d2480121070380066080e08f00139c81fe08003df0901f081440264b800588dd51800de03e75400565331d0002208008dda814dc8008067edc00300803b21000dfc805808033f1056904801e199b30002a030354000c01a3ac0056,
  0x33984005a0801a2f0197b8802a080026b08005d1008065003608007550ea1f880245d2bb000860654bc011e1800013494d1880c60a47b4003808004a300b04480520225d800500c9ba80018360b1800040d4610002c08004c102c19880120f1784006602e0d801b408012df00312081dc2692a800781e9ea8004c0230a0003e913de400160800c31069e58807e081eeef001284804a065ac8001c0801df506d3b0809c08001cf0b842880a4311e30004c040b48019443cfd0001c080042501fe78803e044d9400a8053e1c003401fd6400ce25be18016c0808e7f0009f0802008002f5024070819608001f700dfd481680826f87000294804408333890000c480d2028b38005e0800d0314253c804ea3c41003fc130c6800189a07280036080048b04e144800e0846c91000160803c080ba41002108801e08001f700a82c8024,
  0xae3800030080013701e2608052080041902dbf480a42d888404420800a67003270803c080179f123be8801a080eb85002954800c01e0040042094f5801c62e056c01280804dc901498c815013f424000408027b3000f84805a080260b01fcb0804a080103d06320c801c35019c00020800dd5007ae0800c22e518001c080022327df5080c864b980003a01e56400200809bb70002248006ad3ec000721f6f64001619d3d00126083e82100008480cc19c7640014271c3401b408003fd01ee7c82360802a1d00647080360801d69048b74802411078c0004080021d0a4a54802408004ff0052d480060812f490003c08054080606b000288803c080be090008a0818008007b512d9e080b0055040010205e1240016b65a70005a0210e40086080013d080017b00be3100360824e750001248060080250102e87c809a8e6fb0005c0806ef9001b98825208009e300679c8004,
  0xef8c800500b2f3a10000088058079428005c0800265041a7080120806a3d0006a480f008005930049fc805808168ad0008048002080038f0a502880280837d95000078803e0bc6c41000004801008030010007d4801414e7840016080142103acc8802a2ef40400480808b0700ecdc8042c4d790001e10359c005a0800053074400803c08002571057988096caa36400aa5e85f8012a080082303963c81466a3c7800760801297002a0c80121200480036080309109bb7480ce08063d900415080ca517a1c00b608014d507561080b409231804ba03a98c00060803d75012d68801e060e64001409748c001608651910000a8806c20e2c0001e080265904e17480a208016bd0069c0800804e9d0000c0802b5500959880ba0819dd7000734802a0800065080007f0e4c51000c08043af000ff88076080010d08001f304520500360800ab506ee20803604b27c00020800aa9aaf2d0804801e5e00030,
  0x8140dd0005f080461c97c400b60212980006080c6a9003c9480540802b6900653c8024080507700f34c80280800df309a224800c0800337005a3c80200826a950000bc803a0201c0003e0daedc009c08006c56e4e8c80700816eaf0004ec810e0800b9b06b67080a29f32ac0006081842b000840800e088454700003480480747bc0004027ad400861aa08000d008026b302076080aa080044510034c81de14abd000140573f801080834e410000588096080139133f04c808a080044f013ee880b208005cb3f732c802a657660006e0801f7b0046dc80b40805f6300035c80541f9db4006a05bc2001ac08000d30187a880c408059bd000300814008006b935c180800a08017bf00795c80240800089423bdc805a0629d0002a082140f000324801208010732c44088030071f580056082ac7d000d6c8022080281f00b7d8804208070510046d480600801cb70672b480140e1e740018b74ffc05da,
  0x2820c003208000ad04e308802808001c902e9f8801a1145bc0012084667f00007080d202a284017208071ad000858802a01a75400366e5548000c03e850029409d96800a208054fd0024fc800c09ff59100000c803c09eea400380210d40004080019904a004803210c0d8002208005f3145194804208009ef00a6b080c806ed40001e1a35b400ba026c5000040823c570001f8805408058f900d9e082967e6314011a2696000102080060d4dcd1c80720802ce10063f8801c1f5de0002a0b154c002c74956c0046080018d142278804208000ef0236c480c60824a490008888056cc28fc000408003558086d480242f8e6c00420804c15001de8802682f2c4005a0834ce10000888076082fac700065480180824cb3001014801e08014590984c080620b98f400c4088dee700008482fc0834c1b0006ec82e6625a1000ae08012cd125a3c8002,
  0x809e330004408148c44190000c0b398800c008013d500748880e4083314500027081dc080043f08004cd0035f902440803c43000ab080d40961180034ab918000601dbbc0002c08004c7009568802e0804613000b64801401decc002208003011befa0800c0804f7b001848800e0800397b7154480d82bad8c000a08030df00112880f80808fd50127488012055654000c2b74dc004c0815d6300023480140334ac005209a4e8009e080af0900104c816c5c44bc02c65c501802e2080004308002f503b59d001c08082df00081c806608004fd080055d006db100300800a7532d3f0801a01b13c00280b85cc004e0800fb3002a90801a02980c002a08005bf062e588018033fe800045f7270003216c1d400044a5854002010ec4c00c408002d70d686c8014080c3d3000d84801e01b0080022082dc4f00048c805a080018d0800355013b6100f608011270031ec808c08b627300001481c0,
  0x1fc034000c0c5824004c0800cb500996c805a089ac00344d662c8001211408c003a0800c910c57608054080008b02c0e8801208141c5000cb4801a0800199014f208172080143b2c1dec819a0800277189b1882ca089af3f000074805a140d40006ab13abc0066080008308000fb0eb6e100aa02a544004808001c14e88ac8010080058f77aec4800c01fbe400181aa8040014cbb46c00460802359009d208014080071300ede8801c080090713fbc0800608005d13b64b480b00e0da400c6080013d080033b036cf9021a45b58c00140802c170013c482280803b5f01f3e480b4083aa9b00004480707f4d3c0050082a6cd000344807208018b3096250800a45cbdc0006958b300012080052f08006f7005d3d00060800607a5420080068d801c00b408006850155ac800e080050900535080c014c8f001a2084e2390000cc805c08023ef0032b48030118fe400100816ee3000c3c806e0ae16fb000008806c,
  0x718ec023c0812ff5000c1c80120800bf5187f78802e07ad84001408005650626a4803c08e015300002c80122440880012305cb400284afde4002a0800fa70503108098147ac0022604281c02d8c92a74000a080076d002c7080060803aa900054c8066d47b2800b60802d4903f5e48076080aced000780805a08011c311e2848032080222b0040d88036099c44003a0801613008ad8826007a198000a0a358400261df158001e3a852400c4080277f030dd480cc6f4b9c014c080033d293d94800a07b660000c080a83700c2288056080257304ad7c80060800371009cd080061a818c02e62bcc3802c42283f0002c03b848004e080006524fa4c800a9eb7580020080c731000d58805803fa38001a02c20c00600f6394005801ef0c000caa9544002c5a74ec006a36c6f000325ef0e40024,
  0x812fa30018008090bd0de000d288fac4067a2068b8003a080068300324c802a080046301248080301aeb60000e31fe94004e08023bf070fa880be081c05d000b04812004458c00660800b6f03a020802c0800cf100a4a880600bf4c80094080027701b5a0801a08124bd000b6c803a08020290c22988056029efc000416719c001e06dae8000250b5ec0012c1ebe000300802c87017980801c439d5800aa05984c00040b09ac000204d01800ae2927cc000a08052db01f908803209a94c016e088bc2100005881780bad38039808000df08003df03e96900dc08069f70005a080540800a933adc58809008095090106c8802069e6c80034080035b05e110803203223c00241c15040006099968005a0bbe14003a2bfb300078405a20012e06710c00648aab0c001a73ab18006cb766d000be,
  0x44bd3400020801aab015e988010080098f00e088803c080472900195080022b6b34003a082225f00106880bc083a98700010083600801d35000ec0860007d44000222ae10c00141c07a400b2025170005408166af000d088012080059f1a793c802609edb800160da784006601d3a0000821d750001e080026b080049300e0fd004c07653c00060bd030005a6af674001a0801e0b00eb78801c08000e508000fb01e51100540804be500082880b0bf37e800040381c0000c08117f7000768805a3760bc001a0801aff0742c080121f5524000a14ec98001e08019db00159c802404f2b4005408019450dc6bc8002080184903b8a8800408012b502895080d25dfa8c000e080056508005e7007a91008808003370ddd00801a08002830a846c80480817f5f00124480280698c4001e4e7a7000122b1d6c006c0800ed500ee8c800203c23000540b91580004,
  0x801cf9012210803c1784b80092082f6400ca04a820001e080efe100671480141a3e9c01b608004a301577083600803b9f000ef0815a080ebc000c02787c00ce03c8d800965ccaf400180800565024fc4806608099bf003400802e3560c400449703340016080013301e2d0801208003d7341154803c080059901eb34800c04d10c000c24915c0020080033d00ee1c8058080181d065c04806004ae2c002a0830fd10001e0802008002f900572080280803dcf001470805c0800e590032088364019fb002d80800fb30024e081a208030d100ce1c818008006550059048002de1cd8006c3f86c0001c08027c1015f18801208001a30145ec8002080094903c460800a0800067037d348018080002f114c54805a124ed8008c08005fb021cb0808808010b1036240800208017e90a906c800c080032b115504803c031064000608014a103d9a0803c08001e70b06f88066092024d00002c8028,
  0x80e1fd001cec801e09d6383000018808c0eb43000100801cb501c950803e59e124002201be70000e025414003408005cf04c98c8140080df5b002c74816c03588c000883c63c004e0872bdb000118810c0800de72d67b080240800e350b50c880180fb358001ab6fad400100802ae300218480540802ce307f074803608012b90038d080680808f59005c20802e0805e7500b18480020bb1c0006608588c500007c80120801c8d0046f08012049b2c004208003771a66c8803c080decd005630801ca8703800141d7d90003c0800611bf69d8818c02f5c0047e080335f01cd1c802407dc7c0146066ad0000a086929b00003c801201f4b8000607beac00260801b3b00f6a0801208036af00655480160800517b4a8908030080011b0f48308026083879500016480040803ba70009cc8024b9124c000208006a10c3910803c0800b2d17acc880a808021130384b880960800dd300473c80a6,
  0x2a5f4003285a0300060a9e47000ea0816da70000ec80de0219a002d407b558001e01ff14007a074158001e08000a3018a4c80360803cf10005e08064113178006c08047dd005b8080120804c2d0115448036041d3000541f19e8002c06e8d0005808210df0003c0821e0886aa300001c821402eb2402101655c40026c082d000040806b93000a98801eb105dc00080b132c0016080045500c0f0802c17e7980052081d7fd000ec4815608eae8004e0800089080010d5ba005006207bb7802402e9e98002e0800b29002e2c80680802cff08be148022086371500004880140803d75008d10802abd165400fc08285c500064c80be08266a70000d8800c085664b00003080740802527015a18804e9ed0c4002a080086922a9988018b8ea58000a3c078c001408037ab00743c80f607f1c003e826f7f000363ac3140030,
  0x801237015420805c081181f000f6880244815200082080025f02727c81382af054020408000a714df9c81aa08246cd0002108050084cb9700035080120285ec003a08008db0075a88008080164500224880067bfa6c00240800551007544805a03d900001208005d5016ba48054080074f00c5ec803a195b4000622e34ec009aba0588001a06d01c003c3dc954003408020c300c4a4816a08003e5004de080e4a3ce38014e0812491000c3c80da0802a8b0c5678806c084d01d0004108328080058f65f2e080420800305008ab4800603b3d0000e08011e701c66c805e941058001408000d3d68890801608004e1003cb480e0080012551cf04800a4c22700050080de3d000e30802e080091d017bec801226c3d0001491f978003608005172199bc8094080a22f00657c808c0c236c0208bba3dc0090080094304fbcc807e0864d990000f080bc08596110000e880ca0800cf70106448048,
  0xcf138c0036c8416800141276f000940df9f800082e99e800240b4a90004203893c000408003fd01842c8026359f6800ee07263c0384080004f03a23c800c0800ae700147c805c1311640028750a8c008004364c0012021a7000b208003d129172c80ec083614500012483880804cf30029dc800ed4ac98000c080015d080046900b7d10024080097700e128800a0559ec0030a402440138035dcc00020393e0000c0800f170091a8801c0805dc701a25080080801d4b015040803406e9e8002a0806e3b0064bc80aa08036610008b0811408572530000c880c6080d40500016c819656d090007e08001191c104c80180b49b4002647d3980016080013d08001fd01b565001808017ff01c82480680d9084000c08022e507f27c800465849400060801ad512e700800e0b157400660806dcd00bd38802208002772f1c6c828822f73400d2,
  0x12f09c00ce094a2bf000010803630ac0c008e080a88f002898809e28c0cc00c0039b1400760b2260001408002870645e8802e08000610300cc80020804b0b00a25880c008004b15c7d18802806a548007ed2c2dc004808009a9686d8481940802b3309692c85c204ae5000600800f5b3d7e50800808000970202c0805a0804a5d0123d4800610002930767808040080033d12900080060d85dc000c080181305346c80801577d40034da7744003c0801b25051c0c800c439ecc00660801945000be8804a08079cf002f8c806608024f70369e88048080150b00d8f8801c97b5d0001208a233b00002480420b5668003808026ef0084f8810c08064f900ffc082525a501c00e40800101080018d0ee9bd00120800133080016f0e9a91000c08009050f98588098080154927a558807e0800a7f13e49c837e96ca7001f20800aa900f7e4801c08267d100036c802a080110b05a78080140fd778003001dde8000a,
  0x270d40024063ca400400801b3103cd8c806e1051480022080093500531c81f422ea0402260ac9b0003e02b69c0018129cd4003c2bbd54000a0800eb90a030880260800c83261d24800c0800dc704885c801c08001910350dc80020aff1850000088018036de800600800e7d148ca880243738e0001806a4900060080026500b9508058080029501f44081680803fad0009f08234080010d01ff98802608000ad0800529050f1500ee080045511646081380804417000a50802c0228680040094f4a3000018800c080011b8a318080a2081d8e700011483080691e40016080009708002a1028501001e0804f2502ac9c804a080def5000670801e08001336d32a4804e09c3f8006c0800bb708db8080729c6c5c00301bd2ac00240802fcf08053c800c080080f0111ac8064080008b2a43748032080051b05f2d080a00555f00044080215b015728808e080d43b00021c805a0809f8f0063d880c8b31b18008e,
  0x800fa100134c800408003d70896dc801a0800b6f003d1880640819c37000c30800c0e7228003e09251c001c08008410e2614801201d8800012620b2c007e08413090001208008089c0110000b081722b5d5c000c080ade7000b34806c3c435c0098a920bc006a08034af027a3880fc080a44d000480821e08c224300001c80a816d90c012c089d62700007c806c025f6c017a01e670006601a0a4007647d0a8000e0817a0100010c80ac196cec0018ac43dc004808001c909045c801e08000710235c8803c01bf30001808019b5003000807e080004905b98c82420800359095080800a08058c1028ee4801a482c48002e0800aab02376c8050080c7ff008da4808e03d020009e08060ad001d74800408094e70007d48018080014b025a64800e0800959001870806048e5d000e80800c95003c00827608010f3001eb4815602d1c80030080006508000a30ba2e9002c01b37000d2,
  0x8c668900006c802c080127910825c8060080076d02f27c800469aa7c00600802ea5000c248014084875d0000ec804c0a1004012e129a280076042d7400e408286eb000114825a08000a708000df06d24103dc1bd45800c0052968000801d0680034082f50005408016d3026538807401b58000960734ec001e08003ad00dc78803609d13c006a061788002a2af69c001a081ffc10008f0801e08179950004cc809a47fee001567ebd6c002c0b8bc0f0000048016080059335ecb080081933600036080011b08002e304453d000cc7f264000a0634080014165f200024708028010668712c013e08028970d89f081380343e00056084137b0000448690038924000c097b440004098fdc004a1098e0002e3164f4000e602518000c1c0430004e08001af3cf6148034080059501b24c8036080035b05eaa08056,
  0xf11ac003e080043f0106308030080240b004ff080240801d6300618885ec080005308000a712fed100206b8270004631fe54000802cca4002a080003508001910f9ac100700801d3f040020802c08bcebd000038802e0800ce3005a9c8062066208004c01dc10005a23153400421c08a8003c1c7ca0008a080017b02928c810245f67800e6224b4c00a8080157f2ef9548060080169f046b648042085fc2900002880ac0801f5106a7d08104080a60d000548803408003c7057720804a080335b00199c800a0804219049f388006081f159000c0c806e080b1730093b0804c1e4f3800bc0801945003940822008000ad018f0081920802e5b0690cc8122080023bc584a8814808013f9006a0880086448a8000a08005ad0cd44c801e080013308001b100f2590054037e00018e0801b6b0328cc803c0801ab10138ec8042471b680042080d82b0017a480540205c4000a080021d009a08800c08000973286b0801e08000f10102fc8018,
  0x80009708001df25353d024c08034010016d48264024cfc00ae08003d1009c00818c77521801b608020c50f5bec8002ca90b8000c1593e0000cb87468004c08043a5000c308002082ae890001848076080020b0864c080020366bc000c14f2640022496f2000ea0819d2700039c80668426400078080074b0cd3508008080059f014bc0804e11bdcc001e0801a870020f8804e65ac74001e080602f0002b0807808003136f596081680800ddb0cb0b0805408013ff0071a8825e085211700039482a4080006b24c474800e080085d0025b88046081954002008013071484bc80280801fa50db72c8086080c71b0021a08028080083f0061b0802409fd08000c2f26b000120800fd910f02c802a080013d3e2c0880f2420dcc010c082c435000174805c0a947400d6080160901a0e8803808005ab0148a8817801f248004e080b8c1001b248006caf9b00026a2c374002a0388300022,
  0x5fe34037608131b3000f78802a527f0400320979d0008a080a5df00321481c6080004f08000950712b101a046fe10001c08002ef015e58806008000c508001cd0bf5f9002c08057af0003e0807c0800a39060168805a081239d001c7480565000680040312738001a01bfc4003408002f500bbbc8020211ef40024028d440054080233300703480840a6e74007671920803480802113007f6880620804c1b001dec800c0804bcb00032c800c0cdd14001c080023908006bb008ed50044080214103749c803a08031990073b080a21b392401560801bc50a8c60800208dcc1b00001c80b43648bc00b81221fc00140805aef005bac806636af100018080032b005920806008000134b60e082080800b5135d81080c808009c706568080122b926400364721900010080094f002b50805008032ad000b308018061600003c080657d000788800a03671400a2080008b0210f0806e08003fd00f584804c,
  0x80002516cc4080367821740414097de4008209d14eb000018802c08044f9043ed080940800191268068805002b95800180805f3500e6f880101015f80018080002f080041b07813900244a4fc0001e080118d01190481d608001990c0d78809a08004b10555fc8140ab0f340060278864006c080068501706c80520803991000ca880aa08003c7349c0c801c5408f4001892fdcc001e01ef900006082a47f0000cc807a12e3f0005204929c04c404c1d4006608cbbdb00005880960809ef5000574801c080151f0f5bbc80141706cc00160801ec10b60408044b9a8d8000c081053d000260807c08002f5080031d006709000e25e034017a125318019244ef04002e189378001a0bfe240010080025700747c801803854400240800e75006e6480440800bf500433c8070080019904caf4800e08fc38009a080025903f7a4804a0801e4f0dd38080d00f7da00176,
  0x8005c9010248806e0801247019474814a08079d90089f8802a081db6100007c8066080040713d488801207551400305f73dc00ee080028d14fb0880546c4500005c07644800a60f8afc0392077ca8019608007d3009a74800813c6dc00881050e400320804b49000698801c080038f004230801a080029501aecc802e0800907ae6720800e696d84000a08001190544508162023db401a008009eb03ce8c813c08077e9004d04803c0802b8d007fa4801408001c91135948060080235100f08c800a0800233032dc0805430e9e8001a01b01c000408001b708001fd0b4ad5003852a9cc001e0800425462170801c08004637b1c3881285b62e801c808000a705a938801c081cf85001260801408002691cc448802e33f4a400ce06e8c0010815d3f0009a08008694317cc80020800ac10e427880a209f79c001c086394002a08032c902c2c88014080070900490080c408001f708d198805c,
  0x800443005d8480447920f40028080c3e900141c80840800e2f02f364812e082de710005c08196080fd0f003b94805a7d8aa0024605913c00080802395001c4c8070038f7c000e087b9eb0000f880400712f802300800a85041018802e0800d030020ac8080080037300c0c4806a2fbfc802000800139080023907b0990030080368f000e48803c7a1860008808007cf031110801447f548000a080766f00270c80440804c0702f21c80240802209004abc801608072cd000348808402a450006e03097401c208005db2b2dd0802a0800b030053448150080055701794480160803d0304917080300800059080009702e771006c0800f4d00298880600e2878019a01ab9c017a0401b000d808012310025c082b2080c73900127c805208075d9001ba8802a295b3c002a0800acf0c2c70802c080075500aad8808209617400360831721000048800c08004c11ac1f0801a082254900035c8028085c6a500012c802a1fd6b80120,
  0x82735b000790800a080346302ee6c800e08082bd00cb0080280842d0001e0773640080080b9a100026c801608049630006d880f02a23e800f6080491f02c6c4811402a48c02b20801ea104acd0808a0800955195b1c802408029230492fc801a0802c0902e420801008229810003c081100803e0501a8a08046071c9400080bb6fc001c080f38b0003e480020813af5000118800c059f30000609ea14005408029d50a43ec800a186c180038080032b0ae0e880488bcce8001803659800244320b000e808085d30017a0855a08016f7000d4c807e02d430000c08000673e82f8800a08001df05dc3c8054077db4003811524c008a08091f1010bc88088080947b0004988074080010f080040f055fa10028b602b00012081027d0009b4803e08ac13300005080160809025000354806008199f9001b2480920800595008e6080f603037c00460801cb5053b388030031758002002f8280046,
  0x8001f30930e8800a0883d4007e08007cd0d510881bc094da8b00003080b608007c9bfe6b480120806947000b8080280805df1000bd0801a080534500068c80ae08011f515026080967a29b4002e0854ef300004880aa081ed1300028c802a0800c9100451080160aa3c400740800049080057709e465000c080148d00b2fc803c0802e37011a4480a208a7ea300003880c408001f3028b00802a08000b33da1e480a80800a310016a480600c960c000e156e8000f61010ec03ca0801efd0021008062ae370400121b6cc8002208013c3000f9c8024080112d03b5ec8048080004f064614800c0d37f4005a087de25000030800e5c168c000a08002650fae008024084703f000288805002fc68008a51d3f400f00838f050000d4806c260cb400583d880400a20800641005f288014086789d000050800489a7080042080316100614480da18ef900160080f47f0002d0806c0821e830003a880021570fc0012,
  0x902540342080007f8408a88054081eee30003d0800408001151a27b880380863161000038801008fd0d300004880087a2d780016c359f40006080013d109f50802c0800b8d60b0d880040602d0000c0802395002418800e08007cf00605c80220800a61005d1880060800529010704804e0dac10002408a7f9b0000a880de01a52c000c227214001eab346800300e46d8003e083633b00014c80a80252c4009408008bf38999480f6140b0803aa08057c500041c801208000ef080013725120100520af32c0048080044939e3dc801208054d1001d588020080424300e368800408000d30821a0805401af2803b40802635051db080a836090000320802653000afc801e6d86a00046944d6c005c0804e0b00977c809008014d5000c6480060fd7500096ca6214001809594401300655bc000c0801df906453c800808006df019abc80480c13f4029e08332a10003c080d4,
  0x22a8800500812d9d0008988018080139300290880180228b8000a20f0dc006001c11c001402d2d40012080063d00270880062a440c000412e124001a04ea4000fa299274004a0800095080017f0a2989010c041460004427aec8001e080531d0011248042026678026808000970bdb28810e05a12c00302388b40078080f49900138c800e08254c900068080f006d820011808001df08002b301e5110096080199700570c829a13fd10005a1e669c000e388ac0001c02320800660293640044080041b0bedfc80362663180018021088002e08007ed002a248024156684001408e12bf000014812608000c71a80008024080045d00953880040803079006cf08038089440000c093958005a0801ea113f68485ee59ea48003a080349d00573c800c080098900f744802601f4c0006a0807151003d5c80420800089025b4880e6,
  0x800125027da8807608044c900ab3c806618c630005c08029ed064d6880a00f48780026c652dc00be08002230096f080fcbcfb6800c808012b531ce6880242400a000360d7f6c003060944c000a08005d12ea04080120801b650f009c803c08002690074c4810401d2b4004208002e30092a88064080011b9c35d081028fd4bc0416080009507826081ec05430800e40800167144280803c08028490088e8801008002bd080052f01129900087bdd780006080886100f10c80284b7c5c00e0080181d00539c802e35352000840844f15000438803c080085d11d5a0804a08004c7012f14801805c564004c08013d507dacc800808011c001601fa28006808073030044c8801008001df08001f30157c90080080357d01b4d880640800083050d3080e409d87800de0884f4016e08016d3001a10859a08233dd00006c81f2080a3fd00025880183286f8002c0800c770ff47080060800c4112c1fc802e,
  0x5862f0002a08024f503591c803e08051e3000440801609a122300000c803cc175bc0080080188500093480dc080014b08ac6c809808007b5014314854472329401743bce2c01dc080dac30012ac800a8b7bf8002008052b1016bb8806a025f14000ec610e8005a0801e0b001b8c800a075c00002429da98000696150c0026d05e60001c080060d02e6f8805c080dfd50023b0801208002650182a480340800ef906572480920800b650079c0801008007db26f82080080479b0002a080c2e300329c8186409510007ec9ad2401360814a2b002328803c080062f1d8710804401cf88000c273df000a208013490039ec80ba080042701391880100806ff10012d881b6080496900066c800c33117c000e09fba8001001fa58002c5353c00174081ebbf0000c88064080020b0ae510806c08016eb001788800e0800ddb0796b4815008005e718c72480b808035a1002a9c8152,
  0x5fc5400106a4514003208016330cc65080660801c270125bc800a0800853069e7080f8166ac0002a43adbc00100311040002034d78002a0d1adc00580800e590078b4802608008dd002488805201ebf400e0025b7400720b6f500072366ed4005208000e508001b10387a9006801ccd8008208120e900219c801e080a91b0002b880540922b0002a1105ec001a58ab8800ae080021d00acdc8036028f6000182ec5d0000a2c3a0c001a0805135009c0880cc0801d890009d086de01ff7c024c0838f4010801dc9c000a0800d851ae4b8800c0806dcd001080804a08016c3005c848028668e44003c96216c000608002a50f217880060420cc000c12cb4c00841848e40032080521b000818800a481f2c000608020ab1414c8800e78734c001e05d5f00018020c20001008008710260408018,
  0x256e4010008008510942b4800e05a238009c08060bf00055080c60c9c2c00240809f3b003164806408001070800239024c550012029250000801dba00030080001d080008919f7010024271fd8000641a2440052080266500f888808007dc080036080a2830017a480601b73e4008407bc44000608005db62e8b8802a0805c6f0015048058ac068c0020080103f00247c809402283c00200431fc0264570f7401d86b90c40090d624d401a008043cf0288dc80240800407006694800c0801727058e8c801008887f50000e4803e0800871663c08800a0804b31001dc480200808ad700059c8024081b7bb0003bc805e01c23000840804cf3039d98800641abf4006608066730005108120080095500681083cc1101780026133f1c005409a3ac00460aab080116b36b9c00a8099de6d0000148238082c32f00069c81bc0315cc001a0239e00006,
  0x43d3400560dfd78015008002b3006ba880b46fd4c0013e08004fd50c2dc8016080475d002aa88018080136d00e95880080815b470002c8801e08004c700c8fc80b20519780018080e90b004de8804408035d5002480805a84e54c001c0d9f4400020204d000160819fd50001bc80540800fa7003a8c80540800649004a6481aa0b5bc000a40e3e5800d00802b8d000bb884500829c8006c080060d05946080209a7a200012080d3430009bc80301004b4002208007e1001cf8801e08118b50017f48074530444002208005a74eddd080620c8d94006c51e5640094080e63f00101480560801223005d808024080d74d0003e88066094cf7d00001c802e08002bd02a3308104085f25100006880641f0740024063e640006e42462400dc08003b3051da480ba08010fd345be8805a09ea84000806d5ac0084d5913400280803541000c6c81da08088f3011d488032,
  0x24230009408000591cc758802c08008f501e0d080180800425004a80800408002ab552fd8803e080210d03dc04802e08371b90005a0805abb39ec0020969004004e0800dc900181080340801af31a38988012080086912ab24800e0cbab8003aa48bcc0024080955d00045c80ea09bef800a82081b8035a08003f573a43c84d0080065300260c8064081141f000d5c8002100014b04f8e880287f18080012090768700003c8048080098500785480144277fc003008042b5000e9c805201f758001a0211f400060801645003d48806a080013305df0c802c0800443112b048012046df8000607b6a4001e03a8a000900800c0b128d408154080073740cde880920413b4003c2347e40130096b82300002480600807f6d0006b48236534c5001cc278bf803448240b0000a08019ed02b9bc80120800d3d062838800689b08c004e73e0900032080135704ed64804c,
  0xb3d44000a080462500429080444e2eb800540803fd3004a20802e0801b6b017ba48020080037306d984805407901c001e0801813297760802e1772940026080051102918880220805c8901f044812e0805c87002278808a080055d03d24c82e2843500028ea0df2c006a0800f7f095d308008080065b00a9008046080275508d09c8020277cac02a0081ecbf0002cc80340801ab1000d148030083b63b0000cc801e0808acd000c90802619df5c00460801b830612d880126d0794007808cd3c003e079f1800de023b4c007008005ab00ba9c805a05b1280008080557900d7d8803a05204400ae0433080032080014b01b424801c01d1cc00060800a97032850800c0b08380066022cd4007a0c7258003a0e5e2403f80800ef9045c1c814a5d7a60004608664f30000fc803608021e5000b8880de0807aa500a47c80f8245f8c00de03518000a8,
  0x8004c7003de8802808005fb006b28803e03c9c4002a0805e27005018803a5c36040044083f7010000a4818601bd700004020cb800120801085005fdc80324c766000182533100006080003506fe8c808a080767300c310805e093984036226a4700456255c9400fc0e405c0040080fd85004b6c80180cf87c0074081cfdb00083c8004084f1e3000054803e08005cf0bd29080040801b050e11f88008089a45f0000b880604bbcf80010c45f48008a08010c1003c6c80240802a8b0006fc80181000cbb00267c8006080050b08006f1003cc100380a2a9000220b808c00500abc4401324db798003a080206901debc800c01da8400d803b844001e080015d01653081081d4780045c06fc4802a003b2f8002a080015d08001f30720b5006e0babd80004d55df0002a3258fc0008081045d00202c8022019ea80038a70998002a,
  0xa08ab8001e0800bfb003b14803009d8ac00240554d40018a9c3f4002e78b178001808030d7004158805008015290553a8802408009d900a940803c082cc510001288006080061701db5480120801a35125d88802ab1338c003c08013430103348018080568900944c8420058d6c03121952a80162418a44002808a6619000024802401f98c001e0850200030080073700ef4080a20808e73003ad48008d71d7c00ae08042610007f0802e08002950151ec800e34a63800340802e970aba50800608002a100648c80025c2b20002a2a175c00a008020ff08bb548014080035f00de4c800a080006d080008905cc7100b40806859004458804e7f3044024209481ad00002885fe10cdac019e080b25b000570803eadfad400300808df700845c800408003971c67948062159488001249a47c00160c6408000c08001df146580804e0800829157fd4800208176e30021e08024,
  0x80c03b0017f08010080058f366450800e02983c001e0800481048ef8806408018a7082a10806c8970d8008c0800dc74920a083d608012fd00ed9c80b07dab8c04300800355006cfc804e080743f0006a8805c080114700e5608012081ee53000664802a01bb480004080008b1c15e0802c08012290297c880341800013497be0c002034b2c001e0817e330008e0801c084a5f70000788050087df0300002880641000061025bc080360df194002406660c000e08091450046d080600800a638a87708022080128f030d5c804a0757b80060a49de800f4081c91f0019b084141e33780132089b17100009c8324081054000208015b500b668801e0800b5d001cdc8006052f300036023fcc00b2274a40001a6374440034107d540062084eeb30000e0803c0800ed505706880100801039003468803c429c900030197e500020081cbc7000f10800604db84003a08017d5019ad08074,
  0xa1da0401002163cc019e08028bd000660806008ce2000d20801357002244801808003b3015d5c800e0800737027f5080d25cf174001e080559700149080640801837000fd88012489c0c00120c5ac000c01809c0003e25e314004808002e301089480300b7eec00ba0b372000040800053080075703754900500d9d6800c60986427000014812c08009710bc00c82e208004fd04bfd08034080015d1bcc1880c808006d90028788382043a3400320804d270025908042bc52ec0028081f4ed0000e48042080396b015888802003656800940811e870002d08036b05ee40006bf8f38000c0807ded0017a0801a080045d00d43c804803212c00040801ecb008c4c80c608af50d000018801408005c905f0e0802808001cd018390801408010911dfae8801c0800c410103b08072080922100311480300815e470000cc809c082f917000204807e2d1f98001a08006fb050a6480e8046a1c0032,
  0x607b3800220800fa7113a248030b6c43c0032029260001e04e2a400fc080d0a30012c48022081dfed0003a88020027c6800180a29d210000088006200e04003444ad44003c080ed3d0001ec80b6080101f080d2080540419680024031c3000ae0803a2b0004ac80ea080003d08000f11c594104180801fff0053708008095e00044e080058f197544806601eaf8002408010c1001e3080420800b57008bd480382b8a7c000a08170ff000168800c080052732e350800208016130ae0348004080031d00f36c803c60d62c004a1708780024080991f00463080544ef0f80078080cce5000128802808009053effb8802403fc6000063daf1c0006080262701c9f880260628c40084043454007608092cb0066d8800e0804e5f00268c801008073c90001ec803e0800e3500c5308094080175d000d3880540800bc312c9c080b016d260010008003d74a05208176080227f03add4812c,
  0x5a009c0050080b23f0035cc8012082b517000af080482cd20000e2080ac270013bc8018096ffc0006080004703a800800608015d702cb2c8012323e500098081397b0025a0804c08461c5000438815e080387d006d4c81b00811c1d0001848246080011b067d2083062bd95c006608008f9045128801c0801acf0e52f080840815ba1000618800cc6843000480800101028b6080440802c39026a288078593ed8003408005ad0039c0803c048f1800180806fb5002958801801ad48002a080877f00144c807408039bf046fdc800401e2f4001e080103f0020e8802608049b500046c802408004a961b9f4806a0817821000900807208073bd00341480180800d2d608a8480320803edb017af880c64feebc0036080881b00c5f0802e08001c182f2e48554028e8c013c0800a6f034cec8018ad58b402226707a00012080008308000c1402a450020149d1c001608002dd01c17080d208008bd009a2c803c01fb3c0026,
  0x80122902d094846603d0680008080042d03792880420327c4002808071870006fc802402ac9c000808000f11b517480960f1e40001e09055c000c10aaf4005408193f1000d948028080028708e62c802c030f140016080037305bb30800e0803c4f00421c818a0803e0f019740800605178c001e2834e80050080ace7007c48801c081ead3000a20801a0805bb100040c809005c7a40024088386300004480223dcec0000c01e9a80080248f980222082e18100023c801008007130336fc8006080134f0019c88048080026b00814880380801ddb000ce8811a08024dd00427c831e0801997002078819208005db03855480046dc4c4007e0c13e000b476d478002c082cc030004a0802e14bcd4004e0855b670000a8800610b5ac0024055d3400e00800b1bbc71b4807c81804c00ba04a41800265dd9cc00060803e5700fcb080162e7fac0048,
  0x8001b7afc0f8802c08000290788808022080d09f0001bc800c830acc0018047d6c004aa65da0001008129430000c080960964e1500000c8060080001d0800167082bcd00620465b0000405bf0800260800a75059dbc801886d4c4003c082159f0000c48072080112d206810800408000b5080011b069469001a080214900980c802808021dd05b17c801a2e9330001e080067f003e14802e0512e8022e02d0cc00e00825bdf000b6c805a0806c2b0073a880ca061eb4009c0800209047cac840e62a8a0018c0455e800780805fe700376880560a1664900001480120800821094468800608700d30000348036080c763001570800602549c00120800469009da08010117c00002c05dbf800120d9ea4001e08012410038188004080074501e6c0801e0800337b52e64808008004b10068e48088080d3690002ac807a08017cb028000801c080155f267d38800c0801ee30e727080507479d001720aa49c011c,
  0x8101bd0008fc807008000c170c65c805608001370217a8804608010fd0079448054033714002601d7b8007c0800ac10017a08122227954019608008ef016350801408005a781a088800c08011590174508048080135d06e720803a0823cab0000e4802427d50c0032080747b000400808818efd0006e23c534007c13670400b631d030009a109b2400bc081295b0009d480be0800a3d0060d8812c08000a303d650816e2349b40114080017b0ace3c8062080013302a9f8802a5eb10c01fc08013df00768c827e4c9460008a080060d085684802407723c004c080042700bf7c801e08001610800581012751002c5e7768001008033070070f8806e0515a4000c0806d730056148042084c9fd000200800a045d14000c08003470543e4800e0dbf98002408001f301b490801c6a4658001412ef5001ae0267e404e80d8c1401f00800125028f14808c08004450378d4800a,
  0x622578003c0487b0003001dfd00020080243d00ac30800c08559d5000128800a9fb40c001208000df088680805a0800097207a7480180c27b4000e0800b51039380803408011ef07c308800208006fb049274805a0e19a000163cebec005408000f101be34806802943400e408015250340e4807c1711bc0032064d18001c080033d129de081ac08004ff1466a8800a0805abb01728c80722b30b00074098bf6f00002881b60801231031cdc804c01e0fc00ae09a7e80054089d6ff000060804e080230b000d5c81040800a3d003fac80dc08035330016bc8080080565f0023ec8192027a600232080340100309c800c08000df6bf64c801208010a34abe00801a1cd7f4002e8a1890008c07c328002408008c344c2d0803608012bf00c5548004108624007a0800b8937ab18803a080056504cd7c805a5fd180006e57c0bc020808001b710ff5c802009b334f0000148078,
  0x53caec0096440590001c080295d0209e88012080055105c904800c080164f13c6a48060081868300066c812c2eb024001a1a2a30001e0810d4006a080082901518080a22e1acc006008a9fc0018080289700174c80065169c0000c0803e11017e08800c080201112a8f0801e080010f01106480a80801645052ddc8086287128027a08002930129fc82546062b4000409305400500800d811b80fc806a080010d0c156080628b1e1c0084080c02f002b54800a73278000080800ddb05ddf080b209e5d40012030af8002a080007f08000c50d0aad00360805a9d001728803808035c304e18882be080040978fdcc803408043e70031d4801208006fd007f50805a342354004e0800269bc6a60804808005d10037b080980807885001b20807208001c108001e700a87d04bc83a6bc0016765468002a0866d270001bc801804db44009607ae9800660bbf440012080035900d8d88048,
  0x80017f1e20e8804208002690295ec804a08001f30227b0802e18b6c400260800cb50052e8801c6362d0002a08000ef618dec82ae080001f08001fd7ba60100ea368b5405100801a2d0418f4805412daec000c0f05d4002e08017f5091d708078080004f08003d708340100120800ddb001ac4805a0818b350001c8807a0ccd94006c0806c19002c6c80901a3b94000619fd90004608009a9152ff4801495a9ec000a08019c710dd78800c035070000c03ba18001e347dfc001e0800241030e4080204d798000c60801843000e8480847307a4001008000890f0744801e67e3f0002ada4504004862c61c0006080335f01de2080544be028028e06662405780eed1400de081b5000342bac88003c080096b09cf30801e08017c90083c4801208010bb005cd0804a080069d073774802e08032c9001e00803e096a9c003c08018b304feec801e108310002a,
  0x869cd1000068804c080263f000780800c083bff3000048802a08000e308005ab02c10d004e502f68000669c3cc0024081400b000a448092183d000018094010004c5a83b8001208391c001e7e025800722953d4001a08051f5001b4080ae0803821004064802e07bd38021804dcc80006080b9cb0021ac807608028750dcb60802a8d1bfc00184d0b8c02e80803b7b03eb14807e073e9000421257b4000231934800840801c3d0d7900803612780400460bf7a800860935b4021a08019ab1c7c5880489f8d4801887195b8005e08012cd0197dc80140802f8301ab3480280a5f4e300000c813a0812f97000580812c0804bd900fd78801c080027708005f300eb510026074984000c08007d300274c808e0800301b5a55080ec083ce69000388800608008f90805048010146694006e08038a7002d50816808003f1012d408046080004307029c805a057a80006c,
  0x8049e5000ac081f20816d59001334811a080037300c898810801c8580036081979b0011ec801608009f705e5008030080b755005d60806c0832605000168801240aacc00381e976c0024061d8c00340858e970000fc800c3e8d9400300802a2f04d34c818e01b7100078042e00028e1b9d3c01fe080f78700221880040c9de000420361bc0012080006d08001071403b9001402f150000a153fe4004e08003b9093c60805a082e4210008ac80721437d8003608026270011dc80d208096e5000d68802007efb800367a7cd4000a08000b30800377049fc900120800cf7005f7c804809133f300002480080f5e3c006408001f70b457c813421b9fc01740227b4014a67fbe801860803e2300065c829a081159d00012882b20fb78c0046080d6d9000af8807a08c6d2d00001480360800c8316db48800a080e74900024c80307a3fac002406554400840800f950b11d4800e,
  0x1b0ccc00444b67cc002801afdc006002a1a4003808006d9008e4c800a08005f30800713004579005408001fd018e1080140800ab5a0a7888046d27a7c011c06226c01ba5902500132272f7c008c080079d00242c802808000670e36ac80660802fed007578801e20e41c004e0800de708a0c0807a081bc850000ec80c0080261500065c802e979050005008001b702a1708090b921b001f211282c0012081f1110002a88022080817f000a5c802c27389c0004d90bcc002a080085152d1f0824804f460021c253358000a0800b51031a7c80180801f9d00b4fc807e08007cf009af88084080285d000960834208003f106afbc80300e47bc001e06a080000608044ab002964800e08042e30060c88066080383500a57480a80867d11000074804e06f0e0000408ad43d0000a880680edc28002e0803a2b000414805601e8c000d25c0684002a044b780084,
  0x73620003208cabc00300553fc0018a474cc00583ef12400b60e2fd0047208a2f73000024820a0c9d080030080e98f000138801e03752400021b57f8003608093a700173c8016125520005a080010d18ccfc80260bc4a0002a488924000a0800dd5248268803c0800053113a00800208167f90004f480be080060726148080320bdc4c01ce18f28000107d1720008c083d3d900048880660811ce30002fc811e081c08b0000c08212080335f0013cc800c09d90dd0000148462066ec0000a081833b002604803c0801e2f16c1348006c4df28009603a20c007e08006c52eae80801a08001f3080056500f58d000a083a3ff0000788066080036d015b7c80488a7cd4009c6fb2ec00b608002ef0d6a0880e2082625d0001bc801a083dd7b000040801ccc58980032ad5844001008005ad01cbb4801e08010a5031fc880560802a1d000c14805e0834c6d0002a08006,
  0xffaf0001c0d0c68009c08018c703d260800e9ea404000a0ca7700024094578004e4ee6940008080044901430c802808009d9007ddc8062083639b00054880180802063000d28802459f0500042080013d0245e4802e08007eb2d9ab080900800089080016f03b2b1002c081b8ed00186880d80526280054acc94000220800e8f003744805007fcfc00d823090c010e08036bb008dd081ec080060700a5c8814803037801a6080017b39e37480c04633ac001602dd5000080842a9700026080d89681d0020208004190251c4802608387fb0000a0800a080040f008d54817a08036ad00538880200800ed5002fa880160f7ee400505437840058080062f007bfc805a13f3f8000223c81c000a08022f700f810808c080089f87e40880060c0cac000c69579400160850675000048802a080010702889c81ee08145d90000f8813c08470dd00018080080a9db00028,
  0x8016af003248806c08006b901c600816626028c008a080028d068ca0803c4342f800ea34299c000c08000e90668c4800805f40400348f87c4006e08003fd00536880547274c0002e080028344d1d4801e304ae800aa0ff7fc047802697c006e08588fd00003880aca4c6d000720800139013464800e080009d0cbf90802a0807091002a44800a3e5e180050c0f69800580801aa70547f88020080028d08315880289b4c1801746fd680003ec8da4c001c10d07c005c0393c400a608065f3008b3880020ae0f4003c0800c5b013b4c800c1dedd4001e080205f034ee8801c08008ef3e4b408026a26854004e0802a8b009c388042080163d004ffc80ba08117f7000be081a8181d1002b20800f5906dc74825208003a9036c4880b00800fd3066cc8805408000890e0a80800a01fbb40020080558500e86c803a227d78001a2f7f8c00ba,
  0x801a110e5de880e4080187d01d310801a0801e010021948154166efc006e0800d800824497e4000e3a56f800dc225180038c080042d54df588046085540f0001a4803e01d02000600800ae705ab60801008006d30800985002281000e08005d517354c8022080024b043b60807e081e4c004a0801741063f70800a0f6abc000801c1ec00040b208c00ce04a30800fa0821e8d0008ac803239d91000cc1f63a8003c739ca0001208002ef14278c81c00800035080028d10703500fe081430b001ac0807e0800b5d1c23ac806c93825403e40800265187a6c80220800c910016e0807a080089f20989c81e001f5040016080002f08001a50ad401001e08027af01ca7c800c75a44c001e4debf0001808014cb2040c0801e080037136173480420802029007c80806c03355800600fa038001408039250048408046611d3c002c081c3cf0002d480de08026dd004c6080d2080038f00459480d2,
  0x51b28079458226000780803af30146b0800c0dfc2800120800b2d0051ec80280801327043d4c803c080564d02c454807e9b42d0001e08018df0c50c4802604d6c8004605d7ec00420809bbd002d18801413f9d00016080222100236480200815e4500040c801c06faa400205b2cd4002a0a9d98007e08c4740034b55624002a0800119a7a180809c08000c108002090a0c09000c080026500f5708044c48d5800b80800a579acf9880e02655c800521ec60c00020836887000070801c080139f2fec98803608042b500233480300800c95001344809c1627bc029a1ab0e0038408009d900637880320800c2500dc94804e6edf28003c6510a0000a08001fd01c044800808003b30ec7d4801c08000bf0800199048d2d000e0800337251198801e4b6d0c00420b65b8002808000c708002e30379090002022664008408034c9001a44808a08011ab004e98801e08007bb017ffc8112,
  0x866d39000058802a0800d2b00b48c803c080f4630002bc80120a0fd800100800ad9002ec880b415de60004218f984001807a4fc006c11c1cc000c0c4f440038094c42f000014802803f8f40036080048b00b670804a0c39a4b00000480700890c9b00003c803e080042d0d0ea081744d2d98006a080004f08000530b59150266085cc1b000068850a080619100144480d844ee2c0030080023b0dc72c8082080af27007f5080060804cfd001a348012bb4ac0002ad9233c00a43552f4000a0803ec9013f508018080045d0d6aa08012080128f0795548012080a98b000288800c08023dd041280802a0800f9500165c80300815703001644802a080345500109880269c7a84002208045d9043218800808002090c25e8809608067df002af4802e453ed000543b36880066a247c4003808047bf0017fc80460800a85049b6080140805315023fc8805e0820c0900138c80b40e844c00800d086400a6,
  0x80020b00dce480660d6f0000100800305004ce080080e1c5000285be480001a080281b0f468481780291e4036e0822cc10000808190080003b04a8208150080179f029940815c080089b0034c8805c143e70007208007f703bf448022083742100031880260801da503b4d4805e0804e35016f20801402b058001808007ed0042588004bb68c000320804c57001754801680f13000bc0800aa90109b8801608001990280ec802608001c93ab340803a0c150c0044193a44002a0801e71000f508082193df400300800f0b1f35e4805008cebe7000034817e027ab0002008ca2a7000070806c0800097036da887003107e8001e082634d000cfc804408017f505debc80222ea610004209450c004a755cf800121a7f4400f6086618000c09e1b0003a08af2b30000548018027e4c004278aea8003c054f90001808017e900b940801a08da9e1000034805a,
  0x800bcb00b75c80a84635dc000c0800185769e0484e004df2400829aa940002c01a5d8002804ce18002408a3253000030801e080078d02c34c800c08002d70092f4805c023ecc003003fe6c02080803925004074800e08002a1033e4880ba65d13c00be791148006628c5540038080d393000524807e059c50010c0800043080006706d00900080800223007aa8802232bb54003608026b30da3e880360801a23000f84801a0aa16bb00000880400800aed007f38804253565c004a05090001cecbad6c05d642165800180ab3e89000008803c080022d00cc50800a21c06c0012080946d00e268806c1c9e00003e08024bb01bbfc8028080262905391c8018091411f0000248030080015d08004b101dab5001e080152b00442880a8080580d0062e88048080f02f004fc8804e8f1984002a080534702086880060800565009f3c8014080052700f664802e0800083036f4880740800dab120160802a,
  0x801bf7027978805a79326c0008080016101096483d60840cbb000498823008008bf01ce3882a0314a2800044f70a000de570d14005408022ed01cb6c8024dbe64c00f20808fab000cb0800a080ea89004cec80260801607005870800cc1a2d8000a068fac003e08251e70004e8802e08b8ff700003c804e0854f950000308014080183b029de88082080028701731c800c54036c00320800335a0c82880340805cbf00aa4080020802897091a6c809415bd9c0012081a4ad0000f080f008006fd060db082f610ddf4004208023bf0007a080b4022c4800ee0faf44038408002f5040e3c801a0800779006be080c408003a1029aa8808c062b00001208035c303a8ac804c0935ac000c08005ad080b74808020075c003c080b309009c94803602b4c8003a0800b4703f084806691cb780020c03ec800460800cb315f8dc8074080006708001330ba61d002208003470ac47080307562700062,
  0x800949424668800c080048b0098a080140805413011e88804e08026ef0297d480765a309000180807f4b01224080c8080c401001c3084a2080187d0242f480980b1d3c0018128354009a220278007a7baf34004008077410082d4802408005b36b3e74801e08003fd005be080e6a8ecec00180508f40040062d0c000208053fb004f6080280800d55004a10801e36801c002a08066970042008056405dac0060083a35100005c80766e9658015c02a7b000e008000e508003a902435101080800737025220802851d1100132080b947002f04810a1835a8029818694800c20de76400d86d39fc004c080032b0159b4803605b8f000263729440034080030198558480440800b573883248006592bc8002e1582bc0032080013d00b738801c08bac77000030802a08024df00086480320800a6f51e88880120830ed700019480280800a31002ba480d8080003b0800647073cd500ae,
  0x230bc800364a7c6c002a081b991000b888042080040fcfddac806632c748003008000d3c98448803c082a7ff00069080300214b00098080749b002c60812c339668004608003cb1e506480200801345002894801c08028c10025bc808a1000047066b1080aa459e5400226e24e8000c080061f004140803008e2dad000060804e0801dd7006b9481a608004276c0ec884560802627003194806696f7000058036ff0005605f56c00421440a0001e0800e951c8e44804c039c9c003c0801073562d7c80361a8c9801040800277029d2080120800611049dfc800a0810b8b0005b8815e2639d4000a226d5800b608002a501b1c4802808007b530482480360800ae50915908048080015b080025f00f96100120802c5704f944800e0801b4f0e0860810c3a513800360febec000601bb70001e5e1a3c00a8123f0c0036080b6ed0002b881e20807d9f0025ac801801bcf40016,
  0x80619d00a344802608001b704ad0880281b68b800480734e800785d88c800e4080015101ee108174080f87b003738801a07fff4007208011d139d250800601f5bc00960b7808002412c890001895dc200034085d301000168800808f3d8000665977c00180800a6f0c9ba4802a08003c7173ba8808250ba7c0174039cfc00c608004070862e0814a0800af304dcc48018080020b0ced54801208116fb000798808c1be9e0002a0804ce1001eec803006bd7c0012080026b0ae8a8801c0802c7700a59080500826d79000250805408b9ca10000688154080030108003e5010da1003e1ae40c009c0802159008a5c8070027a44004401b6ac00c6a91a68007e05e3f400ba06c09800cc06b9f0026a0ee4ec00ba17f608000c0ad2f0000a080022d071124806e08005930035208030036e00005ea811c400600800029080055105c9650096,
  0x80115f0e1cf8804612fe1c0048133df400020804c73003b788004d407f00054080006b080006da17169002a26960400180800da301f4ac80960803e09004b18800c0468c0001208029f301b03c80060800edb0fe91080d8080028d010860800e3045dc001852a7040052080010f04b4b080020800bc300d9f4804c046a7c00020800223007df0803c08b206f000028804e0b930bb000004807001a7fc0014080078d6e3a5c806603785800700a6f98015e0800425028cdc82a608000b508001bb08ba81002e5bd604003c0879bb30000fc80420800455009e88803c08075b50003f08054806ec800fe08fa41700002c803425f0a40068b738d400160801a7d077bc880322366bc00b20e1060023a080152b01446c800208064f10019288054081a93f000c40805a08001f72ab2fc802e0814f8f0011d081d60814fad00341c8076080189b003888813808001a3010338801e12825c00a4080490d00059c8058,
  0x804f8102214881e43e87a0012e01ee5c00125447e000580800011283a7080200800989006830804608219eb0000cc80064ae968002a080008b08000c50220ed000c30eed4001208019ed0105188032120a3400220da22000ea038f34002c9ccf44002a5315e0006008002f57ef5e08738080023b0097d0802e080067f009c9c807e080012501876880bc08005150075e0800624ad5c008a446680003a1ee1b4008008677cb00019c805e01bf90005a0801387018c3c804e080000738f400800c0806df701d478803c028890002603d9dc001608c0d7b0000188006080728f000354800c08011d10f5eec800e08067cd0027c88010038568003201d7a4003cc4912c001e574180005201c62c00aa08009ad027a588010079db8003c10a190006008003ad1d83b0802608091d900037c806408009eb01b41481b808089fb00e654809462fb740596,
  0x40d18001c082f44100069080180874e000680800dbd0065b080640802141000798814c08001c101a63082880803dbb000560801608030fd001a7c804820000079511bc80148e816c00349726e4002615d6b80076b72604005a083d10b00007880fc052f5001b608002d700819c8156040f08005a08027b9001a64802aa3b09000601d8350003e08001bb00b08480b4069674000610e3e0005469b2880024080005308db9080180800f4d007640814a0800ec300401c828c080010d048e4c81440802e2d01173c806e0804fd90179f0800c3c6838001e080118100f71c800c110434003a0c99f000145b5bf8001e081d77100085c802a08002590800265008dc90034080042508004c7005071010a08005291bbe948120080b9ad0006d480be080094f0107a080cc3b50c8001e1756d4001e0800acf057390800208003a900523c8030051994006608000c70834e080d0080031d58080080ec,
  0x80016718b238802c04f760000c0966289000028804e02aa84003411bb24011c28561c000a043cf800180800d136c4728802a081e76d0014dc81a4080028d03f9e483065ac420008ca9fd18004e71fcbc00060800c4100182080422a2ecc0036053d1000a221f64c001e08002ef1b2dd0804e0802ddf0012ec809a0806809007b6080d20809fa30012b481e8219134008e08046d3006a5080060b324400380788e4005a11e16000600801a2d04592080160801d390df91480500801c090074b4800a073080002a08005b301734c802c07a02400280bf8140032c951e000c408002e30e6fb88024080391d008610803237f0640058761c1c004a0801e0b0018b8805a3ce62c004e080021d13f2b88210086273d00023881aa081b70d00011c81140807e3500df0c805808000ad68ea1c802a08004b108005ad0062e9001e0801bbf00bbbc806c08024dd02109c800e,
  0x64d78002e0800685023874807808009490cb0dc804e030c60007ed0f56c001e0800b8d0373f880d4080035905f78080e81fdaf002be03f474019408814ab00004c803411826c001404e41c001e080169f085fc0802808118270002d0801412a5e800461c3a04005a080074509bd488020080078b0a8ff8803408419750000608032983fd4001e0800d850054408238027750009e06296c002a08001f7050740801e0800bf50139dc8084080804100142c80040805077001dac801e08016970c0a988018080028d564b588050080016700f958823a0800fb5003bcc818c081dd5900133c81e60829d0002e080009d3dd22c803c080074b0053ac802c080116900555480100f0384006c036e64001e0800a8b65eef0800e05a20c002e17e3f800540a5b10000c0b098801043a4c30011e0803e770079a4814403939c00140809d5500cefc801e0a82d80028,
  0xaca37d00000c83da8b0aa800e2080450500285c804208012d10c3e1080020800a3100979c80120800b65016468801613245c003206717800a608021c701419c802a0800bf5003d68802a01c254009eb47468005208022750b7594801a09f568b000010802a080025714698c80360751d0008a080ae6700230c82145d82bc018e0323f800600464480060069a480088080010d08003e503bf8901580a077bb000008818408007c90107d0803e0a9c6c001c080089b227f1c8062043288009608022870056a48012,
]

theorem S0 : RSFrame.seg 52999597000000 52999597997722 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410104110400544140155410045054000105114405114045045100004054415414011151500555515514505555455554155555155555554545555515555155555105544555505555555155555555115555555555514555515554555555554515515555154555555545545555555555555555155555555555554555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555155555555555555555555555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999596991808 0x0 D0 7575 = true := by decide +kernel

theorem F : RSFrame.finOK 52999597000000 52999598000000 52999597997722 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410104110400544140155410045054000105114405114045045100004054415414011151500555515514505555455554155555155555554545555515555155555105544555505555555155555555115555555555514555515554555555554515515555154555555545545555555555555555155555555555554555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555155555555555555555555555555555555555555515555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999597 * 1000000 ≤ n → n < 52999598 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999597000000 52999596991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999597 <= b) (hhi : b < 52999598) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999597 52999598 RSData.cov b hb hlo hhi
