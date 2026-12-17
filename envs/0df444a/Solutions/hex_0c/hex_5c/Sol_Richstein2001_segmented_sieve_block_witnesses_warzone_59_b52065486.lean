-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065486
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:14:28.108655+00:00
-- url     : https://prove2.me/submissions/38a49f79-6c09-4e10-af5c-3862ae2ae86b

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065486. Every even n in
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
  0x46f88003c04700000222f190c00684d5694000a0810229003f78800c081c2e50006c0803c109d28006004d5f800f204142c007e06c5c80004040fe00008080055108005e7002991001801b22000a8c06f10004e0800191021c8c801e08003df03cde88028080157d02d34880140800d2109074081020802285030d64850a08001f700b00880ae0821b810000d4821c7e5bcc006a080c0b30048c08002080258d01de84805a081dda70002a880a061000800120819d290015248036057a68000c0802afb052c208012080023b460f2c801208002f5009ee88008080083300f7d8800a6dea14002c08004451bbfe48016118fb0003008018a7000c9080020802507000f3480460800a211601408012080082713685480ce2a77000022080206300129c8024020f4c002c0806ebd0009dc80242ba6d40010295fbc004a080004308002f90930a1000401f938015c08232015b4,
  0x812f9100068480500d43e400e4084717700045480ee6a1c8801528abe4c029e026cb8003e0801ddb00251c800a0a1a180012080161500393c803c080434f0004bc800608030b90058b0802408001f7037ed88012c2d534005003000400460801f0f0008b8801802464802cc46f2700010080289702b470800808001eb0086c0800604b3bc0004034cbc00420801b4f1224a881be0806c1900142c80a808069e300028c81920800907005588804c08022310785a0801204125c000209e728001e0a6e64007c0801ec700fc24806208005f33f2800802a5f75ec001008089db0001a4805a01a388007a5035e400420877a0002e0e640c003804d224000a307c80000c080265900082881744b4f8001800801a1706df80857008000c506afe0806c0544c8002c354a90000a080042500363c80c808002f9011464800c0867b9d0001e4801e,
  0x803a67021e88804e150e64005a0b2458000e084487b00031c80220418c80018426d98001e09960c001e080016f00b1f0800c143e680054080019900a170800208013ed01ef6480040801d4b01e6848090976d34000e0268480010701b9800060801849018a8c8006785eb0005c08009d905b9188474080098f0c3c5080060865747000044800a03e1f0004802274000c00800dd51484408066102414019808000d3618aec80420801885081e40803e0800ceb00305c80220800419646c8080c8182e300108080016f0458e0808207fadc0074591634005e036c48001a0628dc001008008590107ac8020080abc50002fc80300800dfd0045c4804608003b9013308803e3d58a4004c088ca770000248138080ac27000834809e0801079019228820e8c520c01ee0800e2f00dd00800a080114702a744803e01a450000c02ff7800120a148c0004,
  0xfe6c802be080582d00079c827409b76c01042a9e3c001249d128002ea5a95c009289ae680094022bc002000809b8d000dc080462ff454003c08009d907ac4c80f8080120d000ebc8016080008308002870ee3e100780803eff014190801e080c02900459c80080699440018081de19000d64800a088d2db000060804e08016e50247d4802a043650003c08006b9008a7880446952d000ac0800e6b004518807440e13001aa0801223007c7c83a20802f4b014678804c08001cf0e22c080c8b23450001e08006070035d483060800223016478800405c6a00018080074f2145f08042080045501e2648056080024b03ef00800a0800b99135a5c808a0228d80008080013d044408802808033cb00598880140800043080013929059100040f19f8000611394c000c0800355993924801e080038b1088b880da0849e0100008c800a08034a50005a0801e676bb40032080699700028080160800a6103219c8096,
  0x325fc00101622c40032079c88004c080d727001200807409842dd000028804001a358000e080abfb0001dc805208008699d5288803e4d023c003a08058d3003f48800e08046df0161a4802e083e50001e0800a9f05076c803608020fb010ae8805a08046d500045c804a080007f080080501c281002808051f70389d0804208019a903df44808c4b9e9c005e0489d8067808000b50148c88014679f40030c051418003608005bf042cec800408023bf01c5e4801e0733c800300d65d80008080249b00cda88018085471f0000f8801c08006110e51a080021bdd9c004e0e3f80002a706a54001203f0e8008e099654001a08074a7013ef88034117150000208ac38d00001c804608007ed7d0940800c080045517e848801a080265302047c8040081755100080480060804dc900cfa88062022f64007e0dd09800220806ebf00390c804259aea000540800b2d16ed688020,
  0x5616001320800151025ee4807808de77b00006c80c60800fb502640080c0080b91d00018080440800259080028100ffb9002a0800751c1fdd4803a080023901011082f0081acdd0000b080064b1f54007804da1c003c0821905000ab48004081c89100015c807e080102b1037b880262db7f4001e080051b029e70803603ec0c0012080ad0500ba40801c080098500ac3881dc080254f0017f082ac0be868005e0b2e3c009e1b7d80003a697464008608000c7080025f03a301001eb0bed4004e0800f2905ba68800408000670b2aa0803608e17c00840800c6101011c800c08008050070ec807828e6e4004e08000255a55c8808c08017f50a8f70800a4c8d44003e0883c0f000020804202f97400ac080576100119481861c19e804680803c01013ae8810ecc7dac00206bbf84003008007f702d99480160801079009240800812607000420810e2b004cdc804e080387104b8b08228080e0b70010c08012,
  0x8000e309f3c080063b046c009801db3c008223b680001e0882fc00540801db304ae748018080172701eedc801a0800883145ec88012347b0400280800869007f5c801221be2000962cd24c00aa08016250028a080fa057f6c01b00800a310692f4834e080a12f00c4b0801a051b74001e0806c91000440802e108114000806871c00060800233044d288088081443b001608800808002690861b8800c080457f0007d080d60800e8f0a8654818c08477400c208026d509a078801e0871689000074807608000bf020e20808c7baee8002a08295d30001ac807201fcd0001808001e700b4208006061fb400780801253006de4801e09faf11000008801608001bb091adc803e0803ae10088c0803c0800b89003328801e03673c007e01d9f0003408001b728fa28802a0801a030027b4802a050b800006381a44005c080180700f7f4815409c192300000c806c0800167706d7c822e,
  0x82a145000198803208003fd0a2c1482460d56f8015042033800780804e3d0012988198080d3930058b882040802ce1005f60800a9912e4004a08000e508003a102525900340800265ccdad0803206528400180ce96c001c08014cb001944807ead2ba800660803335003084804e0800f4d0590a081aa08043ed00053480141154d40054080d81100070c8070080116f0ba3248018080268f004a34800e03ca30000a0815f4000c086368b0001a480b4080033705204481a4080007f08000fb30ea6d0158065ad400e40802c2f00a0f480161c91d000500a0cf0002ebdaf740044284d2c005e0806e3b006f30803c076998015e111eec024608011d100101080ea085c4a30001248052be67e800a20800185080029503e9dd002ab865c0001e01aed40038080128f004aec8034653e1400f2080472f001378807e20f15c00700a9ddc001a091738000c080033bd25e608070,
  0x8002650970388054238aa00002771fdc0016080001d0ccff08038080bafd000700800601a3b4006c0801a51059774800a0801849007f68803c08050a101479080de0810b8b000444803c179fdc0018080dfab00063c80020358180016065e5c00120805cc30016f88048080013700b77881a4080006517970080d408005510211a8803a080077301d2748026080028d010388805808004bd0078a8847402af0000203855400072035c6c0042020e18000402cd900036080161906180c805c0800f5b0022248022358b78001a01cf34005e0348180078080b6570012a880ae08002f500ff54802c262f7c000c033724005a0303c800120800dd5025ffc802a0800e2700b8f0802e01b6fc01440cf63c00e4080089f012384803205ba0000a808007db00479081ae080004308002a1075bad000808613e70001348006045278003c082cd190002c080040801dd7000f188090,
  0x822ca50001088024294e40001a08030fd0004f4806a01ee8800323d426c008a080017f014d408010080010d08002a5010621002cc32ea80006088b2fd000034806c0918d150000448096080129716ad5881c0080017b00c0a880b4035430007209b242900000c8080080c4910001dc808e0802b4f05d870817c081c35b00053881ea0800529216d5c8042080023b05f2808122080071f077a7480962878f0001248700c00be121f500266092bc4001649ffc800140806485008950800a0810d890000e4801270ce1800087b7bb800341637a00008080040f0352f080520803ea10174b480560b30c0005a0802d890017ec802808001cd0800281009295016e03612003500aabc000a01fc3800024080043f5be498800209a58bb0000148070080ea4d002c1c806e08007e10024f8813801aaf801bc080afa3003a30811403e1b800f608010bb065914802813c374000c1508dc0066,
  0x5a0e20002e05f15403aa058af002620608ac001aa4abd8009c1405000016080540d00087c800c3bcde400500800aed001d5480400800133080015b07cbfd016e08358210000c080e005c90000369fe81c00640818d690019d48050d14e2c002a081fff7001438801c0800581002be0801e08000d3012b9480803ad84c00660814a29001cd880240805efd000d9080100800af10104d0801a0706ac00363eda7000640822f8b000738801402866000120fd1bc000a0772080026080023b007a4480640322bc002a08009fd1d9100805a080ed950013d48150235fbc02a208034ff0080c881cc0800aa9036db081c208025cd000e048020111cf400360807e7d003e2080600802159041ea0807829c29000962cdebc001016202400080801a35004b448066080006b5e03a8808208175f3001cd48054080021d08002ab02b92d001422bc64004e1b5c680028,
  0x2bb7d400b0080234502fa1c801601ee400008a1c75000300814ae90011b0802224cfe400c0080052f04a424831a0871911000128809c080184d05caa0801c0800125080015b02e5d9009208004690327048060080316d003a0480460297d8001808009ef0027a8806807b218015c08009710a8340804008059e3001bc080900800373011e208036238434000808fa75100001480660c8278004808021f509dbf880ee080148d01e084804e086970002009c03d9000010801c173748000e07fd5400220977b800c0620958014a081bef3000e4c80bc0808bfd0001fc80660800935228ee080460802831005e748098108e2c029208011c3001a40801e080017534bb4c817a08750d1000090805c01d1c8001c0800b47001da0801808018d70a0a1080080802a8900cda0800a2a4194000212d8280012024a7c004e080028d00adc880040800011122100804449040800284f05d800a4,
  0x8132a1002cb8801208008a50a04dc804e080067f002aa8802a080303700d254800208003a102068080820800af304335c80380ef074004e081b217000cb0800a02e07400180802dc50007a4800c080009d0703a480bc08034af01ba0c80a8080035b012df4801c78156c03681002441001e1480fc1677ec002808000bf0800107220c5d001408086990003a4808e0c6dc80090083997d00004880380dc148010e0800d810d6d5480100330540036277f80006808349d3000130802203b2ec0012118398002a08038ff03a5e4814ad61520007a0683cc03062946200118a2219000420c690c00380809d01001e8c802802010c0018354294004a0800151a0db5881c208b24e300003480e808042e3000ec4808c161b9c003001d1440016125430003c080036d005028805008001cd65f1f880220800a1f00867c805a08000f103a860803006bdc002a026e380005a,
  0xf87780026332aa4009a08006a1009258803c0800a630036908026412fe4004808090230065e48042080067f2266f08174075b4800d008001670955c880b608002e300c6d48034080149f0206c480300843f0700012c800803227c00522653e0003006e700003808040bd000670800a0ca98c0030080010101dab481100807589019f7c8040131c64004a080032b005d88810203032c00721bca0001860be22d3000004830a08000c108003ad021d21004e189ffc001808007e118927c808008007b53f329c80481e5dc400a60711d8003208002770388c4803a0887a00020073820015c086dc5d00003881622b7be4001657ae48003008000b5080014b03808900620815e3b000424800a08057af001a40800c0807075000be8806008005e7002f2880664124f4013408b62f300001c8034080085f0024cc803c080721100120c80305d48e40488135ab4001e08003290698688088,
  0x8000e501f680806c0803209001458804801b91804e0039c7801740809e6f000c3080f008001a3094e30802a0825e5f00059480020843f31000058803c592e4000420e21e400406cbbbc002c0804417000d248006080244300828880f60803e09023794804e624d30000425b70800745c52a000285af3f0013a0e143400062167f0002a080011b080030103dd750048096f3400160804a0f000900807871c310001a0fb48c0246080059f0456708280080040f00dbf0806c0801271008868801e08002e700bcac806608043e70061b080300224700012080085926c37c8002056c98000c47b510033a0f479400360803fe901d4f080020802a6b0382f4805e02b35000ce08339850003ec80220800977ceee3080020800fef054efc808a068908011a080083317e3b4801e059998000a8075dc017046fafc002e11d7c80398019dd80010,
  0x2e15802420800f7f028c0c8004080013700f51c803c0800115012c54801a0805e2b007550808e080061f4486bc8036080010100e59880440ea80000280801cf303e3d0803c080141b004f9880080802dc7000a28803008002e304e418803415a4a0000c08011631dd9a880120801669051504805008001e730cdac801e0805f35016558801210613c001856c18c0024080a2b3001c24800a090d8eb00001880202509180028083345b000258807a086107300013481a20800a9949ad90804808016330e01c080ce02770c045a0801acf0014d08062293eac01b002ab74002a0806a930030f8806a4684440030080019101ffd4800c08074390004ec805446b8f40036093798005676121c0006080004f08000c19ad8a100661dcdbc00ba68d1a000a6080085d009d5c806e080933d0002c8807e08067130007e4800abb40b800180805b87004608801208002cf41124c801418217400640812c1d000f6c8012,
  0x308ac000608020c3001788800e08f813b00005c800c77cfcc0028080455304dbd4805491362c003c080006b0800115ae9f2500180808c9f012a14800c0800cb309c93c804a5fedd8006c055880001c080014b7ef4c880120745ec005055325c000c0800623b9e2a484380a1c5c030c037744004e02f228003627b77c00160802ccb002cd080cc111fd8005608002e308003d100a55d0022096168900001880f601c8240060080002b080040910edd5007808054d1002634802a096498002402d810003c08000c70782e8808c08005fb039b60800408006652fef38800c082be790000c08012080da0f0009e480020801e0b008d288024353ef000540808cf30061788046080fcc5000864801e080c4d30007e0801e03ad1c004201e1e0003003fb400060080013d16ab8080440ca0e8005202a69c001e0802e19097a28814621253c004809524c005801e6540582,
  0xa3121d000008802408051790008f0800a08123bf001434804a2274080004080031d84c1e0806e01cc1c0060193a9c00c06fe08c049c644b1402528dc108002c0a086f300001080cc130a0800242d6b50005e080883d0033fc8042080009d1756508054644e08005c736070001c21e53800149cb83000120f7184002a2cdda80042ad9a8c004808016bd01309c805804d76c000c080030500b4b48002059878006c0800c5b2044008058080014b08002d701023100b00236f00004a40e3800360800cfb00c1ec800c0f50f400620832c3300026080280814c5f000b108042080002506017480c2473558010c0cea9001c40207c801e008017231eea9881ae08003290091ec8134c56264000408001f30593ac8018046254002008010a32aefa480180809ac30055ac80dc08000ad0800101067915015c0802a2f048fb480f808001af044aac801c,
  0x2f87000f60cc05bb00000485fa2a54d0001808f09cb00004080240f3248002e0800a85074a84803c0800649005cdc801a0842c5f0005508046080001f0b700c802a0800829002d908048080012508bc8080720d251c003808037f100902c80241f9d0c0034080075101d55c8032080ab71005128801c74f2200098080b82d0006d0801c0481980048080025f02c41880140802ee700ebc081fc08419e9000438803008a73800360800301004a7c802a0816f2d0001f8801a66ad14000c04795402e008038c9001d1c84ac029ef4000a080033b1573b0803208000e943337c8060082dc8b000154803a080092f00328880020238fc00be8fc2f8002c08007bb073340803a0b79b400980803c850051748012029a98004608000c70471cc800808b07e900001480120800751010cd8800a080028d30d17c8018087d2eb00008480440800db7589d3c802299aa280030939a980012475e3c0026,
  0x8052450005a0800c08118ed0002b88044029a4000d209ee2d90000148046080001db2bc90803601e15c013208000d306cfc0800e13aa640040080143b11d93c807a08017270039d0804801a9e000300804133001540806c08032cf03fc58804601cc74001833b064006608030c7002a608050039ac0033404c09800180800c730035b8805a0811117000804800c080016708003a103bb15002a0be51800240800c9555e5408002080033d004c7c804091ed5c04d402529c006c0800f4f005304801a080af8b0004b880040806179000480807a22694c0012037dc8002a082b709000064800c0805273008e4c800a080146b011ef8801208000e90a94ac8012089b6d70000608068048eb0007804cee00084a7e1d8000a01e9fc001a15db500016089d3970000cc8014080096bcf2d048084101f3c004cd8084c00506c262c00d60800e750990f08074ca48d8000c,
  0xdf8240044100013906080c800c4a2d3c00060801159023e88801c0800fb5164370829a01fe24009c9c9bf4002c29ce0c003613924000c40801b37042e5881e8d11178001206fdc400662368a8000a47f2ec009e081bb830002f88018080621d0005d880b80809fc7000768807808016c30b1d68801a08006170109348088083ac9d0000b480c808ec2400ee634f38038a0801d53072ad481326416d0002608abf8900001c80520f43800032a077c40018080ad5f003a9c800a08009490597d880300818c5b0009188080080002908002e70ea9e9003c08215d1000500803a08005e7007e9c80023c0a78006402f1c00020052480006c29b378001e0800955008b9c800c0eb234001c080010d0151bc80083fb3cc00960b0020020e0801cb501c47c8242087ec001ec08021c70064e88018729bf80018db8818002e0802c0f0006b48066,
  0x298c70013c0bbb4802ac510e40002c0800ab534f1a8802ac33034000a0800dab001680801e08003591e1e3c800208001cf0930408030080018d14e42080360bf265f000004809a080088317ea408020064a00005a080074b00283c80a002664c003c08428410000b48020080b49d0005ec802404567c0070081b38500189c802aabb2f8025a03584c01a8a8980400180801091247a1c808c2f3cd4001e081387f001b108034080103d005a48803658109400b00807655000c14820208180670000a881ce08002695b61ac80480808621002a0c800c0800c2f00251480140800a6102ee7c8018080269b000d64801008007bb01611c8006080201d000c30804a199b2c0042080ac7f0057f880ac080002905772080b408028970018a88048080102b00631880920f247c00220801b05134280803c080004904759880080804261008fa88034785a3003844bc3a800260cb1cc30000048012080e77f0002088022,
  0x8000f103ad7c807808069f700ad34800e4ca66000062f46bc00a20ccbb00030080cd250005f0802808008ef301560821c0800dcd009498818e6ae3bc00340faf1400b6084a59900021880420800503014894801014ca0c006e1c9d3800ee07cc5c00420800e3b00f82882d608b014009c16685400120800f594bf9308002020c240030080232f0018dc8048024dc40016080ae8f000f90805a08002bd08004e100903d000808026c30574cc8036051ac0001e1a431c00940800db704b72c827204e9e8009a05385c01b89e8ea400120a2df0008408031ed001b888172080804100dc74820423eb9c00c8080073700ca4c800a0a71a8004805890800a20427ec0056080017b54876880481607d8002801add8000e213b1400720800fd30019a880341cc7d0006ec23a1c0046080af99000bb8800e0844ca70002cc801e,
  0x8009598c49c081ce080327b002e8c8156413238012208009fd012ca48004080023b00e1e4804a081cf01000a4880dea68c94011e08006530100e0802cb51cc800300228e8000614c72c013c0803ffd006624809c0563c4006e06e2d0004e0801b23002d74807c082fff50002dc81d403528c000e257708002e0804d3300189c800e0afa800030045be0004e18338c002a0800bb72fe870808e5d7a4c0080c4535c0196081c549000c48801e08d2c4000e0800125080032902a0b1004e080890900dfac801c21ac2c000e0808b91000b6080640d28280114089a2af00003084920a30f8300000c801a029f3800ae03bc9c000608012470cb7d080280804be3004c2080e4023aa800d408002c5026d70800a66c06c000e0800d2b029b0080a60800c77020c048044aa1494001e0c415000341d7618003c08070910052b0801408016d3002768811e,
  0x80015d0abd98801206f36c00260819ce50004d8803c2cc680001c2418a800b60802e97011abc8004080de5b003a8c803008001b1080028100fbc50026a4d0f800160abffc0042087614100013880540800061639bd080b02a4c30002a08019db0439cc80a010d9ac00120800c41005c8880140ab6500004087037f000108802aa230fc0068130244009c038c2c02da679d580018080061102fc28802c09fcd0000a080c6a10006e4804808084cd0014f48042634278001401ca2000a0080f7a50001e0802c0809185000f0880720805d0b015c9480109f9edc00f608000672af64880d40800af17673b080acd4725803380840a3b0003b8803c4f5730005a10580c001e0852177000040804008000830228c0808c02a9f800de49a7c40040080116f0016748036082a9830003008002078c4c00103a983c0048059fac007e0257700048,
  0x8000c1080017f0f103500167d16a8002008060bb0244a8802a0800a8102d4dc80963da8b8003035cbe800160a2d93f00000c809c01e3fc002c0800ddb158c448198080ac1b000b2483a225c13804360801a5101d7cc801208015cd098748805403f6900006066e4c0036080031d026b08800641b344005c044714002808005fb004efc807223d300001a09149c001801e59c00220800aa9243bb880180800083271728802a080230b02aad4800e0800c25027b08808812d548003c0806b23006a508012080343700110480420805999000738800208017ff0c18a480160895d730000d8805a087734500002480560a3a78002a08021e5000e9c81bca44154000443637400060800fad00df6880240ed9900018080085d14eda0807e07b8f401100fdeac00c0082959900014c80940f4c5c00429034c8000c08010f310d4c0847608008c30056b481ea603780000c,
  0x906c3000440b4188005204fe0c004408069c5000f4c8046c5fb50006808009a97ac780804c0652c802000ce7e80136080052f00adac80a209502800c0080125f008c88805608000c5087c44801e01e7d0005808136bd000120840a12b20c00fa08083530061c88050711118000608039ef00046c8034c4190400200800aed00154c800c21b6e4001e080067f007ab0806008005d50073f0803a0a4c03500000c801e0207000038080010108001e702e731000a08001b7016b3c807208018df1e82f8802c028840008808002a1006cf0803e037924000a0807835005820805c2c3e480100083745d0000a882300800d4f194cf88006121d8400302d5024004e666e8000180802d9d00059080280800d6925d100801ac4b27400487a00cc005801c2b400260840f190001c0800a04bb94001e08092990029d0802a080047f0d77e480663a4f700056,
  0xcfa71000500803cb501f270807608062db01964481580807fc3009c94800a0aec60002a08038dd0009fc801e670fb0001e08088d3000234801808005ab02b074802a080546d0002d08032080465d004a7480540a8adc01366f9d68002416ef90002a4097f4001403c5fc003016ba8400301ad9bc005438efe4021c16c25c01a2aa073000722bcc8c000e2eb91000400813aad000cf080140b57c8008478680000460dc1dc013e08007eb006bb881a408021b5001a1080b63b8e4c00280813e8f002e14801a03a0c0006c080009708003370823790052086ab1300003c802c5fbfac005a0209c80076100014b26e17c801208000590a4ad880260d64e400ba084a880240cce5480160080081500cbb8808c02cdb000b4083807b000098801c067e300026813934008441e6b4002a083a27f0000f8801c,
  0x800493044538801a05c7c4002a08018c1001190800a1dfebc001a0250b8002e030f3c00060e60a00008081676300085080100803fdd003e70801859f340000617166c00185087c40006044b0800ce080766f013754800c08003a900b5ac803008000ef497b7c81180bd2040372080010700e91080de086f6b900002483c825add4001c08d7d4006808001df3221a480120e0338001e020024000a08f838002a080012508003fd01317d004a05bb20000601a65c0046bac0d80038209888003a080033b080033d0180850020027a2400ac080399b0009e48104080050b04505c800602b9780016c943d40026080c38500020080c00808c9f00028080be0800065080013705c97d01b21510a000a653da2c049a04b860002ab65ae40058080e9e7000f9c801a076d48006c099d94b0000108070080bd61000210803604f1ac002a,
  0x8001c1031c40807208315c004208015c10048f88084229df000161cf56c005608008151bae6880a809564800481d6b18000c12088000101364a00018080d9f10019b080560802e1f06e614802808002f5101c7c80360268980008080e951000668800a0801525026a848044049e5c005a08056f30044f8802a3304b40076080026b0effe8807408018b30147408028470bb00030080006508009230291f1002a08008ef003b948008081c495001624800c337b14009c080061700510480280800509017cdc80081a24ec00460be950001e01d7fc00de130b7804b0821bf802de2ec54401300834d1b0000e481880801327009164800c01dd34002a080093501570080360820ec90014ec8016227bf80020082bd7d000088800a2f6fc400060800a63176658801e080da090058ec8038269e4c00181c6144000a080c2cf001b18805025a9980010,
  0x12b3c4004e02ed1000549897780044cf7940001c08004a301678882be08a29a700009c81560802c0f006c608008080096b001cf08028080001f09720080020d421c00541f9d1400483e191c003a090b491000030803891fea000be08013bb00c66c802602d268000605446c001e0823b7b000070802a0e74b400d20802a9d004fd88180dbaa0800d808000a71f3498804001f2a800260bd69400dc0749c4009e0800443019e38815c080a69100c9b080040810c6900010880020634c40058086a9a900011480aa193ba0004c09a7b8100001880140430a000162bec24007a080ded70001c08010034c2002480800d790b60f0802808003df267cc0800686385c006008034f100525c80061595280036887fc40018080035b028a048002647c380028080058f002aa882fa09720cf000024803204f760038a92c8940066,
  0x80cd9f000214803c080089b0ad6548022080194906d9c8809620accc001a080d96d000148804e071bf400241b737c02b87d14c4022608012cd07ced8804208016b500c1d4809e0800a13249ad880247deb70025e0b962c005e185c580014081c1db0000b080821cacac0078038a3c004208003fb0231188036080767300474c8030031b9c00428d787800f20800199029a0480280804d5900594c801e01a6580030080029519f068800e0800be902c7bc801013bf0c0072080068500e3b88080090bc8007c08001f7018c6080f808023d5004030801028c890002a080229f0141cc80bc0870b7d00005c801ed748d800c00fdc78010c08000ef011550836cc92088007e01cee400080802b1300091c803416022400080800527027314801e0a0024f000008800c080071302800080460bfcac002aaa8e6000140a2a5a300000880480801e4f0023f880ee,
  0x10f6ec006608038a700f2a0806208024af000cc480a0080068301b7bc8558080008305562c80a8814c5c004a08089c300035880ba4865e400660a22d8001e0964c4003a08038e3012be8803e0800e590029a480840801a9300c34c801608002ab016db8808a068d3c004808003f10a8fcc8032080008b08000a35ab921000a0b72f4000802cf0c0024b94034008e0c5148002a0800c2507572c8096080042d0197288050082a4d90000b880120803b590004c4801208004433f0cb080360837a8900046c80a209e800004e04154c002a389d1000b208009550059ac80b0080268f00097c81c6080a83700c9c0836e01a19400fa28d070015c08008f500307880ce372d84004c96a5b40008a5b0ec000c765a0c0082080098f600a68800c08077410006c0801a080204715353c80ac080623b01faf4803c0800e9b2cbf14800818b4bc004c13ff2c002c080040f00397c8024,
  0x28fee4000e080ba5f00014880dc080fc610005408014931b98007e088354002e08002dd015cc081bc044f8800322fd8cc008808011050a2d14807208001df5a29708036039cb404b601dfe8018c0813df9001e008002080049d019d3c8064049ecc00320801c3d094d50800c16fe88005808010f307b438800808009357b1538803402f730003805162000043b5de8003c08031c7002ca08026080011b016e2c8034a56174005008108170010348024080031d135aac806431bd4401b86d4a14002aaa8598004e0800c314fe26c827c0f0374030c218494015c080028108003a1009f7d000c08938c900002c800a0867cbb0001988036082207b00113480060801a6b0015f0802c0810769000ad880400800511006e8880b00800ce32be4888034080199700c990809008000bf080013302a691004a50a93400240800e2f007eac80060804c7f014398800a0802543000b7c806c080075108007d30021b50018,
  0x800665038e68803614507400200807f7900482c838e0800fa3024f60823a026934000608047b100096080080800be100b4b080049ca2a8006e2a9fdc002a08025f70c9b98800a03552c000e039188006a0803383000d8c803c080a8a900053480180833ecb00009c81041b5d94000a0807ce5000450810e0800cb9012b94802c080683b00178c808809c63c00d408001cf08007c900cbfd016001c40400320803ea1016780802a0870a7d00002c8030c4387c01b008079b100036481aa0805a7700246882d008179450004888028082d937000618803c01b7b00012080098f003d8c801e092bb00084297e5800660812619000d8c800208058ff00c45880c46425d0002602068c020a0805035000d70802208441110000e4801208002810ab7c8804208403b10003cc8050080346904c06c80043c4f2c007e080083f013e0080200807c1b00c9408052080232f00273c8002025e98004c0800ab50aed808036,
  0x804d83014d108022abfd2c000c75e31c004e025548004235cb440084082eb4100012c8078080095900297c803694a4900054080382102c6888014080136d01cae0803c1fd2e80052019794007818bd8400185f07540038148cb40072604330001808332d50000e0805208000c50168b48048084e0170000fc8030080006b08000a70ffbf5002a021618005a2de2d4009c08001cd033a8c800622eb4000360808dd90005348018051aec001e08003f108004490088f9003c08018e5003ab0800c08045610042a88006080673f00d584804e0898a13000030801808000c108001990b7181006008004c70365408024080329904903880420804705000924802a1490a000380803d3f00071080360237c40070080006d058d1c80680808f450003bc807c03eeec005008002657890a480c60802e2d0045b081ce1ed93c000a0e2d4000980a4b22b0000108090024730002898bc20003c,
  0x8441410000c8806410e1e0000e05d22c00241f7e1c007202238800720bf74a700000480160800fa71e0078802a0801c7300243c801449588c002e0831d230005d08042080092b00764480124f41a8004e08008cb071b7480020811239001aa880e408009890103608012080ee4f000c3481e40800751003c5480a808001c9080067f00e7cd00e002c8b4002208a1200042080119b003fcc80c8a0eeec007e08021c7007490817a08000b308001a50d01d501300817bc000c4b9e9402660800283080038b007409006a456bc400140d7da4005e0ca1a0004808002f5005550802c1384a8001c4080000044026138008e0800233076e3c807e08000354b10208056081cf910007848120080754d0006648354bc48bc001001a52c00121012680066daeb0c003e08bf8750000408300825140006608009f71d63cc80ba21aa000010080244d0011a0801854e8b00050,
  0x800125080059f00fc7d00360f5be800280ec4a8004a0602ec0024026e7c0040091966f0000248026080040900b860814e0801d8701062c802c09010c004877c6e400222f0898005414ca90002008024cd011170801c081806b0005e8800601bdd4006c11dbac030e5c240800100e1d9800080801a050047488024089ad9b00004080783856f000240801ebb056428835a081726700070c81ec080ebd5000334801c080103f064cec80060803b59002da88006080028700a80c8012080dff10015a8805a17b53c002a0800115014a0080200d4fc000880bc2b00006082cc2100033c802c080dd35007ec4800408030ef09fd5c80242ff2140048080d925007e54801221e628009859a12800649233d0008c0800dc90017988022080162500798c806c0deaa4006e0804a6b0041c08142091d7c0128063b14001801a1c404b408fc3400b6,
  0xd75ec005a435438001a080083f00b5fc8012080005903c7c0800666a07c009008002c50306bc801c08003290303cc80aa6d6988007204d284008a03b77000a8183940009a5e1034010e0802eb7003450802466ac3803ba08b9f5100002482900802ab9000b548022a5d410002c29fff80036080f4550057dc801eab6af0001e0c12740076a15d88000201f73c000ab9547000424beacc000c080071f06ab6c801e0f7e18002603faf4001e0fa430001808014210eab80802808006cd010ad0801a080258108d3ac80ca43e5b800120378cc00b008018a70a801c8036385238007861ff18000408005091e0180c03c266898000604ea8c00680c973690000048046080460008c0820d800d00801183199b78841a080183714f154811a0d5180001408c64800102c5d88001a,
  0x80009d080035b042ded0068081063100545c80aecf3290003608002236aa1ec8102080204702c7e0807608021970ae9e4803e08008837b1cb880464353b4000e0800089661a30818a01b5dc002a095268014a0801c8b001f2c810208e5f00092080163d0ad21c81d2081482b0026e8817c08008dd0a5cd08124086c88d0000d88026246fbc003605ec70001e02acf400300802b6d0031dc8024083186b00004c806a0807d750010c8805a080137b00372c801408069650004cc800608451c700005080580318c000020bb3dc001e0800ce304448080b8055fb00024b440380002a6cb64003a080006705ca30807aa7af2c03a008017c90518c480ea080477d000f1880ba080485b02e4dc839c080048b2aa05c80cc08023bf07718480140344fc00365853d000880800bcb0e29e080020800035080003d12d4b54090080bfd50037fc801c08068bd00a74c805601e268001802e7d8001608004cd080060d0063fd0018,
  0x127f8000140800eef004ac88018cb11a80024032060001e11641400040800905003fb480260803d2d0039d0810208011d70013dc816808001cf08002e70109e5001e095e400018443c3000840803631018818802808742d3000048801a0801ba709dabc8022080b875006b4081d6080ca01000364812c0801aad00cd0c828e0d1a2000de0802e9d0033f4800a080085300447080a83fc900000208008db0024f4802a0812e27000368804808ac6db000038802e080a63d005fdc802a020388004e0800059047cac801408002811314748034080e58b004494803e0804513001240802808012b9001050801808001f3023c40804808000b308000e30260710018080055d0712808060080004f0e484080260835243000694802e01b5280030132078028808024c5000618820c080193100a850834623b04400f0a26ce4008c07ffb4006608010730083c0803608019c701015c804802579c003a080078b1f0cb08024080017b038ef88006,
  0x910795000024804e66abc000080805a85000a1080542990a8000601fafc0060080049316bd4c806008000ad2af01c80460a749007be03961c000a08002ab01062080a8080003d080006d26b65100a822bfc000420801efd006c5480ce166ca0007268014400460801c8d00d0b0800e0818467000134801e0d2f08002808000590800463055d8900361585bc000608011ab0020108032080752500173c802a085b880064081fab7000690800e48129400580800a1f001a648038084dce30002cc805408003fb004dcc80e2082c4230007c882d6080122900134480aa0d299804f0640c68000208112a9000b5480161a779800509b39c800b4044e10003a1ae35c0066095bbd50000308042086699d0000248020b4e3e4005e01f530001a0413fc005a080001f08000b312ba8900284f3008000e081f0b500011c80060801d35151f30800a03960c003e5757e00010,
  0x8194e3001fcc83d803dad400180e77940100045ffc006e0801e890fab108114080247f01ed48816264c1a4001c080377500113480060805b490076e0807208031ff023c34801a0ab358001801d0c800462c01cc001a080044301ed888060080636d01fdf880640801db3069ed080a808001f7028bc08024080bb3d003948801e080010d1ccdf4803636d9b001161a926c04a802bc5c037a0800b23004c60805810dd30008408a5dff000018804409506000040804ccd001de880180801021002bf8802c03bff000100802ed3001a7080542faa680026080042d005924807c0800119228654800e04662800ac096a50000e0801d99000e2c80d208008f5050f30805e01e684005a08019b1005ee080420800d7901d8d48186080083f0f7650800e029ca4000c08001eb08002dd01534d0016365f700042080008b08000df04c255002062d7ac004e080263f0055108028081e2bf0000c08072,
  0x8024fb07ac88804807ad18001e0802b4b005f4c80740805d13005444802219605000203544d00028080509301746080ea08000b5065b2c8006031d40011608306cd00073480ee0802f27049ea8803e18d67c00160800b47002cd08008100002515bc008010080000b7410608002080e3c50011e480040824a250000cc809268c1d0005808001eb00ae00808c08019db00657880463a00bc016a34d668059a08002dd008e64803026a34c006403204c00600939fc00de0307500002080055d00322c8012122ac80004080013700b88080360800833017364c0063a5be80068083aebf000148804208003fb0084c4802808aa1400180becec007806201c000e080135d1737388034080159113c740809601d4b400060800c5f0f58988066080002b4178ac80a23800003aef0a880960804db30023348006022ec0003c0802c69043c3880180803e0f002ec8801a08004cf030304812c,
  0x802719099428803c03ac1001180809e17004320803c08006d3008c58814c0a5b90022008003fb0057f08018080611b0034e08048024bd0000856ca80006607f06c0034083ad3f00033c86381fb82400040982d3700000c801403a024000404a274002424258c00320800b1100140880180803c6500d628802e460e8400686ff93400820f5ce800020802e3702b60c8036080e2790038a88096049f7c006607f030001c0c5298004208341c900018c80060587280012081e8330001bc803cadf0f40032783bc80042080068300a42c80282633940078069cfc0284b2f95400900801867003514801c0801981034e54800802771c004c093a07500002480e6080029508003b301cd310544828378004408007c906fa40804607632c006208009853c29f080360808a7900020c8024086b9c002e020a60008c1617580010,
  0x49a4c00120807b3b002e20800c080a039000378805008019c70092988022d48524001408a0ec0004b8f80c00d81b5424006e080075746b5a8814e08b0dd900002482540802e3900220c8048234c7c048c1a63fc018008004ff065044801826ac74000a3a0cf80008a4b208002203fb94004a025e70005208000471c5bc480020e2d080058080035fa0813880120800d0f003b348024081ca150002ac800612d2c00066026544003008001b718d31480140805d6d00a65482d008055630003ac804e08005fb00e1b080f6d346bc001842d1fc000c172564001c0800bf520d8dc800e08010a3001e6883f4043d400008080024b0148f0801608000b3080017b01f35d004251e280007808280b70000f0801e080027704caf48012080d0e7000f30801a08023f90009bc80fa080023b01096880360815f85000eac80860ae110000a08009490054fc800608098f50088508014,
  0x40a200052080043f00b21481ca01c658001e0c0c2c002e080f9b9002f1080420804b1300bed480327bd0e800300317f800fc08036610006508088080008b08000e912a201003c08003fd01e9d88062085975300005c804885a94400d00d3584002a09c540002a0ce37c00561b8d40005e077e8c01700800e2f02132c8064080001f080009509aa4d006e0800e7128b40080524a7c3c0050080cb0300859c800c3b75b40018a82b8400ae0818fdf000a5881323c67f40022080038f0b1b10800808031ed06ffe0800a08003e513860c805a08008dd0219a8802c02194000586a5e10007808008bf00b3a0806608005c9003bac80ce08015290074688564080026500bb308040080009d01959080180801ecb03a2c080140a1ec5d000008804008007d300b44880aa1d36e4002808045d9009ef4801208001990af230802a100001d0ab384803e080202708468080400800305007e00800215ca84007c,
  0x6eb0c00062d9c6800042c23500018080033d43c6e08018080043f747210807808046c7001f80803c0808663004008801e08001911cdd6c80320803277001228800c099b0d9000010817808098a70001e080540801b23007db880a808e46e30000188032039c64006a080f001002010881208000490800115078935001823c05c0004271e6c005a16c3e000623499dc00300b6b3c00520800af102aa08801211022c003e080009d93357880222776d4001a0803a870010408016023ebc002a080147500114080380855d9b0000508012080887b009a5480ca0d18f800d20809caf0008ac80209b2834001206667000ea080029500b25480941afc94000c0811501000534803862d3c400120d5d58002e5a0a2c00f868591c002e08011d101f5c081140816df30001088032080047f0428548244affcec0074080097700817480e40a8de400a604de500008,
  0x438b4007a40d09800160d58c4001e27de300008087fe65000020813c101a1800540801a1102c1c080a80487b00026092f43900001c826e0d7e3800181f2288008a0800463008634803040f16400082d55040088080cfc50004a48012d126200228995c10004e07124400a801d6dc001496a2bc003c0800175072e84804e0c94b8002a083acf100017c80184357cc00a60800e210085988080106ad8007208035e7008644803a2c04c000140800eb7025f58803408007db1969b0802a08007f7008ba4800e0802ab90371c080be08019930038c4802a090c90001e0255e4005c5c7f34051a0802b13004cc8801ac8e8ac01aa0b2fc001a2080a355005964809c0ca6bc002c0c2fbe1000004800c04d92c0078d5866c0036083a747000098804c08000a3080017518a1a1002c08003fb00a2b880420424640090,
  0x8198670000a0803a98c724003c08266f300006c806e0804e79001228807206e3b40028024e4c01380ba36c04380817a13001bb48272b6b660000c0800bc30060e8801e053134003a08005d1019de88030860dd8007a08066b900a5148036080078d1ccad88030080085303dad8800608006ad293f0c801e48973000406b4ed0003c081b973001d288060080031d00d7e880e651cacc000a2846e800b0081e07f0008c880960803ea105984c807c08004ffd5eed48042080e903001e30806e080136d08561c8126080799300ef78822008019ed00f5e882000800f252643388240080ebed0002088168082429b000898815c0c47e0000409b868002a08012fd02250c801e080089b00211880260b2c8400100741b4000c0801bc504c28480120889e0001a1a30fc00460806e33003ae0801a08006bb02d6a480700801aad0975fc802a0700c800380801d9f00c9b8802808006233d0c988096,
  0x7d53400226129a800660497640018296c3400a80804fcf02c2ec80440805c0900143c803a0800269010080803c89b608000c080b6ef001ef0802608002952e9774800608a148002e080091d013e84801e679800000c08022311310e8801e08000c5018b948084082fd2b000114828e08002ef00cc1882587cc788000608110c900015c802608d8800082082af1900090c805c6a0294001e0800b89609e48802e080074f003a5c802c1df8b400360806e29003208801699ec4c0044082f4a70001b48048080983b00033480cc9cc65c01203be4140256080337900492081d0327400002203921c002a08018df043f0880ae0800b030287ac831a3e93a8013202e33400101f4604000c08040bd020214802a0ea5b8005692c8f4005809948c00020801cb50268188012080f74f0058f4800a0811069000510800208402f100008c800c0b8a349000004808a,
  0x8030a900b14883d808011ef0035b8807a08001cf34655c800c0839d5100061c805808325c005009c0691000014801e52c6a000300806f1f0007c080600802cff000b00807c080014b0580f880fc08000ad01b7b0806c02edb8000e0676540030d475ec00be080236b00e4c080621bcfd4002e08002ab00ca20801a0808eff0001f48022d89198001a0803b5f005f8c808208083cb0031b0808c080922100999880b2417a14001a08001fd2569c0800a08001852cc5ec8168080834d000bac8212928a48001eb91cc40042079c480018080025101ef888222080047f2b5494833c1af9d4000408022090034ec800608000ef080019101cb49008c41a1a000420f9d3c006006287c00721ac4280088ac1ef8001203e004003c23757c00200740a4001c080002f08d084802a08038c50120c0802008001250227008016a13ae400aea6ad1800025e0dbc0234,
  0x515e4003032fbcc00040aa7240026080081503e5d8800c0837991000530804608017090011f48036673038001e0e90c4003608011e7093a5080784c97a00020080009d33fda0801e46685c00fa179190005608009fd00196480d00800dcd00aee4817c080112701082c84d401a264003608637cf000218807c0806b590052e0808c77bcd800940277e0002a6704dc005c07bb44003608008c30662a8801808001eb1050e880ee0803bd70008ac80ae0800617033e40801a19382c001e104050004e1125f400468ea178001a0465ac000a02bda0004e08001c10690fc8002080161301ed4080280800295007a10800e0bbb1c002aae6280001c6f3378007e082e6c00e001f93400f02c501c00f67b5bc001300515a00078082d1f700015080d83975c000da0801b4f0187e48030076ad40022,
  0xac41c0092361f400016080340f01e2948054081d591001bfc802608023030467e08010080025f01830080360806f650010bc801e0914b80044ba199000040b95f800600852e0b0001688002555784004808008bf1eb8e480060805579002eb880b811bf3801282618a8000a21431400080801f85000be4806602960800460801f75001dc480264595e0031008009c7182c4081e0080011508001a5029101031202d3e401589a921c004e080033b32d9d0800a0806cf500a35c80140800dc900319c800a080035f005640803008001dfbf60a080560817edb00085480300810a1100056c8010080025100ec94809805e98400047586dc003c080015108003b9012aa500e001b494001608048f7011d78800208007370028fc802aa8cd40001c6f0408009808224710010d8803601fbac0268b3efec05360801a510033d0815008005f366a790803a08240a1000084803e0c21e00012,
  0x80356f0439d480025be3700028080251302f940802608010e70290448048080d405000514801c200bec0056250280003608038e300c0048022080d8a100039080aa5da2a400be05400000f808004493d7c50813e025aa401320352d0021c08179ed00099880c40316500108090660002c01b66800481ae5280064b73bd000120800d7900150c815608000890800295072ba1006605090400080e71e40004080093552bec4800eb153e0005e08019790342e4810e08059e30005e88146044f740108b0cc6c0048179b0400940800347412be48104080026900c0ac83360eef400090030da00138183350001c081e835000288801808006cd738288803c0800c9d1e489080121a93ac0068080ea850021ec802e3dc980003219c6340022080005902899880240d88100072be137c01ac08002f501d89c82f46a29d40004,
  0x86bbdb0001c8804806376800b40800b2308b560800e4eda9c001208001a30c9aa080100802f4b08ab40805008006538cfce0802e08004a3057984802608014e710a8188102080020b087e9c8238afc61400060800bcf3cac388108042ca805881f3cc8001a0800859001c348030122d2c00040801e950062c4802a0800cb907ccf8802c0827c830002b0805408008272ae648801c08598790000f0800c08000e3854868803808016bd03db38803c0805e1b00155080180809539000700801c080819d000348800e064894004208046df03fb38801615027c00841eca5c000e21a678000408000950efc70808c0de4a800d8b1cfb800d67db47c0152180001119c378846e08458830001ac806a25258800a80bacd8012c080030108008710053a100ba080332500261c80861c8520004c0809e270004688050dadcc80010080815f016c388050067f48004e08002cf0054d4807c1d9b140060,
  0x8006f10fe93c8012819f08009481e8e0001228f65c0096080109101587080ae1de4c4032c08008db003f2c82da080006d3718688008081124f0029c880840808509001510802208032170011c4800208001a500e49880a00803d0300679880361a43cc00b003d3c4006410000f103672c8002d24870006a08040b101f6748024b7da3400b0080060d0137cc804004e8ac00060800139011b98800808013870372c8805e087dbc00080800cb9003d04801ea53070004802f780000647e75c009a0801ddb0009c080200800dab004a0080e48d0b1800c008005270af3d8821c080d73f000580821673e58403ae090ab09000028802207bfe400721116f00036080944b0001ec8002080890900166080420496240028080040f0045248002320f08000a0807c9300075c803208015370042b08052080f67900027c80420add18001e0801ead08046c805424e07c0036,
  0x803481027038800a177bf4008c04e3f400120800c07007e0880520801dd70049d480a40801a7d00425c801e08028ed048c408006d14cdc0076096cd4700001880144b806000280800581a94c10801a155c8c000401a4cc005608005bf002bd883c00e5078001040e4f8003008001df008dd8807ea068b400060800b93002ee08030081548d00060080140803d850011788004136fb0001e0803541037704815268a0b00370205530007a04b904000c0fbb7c0042080096b02a0808022080cea7000414800e083a8bb00022080a6037464003009fbac000c080075599e25c801a01c8b8002a0805d5500064c806434eb4c0030114aa4002a08004279114188044080413503881080a20800b3f1483ac801608002330f8ee0802408000e9033e28800e3afe64001c0800115030c9c801a121cf0002226d54c011008003c73c6a8480106f912c01d0,
  0x1a3b4001e2535100010080075134b8708048178a40000e0e4bfc00101f020c0096173658000c0800779befbc0801e0803daf0014ac800c080024b080035f0092c5008619d0600024080028702a8f8800a0808eaf000354805675faa801980809073005d68808e08083d700378c80fc0800cb9011a3c80ba0800a391bab6081260814f3b002f4c81d619d6c80066081dd050000bc813c56dc540048080220f002a54826a080033b230a00804a0e8dcc000a1f8438003601ae2c001a080095905c6d8804e082a8c90000ac80120dd888003006be7800100804bf10069d8801e793314006e2ad760000a0800443008d6c815c0801c2b0494f480bc0258640496080017f09dfb080260800bdd03aed4802e0a5798002c50b9d000300800427036fb080580cd920005a0d03ec001a787868000a1e1bfc00120389400032081d43d00188c8012,
  0x80033d0281a080120818c890004bc803c08097f70016ec80240809a5500f054808603eed00226080134305366480120802ba501ef00803607da84002408055fd00065480142b6c04001601d118001408020a100209080342dca9801441183e0012208010930747c482bc082a197000084804802432400200ba55ff000004801608002d711d1c88008575498002e038b14005c080489b0057bc80c00831ac500016c80ee08001f305ef38804a0800985009004807201e0b0004c15a2a8003208003f50cbf44809a0801d3f000c0081b808101810001d08064086a78001405aa600042080236301790c802e1b9cc000184ee5b0009008004430b4510809208f7e3500002c849805e6dc0046080010d08003ad03c2d100a211fe140042083879500031880201cdba8002aa17fbc002a0407200082080089b18939c810e08003713a38c080ba030084003e46709000d2,
  0x802b55000a58802e0872bb30001a4800e0809b6f0009a0807c080021d1d85788006022044006c0810fa300174c80f80800607d991bc80720b60b000d20ce684011e0816fd9000870805c080f82d0014f8804636690c0012191388002c080008b08001a3198551001c0811c71004188801e3e301c000c08008e100591c80806c5ccc002e642ca800a27519bc006cb49f0c000656fd00047a08009fd076c8c813e080f9a3004590802c08bb277000068801c0801b23017700803c861258002001e2180012080161b109564801e1bb908000408002a50287a08054082128001a080130702543c80720682a0000a17ad8c003c080015d08001b1068afd003e080181d02f1e880c608007c9012b5c82fa75cad800b20804ccd017b2c80fe0a8ddc100000880060800ab509d69c806409e2a4004a0805da90002b080e2038454009608004eb00a0208038080330700103081d20faadc0036,
  0x5c98740168042234000208038570012e0801e112804006a01a5b0055e080008b080009706f8ad0048080445302622c80fe02a1a8002a080103d0d4134800c019fe400124a544800040887e410000308030080334100213080024ee834003004843c00880801cb7192474800e08000e908000ef02d7c1000c0803be30047d88018080223102786880287271e80032090746100004c80182f9b840024080043f13ace4809c085c8fd00023c80540ba4e4002e080c3cb000270806e08187c900021480060800b030702888004529aa0009208000b308001bb0791e5001e0817acd00014080760814c8d0029dc808408027ef01a7848026086e303000100802a0803cc700049c811a080061105a23880f065ed7803ae0813bdf00073c801801ce2c002e0811213000b10800e06b3ec007eb0fc18003c08000a70178a0806a080015d080028704c89d001e9464700044080060d4a5618806a0809c65000234805ac56a000014,
  0x67cd8003408000950d8c00804235fc64006c01ceb40054923a8400740800a3900958c801008005ad02ae9480aa93002000d80800191014690812c08001f31980e8857607af0c00960800be90047808010080166f001260800612cd5c001408025430007e48016080038b2feb00800c0d10b8000650e7f4004808007e1005b448006058a4000420800bfb01578c80d2081bf73000b2880ea0307a4003c080025f080038f02bbe5000e042250003408ede80012080045d36279c801e08020330eb608809c080c37f0001b0805672589c004e080539f03380881a4080013301d7a0801e6b1574008a056d10005408058bd00114880a608828400360803d1900b0d08050239d500004080a795007a288056080524300d72c802e080177b003fc0800c0803fad00367880420803bc3002ed4829a08000250800107070e314018080016f00d740800208171b90001048034086d87900009c801e081be290015a88012,
  0xa58b08002c0b41d0003408055070027d880267b72d404c0080036d0151ec843e0d1a60003c12d9c8000208051a100cc7c8042080d5970077e080060800971010ec48024080fe950047a4802a0806c050002d8801209b0bd1000014802a08003710289008084085853b0000588042080e46d003ebc8012080309500251080040800d01032fb88002034c3400540801db702b63c80640f46a40060566d54001a2cede0001203ee8400280807b550003cc800208003b3953be8800c66b5f0001008010af001ad0805a0460bc005c08009250211248016080352d0063488044021e30007608000ef0435fc803c0800aab6ac5e480c202f42806040d8a20003e1f9ffc00be080151f0155288014080015d080047f00b30100060b705c0012513430000c3713d8003a0801d09000abc8018081ce470006b4808a080392500690080720a953c0056080b9ad000410805408106610007488030,
  0x800c61061cec8036080d957000810803602fb14001ea6a988008608008230d0f9c8082081d9c30004c8802a0f0f0c00420d8ea000140849b53000398800c0803eef011ba0802e0813adb000624805a0800ab50120308002080138b003a84800a08010e7006978805008051b90322a880a2081cc25000214800608112b1004e3880661a58ec00d608007b500bbb080ec2ba18806ac080ba790008a080860800b474d3914800a08410b1000180800c081f5010001f8801a0800d2b001b94801e0817113000c08801e0803a7900251c801208004eb04a6988004080021d73e8708038093ca00004080ccd10059e8800c08001fd0a68008078090570006c080349d06163880480916929000018801ab4cb84000c08000c71f3f948012080306700539880de080f2570006c480c40cc0e4002a080037700c120806c5615b8004a080020b080042501a6fd003405022c000608004a31110c080080cdf3000720871ba900016c801002c4cc0042,
  0x8000b30184c880080362d800e84e3708012027de4800080807a4b002dc8802a080078d095ce4806a12fd80003e0f87dc002a04e0b0004c080132d130f98803e080236b0a4894803408126710000fc8062cfa670005a0a8ebc00b4080422f00661c8610082e759000234800c08012bf025824800e084200000a08003556026ac805446e4bc002a11a390001408013ff000ec8803a0737f4001a0800737006a608054080031d010078800c16cee0003c463328001c08060df006330804e0b8b3c00300200ac008c08024df08a57480601230940012080899b0007d8819008005577135f8800c080254f07bd8080360801ad5005e4480fc1b56ac00b611551000100b5ad00002210b9c00040a2414004408001070657f481320802bf90079d880c40911d004e21136fc021c19ecac010c080048b00a074801e08000251eabc08012,
  0x811225000638802e89bbfc00f208016d301d1c88028083648d00070880480657a80150080220f011b0881b81a98880034aa9010004e080a83b00174c802c0800d03015a1c803c068a9400300807e9b0001cc80de250d480012080079f015fa4801c080766f00024c800e05f590001008b3c15000030802c05cc68001c033900003008059570083a080485408d00134080fe4d00342880ba0800175010b5c82bc03686401ee0804d8d0007a080f608176a7001c54802e0263b8006c080025903234080060801105010704802408024d90191f4806208007ed00a6e88034080007f38c34080ae08019a9000bdc80a408a60430000748124080b0fb000c6c814a0800e4b0729c0803011aea00002163154001e08044ab000460800c9d58980006080032b3fafdc80f60802593004d908294081007300360880b808adea5000048802453463000bc08317dd000448800c0603200060080020907a4e08004,
  0x800b8901b68482e8080611b007f5c816e0802987001d88805008000a70159288016082a5a100009c804488f3c4001c0889957000024805064c63c001008402c500039c8044080179f019a8480062b8c3800280a8d38001a01be24005a080c277008db0802408001b10200f8803a0cdcd400500805b67001a6c80b80801471000ccc813217f7c0016239c1ec00201801cc003608035510269b0805e08fd24007402fa140054080026b00b97480485a235c00be1513080162080f0430004a483f621faf8003c06bb5000027d2b74004204166800400800e1d13f45880780808911004788802608010f10235fc80060800551052000803c080af4300144880360801c3d0007f480340d67340050295ce402080d116c001408006fb00e6d48024d0b7040016979188008c0800bf5001c308016080110b1738a480c81a06d4003a0801241021360826c,
  0x80016f6ee5308050080007f63d730802806936000200235a00018c5ddd0005808191e10000c0807e08006cd004c448066080004f03c8e880080801a2d192c98804636f84c001808060bf0160a480428659f801580ea758041a08018fd02117c803408154d5000abc83f608003b90123f0801a063404007608004a300369080380805da30067a0801810d270002809672000961b6a2c003c0802cb300059480263dcb1000a0080024b00da70801e4f52f4000238d370000c043a18006038d038001e622b2c003402f06400143543440016531660001e0d2d14004a4eb3f000d6080b62900054c80121d538000960801db7002f1c802a0816d3f000c0080500203e000b208028df08442c815208209dd00009880c4730cb00050039b90004208009710a56a48040080d0a3000f0c8018080e851000c2480aab5386801ba,
  0x800a9f8b1a80800408024dd00562880aa05485c014a08002bd5a88108138080067f5334a0814208c57405ba0802d610072b880100fd99800181c5df800b608179f50005b4803a080d2b30084d8800208033d3002e7c800a087148b0001e080a42dc8a8002430b6f00034080281f0259f8801208cc94003c21f9e4000e080015d09f490803a0801835000aa48024085d731000054803802670401143c1b44000a1025e8006c08039dd0012f0804a08004bd016a3c801608001b708001df036e110068964fa0010802d65000162775b4006208008530954e08010080023b00ad40803e08e05f70000148070080380b008904808a0800e7d0031b0870a08020ff004b5c815608f90170000108036046a44002a081f2b5001130802a0800cb90399348030082223d00088480160800dd500963080b408d19d100004880120800125111e94800c0253ec00443866d400040801025002b4480068373900030,
  0x52f04c000c07fd8c001c0803a4b02d5f4804208004fd0324f082d80800a974d3ae081740cbb28005a08057230077bc806c0209440064028a4c004208111a3002ca08006164ba4000604e7c8004808011c30d9ea8801a4db36400060803bff000e68800a5e38cc002c082a3bb00083c80183dea7c00a0080118d0ac80c801a08003fb023bd88010ace828004409049e1000040802e615714006008003372e149c80600807e5500a2e480260800c5f047188807c01fe6002b402457800a6080002b14d264842644e4a002540e7c280046027bc4001a0388a800280800955003ee88036476784000c01ec6c00020800251b41520800c4514a8006a08005db88ee4c800808046f903808c809a2a8f100002428b4c00120800593d1bb3880349c22200018080028d0532b080067d13fc001a08056ad0018b08012067c840006,
  0x800e5700d9e0802c082e66f000728801808003cb00f3388052080156704a82c80320856ac1000290808a08071db002e3c8016080026541af9081500800305760110868401ced801ce0800815007a1c8008088c97b00010c800608234e30001f0802e021da4000c080249b024a5c8014080067f011744804608085e1013f088026080254b021c148052080005908001b102e63900380802d070009688004080b62f0006608032036d64001e080521f0018808096023fec00340800ffd1d5df4800e17d61000240803b9f002728800a0801807000b3480925d17900072a6db9400187a194c0130080473504b084811a0e65f8003614682c00380215bc001817cdec00060a5dd5f00001080640802405000dc88062080c911005374801e080084108b83881540813d0500036080b6082e3a300012482fe3701b800a8080033d02e2d8805c1387100004080121d0d2b28804a1888e40036053fd8003a080063d005dfc8008,
  0x8024dd02da4c80040805e27000a7480a42773cc01c00800139116994833e047720048c4b774800043eda800054080040710f00880060704ac001a02e7180030080021d029e4880160849733000444801a1b825800040800a31095a308012080543b00243c8026080201d15f4a0806c0a54b800160871dc100003c8026149c300018080013d032020803c19f2980010080fd970006d88002080040f004a9c80760800a97029da8803801acc8008208012af005b14824c10bb4c02ba755378043808001f303a5e880be08009ad02169c80120801fa5001458800213bd34001803535c003608006fb2e9588800610775c0004080103d04e9fc800e0804f2d031dd88012064c1c00048644140026b12080008e2852ac003c08044db001d948018080070908dd44802c34982c001c037adc004a3e03d8001e4c0384005e08000df080020b13f2610060,
  0xa8ccc03a80a0823d00000c8252080007f0e58c080ec9d074800480572d800b20f2a0c007202187000261401f4002a01ea10003c080153d2e4338801e08ce9400c6da705000f40aa29800680c9a4800220829ed50000cc80420800d850617d080180af200003208450490002cc802a08008cb954398803c08023c9012d7080060e392c00040800aab338bec80120800f4d004f6880f8159a7803f6d973a402a401b1d4005a080276b00654080e601eb5400760800f2900b8988068084f205000278801e152bb4007028c9d4001808ab0af000054800e030350005a08fd8fd00002c800a0809d6100085880501000595010c18803c0800e212c13108028080061f4a7420801e082a91f0000848026035bd8000c3ec90000580800607003b10801408035710004d880a808011c5003088802201f68c00060d3ea800721f2b7c005c,
  0xc087a8000c080d8bf002430803e08069b301f5c48030061c6c01c20800035062ef080e402a1e80040056da8000e04d56400040803fdd001e84800c082ec1300087c801e0ebad00044870e48005808005a701123880960800a8104bf3c801e080002f08001bb9b6c71008a2de964000e0800dc7708a60801c0800d8d002b988044089fcbf0000208016280f14007a080045d016c00801e07c16c0010083b18b0005ac801e06a0c800de08014e7000c6c82e460296c00d6119aa80114170d9000501f6f30005808005db0be44081862798c402d004e06c00241a8fbc000e049790000c01d498002a29bc3c001c08003fba39134804e14a2100032080038bc9e4d480040815593000c54801408024050573ec803c08039dd04a14c800c155d2c001e08024df0034f0803c03a2680036081ffc10000ac800c03f55c000ca8d03c0064,
  0x85c67d000108808c2b997000dc2cbea80044494470004608009ef017c1c804e0800a7f0081d88086023c3c008208f213b000048802403db3000120f87e40006083514100006080680ec170003608c1811000034803a032550001e13527c005a080007f0205808158080332500bad0818408262510001388138080006b08000b50b18e943e608047830019f4801c051dec0026855e48005a71ed0c000c08003ad0ab8248028085420b0000b4805004cb1c00cc0814c65001a0c8150312c3400282a0e04003609faeab000018804e080038b376cec808c082e247000074801c08059750005dc804e3ee83000a40201680010087468004a024c4c001c50ac6c00261febf0001001f2300018080001108000659ed0010002031b6400a812293c001008031f707665c80fe080bce1001d9085740800cb50971b8801a479884001c080034740524c802a,
  0x9d00b0001e0800cc70096fc806e4f1588002e30fda400620800f075912688024081ff0d00013080460803e2f008d2480c80809467000724809a0811a25001e60818c08094a5000678809e0808d5f0096ec800a080016120239880667e450c00860803f65020720805ab9ef84017202e998002a0800dff0a7814804a080327b0005e080a80801741001ed0806c14205800180804223000718801c1136d000120859440018080050315f0fc8044085b48f00010c81fe2991e80132021d84007c0802bf3004d348030080238f0013ec8048b3de4c0102052008000c0801b6b0017d0800202d10c001c08013d5003414802a08003cb36fcc0806008000477a850080500800fb504786080463478bc00c20ab9d0039c110ed800180802afb06def8801c083aef1000690806c0800d2d0014b8802a65a39c0012080016100bfa08042c3986400420801c990052f880120800265080059900c54d0006,
  0x8000890b5660800a08368bf0004bc80e60809275000e80801c080058f0030d880323325c400583b9b740090080002508000a30fd28500320afdf0009a08002c5019bfc801a402998018a08070ed0017c4806808061910003dc80dc472dc4006e0309b0001e080265304ee8482280801f7b00335c838e08001eb01bca8806e080022308002dd008415002208a363f000048804808000e5032e3880080aedb800be0803571000ccc802c081731b00205c802a0250c0008a093681300001c80104c800c002a291918001852f338009208003c7331f6c802a085914f0000d0804e02c3e400662467b800be08979e700002480c00807dbd000edc81d4080ce65002244817c080148d0087f4802a0800035233678804c53f160004e08041330066b4815e133318005e6a065c0048099dfb700000c802c080014b01b91c803608fcd800240703900172080015d07e54c81040801c2d0fc6bc80180806e2900025c8052,
  0x817d0b00026080fa107c04011c9b91d400480803f0b00308c8030082268100145c80488daa3c00760800e5700337880120800bb70115bc80d208001070137408084081205f0003a880b40800a931ddab084d008004cf006350805e11b95c002c0b6a04002e0333c0000c0800eb91c0188801e08009a905ad5c800802cf5400221284a8002602caec001c080036d006abc802c080bb61000134803c080103f001804804cd25de401041fe0740018c70e94000608000c504fac880160391d4003c080037303233480320853c7b0000a08012d156ac021c29c34400fc0800a1f0045ec804608000a308000e30c6c0105b40800f2900bd38800c0803f590008808030029860000a0801ad51b13a4805a080149f01abf88026065174008e079590000c019ff80024086d549000090801808006850200a0807a1354cc0054080560f0002cc805e08052a500bd48806603af8c006e,
  0xc8ec8003c08021a1012000803808023f3012af0800408533b70000a8804808575b9000258800c08003a90a3e60809c08062950181f8805c9a2a9000f002a49002f255a8a4010a08004bd0541788066094778100001c801c0c042c000c0815a0d000504802aa1d61800124ba674002089005c0040731de40036080684501918881d6a75ec40238080155f03c99c807203a6c80018080125f021918801a059a7c001808005930c3c7c800610acd8009c04088000580958233000030801e0817c6b00084c80143aa7f4000c0803653001f04805802ad74000ec4e8f80076050d0c01b00d505400da01ad8803840803edb01bf8080400807bfd004200802c0807d75002d08801e0e4b5c002e08005817261b080140801a350b66a880220800ffd002c64807e0806ff500064880361935e400840805e69002634806c08000ef224244800e08006df002b408150,
  0x80062b00696c8024051b3403900800a6f1b8ab480140804f750004c4802a082625d000088802a19ad0400060800da30016a8809604711c00403e30f400420803c11029928800e090f5250000348004082bd1b0002f4802003703c004610a29801940c92f001ea0845c4004a081595b000728800a08540e500006c80200a92f40034080022d016f14801a08022730017d880700801087038658803e080a97f00b0fc85520800d555c0608804e0e161400469852f0003208059f3001f4c803c086aec70001c48060080078d57289c8046080003d7b412880720802c41000aa480480800ae5c863ac8042080004708000c70eff11000c080001d287d18800808043f90006b880be0800101080022304b925006e082da4f0003708016080c3ef00018c80a214bbc000d2080c9d9000d74805476263c0066b03178005408040f700b1008018080017b01f41080aa0800b2d174df4800a0800115017e388020771668000408000e310d1608054,
  0x2638bc0012080014b0800259018331002c083787d000218819008944ef0000188090081c1170000a88042a7096401c8058674004425a5ac002a08003c7006d88802803e8c8018e61873c007e04c3a002c2025ecc00c2080232f00dc88800622f84400780800fa10b2e1c8066080009d080010f34ac31002e04695c000c18720c0012a25598003c0705c000200800e9500118080040800fe900d33880260e962c004603b8e000e4082287f000d988098252fe801d8081ce9d00022882421f31d4000a0800a1304eae08030080123101fe0080020d82cc00463355500008080044521ec60805808000e50800509026eb1001e2952e4003c0813c39001adc8056270230002408016970018388016174c540026080110503e3f082ca0807f3d00022c81ae086e269000060825e067d040012080d69d0039c0801a2e9da4000408e8c8b000024800e080006d080015b087c290046,
  0x9aa5d800b208031090246b48090093714002a100002f6bfc40800e035684002a67e53000480804eaf0011c080a60803095018c248018bfb73400f008002ab04ba7481640800fe9023f0c81ce0f118000a844bc100060083cdc7000290805426e29801ce01fc3401927c64f8000a3bc6640066091ba8000eba2cec004c08011a10055bc806828005401263158d8000c0802f0500e840802208129c700093c802401970400540c2a6c001e08013bb0880b08054080b663001968801e0800bc31e2c64805a080095962353880e6080036d130c84813608019b50c8d0083e001afc00010080008303d860802631385c001640fc68005408007cf002400801e0ab3acb00000c80eaaf33b000506fb0f00010068190004208041090008ac802c15c3ec0012080576101cf90802a0801741001b648012080091d274e68805808198eb000d98802a,
  0x80022302be2081ec0aef88003608adac002208836bf0000488020ab78b800549edcd0009408001cf2615e8803e080e09f00061c841ed87d1000543853980020448088003abeb81c003c0800d21016fa4800810000ad02a364802a115fd8001208004cd080064d00305d006c08790eb000134800a0800af3001a2880660801d5d16d58c8102092e68034e080399b001854805a08002ab0056e880060800137018114804a535d0800580800be909e7d880443eec70004008003a904e3f0802c080d4e700102880480877b01000118802a2dae7c002a967900003a0801655000da4810a19224800640ce37000b00802ac503371080cc080f605002218819e08048e50023548058beaf6400f00811147002e2c800c102d5c014cbe87e4000a0802e3f032598813a449c5400160e65c801441c8300003202408c000a06be38003608002871700dc8002,
  0x8000df022970800a02097c005c08013f3000e84803a529950001808010930033c0806011058000500800175012f20820808021f1000a50828810f140001a29c3bc01721b196800504ba978018c0803635037cd082ac023e78004c08002cf71f70080200e39c0004606828c0096080032bc2bb78801442b420000a2c8e3c001e080008b0418b08050080121f2c2d90801208001670f05148022032418001257b9f400023bc120002e0800047080011b0d578d000c080258d0b75c4801e080067f068bb0800c5deb0800560800c61003a34800c080102b1a9a04823a080de9700026081960804e53000d8c8002d50250001605343c00241be64c001808074dd00cce4802a48d7e8004293d2e40008054fdc000a0800ce3002d90809c08003f10f18488024082072f0000f0806e08054d100f67c80b24e7fb00060082b1d7000090810801b6000230,
  0x8001c900db7480160eb890001e08003d73fc7d480ec07f6e400062821f000d80bf4a0062408ccbe900003880ee0804577002c4c802a080431f000f18808008df217000028800a1ec3b40008b431dc00fa0804a0f0023d08006080152b002fdc803208d26b90000208006080d16b00139c8034080059301641c8066080166904e4e08072ae3354000283a158000a080172301b24c80080be3640006080078d063a28809a0b799c003c166014003c080323500243c81100801ec10017fc801c1525a400320800e7d003998804c29df9001b20e8b7c054a02b6c80222be91ac00b00afccc00100803ffd002634802c050ac40010082d0790006cc803067c92c00067329f00008093051900002080060805cbf00029c802a0d9580001c03db480014099a503000020801808006470526f080841eea68003c08003ad01a5f0802e08196550000b48032,
  0x8000b302fb40802810299000ba01be940114085c13b0000b48026081548058601cd34000808003fb00f6a4815426e38c006cbedd6c00d408019db0037dc802a080fc59000590800c08af8a10000388006463bc4001808087cb0006c4803603869000d8080079f1fbe0080940801c4f054738802a08003d14de47c8060136104000c080004308002e308216500481104b4001a2d7198002a08028210bef6c802e7f6ed8000e08016970086a480466ad9d0001409f7d37000008801208056ff007d8c807209bae00540b94b60027c08006170026f8806c178b70000a04eb9400068a7590001a0a5c040006080068300c4908028080022d0079e0806c03e388002c08664490001d0806435b1e8006cd4ffd0000c080250700067880120800da325cfec802a080006b02e800804257396c001e0803ba50005408084080010108004eb038299002a08b459900009c8044,
  0xbc220002a080fcfb0012fc800808031b1009b5c80c00235640090080288100085481b64ddf10001e087f4401f002ecbc000ed77db8028008000c7080038b019b790044884b90022e5f7844000a081188100198080840864ce5000078803e081b9b9000194807e4bd100001606714c003c0805617006c8480cc081556b0001d48062080021d46880080ac0800fd3006078803008009ef0016688096080005908002510f0f850062057008000442ebb000260b033c00103c216c0014080017b016d5480d209fbf8b000008806603a9e4040019356c004a080337f07c708802202232c003c0800aed00b67c809c0800c9d0a95b4803e08000172e2bd8833c0826bc100017080ba05935c00dc080337900222c8090080010f090144800203d18000160809cf10061ec80060801b650b6778804808008ef013d58804a0803a030004e48012054e000048214b50000408f5080014,
  0x29c57c006008094c30024bc803a080005363936080505bf9c0007e01cc4c007e047d08000408000d308003df062c41007a1e61e40040081cc31000894804201c18800e608005d500283c81728917c801ec064bc0017c08024d70107d880c40802a650942c081e0080023904fe008032080025f00fbe4802a082a99b000118801808008db0815c880060846eeb0000dc800a08000d3080037708be49004884f07800d4080118d00404080cc11fba8000a87db3c0042080490d0068d0800801f280006608010f3004ab48012776a10008e0801d1b01437c8114149a24035404686c03ae080085902392881680832bb70000a88018047c58001e741b1c000c6e9d6c0032080063d101cb0804801e2000066080169f08ffa48006080025f024bf880a20800fbb00232c8006080102b0020c8800c08da400028080033702a99080020800f310b22a48052085048f000048802c0801d530372708028,
  0x14c034003e01df60007212058c006008008832ed614803093b97402f208028db0017888008080122b0529b8801e093f23d000014802808001e7430c7480120804955020ef8802a08001193ba89480b41241ac00020812f01000188800a08104e7000b4c803e1990480012080122900ac248102080002f3f458080823d127402e80804261002d6c82d60800c91028500800c080010d08002ef0501a900141265c0001cc01638003e0800dbd0a7e9c802a080266f08d4b880a00853c80026068b4c00ca1566180024218e50002a080009509921c801eae51c000980a4410002e01f7340026075278001e080083f007aa4802a023e88006c0800d8d06d480800c04e3680076082bc0d0001d480481e5a3c00a408083d5000284803608003fb00cbf88162d37d34020e0503580092329ad4020e08018ad01d268811a08022870aee0481020cb1600026,
  0x80036d0060e0802808002ef120b10812608078d90009cc806cd5e13c0026089db8b0000a0803a088ec13000024801408a8fc0072080007f0800199025d21001c0ef80800202e8838006c0800a3d029770801c0800779137e0880500decc8000c02daa00048080aceb0003d0803c33c3f800a247b13c017a0801d1b0117208592286134000208012b9002cd880180803ae1007b68800408002234a8680801a506a44003a0809e6f00328880060800e1d001794800c032d0c0032080052f012e30802a08003775c418480580800265080052700d5fd000e0800b8d01bf508010033db000c608037010137c4807e08000ad030b588090080005308000df02f179003e52c114003c080d58b00049c80400807faf0034d48014080044fb5968480be080c3850003f080f80233e000ca08009ad84c804812022e02400140f70fc008a0802ff5002990806c3eaf68001805c318008408010c901034080d0beb7e00042,
  0xa23f8002e080042509e6c480141a2dcc00e441a25c002a08001fd0b637880a0080bf6b001518800c0814cd10026108014454588001c13ffb000501b71f000b80822600030080013d7fde80809c081217300154880600800581002f2880320800a39006f34869a5c2ad000140b6c18010008000b3080010d696d39002070b478001c568470000202f4dc001c045dbc002a08011ab014f4080120246e400120815fa7000948802c573e200222109204008208000b58b2ac880020e3594001e080a0fd0002a880840817549002410802a08011d720bd0c80061bafd0007c08009fd00c4f8801208021350081fc80ba0802e790019e0800229354c01540803cdd000bf481a412159c02c4164cdc004a085814b00007081ea978b34000c0803a150038dc8072080033700ccc0802c17ec28002a10d294006008024050386e480040830e830001148056,
  0xcc662800880801537004938804a080a4ad008774801c0818d3100038480020803995000b388082080060d011784801e080022d01d328806c08000a308002a503c4b100c2080907300025c831c023e7400120800c2503bcd0801808006a11ec0008012256854001e080008b080010166b8e1000808004c108005ab0048b1003c08007450134a880840d01b0037202b42c01f0321204006e080071f00269080a002e89000420800241006ccc80320801051003a7880780801ad50008f880300803a270630f880f6020e6c00d60807ef1003ba081040431380048080025f0520b88042080625f005dd4805a0801d21063790802808020b1001a40803008005fb05a7e0803c1709e8004205a1d4000608187c90019c88078082c7a3000168800e080060700bc54811e0803d73004dd0805a08000a308004cf01acad002c44131404ea080033b009cf081280512e0003603ef9c00460597a8004e180000b855e1c803614b320003208b924005a,
  0x8000f108001750d6699000e129efc00420800595a0bfe88064080044f06c8a0802a08000ad054024800c080015d142674803808000a70800233105c150060081e7930002d4803a0800067516150801a08001af031fb4807c080019908002d701f83d00f00800053033e94809808034bb00a444811206b7300326081245b00010c80a80e669c001008019ab001404800c618ce4005408012d1013be480304f203c00300800f5b001a04802a03cea00030080003b1bf30080b408004c1c74c28808c08013ff019280808a0801511003e2c800c01ef14016806e6a400c002995c013208235f90000e0802a16777c00220800f470076f8807885c51800267223b40010081aa5300009c805a080de4f000cd8800608015c1004ee48054080072703cd7480ba0800191113610801e79f704001208132830012308014bdfa48049c0ba8700012758154005a0800b6f017c28801e0801b9d05a21c800c08022250dad3c800808005d1032adc8066,
  0x2fd2000240803f9105949880340802b4b015c30800808006fb09c0e08316086728900003c80321ad0b0004608001eb23ed94801211ef200006081fddb00009c80600800d0f02664c80540aa8ec00720800fa115f1c8801a543f040036b6790800280803bd7000498803ed139a40036087e70d000130809408029f300067881e2cf5854000abeafd000500a74b000640810049000c488032238894002e080148d1c6b78801e858f54002a08072110021d8809805777800ae0807a4b001c9481680803cf104b27482ca0811e5d00167880281cab98002001fd080064040a700008080067f00c46080dc080040917f838803008025810a39f8801e080b4950004ec8054080040700bab48006080110509fdf8802008049df032318803008026350cd9d880be08005110800607005515017417e20c002608004cf091438830608004d500c94c80464c3950001e062d2400260800c5b001d488010,
  0x8002dd01a98c829e080058f0032a0824e09fd68f00001480280810f33000924802c03b014003a09cb28003e11ab2c00a6080006d022920801808009f501a190803c34f75800300330a8003c0803199000c608008bca110003a4bea6c004208075fb004b4880b00800d8d00921880ca7b300c001208000ef0a500080480801d9905b350804e29bb0c0020081156300295c80fa03dda00038082f300070080f82700069080f20fc61400840f040c00ee0803d1b0031f8800202044400100802c69059b8c80801793ec00240a0b5c01c608012970270f08362080136d001a5c814408797e100004c801608011c52f875880140d39f000400848089000090801808015970162c08006080107903bfac801a01bd00003401ddd8030808006830026f8802e082a667000d448036080110b00f6c080020800049063c7c8018a7566400220847d2500004880c20802a830014448192,
  0x80006504936880180a61b800260801ac90b80648042391268005203152401d06f8194013c08006c50ae3e4803c080079d0c7d94807a8caee0016e2d494c03ac02ff7c00060800f170015608012a9a90400262c28b000463ad43c002a08057af0075f0806608038d500705c801e0807169004098801a080017503bdbc805a0800595004ba080820800c2f0574a4804e080006d043980804a080fcc5000164802a160978006020e658007208000650354ec806a080006106c660805c080076d00e63880ee0800c0b00af1483600646ec00620fd8c8013e301c7c010c08003b30041f4801417533c002a02c85800460ddbbc002a78b7d8001208052c70003fc802c3bc074000608002e70800511008a710030081190b00017080420806377002f5480540800dcd0053a4805e08003d10ec6b8807ec04aac000c0e739c004a0abf20005a082e87f0000a481c8,
  0x802a6d00127c805409352b700001c8010cd4964001a072b50003408004c10872b880b6080351702116c805844d9e4009eaef3d0012022e350007c28f038005008001c944cb888510080bd17002c688046080006528effc800c0800043146d24802abc8380003e873e9c000a0331b0001a5248c4009408617b300018c801418b7a4004802696c010c080068300258c816a947c300046080000b9a2c84c05a1cf2f0005408e76c700001880c80848bef00005880100809f2f002c88803c0a42e000a201da54002a2ccc28009c080015b08002cf02de11004a080078b01321481540a461c0108c8b4ac00681ed5a4002a03ae2000304c63c000ba0b28ec0190032634011a0800071080016105782900260800d79829e14803627c4c00084316b58001222e4cc005a0858a3b000160806a0808b13000f54802408070a50002f4807e,
  0x1f79600010b75280002402a738000c08000b51351e0803008027b900a1408030080080f01d52080382a4c100030203350002e08011a500521480740829fc00820808e690001f8801208e6809000024804e094818000c08000df0bc8b080420510e40042072168000e0868e3f00004c80905e6e1c00880800a8501374c8060080127d3b832c80500800481019cf4807224caa800e2080113950bf8c824008008dd2fdb04801e08032a70071e8802c08005c92df80080900800b9b0f6ca0806405dbe8002c0587c0003008000ef1c67e0801c080074b0057d8801a02b744004c1b0d8c012614b710028e2800003da57f4810404120400180806c9b000cec803013d60c01543f34140210080110504272c82821ef0f00036080091d05e97480bc0800d3f07d3cc800a080050b0c6e288002082fd490007348010069e4c0008085e5c003c123f640060,
  0x1c0bc00320812db7002588802a08147310000dc805e162d680014080259f02c1e0804e08002dd00d4fc802e01ed68000614e1f4004a0800a933adaf8814a2de104013808024b50328fc808408a484003a1ad2b8000208004a900e4ec8070cd202401140803d3701665c822a080013d0164a8800a08327310000fc80500f1ebc002e080cd570044e88026080a91b0001b4801e05b97000100800b9902847080387fa080005208bfa3d00009c831215ade8007a0813a6b0008fc80760822433000be880cc080b173001140801e080ca250008f4800c080135d00192c808c0e6aec0012080114709c0d080480800821003460809c08002510800419015249008e08042c5000954804401d2f400485c98dc00940801391151a94819a71261800be08002b3be7e2c80206c3b54002acbc0f8002817d138004a080079d01c694807c493df4009e080003d87aff080fc08005cb0b1458854c,
  0x8012291003d4803201a84000360347a4000a080d9a90006c0802008008bd01a380800608011ab0050148046a57878005c085ab00006058c6c082e741758005a5ae4f400462a08b8003201eb44003a08000bf26bdd0800e0802b6f00097c804c0802aeb0006cc800c08006851d3a2480aa0a205a900001080a24c9d440078080529702acac807611289000120346d4002a0801795208ba8800808e03ab0000288048020b8800163c9054001857ee740086080335f0058308046080029301d5a4802a080206307c590804e05985c03d208036530285f08020080d7ad00013080340465a8006caacaf003020812dd300189480240801ce100096480ac08177b500030c8054c2208c001e0804465024b88801a080007f1fd27c803a08063670011a0802a08004810065f480320802b3d002008806608016f90604ac8024474fa4008808034690006e480ec09fa9c0058,
  0x802597006f788024080095f00d47080240806b8003caddf3000788b6680005a061ee400b40624cc026c03d4a4002e0801459001d10819a0800ae7001e148168497fb401d826d6fc00f60800095080076101bf91001a08650c0030a4d43c003a08000fb08001c903f7c9003ea78bc400a608015110132c080f008005d101f1a0802c08179b900279880fa08027950014f4801208001af0a4010806208049030007ac803c093403b00003480060202a8004e080341300a124831e082ed27000050803409e35f3000018809808001370230a8800a0a368c700000c80060800c5f00a1b8806e080086900977c846e0818ee90010a0800a0802beb0025ec807208000b5c0b5c880600803055009eb8801201a3ac000c080234503830480681073e4000c0800bb90037b480521f686000060803ad50051e48018528dec006208008f5023960805e080cca7001a3480f008002e30defb48042054240000e0c6dc990000048040,
  0x803dc9005de482180f5b54035208000e30d3c2081ac5a6da8002e080095504878c8006b8db20002602caac00820800ae50e613081e20812a870004c4803404740c0006178218000e0802ea30057ec801603a470000608002874a63ac802a0300f00060082a2b1000d50801a0c6c4c00c60803419000610803a0800cf701ee4c802a19ab38001408036af029f80802a0800f25002d3480580800eb700b0dc800608102bf005610806824506000522dcb1c0152b1d828009c13ee20012c08350b700009881428f1d44009e0b5958040208003590110748046069b28003608041ab001bfc803802888c001c651804002a2f2b30003608009eb0146ac802c0804ea10192ec801608000c102112080b0048bc0003c0800119242048800a55c134000e929738001c0643e0002a0802e3300b424801a0f8ea800580947580018,
  0xc7e32b00000480820806403005808803c0800af1037b6080025599fc001c07d0ac000e080826f0002388058080403f003a988048179958007a57d72c025e080030101a068804e08003e501fb3480780801b6b0126f4802402347c0010c28ddc01d017e2bc01c8074fcc00cc12dabc0076034230003c080440b001ff8801a09c32d700001c800a6282f0007a0aeb3c0028079a7c005a082089f00007880a80b4b5800060801a2d001a4c8024080074501b06c801808096350042e4802442f39c009808003d1068444805a08002f900f21883a877f468012408002950389a080480822e91000090802006a910000a25a6f40008080c25d003d34801608053b9024480801408090c50035388004530fd00018062fa000060801f85126cfc803202a0b0000a080632f00333c80ba0801e1700bb3880d2080c881006e34803805bd9c001e0800a81019b688112,
  0x804ed7033af48048303c7400120806a870028f0806c474b48005a0805527000724802a080187721e99080160bae7c002408004a9048dd4801e189540007809b8b00074b0b078000608027af01401480c06dc9040012080f60d0004888036080067903691481c008004b1002f64800601e6c000a40ae51ff000008800c080031d0095e080284de470008608006857801c4829825752c01b0b06b7400380804483000c948004b1eb2c000e02c3200040080011502b0e0817a080cd6300056482d01e3da4004e080089f002430802c0800a630102588012578f3c001e01c0e800cc080008b05de6080c6080d34b00029c800c0652dc00a8080073707430c802e07b2d0000e9d6c7c00240dcaa4000608017950036e0809448ff1801e8030188008e08006fb04a8ec812018252c00267e6e00009c08000bf018a48801c09b310001a,
  0x80001f08001fd4677a900300800ffb007d88807a4a8574002e0f223800080804bf1001e68804608070f900024c800e0a823000120803a2700042480400800c9500999c8032080534b0194988166080040f0117e4805a08020c5025a88808c19c010002a02686c0060080007f08000fb2d9a9d004601b5d002f608064f70023e4806ac7c2f00308080040f053de080220298440030218f1c001e08003c728ec0080982f96f0021608428db00034480f6080010d080010f155909002edb7be400c00804c55000ad48050080031d009544801008013670bdb34801e08000a30191a0800213cf040004080154300228c805a0800265b23b60801a0623540090080a759000284801e0f90d0001208015052a527c8066084b8d100026080040802cb7042e5882522239740246632da800440429e0001c0800761749d4880720801cf3007a64826a081568b000ed0828209a08c000e0800b93001490804829d740001e,
  0x21cc000121feec4001e08000971d556080bc09c998002e080b88500a1dc819415dc6402da08001eb080060700b251001808004cf03300080d2080014b97b3fc80380f68fc00700802135002cc4802c144124001e0685580046c72d8c00a4080035b008eac805208000f1097e0080486ccd5000140804e1d000698800a080004709b2ec800203799000240602480046043404010e080860f001a408012b4e3dc00363992d000b60896cc019615f6a800660e1e34004e080052f0a54b0804408043b501bd88800c080049d110e90801608032e90067ec805c080049300e974804c16533c003008029e90020c4806808499b10002b4804e0805cbf0004888012363a34007c080051700aa9480d22e6f6802a0d17138006213316c004c1bc654012201ded8013209ba2c009a021990001e055554003818beac0046,
  0x81eab1000cbc80540800eed08108c801087099c001214d330001493b7580004080008926b2c080660800a1f6f7a7c800e080040901d638806408001e700c69080c206775c0052867498001a10fe64025c08025f9059ff4804a08010a34dd638804008038330005e880440802ba3006c20802808003f109105086c29338d4006401bef40018080013726421c802c0c39bc000a02de580038080fcfb0030588060080b5010004d8800c0803841068e60802a080258d00176c801008031430006cc800877aa0400220834cfd000138802a08005290d82f4801e08004bd3bdd6880360802acd00e5d480aa546778018c083508d0003b0815cba72b800ee0803e8100326480480802653001f448008080029301b2ec8028090fc9700003c8066080074f19bf6081b808000ad025ff0821408001cd07fab881226e7c1400ba08007ed40a650800c55dc18006433183000080801a030438a080460800d4f00f12c802a,
  0xe7b3c025e3cba400028412350000e082db530005cc80180fd3b40066081825100011880c6080149902c42c8052042a680018085068002415225000860800283046c9c800408572ef0001748038081b03100013c80420800a6f003188801e4e5e1c00700dc11c01880803eef00b264801e43c7c00088080006b03327080ae121e6c001e080093502485882ea36644c001c082309f0004bc81040243f401740807e9100c5e4801cd803840036085790d000048827e50666c000ac71118000c08065ff00d170803e02a154001876d7dc002208002a108003fb005a610030080001d07bc0080480802803000bd0800257e9a400180391940036127310006a080580f000d44805c09661d1000014800c08046790054ac804e228cb001ea08c85c01d0080bd0d004b4481ea08000df01ba3880440cc1c00190080adff004320803e0800af306599c8024,
  0x8000c708001510d8fe100181274f0010e1e52b400f407ca1c00a401978c006408067cd000ccc8066112cb000800800971030050801608038d70480b480aaa4a73005c208083d5004e3c802008029bf0d3054801608001850337e0801e06774c000c08005e7012564803006362400060879b91000060805ca3cbb8006608017950156048010083ac01000084805c0809e470001f4800a080003b088ef0808c0803ffd0008988030371d5800de080013759b33481ae0808c8f0079e0804a6c65d4003a2e3ab8006e0435dc002e0800119080062301c62100182bacd00084080017b06eaa8812809639803540498d0001008002ab080032b008791000c080029509d5a88012080b9b70023f4801a08195850001a08010080243d10590080362152bc006209f3d4700001080169f0c840014b32a0c000a02a5e80096080135700779480241b47ac00d2080cdfd000ff0804808004e105f4c081e2,
  0x806e03008750803c08008690130d88036080041b032bfc805408445df0000bc802408005275c66b480360247d00022170db4000c14195403209628c4001008023dd000dd4803e080089b001d48801cac4d600030080163d0158408284082ba450001a88082080263f000a44810a088535500002080700800371379740805c082f7cb000508800c0de770007e08009f769e90c80f018f754003a08088370077a08032081aec10000bc802e0803c6500ba60801470ee48003c0800d690b08408040062640000c2f9fb8001e0820e4b0000b481fe01bb70044a09095401a636853000300800c11001930800a08081c7001d1c805a02d8b8011a080d2790001a480c0055e6c0032083e4650000d0803408003fb5047c8805008008dd003b6880120807dfb0009bc800c2eb94c0030088294300004c8046080a27d00756080ec0227d800c410000f10131408050514c600058047af00008,
  0x8019cf00a3c0823402d878006c22a080001008003970b8260805408a5227000018801a03914c001605de58001201b0cc00020800dd33506b08028036f60002c127ec800b41611e0001cae376800960800377c89ea4807a1e4c5800dc02aff002ac0800cf70011b880141479d0000408002cf03ac0880080801b41003d188030080034702abd8804c029880032a22a58c000e0807b55006430803c838cd8000a0903c33000054808c08002bd01e8cc809608015cd006bc0810e049f1c008e0800f5b0034f88044081614500188080100800f430ccd2080265668cc0028084c73f00020480260b9d980054959ad000300a381f50000108010082e547000150801428e508002411e66000b80230d00072080033500d5b4801a0800101080010d038cf9014e080059300915c829c08012970013c48016044e680014285d10002a0273c40006,
  0x80102b0892f8800c08038e3000a50800e2f3c3c006a08000a708000ef16a1c100140dda68005e100001f080007f44295d01aa0800359044a488030db92b801740a17c0021c08010510010688050198ae80016080856f00045c8008080636d000d3481620b16080078081c037000638827a08000f10bcd0c802c080366b00d184800a0800b4735a5b88008080004f11f4b8808a8a1c840042080189b046e70806c100ac800f0080279b00104880a6081048d000114803e1c1290000408451ab000048800608015c50012848072137d7800180805e0d013ea880140800a570f152080fc080f98000c0821a63000070807065aed0001a0802b3f0019dc803c76564c008e0808c5d001d28803807b038014408002412291f080426802fc000a747c18004a0551ec00580800053080010d8e9dc5003018d434005a08007c923f58081a6377d8c0046083ddef00043881760815ae10000bc80280801bd90912248056,
  0x4cab8c000610494000720f8814000c03a944003208003f10a87a080b807fb9003d208001370253bc8366080021d022c80802a06addc003608001f30683408020424280001e0801e4d17be5c8036096d28000a0d0adc0038071f0c00220804db101aaf0810865940000180801505002130803e0807b3b00a95480726dbb5000062a8d2c004e08010c9437098807e0aaefc000c0c66ec002208004c1030e70801e08000f10193a4801a6d8800002a0231c4001c080026bd71c0c80302262840002080590300a2d0804008008f901ab508038a0d3e0019808016cf12463082a0085930003408006f1003438801e507ad4000644c700001e080047f04d3ac80325cc2a0008e080007f08000b50d8cfd00de2ef728021e20f8e40012080195100137880842040a00018bf1190007eabeb6c00b801af4c001e,
  0x81321f0006848068156b740006a3940800180d5b68004c01f650005c08a4cab000028804603618c000c0ba9840030080031d0a7cc48098616ea4000a63e130003c0801b7300088880124363a40026080006b03e1c8801008023ef02ed5880740800aa9943040800a080079d002364801e08000bf0211b0801e5bda9c0032080038b0066d08036abbaec002808002e301c80c807e019ed801c408109d50004d083e4879a7803841486400016647184003e2524780016080143301ee7c8060080042d8b64c480126799c800660818c5b00030c8018974d24008a08000e30633788006231a44003c08003f51df46c8002080e915000190805a02e324001808001e73485cc80041e28d40018080011b1b092480020800239014d10802417ca2800a008238e500016880080808af5000328804021dfc800060800fa701cca480840801a6b0602ac806c,
  0x80015b01246c800c0d5f64000a08007c3001ea88020080091d17bb98806a200274006208013430031a0815a08001d31c1c1c802c0802441003e248040080050b07404c80200800551002ac484380800da303804481e00809c9d00031c8012c284c0004e0800b7b0252c4803618f9c80040d550b8000e08011590347bc80e20803b7b00a63880020f98bc000a0990c0005a080020b09135c80c6037e0000780802ab903d650800c6b6e0800780800dc7001608801e312e640084bed5bc003c11061c00020800fa71257f880c408011fb00a8c0803201a644003c0804a7d01a4648046a691b8002a0802e3f05b3bc80505f0e6c0028092a5a9000024805052f43c00160800277030c4880305dad88004204c944002a0825f000120ce8a401b2080046908005a700aaa9001c08018b301167087d029fbd000540800329057668804625692c00380a03699000014801c,
  0x4b83400900a144ff00000c8012080002988aa00806e2a8494001e6513b80060080078b01005882f20814db5000b94820025a7bc001c080064704c26c808a054df80008080a7b90004b880640864321000060808408004690164b8802a08147400320801445001be0806a08002c501ffd4800e0801d4b01bc50802402dd7800360801d8703e3d480520800577008c58833e0833a2500016c80120df8f800467b5ff40060081215700027c800e08153fd0007f0800c08002a12ca3b8802808004453ae8e8806208a83af000094802408013d5004e7c80160cbd90003e0802419003cbc801c1722e4004e0802e5b0007e084fa08000b34dd64480604e4c54000608001b108007eb00c4a1003a0801afb131ae480960800a85017c40800c08012fd048a38801a08009ef00c134803a08006bb525c00805408007c9928698803c08001c9049ce08038080172304ef50805a080f1b7000e4480063cc8b000040801d8900a7e8808c080d0330001308156,
  0x85dedd000034805e115c9801dc081e4a300112080600819f750000a08252089df40030bef4a40034080078d0052a480300800a8b3e8074801e7c7e98003001cae800b408026b3008070813a7e0a9401260800409061450800408006d9008718808c0a61b00250062c10001204db44001204fb78005a080029300ff3c800802ec6c00162b117800325d319400040804bb500c69c806c052c2c00326bbc700372080022301123481c6080042d10200080140804a23000638807c08002d70367208084a49268004e769c44000817cf1400ca33f1c80032cc614c00a8080eb63001d2480720802d1f01cd0080a6080013301613481220892100066cff22c001e08016ed020c08800a0494dc007408000e501298c800a050b08000201a414000a080048b077c40802a15396c018e08229c100041080162b91f40030,
  0x80ae670007288024080413501bd4080040ee2d8005a19cb6c002a08654e500003080c218f49c000c073f640016080045d03b7d8806608016ed015b7c800e0800241031000807e0803029001bac804c0800a3d22815c8050032a8c00720800773002138802202007c04da08003471d01f0804a0b82b7d000004806437ca34003008006a344289c80b6c0c3e8005e209934010e08001390450f0821208027b30009348028084aee10000fc806808005518fb90480063f3fa000540a9558003c08026f5000680807e0801b4110da648024080055700c73480100aec5400020a7858003408079cd0090908042080017502d74480120501d8005c0800ab50027b0808408058ff00443880d808011fb04a4588186d403ec02343221b40016a94ad800061359fc00360b5080009001ab20003c080d74d0084788018033d08006601f43400500b8bf69000004803c,
  0x800161547fb4800608002a5bbf4688016080006704971c801ec65f1000207eca10000a384684004a09db3eb0000088010800178001474666000c408021d7001e7880320801241003afc818a78f36001d60f9a7c001c08000c501ca6480fc182b74028e7896d800782ee1f8011408037f30003f08026019f04001208cd2000220803b11000a4480080800f95003c4480b20800fb30083b8802c15fcd0005a08010250c25ac801e08031a9008c208012047254000602abb0002883232000b60801115304c4c802208003770041d080b0080003d08002b32e987100121c10b4001e036bb000520dc7940078080038f0d08cc80aa5b50b800a001aa180008080999500018880960c76f400ca080042d16de38808a080003b50afcc810a01d2d0002e6a59b40500365894006c124d5c006a0802f050015a880361729bc004a,
  0x80727f0002c8825e1e7c4c000ac0b778001e0bed3400720bb03800780800edb436ba8800e08001330800251025215003c080ac9d0001dc8010049e9c00c20806c9701b2e08034086e419000078805a0800329005334802c18583c0022c23028003c253cb0003608002d70800779005d3d003e0741880088080118322918880540800059045cf08036080159701551c800e15c8d800ca08004d5016d948030080035b00c21c83a20801877000990800c08005ab4789f88068021d28004c035b5000140261c80054082d58900010080360806863007d84800c080260f02593c802801e1d4008ccce81c003a08065ad0002a080380800fb503fcb080700acad0023c080074503b2e8830a083bb6d00003c805c914914001c51a3ec005a5d20a00014080057700642880280801073009fd8803c76f890001e080bd9d001af480c2085c9b700007080540801d0902628880180a53ff7000008802a,
  0x803df301026c803208004490fb1688006080cce500185c80b811e5240072080078b136878801e0801697000c848020080481d0139c4801c751e2400141216f4004c0808a5f009a14827c080099b002e8c80865ce390002a081b395000c1c802a90fed8009c08020a1000890805e080b5af004d3482c60806d0f0068f8803c098ff0008a628e14005809f275d00000c807a1bbb880036081360700014c804e08013870382d08042082665900009480360800f430016c0806c12c84800cc0b1af0008808000290800101071341002c0946a800600805617000578801c08001c96ac770800e0802737020a7c801008034af01e6b4800c080175d000b7c800c795ad4001a481730003c0800049977df880100800c5b00a518808a0811e9300044480960391c8003008003771d2ba8800c080010702a00080386a0610000608026ad0190cc8096b50bc80204080011b01649080c608067190028fc800c19e4ac01da,
  0x801241012b3480360800d03054bd0800240f79c014a08002e300a318802e080094d95b9ec828a085f06b0001b8800408003e513974080260ef5f4002a0805fe7000ce0808204299c00da08052ab0008d880340800043089280804a0804609009d7c8208080f763000bdc820c081c07900014c80a297c8800022080534500c834801e08001af0b3d008050080047f04a720802e08001cf0ee5cc802c08071cb01664c8004080041904c47c8098080a22900154c804208c69000722c79f4006a607638003218482c009a08000e508aae08032080019101ea0c82ca080a18d001fa880d20800407267fa4804c1431840006080004308000ef0538e10026080468b000b8c80880802a8b001adc804452e7e4004c0800af30263dc80a201b120001808003a102ca908072080f59900093c8020080283d00d264801c0803d75003c54806601de98003e08034f1001934815c09148b100001480b866aefc027e1cbec80016736aac0018,
  0x806b2700042080a4a23b380028b70498000e0851b45000034801608000ad017580805aa7a2f4000808349a30000a4800a08004a90786d880242332200042080032b0bb6a4804208004b1003048802c084bdcd000100807c080378d02aca8814a04701c03ec0723d4000a080159b008388805c256730001c0e7df800200804393004e88802216d3dc003208000c108001010191310022080161300780c80e4033cfc010e080041b09ce288014b0f36000700fee80001a0e19640246080033da4c2c0805a0396d4009a31fba8004e080004705a9b480020804ed100ef18800408058970007b080020800cf7003f348082d0cde80026080531500aed4817e08027a70010e0811c080038f010f788222080023380cdd4810c231354002c2457a40010079614000c198ffc0044080103d01978480ac0a03d401560800281007d108098080048b0146008010089ee00012,
  0x8013f923b93c80a00800161692cc480140801237008f5c80540807673000314800a0d87b0004402c7e80010174768001e307ddc002c08a19110000bc803a08001b100942081803fa6e00038080fad9001a90804808002f9007d20801e080b1790009d480ee0800af31f8858805c08060ad002510833a0811ef300171c825a1f81780022080277f04046480122f2500006e05e0f4001c1a951400541ac184006c080f60d001404803812df340228021854003c080068302b8f4801e080096b84a0a8802208005814c5d8c8054080150b01cddc806809f28c002a024cb800580801127248c288042080028302487c80180ba18c000833979400700804135000594801e08408d300028880ba5bd3f40050035c9c008e025ff800320801ea113b9c48054b45e54033008d34c001e080019908006b900f28102160b52640046a221a800140954a9300002080a0,
  0x8022e100673080480800cb97facc080820800a93082254800608000350548d0800201c2d4004c0807fcf0011ac80ec08020e7003404803c8cd55400d00802831068a8480260dd24802bc08000e5123360808c0800137092c48840e0800fa101297c807811f3bc002e08002b30c8520800e080258d05abbc807e080303b00065880f408003df003ae0803608008db005d6c802a0802c17001620800608b282f0000b4809e08000c5084fc8800c9e3a40001c7f1bc80024080187f11964080320806c7700086c80040802225000b648042a8f03000900800cbb0034b08018080028d007e00801a08004fd00f7ac804814b07c000c080148d002c6c80120f05000054d17268007c080028103012080980c64d00190080045d094a708338080109100f6a080b2210eac00d2328de8000cc0978000905c56e0005605777c00186db304000a080059f004d10800208020ef00f8fc80f0080004f08001a5059ca5012c,
  0x801ca3070bfc806e18a808001254574c008408001d309bbf4809a0416580050080092b0048c880300801afb0304b8805220442c03f0080016703399c814a0830c490009f08396336a44004e0800fef002478807408000674d10408024080127d008e58806c080188f058360801008004937fa2808074080003b08d478c01c832560004a01bb5400b20807d8d0004388008080039701a58880060800871001eac80040804e37000414801858515c00140800f6701404480520800151199ba88168207c48000e02a9d4000654cc10003c080144500a29880460806bbd0014c4801a0801999031498801234846c002a3aba60010c66eb3805400822ab70010388012b9436c00200805815000e54803008000e507b674804e0a7e780090107698005a2b26ec0034080064d008ea480ce02bb10000ca95a4800280806427000a98801a0a1164001e0c02080054,
  0x80191b00103c802855067400b60800f25075df0816801dd80016c05d0d800440801fe1093160806408009d9007278801a080047f3943948088080d40f0010bc806e0805ae50006388036205e3400040800241080026502451d0044080015d0172dc800c057394001e076df80082038ba4012802b8ac001608000a30421f880de034ca400d8a7b2cc0066b14590002a19983c00148a553c0048039acc02c2081505f0005a0821c0802e2503a72882a6080a207002c7c80200809f8900053c80180bc15c001808039e50023e480600a3514003c02a014004204aec0005208002e300531c800c08018b9000b4c80aa070a9000240801c2b00cf588108069f98004231342c002a3b4b80001063e0a0007295052c00960800137079290802009766e9000010801e154e5c000a0dfa40004a8b64bc001801e3f4001c,
  0x8024b50f873c80020800a6f03eed880340847e1f0000608014127d38000a607cec002608019a301fd48804208018850052dc80d20807f5b003910804c080444b0020888068b6c558004267df5c00ba0800fbb02b250807609d4c40002a6aea000720806485000a9c8054080050b006a6c80600220fc00d602224801a61ff57c000c0800e170018a480280800d2d05a4bc802a080028700e460801a924e74002a080024108002d7022929008e080038b008a24816208007ed1dfb6880a408012230012d0803c0527780028080396b02b39880c008000a7080015d0a06c9011608921a700003480dc0578ac01c8080032b29c5ec800c463df400800801f850578548070052f44000e080bbcf002920806008056750301608030434740005408008536c53d8820e080056504fdf482dc0800b5d00efc480c8023fb4007c0360fc000e0803d91010460802208001bb1d02ec804e08000492f2740802c0800b1b00555880ae,
  0x80548f001f10800a6b9bd4001e0800709005b808066080007f080019132e59d0018080074f0021b4801ebfbed800260803c890026a48082229c08006608000fb01af94805404830c001808005ab00381c803cd149cc001a06f2c8005e08165050007748008c43b14007808011d1002e7c814808026c90545f481fe080016f08001c902a0610092aa8694009608016a9005ef0800408000a7016c68806008004fd00f678805008011271ddf9884c2080179b000d94801208001c1084d008018080011b08006c5013c71002801cc80003206e5540076080094d008eb080c801ada0000c8c5238004c08023830ab270800e080145900133c8010c765b40078080c1bd0004ec801e08018a7037848803204630c0070026724005c0804a570061b4800603bd80017208f6c4003c0800ad9030d2c80ea08024d70026d0804e02403c00d45df36401c01fa30401f208009ad5c26c88012080545300168c82dc,
  0x83a51f0001f88002080016f080064d009a85000a0ca0e001f2080062f002c34804e08015b50041a0804a09debc005a08040f70066e8801e080629f000bbc8022232bd80024087781500003080069cb3dc0120084475b000084800608000490c454880300800e3b3713b880300e56c8001e080028d94122c802a080013903e92880ec080017f025910809c2e73f8020804fff800f80335a800fa2d04bc001a8bab7000540803173001c8880241a2d00005a07f0cc05680e11bc001297f9c8003c6a266000183e691000180801471001380802008027d108fd408012080139316db34802433932c001008007550cc27c801408058970065a4801c089848f0000248020141004003c0802cb7009ac4800a5edaa8002a26e3d400c60804bf1005e388090173058001a08000e908265480460c99780080267958035408103390015e0802211994c0086,
  0x33894001447cac4000a0802da900e4188024080015b0a344080f808f68f5000010806003da5000100228f000680a2d6000100801ab109ae00804a03263c00e86e3e4402dc0800281400dac80a2824820002c09c0aa100000880660800283068bb480c00803c430008e481febd5200004208007ed5f1e0c810e08214cd0002208010080006b09f54080e019b88000cc0a54e8003a08003a1004ca4804e08ae3bf0000188006080fa5b0009e48036080002f080055d092821002008005c90e3260805a08012c1012f348070db5b2c0030bd8bd401200923ac00e05b706c015a02b158005a08000fb08009ad00f63d0072045120007a333d54024c20a244015453fe5c017008012310152d4803608004a3079520805e09ebf2d00000c800203e120005e31c6a40008080d15d0001ac807802413400a2329e6000300806053003dc0801c080035b1265888048,
  0x806ae100094c803014f284019206d4c0014208010b100512480a20805815000558802c08000d3233920807801d9900040080014b03fe708012080b7d1000e4c800808019ed001664806a080059f01c87880080801639000d5880760805047002db4800815aa84015608063c5001db0802a0863c7f00005c817208006fd0044b88134080122b024950838214c934000e083c2630000708030262910003008001cd010eb0807008112210000f0801e164bbc002c2a8e040018080018d5a1b7c80244c69dc004c080267b004524807208005f301d9288018537c780042c2613c001208004e10ab9308062080406d00f974804e08341650000b0811848c4e0000e01e00400d81f9fc4019e01d5e8021a087d02f00003c815e08d83802b208001c9903fbc80580806251001884806e050188000a12837c0048081736f0004ec80300399e4000e080020905a9e88034d84cb00036,
  0x8072cd000564803c080d23500756c802a08241e10001388078080027708c0b8802a08013eb0031448030080011500edcc802403f0b4010490b7ac00100800d8500231c80903674f4003e080044f047ba881303edd0803300813eef00016880500800139017ae880820801db3007a1c813e08468230001c8800e0801a5107c91c802408001150d8a34808e0834efd000438802a08010f100ae54800807ab8400480801c3d002c2c80b42d2c2c021a16c3f800fc096ea000080819f9d0005f0806c0a0e6f70000088006068aac0022047cb800ec0804645003a10805808a660f00006080440a1e2800760e607c00a2b8d2380396080292301223480b42d4cbc006808066970003bc801e08006411a9fa8801e0804253000454804e08031db000af0803408004d500349880140800b15001be0807008004ff227340801204ad84003008000c16b67b480c8080183700ab7c80902e426400060800a99003e80801e,
  0x8001fd080042701a16d000208007db1a8e408028cd4eb000062c7534007e08002bdc8f5f880060801c1900c954803c0802197006edc8014080b00500420480ca0800edb0849788038316dd800a208089810013c480766727c8003214e4bc002e642b88003605d54c00905066dc001e22e60000120806c2b01bf6c80840384fc020008b70ef00005c84980ad50c00700800469042e9480260837e800282b4328007a03c8bc000a02e920002008665b10000e0802e081581d001fa48050080467b000c9480125ddb4000dc087fa050000a88018085781d000048807418000077b4f70802208280e7000204802a0934f29000018803c01f6e0000655e18c00a80805fd501a814801e15f918007e0803d1900360c80a408058a90062548046080147503571880200800355012ea8808a083ccb900011c81bc081b5d7000eb4803a06e898002008006851284e8801602184c0024,
  0x800a85006ba080180803c2900ebb080263d5a7c01da080044f05d730803a080041b0be8cc8008421c2400283eb5fc00ae08021d7001440805408f3880002080003b06ab448070087a449000024813296f7b0003294aaec00100ab42c00060800b8904434082c0080403100cec080b20810b8b00014483b40800ce3006f54804439bc9c00183855c4011408010af05cf3c800653b16800540e4860002e5bcb0c001a01f4f000582e722000360805ea50003cc803208007f709d4508058080002b0619e0800eb9526400a6d9ea6800140c2290004836a70000423c6d84005e05acc0007eb4f084000e0684f8004e080096b0b49ec80e40800b6503017c81740a045bf0000148354080bb4b001ffc83f443248c0032080179b010258806c03fb500046080143b00816c803c1645d400300809c65007a94800840f42c00ac,
  0xa480d40024080e44008008026ef00084480880432b402120815bfb000148802e26ad2c002a05bea8003c080015b4e7e0082d6080475100117c801e7e532804b63d32b4000e8753b0001801cba0002a1a885c002e080524b0022b080085d442000360808d2900019480480814ecf0002848064080123100d29c80620d56280012080511100035c80041dbfd400b00f574400a0080062f003c3c8228b0187c00de080008908000ad01ddc10044035578007e0529b40024037a5c00046bccc4003c05adec0090080025100a5cc8656920a98006008004d50c5a08801c303030008498e06800080765b800280800269018cd88002080047f06f874801e0800175058b888012019f9c00280852540014176edc00cc080751f003b84809408003fd03ab9c805a4d54b80026076bf4000c080013308002cf015be5003a,
  0x1a1d080006080179f228abc802a08001fd00adb8806c08000530c05d0803e0800ed50019c4809408002d708ea1c801891e4140086080118d008090835261a39400507ee96c00640809395007cd4800c0a5fb4002c083fac90000bc807608001cd02ce088348080066524568881640196d000100801fe10063f08072510e4c000208085cd001478801876488800220902ac0078080534700149480020800a1f006d60800c0a1fc800064d34dc002410157c003a080002b05e800808c1f49f801ae03a95c02b20800bdd003d08800c02895000060801bf706e2bc805033ad740018081fe530003c4803c08ab20500001c801e08035e7000e80807e15cf5c007829bd140244061e5401760800293011a2080060807baf00062c801e0801df505ae3880160801a9300525c800c0800da32f58cc801a080084111fc6080120801ee3008f2c80065b4ef0003c080047f370ec8800a,
  0x47ed00028080065b00a74080aa08a685f0000ac802208c09a7000048800c080037308003d70188d100440801e71002798802a080135d0cef54800a08008f902efe080184967d0005a02a80400aa080610901c0a881d2021e1c00bc08023f30006c48006081c06d000a4080545f4e68000a0482f4004a0943700016080534b0003248006080002f60c7c88078dba3f80008083b5af0002188424080006d2e1370810808001e7108c608056080042d025afc801008c763100006c803c0801d5d00093c80440800815001e94801e08004096d9c188006081dc890002cc8046034740005a0801df9002a9c80fea1b5100256080033b0b528480500a0626d000014817a080328d00db70803c10455800049e21d00030080307103057080200457f0022e080149901c0fc81da080a837001ba0804e01b8fc006a044fd00060a440f0004a0804eaf00039480360800175080039702fe1100e40800ef901a6a8803a01e1bc0006,
  0x80092f4a9ad880202170d8004c080011b00d020802a08075e50059f4803c080062300915c807a4b0d60002e08000b308000e94c58c5001e1990380032080014b017e1c800a9c2bb000a208001d31eba248026106e40003a08046a9000324800604b0c0006e08342df00068c80b803f57c001a0810400088080029508004d500cd510158949c0000d8304d5002ca05ba7401d4080353b00091c80c0080191b1779d4809c06cb240028080044500fe4c803608007ed00bb2080c6080048b2fce14800c080015d0bdd148060080601100029480780802b1307fbfc80c0080034701f8548006080013708002c508b14100780801d950011108048081212b0003c0800e33fb2400424025e0003001ec40005a0662e40010080059f118c74803805e8bc009443482c02de0824269000b38801e080011900fe848034084ab6700009c8068081b30d0003dc801008d553500002481da080020b2514f0810a0800e1d00140c8096,
  0x8006a100f30c802c0e492c009a080170f0067088038468148003008009a9010dc8817415ecb0001e0800a6700a8dc806a01b4e0002c03359801980802e0700065880b208069b300b5a4804e36055800a20443f4001470360404c80361240022022f68003634d25c001e2da35000480800905067e60808a080103d006624802a08069a30005b8800e22b25c00700824b1b000a14800213e6b80024081821500043080100829c15000150805423677800024e956c017acc02f0000a0367bc00845b1094006e0801ad70582288016080510d036d2c801402798c00f6080d58b000aa8801e2386fc00601814140024102d04004e08001f708003df01067900820224dc00b008008e93cbf3c81140800a810632a4809601cde004440252680210d1814800ac080d7db001320803201b0a4002e0c11a00054,
  0x1efb18002208003553332ac8062745a200048080291101a870808208045c7000a74813408004cd21517c80e4087c1890000dc80f451d4c40024080050b00864c805c08004250da35c808e08013c30454f880cc08010af001bc0812e119e3c01861295080090207ff8010ea4166400ee0800409009fc0801408000d354fc08808e082e0c100045c804e402960003c08005ad009e88801e93d89c004401ebcc000c0802b6d016acc8076080002b4cad60c00e08013370a54b4800a084ef9100003081220812d0d004124803a080002f080011b06e5f9003e6dc51400241399940084080269f07e85c84360800185219a808018090090015e231ed400be08004b11c0938810a065824000a0800517004fb0804e024714000cd386b400020801d7d00a28880120800fa729188c802a080016f9b45c080100806a4b00a620803208009eb4438e4800a055e78004a0800469558c7c8046083e36f0001f8808a,
  0x17bef40012080215f037528803008018ad034618800408001f3175bc080987ab0d0026804a4c0003c080548f00430881d008011c30f666881a20802abb04fc8c80da023e1001840af0980068080062f020ca880061e1f94001e08011e7049f30805e0808c8f00507c809c08037d5000534807e08000ad4d66a0800e0804897006f5c807220dfe0004e08000e502dc44808a9d22300040173bb0000c080021d080024b018e2900240802ba90011d080360800f310037bc8078081c5c700033c800e080fca70001a880280807735009af884a008065a1002fc882c2080015b2ced4c802c085efa5000164812408032ad001a34801e0803aeb008328801808008ad00ece8808c08005d503fee08066c2b384000a08000f12a0a80800c25be88000c0d779000780b562000420a323c007208005cf006e5880122bcf7400080a2ddc00580803e0903d5fc806e0802d43009ba8802a080045509734c80040800dc9001cbc801a,
  0x19f0800420975fc00182852640042083143b000090801e090685900005480122ce5300062bac4e4004808105bb00121480244606ac001801d48c0012080007f080010f2c6f01003c080050b1e62488040901c98011606074c01503e31dc01d211134800300800e09001e1880121064f4003c040b3c004a080005366de58801e080020b011984800608010a5007e40806403bad8001408008cb03d3108066192244001c08000e31b9fcc833203168800480804bbf006428801608007c90de2dc80240800aed069714801a08015d701baf080dc69fa0800a41a62d001f00801aab0e60d0827ea98a7c004208138cd0006b08028100025f019f80801808000a3080015b3aa5b100d80800047055da080542746980008081876f0007a88018027f98003c01bac000600800bcf596780803c1570e80028140f28001408001f700875080040813129002208809e,
  0x80038b01ef6c801e0803bf50006f08044036788001008006790041b8801acbcdec000a0800b93001f20803008000671ce18080480f94b0001206b064001413d96c000a47aa500084080281f060fa8801e4740cc00420801dc5009858834a858bd401320585d0002e080a27900039c800e408c980004027ff0002a943c140176080017b0df19080ea08021af00287c824608146b7001e1080640807a1500ef28803801dd5800040ec91000124a1bdc001e0800d8d05b410801a0fd5c40034080094d40851c8048080010108003b905ced5000608000c539bbc880140575f001000b979000060802e8500af1480324559c0006616eb9c0070082570f00009c82400286a401d45fe05c00740815d450004e4812659dea800a6080811d012114806c2c7bdc01b8026144008808002950a6494801a15032000d605c7840096,
  0x8006a3005ab080fa7bd50c029a0800ac1002928815c080a10b00e73080d46ddb580010080029518d3c880ea08200e700009c800808000c1ce7e7480a608037f30019f880c808358210000b880060801727014efc80ae0807c49007a20800c02a9b8000a08009592e584c802a20ffa00056033eec002a08001c108002d700b3610012bf37ac00c40802033000f5482100e04b40002080036d0238d0801e0272bc01a4080fe2700193480220fe5c8001408b156b000020801e200d74000a080015d0800305010a71000c0801df9013218803c080045d00f3c0808a08007cd131ff4804a01ac680010080401b000588800e5a2f5c000c08168110026548088080002f796314830e24a32801b612f73c00541a7194016e027f880120c30ef8007c08566e1000090801208039e501b60c81520ce3a80130080215b01df58800c0831ced000450805a100001dbeb47480260cab50000c08001070216b88046,
  0x8007c30a2cb480420395b8000808138230004288012122e9c0018889a5c0018bca08c00720806ff70043a08064a1d46800840801a23003ff0807408c53dd000028810c448650016a0806b2d002134801c08063c100066c80540306fc0080080730300a51480f00800e2f006bbc800a0220380014080acf7002a8080ac08bc04b000018826c025790023a17174c01320493a800220800c3107905c803eb835380010080003d03af98805008015bb104618800a08030fb0023dc80080800463046e1480100800427020a84801889f4e4001808012b3033444800609841410000188018081e8ff000b28811008027b3000c388396080016f022fac804c0800a1f0243848014098584003c080083301013c800433108c00145f94a4003a0800f31014eb0800e46993c000a0800a99061140803803af700034696dc800fc0800fa102ec508044bdf74800100805b1f000288808c,
  0x8020ef06c60880301e1928007c76cad000080800223080033500cce100c608000ef041cbc8144084d04b0001ac809a080c437001668858808c9803000018801808001c1ad7a68800e08bc6c500001c80960a0ced5000010800a0799ec00300802a0104c6bc804411d0ec0022549090003812496000d63d4994009e071908002a265a6c00580256d4002a03a920002a080123710d3f4804407a2fc01de14e7b80098055808001c04bd20001e02081400140800ec3008444801cd04c0400180805e75005de4800208001c18fb7f0804205cef4001c08a7ecf0000548014080100f01618c805408004bd00df94801c0543e4002653e900023e0809743000a448020029434041e02bc680024080006b0800313130a41007e0ad124000c0801b7300084c80742099d4000a0800a970253b0803c0804627048bb8800e080017f13bbd48028080552b00a6d480d8,
  0x8208d900066c80f2080c39d0019e8810008001610911b887f2189a7400f00800aab006a5c801204e9f00008080493700050080180ec990000608458450003ac800c08182b7000194801c096a8c00023f2e300028081432700012080262673ac00360d0c48001e49bb74002484fdb4005208007510252c0815614cab4002c06b83400060802fe7000710801c091708b000018805a40538400140800de500118c800a08086a5004278808c649d5000880805ca7001aa083a418120802aa080078b0543fc80440801e49193ad48064db49bc00140803b7b005014801e08013f9029270803625f82c003a1da630001404e1e8006608093190009ac80f6083e33f0003708040080017500def08030080c3950051f0802458b018001402ae80002408003f5004a0880642b63b000143bcaf800400801f0d000f188002080127d056414808e0381d80050,
  0x800371095a00800208008270daefc8040080159100bb8c803c080013311d87c8072823320005008002a1011c8080460800d69005034807e279d38001e0800b2d00bd54801a221dc80004075d800060661bc0004a3d24ac000c0cc86c001c0481bc00020817f51000758805209dce3300000c8026080035503dec8803a1c1e14002c0dc5a4005808003f111fcc48036324f00005a8e0f2c00bc080016f00a87c830008099410019b480467a3d48005a08002ef011f9480a2081567f0003f08134082df9700057880ae0cc44c0370080f66700032480fe01cab0002e23a2f400180800b5d001d7c8032080006b08002dd07ec41003608175f90001b4801c08001cd2b2b04802c04bf440006ab2c7800180a8c637000008806468a3c0000859b210002e2599bc005404aafc0056192700002808044c9002f70802a08371410003fc802ab226a80096,
  0x8019b1166de88006080127d000e7c80de08016af041cd0800808212ab0001a0800a08032b701062c800e0aa6f0000a081714d000bc4802a080011b080035901e37900260417d4004e0810691001ea0801c01f9f8007a05772400be08012b311f058802a09defc004e080085902fe6885947fa520002402ffe8004a0803463000634802408023ad03ee3480a60800ceb0379b08372d8d0bc005c03a9fc00060800fd10011a8805223e9bc00c614fe38000801bf38001e09b5e4000608003a1045800803608012fd076c04800c086ac0f00008c80520805f5700a338809c08000b3080038f02bce1001a080061744aa1c803a08047ed02b1b8800209ab3400420c71f0001e219e2c000450277c001401b8bc0012080254b10282080d0080065504b3c080868d15d403d810e5440048021a3404ba6dd580004e08005c900264c8006080033701ba68800801bce80064,
  0x80296f0634c88072098430300000c80740800a7500596c81d21f1c8800020e95940024063e9c002e06e8e0008c08175510028b8801208002f500c80c802e08f80b7000018802408005a7356e8080140e8078004208003fd09419c80360829105000238801c0ed9f0008002fb70002208013ff056244803008000a30b2824800c08006230127ec801e0801b9d00e6e880080800c6d26f5a8808825741800180997380030080077312a90880140823dfd0003208046080969d0092f4804a09eb4000180a3bd0004c08b05c9000018802c080a6f70007a080062f76bc010e080001f0801088088080009508000a30700f9001e311d840030097307100000c807e08001c900e25086d40816c4f0000e880a60802309000e1c8020204c5c008408000a303701c8012080002f08002a532ccb10028080a4e1003de0808c19e3f8001605937c000816961c005ac7fc18000a9b4894002608005110121188040,
  0xd8ec78002a04247c01360647b8002c0803ea1001a20800409d7b8001403f47000580f1e00001408017e100165880040804d6b0337b0803c08025f9001548803c1945e000181a64f0003c08364fd000138802a08005db025ecc808c0801ead0592f480461962c0001808001bb15c6f0804408000e508001a30501e9000c021af0001204742c011408005270f48648096136588012408047c300cf308032081cab700017c85340578e401a40800185013e7c8060d39fac007843937c002e578bb0004e186054003ecdcb5800040ce4300006080139d0b89bc801a080055101ba308004080094900ea4880300800199d55358803c08129c7000630801e673c74003ed04168009a08008a50eeadc800c080243d002ea480080ae2240004080035b00eb4480980810e710007248010c2cacc00d2104dc0016a08074b1017224819c394f4403de,
  0x80121f007cec802c13e824001c05a78c003c0aaae4000808f65e100001480ca05e500002a028efc003c080ecc300018c801808001b7008dfc801a01d810000a81729c00a40802813007a0c81da085ec3f00004081f2c667f400d608008bf02b29080860800e2f11bef48078b334c40010ac25ac018009e58c008c08760310000448156062c5000465aec040018080017506053480300a22d0f00000c8012080005308002b302f0d100026a6a7400940800115064794801201ac40005408192bb001278802a0800493b5797c81460800035069c088054080011594c15080b808029830307e080180828f0300009080480800d790932a0802c080038b007678800aacbf54003602f9580012080006151273c800cd0242c0012080002b08f9588032080517900062c80700808e73011cdc805c0df07c02520801ab90fc45880ac4357b003e0087d2610001308016162bac0026,
  0x800bfb1844d4800608138a7000ad8802208002a500d8b4804e0800335010e7880080802173005c18802a2ebe2c001808066b500079c81fe08dab610000588028105f7800120537840030182cac001808b76df00006c80180802ccb03f744803c0812733000eac811c47013400f6c708b800a208a766500006480e80cb0940026080187d0023c8800404596000b0173e00004808023ef003a90801008012b500117080180800d81048ae0806c27af38001e0800035159a14806e4477d0001c08012710193c880187fa478005a0800d8b09a2b4806002cdb400f603d4b803085ac9b801de03a5cc002c08002dd008f2c801e08010510fd658806a08001a5061c4481380800293033fcc815e08dfb800180803659000e9880100803347000618801263048c0074610424009062defc0070,
]

theorem S0 : RSFrame.seg 52065486000000 52065486997262 0x410410000155554114511154515401455510414555555555551554514515551555555555514514514454554514554555514555554515115015554515515555550554554515514555455515515551554554555550554555555515515555455555555555555551555555555555555555555555455555555551555551555515555555555555555555555555515555451455515555555555551555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065485991808 0x0 D0 7591 = true := by decide +kernel

theorem F : RSFrame.finOK 52065486000000 52065487000000 52065486997262 0x410410000155554114511154515401455510414555555555551554514515551555555555514514514454554514554555514555554515115015554515515555550554554515514555455515515551554554555550554555555515515555455555555555555551555555555555555555555555455555555551555551555515555555555555555555555555515555451455515555555555551555555555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065486 * 1000000 ≤ n → n < 52065487 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065486000000 52065485991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065486 <= b) (hhi : b < 52065487) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065486 52065487 RSData.cov b hb hlo hhi
