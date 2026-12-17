-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_59_b52065495
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:15:17.094552+00:00
-- url     : https://prove2.me/submissions/2395b81d-2123-40cd-a38b-9b54679c1323

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065495. Every even n in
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
  0x165258008008002a10092c8802a8d4c9c001c03f1a400140aa1340094080147504fe0c803008003e5003a4480420800827003ac8802602fda400c4d33a64001a01c90000461b4a3400d80800ddb0056048050080357b0008fc80780801a2d03b45c80dc0802267012e1c8518080233500f86c804c080089f03ddc4807a0331c0006a02283c00140c30cfd00000480346d8ef400265ac0b0000408045f70459d88002b355f400100800dbd01be0480127770c000181315b0003e0bcd74002457f90400524770a80024080006708000ef024f61000c08000b50800139311e39000205c54c00ee624af8000c08003d10b2ad08074080009d080017f01f6e90034200580004808f80c9000030802408010690c6be880ae9fe8bc0012080ab890057a880500800083080032b0ab0b9000c30dc10000a16922400260801fbb021610805406ae580108080279b01aa589570,
  0x8001071c1b80801a080004908001e7033dc50052080684d00b7188014044680005818000050800071464311002c08003fd003a1880e208005cf09a1dc802a0844fdd0002a08002080175d000a4c813208001b79936f880d0cd23480038080022d146498821a70d9dc01b808007f7010034805a0a62bd9000010808804ba80002c08005930ebbe88052080b81300258c830608004817752d8800c0800167014820803e1e1f4c0102080a22900bae080820800cc70602ac80860801307010a50802220fcac005c0831315000104801608d6d810000188008081a88003a08008e10b90048002080007f1252a0802a08002e30636d48066902b0000040800df316ba68802c0c74e0000c01d488000a08102bf000bac80d8021b4c00e60802225000fc883720800a81004f1c848490fb0400ae08003ad3f927080080bb12000280835b990000f0805003d6d00004080042d01abc8805602d79400480800923267254803a2a88980018,
  0x8176ad00036c80bc0809cfd009b24801c04c5cc0036052de8006808016090053f88004034650004e0801b590acc7480e608b90ed000028800406a920000e08007c363beac801e636e4800220801f0d00a89c80420801a2f027b40809208001c94ea8dc82a68e4210050a0a92440006080008b080015b0f62f100700802bf9004470801208007e10fc66c801454ab5c005e54ac3800bc08030c701621080700320d0008c045818006c04948000640814f4d0017e8801e086870500003c80020801ca3001ee8801c0804997005dc08054da9b68005408018eb000b70800e06173c0016082515d0000a881a0080025f00c1e8804603555c003c08001cd08002a102673d037403209c026208433630000d88026ab23bc000a08012d10b5db88042080a829001764802a080050b056b808020227ec0002e067824001a6eb3900028027a20003c0819fb1000318801431d8c000a0,
  0x9ab458004c080c1090085808002080288102e16c800482d04c002408a8f4003210000a3045bc8802238a6b40074080032b08004b10062fd00640800f4721b7cc804a056ec0001cd28f28004e02b944003694d7000056083841f0003d4805e080085d050f5880d208000b51111d4813a0827b9500008081b40bcf2802a808002770b41888046034dc4000808003470858ac80125a3a48004806bb7800a6082c9b70008f4803808030fb01dec4812a083816b0001f8802608038650014b481a8048d2c007e2445f0003c160b480008080013908001af085bf9002eaeeacc000e08004a313ced08010080a900006080dc6f000a8c8030c0651c005c04c2ac00660801b25070c4081d8088ab6b000030813403c42800060804e95005f848070080a673000b0482484a0494024008083e9001e148046080159100aaa080300879e1d0000c0800e08054df008e24801c07dc940054,
  0x83058f00004c807c0806cb30023c480260670e80058045d98001808046d3006d08804e37c7c400a8504da4002444a47400060804e35016788800203ef0c006c08195010012ac801cce31540090092efa700000c805a080046900342080da5f31c4001c080025f00ff84803c0e762400c8081857d0017bc80c409dc4400ea080003d260550804a0801b0500755c802808001eb2986a4803c2cfb5c0060080370100414c80060529c8001408000710afc0080220ddb2c016a676d0800de24f2a4002a9d9a78006c022a00001c085fcab000168806c08000bf08002dd0aad3100380800e1d42f28080044f2768002a1b14940084080399b000dec81220a75a190000088382080006748f684801e08095050008e8804e01e234005a080020b080032b014b09008c23d5b001320800fb300b7a4808208001a508001cf048049003005a64800aa02b79c012a01a7c000d4,
  0x1b1bf80024098be8b000010800a09dd94007e01e5a000480ce7300138080121f0019e0828a03bf6c00cc0806ee3000d6c823a080018d040480807008011810afaa081580800ce314a2f080064a32c40016a8b1a80080bd8f0800280800b9b004e488048082301b000138801e0804e790002f48066192cf000180800265046620808c766ef8002a08000ad1d5a9c8004095d54005001a80c017a08016e5021ba88228d7fa38006008045f5000a78801c15beb00042080013744e704801202ba5800fc085999f0001b080d27751c401b883986402a633d130003a0801fe70009248030080312d00129c805008867c001601df10000e02554c00460801dd7004cc88014080050b163760809a095a37b00000c80180878c7f000024800c02c27400300807d9f00054c80122b07a0007a08026dd009a8482580803c010015ec81c8080016f01731481e0,
  0x1227f00014080056501ad588046244044000c080a93900288c804e08000c508002b3024c19006808006530bc7b880160806cf5002cdc801408016f9002c8c800404425c00140609ac00843b950c003a27a0f800020801357001c84800a081267f0003c0806e080f2930015048030080017b0800265009af500400802c93097524805037e4240070946adc0060a505dc002a0b3df00026041cbc000a080122b0105908062080564b00308c8004089d307000054801493e62c001257b45803fa0802ff900951c8024080181d173754807e5ea4c0007a020b04006c08127a9002e0480220817c0300183081c8080bb610009608084080193304150880300800af1006a68800c08012370022e0800208008bd004b1c806a2320f8000e0807d8f00046480460800dab01dd60801e0800e95025ac4800e08a5df10000388048036d580096080055d05c4f4801e02a850000c07edb8001208007db001d74804e,
  0xbc46002060828acb000064800408000bf080065b012c6d00320aa7133000008804c080d5ef002c108062b3eaa400400801a93006ce48042083e75f0000d8800e0440ec013e08039eb00fd7082ce0b41bc00244a544c001a106a080028053c2800e4080283d00b280802c0b834800640366600014080009705703880b203b22c005c08000ef080022d02b32502a608041150214d0818034b2900006080076103c67c800a08013d51567b0803065c730000c080071f0028c8800808003ad0151d8808e08035b700468c8018080099b00324c8024080035514e9d48032080664d0041f0801c080819b000948800e080332500118c80641e8a3c003006e9c4000801ea1c00360a47b67000008803a7ac8bc00022be040003c0c314800160800d2d080f9480e60292100004092496100001880140a876000180862adf0000d0806478a12800f00800a1f744c78806e2a5b5407ae,
  0x802da90100a480020800a931d02a0802472f4a800040b8b90005a0cdc5c00660442b0005a02acfc03500917a3100001c803c0800f4705ad54806c0814863000604800a081bd1b000708806c0844d410004808078119f100096080375d0031148042080025f0ba120804a02f6240004080044f08007db003e0500265d21b80022083a2530001d4804a0871adf0000208154080003d08000430572b9019e08cf7250000248224072074005208034f10010508084bb7148000808004a9038948809c0800059080033b11cc01003c080745d00aaf8802208020330026dc81320801de1004c208014ce003800420814ca70002d480360800c113005f880c408009eb01fd408044ad50a8000c44c9e000225996dc00360807589005d3081a68aeaac0198d4d434019608010c1007fc8803233c7240010083de070000fc801a082ec310005f08004029e6800240818f3b0003c0807821b3d0007a0e120c029e,
  0x1d1b8c002e031c8000080804ac30012d0805808003fb04d940804e02eefc000c0821cd100047480722e78f80024080186700a6e0804408089ef000778807c08008c3032520801e0802b970009fc802419babc00600a096e300000c80062139f001701aef3002aa31455c00c20803ec301c1f8815a080029307112481200807e6100069c82000943f40048056744001e0800d012a665880102868a8006e9facfc004607ecf00018080919d0028e08030080039703f4808036080067900d284803808027c10067ac801e082292d00098880b408006b9139700805408007e1048548803c0594a000603a5f20000c01cb58026a0804f75008c14802824f39c0048b3f19c00260800167013c1880585b07b8001a0de2e4000a086cae5000030803c080050b17c08880860814b8500079c807014517c004a08049450085a883e4044890006c080009d01ead880ca,
  0x51bb10006a1c8d14001808e9e07000024803c098385300000c80200e735c000432e4dc001805b5fc0006033ff000246e37480018081cd800b40800115080012504107100a2ce0694037849773c0510081e7150005ac802c08005d1003af4803408010a501a52c800e080c1e10002c080a0080fd55001980800e0801cb7042ddc800cdb298c00ac03d62c00020813ae30017b080120d1e1c002408657c007c08000957f0af480262416c000040800d8527a608806e0c9b5400966efe7000100802e6f00f87080a20a4161900000c803c0800151010fbc80a80800191080021d03456d009e0800463109628801808111470001588012083e6dd00008c800c084b9c01fe08003f506dca0833608014450191bc806016e20c01fe08e8add00002880b802da08008c453050003c080143b001cb88012080dd5f0001dc80060801b55013958800a08073f300252c80609177e4002c,
  0x110f700008080035900c2608018080223900aa30805a08dbe5d0000748004080a10f002c7c8038080016100f3ec804208000130e1c8080583f4f5003fe0a0415700001480220905c3b00003081620800c5b0272ac807808002d706f8ac8066085296f0000f0800801fd00000c08805d5000028805a08041bd00ace480285bd7cc000e08011d1000f88801e6fd67c005e05d2d0002c080016123dd28801e0b8b040066035330002e0800e876fc174800e511f18000a080105100489c80260daf78016061435801dc2be3a004ec080e68f005488804e13060400600512bc00b807e09c0048081c60f0001a48050c2d79c006402f2ec001e079338000e080550700691c8004024fe400060f44280014214370005e085f5fd000174801a585e00003c08000892e41288054080092551dd2080420632e4009a07db08002004b668000c,
  0x44fb200188080251300aaf0803408083d70002b8805c08002e3007e7080f00c3b500288080a4f30005c0817415f688002e08000a30317f480ea0813bd1000c7881fa067b4c0012374ef0004608063c50023f48018068acc00480aced7b00000c801a2a5170000a080775d0017ac802aa419780014084e853000080804c08011e7001f988072080e22d00015c801a08001c9080082100adf10040080010d08002770362110014425dc8002e0807a6500024c80c201a408017e0360cc001222357800f2080042d08684c802e080003d16b31880f8080128f0028588040303c1801740800427a6107080c801e200003a083d66d000624844a0a96c8000ed1aba4001801a9a40028080014b056994802c1be18c00280dab440048080138b1e70ec803808000f10aaf8c80400e5bfc000e082c90900081880660800599104bcc809a080220300de48800611358c00ae08bf25d0000308120,
  0x80003d0cbf70805a080019100acbc81880a72b401660800a6f32622080080bab90001008002f907b990807e2fe64400440800dc739d6848018081a4790009f4801e08100ab005600806a0801183009a44807236c19800c68930dc02e20801d6902449880780696a8014414ef80014a081b09d00024c802685e9e000180804307004990803c02a02800240fea1001ae080000d08000656e391d001e080388f008ef880264b711401e411856c001208004eb0036608014882ea80018083adb70002188054080178d0049a08072080155f0e2e7c809c06c95c002e077d1800a806e088029c142b200012a7bc34027a0800edb0446e88020080e1b5000b98807c08002b32697f0802a1429a4000272a7a8001c080000d0800469168f01001286a7ec0024080199901d76c805641cf080054080052f0047c0803006b7e000c408038a7017d78802a06e58c0012,
  0x80002b08005170a1fe103e8a8291000780800ef96154e080a2080045501209c80420802c770307f8801e080468b01cfbc800c0800e59001644803c0830c110006cc80082a151c001e08157c3000440800c04a948001c426630000e08000b355aa74801c080055dafd91c801408072cd0006a4804608012cd001338800c6460b0007e08002dd037d1c802c1d956c00c08fe4fc0046079f50003624f0e40002097b8000460d6c2c030208320ad00005082340801fb5002578806c0722f000580800e75002d00803e05fc2c005a0243d000463bd5ac006e0831499000058800a08003cb03e6048020080287507ef74800ad2120000600800599016440801e0db45c007247cee000260bc054003c081a69b00040c802e0802965017d008002bdd90400760a3ad00056086f2c002e080035f0192a880540805527001b608018080005307ee7080729b9124004e,
  0xe0670020408004c702b848801a081eef90000bc801c03e85c00200458b4007e081295b00082080540270b800280800d3f084318804408099cd00052080f6080179b01423c80040805d3d0081cc802408008212ed6f4808469f6cc003c0800a3d00882c803e0801085096f6880780803463013208803a08012df0276b480265bd9c800820801867002a24801892c04c030207f28001b009b085d0000208298080098f00d590802a174774003209afd80046439dc40048080d5df001cbc8044080075500611c8078080019100c364803a08107e7000510815e0800d6900178c8106085fa8f00016880080509c8000404eab0000c080f7910017b8801a0bdf4c009a039bd00014035b180024c3c76000300801b4f000d00814e080004729fd0c800608002bd00ad888006024f3c00cc08000c102eac480180656ac00440275740070080024b7a8524819a0d053802c4,
  0x86636b000140809604919c005808030d105f19c808c080405d03cfa480cc080017f01f64c80600800511487c24800408003a100a0bc805017ef3c001e1adc70001c08001eb02f5088026053414001808003ad02c2848012080062300fed8805e19b96c005408016a902898c8048261a7400360914271000048803c0803d0d005160872e080094f003bcc802a0b4610001c0336d800243c07b000020802abb00d91c801223c54801300484f8001e080393d028c14805c08051c10006948040d4e2e400aa0800c310133a08022b9fb8c000609fb10001408a0a51000088807203b62c004c080013d0800233039edd0068b8bf0400060a76f0005456289800248dc5e000100800b65013500800e1b46040046436a8800560803f910045ac8178080902500dc14803c53181c005c08046270018448012080085f3b436883ae1213f400b2696c4801ec,
  0x6b70ec00961ef4d8000a084f78900012c800c1433940014083268d00085480b4030ca400dc02ebcc009803580c003608015f70011c880660800bb9022d44801e0800869065b30805428aba80004080025700b820802008005270240e0809a02049c00f8082b9390000ac830c08007c302901480de125708001c90a2f00038081be7b00070080c0080121f002f808198080016104e970802a08018fd0a1e64801c08003ad0a1724802a075210000c08000a308000e92ca649003001b19800362dac14001abef61800580866f470000d882e402656000660800b230054748052680cd00024080309500064880422f6a9c00080802fab0018d48034080024b08969480060827fc50001e08018080027710d670802c08004a90602788054080ee0f0004d0802e0c6c5404760800595207628801208002f900edd480605795fc00100803fdd03f624800208016f70011e0801c08270eb0004388014,
  0x80009556823c800808003f1027de4805208036bb005b08800c0486f0002608020630009a48066c5844800100800a61004d58805008006a300fcf880125d5ca4006a0800083369f0080ea92624400ae0805b79013950802a08020a10919a4802c080010d08002f504eddd000c10e3ac00040800d1f033b64807401b8b40066408e30001208001f7911504805a080340100f39880040801aab0157b0809e08a544900001c813816ec64001e0800b510014d880060346ac00ee054c60002c08013f90023a880100801bd70ad92880240807ea70055208104b75e880042700c2401ae08008290038b881441f6830005a054924000e0800065490d2080b409c36bd00000881f61ba74c0390080276d000f54800866a3dc003a080a5c50004f8805602458c002208002e36417a88018080f4ed0003d88012080caed007a1c80260800e6b053a388010080275f006048801808560650001f880020800d8500134c8078,
  0x800fa70e05b0804834f6e0000208ac89500007c803005281c008803606c000c082b82f00029480780800529004e8480a80800e5d6d7b2c805408013af000b94800808007790027c4805a080058f4b75f880162d7b9c0092080040908004bd00963900245b4b10037e28307c00101ddf3c050069eddc002208e7c37000030801408030bf0059a8800402a540006e034874001e08009eb00fe68801230244c00287365cc006c08012370fc414808408015290378fc8050080406100071c8022a1b230005a08043a50009cc801e08030d7000a80802c08198950000e8800a0800053080015b0377dd002a042540001e10f374000e0509f8001002bdb80048383478000c15c060004a23924c001615afe000180572d0001e742e9c003c90dd1c001ac7085800340854ba1000060805005674000947fcd580140080011920f198853e,
  0xaa198005403fb200012082f97500094c80526ac1e8000c0803b810018008024080258d075a0881340802d9d0008f0802404680800227cded40312076260053006c4400010292320000e0874fff0000448088080036d007d1c806608017f30047b8800c0a03b0006004365000241d3598004208000a3058c8c802027ad74011a0951b770000108064032688000e4ed58c000c08005cf0107d48012080164f0012b0801628dd54004e0804b85041d18806808069a3000338809608337e1000074800c0819de1000a4c802808000bf01ae448036399a98004208008dd001d94804a0572c000420808cb1000a8480720802a8b00500887a2bb859400300805beb00279c800c094e8b900000c804e08000590800089048a81004e762b6400381d184400060800dc90010b880360821329000724802e08005150405608044377d08001010000b5025e488006080016718ea0c801e,
  0x80021d00f1b4801808004430040dc807c2217fc00120cb868008abd0594013208639230002108072080013708004ff013f45026408000c108000c7079a7d00cc0821f0d0001448300bd5bbc026a080380b0017e880080802e250035788010081c7390000a88054080214f0007e080200800175066760804e86af64000c09077c002a08065fb016f1880100800fef00d068806e085bd530000ac805a069088001e07bdac00280425dc00960807759001530803c3791b8003c08002e7024480801a05126c004e080474b0283308028080136d001560805c0d5da80018084b71b0003b880660266ec00b80801a870010d48032080003b12e2288012153bfc0030080289f012f5c807629e42800c24af69c000c2a1b5c007208d5c49000038807201f9c40238080295d07de7480125fc6d0008c0803fd3001bc8801006e868008a0803bcb0017f48026081ed190003e880900825a2d000f888018,
  0x800565175c2c819871c094006e080469d000bc0804e08e00f9000014806470e6e400200811b670009d4808402aa54000a08016d300558080240800287267d98801e062e44002008372dd0001fc80420ae59800049e2d10001a4069f4004619c05000500202f0000644c2cc0022197b8000b40de4c800680800277006218800c080037708003b30088110060080002f08002510ecbd1003a247b6c002001985c00363ab67000461fcb3c023048bccc009008006f700cd5483ae08002097d331881d4080011b014ec080887897b0001208012b9322cd480265e7540001c25999800c208010512edd34804c080269f00ae6c803c23826c00200801ee309428c807001c22400209c722c001e01bf88003aca76c4001e579be800300800923c98448804802d67800620800d2d006bbc800c04de34004e08133d30017c08036,
  0x2db08002808ebde1000018800c0800329041a00800e08012bf01f49c8022080eccf00036080b402b93800020801df903361c8004080075505ad7480180800aed001f8c800e37f520002e13cf5c003c0548dc001a08001150216b880240801c810009b08180795250001c0802e97000be880b4080230b000c90801e084595f0000e4809e36279801cc14a96002840800abd003d78828615f48c0048080029300870c80481ae7340008080160f010e448006083de1d0002b081240801093039cd880020809b9300023c806a693330000e0800f95001a248010d45f74001a0801b55000e008018081581d000130804684cc24003208001150800295068a21000c0473380048080020b2e1518801c080021d0294008032088a78b00010480120811d770000e88010699d3800cc08009fd0200408006080124100e4cc809608001bb03421881ca08000f1080028d03017d003a08000a755b180808408df765000018808a081a4b300021c848c,
  0x800c832e8150808028cb100022080285d00582c8002080334100b78880a8638138002a51ef9c003c081095700027480f0080079f00773c82e00800283011bd481b008137b9002754816e080048b00bbb08096080094900570c828a555950000a080f0f70061ec800208000bf10e398802808009e30017e8801e35d39c001458960c00180818a430001648024388fc400180d08d4002408003a9042d24800aa0500000180805215002310806008008ad00771080080801f97001700802a57bf84005a18daa8009a0a1334001a08000890851b0809002785000420807a5700715c803c080a2d7000d3481382a1fb4049c0e39dc00120800425248f888018080035f00c43880800a20685000008803a0802cff017994802a0a191000080411e00064080018500ade882c615f194003a08006df003a3880aa08010bb0880e4800a0800e2700183080e0080204d000a90801c073c080008,
  0x100015d04b294801208001a30814b08042080062fa5fd2c8060055104007814dcb400c8096bcf10000148030080201b0def64801e08176e3000ef080160b36dc000806d87c006608002834d159880a232a7c40172080063d04ce6080060805633002304809647b308007208320390000548002080002f0800043077cc1006c082566700062880a631e0e40024123b7c009c0c894c00180800af36bbf74800e080113900e2f080340800359014c58800208018d7005d4c804c0889e2b0000248050bb642400ac0800427d5a05c803e081d7550000f880a2080006702747c80780801c45032bac80ba0889e3d00005082ee14026c053e545c28001e2993f400740808ab5000314801e0800a9f0049188010d34aa80024080319101419080020800e271711048028b8b32400020802e2d000a88806a08091c003004b00c002408007bb11a63c800eb02ba0009056e60000520802ce30138cc8006,
  0x28bacc000a0800ac1017ca08030080003508001150a3e01002008004bd02c240802a0801c2b00e2b4802e0b3670007e6910140018095de7700000c80560803e0f001b8880280800a1f00f13880780903ae100004880720d21d4012c146ed400de0800011080016f78870100500280a00018549dd000420800a7b0b1e2c805a161098003607d0bc00280800a610437dc80740e2504004e0805dc7003e78800408002930e8a10803c0807c0701735880b671ebbc005a080232f005be882520c0b6df00000482d0080468d00d6fc804807e5a400540353fc001c2340b40030061314003e0800ce5231c88801e080844f002c6c8010108f0c004208c66bb000048801e08001df8fe464802c0800517005aac803623687800160f7adc005429373c003601d058000c08181510016b08008089eab3000040814289d2ac00aa05094800e20802d4d0ba1bc832c0850c4001c,
  0x800097080022d1927bd006662b1a0006657434400024191d0002e080055d037bcc8030095a0c01a6113de800181172380004097a70006e0813987000ee4800408007db0131f480a20800611032fb88170611c3803a2088ab8900002c826a2250b0002818f42000185216d00030580050004e08d3d2300003c8020bd867400c40826a5500017480660805a010027608066030d14015e0ecbb80034050790000e1b454c000c0801525190d5c801607d2500042080c6cb0006848020080c6b9006e3c8028074f7c00140800c5f1ca354800408011d7005844800e0800a85bf609080181b2d4000dc08008f50035b8802a82d22c000602b188002c44f4b000d2080712100040c824c081e00b00016c8244027f54025a3ebcb80012058aa400103c0d44005c232ae400181ca864001c752fac0080,
  0x94a4d9000024801208001b70097988006087c6f10000cc80840800043211bb4801207275000020800e1700be6480780800283098fbc85320c47e800020f513400669ad728001c080450500c270804808017270186c080180800097070e308020081095d00019080460800dfd00c0e4801208023950891608074080bd410052e88022080008b080015d01c6a5002a080004308001673be3e1005a07667400fe09abd00076081e2410009b481e0082c32f0000e4804208147bf0000c080923c8dbc003c0800989236eac801208326b700010080120800af10b7fac806c124d9c001808037490019848052b80d700012c6b604008c0804cf3019abc807e0800f5b00104880cc080a5df0041608448962910001a18a904001e08002d72542a0811403ac7800160203c4001a080035507af9880341d817000144bcf580082527b8c00d408006fb3b278c802a052478001008001c1007ff880140802e01060e00812a,
  0x8088eb0002a480d60800f4706822080fe137264000a080dfd50018f080420800e7d0a63bc8006083866900018080aa407ce40072080143b000cb8804208000a308000e90b4ddd003a0803c1100045080420813f49002e448002080539901b878800a0802777003f8480300800925002064802c3f606400e40674bc010c080164f0010d480321440b8004c0656a0003608081bb013884807408041bf00055c80822197c8007e08000fb080032b00ff3d001e08001cf6d7130818008013190322b0810429064803ee24bea40008061cb400040802f2700053480aa0800577004940805215b124007818c6240032080018d0ff5a880100837553000258800c080055d2d063080980804e37000c20807e080317f01bc4c8174633a0c001601c59001e809a300004e35d98c004e080130700d738800c0800071080016f28e3d1001608000952c9154803069b004009835123c000aa116600012081ace10001a48018,
  0x80810d0004c883ce0802a8b009c94803ad8bf5800260801c8104b344800c05ff140036080195b095fc8802e081265900369c80260802e0d00833080060bf23ad000004800608509350003988154080004fc08af0803c3502c8000208050b70292cc80063576c800040800455008460811a080d3750002ac80087c3b74008eb1a8c0042c08014e30158b8801e08000df03146480300824ba70000b4804408006471490a4826808011a10a515c821c0c9ffc001408015bb00b83c80300548fc000a0526e000140c4cd8006a080048b14a84c81460801d75004d788012080010d1566bc8046080382104ae08803e080100313b224802e0801b2f084990800c04b6d800262fc68c00120643a8005a4cb644007801f624000477d96c00380843e2300005c805a0800fbb002c08802408002a1250430801c080044308004c700475900023c72940042084e72b00005081ce030b0c024a088800001a,
  0x94aa4400820805bf30028088068020ab8003408000471d0f10810802442000e00255a001f8b0a550028608146a1002fac80660743880066080033b188f04807808006a10064d480983e60cc00120803a0301c91880300800d8b0022d8805a08002e71048fc801e08030a901c1388004080022d0069308054070f3800200801a35005ac880280800199080032901c279003e04cdd40028026b5c00a20e57880086080302907a924807e0800d210c02e0814808091002ea2a827c00520225d800083135b80024087374d0001c08028081a7a9000b10807808051e300198080180806647000ed08056080881900f3148006080004908000950ea809004001c9c800380801aa70f156880223a059c000822f69400845194cc015a04e138003208d55400a032bfa401800800cb30053dc81b605a0a8001a08057af00ead4800402f96401520800a4907f1988058,
  0x240fec000432f5ec00200c69dc001e080195106aa60803c0800e3b0016288076080490d00051c802413107c0018023034005c081096300013480e254df08001e060cfc003e0800481004810805808269bd000d20800e08005ab280eac805a080077900611080ee080110502307c801408001bb080037100aad5004e0800655164bd08054b174380046a4b92c000803f9f400b403371c002a08364510001f080280362a00078080010f0738f08006080050b201cb48102080473900a620821e081298300413c8508079c4400560847b1b000038801001df8800c6080001d4c1dfc805a080259706652880140815805000160804008000b35054a0802a0383dc00240800b5d18a7f4807a080008308000ad193f31001c145de8000e2251c40022176bf8003c080064d01254080680956ee900001080285903a000140be3a800280815ba5000198800808001a308001fd008b89000c080368f00c700802a,
  0x8007790151c88044381cb0007804eb6000a208101bf000844805a0802975000b388052755fc4000e518d280010777d68002608012533c950c80280800175068514806205c828003008643c10000e880060c0dab300000480040800d0124c63c802c08067cd0008248012080c8a10013d88046169cd40018081ee3500009c80380840ded00015480640d2ce4022a080392f01f39083b2080fc29001914824817cccc0010276dd400320818215002788801e080321504732480180829af500031c8004ade5b400360800883043908802a0ff54c00e6080d6d900032880220800ab501c74c80fc0801edd02243480260800773022990800c921e18007007090800de3be8b400440805da300086c801005f7fc002c07fcf400dc1d3cdc003c0803e41000d4480323a943800100e623800481bcee80002080690d000cac8016097a88d00001882ac04ee7004a6,
  0x42eec00b437c6dc003404b54c001201d3b8000208008dd172b8c80782c54b400068f5c78002a080a3fd00caf4801208e3fa50000508058080006103294082520800e710039b4800208000bf069ea8804224ab44016808027a700242c801253dbe000660801faf036fec801208e910005205ac6c002608005f317bcc0801e34171c00280802629030054801e2ee76800902fc598018e0828de1000244817408008210dbb5c8060080f04700088c803c08002330084148016080008307b75080aa08081c7006554807c080016102205c80fe33da98000404a160001a4247cc00e80800827012624811053a8b400460801d7d03d41082e208003c70887ac8044080336700226c8022d20420003808003ad019850801019eb70000812dc40002a024f64002e08000e9080065b018e7100c6026c3401ee08018a7002228808208004eb004e6c815c08e952d00003c802a,
  0x81b6a300008c80280d5a5c00200a3c54002e09be80300001880a47129c0003c080042d017f188024463b80002a08099490031c4801206cc8800f43350a000203a4ea0001008000a701c5c08104080059f021598819805c4e800700800d031f29a881da0833391000084838a02616000264c8fd4000a07e7800002080f7910002bc803a819108007408022bd003d60802406b878001e12ab74006c0800175080017b077045007008001c9021e1c80360800cc7055608801408017770121f0800a024f84006e080bc5d000220802453009800d00801a170934c8802a54306c00200809b6f00175480341254b401e608008bd1d5fb0800201c6ac00121c4ff800360800eb9008edc80240830df10004c480120f61f0000c019898014208005d100b9348032162d10004c0816705001908813202e7c400300805aa90111b484e012555c005c,
  0x807a23000cc0802a3bc01c005408017950069cc805a050d90007e080064d01cb54801408049e1029864800a0429180006163e240044043c54000a080010f037b30801a0f241c000408001990ceab48018925aac000c01de74001808001d30dcf5c8038b2940c0024080388f0099ac801807669400940818283000114801e082cd130001b0806c0801241042b588036033204003c0811be7002b8c8050188b7c00960806ae10023988022080008b239b74801a5f7b90001208006231a1a4c803a45e1d80090084a5210003d8807e07a274004a08008e10aed2880b4080300d002f00809c0818ee9001298800408006850bebc083a808008a501f3b0830647112c00ea8e68f00186080169f0197dc800e0802443001228803408000c10800623012901002c0803379004bf8803c0800139048d3080180800101080022311a2010060080018d009340802406fb780018082f315000658800a08053870004bc8020,
  0x80be150035b080580804a8100636080900800175c0228080d85e87b0001203141c00507615840036024920000a3195b4000c091865b000024800e08000bf080022d0277a900480800425080458800408001dfbe6ec082ca080122b00275480c0082bca9000294803210000b314dcc8800c083b4b90001d0814202370c012c0804d95000d8c8032027430001205033c001026de7c003208130990001d88072228e5c003408004b107b63c80a4080045d0133fc803c03f0dc00220800511247e7880120fa794002646c0880028024df8001a0804bb30002ec809452a3f40024814074021e4ffee801a4080c307000410806608006a10756bc85dca16fec004808006df08936c80cc4db15400061019d8000a042e040030080064103288c80780802cef04686c801e08e3221000048800c0800241a012e08006080014b030d2c800808000e5b0e15c800c08000530d447c8016,
  0x81603d000668800c081e20f000bf0800c0fd298008a0800b6f00dd9c801e080003b080017b057ad900c4081546f0002a080dec4881c005a038c7000320198d40126a6ac00003608dc4c04aa0f5540001c0804193007ff8806808009c701338880dc0ebf800074080721900791880be1f8ccc0002080033b03ab28804809f2380064085bff70000c080240800419036588809608792400183c27840030080ec51000dec803c2532540002559040001808e6f000b44359f800100b0e68008a46f4dc00f20800223326fb0857665ed4401680806d39001afc80060af9a8001e1c6edc001608023510122a0801e0800517019f148026249038001e03278c001608092ab0112b0800c0aad78000c04d4c000320404ec001c784b9c00560839e51000548801e08002cf0074b48028294954000c01e2940002,
  0x464f800460803263003c6c80140804efb013364805a0800a3107ad20801e067acc00163b2c380038080152b0042b882640801d7b0bc18080d204e2cc00fc7c57e4006408011a70bfd3c8006080008301d0108062242c540034080020bb17d1c80360812b87001d588012081fb91000204809c080094d03270c800c08410fb00003c802a08001f3cfdbf0c012080006112717c81260e5440015e68aa7c0030936574004c0819b7d00035480781d1dbc000c20574c002a08004e10c49b0803002a0300020025e500094080038b9fffd8819a080929900062c803608000c108001cd0abd1903a008065a10187f8801a081d56300025c801e05e438004c0804fa500c480803008004d50161a0801408078250014f88088080017f08002cf00b3b900cc082d0a900015080960e0c1c0038080149900142480640809c9d00144c804808000830800551036a7500126162a800f0581508003c0800b6509f1e0805401b2b80008,
  0x8020b905d270806c0801931000bb8803c080675b00168080cc1780980014088b615000040806a087f0e700003c801e08000ad03b9708012080069d94feb4804a0803f5900f998803a080628d000564802c0804c7f00cb3c80280801ab1011de4800e203840002e08003e5024564800618df08004e020eec008402529c001e080006d08001df24cc790018058cf8004e0804ac30019a4807808011a50041948002a22be800040800593027cf080b60a2e2c01366919c800e008002bd017678805a08003f508004cf0045f504960802e9d01b9788014080554f000ad0802e2b0524000608007ed0062e88002081ea630008a480a008003a91d9c34802a08002690282f0809e09b05c00100800e87055e3c8006169908006c080006508001e729ca310098023c60005a6f2a8c00ee0802da10666f080a85aa8c0021e0804ad503f7fc8012065860002201ab14002c2723b4007c0545ac003e080116900503080e4,
  0x151ae800062fe92c0020090de40058080637d023754801a0807c310048b8800608b64a3000014802a08013ff002248803483a6600036080008301ee1c803e08019ab07316880364d5d2400120800b3f1d2cb88046263fdc01040801d890656cc84ec080036d00a4d482263721b00042305154012608026830769e0801e09da7c00320805dc1011b4080820803b590023c4807e080305b000540805a6b391c00240815be100044480381653640012081e0e9000110808405a898001e09a66400120605480010ae979800500808ac1000ab880280802a89006528803c084e03b0000c0802c08001df48add8802a20fc740030080bd1d000ae4802e0800c0b0b8878809602388c005a2e08a8004a080752500028c86420413200174080686b00f1a880421d9d94005408c376f000034803a08006a3057af8801eb2785c003e31a3e0000c30b4c8001c,
  0x8006fb0ccce48020080130d02132c802225437000780560a001520802ac500385c86d6099210001adaa86c0046362910004204736400181c38e4001a0200180030086435d000158804cd1a6300038080164f004540807c0804cfd01e9488066043fbc00c02b197c0006080006d080035f05fdf1001a08120f500269c801e080320900e800806008da40008e02bcec0008082a7ff000424806408005e700aa6480bc01b5cc001e084cf800220831bf100051c801208000bf13e1b0802cb632b8004c08265b5000b4080200801051000e00801c0237a800480801e010436f8800c08000490a8d20801e0942e400e029704c004208012b9167d2080b406518800c608046330184dc84e4affa04037ea9b7380018080094d004368801a0e0f3c00060805077030488802e08009770221dc8014233174004e0801e8f0012688004092d30003c,
  0x8007cf00ec1480fc2cd35c034c076ac4016809585cd00000c80b408021c709f15c803e0afc580016080fda900048c800c0801f51007a34808a080010d034410804409501d90000288036670fe4001c0e940c000808000ef060824804e2fc438002a0800445010bbc8072080035f00b1a0809c10fb0801d8091a3bf000018808c051e60003008011d74bc800800a080ff4d0001a4800c071a6c0002080007f08000e33cc431001004b690003c080640300025881344fc5d003a222aee400601e9a8400240800097082924805401ff64004e1694c0006a01ac04005c0801a8907e914807c01f8cc0024058ee400680804c15003f94801008003fd00e754806e0882ce70000288016124734003c080064d01008c8078080156505022c802a7e1ec0000608001eb080081500af1500e4085e4b30000548020afe2cc00340801bd1030bf4800608002ab06c768805a08003590078248078,
  0x3b335800f8030938000607b02c000a08007d3414078805c055cd000e808002090903c0808403cee80024474e1000180800251012b40802c04ac3800240804c07015a6080062bb04c0028080152505c97c8170080001f08001075e77bd00160891b5f00007880d286f484002c08005fb0032a4803a2317f805060969fa300001c82020800199009708803208003f51153cc80e8088043100009c80542b3044007e0800e6b01a8e0801a0806ef3004dbc805408060530003448030080254b01aa64802808111a300039c800208046f90138108004100878000e08003c701afe4802e02aed0002c08000b5077798801e08011690eb7a4800a080428901a44880320808baf009544801c29fb44007808034190026348036080006d080007172df5100800281f0002aaf954400ae080011b27a780806a263dfc005a1c6ed800da01d6d4011e95728800920201c400640500940008,
  0x6a8ff000380806a8d00cbc08112080004f041f1c8008365ef40010c0140400323f36b800100803a270008b880d27d3b5c005ac1b750006e08004d5b8945c815c02e42400d20836d800a8080009517e558866c0e00f0004208587450002e480a84e03ec000488a6ac004e074478002c08001070112a0803a080136d003a8c802408006f701dfdc80381083d40030030b6c000a18cb40010e03042c01040455cc001008018d900b76c802a080983b00c828800c08016d301c0b08030080116f1a1d50802c0800a93001cb8801208014d50489dc802e1000049bdcac8800203712c003a080016708001b100daa100247362a800240815af10000f0805408008590cc97880f6080919d000b7c80e62b29b0024608008e931b96482dc0277b4000a312a380030085506d00019880662dcf9c005a080158300af08808603fd84003c0801871009eec802e,
  0x80183b002b308028080d1950011a0801208022e105d3b4809802c944004608000a3213d80800e941e9c000c0a0d0830000148028080024b00747c80020801acf004a48800c08276610000e080a608c890300003c80080f112c00f66f96580042249b54001605254801281e8a0800c42debb0006e080f88d000c04807e0240b800460b32a40192080a075000c788020081cf3d0016d880b808004190057d8803e18f3bc01e40b45f4036c0e282400140936a1b0000148084080526d003d1c801e08002952c90b080060801a1704aad48034423aec001e04f5600008080066504a7b0801008016c3105ed080501f8910001c0800f17416c58833208e5435000014800a01f0e000200804fdb002020801c08007bb01a478807802aaf8003c0800593b043c0800e065a14000a051c3000080800095199a00801c080166f04b70880aa0800329035c1480041625dc001e,
  0x2032801088d1638002c0801f8507fea080480802b4b0041f0800408007f7045f1880a4022c00000c080124700bf68804810785800280800067aea068809e08004a3074194801c0800175080050b00a83d00920802d3b00f2b0801008016e1001b30801408000a30800101033dd9001c507bd0004808003ad35cfa0821c212f2800eadbdac4000802b544004e083421300020880160813e0d0028ec800846a03c00ca15c018006013fc380078034ab8012c08003d7a94f1080500848709000070801e0804bdf03b534800a01b7e000aa080015b28e9dc801e080e98f0005308042183f8c0006080009d03674080540801e9501886880d80ef8a800cc080026b00d9f0806a0362f4000201a438030c0935d7f000020801291e3bc0052080ce8f000a68810a024bfc00100876dd5000054804a080098f0760d080a001c1d00042080004925df94804e081ad5900015080020804c0d000554801e,
  0x283fc80036bc6db40038aecd54000c129a1c001e264968003611cb0c00040822b2b0000fc800c4ca004001e062070002a080024101d2448080499904000408074b700671480180808d710084b4801a7423300018023b000004081d2970000a88012080236b00639c801e08009710025f8803662676c0078080179501e87c81340806aa3009f0481f002f70c00360810c810006a882be03252c004e36387002fa0802e1f01530c808a4b4de8008008a0be3000028800a76947c002c0801a6906d16c805408029d5000704805208005fb01c4d080360804e1701385480080668cc000c081f5110000a4801808001f3023e548028ad69f40020883c7c001e08000b508004250489e1001678980400440800955002b8480900a6cdc00060829c2d0001408040080448f03e040801431a07803d252e4240160080058f635994805023a4b400a6,
  0x802c81023210800410000291c39f880123cd5fc004408009e300b62c80100832c3b00006c800608466f30000f0806817846000360800e8f001cc480460801b59109a88800c08002f55ba13080720800067031674803c17d4ec001808002ef012edc83a803a4f403d208061870017108012080036d8e2d44804a0e61e8000602632c000a080021d96caf880500802c5700723880180536f800cc080283f0cae70819c080083f005028806208003cb005c14800c08021c702a09480900802d1d014d44801c59c58c006004386c001e577fc8005008025f900f9c880240202c000220926481000024805a0800b3f002298801a1ff604001c021684001409d1a400340207e4001a019e88004608004cf0428c4811a0801369004338830e38adcc03e803f9b400446b58d4005a08003ad005e30818c08006a104722880546a2590003408031f70022f880740800071079ae0801c,
  0x19e544000a080aa57000498806e082515d0005d48058072ccc008c0abe14001e0800bdd0de4b880c68cfb34003c08038dd01fe5c8066080dd390001188250a09068008a08034a50040748020764324004219acf0000c2bc118002808002a1094f98801eb8f2cc003e05669000ac08003294242d8804a0800b230046c4805208007cd0bb260800c0b6838003208114dd0000d4803a14dcf0000e080198105983c801c080119b00471c806e035800008e01b714000608043e1004308803c04b960000835501000ca080060d25d8d48012d34058007e080061100444c806008000532475fc808a08011150052388278b759a802a60801b370059e4826406ea140124082fd400ce08006830149e080460801f0f01a454800c0882b1700003c800e08033a300092080120588dc004815964400460853f690000608026c82b64001c08005090098948026,
  0x29603000760837e05000114800c080159b01361480203667ac000c080356f009644818aafea20002c701018005a02534c010001a01c00020807af9004ab0805a8b219400cc08050fb000c6481481d832c019a0800107266cc0833608003fb29800c800608057010048f8803477622000126a020c0018028854001e0801a05001110807e08000e508001370e4f85006825660c00240802ec3002d64807608287f5000b70802a08042e30012fc809e08007d319454080041c2b88007ea178dc0014080022d00ebe480b40802f570039d4828c08b39a500003c802c0800ed10018d4804236d918008208003a1077754802a080022d01e060803c041ad8008a081c393000654818808001b1080024b03d19d02860800061080056505da09007208007130022bc81020800209052530803608c478f00009c80740800c8329b27480340800bb931ea8c8020080134502a2bc80600803ae5007e2c80280801475009ccc8032080006d672820802a,
  0x828c0700032886cc58af0000d208044f9002654806ad11d98005061b0e800220800059080050b09498d001208023c504e7808066022b24002421e2ec002a0800f47002838801a08ab1570000348036080b17f004ef880960800c2f006d6c801c7c2f54000806805400dc0841bc90000fc808406309c003208007bb254ea080180803d210574308022080280d06021c80c85d238c0268080040703c3cc804a021b780040080383300e59880060800a97004d4c800601a3a0001808000b3080013903099100320807d63001fdc802e08055b70029d0801e43a004012c8b16ac009c080017b10d31c85280896ac000e080102501020880240ad1b000460d34dc000808628a5000074802ad26680001c084348000e1fbcbc0024080e90f00027480061b8e18000409f090005c080041900a3e8802a0802c35003adc8058080052f0032dc80981b188c000c01dd74007e,
  0x801efd0026b48136049c8001b8046e50030c0803f410117c880123014d4006c080563f0028cc80424dc10800040800115080016f022b31006608009890d6074801e0869e8000c082c6ab0000908006045504001e080032900d968805c08030cb00091080764c4e2c000e080017b08001cd071f19001c0801db70278d0808a2b7184004a4703a800420801df9000cc4800a0801ab90027f0800c080ca9d000258802c3609a000120800bf50235f4801037a13c00de4cf0e00134080076d3502e883f412e4900036080141b001c14801a057670004646cc7400321d0380001e0d80a4001617c418000c08000b5080028d0420010072246f9c00d2030c4800f008002a1006ca88032087e49d00007480c41f8d8c00720bd8e80036b2cb3c002a080001d08001eb7695d90114080169f0a46a08026080c7730004dc8036051718000c080015b0800259063ad10024080c8ed001a688018,
  0x60e5c001040a6dc000c0801e07001b5480200846bfd0001dc80420811a5f00041080ac0819bdd000b28806c08006113eb200802c084a131000248803a79221c000208015c1012b30801837210000c4a867c80072080421f003a14821e0973d8018029cd38002808001c90795d8800e082e9b5000364802208000fb01f788804e08000610c914480c808028db007e048064053ebc00a408008db5648cc834603f7e000c80821cd10000b08046a495ec007a0b02d000041c1478000208001fd0100f4801608026f50089288048773a4800ba1f92e4006c08030c7000714826c0802f5100187c80700800b8d0167c48020080326b001e748012080019908003df011c610052025674004e0800a7501c7a0802608402010004548028080007f166e8480483171e4007ac4db4000ca0427bc0132087d6e10000788048accae8002641b324001808099cd000e448042080013d0220d88066,
  0x801807023aa8804808000134dc448805405991001680846e4f00018082589270f0003008034810637b080060802a1d00f7ec801e0856a350000a880180a6d5800267a90540012083e1530001a880040805a85000a8080020801163000d64800402e76400501271ec007c0802c410047dc80841a53d4039cc5de94003c080025902418c800e0d9df80010864168002c081199900103080e4990c280030080166d00dd78804c0800fa3333270810a080809501304c80183065bc0060080300102cd44804e110930000607bdb4001c080a7650077dc8006087d4170000608002082db3500062c802a095bd80034080025f0922e0806008171310001e080aa08009a306acfc83f068c26c00060802da101ce20807c1c33f800fe0472c402880800f1702c95c813017f7e4003004f50c001201bcd8001e211a4c000e08087b3012820804c3a8e28000e,
  0x804bf10011c4800c095f9ef00000c80367050f000747e9a180040172e48003c3a7fd0001e080010701c98c800603e898000819e278002419f4f000060c6694004e0267f800240804a0302fb608016080094f11664c802a1feba0001a0b24fc00d8167e54000a080217d001ae880729338f4002008005d10a9984857029afbc002e10c218006e08020ed00c844807c096f49b00000c800c08005ab2dabb4801808156bf00017480780801a2d01b4148096080142100f9908018186ae0000602e3d4003c0808ddf005a54803c08028bb0084248074064f84004008004b1155b2c810a080cfc5004a48801e082153500054480540803ec3002dec8004080bb5b008f4c801e05cb8000089562d000040803b5900ca98800eb9a134003c08003f1015754800a01974000740800745036208804c18000710b5a40808403ec58000c5bb06000cc,
  0x99e14001c0800cfb00201c8062080469d00d538808e032ab400120203880056080292101c1fc8022080f44b00085880540815bef0010208008080089b0bf1d0805a0511e400304e7dec01120802875007d888032034d8402c810000a709dbcc835a3109b00260389b900022080163d088d7c8036137ac000180801ead0459f080c6080bb0900083480360802f81017358804425663000423875a4002a08023ad000668800a080134507425c806e08009e3010bf880300dd728000a04ec84001e0e17980038080130d000e68802408004e1008a20806408054c500034880020c7804001e0416a8001e080007f81628480786ecc54005ad05748012008006850126388244028410023c01a8b8024002fed800246c9f10001c0800329005b38804208030670089f480060ec598003204ffe401de0d3368002a1dfc4c0030,
  0x8013af0a7904800e0800119080042d036a31006a085a9f700012c806e0ea88000ccd74b18007c551370003808001fd00d7808100080002b080069d056b81027e08070ab000b4481d808173e3001a04802008020ab01b6ec82040800445009d2480600800a930085e4804c08025430168b4800808a4f1700005c800a08943b5000090803608065ad001bb4802a763e9000e60801d35000c1480247478a4001e08005f334a80080765c06dc0048080052707326c802a080058157f1508006080207701fe0c801a080279b03e83081fe08616c30001c4859e081bd5d0001c8803808000e50109e880541ee0e000340800b2d005cb8806c6ba1e00030080000534bc0080362172cc004208000ef016e90805a08008e10258b480025c3308001648adac003c0bc97c00c219b6500010087fead0000908042080065b0111fc80180801ee304026c800e1155400018090a41d000010804e08648ad00008c805e17f8f8005a0809640008,
  0x8170e90013d48018020a84001a08008f500204880100809c670002e8808c8071c00028238bf000080803991005ba0801208022310949e4808a0a6208000401bea0008a01a70c01a40801cc901bd1480c269b0c00076108ad4000808267bb00008c8058082bfc00021dcef0003008153b90001f08024082b69f000808804008026650a834880e6bb7284014e088380038c0800293009088801208000c73d984c805201b8a00044076b08015a08002c5773ff480121248c002baab7804003a1978f8007a08150c100024480280c08dc002c1f3c24001020d4ec0018080025700a92c800e0802c39011110803c080260f004be8800406ce70006e0800e9b422eac80d00802755002274804a04e740000a0804f630014048144080443b0422f48132ac494000560800bcb06cf34801808599050000ac80124f34c00010181920002a,
  0x63c25c000a040fb0003c0afde8003009f9e35000018805408001d30152d0802a0800c1103675c804e0801471093840800c0803f0b009be88060080a3ff00016880080800e2f0958b880820800b2d0fd74c8072a002f001ec038bc8037a01cdec00d6080130702485880384c5c58001e080071f0275a48006150040000a080013761b53480327c878800d20c1f84000407acf4001e08808eb0000608032080035b1ee30c807e0800529075080803a0812175000cfc803c08080f500033c800c08005b30074f48018080004708001d3099415004204f7b8004a7b7e14003a68c1c000121f6c74000e08085f901598080540433b800405f569801160698fc010e080017b0ea3d0800a080baa3000384800208079b1007b28800c05b5a001121325c400b0083bedf0004b4805e08017630154e080180899ca10000308084088cc8067a1500ec00240b1d1c0028,
  0x80048b0dd0ac80781581cc0062276ca000a650973c0282080045d06bfd080360804cfd000984801a08103f90028f0803c080015101f79880400a657800da0cc004004821b83c00f608003cb00a52880e41f688000700800371012660804eacbbac001a08009f5092110800408007bb002bf880fc080015d08006df00cb71000e080015b0e7a64801e0434d8009672c3a40022098c943000018800c0800f59098c10800202712403960431c0004618ecdc002c07d59c037802bbd40024021e9c000ad67cd0002408005d500841880060689ac001808059990014f48006080002908000670d7a01000c0800d1f001fc8802a0807c810003548068080909b00626c804009c0e400020470c0008aa03a6c0016445b00004e02de7c00028228e0006008371990000a080540800329334c48807c08004cd1bfc0080720812271000174808c08019ab0044148120,
  0x8001cf05d0a880540209d0007808001011dbb00808a080394d02376c800e085797f0001f080423d2ee400161e7b60000c0971e8d00001880180808f4500dfc88042405384008c0a3d74000a08016d9001728822a08000970800283038525002e0800f7f00c25880062fff94002607e260000c02d4d800182bdc3800b8411dc8002c0801639036eb080a63e17ec01c419b0f403b425f94c0028080943f00024c80060803c1f00e868803c709b000024046668000c080352d0011a0801a080025100a88c807208121e100024880240800a6f0122c08144955af80046082107100009c80b408008cb006ad48050bce21c02d6080138b06ac188016080c905002bd48008aeaba400660800515002cb080a2042394000606bea00046080510b001884804a0e93000052080832901394480060800f6708a75080480803d37000e4080bc0801b6b000898801c0414f0007e,
  0x800683030d3880260d57ac002a0800989010e9880580800f5b009198826a080004908000df0ee50d01f820c424001417d76400240800a930fa8d480dc083b2c900003c805c08015c5003c34849c080c1e7004dc4800c080a24d003dd4808609cbf41000008800461e0c0001407e9080010036e8800380820b1f0001488018080040f09866880062c45ec002e08050c90150908002080430700068c802a0bcb18001e0801e3d014aa4803a096738002408003731f07a080540c2d4800022ece34003a0800a4904ad00807a1e66140006080f1750028008048080b3770046d080ca5f44ec0006021b1000620800c83001304801608001a3024ae08078022fb000cc5b573800ba6d6cbc002c0f1534006c08005771359448048048b2c03060be2e80552080503f00e434803460a0bc00209e00a4001213ead8000608b74c7000044805a0800653609b088028,
  0x8036e3000418801c0890131000060808c07bfc8002e07aa3c000636a0e0006807b79000cac63c0c02760810d63000870807a02653c0012b63cf800c001ab4802f408014990079f080ae4d15e4007e083907f0000588004048810000c0800c6d1f13b8802c0aad40001008024c5003120803608002092e7a5480369cfd68003c0800a7500f51080020c5ee7f000004811808005fb02e044804208015bb0bdee8804408011150901308010467f7000260801f5101c5dc801e080404500884880a01600c8040415bda00238271bf0007e080075105d98480087c217c000a09fed00030080f1550000f0806e08002594ab924800c5a2a140060083145d0000bc800a8979d8003c093428d000030802a0816a8900297c81880800fd300eb04804e1aad10006c080fc43000428802220049c000c494f04005a1cd59800144241200064,
  0x800355086420807c080f7eb0003d8804e07a304000608004430aea80834a07993c002a794df8001e080178d03536c803a30000035f2c88c06c9660f0011c08011692034f883040805363000b10813e0804541018a8c80620802b6900389080360801b5909e114803c18002c004683256000180801b25001e30802a08002775eacf48068094c840036080fed70009e08006080551b00cf64801008b875f00003c8068080bd0d00845c807608017b900efe8803801f9b8003408001852af4e0810403e69800584ec40801940800641009dc082047d720802b808089510013588088080022d01d268803009aae9f00001880900801da50060d880f008000c5012858818e082dcef00010480343edf6c00060800c610a04b8800e0b6cbc003008092f30009c480280975cc0012080adcb000978801408000df08002f9041ad1009c08070c3001d188076039dbc0006080aa59000300803e0817fb30004c480284e0f84000e,
  0x81a08d0012e480840801bd7000f54806c093652f000024801201f8d8000808090e9004eb880ac25251000803abf500016080006108004a3030e1d005c080040903da8c802a12993800302d1588001e2bc3dc00940817f4b00029480a20834ea7000150803e0910ac006c0804291000f5c803a080bc5d000168806808022f70060288168080560b002ab8806008032170501b8800c0872f4f00017086f00ad63000640c4a58002a900eac0002080064700667080280801b7f001c80802404ea68000ecfac6c0010080206900129c80780255cc0024080042504e32480c6080483d006a08806e6b57b4004602235000020869a5700003480581816d40066080008908000ad05e5910012080011b08001991b828d00b6d75340001c080e48f0033d8801204d2ec000e02697800102104f8000e4c01cc005808001e700d80c8006319170002aa26624002008545ed000124804e,
  0x667f0042008007570800908138158600002a085f4cb0000a480be08136f900057080060803afd023ebc804208001151181a0808a080062b00f0cc80da081c45f0003e8804e086e1c00400231b400120802291074ec88018080846100e568800808159800580801d63100ba8802c08001bb2b5bf08004080015d022d8880420805a67028b6c802478666c004a0810979000418801c090630000c08a7acd000018801e08673f300008480420b6b98004a5bfa6c0042027ec00228147d100052a73e4400306c0edc001208001a3018678800e0800d5500eec4809a080036d038b98800e080364d001c1c805821591c006c152f94000c08010031a2b2480120d90c80098081405d00011882f23d9914030608019cf001a8880383b4d58001c08033a3008eb08026045cf4000c082140f0000ac800a080434f000cd8800c27cb40007208015050312fc80200803d370036c48070,
  0x8002930199c8803e0800df3002e048072080145903fb7880821a822401a008060e901bea4800c07845400940800301044afc805408003350072fc806008001b7080033702b765005a0800be12ba778802a02c034000c0829c7b0002f4801a08006410800665003a49003c08003970047e080643ecbc80008082011d000088802207ca94001e0690180012abcf0c00320800427048580801c0800c83006a38801e0801c8d01fa9480068e770000360819b23000cfc8144080060d0051848480083b8b1000204806c4442640038cdfd440010080044f067f44801408001c101027c8028c8bddc000883d0ac001c0820b3d0000b4800c01d454002008033f102ab44803001f8d400300800097024f0480ee126a50029608008bf0dea1c80820800ab5643d408086080d43b0057d48004094224000e0801cf91c9cf0800a020cac006e0a7060000c080d9eb00033880120285a4001208007b5066bc08048,
  0x8006d30089ac80080216ec008a08004b12a54e8805408bca0002a11080c000608010a3002a80804e0d66ac00a6080004708001b13fba79006edc2b74001085d0f40036036e100012066a5c001a080328d008ba88034080041b00f69080a8c19920009008006653c3f008056769dfc0006665df800040381c0005a080260500dfbc801a0802f11086ac880307b4ec8003c081133900268082fe080644f00069c815e30cb78015408006bb0229e0821e08018711c550c80a00800a7f00d9bc803210cac0002a04cf64001e08004bd03f1908060ce7910004c0839f43000198804e08004d500abb4801e03ca8000020800853064c84808208952f10000d8806c0800ae50def608060020ca00084145b1800020800509005434800c0c08817000004804608000b3080023911c9d10054b3f478008c08713e9000110807e04be84022e08155f50000e883c0080c5db0001a88010,
  0x2942940428080017b08006d300db2d0024080208901106c80788eb91c003c052fe400cc050054020208e077100001880140800e2706a990804c084fb8b00004880aa059b34001c1cd81400140809941000374801e11e858002808000a702e1b880140809a1b0002908028564d800008082c7190009b0803c080621700f3e880480825f33000868802408001fd0dc9a080100d38000014027d780064021ab0004e080011520d78c8060080d96d00086480d2aba5f0029609b1bc500001482260e44f80408080005908004490be7b900b408019990022208002080232f0043dc8018254b7c001e21fad0005e08002bd00c66c801e0801cf30017b8800608001376657b4800e08022bd001690801008008bd0070b0805c080073700ca588004424c50000803a4e0001008000b514f5808050080c2ff0001a08006080a4d1005a94801807e8e4000608102df0004588406080114501bc3c82ba046a380136,
  0x3c7cf800140347c0008e080094d0050ac80420801393000d20800e080035501348c800a08005fb003f30808008002a1b3da9080100800dd54793d080660805b01001dc4805008018d100724c8072dc2b800058981c300066080059f0a30a4800e07b268016802fa88000c02030000160808357001674809c080013d08005b30147cd400e080138b14698080d207dd7c001249c208070c7d5c20009e8a0b8c001c11fe2c000c05f2740024081ad7100009c802a080004708001e7099b8900208ab46800100c8778001a064aec001208006fb00c0408070436da00042080025f0800359019b55004e080014b735cc080f608079d50193bc806c081ec4f0002f4806e08014d5000d60808a08f30df00001480300800cbb0344448016080819b002580802a3fabb4002608006c50119e080668e46540064080135d2152d48020996b2c002408008ad2210b48016080c0bb0006488014019f7000ee,
  0x8004bd002fe8813e080009704688480da0800e35016448807808009d900dad880720980d40052080061102d0308012034f14006c08003a945234c8098080a6ff001e2c80102889fc00240809557005e148026080031d8ec75081966b8e5401dc08020a1000ca4830c24de04017a0809f61001fc080580803199030390814404c6380042082e28b0004ec80180aaea400380800ce311ca4c808e621e88000c0805243034c508032080007f30b3d480101f5c0c0008068f3c00229d048800a80800fb34558f88008607a6800664031d400400b739c002c080021d03139c800408049e501a9c4801e0800bdd008cd0805c282dd8000608004eb4e990480a208b15d700003883cc08026dd0031f0829a084b51b00008c80fa0800551084be8801211184c0042151860001e0863e0b0000fc804208030a905cee08030434880000c080001f0730c8802c080438b03f1f0805808009230476a0803c,
  0x1f11f0005c083c9e30002088078080021d02d3e8809691ffb400183d078c00100800059080006d13e6250144083d7d10003cc806ed936e800060800425072d94800a0827b45000708800e08d1e9900002c801e032c90003a047e5c00200800ffd0173bc8064082097500018c807e04990800300802f5103dde880180803229070578802a159e7c00ba25fbc000b6080bd4f003ecc867c0801c2b0096e48030807d5c0026080014ba60cd0801808002931a2a00801e44e534001c0800a97947dfc803c02772c014a08004e1004380801208001a526ecd480424e10f8000e08067510165d4803c080194914bbdc8022025500004e080015d02d3848050081df1b00058c813e3a26e800a287562c000a0676b00012aa88b4002c3e023c003c080227307b83c802e0800fd32dc06080240802807017da8800618dfbc000e0a075000a0080a30900075080f071b410006c,
  0x82ca370007f0801c080183b00142880482ca19800a2119244006e01b20802040800089034120805a041dac00340804043000a44801208000c7753960803c81b6b800860ae6440028521b140030081a9a7000f84801e0800e4b0043b0805008001910800199062ab100d2080063d075914800a5d3468008c04dd40003a080008b04fac4802008033c107d854802808011a700b85c83020647c8020e0802b970347f4800e04838000340800ae50404288024080c1e1002df08012080010701f97480b4080061f09302480320801633003920803408000890fc468800c08032d1039720805601d0440022081930f000570802406c73800200801999005bb8804808034190791c880640800fbb444690801a080179b000f5c804c08003d1047fac808a24537007400802b4f00f6108016080cf4d0003fc800e4083e800100802239002c88807808013eb0044e8801e08000d306f1bc805c08003a1005f5c8042230a200028,
  0x79583801c05d09d80284028220004c623d48002c0800823077bd0800a0ce3dc00380800e09001d14803c080004908004250769fd003c080032900a4b48096029dd0004634005c003c01f04400364c46a000a804f83000900800cf1002a90801808009c70036c080180384900012081f2bf0000b48026c141e000104879800038080149f000f5081187dc3a000b4080181306d218803207d12c001c507d5c00f208057e50002f8800a794eec002608251a10004e8814408009770b1cd0837221cecc0024080060d00670c801c08018fd001ac4809c08012c100fa5c806c03666c001208024cd09373880d4080c56f000670803a0800b8901278c801833cb34000e0808f8d0026f080280bb140001a1162ac007803aff4005e080063d171a2080ae080100301484480c001b32400e40804a5d000f54805c12fba4032a080016101c1f08030,
  0x801c4f0024f8800408007130037b080840cdcc800ce0fcf94007c141864009c080006b02aa44895a057d380030086f0cb0000488044080c95f0001408012042b2c003413cc5c0002080184d122b70801e080fde5000524800a08002cf26cca080080869f7700019080165e06d4008016090400360b5ad80004354ed0000208000b328265c802a0812e770001288024080e2030002b08052080051581789c81ee08003f1038a10805a19d8ac000a080019101c008800e03788c003c08002e3c23e6c813c08006d30029ac80a807cb5400de8fe830032008002590cf050820408b6aaf0000288004100006709606080080900d0005808001150389a0802679ed04001e4eeed8001e28073c004c081278b003f3c8012080079d0035a0801e01c40400742092f4005e080a8c700bac080d20806fa3007b6c8032039f380034083b839000390804e7d6afc0026,
  0x9e634c00c208001b1d6615080dc0800821010758807806be080006b0d054005408036070039cc80506b878401b008001f7955cdc830c08002230120a4807c08029470080c480242d6a8c005001b9ac014a0806b23000518809402160000269fd5bc00760d5af8002a080045d00e22c803005c49c003e0800a9931dfa88048336c68010008000290800115063319003e08411bb000064801608034bb0065a08062080026b011864800a0224e800b41829a0003609f864002601c80800160802f4502d53480d801a3c4006208008c3004378866c08015370169108084022a680010081cf37000ca8800220942c0006db24b800061cc66c00040801ad500185480540801b2f00861c800808001bb2e1c9c80780807883008a3480227b0258006c080019102cfa0804e57759c002cd948040064080189b00165c80c2236e60000a818f7c00aa,
  0x80597b000b008042087ba370000dc804608003f5044430802a080163d093da4800208007bb0c8a988036080064107e1ac80720ee8f802e211a65c01f2020660004c080149f0012d8801e15da1c00061c6ec000140800617018628801808015050192988004080f499000720800eaef43c00463adf8800244b9bd0012e01bc740214be9854000806fc5c001608000611b2070806608ee6c001a0803d43033e5080400817401000f30804208000df0159b4837e087b503000030800e0802e250773fc803608ab2e7000098804623c28c00a80ab50400fc10704c0200069a0c00121ec29000060d050400180f1594003c18745400160809947000bd08044087f8ad000058801c0339f0000e08010e7093f5c829a2e7840000a08009430043bc807a08003d10ceaf880480800d1f004d388064080002b080015105a7e10018080b387000f90806e9baebc00a0,
  0x80bc77008148801208002e31e3a5c80080d8044008405a604000a080b31d0065b880d2080174104d6ac800e08079a3000ff88114080517100316081420802f7d00f8f480f00299ac00c8160024001608000e3088440801e0f4d4c001e080243d0022c8801e021cfc009cd8efdc0230082110900053c8316080203310bbe88020b750a800849fcc80005a08392e30002d4805818e634001a080040900cdd8800c080052f0bb670801e0800aed02a6ac800a2cbc80001808007d3d54d10806e278554003008016e104147c803004d404003c0750bc01907652dc00840ffcfc018608049e10009a88002083e38900050c800401ab2c002404565400b42f5a7c02ca0801607000a38800e5ddaec0042080a080006cf8c2c000aa0f54800146503300060147a3000961d5ccc000a064b90000e5167b4005a,
  0x28729c002a39d790013e080337303baec80529bf790006608001bb1cc314803605293800181a1a68002a080fc6d000f0c80060800ceb025c38801e0b886c000c080bab50039fc80423d84b0009c03f4c8001a0823b6100071c807064ff44000208035c301364080580f7b90005c5668a8018a670824018208007ed014a40801c080569b006168802a13cd640006084ae3d000078800c0800d2b00d0b0800c046518003611b20c00200829011000a6480ca044988001408027b9031b70801208cc65300001480e40546ec06720800f7f10c04080c001acc000280332700030500df0002a08004ebaf7454802a08002e73a417880240891f3f00006080243c2fe800060800f5900936c805a08007db002238800c06c600001a080029308003b300d485002a080038b00cc88802ad03e9400120221000016083cb930000e480020801d9f001ab0801c,
  0x80179b04047c804a080028101dd8880de08001b100b0548078085e16f00006480160800649174960800c08016b5001d588008916468001c080005906edc0805c0804165000b98800c331a5000b40804d83001058801808316c9000058802e065364009c15ba6c00483e4bdc001408000c504a08480ba036e78002475839000101a8a10004408513df0001e8809608136270001dc811a080018521c2088442080007f3a391481ee414838007239dd3c00880825da7000e34801e0800d3f006c78801e303ec400680d02ec000409fe48700000c805c05702c0024080251901525c801608e0717000018800602b68c00500812b57000b0c80840800d3d01183c80900936ddd000034808208002ab2d30608012059724005a809ec8003c01a7f0001a169b0400040b63940008080959b005794804e080008b060718801806456801a4019f30024ca89f08005a,
  0x80146f0a7cfc80460805999001d58808a083bc8d0000b48086437f7800ea08033fd000ee48054062294002a074d080022303b7c003c080015b08002810174fd00f204c2e80046080768500021c803c1eaadc007808029110b9514817608018a7001d1881c0152568041c80fb9001ae08000950599f4804a08045ad0007608066abcdf4000a062ac0002c079618000608000a70810c48066080059900e770804c08028c1000c18803208121b7000214802a458e40001c080a321004248801e0801ecb00bba4801e081246d001290806e080c3cb00023c804008003d744fc34802a08000df0125a08024591528004828fa5800f8080055701b2d880340305d0002408002ef075e288050026038011808004bd02eb18844408004d531bff0804808000a30800125023401018e0c1994003a0800949005490803202602c000a08003e501b79880503b0c08006a03a7f4001a2a95900022,
  0x8038e30131a880a0080035f080059f007cf9000c08007c9415500803608399490000548092080300d0007d083467938b4024608aa9800b4083bc7b0004b08008080aa35000260807c6ce3e8001e57e5ec0056080281f0101008006255e24002408090530001cc801208012471c5f38801e0862a290000ac8022033a08003008002e3247f9880d40800b294aa4008024080051b047fd88066080135d00530c806c08010f30250cc801608000f16637f8806208010c10575b4800a098bb000140800b2d001d08805e096c41500000c827e0800d3f001f908052d2c96c000c0835bdb00011480260806085001438802808019fd000d08803e0806c55003fa480420802c1705b79881240ed0f005d208088f30003ec802a080161b0092a880104d974800261490fc0064080085f010c44804a08000bf021790800a25f14c006008acbe90000548048041ab4001e0801763035250802c08063ef00260880420808dd9012fac80360807b2b0117588012,
  0x8006bb036bec80221590d8005408002e3080037100975100062e2d8c002c0598c40070080577700b39480ec08021e500bbe4840e0b02b8016c08003050139e080020939bc000a08006850077e8801208032ed0064bc801456428c00be080008b02610080b4080146b029d48814a080106902e2e4800601c1b8005602d11c0082080080503bf5880f60804e91003f84801e080002908001070c8fa10030080060d4494c0801a09a8c40006088180003008003df0b686080780805a130006b0803c080591b0005088060050ee8003c080139301ac8085d01388200016080138101380c807408002a50335cc800a08008db11e15880022c8424000c080040f00393480180800b7b123e8480780801e0107ce4c81140825573000364804608007b5032148803c4a36100030786f30001408002ef8e1e88802e03a95c003c0242f401aa08028d90665a080080669700058080254b0c26a0801e08009ad1046f48026,
  0x8001371013c0803409588e100001880123c440400060801e1702aac880140449000042164fe4007e35cc80001c083f2710001f8800217364400120e99e0003c0800b3f016bf8804801bd78004e08032c900082484b40800593a887248408a10d6c000841621c003408283b50006b480080801fbb12bfb4805a08033a1001a988028080014b73d478800c08058a90148e0804203d98c00300803c1702d89480a202d9d8000e137b4c002408da545000014804e1b4b88008408002ef0072b0800a080001f08001eb75b0350026c839b0000c0834efd0002f8805408013ed0020908024684688008a09f9ec005205343001a46fc7c802d031acb802c008042430060388042083b9fb0001cc80522d6d8000081ab5d000120bae24006608001af062480800c081177d000328811a08009a926c4a4807e34ce9800220803b2300f62480120801d23074850807a,
  0x802861001d0080360b3d4c000c080195b0020e480120a19d310000088090363c980010950b38006e02dc5c00340802ed305f94c80686c2fbc01aa6e4d3003167e3d44002ad6f890005c044348006c1ba420001e080238300ceec804208091850018a08010079140005071b4600022082d4df000504806e18a300001e09091a700002c8052080002b080038f0ca9e100720800097018e1c8026083501d000130801c0807207002d788080084f5550001888004048ab000060800827002ebc80320800c0b023cc0800c0801ca30020a880b20a6f14002a03813001a4080b9830046c8847408023ad0a014081c23bba64002a0269e8007a080151f0d867480181afe54008418c25c000c034a24004e080041b346a4880940800a9f013f20801a6bc53c006c08011d100433c8046380fe800480b24b8006c080467900f66080208055a00030,
  0x8002690126e480560807af50041b080060999a4004601abc8002c080632f005ce0820e07ef6c003008096d30044f4815c01aff4001e080064d007710800e0fe014006c0800d69002a7480126ab7d800ca139a9402280ff0cc024e08025f703af8880b408177110006b0807c0838cad0003d8805c080007102a800803c0803b21004948800a0804393001374801808008690053f4806e0355b8006c0805281004f3081000800f29000f90802407c0f800387ffa08001e08003a9007f6c803091ea7c0022080057700cb28806609ad15b00000c81da08a97804da080038b0059c4816802f364014a080000b4c22a080a4084c0f3000128802408229eb000190801e0b9ce400120800be900c5908022db48fc00080800419080048100f06500700836c2b00066c801e249900001a082de6b0000f4800a0839dc1000048806e0803b8902a0f4801e407aa00042196204001899598400f6,
  0x6f6828005a08000df08000f1017f35003208338ff00019080d208008bf05fa6480345fcba4009807a07400fa080085f0035408068080074b018730801808016ed000c40801e26c41c003cb42894001208005510b72788070098fb80174024de0046808006bb4a7ed0803e16f6dc001e5386b80054080169329aa3080166c63e4002a0fe610024c5caeb8002a06b1240056c0414800360802507000de4803a0800293080083300787901383346c80044080271700eb00801e09ec51d0000148034082b1d50000cc806008004e100c294800e080161300ea808012052ea400183c1b340004082f2ed00006c800603f978002608001c9009224807e2f0c30000c080a34900066880fc08051f5012a40801e052bf400240802cef020ce4805408007b501ca2c80a8080085f00652c83721706e0014808011a51da6f0806c08003590626b8812808009ef0d0fb8801c01c170005a,
  0x8034bb000da4800e03b7e8001290923c004e0802419037378806a080be8b00033c8524422ad400780805f650011e480520805e450072488056073cfc00040299f4005c025fdc007805be4c017a0e046800b4092a037000020800a0801bf70013a4801a08016150027c8801e0801d7d0022cc80820704e8005408000b5080085301ec91001e0cddf4005c08ca919000074806a080009d2235a8801e04e5ac008a086ade10000a8803c0815d37000120805a0801cb500114c802c081132700324480c60801c99000e38823e090ad8f000054806e080316d00eb90803602c80c005a19eaf0018a0802fa5003ec4806008297cd00042c801811facc00440809b77003afc801608000a76ed9d880a2100008b8e86b480cc42eea4012e08000a708001010657210124080074f3db43880600800463020358801408007550044f080c0068bf000360a727c0082080015d0126008198080cf9d00543080240803d33000d6880c0,
  0x809ef9003614808417cb0400300ddf440022080017f4e6b408002080153d0047e4803a08087f7000d08812c080146f015030801a08007270274dc805e08009596bf2808024046ff800480800bcf0047b8800c0802ec103051081640800edb686cd8803415c2a002662876cc00769f34c80116080084115c9bc802208039ef04e6788012080321501debc800651faf80006225e7c001a0278f80118226758019213fc44006208cc4c7000050817a080006504f874807e07aa40005408041ab00143880a0080fb1700037880321efe6c002a08021c70a546080124af6fc003c080a5f700197c8100497904006c093984006637a2200018080253d0e90d0813208008278b28ac81801fc4dc00c0080002f08006a10ac92d002008014e30032d4806412939c0006098296f0000188020085c6c90002a8803637d84c003608011f500de2080841401b80034080060d009ed08006,
  0x806887004eb080e4204dd8019c0805bfd00051082a808047fb005cc0800c03daf8001208021b50019cc801605b8a8000608059db00d7dc802a099ea69000018800c081e9770007e08014082af910001488040102ee8007a08092d50014b4802208005bf00a380806208185ff00019c820e0800283080035f00a7a1003e2db37400160802cef0004f88006040584000208007ed005078800a12b1b400a408001a300c22c80ee080006b7ef6f080f008009fd01e51082040674e800b608186250008fc8162083ce770003b8824c04130000060d1c0c003c08032990004e480340800c6d005ab4803008be1cb000084800608077050016c880240286e0005403f0780036080b81300552c8014112ab4002a0800a6343be30809a02073c022479a72c0030030e6c032e0801f1b001e188054080282100afb0818623f73c007a0800c2f02c4708028ab3420002c08000e902a0b880a008006fd02c208800e,
  0x53e6000881f7c70045608027b3095c34801a08001c93e4d10801e080044300481c80d20804c1b0086b080160800fbb25d55c80060dff080038080288101f89880ba080aa3b00042480303d0ba4001e080c2b30044788004292bf0000608000a31a03948014831cf4001e0802e2d00be608024080016708002590139d901021e893c001c05634c0002019e68007608003970be44c81d4081a0830002dc82fa0802bcd004fb081200807a9b000390802c895498000a051594001a43da1000060801df5008a64806c080045501cb04802a080338300092881de08000710a01dc80b09030ec004849d6bc0048084b757000164801e2ca940000626aa9c006a08004a3396c60804401e718008a0205e4000a08001c1013dd080020802867079444805a8d7538002808069bb01378880c0029a48003c0fbd9000540800f43257388802008000c19f2e7881080800557884ff881d4,
  0x8006df010c5480b40801f670032a4828605e7d003fc080009d85447880600800301008a48800808006c50281788016108dbc000e0800acf19c82080c401a0b800021ba64c001c080e683002bd4800e080025f053000809008024a102a520800c09c8d8008e0804c9300123c8020080032b5e52ec80e202c8f8001e080059300a8fc800e08000a70fafd0809a82fac400de3ec2e000323753340022a252f80006080055d8c0d848026080098f00e6208046080055101413c800208002a504a0b0800c0800a5719a24880120819f85000104800c0800c8902fd5c808a48fa5800280800e6b010ab8802c08002e7070540800602ba840028080028103d5cc80a40800935001ef480100800ae7002454806e2d82a00018099614700001081840f4ff80174080003d27b4008056038d4c0096108ad800360eb0f40006096eb0003c080015d07a698801c0800e27082b00801a20a9ec0036,
  0x27ebe000d2080812f0010748014082eb130001ac802408067bd0037f4808a186d88002a080754d0019fc80120e8a00003c080c71b0084688012072ac40018080624b000404805e05ad3800cc082d96d0002a08048080092b02e6b082d607a544046e080013d8f75b8803025e04800b608003a901df4480300800e9b00389c804e2891000036033adc001e08068d1003c68801c083ddb70000608008735910002808002bd051cc0805c080da0f00213880240800b8d00bb4080060803841004e8c80b40809faf00031c80540829fff000554802408002e32f5ec4803c1897e4001e792c68002408358eb0000a0801c6053280002080e25700071c8036019c7800240811543000190804608021af011e2c80081855ac00280804bdd004fd48036080135d001818802402d390006e0910cc001808462130000a4808208010390b0ac080c0429cc000e41882c800d21993740038,
  0x803a5b003858801a0800679036f7c80180cd7240106082d08f00010880420302dc0020660764000a0198900002029b0c0010080680301997481380801c8d19bf8483961db7d00260098e70007e0b029400d6110628000e08024bb02267c801208006fd089198801c07b6f0007255a2a4003e08ee4dd000010804c080028300acf88102080486b012b34804a3e732000ba089a20b000034803408000a3080017b0614f50014080f5b7000c1c8052086a57f0001c88048b8c2d800385dfe08003404bdb000381cdce000480800c5b16fd50800a9b0eec015e0800239015e0080b80801ee3001d7081fa080ae590005b4802208005ad6c2748800e0800aed061354806a080550d01b6a8812c083083f0001b08260080069d022fd081061a4b3400cc08000ad2244cc8074a0433c0054080099b004b4c802205d70800120800cc7405d44800e0b0273d0000088078026bb80004,
  0x806221000420800e20d22401120803ff100a3e08134024248005a7fe284003a148dd000380800d4f0093e0801c085c4b90000a88044031ba0005842dd7000602d70b0019810ce00029a0807a690018e4802a03b17800b64e1a3c009c733504000608013df005cc880b8101b0800e6893c0c00820807a2300efb8802a080c5a1003d2c80aa080902300082080164ae3bc007443ed3c0010388bcc001810515c00c008013ed36c0cc82845bc814005e886a88003867a0a8000a080015b022f2c801a0800653077380803c080050b005ca8803a080284900087c800e0800fb506b8b881060f377401a0080010f0129bc81f2080f791000368819025d058006e080563300f124804c08003cb2b386c805008ab3e500001c802203e73000200840d290000508058080035521756080d2081c26d0006e480200e12bc003003f95c0022,
  0x17e4a402ca080010700ddc880b818c07800d20802d89006624800c080335f0061bc802c08081c7007b04806408085db002034808a1b7a28003201e74c00ac5380d4006c06252c0282080f2810025508068080016f0f18808034080144501cdb8800e080028301be44800608062dd00ec90806c08554cb000038803caf47a00040080042705b6e0804413ad5800760802db3016bb481140d1cdc000e0502b803ba104084003003d004000a0800b93004380809612c99c003c02001c003208063f501fe2880580801a4d000f1880020803565029e6480520d3260000208008bf80f51c80249c3ac400182841ac00601ebfa400520800097b219408042090d9770000248032080ec2900132880de0802795001edc837e081a20d0007a0807e090fa4d000014800a1b0030004e08017cb001764803808001d303020c805e08156a70000d88074089610f000020808808115390002d08018,
  0x7309c00016080003d08004c7054ead005409bd2400080800a130422e480060e7f700004080007f02db88806008009c7003288809808015051a2e0880700800397761b38809e2a475c00780c69bc016c04202400181bcd7400540b964c001a025478005408a7bb700004080dcc1edf8001208001c108005db01101d006c08000890827dc804a080175d004318804c080062b01326086140804e4f003038801e0811461000de48058019aac00080803d910316dc802a033698001c0800683010ef0812c080082906b6e880320819e6700058c804010002b30210248032a2caf00148080302900b100800c08006bb264018801a24c304008a0800dc71af8a0801809eab0001616b93c00080803d97007ff480460e308800de0817807001524803c080232f00579c806208030fd006dd0802ed212cc005c0800f3123e48480a20821a09000358800a0800425005664800808005d5004894802297d430010a,
  0x53e74033e29f51000280800f7f05ee00806016a1c000020813153003c34803007ebbc007208016ed0622e880222a333c00540801dd70011ac806e01f1f000481f2920000429023800320925c40016080fbc5000168800208005b378db64801c5ed2ec0008081e9c7000364813008f844002a0802e37025458801e080052f1168d48056080090500532080660de674002a77440000be019a1c011c05290c01bab807b805040b019000420800175080033700d41d000e081032b004c7080120804955002a4c806620fec000940803be10356e8806c080434f001a40800c20a048009808001d3083c6880422e2ebc00787d080c003001f034004008021410a62cc8002a553e0004008002654213e080200c63e0003a1ee634002c1c3d3c00780806557000254804e36f3f801ce080481302c02c82280802add04c9cc80ae,
  0x810c03000aa4804e080156b005028805408006df4bfdb08050080489b0018d08196080336700047481221a4e6000ac0808ba3000588826c082a30008a080022d00b5f48040091827700002480ec0812b3b00017c821a081a44f0000908054083f44f0004f8803c8f5470000c0801e0100a3c8806e14a31c0012081c1cf00090880061a1d0c0006057c80001c05c9e8005c0801a93001bb08058081293b001e6080740801a511d43e8802408001e7080028300bd710046c39ad4015c080251300497480d40803a5b0120dc819604f5d8000e076bf4007207f40800360800751001ebc811e0c3b7001464ae61c00be0802a2f000d0880f008001a50578588008437a080042082a94d000314803c3ae8bc0048055eec0096080008971b4c0803a0800bc318ddf48018055df4005c01d5e40046093678700001882a208005ad003f2c802e1f6e78009c080002f071e80803c0dc938019e,
  0x80668b01d590803a5bd67c004408110e30001048022081afe30000908078562aa0005a056b7400600800167069c6c81ca0828ead00005882340804627007a508354090e1801b6081242d00078480341c35b4003008005d50900b4802a080040f0800611003d810024080015b011058800c088b88b000120801ecc33e40026080eb090001b8801808054f7000368801801ce88004256713400280805ca70005ac804a14a1f00036080044541f60c803008021590018ec8040080098509a17c801e080230904d11880ae0801faf046e6c80cc0800ffd2753dc83a808000c508001670745ed0108c2ff3400f208000530c89f080040801efd00f5588192080017f01ac348048024894005049fcf4007609bd4800982a7cd800664414540060035ffc004608379430007808008080088304ca30802a2822740072080201d0009688096cfb1140012063d18003c0807d3b002dd080960948f3100001c8028,
  0x801bef00672081e00831d450005a08008257ad00088080004f70cc808026af6d14046619fd2801d0083419f0001888066080115f00280c8006080017b085cf080cac50acc00a20800b29086bf8803222d2e400060968e3f0000288022dc2c3c001a01bc1000820800409080094d003b4d0008d97fcc0066246df0005805d120002008001eb33f0e080940800f25002d18809c01d400001275690c001e3a806001280574f000060804c01007e44825e080e1890002f88058027018002c08000c50ad680800a022a7c00b0080041b0b63748036112c6001a20804229003bc481b00800bcb00c7d48030081c4fb000564803e9f1760011e08058df01905c80e6486a28000608013d5019a9c808807416c013412d654000c349d74006c081517f0000ac800c2f1aac006c08000e30c527c801001a9f40054081058f00086480cc1b189c0002,
  0x159db0001208925c001a08000650ae00880043312f0005ab56d04006c100006513e53480300804b59018c24801e081a4650000a8803c08538f1000090805408005e7084ca8801408004cd0791c08024230e180028080011b02872880fe62017c001608005110e28008030080106900402086ae08004d509d23c803001d5740054b1b3dc001e080026501b9008042100008312c4ec802c1a4994001213a800003a0800a9f01200c80084f5c94001608001af0186f08098159f20007018bc4000e608037f7001d8c8018080356f00cba4802808002090bd9b4803823f3e400420800053087a00801808005992fe930801803652000520801aad0924b480140f0244000a037140004e0807e7100771c80b6080141b2086b880f0049e080052080023322c1c480120240900026414ddc00fc0811f0b004aec800c03efcc00100809e8100993c80d20808617003db08048,
  0x320844000e08006d3201dd8808408132050040d0808a98a25400460804717000930802a041274001208035ef051678805c09a731100002080e2028b5401e206b2e801ae08079c900093c805c080004905713c8238080170f01f944801e34a62800200a5e53f000008800a047574009e0801d5d001858802e084cbbb00005480fe0806e150076f08060176db0000a08005ad052a34804208830e3000048803206ee64002208004a9016fb0801808006832d5c40803c2f152800120800fa318ef34806608013c30105d88134082107100023081a408001d300cc8880d00800aa9330618800c3f0b10002c0806f170009f8818008010030015e880a6307044002c080a6990014cc804c08001d301985480924ce7a800041255b000088ae56000580817d49000870805a077c0400180800593046f5c80d20e1dc8006e080b3ed000c64801cdb68f400380804ffd0008cc8028080017500e9948042,
  0x814dcd0000c080660810d93000534804e0821b81000198804e1eea240098080602f004afc80dc1431e40008080017f045fec80d60800e75014808800808000490b6518811a08217ed00144483a008004eb01ce9c803042417c009630d0680032036664001c080082700bf948086080004f0c232080342fdd38009c08154930012c0802c03ea88007208318e50000a4807e09c01cb000008809c021a7000340800a1f22d86881980db94801ac17afe0002a1578f40040080146f0068dc802408001fd080023300a35d003c0800071a3acdc806c080491900d614800e08002cf5a7fb881cc04cec000f2869bcc038e080007f0a8540805608f494003c0f1c34008a08038a700d97880e808002abbd7d8880b60814d0b00115c802e080727101aeb0802a08002efc7a75480480b820c00d8033534005408070bb00716480620802fcf08881080760800dcd08169c801e08003fb072978805601da340004,
  0x8012b5001f68801208000bf02f5748018099ab0300000c800608d9c0300004880980800b51070198807207e91c01de0a12f801c82480580002080002936473c8036030cb8001201fa3c000c01b4dc001e08001a51c6250801c0817143000198800608025b101716c8002080236300f57880123a5e54006a08001f702bfb080bc189248005208006ad008acc80260805e270004a88006bd9f04003608016e101bb30809608ba6e500002c8138080018d013f7c827a080006d1b1a4082e86c00f0017a02969400180800fad0194dc8008193d6c001c0800ab50fe9348014080551b0006f4800402115c001a080065b0521208030087150d00004080180803c8901f730800c08004cd028fe880280a3578001a080a4c30003d4804608008bf03ce8880200a751950000088024027f20004808000b50194b081b62bbc440042080526d002920806c080044307f628801c08700cd0000f0801208359630000548036,
  0x80006b049ec0802c86dcf801ba01e99c014a2e1ee0027008000b5080010d684301004a0820e4001608003d1007bc0803208006cd0f5e248016080061f09bc70803e080d50b00019c80300cd61230000048012080560b000410801e08008e1003c6480304c42f400ca08293390007808044085a30b00003880fa082a7ed00009c803c080033d1cf83c802a0233e8012208047390008fc80666caac8006c0219d000120810a4100432480163ae300011c08002950079d880a04524480030080335b000588808cb7e51001980f3160016c08000e548f588808c080856f000a1080040800a213528d88050080b4bf000188800c03ccd000460801d5303cc6c8012047280002c15e63800700807dfb000408800e08006f705a02c800c723bfc00365a6a2800b2080003d080004904e3b50006d26198000c080015d10752080202356600010389ac0006e0808423000ae48502080084100fd2081a4,
  0xc9e84400120807aa1001cb0801a0800f2500af1c802208003fb07fb7880200565280010273468001e080045d194ed4803008032ed001a34801840200c002066d04c0148080f8ff0007d4800208000d3031e38801008016af07e978802c0801d87035f60803a0806b9f000234801214bab80104064b40007808002e305bf9080f0080033500857081ae042cfc008c08029bf00ec54819e0697400030084a575000160802e8c388c000e06c0c8004608594d300005480020801b4f099ad8806c032800001608067450080c4806c46cf7400d21b9eb8007a0812c1f00082c826208018d700ac208090081bb95000480813a0809ab7004db480340adde40038088c340028080224f00731480960800233147be8802609fe74003410d6dc005c291164002e01fa100002080006b02e66c80309d0c6c0016576660002c080d415000188805e0800abd00252c8006,
  0x80019102f40080260800b89007cdc8042080aee3000d3081a8080050b051f6081b8090374b000010804e13d0bc00540c31b4005a0826d530000e8801030e9b800960800029080007105bfa5002c080049d05a47c80100809a250017ac801e08b4e8000e0800e7d00e41c803616a11000b8080103f32c88080b008001c108002c5056e6103e20864b2f0000fc802a034de8000658d2d4000c0802beb06c54c8030d4a60c002c0811e1b000d9c80240801115001aa480180801a7b119254813608008f9001fc881f40800c0b016ea08022052bcc000c0655a4002c0800f4d0b09cc800605faa000168b854c000c080d74d00840c804e088c8eb0000c08014027598000c04fa8000720a3d440096080055d00dc10816008001b10a587080480801faf001620801e08021c700153c80b60800de503bcd880ba08047fb000794818008057470256548010087d1a300003c8084080eacb0001448048080f0bf00185480683514e40484,
  0x8324d70001f8801808005570a11d880b00807c81000788807c08044a5003c3080020800107035584802208023d50033788014080022301624080880800c7712db30815c08043b5000d3880aa21d7cc036c94ae24012008100010009148064080c0d70002c4801a0800833c4777080282c0340002c0802b4b017488806c0800f590014f0803403ce58004e0803b450104dc800c2344a400120800a1f654ff08008b875c0002e08fdb9100005480140805b6700409481da0800581028be880340800c2f024ea08144080010d01ebe880560b41040028944d3c00de082f8310002a08002028d9c00420a8598006408002a5386c108188035600017e01b12c0210080018db2ebf4809e100004f0d32e8801c08008f500d710800608017ff0013bc80681dcbc4007c02316c006e080089f065bc0805a0801c990019ac80060800b2d561e008004080006d19e4c8803c080127d001080801e4492a4006e08005930a78188034,
  0x800061080083f02d761003c080063dbdfb68801c4f515000840f3708004401d92000340800fbb0097f8800c080112701a0a0801e873b34004a01e670002e080004705a4bc8036bf2c38013808122d10001688020080229100eeb8806c080cb590019008004080011504b9a88032080b0ed0022ac80040800cbb00afa4800c08007bb090dbc80120803f79002430801a080876b00cd0c80282d975c006e3ad6b0011e0cf7ec0044080abdd002edc8006080442900296087740800851052358804608002e7219fb4801a09e8a8005a068774000ac0afb0000602cc1c002646d128001c080229d000960800c08001a302c2c8801e28577400440800455005c6c801e042fb80048080b7a9001a38801c302dc000b4a44d6800b60713b400880c701400ec0ab334001058bf9c0014080178d00233c800a0804db3017fe88012080477100938480a40800fb3020f848142,
  0x8000c55c8460810e082058b0007e48018051d3c00285937cc0044245e34002e0800d01003960800e0800269010304801608002ef007ed880420447b4003c053304001e080003d0628e08012083c2590001748096a3c3b0000eaa334401de042a6801c4019df0000a08080db01149c801a084743b000238803c0800b3f03d5108034080094f0056b8804802716800920805827000874801603310800c09839e8003e0827f1100007c8514080080f0c539480c81f343c001c024ccc002a417618009602706c009c0cd3d4000202cd4000940801ce100f9d88002080024136c19c804208003134d4c50801024939000e4080ab01003e28802608016e11a69a480be08090c50001e0802a08b728f000024802608bc400018080038b1395b080100719d0008a02028c003808078e5000c04816223ebb800f008cc18047808011a1002028817c,
  0x8005ad913e60809c08039a1012e288014125a8000480800ac101c570806606c10c00f0080016703830c804896c0a400420800097080035502e311001e080065b0028b48012080a0f1001790807c0800b930054a8815e1ea78c02ec08002511aac0c81d4080072700dd34803e4d42200072080089b006c1c805e080006755f980806004a7c0001e3ec67c0026080179b0eae1880700358c800f602b05c01041e81ec006425fe540098acdb0c003a0800e270ca4b88020039f98001208144e90001f4801803259c0046080bacb0009a8804a0808357004acc801801d1a40046080004f080035510daa9000607f82401c201b1c8000e551cb40006d9e6700004d404d8004e034ddc003232f9d804d20abeac004a0804be901ed90804204915400580800223046f44803e0800d1301b3e0802e080015b2f1f8481701699fc0270080011b014d4c8012,
  0x473b4000a01e58800626aaedc0022165c30005608009434fe23c80401f1c9400120801ec104dfa0810a0a868c029811975402224b0018002467b9f003560806a7b0074d480103f578400d211b6e000189bfc10001e080da7b0037d4800608004fd0e2a88802608019b1003c4c80240812407000134805e08007cd5ba7788020cd99a8006c0208c000240802aeb000a18807208013ff1576dc801c481ee40084080038f00939c80740800cb5008a048036080018d568400803c08051110002c880840806b4100628080126bb66c001e1e3760002810e9f000260800bcf0600f48022095640001e04bb640092080066500262080400807eb9000a20813e025e0c001e0814741000228803808131390022a8803408030850004b0802a0995dc03f00f9f9c006e0803fad0015408022080030515107480320800ce571c40880040809deb007f508018,
  0x7a768400620802eeb070d80804c0802777000978802c958af0015c08c2a80058756a680674080079f0cea4080120808fd500ac34808405fadc003408005d501035c80b605cec00030080217d009d60801642948c0006080013d08001b70f3409002c080a543000a3080220864813000024802a1b8a78001208001f300c99c802c08002c5005cfc8024c45de400a09f690c005c8df52c002808001a50488dc803c08000bf04815c805a034f80000c08009fd07cc0880380805d41004b88804c0800e4b3deba08008812830005a1599dc019c0801e8900702c818ccccaa405e80a383ff00000c801a02f188005a08004ff138a4c80041159d4003e52c0700022085836f0000848006031140001406f26800300800fad26f58880241fbd9000cc08000d314dcb8800a082449900063c801a0b119000e20815fcb00059480389214f4004602f2b00002,
  0x8001150cb15c80c408002092fe284820c089b28d000094808208005d5004638834e0586ec0318087fa65000054803801f774002e0462f0001808000bfccf1e0806008007d30064208062394c4c002e08001254bde00801a021ae4001e1792f0005e08e10400200801d0900134c804e8c75980064080703300b7f0800c08000a701d808800808005d10269d8800a080024b3ccd4480a418575c00160d8d8000081cd0f000060835ac700019c802a08028210048d080780894e001380804a4101655080e4080052f00c69880a2022aa40142080193319566085540802da900162880160800be9094c8c805a0804f6300a668811c080023308003590073610010080004f1368c08014025fa800360c5b1c000a0807295005778800608043f90006cc803e08018d70b23708010081ce610002108078995400005c080337f00de08800408001f7212f4080720803e0502c2ec80540800af301f1dc80da08005c9057800805e,
  0xcb1200004080013300e868803c16716000a208003e508005bf00b61d003c55da8400f002574c000c7a2d0400261003600018083f6fd0000d08094086c58000802dd48001c0819e8b0006c0800e02a11c003c08eda1500002c802415312400720801433005380803a08035ef02edc4807208012b900e028807208007eb868644801430077c005e08002a1069720810e0749c403ae08018b90011b8828408001eb011aa0800c01ad8801200800295008198800a01cfec007e080010f1830488054028dd0000e0803571000ac4802408007d30236bc8010028a34005408053450024248020080cb87001b1c803a080004305e2f080e008010a3009410807e8d73e4000664e988003c20cb3000060803ea1008b4c806c9f8294001808720af0000348064849ccc00840977bd500000c804a04fa48000408000e92e18b0806601aea40024719d3c0068,
  0x80cfa90011b8802a0d128c007204f2f0004ab1f37c002402569c0004080348101d4b480440be03c001c568b8400420806b5f003d9880b00801951000c588034042f6004560800a970238ec845e0800aed31c888800a080aba70004ec8026cbfbe80054085970005a08013bb003a9480123728c80052080d12d001494803008016eb06750c80087c074400100800851013284804a244f10004c081101500022880082d11d800160800cb50de57c800e09698430000208070080033704524080301aa2a0003e080b9cb001144801cd87c740096099780000208001bb04f54c8046080017500cb708012080163308373c803e082190005e080035f6b066480b0085e5d900008c80541941ec0018089cce900002c8040080759701146c80029e2738005a9e5384010204246001980801b2f065ef0842c0808bfd002ee8805427edd0003a080153d1168a4800e,
  0x4a928000608002e3007ac4801e08133690002a080481bd7d0002c0800295026cf8801802e2b8003c09fb30001608005650031ec801e6031c800020807cf70013fc8010080574d00908480562b04d800428b7dec000408004d5016fa4801a0801f4b026548800c0802c0f014a408094299b68023a09c9b401e021a76401ce7f39c800145cef600082082286500018c805a07a898012cc803100048080050b561c0080625a6a9c0066bfe7f000043d58b8011401b9c0003208062ad00dd9c801801bfac007e080006b0251b0801e01a18c0090080937300ab74800c083363100006480a81ad134005e080014b07881081ca0807fb500024480d6790d7001220804aef0391dc81fe0803d79000890805408099290006888004100001d11d3008012080002f080055d0e4a5d0002081b257000728808a023c6c003a080076d01f5308074080394100776880d0,
  0x80f001002294803c08002f5bd62b4803652d680000c424028007c080003b15e430800608023630fc6fc80120800d79603cc080ba080cf7d0002dc80ba045858030e9a3f4c020e080576d000ae080503b6480000c493bf800540803c5b0016c081e02e8e00003a458d9c00ec082641300077c80100800d5500132c800e6890780004081b005000210801e1788840102675cf000080800c5f41f420804c49d958002608061f1002f5c800a0826f8005a47bf5c001212cff00032065464002a0814b80028080029301576880120801c0907998c8002c593e0002a080135d000f7c802821777c00c2080549100ba28802208012af018864870808017f50076748050073fcc00060d47080048165d28001808002bd039538807e0803bff0047a480040800fb503345c800608001c90090d8803c0800239d727108072335d84000e080051b3cfa108004,
  0xbb28b8003e08006650041b48040543ad4003801ee9c00be08000a3080010d0320a1000e0801ba70d3f6480a018213c01ac08003d7014cd48006a1a520004c0237780060084f66f00007880300800a7f19aaa8805482fe00004e039fe40296080039700a058806452a3d0003c3b1d3800080801afb0b83a8805a0812b6900026c814a01c2a001ec0381e80154080071f017d60800608065c5000324801a06e1200018468310000a0ae8c4000c080602f0032dc801e080152523f118800c0800e0911d63080980c1f0000540802f7d009838848a08001f31012ec80200f9ba4003c0b07dc002a152c9800e40800295060dd0802408072d7006358806a16901400320801e950043908004080179b0a21c8802a0810b83000564809e08002e308004ff0102c900a001e4c8011008074b10031d881ea0801b230899f4804e324be800320cd2ac002208040bd0008a0803e,
  0x10f954004c7563e400181fef84000208000df1e7018800a01b2dc00920830d1f0003708066080f0a30012748076080002908000a70c820902c0083f0fb000058807208057050034dc8084074be4003c080001f0ad764801c05b67400c816828c0136080009d0698a081100a960000580801aad0a6e3080a223f1cc003e08010e716cff080fa08018670a3824800c0802813060dd4802408007130f27248036080023b0293d0800802ad400012080ae9b0001f4800408005770120cc8164771424009a0802cff01081881c896ca080096080016f01098c80020808c89004958809613210c00ee9a1730009e081e7790003148006080064119a9f8802408044ad046dc0803408044ab0327d8800223bbac00542ed4c40010080009d080049301dd2501ca0804531005d6882a40801669000f3081140800aed0f565880140802a65019160807828fbb0001e60d9f400900802c090040f480420800a930af1b08004,
  0x57aca400120297480078080d8910016f880500801357014c088192080c6dd00046482ce080adff002b98811008002e304fe88806c08001391044108084110b28001c060270000c0f9f78006c08080e10001e0803008000e308005e702a4810054080056500418880240b25900072080016f4a598c81980801b4f00297c815c2ecb84002008000df06f4dc80b408201bf0002448018080422900272c80a601ed20005c082d2c30009b880060b814df00000480069dccd0003608001393589ac80641a53bc00c0c6cf3c004816023c01320804b1f00604881b22449dc006003a784002a08002570800463012891001c0800449011e0880020803cf1008c3c8030134a94007e0801b7f02cb48800645ce8c0004080329f04be64800e0802d4904b278807208fd4c012a080aa4d001ef080c0c63a5003722b0a7c00ea0806ff70002b8800ead588c002ea5f90000020343640084,
  0x800137011dcc8252badaa001b6126c540008080004f0354ecc006042b1800a0083250300064880320562940042512cf0005206447c00d81205dc00140802cad001e3481bad749c001e20800dd3001ab4801208020290034a880b4082eb410007d080340802983002bf8809c219cf0002065b850004e5e2e8400220833cad00033080260800d550033048040080004308002a108efd500182eacf4000e080dda1000fe8800c081637500080080f40801025001728807a0802e3300922c8324030b0c03beb539e000260858f6900008c801829d6ec001c103cbc0074ab4eac0070080035b4383fc803e03bc48003496e400000816f6d0006634a2e4007c0873d810000248066d990e000c621afec006e0ae2d800a608001b1261e1c8036974040002c0800199080022300ec09000a06ebbc010a080735701b2c080040803923063ca8801e,
  0x16680c00180803a6d00695480021a9b3000640800515004ff8803208003cb07846c80d6085df53000138800c0800035080020b0e9ca100266bb0b40004081b253001fd48042034308003cc4f65000aa01e944007c080138b00414c831219ff20014408001cd07927880622057ec000c0c8fa40070543f0c0026c95cf0022e080044906703481fe080166900aca8800c080024b015460803408004d526f1a880240800dab025350804808020330011a08012080058f0148d48030080020b102894803202e04800660801ca5004e34805e080fff10001b080e004d7d003240222e800b44169c00136040674001e0803383002c288006080116f292c2c804208036bb001f38803c12e4300024080075501f7e8805c0d0bd0002a08208510000bc80360a8c1000042217780080060f680004080031d0c57c0803c04c99800243804000078af09b000c6,
  0x801091285e348012082808d0000f0805c0802dc500c75880c608159970022248028080ba610010a480500802ea503320c800c08052130012a480520445e00072080181304c5fc81100800db7194f2481a85a240c01b2022318011ec6812402a816e434002205047800240800a7f003330807204e0cc000e080b263001b508064080e22b00019880440466400018043e100024080013900d8b8809414e32000360638dc001e0800bfb4949888056080510b03593c809c080538100908c80400275f400320800f4f001eb0800a0807b9b001df4808c08d13c01b003c76c00ea0800cb91d9b9080be0accbc004e0801fe1001728803c4788c00012080001d08000ad09089500264ba3300048080153d000dc0812c0800eb71d9908801659c994001e08146a500108080f608007bb0690fc813a1eed20029a0800be1019b94802e0851fe300003080f60805077007404802c100000b080009d848d450004,
  0x801df50038f0802e080254b03bd6c8036080061f82c938819a080276b00172c803a193260002a0802fc300a56c800e08401210000b083d00804771000570806c0801693020448803c080010f1b7500802610d164001c06ac44001e08033c102d9c080aa4b08e400cc0800419004bac803c08156610020b4834008116db003294801a0b4a78000c08064ab0002508028080000d516540801a4bd81c000c7333cc003a0806ebd00030080201c9e40003408071210079c88008080103f002af88012179b1c000a08001cf080028301dd910038c0b62000240801a230126388034bfedd000ceae1e1400040800b930605c4853c06119c01c03b0f4c003e46cbf800d0052b4801e20824ffd0009dc808a08002ef0b4320800428f3c8001a080cbb3000154800a080511100c990802008059d10003d08082418a7c003e081c48d00025080060f58ac004008027c501bda4804a025270005e,
  0x8273402f608f018000a0800b2305ee24804e089aa8000e2e64e40022080222b01b978801407fcc0000a0eccdc0002040448003c08124690004108030036110000c08020ab0015b88072065654001208037a3018070823a863014004e088b9a30000a0801206941c008808010c93625bc804a35bd48000a01b66c01220803b2d020c8081e60dd7c400a00800b99016a4c8026372e38008a02e8c4002824ed0c0084b96034004e0800557003de080080800cf7001a5081185e422000021155440184ab5db400c2080003b5aa5708064027ac8009608002a50a6524804865ea3400680497cc00360a83b0032808000b3053ac081d08c04a0004209da89300001480667cb650000a0805675003654802a0232c80012080257301b924803208009f500b2a0801e0b27bc00060bddb80024,
  0x80006108000df184c81002a0800251103c2c8044081ab6f0001348006080020b052868804608002f500fe6480925b5ec800a8080022305cf98802e080501b02904c802c0901cc000a08085d500d0b0816e132b7c00c67ceeb8024c08077f300087080b40277680018171b58001208640a9000114803801bab40018020354001e2941e8005a05aee4002a08048a100185084c04ae2f0008c080016f100888801808010253937b88046079d6400362c04f00014642ed8007e080103d00a09c807208c78e300009880960bf52df000004802e0bc46000060800107045bdc80840312fc02d819e074002808004450092f4800e1c7750001008013870e14b0800208016bd001bec80240800be911e0248022080795d000c008066080062b41846480420273300210080015d00d950816e082a1130002dc80ae110118000208027af01c8048012080210d0053508048081956b002260805e,
  0x80035f0183d0828008002930321908054023058003629676c003c82f32c00360800a970275b880441f9ff00054086a77b000038800a0801cb7001f148014081ccdb00031c80280802c570010148038080259f00060480ca0389b8015c080006b022ce08002aef4cc013c080025f080028d0071dd004a091d95f0000108024080009536b6f8802a3eef54008a11e4e004da0804b13004664814804e684007e0314a0001408310cd00006880725b37ec004008000c1033bdc801a045ca00040080007f12dda0802a0844ec70002348006080fe0300294080200852e7f0001008010037260005002ac400138081825d00037080301905100040080122901cd10803edb4eac00040801d63001e8480c0984c84000208167b3000458813601fcec00800800d3f016fe480e408002570b3794820e023ce8032408059170010b080fc08d8880018081352f0000d8803206914c0022,
  0x15e1a800f80803a79023e88853a0800ae5001d2c800608043b503cce8806008002396120388004080187f01710080926f1814007601d070002a0818343001b6c808a08002d70c5a78804a0807d7700235c808e08006410030d8801464e1d0007c08007f70039d88006adac6c00800f4b1c000a0800c7354757880500800529011c48801008ee56700004880564c8a340022080160f09a8d8805408000830800593025a4100a808000ad080015102fdf1004e2f42f40006407b98003004f93803a401bc20032a09d0b400600807c3100d26480040a8733500000c80540367bc00360c0c3000326f90d4030008007eb07583c803a080246b000fa8800e0807f4b0055cc80100800e8f00cf0c801e067260003808004690031f0800a0f6d4400120800e7d470e38806c0800b99001fe0803208019c70016e480180814fe7000f948010080316109e64c801809c15c0090086fd55000024811a18f0d8008c,
  0x1c1b50005a07d85c0018080551b003aec801ad54dc8000a0800049080021d0b708540a415c164000602d7d0000a080025908004ff016fbd00c80800167015dc48016080015101c1a080c8080101f3c42b0802808012cd003540800601d274001408042850003bc80167823a0015605db1c012208029f3012f10804e080011508005cf01ce1d00640802cff013b3c801e026d90001eb1330c003608064f10010f880bc7be29000e408000c55a2ff8855e0823c5100022c805494246c000408052db0019bc80080801a870054c48018083ebf90000748010080091d00c06c804a0801c330014f880420838d6b0000dc805802d054006008011ab00b8bc80904da4bc000c0e199c000c080b83900207c8006080085f6f71e88098070f5800280e8ff800a20801c9900126c80d25f7bd0017a38fb44000e070840002408007c3026db8804e0628b40010a38f0c00c8081aec9000724803a,
  0x2a58b400720806f83005dc8803a0800337060e048002c679a00082080534b01cf74804e0804c8d0072c0804204e1d4000c084a03500003c803208002577042c080769c88d4000e32627800be0801d95000c84822272bc280122080adcb008eb4803c0cc32c0004080147101670480780805cbf01bb04802408014e7049ddc803c023acc005c01cda4048641b1c001560800139102c14801c080202d08298c80660808ef700c030802c08001d30e4de8804e1c196c000c0800b2904c594800a08031430246f080120578040030080026508006fb008f3500a208001bb1af178804e29c7b4008666c50000a801de10004ea4ec3c0016080aeb90015a880f2079a24005e080834100463880ec091b50012608007cd0062ec802208004cf0517e0801e081014b005cc4805a0800d797f2810801e080040f02d4d481aa0804193000a20821208169cf000164822c09064b900005480061fc54800b4,
  0x807dd8003c72625000189902e0005a0a16cc0058997dac00086c6df400346f5f7c0054888924016e08005cf804a8084462cb82c01da080021d0aed40800c080010f043468807608003d7080041b00447d000c08000efcb43b4806e0801349004a38801608003732c4abc800608018d91c51508006080354100054c80920811ccb000820802a0818c6500011c803a08000e315c138802a0806073000624809c080059900708c80c00800b7b7f7a24802608126a7000940807853047000720800eb900275c80acb1b6f400320976700280080399502fc70802407bd68003008156830001088054080387100d0e0803202246c00285aca74008008020a1005f3c817a081da17000ae8839a08000df2fe3ec800e0da918001c0800b8d0123f0803232d47c013e081010008a081a8690010c480182ffdc4001c0335f4005a08005fb0140a08018080006d302c708018080063d01d9408002,
  0x82d86f00087c80060762d804400d9c48012c080079d85303080280800611003d2080424d307c001a09be4a3000008817833aba8017002a158000608080c900029c802e080004308000590d02f100183bfe80003ca93248001e0801ea10b8dc4802c080050930a0c48082509af0002c08095e3009608801c080035b094f20805a080507103ac8c8036080dc000ce04d044003c08f23c00541bc6f4001e289af800103a94b8015c08000d3010c50800e0d1af401ccc3150c063e01edc0002801ea50006e09aa9c00b2080075501ef3080060807d3300c8348074080227f0ff0dc801808004b100868c808a0800301033178803a342aec000812515c004c05d30c00440800f0d04c804801e212c98000aa4622c000c080658d00087c809c02ac9c003c26b164001e3b5b00005408002c5070848804e0819501000354801a,
  0x80002f6f6000802a3cf3b4004408008dd00480480ca071fd0004ed9f254011057365c01d208000c7013470802c0821f7d0012c882ca08013ed05f20c828e0ccf98000cc3c770001c08bedfb0000188030286f68000c23fb2000aa0f4744000c43b4c400b20376b00050080707500f83080060d9e740100025b3c004208046c70104a0805a0800c890030fc80c0094b3c00442a97ac002a08001c9009670803a06e064010839645c01321311180134276100019c1ff6f8008c080fde500019081a889be6001ca086a7cb00003480660c190000222ff31c00380800ed510781c803c0801cf3006b54800a08014990a5e40800e08004271310bc812408008db01abbc801e080004f0d6ce08086b048cc000623525800ca0801d8900de9c800205fc50006c35961800120800ae72b636c80cc04dd740004,
  0x8019cf0016f4802a132a18005e080096b1969a480301c9b540080082c8f7000b2c80820800fd101f9c880140809787003110800a04061400c608001eb080026b06525100ec080089f00501880ee050b44003808032cf00cfd4820808105cd00039c80de1d790002dc08095090038e8800c0800e7d00d0b08038173540003008184f30002e0803603a2c4002a347020001c094afe5000018805c0802ccf0044f0803a027ce4006c08003a17fa5bc802006d96402d609d0b8d0000088016080062b0033cc806e0fc49002d008003d10a59b080e808051d30003008006080187f001314803e1309e802640801b7300d0d080d80800d13185800804004758000740802e390569988046605a0c00480804b25035ebc8018080045d6debac801408005ad080080f003a050042088dc9b0000a0800c01cb28001c08054d100069080b6066d5400b20800de5049980803003b220004208156590002dc800e0e3c800040,
  0x94e10900000c802a043c080038080006d0800259054ad900e4b771c000160813e7700029481343e3e0400040a4d240012080001d08000c520df01000e0800ec30a7eb480280801b05035694802c0804bbf000b9c80360ca310001ed580740046575d48002a080993d00216c80a8090cb401c2089c677000060821e080107b001d5c81bc08005c900555480ac08016c3001e3c810e080017b0b68c88176020e9c000a1e8ad800380801e6d003cc8802808009f5036df880180800b5d757d288014061a200046082aac001e080046300cc18801a08122d50003ac808208004ff2923e08002080064d7adf4c8016050df0010a0800b2900157c804003432c000808010c1003c7c803a2044c802ac080147101ce0080ec03cfc800de08002410066148016080959f008640802c0807d090002388022155664000215cda00036136b4c00c415c6b4018c08019fd145bcc811608001c109a888801e,
  0x80910300e7588046107544003002583c002a01a2c8001ec0eb2c005009683c700001c815a0800cb90772c880a208249a1000c6c8018080505301173c804a08025f900094080784c0190000c080e81b00093880484be5b8002a08000c7030f94800408459c10002c48050040f94004808259df0003d4801e08001f302f9e0803a0f9e1c00142140cc00060e60380058177c78005a0a1ec0f00000c800813d8b4008a0302b0009603496c002e0800883002d188006295b6c002a7d611800320800c2f4dc3848028cf609c00c8019a84006647cfa8001208000a70455d4825816f964003c6628240114ad6944032e080011930ef28800c08067e50006f080080800185148b40805808000673a1b5080c0080073778b4908020115cd0003c0802cb30013e882440818f9b0005108036083044f00006c8006268bd80086088ff7100010c8040,
  0x805e750233c882407c70c800c00800377080045d01515900220803ec500072c801a07a1700018034ae000120854b400280800c11276fe480a8d0596c003c08001cd08006d9010465001812c54c0030083e29f0000cc80080802e6f00b824801e080006708000b51368e90028081108100043880200802f4b011998802e08007f70055bc803e080fa0d001360805413b8a8011208259210002dc802a08001a300870084c20800623047124813a091628035e1997dc004e0800b3f0026108030080004f18cbd0802008ea845000010802e0800d2d01ab8c800e080c4010003b8808808200ef000198800214a85c000c08064f1010ae4800608cda83000020802408ad480024081ea45000d70807208125e7003ac48028080023b006b6480140476d400100f85d4000e31bba800cc080017b01c720800408001390800223053479009608000b501f08c80780800dd5022adc80f20800d3d069b3880c60804b6500057483a0080004f059e5c82160800f17006de08044,
  0x4f7724005c2bf744002e0800b6f0286e080260f2c54000442603c007e080341301377080782fc1600050050800003c04e8c800060809749000c7c803c099672100001c8012068c60000c084248d000128803a5aeebc0002080016f00e410804e01d944003a03a5c0003208003e504cb1c8064080c5fb000a14808008051170042d481f81d9d1c005808038e302c934825a02654001c84926700078087a93f00004082040800e2f5a94b880421ed0ac005803f0b4000c08005b30486fc802608026290009e0800c0a07f80034080ca93000ba080301800005080006d41424100120802d650268ec80d411795c0022080006108002c50798f1006c0806011012df8803cbc1de000480807d7700f270800608002770129e48044197374002e0254a0003c0801849009ca88074026480014208020ff08720481be63568002d6085a1f100004c804c080010780e134807a,
  0x80118d0426008018080143b0019b08014b40ef8001602853c005a080103d010d88801e01edd4004a6acf28004603a29c000e080186700683080340800b8903586880b4080030104a880803e095624000a08325a90003f080420800e27003f3c81a02096a4022e080462503023080341ddb58004408048550004a0834e0af1ec0160080049dcab6248104087137d00008c8028080acab00846c803c080949f0012fc801e88c8180026081e71b0008a4800408001e7080036d018b05001e08003f103c828806c2fc970002a080040f0037d4800202cae8003a05ccac006608031610143b8802412b5b0000228f3f4003c5ee664001201e7d0003c0d9eb800160881919000024803031e4bc0578080068555d23c801e218ea000120805437002054801e2fa1000004c9a968007e1eef0401a60800a6766a4908094454e4801e0080146b00385880ea,
  0x61c400042080170f0010f4801c026f1c002c0197ec0052323208007242b7b4005c08013f301bddc80be08003fb0078f0806c03ea180006081b1210005f4809208000e9059a3880d2cab6ec039a0809f2f0003908030080002f08000470d1011000808002870112a080060e93ec007c08412e700044480a4080c8e700101c802486dc44000c080311900d0ac80820800a6100753080200580d002ee026054009406c174008a0806ddb00301880029f748c005a080163d1351a0800a0332ac00180800161017bd48038080038f0d021480463494a00012080103900207c801a08002b3058bb880243bab000022acd904010e08541210000608060080033502d1e080540800407027e8880620803b3900055c82aa081a6d7000720805619db24001c08017630022bc8132080078b0a12388312080065341eca4804a14d320001e26a0bc007808001bb031e74801205b21000e8,
  0x80be250020f082c40831edf000128824408048ef047c40834a8a4dfc008a02fa980006080602300c68c801008014b1300474806009b06400203ce2b400585ac15c002a08047a5048ac8806c080003d6a4eb0804808000294f6080800c0806983009f7880181dc17800020800cb300b39c808408be2fb00002c801002b80c007a12e78800281fc638001808067df0008b880ae080049d00cb9480560801f7b001d90816808031a900364083004175c003cc080189d00384880249c9460007c0278880038080b2c300480880041b897000681af5a0002ed71954004208057e50012c0800e4e2d740022080127d3185a080060801a0508eca4800608018a704d0588048026088003c03c54000244e60a80054c9d1d0006c080009d080071f0291a9006e0800107830b1c801c061e84007a081c1bd0002308052b4f8dc03300842d6d00018c802c08087f700023c802a,
  0x806c67006204801e08058b50063a8855804378800620805dfd005b1c802e08027d1025f688056a7024c000c0800a8500e224800c75f7fc00460203100038427de0003404d9e8000804e4a800d24ff04c00120913309000020804608012cd23559c805a1bbfa000320800fa1008054802270a3e80062092f06d00001481361c7898020c0822a2f000c108010080110b001ef080546400080044080538101baa0801e080973700020c828208000a70209608154080f88d002e98805a05487c0006080008b12e6e880020805c77000de48034080120d011f4c80080801d7b01d93c807e080058f011c00805a080066500ab9480062a3940002e7f35b40030080033d0cb0dc800e167ac8008208008cb0158f4804208008150035a0803c9074b8000e06b8c400e80842ceb0001ec801208360610000a8802a2daf5c00120d97a0004e080874700029480980805347001a1480a2,
  0x8003b3113ae0801010f2c000180801343002af0801e080025900900c80966413b800062c0d6c00620806d3f00ab28800c0800269019b408070cdede0008c0b2448004c12c6300108080d31500132080b4080065b0db9a8801e4f6d4c0044041b54004e04e698004c08001fd15e040809c8d2c2802c40fcd80035608005037815bc805a0805e2b005f2080066873dc000a0d230000189873900002080017503b804800a08001190f4938801a08001cd08004c101bf450058134ba4005c0967d7f000014806608003130132b080660800469003434819e080615b00ada881aa75077c0028055a1c003818000110f79f4803a0d77c00050080007f0203608034058908001408000a308005d10393510004080263b00db1880180803b1100a42880a208622c002a080001d08002ab0c4d41006608012b50127a4800e9b198800549170900058035e8000327e4c6c00ac,
  0x3cabc000c071f640006080099b4fe1b0808a0800c070399fc800c0800a9701c9448062081a93f0008e0807c0803167006ee883840305a00002123404004e08036cd006c808052088f7401ee03040002fe080746b0039b4809008024d709ae9c80020803e11001360801c3444a80018019cc8009e0800e75003bec805a1df7680004081702d000a808014080005908001910920f900228ee624005a025f2000320412b400167a8410002608010510ed124800c0458e400ee0806b41001110801a080003d35905c80240f6d9c008a0827c2b0001008190080089f01476080980d331000580e700000683d01b000b2080036d06615c806c080327700327c802a07d460005ab610fc00c008150df00285c83da0800d8d540ed881fe15e74c002a0828efd0005c8802808005512fb638800e080032906e14c809a080163d2632388020044d680034169ce00020,
  0xb897e8000c0800c733b05b0803c1cb3a800440874d3b0000708054084577b00042880b40802be7001ba0838e0800f250017c480120802cad012a20806c023bc8005408001df020be0801e080161300b4cc8048084e56300009c80440800b7b00c06480a608003a109fa80805a18cf3c0014202fb4001e6935680022027c0c00020611600030baf640000c08000b3050498806a080306704842c8036163c68013e0801ac9007f8c811608002a105e4c0821a0738b4001a31781800040800133020730800c0800d3d10123880a214cbbc0152100001db9929082c4a8efc8008408008271543c080120855f2b000044806a023748002408000710800137052f8100c6080040fcc33cc807a08001af080033d016d01003a08084cd0005c4800c77dd8c00024f1b1000b4080014b080015d0117f9002e081116700249c80de0800b2d005910800e0800e59001bd4806c6662bc00340800ac100606c800e0198380022,
  0x80025f0342c0800c0e8878005a03a2b400020f50b0007608004bd00a2e480660803701013368807408074e1001c90802a493d24000c080021d01a8fc801e172148002a14a614009adad120006ebd910c00520801885005820800e081d7a1000824800a0801c450582308054c16e78008c0800a7bb5d410809008285710001708214080095f003eb882c49053a004a601b22c00120802e3f006b308028d378e0002c07f5380018080082124cf28800408000b52e1370805a08025cf008eec80420978073000018802c080178d0bd080806016c3c000040802e33008c88801208001cd00d85480120800923002610803e065414000408003012024f480ba4cc36800681084b80006080e1bf000154805a08004930069c88018694be800d60815c950000e4802c0807b7100f00480fc332d34029a08001912974a8803436ae6000bc029ab800728344fc005e,
  0x3b14bc000c080098f05184c80500bfbe40012094a527000038802e1de3d4006c09f2940288080015b038784800809460c000c080672700058c803c1b21dc0012080431f0003e08072051a2400060847f69000130807c31d02802b808029bf000648841a3464ac004a02158000060691fc00665cc30800280550c800260800dff001084801e08001c100f710806009d25000100b4a5000180c36c0000e08d461500005c803614a188001208011ef03997c80760df668000e080161b02db0c80129b25f80018081cf8004206f6bc005e080008308000c705ffe9000e01d06c0070081092b00021c804808000956bcafc80b608000ef08001cf00ff810058080a931000cf08038bff5600028501f3003c20806f790136dc822e1e96b001500804b3b000350801c080208908e038809c080249b01b2a0802c080038b3b7fc8803a0b31b4008a,
  0x8022bd02a6b880966f3854001030cf9c008408163750000b4800260e210006095e8b000040803847000498801208002ab043ddc800c24ce7c001a026a68000a083f8ad000114802a0814e670000f080aa397b8c0136080015d08001a50f40b10410bb94f000220803925005e5c801e03d4100006a49f34004e684558000208028db009e0c803a8f1b7000b64432ac001808024d910702c8004045f0c0090080021d29a8ac802a080022d012fa880865511c40042151f88005e08015290a4cdc80364fec6000920c7d8ed00000480ea08298d5000058800608b6f1b00004c8052025b4800c008000ad0470588008080ca550042b88172080035500a1f481ce7b90480026080608500033480a208b4169000058803401dc1000a82413e000ce60157c024a02c370009e080065300477480e25946f000360804601017874801a0801bc50434508046,
  0x64ba0000a1441bc000e39a730000c99d4c80018080015b017fd8801801c2f80004080094d00f5d080061806fc001e12bdd8008408004933e3be080c89547f001a85e4100007e0805f5d009894800c080364d0422648012080621d0029b8804a080049d0030dc80b4033064031c0806e77008a8480d2080005304a1f080800ca390005aa6f27c005e2d1f80002007c1c00004041568001a08004812e512480104a559c00a8084603900005480020800713008a70804e6e039c002a080c7ff000be080121f4b640004194a5400266cc398000408003b92af2a080b00800a994d9a40801208179290000ec8052022a88007a08010bb0160c4809c0bf90c0010080006d02d2348074080080f00cf1c839c080035f006f8c8166027fc0001268fed400180800d210e7f24800608001750897608050080006d08004c1031c410018052b5003b4,
  0x80422900c29c8040080605f000c2480d201db20006ea382ec05ce080016f02ce988134080003d0946c0805408013af0106b880520801a23046df4800608138ef001608800e0800683099e84803608001cd0de5608040195c600012835554000e03e4a0007c080007f08002930f85f900c20820f9300018481e0080017f05aa6c80120800119060f40803a086daf500009c802a63f0d8002a050724003208015671b3a408012084b2a10000648070080345501365c804292c448003c0800209434c40803e080013700cddc80962c297800160800dc90da58c806e08016cf1035d080160803775024f8480a4080dff10001948196251af0001e08006bb22fcec833c020a3c000847395c00b20389e8003265a40c001e024938002a35a0d4006608000a342ac88812a0803c5b02225480a8080007f080009d0334a5019466daec001e0a3300002809189002d20c3b8c006c08033ad000a0c802a,
  0x8028db004cb080600800aab01dcd08048080dc9f0003c080840719b8009602fc3400060279000018080041b0077d0804e1a214c000208024f5036670809408063c1022d58806e08024050a5c1c80a2241e8800e208001015f4b1c800c08010a309315c803e08e71eb000010801c068da800300f3cd80068188df8000c08030b9000850804c32b068000e0445b400a80dfa2c000c08099290017a480240811563001964808e08004d52a6f9080f20818f350008cc859e080004370e690800604d7cc00360802bcd01f788800c15d0e00032030e8400760800af3bd0450803c3aec48001419a450008a55bb6c002a0ad6b290000088012080051b084db48084080112d000e2c803010dc2c001e0800a49002bc080280800097110a30803c08004cd13c4288032080031d007c9c80400800853112e6c80440807bd3001ec4803a94ad180068152848003a08290ad0000848008,
  0x8018eb0016b48016080006d08000df168481002608000c703980c8166080d9330028c88002080943f0004dc801613c848000e0f6b740072080051500c778801c0800a7f01c200800e08083b90034f48058316044006c080224b0030fc80800780740034113ba400122f829000ec08674ab0001e880640812605001230801808002dd2cf400802a08000e5080018d0249b5060eb27b90006608002a1006c2c800c100001fa8a98480460803c97012ba0801e0800515023bec80560806c350004d880ac0802f45005ca0800c64da78000eca5ac40016647580000801aab000061fad94003a0800df307953080c0080026931599080683785e0005e68bb9c0056080004f17b8b8800c2586e0004e2080e400160237a8001808005f3166e48803294b91400f42d276c002c6c74cc00de08013eb00a6d88118912768031a05795c006607be0800a808021d700ef98825c,
  0x7d79800a808009d95f64f880e8080015d08007cf00a8a900fe07f57c00d2080e0450004e8810608000431a8614807808cd0c002a043de8002608118fd00015480b4441c04010201b4d003ea080008910133c805208001f3353d4880840d8e10004e112494000698a2b80056af9bbc006a08179e10016f8803e,
]

theorem S0 : RSFrame.seg 52065495000000 52065495997520 0x410400000110500114000114100000414410014410514504000110510114010114104000514414014414514104400404110155054104115050515504115414510141541415455110414504500411514501114410414154514414514555514444554511515510514514515045554510544511514514515515511451514454455510554514555114514514554515555514544455555554511554414455555150555555555555415554555515455554555155555515555555554515555515555555415514514555545515555551555554554455555555555515515555555554555555555555555555515555551555555555554555555515554554555515515555551555555555555554555455515555550555555555555551555555551555515555554515551555555555515555515555555554555551554555555555515555515555551550555555515515555555555555555555551554551555554555555555555515555555554554555555555555455515555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065494991808 0x0 D0 7663 = true := by decide +kernel

theorem F : RSFrame.finOK 52065495000000 52065496000000 52065495997520 0x410400000110500114000114100000414410014410514504000110510114010114104000514414014414514104400404110155054104115050515504115414510141541415455110414504500411514501114410414154514414514555514444554511515510514514515045554510544511514514515515511451514454455510554514555114514514554515555514544455555554511554414455555150555555555555415554555515455554555155555515555555554515555515555555415514514555545515555551555554554455555555555515515555555554555555555555555555515555551555555555554555555515554554555515515555551555555555555554555455515555550555555555555551555555551555515555554515551555555555515555515555555554555551554555555555515555515555551550555555515515555555555555555555551554551555554555555555555515555555554554555555555555455515555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065495 * 1000000 ≤ n → n < 52065496 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065495000000 52065494991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065495 <= b) (hhi : b < 52065496) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065495 52065496 RSData.cov b hb hlo hhi
