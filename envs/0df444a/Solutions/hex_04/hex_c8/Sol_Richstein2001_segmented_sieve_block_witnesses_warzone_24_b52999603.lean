-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999603
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:27.783485+00:00
-- url     : https://prove2.me/submissions/64f4fa49-1045-4284-b400-eba2ec096c8e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999603. Every even n in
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
  0x806d270106e080323aaa7400040d75a4000c0a8f840054080215b054b94805a0ba6c0000804c2500006948ea4000a080006b031f508020022330000a08484510001a480a80818c400c808023ef03f634807008000ad08001011638fd006c080032900d794808cd59f64003c020b54006408226b700009c8054080c8dd000dbc82e2080080f00d7a08450080204d053040802c0800565012118807002947800020804787040684804e6d54e80022a9bccc001403e1bc0004c5bf740068069c6400ded1efb8001c196e9000081e91a0002a0802a5f00059c8030023474000c0805a67000b5c805840464c0020410a04002a080051512bcf0801e1e679c00060970b8006ca7cdb0000a2d25a400063d1010002c08157c1000bf8800c080022d080033d00da210018080139f2831f0801c08030b9014d18801e080085900f3cc9562,
  0x8186ac000c02ef7400140611bc001c0d1cf400140801837019514803a0800b1b01db38802a0eca540002080425500d7b0801002e290009608680d10000e4808c0804423003c4c802a200000545a4a880a0080003d0bdd08806c0800047384600852a080103f000e9c8004080121d01d73c802408352570000b4802c4e20fc006a10f1d0001e0801073551bbc802c0801d530011b480060574900094199ba80036080144501887c802408001a50374648066d9b40800bc14e43000a6080017b051c548114080202711f6ac804a1790d80022080023300b994800208002393679a0803a814d94000e600cd000600800d3f18373080160809e53001c5c80120800ce30076808066080004716973482c60801aff00d2c8844e17ccc400120849f810000788050080183b0864e880d0081b7bd0002e8801405fe000064080146f003108800e0690f4001208edd6d000028816205330c000a,
  0x2e1e94009c0804bbf00058480a6086acdb00012080063e8f8c000eb582f80042080349d003304802a0801fa51196e0804e081571900010480301095bc001e080a9a300693880e201c37401e808001c909c664821a6e1720023008001f710f7c080180800eb9004870801e0800f29000f44802810f8cc002c080042708006bb004955003408092f3003ffc80bc02c4f4002a080201d007058805204afdc002a2c7f0000304c4a600104080077936f66880960803d7505d07c80520b76a800060817dfd0000b4804e430f20001a08011a5013bd480ba5830180022080051500795c8042081e4450000f080362c148c014008006ad0988f4807e08039950060b8814e08002952a056480b0080010f013d44801e080164f039710807607d6dc01620fd860006e35ecfc007e0800943019d3880bad8ba2c001c08018c1007434801e08001c95f99a080f89934f000d614f9340024,
  0x94ccb1000014806408037d50004ec801477f36c0040080843b001944800e08000970800305072d11004c08000df0785888032be7eb4010e0805c6f0094a8805e0802a8b00078c80367c2cf00014136778006001e1a8000c0801ac9004c90800a450ccc004e0800dcd0fe460803297eb44006a0903b1d00001880120800259104f7c80120800095352aa0808a080013708001510c5b15003608000b55ddce082b8080632f0023d080d80800e8f66540084d40854580026080428900443c806608017e91d024080180801445006df0809c08060370200f8802284492c000e08004b1007e28800608f4a210000348024080655700062c811808018b900201c803608af847000018800e08356e900040480365e1c00000c169328004208009f702bbec802a290a100016084c2df0002dc80260800b23ae8158803a0800223237abc8012346e000050346a60000a0800a930033fc8006080ac5b0006c080bc080e983006488802e081228d0006e480a4,
  0x80103900161c801e0802267022c408036080067f160a2c80dca1306400a80801525194184811060228400940fcedc035c0800bc32331bc80460800f4f00fe40805a093461d000024807a0805a01001618807e080ef6300094c809008074b10064e4803602d310000a021d740020080665b001d74808a054508000c0808d37001e50805a0800dd560c0ac800a23e03800500804045003458801c081b10f000510805a08db86f00002480d43cd7b401ae0d789801c416eb900010080c83f0021f080180682200056021f14000c3c8174001c0802e9700abb4802403216c00320800de70bba9880360c871e3000004800a08000c702be78803208001d3055f6c80de080050900c4188022d2711c000e080701900f638801e279ff4005272c888002036e3d8000a081207700176480ce08010fd02ac5880ba0802735000a0c85be080036d114a78813c094200000e080008b0d6a3c8024,
  0x80346300171c84040800859003cdc82dc080bae3007054802a08000e308003130b5c11001c0a22280002a0ca2400045d0b640006080709100090080321c4c2c000409ac4400540948d4100000c80060800d8b0019e0801e080271704614c8048080a12f00c51c8054080300d082e3c80429e6ad8002a08008cb00f594801234503000081de76000700801609009d808066080153d057f24804210000136cad10801e057d44006608007270038b880080800c89002c68803c08010850016a080720802beb000e0c8066430190005e106d04000608002f902089880060800fef00542480da14dbf80318c3bf1800be080003b8537ac80a80a8984008c0802d4904e97c819c0800f2901d7cc818e06f500003c08373270004588040080161304276880064d5254009608001d320e710800c0800b99005118802c08b62d5000020801e02eea4005899b364004e08004fd08e0088062aada24000c,
  0x801279006f58801208034bb01c96c80640800017080002b0a2d15005a08005ad00886880bc3f3e30002a08004b10c9a5480340801273006c9c805a0806df7000cc0803e081002b0028c48094080581500048c800620e17002782e8920007c82d3e8002c08001bb2f5ab0804c09635830000188006458ae4001410304c00280bdb64004e0801b4701723880c8033028045003a98800f008046cf0017688082080a8e500090c803e0260a8006c6550d0008258c95c00022c1ea8009014153800540800d13078f20806a2427fc000e15c490004c0815601000a088074080038b01e1108012117364004c058e3c0066080c5ef000168800c080127d279a508014316768001c0800a9902b2f0800e117bfc001e3355e800c608000675c992c800a0800ce58b8e28801204ccd400300645cc000608003b900b7d88014080d2bf00044080e2083ea1d0000b4800c,
  0x231ec8003408008e17968c0803804697000a0080050301929080b004a1d0000a03f6cc001208014e30010388038080017f031dd8802408009f5428fc080180806bbd005ad08040080004908001611178110096080aa5700ae3c801a0803bb70397f080045e921800600800067080010d79dec900560d060401a28624e800740804f7503e870804808343b7000280803c0807b1d004e9880663036dc002e0499e00050080f7810032c0818602c30c014a027be0015a40e954001231aa480078080046308a198801e082b54900096c802a082dd150002b8802cb71e50001603deb402700804a3900489c803208123eb00038081f06ab8a00036082906b000b64802c02af6400225cc058002a080090526c004803809df94003a08011270056a08074c0a1d8002408741000280801981003a20804a0801efd0238dc8006401b40001608702cd0000548050a5065c0456,
  0x88682700004c83ac2c75dc00b0040c24005417c11c001601df88005c0800565004910800a080055756382c80320812247002758801c6cd4a0006808268ab0000d080100d98f0000c08005d55adc6880329af06c003a08151970003c0802603952401140801b41000b6c801c0800cb3006da480440802a1300134c801665682000140800b3f004aa8801e08079670019f4801e0804ac3008a4080422c68f4002208018550011e880ba262d64005a08017e1115410806e41f3140016252678000c0ab0f000b40801085243198802a1b0f0c000608018c100142887f213c05c00ba080c6b3000690802a031e54000206587800120802821008d14805a05b520002408000df0100a88028da27b8003830017800181c2bf80004080028d141f60801a0893cc0004532fec005a0ab03000380c37c00004080071f030ac88008,
  0x1bd1dc0012da7cf00026060554000411652c0018d6122c003c020f640006080004f080015d1995790012080048107f5cc80445ecff400d60957a63000030800608012d100ea24811c1f3904000a4438680056362c0c00583a11e4005408001af07ff8c810a17bb40017e080092b0d58f4801408024f5000c44801e08281d5000460805a9a3fe400a008001a301fd4c8032080040702519881560808a5f00c07c82820357080006080d2350001f480283eb8cc000c28e68400300819de100012c807208002d7086ca0800e085245100007480be26746800143bbf600070080003b64ed80804a21c3bc000630cbe0000408008e90033a880540801d750d3890809203d51401005d701400540816a770002ac800e0806ee3005cc88010081ac9500037880140802717001000802231b444006020b80c005403ba8402f408004fd005ae4802c,
  0x9f68c000c09cfac004204f648001e02b4240034033054015869dd6c004c02b23c00725f5158004a475cc402981e13bc029a080010f087660800e080de5b0050a4801e08096a7000638806c0fcfd0000c027788009cb4166000de0802467040d6c801e0800a75058e08804801b1280084c3d8b000420382fc009a06ffd800060800061080007106273d00480bbdf4004408007b51c64fc8028081256500012c800201fca0002e080d15700096c80020801feb000c8080220697a4006810226c00e252fab80014025b8002d008032e900b1e0814a0803d91001e44800401e54c00ae0804705006f788008080ba650014c8801c0845ed50002a0800208006f725f01c80120238580022080988300221480780a6fcf300000c81220875e0b000100821ca562a8006a01f17c0006080012523119880540801efd04fa408006,
  0x3042fc00200800b2300433c80042cb6440054097d68300000c8008080008b080061f032cbd002a076e500028080062b003d208056080127900193481680800a9f02ed5480a601bac8006008133e7000528805c0805ddd00662080283ed150006608001cfa9e294801a08009d91fb67081980800bcf2b08a0804008000df08001512eafa1003003c78001020801475001a3480240a069a500000c800e04ddb8002408004690328f0802e08108430005dc803e080136d010bc8804208013d50b879c8060086ea7f0000d4803a080033704ddc0806c151878004e080238f0026048006506dc003800802a5f03b74082380a2a50003e01e26c006cad6e3c001e0800a8b05b1c0802e4ef7d401982d67bc00ba02b74000f0113e20000c2996b800021f72cc001e13eb48003a24f3240008a390f4004208000fb097a8080061e715c00300368d4004608000590800419051ca90002,
  0x84264300008c801223ada0005402a90800460a40f4d00000c81164a3f8000460803b810506f4812e08346ff00017886b40a180c500001080403ddfd0005c0889ec90000b8802e080150b03ba24806c08046cf0406ec802a0805ebb002c10804e08008ad00270c800208000613daef0800a0841d4000824b7bc000c20ed74006c084065100028480042a7e3c003008005cf024fcc80e0080563900386c813e6d15480016083776900044480120807993016f388008080069d029018805494e410006a080011501aff48012080bf87000138801801cb48008a0803fdd01a9dc8048080991f000a5c804e080018d017fe880140800fa100de80809a0801c1300bdcc818c13b30c001e08015c105caa880202b8278006008011450196a8805a4fc56400ae1adc0806180844021000238801e01d054005206e688002c0804205000580800405ea5800240810fd90051f0802a02bb9c000c,
  0x808699004c0c800408002f503180c80a208097b7010c20801214a9b4003808016f7026f8c8058080089f003684835c0c26fc006401ddfc02420823bc1001108800a080039700fd5c8020080122901ae6c800a042d5000320800737012934804e0800bf5094570800a08001f708003550116ad004806d32c0024ccbc4c004a083b8f1000110803c8b6088007e1347c400ba04a51800100800373009df88008080be25006cb880065ae6e400280800b15028b0c804486d52c006a0833dc7000360808408105670007f88162206eec01bc08004b10726e481e09be55402f4080058124dadc8074069e9c00125b2b18004208192110008b4800a0804e9b005610801a0800fe900e6b480c6117230002408456b500026880360827bbf0004548066081b59f0001908028080b8c1001a40802c08000d30a5e08802e08069e5006edc80260803bff0025c0804612cad4001871a204005a0283b00026,
  0x80149f0cfe3480ba0a462801b80800773003e0882a00b486800d80852e7f000338801610eb04000e080045d3b8480803a080374900168c801a080055d004988803408091bb009e70805402263800120803259017de4804e0800f173ee068800c08008ad0079b080127cdae4000859a5d40006084b9770001108060080092f3124f0801c080cd3f000798802a2d6dec001e0802af10039a880681c6f480012080357d00263c80340826245000114804e08004c1039450802a080032b19335c815008010030017348120990924009008003a10117b484bc0800d3d00405c800608016c32da93880960800f3101dd6c80120806863000ee880aa06716c002408019a903878c8010080014b0ea11480200800c73002fa480127a69f8001e08261a70001cc80ae73e6b0005408323c3000358801e080159b001bd48004184734003808012710032548156080015b080017f05d36901a80800a75006e58804208120a9000294808c080c509001cac8018,
  0x3840b4003008005a700465c806e0849e9b000038800a08000bf0800161102d15027208068170011c080dc08010fd0019f8815c080224f028c50800c51c16800326372ec0042080017b00b090800a08004c1014604803e0801bef002d40801cd2fbb80008080834d016078801e08207610008a4800a08d424b00004880320bcddc009a08035710012f08026d4b4e4008a0805deb0002f080240803b2d01e698804008041f9000738803e080094da150f4831002d7d401e80845a0f00031c83ac080218501dff4800608079730002e8802c12d1c000101798e0000208241ed00026c806c0342a400101f33d4004e1b45780042adfd8400420800305080044500eb81004207c524000e08067c1009f2080300e9080001c080a10f001ab880440800053421640801808092f30010d0801e1ce7fc0012080002b08001df0beeb10064826608003005f14800360800abd069b4c8038080114703095c81921bf4b802b6,
  0x683500002a09fae4004c08002f50182f480bc020f0c001008000b505589c800e083815f000620802291cd7c0008080027703319480ac585fb40038d8c0a400160800d790019c880120801cf91141a4801a0802beb00d3c0802e05f9c4002c281f44012c080b713003cc4802208053f3000810805a02e95c003208064930029d88010080015d00f3a8800608046d30008ac801e03aa7000542375e8003830789800f4883f5000420b223c017008001df0112e4817803db84002608005d105e250811a0803dcf00470c835a30beb800060803e5700043c801608001d3730d7080840fbc58000c3eadb0000810750000300808c0b00082080ac6a64580006080280d0014c48036a09c5000260807beb0003d4803a68f070001a5de9d400b20801c9900c3a8803e0800d8d093484838808010c1025df4804208022e5000be8806203dc040058,
  0x2ccf50006a080035f64611c8014187ff4000a0809e810001e0803c02b818000e0eb4e4005e08000ad069c90800c0802ec3014b68800c0802033021c6080800806cf50087a080640801051139ae8801e7eeba4002608003ad71221080d2080ac5b0016dc805e152d3000ba0a9404004208024cb066ca880500479f8022c08000350e3d00805408000834887788032080060d00290c80940808b090001bc811a08000ad0487c880f60801079055d3480fe080091d02e5d08100080003b08003770674d1002009453310000108082082eac500039c804205f538000e0e7164001e08007bb03aff0805208009710a03bc804a10b1b800b40801fd30023908078a3a30000184f7030000cdc91480028080075500268880680731d8008e10c674008408000b5022cbc80620850c93000050801e048f94050a0800aab1f6760808ebae90400504a866400a60210d8002a24d0740002,
  0x8018a700a6808116080036d080040f017a5d02f208009051034d0800e08018d1007c948018485734004c44448c000c05463c007a080119b005380801212db4400302529ec000a071ce80018b29ea8001a0800e3b00a964802208006d31d9c408024084bf95000048805605630c0012080044f05475880580a0b180032080052f0033f4801c0800067080026b203c05007408012af0029b4805455bfd4002205a5580030044958005cc250f0003a0805e31003e94803c082335f00029480aa08057070009b0822e7d08f4017408007eb0f817481d4080065b0041fc8096080087100270883a25d95fc001008026b300132c806c0468b4001e3d45e00006082f2310009e480061c411800720b898c001831982400023573d0003c08039790047d8800a080026508be6c803c1755cc00ea08039eb0033a8800c0800011148200800e7cb9bc001c080006d080024b029335003e,
  0x6609400a06bfdb4022a08163d9000c288096080187700864480b208003a912b7d8800c0806b59000bd0800e739324002e024c78002c0d8e2000ca7454dc008c4bab2c003021b2ac009604ba58025218f25c015c083cf4700026c802204be28006c08004453e8950800c080667300d8a880140b05d000402c6d90002421c9a800a8080085d0020b882120a5b8401c210a8d00010080123101b51081281e100000f60e1cbc0022080b80f000cf0801e3a5a44000608003d70333d88084c16c800026080172300a3ac8022083b33b00027080180251400018080075706d95080246e4168000208016eb1df7f4801c080618b00027c804a0cb30800300801fa500a6b88004080594d000d50800e0800ae500ac84800a044fa0004a271484002e46b1b000f20800679148b4c818008138010008cc80be081d7a10003f08288,
  0x804bb5006e1c83bc5ecc240016080003b06c6608032080152b0058ac801c0800c6102ee9c8006080002b0f5c2880184499e8006e08ce809000044800c098fe4003ac08b20003e37873c009a9a749000ecd40828001608000ad029e2c80020a377f700000880369724b4000a0808c6f00d42880540807be900af8080320801357142fdc815a9ea708008c08010f3438470865408002dd6dd7088016902d24000c0800c6d275d2480027467e0003008003cb007a00801c08038c900b568802a18ba0c00ba08064c7009c0080664f833c002008026f5002d44800c086ade100014c801c0800c31034a0480240f266400381b5d4c000a0832bfd00004880cc0800737019ec0801a2e17f4007cae459c00420815bff0008d0804401b1b800fa080041900683482c408033cb00344481b82d170c003a049488001808007510e3598801a03a43c00040614940008,
  0x7bcab0002a080010fc18504808a080024b0b3478805a761d9c00200803d3f050f3c802a080f44b0001008024084e98007c421ec0007e04119c00180352740044694e5c002a084f6805ee389f3c000c08305fb0000c4801c08000f1343cbc8002080121d0985488058080356f049908801808045490053b88018201d0800240a4e5000600810811000e108068425960005e0229ec00d8db7584005a08001a301638080244b45d80012ab1cd40066080006d08001cd073cf9000e08125e7003bb4807827b41c000a0804c570009788012083a1d500044480ba0800f0b0066f0802c080059f7b64a8802e0816a750002ac803c03be74003805d974000407de14002408277f70002348060045a7400a40382dc004e080552b008500841808001af00d110800c097dfb500001880088e1368000a0800c071e7c7480722a7a70010480e68800b2,
  0x462a8006608016eb00f14480f80a7bfc00de081309f0001108066078be4000a0800251027e10803c0800935059b38804a08006cd751ba48016083616d000528802a05985c001a0813a1700071080820800d8502c70c8014056b4c0016080026b0065b8829c08010af0900408430c9fae00048080368f02f610801a0b8184002a0b5108001cd88a3000060808c9f00720c803808085d30008fc809608032f3003db880661d53fc001e0801c2b01b9a080280801349000cf0802a08039010009cc800e080621d004ea080220f01bc0020080158f000d7c80220caf3800540800d0f0983d081200f4a10011054223002c80354c00014080051b38657880407d6808009c2f90a000a8665910009203a51c006013cdb4004022566c001e023970005c0805bf30115a88022049e2400602bbaec0026080091d0a4728800c080008903b15080d0,
  0x7fd85400d60804159017940802a080477d002cdc800608013f3025da08008080833f0004708096523c7c000a80fdf0006e6dbf4401bc08d287b00004c817201d8c800200806b93000358801c08042b5001b6081020801feb0016bc80a2019e78001a080060d003cd484c08321640018080e83300014480ae02c6e80038198e38000652a12c002e08000431795808002089da47000034803c08016d90027dc800a14c6d0000804baa0000a065c34001401df74007c06c9cc00da8521d8003402163000c8101900014e25374c000c02c9ac003e33a870005a080329901a9fc800c060074002e366258001224d4640038080008b281ddc80e208017770962d081760cec14003c080a0bd00c7b480ea040c4800ac08013d509024080b608ca44000c08013af02d4cc80422a5828000408005270826b08024,
  0x1199a002e22d5a240068080385f001b8c802808003ad0078cc801a0503680018252d480012080000d68c7ac805e841668005a3ed75c000810b0dc002a0aefe000780d7ad000f4080c9b50003a8854008002590174d8800208006070316fc801eac3fd8000408017b306c180801adae6c400101db884000208012370204988030063ad8001c094050000e06f1b400663a92e800c62c70ac00de407960024a08021dd001be4801e02cf10000212278c0046080005908c400801e0809cc100663c80265824d8002a7cbb74003a080010d01bd50804e09464e300002480cc0473dc003808325db00070c80065a8000001e0350a4002e08000710206e8805c2dbff000703c30f0047008005a70050f080660800fa1001514801e0801f9d004238800c0802a7300d630804e08005ab37e08c800608019c7000aa8801e,
  0x92e1c002815180c004408005db01cea4801c0808a850038f4800e082b1a7000110804e0805623001b7c803a1a658000aa080006d2d4934820255447801c20e48940032080317f0020c0801c0800cf701a3b88024080007f080035b01d341002c08b6a3d000088803a087ddeb00003c801e0808a4f009678803e05552c00280800b99197b44805a08061c9015d688182080c88f00097c805409352c02c40428ec001c080faed000b94802c081d755000c7c802808000d308000e30e9ff5006023fe44000e08ea8fb000058800a08002efb127fc80300800641002ea48044a5c80c005e025c50014608040df0007cc802a0869dff000190801808001012274808054d84a6800cc0801115003a408052563d2400300806c5f009d74801254f7680026048494002e08005e73a0d7082de085620300009481900800e3510eedc804a0801505007f00803a08003050364d4802a0899b950000d8801a0807121000934801008018071126d48042,
  0x80539500c660801e083672b00018c8036085dde1000048801408059b100035080700824d630000f0802a080563900066c803c08f43bd000024804408003130241e481f23209f8001e1cb53c000a08068d701e94880180800191010e48800c0e7a20006022f560000e08021950036ac813c08f994016208000f1012d3880062b17cc00264aa19000660803cf1011a1c803603d1780006080e767000d3480121fa258002205aaec004e2dd278001808077b90064f8806c080701f011ca080200b9de0006408015110344588030080006104c1888030080007108003df030229003e4291c403d2081273900057882dc0802383013180800a0800af10071dc804412657400a235fea0000c3848080150080011b17d6f88034080214f00738080300800c0b007da080540800d3f114b2880420805f7b00029480360cd338001221cb4c009c080d7d100168c8006024d200024318198000e,
  0x3c9c2400aaad22b0000a6494dc004a14288803f47d4ba00080089b533000020800a09b1e40018d9640400083bc20c001808087f70001fc8010080d6030007bc80300bb62c0014c032fc00100800ec304578c800e03447800340c549000e402725800b60547f4001ecf42200192080022d02a3ec801c087c1cb00003c8392083004f0002608006026e6c008208006bb00519080a8021d80002a08066d10024cc80c0047e44004e66b9d000de080022302c2ec802a080015d08007f700de01002c080314300173880460abc6c003208002d70800469006fc90010610d8800240802e5b000ff0801e08014e7353004802c07d2fc0046081d60b000930801a0803ec90088cc800488365c001e08001f70568f8802408040db0379b08012083881300015c8024084e1af000234803c080044f012a44801810f68c00180800527004cd4806001d8a40006,
  0x814ea5002670800c0804b59001a888008ba1288003c4b0230019e080132d0023cc800a08011f5003f60845e055e8c006a6a1e50002008003b30b9b9080340821c2b0009188012080015185b18c80123853e0000c0802c390460c8802a0803b7b06897c800c0880f09000024804e08007e1b952c0801e080c99d0014f4803c5ecfec0026286540004e080707900031c80060900680030080102b002ea8801c080700004e5d2a0c000c08013f9011db48026080010f07400080a67aa5640078151d0400e0a8515c01b00809ff500777481f80803bff0021f4802e08002f5097248808403f8d000440806fe9006ce88064080009708002ab0ae60100620884cc007c04076400140810e2b000664804c2d861c0002089f800096100001d87a834808e5c590801f4450130002e080014b00cccc803808036d107410480b80804fcf00ca8c8018080acaf0002f480d4080044502a84480dc,
  0x8ad14f000040800c04fe98000c0801159047a10801008001f30b3130800e0474ac001208000a309eed0803008001c1017f90801e08009a300232c800669aa08004208006ad36ba64800a184c50002001e2900028129ae0006008016930172e08084080ba0d001518809811c638003a03f87c00b40800c41097dc48248080ac9d000d54803a08000c508002a10174490128020f6802b86c3448006c01ba1001e6080024108003cb0189bd004008190a3001a4c801e0804a87008028800804bb1800165dafa4002008dfec004208004d5019c58803c08058550007d080460800ed5061b0c800c080167500321c800cc1e474002c02d3dc005e0800ceb0218a080780800ed1031c5080f808001f300c1c08028055b9000500813f3f000410809408000350845e8801808003f507bbe880c00217080054080048b082530802008045c700fb90800a0800049080025911727d0030bb0b3c001e08fed3d0000608048,
  0x805077001a04801e862e00000e09391c004e3249580076080041b08eecc821e080a699004520803008004630800517009c4100180818dc9001eb0809a0800b3f0eca0c801a115168005a080292100142c8030083a48700016480160c7548004e11a20400b6b6f420021626a934008808aaa400bc035bb40256080024b451c8080183800003645c70800e0212fc002e080018516e25881400918c8000608028970a12fc801c08003738d1644801e0725e8001a0806fe300608c804e0800161193ac88016164e7400240c321c002c08019930039ec802e0d386000a8080403f001cb0801486f43800b4080006b053b0080220272340026080020900c490868e08037a900f9848074477ac400120800f29005818800c080029500d9f0807e1216b4000406222c001838271c00960801cb7009ff08002080055d06d45c8054098141100001c80580801b3100b46c801a,
  0x8001eb31e15081640800eb70096e8829a078f64027a080040f033c00809c021c7800bcb74450008e08002770ddcac8002021fb0004621e22c003805c5f4002e05cb38000608000e3020d3c806604e600010a081bceb0005a480100803707001a34802408072d70003fc800e02f2b8002208035a10035dc8092080019101120080f608036b902353c81fe478808001e08033f10018ec80460800cb3022830802c0800ceb1ff3b8806c08003df027ee0808206c0e401646289ac01cc3d82dc000202db18001c82b480000c05bd88003e08013371b6e3c801c07a79c00d201e2d000260803ba7009f64801608000fb01f608800e0801723000fa480302e762c00a60800223007d108048170ac0001408000950187b88076080026b2de60480240a97dc02ca080085304005080a208000b3098cc4812e37d4b0001e08003a9018b0c801616ffc80006,
  0x38af1c002e1736e8002c080125f003ad080168cb68c00f00801ce112284480240803e4100191480dab470e8016c5379f000c0080003dd3e1b080260811bfd0000d480b235340002b208b4cd10000b480e0080c2770062bc80100e68d4000859df4c0028071d3c0036080346d03837080240842b8003e080adf900427c801c0a01c4003211c0f00006080055d08486c80400800c9d00471c805c5f977c00302d97940018080095901ef34804e387b6000700800e210194408050080bcab00766082080800d550095d0809e080db8f002e0481de0820a5b0000d8818202be04005a2550a000cc080047f0366f880522bf674005c0801ae30435d480420968a801a81763e80002080017f09fc6480221b753000020800a9300ba7c800a087a6a10000788012081bfa700024c803808020b110172c800406906c0018cfa53c00061e98a00078,
  0x80d03d002144813808007b5006c2c8028051354003209191ef000010808221222c00ba080b50f00034880a4234fd003060b89e4022c0801591004b6c800604db2000182ba8b0001407bd580022025be4002c02bd5c0010023a9c00660800209126240801e1b31a400a803e0dc000e33a85800a2728c6c003015e9d4004cb9badc03a40cf83c00ac818d9c001e08001afd0a280803c0801499000be88002080da51002ca48006083db5f0000c880120eed3c001016f614000e085654300012880640800e1d0104708032080353b000b8c802e3e2a70001201f29c0026113320048611b3dc009008010a5006e6c801e08082490002788024183d900016080320900198c803e1a4308001608002c514e29c80180280bc001a080005908000650e4249003602164400160b2b60004e080094f9848dc80e0,
  0x8016e10020b0800a082f537000054800e080b33f00c160807c0800f430030188008aa51180030080045d9e2178800618659c001e081f2e50004f080460281ac00b462be9c00260951b00058081a8a5000b40804401c468003ccc9740002a08012c106a2d4804608005cf03e76080441660b8007e0376940028084470700009c805608004430a92e0800c823298000c10ee50004c5716380084080008912b250814608202c700109c81420800e3b1b8280804a091a793000034801808007094cc3b480600803eb900047c8004080772d000b64806e0800239008dc8800c373c000054086b5803ac0804ed103b4008204596d48001208001df5e81ec800e0800119c477f8800a7d1024002a062af000800800ae70042b0809c10a91800163a3f2c00a80ab703900000c800c080095953352c8012080a1ad0007e0802c0842127000068801e0a3de40030164edc00fc,
  0x800b6f015e1c80141ecf74001608001c9d40b088068c44188003c0800e8700517080900827635000070800617572c01da080138114581083a88f9020000a08022f7002fac800c08005810c3a8c80786ed4bc00e6264008006c08050fb0018e08070080004f080020b0bf7c1006c09e6319000018810808008f90828d8806c0800f533af980800e0cc874006447bcbc003608040bd02ee90801808038ff052e0080660f2004003818430400167b56b800482774b80006093864000c8dd0a400f0080071f9cc8348006060498000210ccdc0084067fcc001e0801ef70007708006d400d4003c3eb97c008806be1403421be4a801fe01e0e400140813f27000ee4839aadbec0000241d68c0006a906d0000c0803c43001018808e2d0c0c0024080949700125480140808c3900255480180ddce4006403117c0002,
  0x80131928406c80be8bf9380090080064133ec28844c08000bf016870800c2d4498001c2ef44000020800071080018d0652fd0016072e10000c0d5438002c1f4060001608001bb040e84801808012b50fd8b4803002ef5c0002080472f005c2080765a879c000613e49800240247e0005a0802e85000774803218cae80030080110b1a9b588012a77d1c0018080025902cc5c8072080016738161080c402f4d80492080243d026f64832a100bf000081bc4a0008e080058f003a8c8036200dd8001808006d34ba54880140800fb300ad00802a0881e7d00002c805e084c7a100003080aab46d840018c6da14001c5df1ec001e9d375800360838053000054800e08066d1000cb08096090e689000034804823b694001e16fd7800ae8f2004009608002a506b0908040970710008c08006b9744c98809a03a3140012100002fdb0600802a,
  0x8016251c575081803379b002840804807003c38805e080094f03e604801408012af0032e48024220ebc000408019b1016c44800608ef61700001880201237e800160866bf5000054801a1d3408001608001e79a0d1c8012080006d08007d3032ce9003e08033eb01f414800a0809e470062e8809ec6a6cc0090132c64038a084f84100009880de1d1f8c02be0800b3f0137c0803a7f5c9c00300800de5050c6480660bf2200012080b7a90001bc800c08001fd00e8bc805020e48c0022092e800008080af75000950803c080016103a948800a08052e5005ebc80a8080007f080028118333d0020080006d08000970ab255000a0876da10000c08012080363b0022ec80869dc370004c978fd8001806d0c8001e0800043080018d051655001451749c008a080427d01a2308016c74d6c001a0803aa9009470809a26c6dc006c2c6b1401d6058da802c29aa8a40006080add50001c880088243d8002a,
  0x85c77300003c821608007cf009e40816e080210d0047f4801436958400900806b870013b480a60800fa10013b08014091528003016287800604f4b4800a00801e890100c8800872983800fc0800c250050c0805808003b3048c30803808000e5059da08022080a17500105c80b6080189b00c07080a0039ed002a24fb5fc000636b920005e0a0f46100000c801a080058f4cbb5080640239e80008383818003a0800cbb001b6c802a080244307da308008080017b08354081fc0861b9500004880fe08001f791e70c812c0811a730003a4800ac24d20000214ce4c007c08002cf010434802a0f82500036023c040060080ce650042cc8078081cb0700030c804408014a1319d5c80f008012b300120482043b53f40042081a2bd000280806415853800fc08010c9019ec0807a0362ec004c080a4d1002d3c8066257d78003807bf5800a60a9354900000c803206fe48004c,
  0x458ee0003236b474010e08006170074e0800a0f4a4c002c060b54008802268c001208005c9be3b0080060802c39009e04804e0801bc50fcc78801208015c10097a4801e08001b100b748803e0801a350037fc8084b78684004e081375300090880d0338da801e0080019104db9881d408001253be7108042084ad9d0000e4815808003130076c48006bf9c90009008000590c877080c40409c8004208003a9005e74810e0435a8003c036330000e080c6a100014c804ea5cb08000c0800a6f001f00807c0800137024df8803e08015cd2464f480b20526f800020800bdd00c01c80840815ea70032d4803c08003597605dc801e3a16a800be926ba403440807b1d002624800a09000fd0000308042ab87e400245713a40008d3f49c002e46cd8801f408011a7032ab080060808441001f548012059300000a024024000e0800529080064d00349100127c72fc00a0,
  0x25208005e08083cb004dc4800208030cb0019a880402d02e80038026788006a0819cc3000ce480720804bcb00aa7080780836b9900054080422e002c001e08001a53fcf008066c8520c00320222d0000a082483b00006c802a08023ef03c678802608016e1004d8481ba08005a70073088008080095f002bd88084080446f002e70801008049df00ba90803008002f91570b080c0080144d003b10805a0804fa9003bc4805c08006fd007e1c803a08007450101d080368295b400e40801c330bb4dc801e0800a810015c0800c097f08008a098d9c0062080139f00569080d67f9ee402c40801e25061f7480969d29f00020080028d080032b00a25100420809d970014148072080219700927880720800fb3428d74804c0800b0313d8d48096037da000080736100096080089b01ae0480780800d01110d44800c02b3ac00303185b4000c0801a170036dc800a08000ad06a8308086080165508b51c80061026f8004c,
  0x1b1d800b803f9d8016e01c7ac0036881d90000e04ea2400307f3834000c08714af0000d4803a0823e2d000bb88108080486b0022f8831e05475c01a4080e2f3002b7480320804a8f000350802a0803f3b04a47c801223342800780f0b48002a080813b01774c803019d11c003c08176890000ac80160873dd700015080261210dc0016080106912f1c8802c612140007e1fd62c00d071115c0008777bbc008a5e5800006408004c1007728809808bf15f000028808265087400181ad57c0050081d08f0003948006147d78001c048a5000563615ac00120800a1f0027a0803a0802b6d0795cc802008038d5002494802a058ce8003c0800e575898e0846e5f9c0c00fc0800cc7010a5480220857799000048803cc78570001808030d100ace0801a0801613050f44809c1234640096080127d00147880b4080016700f0a080e4,
  0x807ba900c978848208002a1a216dc8042080f341000c70804e06166c002e0801faf028f98806e08926c00a036dbcc002c0f6e7400280800abd55ce24804442b83c002803cce400300741fc00507cc27400340809efb001af4803c040fec03381a3cd400180886fc3000034801e0804ad501ba6080700972c00048080091d00a17080120800dc9129d14800c0806d99001e0c802a4511a0002608040b700095c80e4083054002a082bf690004e880660801bc5015794801c24fc3c0008082112d00008c80d025eda400c26c6a0004bc0f7858001e08020b900073480580384fc00320b2f6a1000008801c080092521b10080260803a1f00691c800a0800223016020800206118400401d8e84008a0800eb70f0a68800c120870006c0831f39000048805616fb64002a83e988000c0815dd9000100807008001fd5bb5a0803c1159980050,
  0x306d20001e18572400ce0800dcd0045c88030081511300017880703ba6a80012080295d0011f4801208004cd0034808084080edd9005148803c08000130fd800c0740814f470030c8813208bb3400f0080163900fe14802e0813451000ac880020809bbd0012f48058080560b000474807a08304cd0001f080306cceb000640822aa70010688030081cf5d000fa8808c1dcab0000c2860b800700800a7b0173888024100003d080004906be5100d81353c000ce082a5ed00008c810c488d24000c28000055e656c808c01c4440022360738018e744004004e08000b501eaa081ae1fd04c019a0802ed3000eb08022051dbc00300806f8501605c8006087589900006080920801021001a8480b408011591723dc803c0802cdb00064c80720801afb003ab8800a063fe4007a055690012401b3a800a2080290501e42c80061360c80002080010701a954802a080138b01ba4080360c7904002e,
  0x80410b000c14803c7a55dc004008001d3ca74e4803e080060700345880344d89e00092b20d24016ea15420002e0801e2f052c74803e0800a210169e88088085d71b0002b8805c01f400007608012730130bc8014080158f02395484da08008db0daae880fc0805815009140809c25fa7800281ef82800020810f37001a54803a03b1c0002408006df00838880120800ed5002dcc802a08008e1001c8080360856e5d0000548018af467c0006048c78003c0845a0002004e160000a04b30c00542fb1f400cc08013370014ac800c10f644017a05a5400054081de9f000cd8801208794d100012c802032087c00940809a8b004d1c80120803835001788802408341d500006080140a9978001e0813b610002fc80120821eb900024880100833acf0000d8804808000290b0928803608390401260800edb59dbd0816a606a6c02dc03939400dc080004708005d103af150006,
  0xb96b740074061f04000c0800d3d00be3c800c41a89c004807ed54000602e9a000c00800bb703df60803c0b1a50f000008858210161400580803551001b6c804845995400328d4e40000c41123800100801dc501a0b8800e01d7bc00220801c9902a61880200802ab90345f8801808305450006f880580800581006198804e0801a2115cc3c802a3316380044a83130000a080121f004164805a07af58005c0808ed3001b10806a85e144003210d7c8003c0800ce3009820805e080030519a37c80060800133017448806e0800449b320c4809a08053802c4080003d080006504fb01002c0e01f800a00535f8038a04275c005020addc0036080033d007598803008001c1011b2880fc2922100018080017508002ef02b1c10022080016100a374805015c17c0034115c2c00da08006c551ca40801c1c38d8001804da48003c0e7c600032,
  0x258000054080010f19ef78803c080142f003420800e080269f0042dc807c08b8b40008080359902425c8028080120d0421bc801e574770000c08000bf01ff088030080051b1bcc18804e080576d0073bc807401f774011808028750008dc81c208007ed1a2380801e086bd1300020482100ae2c4000208013ff016a20807e01adc4001e08024d7054448801e03c67c0028044bec002c22706c0076081fcff000108801e591a44004408007d301b5bc81e4080ed5b00219c808c045134004e080092b0235e8800a024e0400c85a9f34001208007f7004b50803a16374c01c41043d401bcb0293c007e080227f02cba08004033a0800140a2f6a9000010809a01edec011a081bb83000618800c080074f0058508012081e2d100021c8084080114504c56c81100800277075f14804c01bd8c001e3c00f0004e0800c0700a0a4803e08006fd1b7da8801c0800cf70676808036,
  0x921b800064080013300cd9880ba080277308eb3c808ca5929c034c0800be1046a34800c08092410089348056070210000a0cc36c003c0800cb32ea8748026081da6100015880be05297402e84b7be401040802f45029c14803c080e1ad00445480780781b4005208019790012a8801a080015d00f35c801208016db054dc0802a3b6d5c006410764c0014117de4002a08077ad00ddf880240414e0000603a3dc001030c3840054080040f850a648044080159b000b9c804e0366c8007c71c130007e97c7640008080064701526c802e080f21d005148802602f20c013c08001150dbcb4803836c94c01e40ac494004a15ee2800100822d1b0004f8802a0800655012804800e0225f8009a06c054008608017c9002f788102080b8cd008f5c815c0800a63202a5c81865557a0000c0829c45000578802a08086c5001ebc80060800ed102b8e88034,
  0xd93ac040c080007105d3cc8032080015b08008ef00d8690016080006708000830f85750014094faa700002c80248324a4004688ba50002c080565f00d738802a04a194000607c498001608029d50d2aa4801a08084f1000ba88022307404002a080154312ff00801e08024fb00950481460800b6f0100b8806c09a960000c08003d1004628809402b0e002a2080076d08810c800c08000ad0725548010080467b000dd480180800c9500417c805408006070027e480ea0cdd58035408d3d23000030818c080035f03fc788054080015d08002330ccd510056080a757001004800c127ebc00341556ac002c08a194000408020fb0f7b9c807e0800107019c68800e0255c4004e069d700012095e97500001c80220807fcd00676880260800683936ee4804808012370057c4809602672002a608051f500141480ac1feeac001e080008b080025f0381010014082e84f000058802a0805c890006ec80720802069000e20802208010b1192ec4806e,
  0x785058007e0809575000cfc805a0279780020080453101ddf8802a309c94002e0809eb3002448805c080109d04dbc0806408007c31ce73880d403497000420803a27005ffc80a6080c3bf00018081644446e8039027ab880078435a48000c0800a6349d8f0801c083f637000408800608004439c1a648054429774004e091a28006c0800eb701d7f0806e099a3c007012c6cc0048071ba4002a9cd4d0004ecd6a4c00bc7f36040082706cc8007a081339100407c800c04ba84009c08a3f401741373bc002e0814cc90001b0804808008f91cd9a0801408219fb00075880160c756c00300b2a3400f2184eb8002808000c5071a78809e09339eb000014801c0800eb9005bd484b017f10c000c08007db01e2948008080020b01aaec80700cde24000e0807939001280800a89a414000e0801349006bf08060080959b005390801e,
  0x89780000c0833eab0005688024082c72b0000a08090080009508000fb034101000407b918000c08002f507dfa0801e08001071c5084806e0588b800b40cd5a001c20800d2d00ace482e608001153fc3f0815020df90020a0800989032d84800816276c0010080025902dbc4805608001d316af80803037f9a0007008000c18424c080120802a650245c4801a071008001e080007f02d73c807c08002e380a95480240363cc003c0809a610019d480bac4ab8000500801bf7003b6080160800449024174800201fd50003c080139f0016b88004397a70000e02fb1c003a17aa2000fe4013a4048408003d109c6e480120331c8003208022210010fc80d20456b001ba07a72400260896cf700007080ac08004a300a1b8800808003970071688072070de40070080005302cf9480300800d3f27a02c80140aeb2c00c60801835236b30802a08003550e93fc8034b9d504004e,
  0x16581c01be1994680094021b400038413c9000a2080bf3900035c801608392d1000120801a96f63400281857b400662348d0016a08079f700056c81c001c1c40246080ed1f000db080667f3b0c0056080021d31bd488034d3d730001a056774001686b7d0004a4cd22400220800af110d568800c6cb100003c08055b700949880540809cd700336080269d00cc00120e94d0001808000e5092740805a12130c00460822d090006008006082a2590000b4808c0806187004eac801e0b6620000c08002f50cd68880161bc83400500801655289b9483000800c9100235481de080013703de00825a01a44c0178080526d008c1c800e080008313b1c0802a189f2c000a0674e800420848c6700003c804a08033cb0041c080040800905942018805008099cd000f08800a08088d30020c4801401d92c002e0b1480006008008f575d1408020,
  0x1b8dc00ae087f18000808017b30027f8804c08005b3004230805a3861cc001e0812efb000360800ecdc06400de52bb0803d202618c001c119784008a080094905a918805a0801a2304f4f48014080153d05c48c801e08062210144408024080058f817898804e0807703001b748060084eb2d0000f480be0803d7303e460801a0802b690169648018099a85d00001c800408000df080059f01ffd500304cb60c002c0806367003e54812a0803fe90003d880de03f834005a07ce7800387712f8001c08006530047d080ea149b7400ec3368fc009a08000bf08001c10336f100e4083145d0008e8804e080c56b00069c81c404e32c00902a3754008208000ef08001f7040aa101501e0f00000e4005340088080006706c1ec80140805c7d003214800c084c92700004480ba063260010808083a700d5b0803cddc5180024081474f000290802e917dcc004a0255e000340ef538008a,
  0x956d800663c937c00040801c3d081cb480060a34b80018080158f0c2028804a081202b0006d4800c942b74001c094d4e700000c800c01a01c000e36d700001816a890001c0801b370246a8803e0802327068764803027dd14010e08019db018e208070a4544000020801ec5139ff480b462e7fc001c06216c0512080101f573a28800a0800b6f001644806c080040908994c80209130fc004e3ec5d0003c614228009c080132d306e80805808cfd97000030807a080128f002084800a080fc59002a188044080107b00e8c0800c0d52d800220800565199fbc8068092201700002c801c125ebc001804b1d4000608023a70097e080780bc6100098077f80007e0808f4b00034c802208019310230408012080007101faf48018080011500dcbc81f40805e7300ae2c80880ac8b4000209bd175000010801c080007f049458805c0801e25004000803002ab200046,
  0x8001371214d08020080064100acd0801808094b5000b80801e5b012c001002ccf40036082df0b00013880440804f63010b10801e0801f9900b434800608057ef00047880d8085425f000238812c080fbb10043a08004080125f00cdf8802004463800400800755003cd880f676ec24033e080116f0019f08426080713300040c803a08002951fc4d080540947e8001216eb7c00380800e87002b7c802805b2cc002a0813b8f0002d0800c0b60b80008153bc80018080093515cad8809a0804801001074804a08095e3000290800608001c108007d30090bd000a0801fff0027f0805a080002b08000a7063a8d403e05cda0001c081047b00094880320800b8917bd9c80340800f0d046dac80300805fc500e73c802a08039ef008ef8805c037510007608020b1059a9c8008d4ae8c004808007cf00224c8082080032ba428608276bf9d840230080574d03014c83cc15ae4400a00800a810062dc80480801229004e9c8012085d6370000d88050,
  0xf7f94001c0807f390027b480420800dab06db30822a080071f0029b482be080139d001900801608326b700005480bc08c7d1500001481380801a2d01ec348016083ad2f0000c0800608010a509c84c804e023d78002408012b3002910805608229130002bc80de01fbc8000c028810003a616bb400ba0801a170284b8800cce06d0002608009e34811e48024b24aa4005e061200004233f30c004a0817aef000ab880220800b997f8cfc80a208093e5003720805a02e6ec004e040110002a080150b0071dc8036022e30011c080c9cb001118815a0800fa3118b9c81aa08021730e18d080f0067b30017a08108c10011f4801a0800647002e888022794cac00200c90d400545a8644000c0800685002d8c81c2080050b17f5c0815408003d15ae808808420ae70002a30686400120803d2d018528806208000e329ec6c80180eaa3c003cb2c61c003c0801e2f0481b48022,
  0x80481d0019bc8032039f98005e03b0040014039dac01780a83fc001e08006d30ee9c880380a32651000008804e08337db00040c82880800f29051784825608016390131d08038080040700436080040808a41000468801a080349d01d3b4801208015b50eef40801c0801c09020e68807808000672370a8803c106260013e17fe2c00b6080215900336881c60804ea1017f1c80060a8660011c080063d0050d8803a68e3ec006e6a7678003a087a7d700003c807a428770003a080e33b0040ec801e080000b155b80806c080010f01a358804a14089c0064080014b08004b100afbd0060080e801001c4480b064537c01c80803e090006a482382aa11c000e080011b08001bb079ed1006c86f3080012072f5c0034020454001e0348f0000c0809d310006a880c003fa3800067f227c0080042bd4005e08284e10000908110080092307a8d080121f111c00f6080003d22dc20802a,
  0x80bafd0018dc80420800e8f001f10802a0800fb5001e1480b408003470095ec803c01c3cc028e12cd00000619526c02be16db8802a00b43bb500000880060800833001b44802801d0c400120803e630011b8806009920290000188030080006d1580e8803eafd22400109651cc000c3c1c7400960829233000918802035f96800ba45ebc4007003e28c00264c0478003a080061f002ed4800c08103f9000a14801808380cf0002648092647b48008290fc5401b232a85000463724d40038081357d00035c80b2090aa550000308006080743f0081e483980803e050007fc805a0903400042080020ba9ee6c808208550e5000078803c08001510bbbc08012080230b0a68b4807a1614f800161de46400506bed8c000a08002d7004f98801260b9f400020847d0d0001608010080009702eb00801409e0c0100000880100478f8000608112390024548030,
  0x1ed0bc005a092532f000030802a16b24c00ba02587800b60919f2f00001c806c02acec02b0179e44021c08003717f65248020080c88d0035fc805808025430006e4801405b894001802b1b400280444fc02be080122b002c5880a4246ef00010083c5c900015080680800905007880801608002a5428de480b6082463d0001888058034f080018080152900a368800e08a170b00001c8048080061f002b84800a080040f007f08800c0e47b0002a0800a8b019c14809c080524b00f2948002080a52b0010a0811a0445540024028b0400721aad400058080570b002c7080ce080078d056764818a0803dc9044be0821008070c70012c0814a0802bbd0a233c8026080009d0c32e08028080535d005e50801e0814a95000ccc804a87d240001c0804b070270d880500d62b800b20805dad00060c801e36e568002408002413d2900804297c41c002c080033b00aedc80421972600066,
  0x80010d01b46c8046080a17d0027788008387758005a62f75c00f0a62f4c006408084f1001bb48038207154003628228000281cedb0001e0800b29003474800c0800e3b12c204802608001c9080037301eb31007e2fc03c012c08002d71837ac806408025270043a480180858240008080030109ccac8046080671f00b658800e322d2c004ccf45cc000e082662100068880040802ac5000ed0801808001b1ac2120802a0809a130017948096032ca00014080350908b0488724084e23900021080120e95d4000e08011f50726b0804008006a1003e1080140a083800dc08002a508006790061510060080f0470021f0804a0806f530022e480b808003df0087e4803c09717c001a0800d815253e0800a0850fbf0002f4801a080268f0097a8801e0800e09553dbc802e080a2310003c0802c266be80060080085927cec8803a08002f598a5f4800608001a3093e288024080766f0005a0806208009f70071ec807808027a70139248004,
  0x858f0f0000a8800c0294f000668daecc003c0802947031f2c80b0092f3c01d8080078b03834c8066080150502ddb0800608001b1080020b0200050020080026b41da34802a11ef10003a080002908007c9074d25006608080e10014d0805c0746d8001e080541902ad7c807e47cd400030080046997c6a0801659e2b4000c0818271000324801e080006d08002dd05d961011a3cc75c001403e374028e080018d08001c903e889027a02ba64001210815000800811407003f50802e57a884008c08b9b93000034813c080364f00326481ee94779800306f7aa8004e7271bc00ac10a76c004e08017b9001ba8801411e4f00018080026b02ac4080b808039a7060c30800c08000bf06a6f8803e0801d4b0e3fb4805211c2f8000804bff8002a555734003c84a8c4001c080033b06231c806037875c005008009070b16dc81ba080049d0ebb90817c8e073800be080069d3388448374,
  0x26a56400180800125aefbc480265ae5100168353cc0004608024d7054bdc801e0802e07006c488026080866300686c800a0820cc3000138803c31a760003295dafc0016080014bb878b080300800a7519fc50800c0874bdb00007880180e2ae8002c2003b00036085c84900005c819608021d70073688144253a10007e0a506c03244bb544000c5b446c0006080f2690045d8804a0d3b7400122ea9b0001c04df580026080c371003e74822c08002ef03f45c805608000ef0639e880b80b8728000e29b20400960803865010ff0801808022850048e080120800a4900602c800a080c77f000168803001acb8001408fa71b000020802a080b25b003bec801e080013903ba1080a208007b508cb0c8148080074b002db482a80571fc013e0fef50005ad73ccc003465985c006e0800de7098af8800a0800c9501f98c802602def8000a08045f500255c801e,
  0x53cd00056081b70d000b0c8082057840003614672400aa0812ea5002000801e0806fd3000ca48024d8cf8c017e080207701248080500bb4e000300801f4906b480810e080103900519480480800137035d048046082de8004e04abec001802379c004e058f2000a4085d667000068801c080151f00fc6080200a21600078021c70002408007c3009da88076082bee30004bc8042080236b0ad898809c08001d3330540802a08001a50698948296080320900254082e008002650c4e0080ea03e4e40054078d8c00ba080020b683c70801ea70b74004a0806b2d0004408018084d4530003508010080029300e610800208079d500814c80340274740008080acf700391c803c08009eb046604800c084231900013c804e2136f8001808000ef01ee18801c0802d43001aa080240801ab900415880180766c8007a064b7408460353c8000c080205f01bd90801c0829d07000b588006,
  0x26e2c003c08010a502ed64803c0f07d4001eb6d558001e0803aeb00c72c807e080811d0005408026080048b033ebc8078080038f5149fc800a0403b0009c08016eb208f38801e080059905be248036045d5000a20800e7519ba1480ba037938001e0804c55004c2c80660808c0b001dd0800c08006fb01c4b880066bd294002a08bc81f0000188080315a8800be704e140032080103f20b0488022021b64003c0810f7300057c803c08000a3080012501bd450036981c18003c07e8a000240800b23019728802408002dd4a12d080264255ac007e38fa080012024adc04bc083ae8b00004c8058081b775001c4480420867583000138803215ae5c002808057e5001ac4807274292000140809a6100afd8803005a7580028080025f24349880320827043000d84809a08015cd003b7080a419961800ac08041e70310b080300817983001d70809c08013ff0011e882ba08dc12f000044800a,
  0x80312d0369c0800e0aeb9c004e08006f70d6c78802a10873c00220800265048690800e0995b4009631f598001e1bd4cc00b20800acf089508802a9d0884004e2699b800540810da700057080c670b9540276276a38018e08084110003348040080295d0005f4804426993c004826678c007605080801208286d8007a08082090059b480d00801fe1002c4c8014080015d10b364803c1117b4000a0801073003570804417f15800340803b45023460803e040f0c012a38991001040889c8f00002880ca0800fe952332c800601ca5800560801d1b00b62c804201fec8000c0805147012be080240815df7001cd8800abd2ab40036bcadf8017008017e9168668830035c9c800f6080221b00815c801e080cd490089b0800405cef80032465d1c001608043e7003c7880369f9dd400260800053055900800c0347680022,
  0xb53bc014c03e2fc01b65192e0004e0805cf902173c803a0823f830003f08048080307902db4080782a5df0003008000ad858e1080200802c390117b080580801951000d80802c084cc91000178815404fc8000ce2ad4a400f4352e6c005608001b1014db08244aa1cd8002c0f593000280805aa9000ea0802008d15eb0000208042032a140064b2f9bc0302082818f0002308036023f2c0004071514006e02584000d85a1870002208006d344bcd48060080445300413481500801ecb03456c8068c42e24000a0802b8d0105a8803808010f1000f288012080fd6d000254805e905598000803c2a8000a08004cf08e1ac80662827c8008caabbb0001c0800773007698804a33ff1c004005673c003603394800de08019b50034d4804a03f69805dc098bf0008222d82c003c249d8c00ae2f2c38006c,
  0xc0e7600098080003d0800779057351005404d5d800820f048c004408276bf00081480d008008bf0f657c80c22745f8007209042ed00004c811a0800c0b3a070082ec03349800187cb2b8006608008210125648042080458f0005288008a2cb9800180754d80010080183b16dfe88002037bf400720801ab9015260801c08000df1961b880f20818f9b0000ec80406bcafc040ac470b0001c0806539004a888054042990003c08001af00d068801a08002a105233c800c06dad40048068d7c00460808ee700f03081fa0834dc01360811ddd001b30800808016f700c380807e0831c9100034c803a0800043076dd08038542e6000341c29d800180597a800ec464650005a3484c4004e080047f0e19a0802403a6e8001e048514002e080085d010e00806e0801051008ad480283f21cc0020040cac0006059ae8004018640800d2,
  0x80066500e32c80280b781c000808057b5000df4800c084239500005c80061c2fc800482adad8002e0802923000bac800e08000e308007d300ffe100240802011001cb8802a0800f4d57513480122ba860004c08001e71033c8803c080305b021210804a023fa4009a1f30980056a9d50400ea081f8c7000e68800c2a28f0002475429800ae82aad400dc080524300b60480d8080017b1a8c2c815e7541080004c22b60002c0803f59003268804208020e70dfc9c80b8b53a340104d2adec0004990a7400bc08c7f1900001480b2080a05b0002e8804a08039e500316c804204db9002ee0800493007acc80fc02bd2c00300809f3700863c80460804d41030090801810bf60009c080060d05f868807eb116bc00920802c930101a880040376800042080a1ed00099c800c080156700255c803e082c8e700060880040800167c93660806608072f500111c80b4080062f05e1dc80c6,
  0x807ced0150e4807a8ba998000a48204c000826a7340006080170f00f42880040830c77000540801a4ddfbc00fa08024d9001e18803c080b8c70070e080560802f8305bc0c8028467364001408001fd1b3bcc81260b94d0006c08128ff000338804284a484002808006fb0c8e2c8122080042d00cac080420801b59024e2c841a2d8df800b20822a270002c481d608012d1218dc88024080184d1095108028080008908004490517e1009008006170f4440800820431000040803a87061fc8800608000bf02c13c808a0800b65003708800c08117d100285080122832240024080006b094ddc804213f38000182b9230006c080222b03fb5880aa0800737008b7c8048080137b0022fc804e0802ddf000658807e08002c501181c800cb8fb1400400800e35006ad4806e31d348004608032ed0312fc813e164580023a67851c004e08000f108000fb01db5100d20868b2100003c84b008002cf197cc480b402afe4002c,
  0x320e8002c08001e708008f9009af100420804a3900074c806c02327c004808017e91f4c0c8004080009d0d47cc800608316930001b0801202615400140801a2300110c8076080686b00949880f00804d650044e8803e08060cd01252c82260801d99001dd080e408000c70800371022a89001208001751075bc81aa0805d6d000db0827608002f9058614804a14c6b000527ee0dc003e080325d003d30809408001a50bec08802c08002cf0123d080040c5c280002080049d00a5dc803408000e903570c805008003f109e5f4802a5e31c80132b70fd4000a080327b00591080440805873001bb880100800239039438801408012b9000f2080308fc3000030080244d005aa0802202973c0182082b37300020881723f348c04e008005bfd560cc80023dff90000c08001850607d8803a080072700d23c8026029ea80010024e58004e08161e70005048066080a02100075080120b7114000608003e50fa560803e081f145000cbc801c,
  0x80187f00bfa0806850b57000460816c4500042c802009205f30000148012080bd3500062080720458b4004e0803e870111208096047464052008113db0030cc82ee0c52f800241d6a9000384129a0001c083d78d000468800206c9f4000a080aefd00051080181394a0000e02a6940012a8aca0000c28c0d8002e0806449001a1c807a1606480022080032b080037100da1d00360804fff00aea8802a081c5c70003fc8032025490000c030508001005884800a20800c9d028dac8014080321d00948480300ccc745000004805a217f4800fc08002f501a720805461c5e801ae08001390236dc80080d20c400bad7a128024008044f90017188450166bf80034080022d09ebb0802a433e6c008a080012522be888084068ee000300b8ec000120f19a4000e0800fad37c100800a1c01640002a036a8007808037610052b88028,
  0x8002b301e26c808a0807b3b00224882dc0800a3d0417d080ea0807dcb000254801008018e500099c8030064704002404b774003c12900c00720844f8014c029900001c080075100217880360801b6b01bc848032083c9c1000568805a10a2e4001e0815f97000188803c08000d308001a31168310010083047f000450800c08016552b54f8801e08001511850c48026dd5150006425cc380002037d8400160800305007038802a0cf504007255fda0001852dfd00078080629b00a080803818ffd000220800dc701c6d480322b20b8008a0801f4b012c14808e080010700e0b8815ea4f60c02b20256d803ca08030d702deac8006080009501861880380262d8002e14f06400800480dc0004097014001a0800bcf005470803409da58002c0800b3f003050806008042e300037080580801b6500ad4080540814bb10026b8801208005cf012444805a08007575175c08090,
  0x800c2f5b7984802a08001cd107a9880483fbf08004e16d654000408000ad02765480362ce7e8004808004a3008d18809805189802467d1a3c00c416cfec00c20800b7b00386080f4207ac8003e080a88f002e048004d7883c00121a55f0000808000e50f6f4080283d6170001ea6ab4400260800dc70117c88046082be25000054802a080003b0630d880720800acf88cc5c80620422e0004e08dcc19000014808e0804cf303a4e8804e080183b0390e48186078f0000140800815009358801208022030025f4802e06541800800813811001da881840da07000a208008cb020064829a08001c10c5a48800608004cf10992c802612e38000c40804337000d68819208000c55eb474800e084cdbd000068806001cc78006604df8c00340e8b3c001ad5a430001c08959f5000018801a2b4e3c005e08005570171188164081938b0001a081f08fa0c00032,
  0x80a4f3000438807808024cd002d78800e08004ffa8e7dc80761d007000300de21000300800cc700fb10805603605c01e667eb480034027c3000300801d890199b0816208085e1000234800608000e9046e6080da080015d4327b480cc0801b231f6a7480302a6df4000a4048e0002a08002e702b62c802413c494001e0b34a800240ce340006c0bd378005c08024f700f350843203278c000a5704c80060080103d0240d880540477300006102b94000e0bf6680054139a0000d80a5165700001080ba083084004008001750895a4805c0801c3307abac805e08264a90000a8800e0806065001ef480600800fa30010fc802208c5f05000018805aabd0bc003c2e48ec000e0800f07018b80803a950c7c0036080014b08002f90779a1001e08000bf080042d01437d008a0806db7000e7080660800ffb0069e4821208005090112a081960800191172f14803c0803167019a648008,
  0x4e4fd4000808000ad070a448142060a08012e6c11cc009c08000c508001370407a5000a08014b120e4a0805008014e302d8c080160801e2f00750c8050c846ec004808031db006c048010080100f0012fc80962eabf800ea072084005a01c5900062086f821000044806a4ebd48005601c9f4035203ad88019a0283e4018c255314005a080094d05acf880a208000e51852ac801c0801675026a0c80260828c6d0000e08070080042d502f808048173550000c0377e8004208002b301a43c8018080135d003edc80128d6600000888b8500040080314b046110800e9db1cc005a20cde0002a09c5d4b000014807c02b17c011c0806a3d00475c8168076894000c796774007c0807e670001ec807208001df1644d88048082494d00007880120d2b4c00660242e8001804b6a8000808f1585000038801003dae8002a1dd7ec001e,
  0x81b97f0009fc80ae405ff000d81eebe0024608000c108004c103da7d004e0524e8000e0305bc000c080142100b014800602f788001e08005bf569924806c0a5cac002a470d1000a8033a00009a2c432402f6698660008e08022850b271c8042a4a84000140a3640b0000088054080092537f9d0807831f1800006030d1c002e181f6800082df278002a0802e850098748060080043f00b5f48028080b7d3009bdc805a6c255000202dfe90001e08130690003dc81320a58f002080800469d4a6008024080006508001016a270900ea082f78b000354800c080d2110001a4802608039a10045808054082df8f000058805808013bb006c48800208029a7004c648012080040f1f3600805a2e0c0c003a08003770ecb38828a2034dc011e35c5f80056080188f1ee3448028080008901d84480320802851002008801605520c0084080908b001884801a0229c00052,
  0x800527638240801c08009fd0bcc2880a208368950000e4805c080059300558480640803fdd002d2480060b5068002a08aa66f000084801e082983f0000a8806204b3ac00300dd83c01b00804453000d84837808005e70082cc81e03d4f6c002a08000490dc1e080340800ddb006438802446c4100002080763300033480701145ac007e0803aa9007fb080b02d1e70000605887c001c06078c0006244fe00006080069d011a6c802a08001b108002b306918100300808eab001fe080cc0801229117348801e08026530700ec8024080092500434480180812ac10000e4800608132f1000168802c080cdd900329080401000025215b50802408080ab00283880120701f40038225c74003c08001cd080021d030b1501fe0801b9100bd2080b40469b800340368d000840811eed000288800c08018130b0d30801e09ba6a900000c801a4a90c0007085f32000a808022b7005370814a01e4ec00861131500022,
  0x604c4006c4017d4003c1a876c003c08055e702d2b4803402e9d400aa080015d0bc6e080280863e0b00015080aa358984009411981400420874a7f0000308038080051500362080b2080476f0272ac801a496b38004608193b50002f4800208009a901538880400809b17002598800e080644f01548480240847b40040080254b005484801e08177010000a8806808020511410f880a80a45d801560807e9b00e234802e152490004808004c71249e0818e08047ed00057483bace9ef000101875f00038088f0000a0471fc000c854a630002e0802ec10004ec80200800455004c94800a7669800002085b44d00004c805e03bf40003c080012508006d901927900420f75240012080009708001a5020be10012b82fcc0012080016108001a30147d900180265f80006080335b0009cc8032db2f98008408000c742581080520800c9d0ab06c80a86f82a400300870543000024800e,
  0x8937c00300846cc00c06ef99400540ea3fc004a0364580028080147510e7c88024d01580005c28f258000408009259219c080680810b830017b080780817e7f00010080340801e95020d788122058d2c005eb4e3b80038080006108001331b8759003c01d29000708bf3b005d8080062b06812080100800fa7588000800e0a16a40048084ab0d0001f4801e080d04b0012e880345fee90004207cc8c003c080041900afbc800e0352d800100800df30adaa8800e631f4c001612d6b000800808acd00ca9080b20239c40080097d5c00480801127000fdc803408013ff0067bc803e08046cf0031b880be080058f002fc4809c08f91c0116083502100023880046d2b10006e555eb40016084ac5300004881b608006ad004b6c831208b2247000048800e08018070009d4808a039698003405a9c0007846f3b0000208000bf1aff0c80b4,
  0x8132e9001f9c800a0800cf101e7208002100006d3e79d48030046f5400283000003080004391e12d003c0dc5fc000e978458004c0802f5700180080de08053ab023424812e080161303099880700800529298758810a29854c01562d43e8004c08022f700ae308002080094327624480b208060d9000738806e08035d50059e48016080077986de408086087f51900001c805e08000c108002230418f9014c0804a5d0077608246081e15100032c80640802cef000804800c0800fd90df1ac800e0801d090664e88010080050b0044b8802c087448b00002080100360c00030c3d920001408008f50021b880640807af50048908078080135d03fa808128081fefb000290800a0202bc01b80d814c005a0800d1305c408804608009893fe70c812e2a1cf0000c0806aa300b908803a081272500056480d2080007f04236080e01d026003a208802930000748012331dd8002808375df0002b880440802803023aa0800a080062b00a974809608018670aa4608036,
  0x8170e7001da0803c208e48002c0800139ba9cb0807e3eee9400468e6c08001e100029500813c8018080031300b01c802401a9c4000e0800f17068e88803c03f8c00144081a60500222884e0080477100a4d8800a080944f00468c806208177610000e0805214ef74001402d44c003608018b9002e78800408000f10f8ee0805008001fd08003f100a24100281591b000200800b5101ecd0808e0806c9b000264803008000ef10674c804a08004ff0d11e080045c8d58003c2c7060002a16fecc008008098290010dc8022080970d00b77880560804e0b00994480160824e810006908018080013708001a5017581005601c0ac007619f3c8000e075e240406080006b080035b052a4102900802a6b003860803408003130107e880862688a4011e03f750005472397800080803b39053d988010125da8006e08006d900269c80180845c470004e4803a032c58004a047cb400dc0800c95015fb4802c,
  0x80017500b2808050081702d002b60840c053a48002008b6593000038802a080155f2f34148006037ca80030083d66d000068805a034dec00220342900012081066d0001a4801406fc5c00960802831016b9880164b89dc00420800293016ba8802a08023510245f48098444d1c010c14ba04008a08005fb01636880920800f7f0014bc80764e0b280146bdc92c009a080281f0010c880a2233e74001a080289700131080726c2a94004c38e2e400960800eef00cbe882120464ec02fa0498b000b40c306800846a0a80005e080075104920c802a0cd9b000140f296800ac08049730006f080080803bb9057da0801c04bee80024080a897000420802c0422680066081112b0001f480760800b5d06b1f0815808034690192a0803a08005f324dbb4800e627250003601cacc001e74594800640817ae90002a0805a081921100015c8006,
  0x800fb500a068807e080006180a1448032c867f8000601e99400060800c110026c0803007fae0001e24dec400465ea8c8002c9451c000060fdae40066081063900084880221071fc004202922000320265fc00340800d55002acc803c0800943028944802608005151100308082080083f00c954801801dd540036080201b001e30802a0804f3f0004ec819a0800137080015b0376b9036a0864cb10001bc80bc082b9a9000bbc826208a2d8b000018809608009f700498c805a08007ed00f97880480800e2126fb98800e08053fb022f3c800a0329e8001e08014cb012dec805a79d9b8006e0bd8da5000004802e080166f005c108008bb3580001e080006d0a10ec80101b4bb400240805fa10057fc805611bf7000580800a8b0040808056080035f13316c800a0800a133ad9408032327cac001e080010d45b7e080b40db068013c08002ab040ec080de08046e5015c54814c1680bc0136,
  0x8001bb00d1b0800a05ace400a211950800f608001510533dc8042080006b07e648805a08030c70248f4802c080074501335480160803a2702fdf080802afb9000100806607000d50802c0435880054080042783fff0800c048ae800040a4550001408009fd011348801e09538c00962140c0058c0810505002b68801ecdaea40036080112d067c808026158aec00160202c8004e1e4e84001e08016450fd2f0805408c1f1f000048800809af2800120841ff900008c805a0800b573a71e080220b568c002c4eec8400100809ebd001134803608000613442f8800209d8ea100001480186c6ecc0064081e1bb0015fc80a4084c6b1000074802a08008a5014e6080ae26c74c013c08003770075e4800e080062f8466d0802e080801500bcac85ae066218002e0834de900038480329d31680016080120d00258c806e082790003c987f28000c3206200094,
  0x8ac54009212ba7001f0080068507ef90816808000e53fe1c080680813c970003b0802219812c003808d1c4000409772ab00000c8132156f9000540805aef00049880aa08185e90001948078080139f000cf480ba083091900007081787f53000062cc654400049d893c004208018b903f510800608003c7035394800608001374790288050080048144c488800c0eb6a00120022e200342080239505f2c4828e080021d06610080046cd6c800063661bc000c0800161226b54804e085f28d0000d8801e080922f000aa480060d8e100068080015102156080a01a20e001dc623558006c0fb470002e080ee190005f48018083e8310001d480080bd524000a08001ebd7e1a080182500b00090080011b02fe5080020805827022ed48012c210e800280c35b8009c08183bb000de0808c5e344804b0080025f014638804c0240900030080178d013d108110,
  0x19dca0005c72011802b8080033508f6f8809a080040f00ea3c802008008f90147ec808808305dd000564800c0808c27009b34807e080004f08000ef08b9e1000e0e59cc0114457a0c0006080121d001e108078223e200022ca6194001a0801aad000968800a080217d00332480120b217000068e041c008c9f41cc000a081a0a1000af88056081039f00041c813c081052f0030fc82b2081f26d000c30800c0a984800e4ac0e9002640277f8001e080715d0034ec8048080097756a87c808c01a6d400280801f9d0020f480080800de700230c8034080033752b5c480b0080f4550002bc80667260b000d00815f6b0002d0801e0803b1b0189fc80087b9f4c001008004e10a16048026080139305c018803008001b1080022301b4b9000c0801d411408608042080735b0005e48048080025103cc4480360806b5f0018a0802e5cd474014008061f100399481a80890d51000024802c0807075001e1c80420800449361fd88022,
  0x83d6e400140800a8100c3a480280802b97000fcc8090080118d0021248006082b87d00055880b60af5dc003c081799b000d84801e0802af1000b1881b6080eabb000e448004080125f028d948006080040f05491880060888cc007808028db003aa4809c0e2eb400e60800a31005528801c08104cb0018c080a40b6ee81000008806c1c2320010e080ad6500035c81900680c40018081f79b00009c81d4080d94f00252c8084080012508001a503468d001a097810001e069e2400840585dc006604ce400058081b0dd00117080021ff6dc00280a8112f00000c801408002c5031fb4803a0e8b60001408009f740ea78801c02bd40005008001af0087a080340800ab513804880d408007730f03b083ba18ddbc007c038f4c010422d8cc00c40812e23000174809808338f90004248046406578005c080044325c520802e02618400fc05e0ec004419b3ac001007cf140042,
  0x85dc4f000068809c08176d70001a080520841fdb0000b480fe080078b0c68c0805a08385eb00050c8022080058f005148839208134810005248066080244d0007d88054181610000c03e0a8000c0cd300000608003d184686c80dc23be540078081d07100087c805408002a501a6ac801e080775f019308801204601400020842c6d000040802a5b88b400460839899000060802c080db8f00017880ac08004070130b080660804be90043ec80200814c9b000a848064b150f4004404eeec00288ff094008001b10c004e1cdb880016080031d1310648008d90de400280802b31000f24802408a56400f608000d3320d4882ac08a7419000030800808004090073c080423c9fa400240808d79001604806a0807e6b000960836ec663f4004c335cc4010406c49c0006091c797000028801201baac0016080260b00322880440b74c000041edd580062127b2c001c,
  0x98f1c0009e0803bff007d74801008005ad00435c803208006f1011c00802486cc9800188984f800b81db5a8002403d8900014080a29500033880180804a390003888022080508300087c80440802185003d04802a527338009c1b9ce0000a0802c6900ae3c809208064ab017248824a0802a55011db4800e344c78004e1c09cc005a01f2c80028db4b7800500810661003c8880100800e2f6f004880020806283024e3c80900803d73006c1482c408006b900254c822c0a286b900000c802a987d8000140f683800181cead8002e10b7ec000c5e044c000c121b0c0006175110004e0802135002d24805408044bd01a22c807e08c225100003080388bfae000720800301033c148036080189b00511080d0080006b080010d046b91016273713c00c60800329011fa080505800002d38f82c04e0803bf5020ef4800a0465f0000e08455e100003480360801f9d005a588018,
  0x11eb8400181e075c000e01b538012cb610e000120374ec004608001392dfff0804a342ff40004080a81d00024c80202ba3cc002a0804135006bc0803a033d7400143129140070130134003008011e7003c3c840a08327d3000650802e70f65c00541084a4008a020778006e04129c0028080cf6100024c80bc082d4bd0007e480588b434c005008009ef10793c807e08001cd013d48820202889c00ea085b0ed000210803e37507c0036080121f010d68802a08015f700247c801c084991300033c80200800f7f11669c800404c8fc0056085bddb0001b880a80812e2700320880100808df70001f8801405cf90000403e29800060819d290000e4811c0800565008374806606c18800845c7cb00034080078d3dbd088240080004f1f015880b4101d00051601ead4003864f0040024791f24002808011c539fe348006,
  0x8093b500c1ec802008099cb00391c807624bc5804a02467580064080029334ffe0803c08004090268c880f0176c58016e0801367028bfc80420745f800127c253400aa067a30000c080d7210002688046067224005408009594770b4809208d6c0d000080804e080ee7300036480120810c4f0044c0803a08001b10089dc8074084b3a10000a4802e0416b8002001d818002a0803b2d041594802202ec500006080a5e9000534801a0800265008110804808065ff001ba0802406ed28003c0800a2102e52080606ddf600064dc5fd800d203171c00ce18b25801ec08010af01f70081f00801aab047be08132083a31b00009c80360800449004050807a4f243c00580981b400b60800065080006da6c341000c288878003a720aec0080021f2c000408008690092c48026080485b001220801803c6d000220545dc000c080015b080017b076c15003204759000d6,
  0x33c38006c02fef0008a17be5c00b80db00c041613bdc0010c0d11d8000c2d069000301abbf0000e083c35300013c803c01fa3c0028080009508005cf022c5d002445c474005c38e76c0054080064902203c80d60805077000d38800e02b4d4004c70f49400360d384800600ed5e800843e2fb000b4098418003608025b100063c803808065e300c224800c05978c002a0800115026620803608005d100a45480fc08004630080d4864e080076d0144a0801829945000421ba52c004008039eb003234801a0c84f80024080032b0200308004051648006c2017b0002476e43800de0800a3101101c801e081f819000690801201c74c0002a6b1480046688fbc006808000a72ef994801c01e0cc002a0802a89010f80803001d760005a0f49bc0038228e3c00cc081774f0001fc8088,
  0x80024b0125fc804008003a90833ac80120802c770008b88096080025924054c8056080026505dfe0807e0292240054370f6c00d668c55001a402428800200ef72800066a5874003401a9ac002a2a9240001411f6680072081752b0010fc80220800bcb0bae1081ce094aa5d00000c805a080013702406080420635c400200d10140006080060d30017080424ceb140030080207d04c76c8048c0ed44004c08000b3080020904ead5055230d260005603ab040036086ee6d000088802408517a9000040800c0802b7b05fde88028080150b00f61880020c1a185000004805208041ab0074d08050080013d025790800611ed2400c60de248001e3ce7c400221ef798009208106750004048046770bf800de080075112bb148026140fc0001e081c7030000c48036080011b1d35d880942eea5000c2080201d000704804e090ec79000010802e0802a730020c48056,
  0x821ad500027c805a097e1ef000018807408000a7080019901612100160808477002f7c8024080028d4f314c805a472488005c8c3840000a080008304b5dcc0140800527027e84802a616810007003c3300158080072703632081b00801223001f40803608fbdcd0000348088421c74006cd8b76c0020080df40040080d8cd00078c80065db6a0000c08000611bbe3880240800f071dba4080b0080564b0002e081000809cbf0001e0800e0801a21000a04813c29fcac0096080010d012de0804808001cd019bf080500800241096850803a08000e9080015b07533d02600806b11000db48088419ae40038105f2c0034080b4c1000eac809c0800115061c2c817616db700006080015b080023900b7450106080618b001338808a0b70e40020080183b0d6c04805242af2000140858ba7000058802814afa80056080076d3b366c80060808e7300197080e49a8ae8016823dc9800e808044d7029868804e0800db700adf48008,
  0x8045d90018a081385f177000a8080bc8300026080548adb98002eb219dc0006080290500207080080800de50059c080661248ec00120801f99025510801008001610800199075b1100244bffd8001208001330435fc8038043aa400341c9044002a08004cd1f1ce8802a15da3400360800a3d005268800e22987400d0080386503276c802a08016550217f8805c1d04d0012605a76400720fa420004e080bb910079f48028083c6a700021c80360802359007db880620800b9905c6cc80ac08003c7096cb4801e08004a300a35080240b5338003c039d50003e0271cc0052b04210001e3471cc003c0800d8100462c809e080042d188d2080100831f7b0000c0806035a600000603000c001208004630104d0802a080017501acac801e01dc40008a0805111022d4c800608047a5016f208042080044504239c810e08004bd090d8080b418e0e8004808003cb00bf888066,
  0x7f3cf8000ea4daac0022957f480038080abaf0033e8800a080055d72d3ec804e1bca980050080496900510881ae166914001a0844d85000038800a0800a8b0462548054022cec001205c148002c0804c0f00be90808208006a300689480a489840c00c45b02b403f806a23401bca112d4002e644cb8003008002c5066318800e07a36c001001cf4400420804c790005e880e07c5ae800603534b8003c080ee0f0002c08010080d23b00492080083578b0007c08035090006a8808c1b1a00007608002514ba2e4806608003fd0408d88014126da0002808005d10036f080960dca1c004e08001910dd4788012086b6990000848018082a3df00024c80922aacf0002e0800a133b204480120800b930d143080261f930c005401ec8c006a03af980072080038f0375fc81b858adac003008003df0ac4ec80940589bc03e6,
  0x2e9120001c0800d2107624880a808000a7182dd8806e35d9dc014a08008290dfb88803c07bbb0001c0818e1d0000a8800c081467b001fe0802a3bbf74016e0800029080024128017102f415e508029c080385f003d70800a080228700c3cc8030080c3cb0047f4800208002956585088006080d08100232c800608005d5048c80807608002d72564ac803002ddd4000e07f5c8004ed6e13c004e100008b4a25e0804008315f70000608018080031d0e4090802c087268500005880300800f070013d8801235d36400100804b2500a29c808a080026500ca2080300800125044340803e034fdc004808009f5001a5c803a13ddc000f8080011b02d5f080540958d805224d7184000a08016ed0062d080660800029080002b0893650002085c6e10000808030152a2000728ddc64006a080007108000ef09eef9002a08026530027b4801208012af06fdb080ae0800e8f09dd1c80ced50db800fa0802cdb0016bc808a955350000c,
  0x7ca73c00de080067f01b99080f0080030500ad7084a00228b0005415944800d20800e5d00753480acdbd29c000254e998002808037010014e8800c080fe27001f80805a56cae4009e08245c50000b080300800655004010801c047628001e6cf86400920800d55001d0880cc55ca00000a08602cb000054802c03eb24002466c79c000a080277300c5e8803c08011830018c0801e08066730009e4802a08067810002d080540802b9900076880600800c0700acf88090080008b080010d0a111902d801e9c8005ab5acb4038a48c55000de080008baafc6c805e080019909121880ae08009e3001bb48018092e9ff00000c801e0585900012182f04001808000655018dc802c81817c004216f4c0000403c3a8000c0801c190041a08048081436300021080c00800c2f26e050801a0804d29021d54804008002650800371026ed5004202d528009808010b1001348808208026c30231b48002,
  0x80a2d10031208074080019108001cd0befb900a808fd89700003880760808fb7000b04803c0805d4700486c81200808bf700060c8038d03c04000a05400000920800be9005d34803c0800eb10053d480341d81640012090c180072080050b02307c8032081189d000d308012032e64001e1acf30008e104d6c001a082bf4b0000a0804036726000ba01f5540030080044501178480660800b034b6cc080bc1b8f9801ec08c690033ca9b608021c419140000635a52c0010040c2c0018080072700231c800e0800097020e8880220806d2500090c807ea912c800060d5414001e0800cf70039c080c808002cf006d70801008008c3022bf0801222df640020081d39500008c807014fa6c009c044364003c088cbaf000084801a08048ef0066e8805e0801dc50502a480060804ce70008a080b40f0d0800aa6a8d84000609447c300002880408f93880036,
  0x9cf218000424ebb0013a035434001c0802e3302754c800e0b02d8002811df18003c08000a73e4d80806c08041bf0040088050059738049e0833bb100005c80400805cbd0004a4805a0804897045978800c44688000500800c830546a081c0138f6000740802543092f48800a080008b0f0f84803667a05800960831a9b000054800e1cc8d0000a0c2fdc00560800acfa513d080640e8ae800420806f8500066c800e78a2b8000a0801f0f0009fc800c08002f5004d94802a4e6be8015e08002c500ff1c807e080016100ac7080100488d000060805f27003ad480080a2854000c080262900418c80b808001a508001f70bb255000808019db10ea0c811e08003d1013140803208005cb01d89c82da903348000c08007090168f0800203a024002e6cebb00098080919d00ed8080480814d530012508222080107b030cf481a8978834007408003c7886534800408056230008948006,
  0x88c42b000140814a08002a5015644846e03f2900096080010f019b948022071be0003207f244003c179da4005208002870122a0803c0800577003b888012080028d0080c48024080023900d0bc805a17db88004208005ad0b2674802603b438002e08065ad0011048050086edc006404de5c006c161934005608003f5034610801608000f11e0fb4801e080243d0034f88048080463d004638801a5ec9ac007008040f900111c80b414ffdc00541f21a4001e080321d04d5688060080107b00c0a88012c5cb44004a080058f0094a080de122efc001014a384044c0801763070f94802805058c0096327b70000c08c478f00001880060dd04c003801a86c00961a29f0001c08002d71f357880ec5d89e0004808024b50075d0802a01b0c400060808b13013b108010080afb70001508060b013f0004a0806fb5010774809608085cd000710803c,
  0x3199800080800f59001d688132152aec00b408085a9000524801e0800e3b00d420800a0803ee700339c810808172070001bc803e2c2b80001208110400060800fb50042b080100801f0d0a965080620838eb50000c48118080139f001404800c056b4400121d1c00006e080560b003544802e080019102434880a4080009d1a3c808070080010705ffa08026780df4001e101d580072086b24500016c804c080008b0622d4813a52e2d802b008002570a6ba880b408005ab0e592080800800503018fe08046080006b43d55c8020080064d00512c803a08000a701ce60805c080074b00b8d881020b84cc00ea0800a392eecb0801208011c5006464801c08066950002ac80b4080042700b5d4804290466800300800581d877588014b1b3c0000c08070910013a8801e05dfc4001008000a732678480842ea454003c080033b005544804809cf9c003c32c3ac006208008292fd8008066ab84a400ba,
  0xc699c01980805a3b011c648006282b880204052c8000080dc1f0000c38c0180060100b08000a080300103f084800204dc8000700827c41000060806008038c50005a0844c028078000c0849de700011080100a17f0000c03d7e80020048b38000c23d3a0007c080035b0620b8800c386c10000201ce7c00240c9a0b300000480784d565400e80800a6104509c821c08003fd25b80480e00808159001ae480420813a8f0002a8805e08017b91805948092080031d102598801808007b501a6d8801c237540006608032350004a481200800529003504803e0800d8d09a6a8805e080929900044480b6080002b201a70800a0808c1d0006cc80200801fe100326c802802ff04003808002c00780ca46c009025753400060800fad00176080360813915003074806c08013ff00d0fc809089cdec00040800a39001a6480d408192370015a4838e0800d850d6fb0803c,
  0x8024c500342c808a0e47c800da3aae34000a03ab000140084a0ed00038082647aece8002202b6d4003801ab6c002a0800119019850800c29e0480028084392b00040880061777bc004410001151dbb4480420ccbb000280800053080010113d82100307921800012081635b0000b480a80809fe50034ec803608007b50280e0804406dd080430022b480006080c7e100845480f003a65c000e08b98670000b080480800737cff4a0803c2f865800100801c99048fa8800e080191500339480102b64ac000e0cfe50005a08474fd0000ac80220802e93000e2880201bc4e8000a035214007204c200017c075e3802100803c0d000cc880160802f4503c5f4801806486c00420803121011748802c080011b41bf10807c243fa800081728e8008a07668400100807db7008754802408456c50001a4800c08007571a97cc8080082fa83000a6481a8,
  0x801885014104803a08156050001088078080146f008a1880ce03365c00362c804000461188cc000e176968007009ac98001a08004430050148078080428900d87c803a0371a0000c240888003014a46800420800b3f005fac80560518d802320800283015a748318083c16700042c822201c7a0000eaf94140006080204d01ede88016081b91f00009c806c080303705490c80080802d4300fb3c803c50095c00220804a8f014e6880080802e2d003458809a0c1ca40114081efc10001a48002091018004e080e851000104806c080cc59006ddc800cb7198400845559940012625e80007208000fb5b8ab48058080dc99000f9c800808003cb04bd8480d008012bf2b78a48092276f580064080e66f002cd08026067f1c0046bed748005c3d0c4000882d69f00176493c6c013e23a728005a08154ab00043c80a6080010d0e74688036,
  0x8048b9004244800a080001f26de10800c5f5cf8005c080154300a580811808000a703117080b60801ef705af1c80600217b4012471832c01380826140332112118020a15e33c007c03d8b4002c0801ec10a6dcc800a0800a63171c30801214aa14004a0b6d9800240801163156c108028080dee300654080140eb208003008004c10156b880040281d0000c215ad8004e080199700408c80840801a89050f7c802cae8cd4012c083f9bb000044818608006a3021ad8800a01ec84001e027fa800600800649d4d6788012080646701d3c4801e070998007805da38003c0869a00048044790008c0a5ff8b000008800a092c8d700000c801221378000263bb7bc01300dd97c016e0800abd828b88804a0800425008644801e0801e71009638802e08005650486fc808666f64001d40800727006a288198c85ca800040541e0001a,
  0x5901c00080816e0700013c80b208006df3e1318830608007572ad94481aa022e4800120800c070a25c480360805c7d000678808a080003b0466a480f056af5400020800dab0284e0806004ae600060092adc3000020804e1909e4002401da1400060fcef0002808001cd02b0e0800e08001b103100c80100a668c004e08024d9001b18807e2c9844002c4172d4009c08048e5008edc8150ad061401f2080027700ef4880242ad15000181ce8c0002804ebd000621ac32c0462080044f046dc880a8c02df80004d315b000540812af9003828803e08002cf78367480040803dbb0029ac8012084357d0000c0801e08060f50101c480600826b3f0000e4805c0811fed0028648016053460006c1e4f38001807d7d800140802e3905eed0806a08003c70076d4803008003d70234fc8014081cf85001564800ad9bcc0005408c10cd000048800c04ab80000e,
  0x86e7c500005480e4080683f00033c80964c72b0003808090070001c08004085cd4700010880620800ae500d354801e080122b039c88800c08aaa0004e206fd4003c08001cd02c3e4800c08008a518b81c802a0787a000180800239026f30807808002ab084680804801ba30000a02196c003c0800313d7db4c80140800d0f00fbcc80be080006b1ffa40808a21c8c4006808007734a3fcc81de080074b02e4a0819a0800043080018d03e405030008040f7004ff4813803c26c008a082af97000448801e24372400060800ad94b6a608004ad9748003e08055510018ec80160800623483e708006cb1174000c08083dd00021c80320816a230023c8801c0800e8f0d8ed08032618f2c0090acd9d4001c0802ecd04437c80b60806be100731880340801f510120608006080085156430c801202dbd0002c2a1018001c080085f001c20804e04827c00740804603001a8c80941b6d4400740800443175e7c8088,
  0x802fcf008be0802c08020ed0018f880a80801433014f78805a081990d0001f4803608001cf00f418800a0806a910210e4803250c1a0007c080152b014478800e55c6f4007008011470153cc800608009a30880e08018080038f01e6f0806008000c508007c301ee110002080425b01873c80340806d3100b0ac8018328ac400240801837003a148026080574700100080960c3dc4002a080018500a880808a0800115080017b17cfed016e080020901dad080ba02788c058608000356d6ef0808408005cf20cf8880321fca5c000414859c000e080006108000ef0884810052080fd6d000b0480548d62340012080319f000750808c04865800700806b0f01b04880aa2b5394004c08019db01a61c802a080025952e40880240800ed5017a9080500808735003170800c0800ac1001dd8800ccc64c000160809c230038ac806008002d719c38c80020802f510119b080e80801c8d06b10081a408000f102b878803208008e105474c841e08000292f1348802c080084109a940808e,
  0x800e2741d5e8803c080157d0cdc8080180800b030391b0809e0637340028080006120786480020f91c00054080a8970004188016093714700003c804a0865629000038809c0857cd90000a0801c111a38004a08cb35300002c802401d35c00340e3ae400d40801a2f0278d4829a08029f3049fd882f4080d42f0005e0828e08005db06f6dc80040800827060ccc805082996400580802f8303869480b4080037106e604802a080082300291080060471b4002008020a1003b9c80640222cc002a080079d2ba5c880240800f290f0c0080380803b5302d830801206cc7c0028080483d0035f48006080276d0036f0800608060370009b480060bcfe8002c08006230800989002c21001827d31000640800a8b193878802402b9200006080f107000a8c800c0800d7901d43c80120813eef0007f8800c0800565b46f00801a081c91f000b4480821dd79800a408002dd006c80807616899c06c2459070001c0800b2334c248803c,
  0xd8af2c002a08019b5088560803e13bfc40042033c2000fa08002dd007b0c82a014676c00d2c2f9b8015c2cc6d001e0080089b45baf081680800a5709c180800e90c74c00240800c2f1cd48c803cb8c1e4004805374400480817e25000284800a08000b303951080260804465042994806c08023ef003ebc800407299c0032086c1d50000e0803004a18000288c6d9000087912600036080df990007348022080103f048ab0803277a64c003c08c77fb00001c802a080021d024a40803004072000060e3b04003a0364e001106207400190080025f21312084400800f67001e208016083f1c001a0800a973857c0800a086f20900012c8014067da40018080178d0a4f548006043eb800523f9f54005008003fb00b7dc801208000bf0da3e0801e10309c01ba02abd000960800b93001f5c8014b1c92c002a2ae4680088,
  0x8016a9002670802008021f1041990801e385f3c001008009ada0f344802c08004b1005434802a080755f0158a88054080058f003380803c08002ef00c548800a13a8ec03e0d7574400280801a211544c48002030aa0003463bf5800184e89b8002002d0c800527ab68c0014080181d01870c802a053c08001c2aa4d0001408ae7b100008880063a5c7c005208003134626488062080819b000214800c0802479019564801e0652c000b208030df00a7c480c808004250df6b480364bcc20005808022db01ae50802608121a5000c04804c080cb290004d481b202c6d80348054d7801c20804a870037c4802403e17400061162000054084d98f0001e880120cb35c0082080072772bc70808a0800fb50133448020197b9400700a14e40018041574005a06dd28001e0809d2d00057c803608001072170b080f00b7630003e2355d40010,
  0x803631023b2080482deeb000420800c89713d24801e086c2b70000f080089352000168080006b2fcb70800a08036e900093c800e08205ed000100802e4bea3c00960802911000b588048441fd8006c080062f4aa69080200801625000f50823e13995c00ce08005990074188012080912700bc3c8028080051b28e7bc803808009352693548060080119b279d54800a0805c0b00780080540808e630002288090080078d08007e10022f900d40800191018a1081c0366930012e08028bd011f448040080909d00429c801a080130714aa0080900806859001d20803686e9ac001808001514b98fc803c08052db021bfc8084080008302987c809a0c39f0002a9d371c0018081e925000f54803c08013eb04005c8222080008b03c2d0819208006ad02232c802a0b8f68001a0e679400125fe5800036080b0fb0001ac800a080052700300081be08015f7004f94803408008bd006324800851712c005a0b0f98004c09a14003a8,
  0x7ff9a4004811b83c00d4080012505839c804c0801ddb00198c81042609e4000a080006b7226d08014080284901434880543375a0001c0855d800ba32a08400500813d0500124c80a6b6e12803080800c1100f2f880fc08019b100db40801e080040f004a8c800c091ac6b00002c800426ab34001a02225002f20807e730144fc80c808034af00b30c800c0800481016f1c80820819b6b0005a0806e08001b1015c5c80220802a4f0156008018081cbd9000b70800c08000c102e24880204282e8000608009c7001904806a080022d007308808008003e588b4a8802e080148d0101ac806608001bb0368d0802a2faaa40096029bb00102080636d0005648032080e6c500075881300a807800da0287d40264084d92100004c80ea0801aab036c08805206228c006e0804c2d00039880520800a6110eb9481e204e2b00004080085d2a2658805c0803d9d004b50803a0c1adc0090020394001e,
  0x80007f034df880400800035080004f04fff900200802ddf017278801e080850d004ccc80302d34fc005a080343703cfe8806a08001a319287c802c08009ef01f27480542e69dc0028181d1c00f81d1794003c0a876400400800fd30066cc800e0cecf000b8080047f00a7a080a80800a81007170800e08002c5881f3c807c08365f9000144809c08034810186e48068a88ca40070080021d024a2c800c1960d400e608069b30104b0814a086009100009481c20b4638010008001eb0179e881442e515000fc0800e8f001d28806c08001c108005bf00e1c10038080199300149080c0022010011a08020e30567f4800c080067904f6548088080074f1ddc9c806619a418006608099e5000984803601daf0001411d448004008001e71967b8804e6f9f3c000e0884ce3000130804e080051b0cf8bc82d0082ece50006d4801608011c3049758811c17e19001ba08039af00074480b408046c9000a14800e0800c6d0784a8802e,
  0x8097c001e08000bf0474a880300942c850000188048494bc8001a0801b4f019c6c800a0804de1002ee0805404d5c8010e0803c29000f9c802c080023905c71c8040080b0e100072c80080822ced00008c804808019150023ec800a0801565003690802a02ad2c000e2a0fa0003c0802203000fe880460804289000714806e080011517bc0080f0080ce2f000560834c0801a6b004368802a080374f00057c840208001a5251430801408029d5006518801c080c51d000db0802a11772c00a403eb9c001e080112d017f0880280800257615d38801e083796d00063c806e01f93000a608001bb0d10c4809631f7b800660cf69c00081172a4000c7b463c007e09bab800463133a400c2037ee8000608002ef00a4a4800c03497c002208009f7001a10805a082984f000324806e176720001e7118d4000a2cb530000843c5400034a4ec08065408002410281108014,
  0x80004f0a2d14803c02745c002c0742cc001008001f305e344800216a93000a0080187709b970810a08110410002b480b401d7dc0010038d0c005a08000fb0b6280806c0801c81004f6880a802b45802dc0521a00228050d30014a08025f70abdd480323df7380010080008902f5f8802673f04c004011becc0042080089f03421880381771d8000402fbb0002c01ed58004c0800aa9001980803e081bdf70009c4801e64647800160800fad2e6dac8020080147100734c8040080011b2dffcc8006080180700f63080440804d2900e518800c08008cb00f8f0807e08018b300ae7480126c6e90006008ed3ef00001080785c3de0002408048f70117888078080004f08002a12287d9003a08000ad0fd9ec804a3184a001fe02873c011808064f9002244807a080214f0d3a0083e26c15540078080a4f300a3bc800208000e51ca6d8800c0800e3b0313108058080b01500ca808036,
  0x802d6500afa0805a190d0c0064931d0400140802d8900ef74800c8060b40046173a780398a1a5d8017408002a1009140801c0c331800300801d7b0069788014b15a80004008001b10abc00800645fc54000e0804789003e188058072d380060080285d002568803608077b90058bc8080099d7c001e02cec00004080152505356880680a7ea800baace5440040080f4750024848024046a94001e0800611023c70803018ec70002408009fd0afba880180392b80074064010000c08006b901326881420803ec501c37480f8080374905d46c801c08330fb00039c803c575fac00ec10e2840010080008308001a308a625002608004c100475080700800a7f0ef1f0820c0805e69005d8883340800059736710802c08013ff0155a8801808005d50043188064081480009c081667b0000d88002080cf9b00015480400672fc002408009e3002364802008003fd008a4c801c,
  0x806e7700819480a860e8340070081813d0015b4802406a34400060cb2f8000817b0e800062e235c0048080015b0f1e8c801e0800167020710801c0825ef1000558802041e808000a092f8d500003c805012fc64011a4f0b700006c383d40034081843f00030c8012044088002a32c97c000e0edad8006a16ddfc000c080349d0005ac8056080029517d9d080e808040df0486c0802a53060401b01720ec03061f4b8002ae2d871c002e08000f1031a88800c08009a300273080260b1a94004e0804261007ec8806a21eb2c0044080026904f56480de09984bb000010801208153c5001c54803a080229d000bb880c63261840014328cac002e08016af001998801a2060840048899624005808003f50cdbcc800e080085988d728804c080033b05f0a080aa081d51b0000dc807608001070b466080840884803000078812e074bb4004e,
  0x80eb31005ed0804c5a96a800c6080298f000c54800c0814be7000324800e0b5324b0000088028080585b0004988002080080f04eee481080809d97000284808a08003d145b240802e0c62c4005c080066508fa3481ba0800a8b0059b8823a01f9a40014037a9c00285a381c00060815e390000c08068866e70002806636000bc080023b0b1c8883e80802197034e18817a0d1184001e08001bb08002a5032149001a08092ad000194802e08000835882e8802c082206100044080300803d910014608058080152b014eb0800e08362650000c4803008035c3006b2c804c021744000e2d5200001e03481c002ea0fa58001e083b8450002c480380dd9bc002406692c001268b9f000060800d8d01c92480060800dd3016af8803605d38c0018080298700757c80723a7ba80052267714013e085046d00004885a20805a01000484803008009d9002adc801017d4d40002532e10002a,
  0xea3bc000a6e109000ea917d540006080df2b003930800c0a15f8004208006230a245c80ae0d8e8807100476f800460804c7f009894801208006110078a8803e08064270268cc80540800a8b007844801c0801b91009abc804e030b10000808000a307ab00800c0803d1b013fd88066080017f00d9c4800603b03000240802351005828802e08005b300407480848ad68c000608051890006d8800e02d91400105e902c0006d434f00018081b92b000420801404b18800bad353bc004008542f30000cc803c23108400de080222b0249f08356080127d0243ac843c0889009000024805c9a2694009031ad4c00600800905d24aec80120353f0004008023bf02f9108012070cec0008080fcfb00074c8054080033b02d83c801208003470938508022080010114f19c802408003ad864b4c8072081423d0000c080a40363e80028894b28004808007f703c5288044,
  0x81a231000918800c3e346000181b525000443231b8004c086da5d000030803e08003c7037384805a080040701d7e080360804e350040dc801e035528009608002c521913c8058081bc7100008481b60801039013dd08086080001f11a0ec80120824839000b80804208160f10022ac80880801f7b00162c81d608005a7648740843208047fb002b6c8072080701f00702880340900be300003080680df1c0000c48a3280004080275f009660804208000a308000e9022d9500663fe8b000fc080085d456a68801a08007bb00229c8028083e76b0003fc8002037f10002808005952f02808020462ac00018080253d0050b080044060f800147c39600154dc4fe8001e080121d001794801a0800bc31b7058809a23eadc002008103cd00593c80040808353002b8c8066080035b03e580800c08002f5093a3880120b4ec4004808019db00431480421b79b00020074090005e0996b4000e0cad98002a,
  0x8001a508004c101c6c900b40801993222300803c09736800200811db5002f68801206607c0006080312d00060880cc0801f010531808042083140f0004848004082470100054c806204e070005e08010a506d314804a0803be1012220807e78fb240006080a463002af880120802e9300310c855c080067f00dc14830e05cc2000060802353031514804808000fb08b09c80460800469006d3880305eccf8001a084c841000034802408c3f170000148058081075d0015fc800e0d3ab00034369bb800140b6780003c9267b80022c15c54000608011a138a07880a4080290500cc508052084e83900012c8048080250100ca74801e021900003810dff000a20803e11063074801e08000f1027bf080c607285c0010b9361c01e608000c5013c6880d40804c15001490801e080424300082c80340804a410007d4810e0ce490017c1790c8031008003731a1b588084082824d0000f08026080b3e10095fc8046,
  0x81012f00010c801c1fbbac002c08010730036d480042689d4003608004fd3f56a0808a080010f080026b012a5d01b80800257740af48052093228006603e4fc01860800101080015d05d96100ec08e564f000028804008fe6d5000018808c08005c90032308012080040f32f1c4801c08176e30004ec8296204fc8005a08039af007a5c8046b17758009208025d9001f0c8024d0286c004e2dd2e0029e01d604002a08273d30003308032344804009c0840c790000dc8004151104000e08007d30052108004097458006e4362ec0034084ab670000548036080155f2e79e882040898d3b00009082d008000470800097087bd100b40800ae50b67a88056048ea40016119010000603ef64004a0800fa102f8908066b608cc001e08038e30072e8800601cbc400180800dfd109c64802208016a900a0f88050198928001e4c4534002408008716fdc4c80b4145afc0058b2617c00d2,
  0x8000b3080030106f0c100200800aab217f00801c0800de5003d0880962a7584030851588400f6c184a001d408016930012f88016080164f005dfc8096080f06b0023a0800c0800c5b001a58806c43a670002a133254000c080224b008fc4807e70e5b8022405b00000ae0904c4000a0800469033930802408154ed000b88800e03b53400460800bb70076e080062849dc0020321914001c080dc610004d4806e09c44000de4a98cc000c0803db50006ac8136080032b040800812090f24000960833dff00038480300800607002fdc805c0b638c0016080028d065a30804818dd400026082b271000394806054407c005e0e1b28025418edd0002e2f562c007208001fd5540d080380215e0002408732610001188036441b9c012614b66001780acb90014608001611030c4802a0805047000850805a1554a4002a080244102a4588012,
  0x2533c001e0d7ac8003c08004bd0139c0803a022ddc00140815c79000b848060080ef6300031c802408016150a0c1c8406080001d080002f080071000e08063ef00029c801c4c9194005a0410e800440800029177c80801c664a2800240800cfb02160080f80801145035fb083ca080078d033ef480120801085527ad880180a85b8003008b8a1b000048801a080276d017744800a0800c4103be80803c10ab98003883b8f80028087d05d000108805608010a5128824800c29e82c008408020a102612c804c178554037a0800f6700b1d0801e080238f001e8c802a080c96b004460803c0807be9000908800a08095b100069c80420801ba71fc3b080a21a994c002a5ca61800840801f970029d081f408026270036f88180579db8001e01cdec0090080770500025c80160800ef92e3bc0806c080f38f000f18800606b22c002ad7dd680020080c347005338807ec71a1c003408688d900012c8012,
  0x1dd2e0001208006df0f3304807c080a8c700113480080bf0ec90000048016084333f0000a8800e0800cfb172a6c8036351080000c0800b8d001498803008011ef078cc880f0080d15d0001d880880803d19004f68808c08006c5024500801001b36002b8145f50002a2df954003e3f72200022137a9c007808037490009fc801a080033d004b388018868c780024089620f00004080220800ed50065c4802c0800e5d00ca3c801223f00000767543bc003c08000959193748258103314000208009a9064f78808e0802ce104dff480244cf77c005c0800b5700170c800c080012535f3b48016d76e380030080040709d188805c1b1c90006c2f3e1800241281b00286080059f01c89c815c080aa4700231c802a6e48880044080092f010d90808208021af033774817c2d49f40016023bc8000804728800120800ad94c3eac8004046c5c0090080503f01545c805c,
  0x8018ad007f9081fe74632402382c4b34008c030f8c02fa3b2508009a080121f01bec4802408708a90000248006a7b2f0003e0ecbdc0006081f5890004188052080a37b0001a4805a31a3d0004a0ffa9c00820800133080040902254900542b419000840801ead07cb788020083c6cd0000f8801e0d62bc000c020d740018082d0f7000664808208003fb1b9ba0802a572f4c004a029bd8004cd11960004412f208002438dcd00112025a7c036c0800b29003234811c1ea27c004602c850007a080006b08000c70aee5d0046080236300069080a408034bb081ae8803c149cb0001008001d300a7d080080e296000481086500082042054002c09868c006c081f139000364800c28a56c006022130c009044d38c003c3ab2e4002208002b30113588048080756b000438805a0800ce500a53c81d039dc7c0012,
  0x1450f8001a099c4b700001c80100800277005e5c80720803f7d005880800e093d6c0150026ccc0088080076138b344815205d5b00010483d50002a080d6430010a4806e08024dd000640806c4638f8001008004e10033d8806c0800b99483db08006080006d080033d07e54d00020805efd002da0805214de4c003208004ff0031b8803a08009596acb2480a80800cbb01248c80360321a805660800727010334802421f034000aa8d680004e080287504f9bc8002080051b017020803608066e3002e1c801008004278f87ac809e317f38001e080177712025c8028080037128ac04804a0800071080013721aaf90048080032b475ca880100815b4100016880020235f4003c8f3774003a080010d0a3ae8807285b3b400361a7af8000c08000a72eb030802008003590d27708012080152b006a7c800a080057747ddf88020037da800840839c530001d08012bb25a400300805293017b9c806c080febd00568c8042,
  0x80003b08000a304378900c601e75c00f0080857b0001d4803208103c300014883240800407080047f0068c10256390e7c013808393dd00006c801a023d1000240804a8700a948801808013690446a8802a0844a4100006480402b620c000e5e3a38003408019ab0c2a60800e0802f09000aac800a0802665010170806c086418001a0800dd301103c80a6190788004ed1be84006008041f30003cc80320802069019cb8809c4bd5a0007608bee400605c042400aa04a26000840f2d2800660802fb3000fc481a4036d24009c08006b90c3cac811e08006fd004e908018080233505d4e0800e02a5b4009408012711a0d2481e80800481007c0c802a080ef6b0004d8800401f1100074024dd80186080421f0396ac80a008145df00012c8012cd786800060800e5d02bc2c803c1be97c000e156fb80154080011b111e7082900817d890000b081a403d9b8004085edf80018,
  0x11cc9002da0801ea103611480e07dd6f4007208087f700033881cc0812f050000c080480801c2d182130802c04f83800be0800481006c9c800e5d4dc0000ad5eb7400b6080132d000dc0801605aa740014c782a4006c08425ab0004c4804e02946800a0659568005408005ad021f9080300800869af27b08078080076100a140805c34f9d8001e0800ae70024748052b8f278001e632e5c008608012533a3660804208016930043648162622a6804b408079c900675080124252d4006c08093d700d95c800608003e5004d2880080802c35005228802e117c9c00905dabe4005008002a5035a7c80580800f0d08f7b4800c3190140056022748000616598c000633e230002a08105f50057a4803c080727f00466c807e3ad5a800246a34e0002e05d5340002b183800012a36844003415b0ac003c080814300ae548012,
  0x7a790c010408014a1071c8c81c6083be5b000198809208013d503a28c814a08007ed56d380800408e1c29000018801e080202700072c801405942c00f00801b730573048028095b5c002608004d52cdc2880289e54e800c6080024b03e7248084080aa1500054c80fc0800599080082300294d00e608000a708000bf361df100240529b80028116fe8003e082a3bb0000d4809c01c29400520803a13008700801e08003b900f03c804431ada4009a080c91700055880785218c8014a085f8c03da181750001662a1ec001208001b1406380805c206408006c082dd15000170809008009d901aa10801c0550c80084570db000440800de71b1e088126080106938cb5480e258bee800543c8eb0002c376cb8004218a93c00100802fe7004c2c802c287a8c004e04d360004c0803c29004158800e08036e900131c80160801b470013808024081ef89000078809008013810e9e688074,
  0x61b150000c080035b0126a8803c08000590869408008020b9000060801b41000b3c8028080485b000d1480540ac7ac002467515c000601aaa8009c0832d670001e0801408058bd00458880480800b89001988801c08001eb01e2d0802c08035c30032f880820cf0b4006e0d92980078378e380076051ffc02a0185d84005406e75404be08009ef002f188078359518000c0804bbb000fd0804c0800cc7008ef8817408008f5003f908008109460003c082aa39000488800a08038dd00765c80360815f23000198801404c700000a08a26d300002480080801073012a94800cd4d0340018080011b080016f1241b5001e7f43c80004036a5000a8080bf39000f00812008006b90039c0801a1bb5040148080283d003564800821df04000c08012af12151c80160800a676402d88014080e2bb000e80809601d98c0006080044f02f968801e08004bd0031c4808211bbd8001e,
  0x98aa3500002480a80e1054007a080d157005d288088075be8003ed59824008e08008e1758ee080b0032500001c08000b3023b9880480800125016e1880f008018c102b09880cc0800907056c40800608049df020c4c803250eab00030080f7bb00011081ae0755dc00500ed62c00dc080024148a23c833e081c6bb0005c080247a61f8003001ecb801ae75516c00240800ad90b25b480180812c8f0006848062064780003a080081570877480721dd6180002d0badc0010080327b00218480685938cc00721278d0006408005d10311888054080aed10002a080265f7cec001608001e7007ed88080ac5aa80018080028708d3b8813e03701c0010080040f00a464801e0800c83265fe0801a11a2e4007e080082106509085200588f0006c2966e8003c080003b069960808003f7600024c90d48016608ab3c70000548014299fec000a,
  0x570e400140801a2d0017d48034c6579c003880df64002408061f100046481a808004a938eefc805608131cb003b20808808002ef01d5b0801208000a301ddfc803612d3800062080010703963480360815c8b0006708012db23bc00241301a4002a03bc900016140634001a08000bf014bf080b80800089080048b07af41002608001f70283ac8034290814003201c208000c1708f0002e08004cd03528c80300805b3d000e6480f214ec90053a6fd2bc02e80d628c0012372c880028084b6cb000348801e4b3264004a08012c10c11188012a013d4000a08011a70041d0803c080116900be9880b60cf374000a08079d5000d388018583488000c5635b0001e080183b001284802606bd680010080044500f378808a080160919428c807e115cf80024939150002611b324004208009590673608016080079d0040748036081b4fd000408801e,
  0x952cbc00067b285000180435c0001408145f9000308800c0819637000500800c15b4e8001c08015f711751080021269a4000a0801387000c4881020801d09008bec8102411d5000682b48c00012080289f08c8ac8030080151f002e3480480800257080033d008715000408643db00006c8042080002b15ca2080183dd55000861cf1b40006b2ed18003c082fff50009a08010c06fc000480806727001290809c08008e900289880145b02b0005408185950014a8804ca8f3f00092d2308c019624d740000e36dfdc00240805125003c8c81920801835000f8880820805e07017f64801a08000893d460081420800e2f00102c81707daae4003c0801345065f7480460800e17007758807808045530010f8802a08703c00b40f5334002c1f10b4003a0803833001aa08032080050b0260e4812408001c1280914827c43263c024808009ef0ee4ec806c0800acf0342bc8058,
  0x69c3600230393200000c2b677800180396680006082775b0003448054a62fbc000408038d501fadc8012a04da800180283f80008033598002e080fd51000a2c804208000830284b8802602bb94007608001519c8880820c40496800301f1bb806d65099c4000209bdbcb00000880109c76380084080a80b000330803e029a1400604389c400160801337000d6880065b3e9c001416723400660800b11001ec8802211901c007e1614a80002080121d0c512c8012080013399bf6080180801bd10019d080b4082f29f000518803a08024d707476c801e08010fd011cb8802a081126100033c801a05c030001e04667c001c0d9e24004208010b1027828801402113000060dc85c00480816a59000434801020082c00b6080016102e6a8803c0802443055cd080a8080049d02f48080be0a6d7c0230c57b440514,
  0x3182002da3251ac000c0800bc301e264803c080028d01c3d4800e08001190c6a008018077ef0003c01e1e8003a0255e400a20809c2f00e0a081dc0805a95019388800a0800edb001b9c802a08026ef001680804e080127302427c801408432df0003ec809008053e9000ae48138080ac57000efc81980800595033d1c812a0801567018858804e0806fb5000f6c800e32e45000c608051b9000dfc80163d2708005a097ab8900000c80aa0801e2b0057b080300804e670009b080040805449001c3880141fce2000f4356e6800202a08780052131814001e1ca9b8000c36048000420802e010500dc803c08000590a2bac8050080188f01d63c807208000b308001eb0a0d0100400800e4b0d6680861207f7dc00128073480002087d669000184801208fc329000050802a08add47000044806c08356110000dc807808004eb00616c800a26b920000c168288003e3a436c00220829aad0001388054,
  0x5007a80002080251303bb1c80780801181429bbc8024080223100938c8006142dc00006080298305f35c801c0b9994000208008ef009c688048c087c801201dd238016807bfe8029e203a3c000e425f00006a11a86400b4080016f0b1abc801208031a9020fa0805427cee80062081b3ad00008c801c17649c001a383bd8001e17afa400c40800313080033b018b65006208002b38e514080061c399c0006052dc800220802e9302c2448018080025700fef4801a081c80b0000808028080468d000450803c080371b0015a880562ffc9c00e406916401aa03ec9000780800bdd00b80080dc3120a8001250be9c000866595400fa53f16000121ea0bc000c08025bd09f09c806c080108508568c80422ea3b8006c08001e70b99d080020802605001fe4806c080775f00047c8034097329f00000c817c080395b006d64804008d594004a,
  0x19f4200090080004f080010f0590810010120ae0000c027948000c13413000080e9020000422d1780042080085901aff4803608016f70019388030080279502d0d8802a03102c00ae081fb0b0003a8800c606300000e04567c00360837f7f000598800609f42400420801aab02bf48802208001cf03101481c84f2aa403201d6c440078026d7c0156080316d0014d8824a080003d0799748036080103d003b28802426bd10000e08008213f713c80300d94a400220800f0701bff0801e0800949671d0c80a40333bc003c080064d34d9d4805a0800773179780802208117d10039248024042bf4001a08026c30009408072081c441000464814201c548000c735fc0004e0801c3d01c944802a9d563002640612a800300811ea30012a8803e09fbbc004008317fb0009cc805457d38c01560801ec1016d58823408011fb248d9080b408004a300964880c0,
  0x800c250054f080123cbebc006c080002f08db94802608003d10109e880ac08039bb0060908050080011b08005e70258510066080201102591c805a0801a7d041e308006083228100004c80c00807fed01309c805a0806377004790801c080014b016518803e08058550024f48036080049d02ae50801e03fb2c0058080025712525c82000ced0400960800dfd452db8809408002ef1273b081be54281c0022080030500d9b081ce1bf0b4001a05faa0000a072f9c000214f46800300800db70eec28805408022bd09250080460800a6f0053f4802408000e5133ecc80d408002770126448066082d22f0000e88004081b70000e42a184006601dd88002208030a90022bc8024080013702e53c807e080013308001a5053ac10036081a09900033c801a08165890000a0804e0800a810075148216030a28044a088d9250000dc8004184c74009c0800035080008b3ae865002c489674002e0800a1f010ef080c02547f00200293ff00018,
  0x52c20000e0800a3d0044bc806a0800823603b10801e0855c9f000054800608407750000788030094a9a900001880aa20c2fc001002ea3400324b2a7000f40800277007f688072081abe100036c8008611ad40028080325d000a8c802a08035c30008d0800601f14c00661af658000e080d46300014c801c4a2b84001a0800ffd083ad08130080001f0ccff08242080004f080027715316500a00800ed5008bec80fc08001cf00b19c80c60815c7300016880b4080017f3e7d8080b6082ee3500007c81360800047080015109a9390312080448f0006e48006697ae8001ac5be4400180830181000134801e0807d1b0022288012024ae40042080155f0bcf508004068c2800084b7918000a080fb7d00099c805408959c90000848032081ee570007b8804e08002c508008590059fd026a08007c3059588821001f23801badcd7b4001808002dd130b9c80060d09f80014080015b08001b100d7510004080018d010a28800808078950002388034,
  0x2a82ec000e167a70002e0803b5900084c807a080db310015e080826a449c003e0800f9508866080100800d8b00378080865dac84009408014592a5ae4800c08111d30013a4801e08001e7032e68809612fbac00a215355800560801607007864825208277c3000098807c0801223023f408020801b00000404d688002408000650384f0808a080ea7100072c80860800071022810838a02cb6c00ba1800c80024080116f25f1c0801e0888c4000abb66b00018080010d012540803c08000e502bc9880120378e4009e0358b800b20800049043734810a0800883ab26508004080080513eca8801408b958d00004080060801edd0c0574803a08021c70b88c080240847df700013880a20805623030da4815e08006f72df4d883c0038428002201ec0c001a082ebf1000500800a08001a3168d5c8036080042d024480805a0820635000c8480d210726800680800ddb001358812601d87c0016,
  0x8079f70002c886940804ac500561080242413f8007a08012b5004e34805e086478001278f96c0012080084100249080080a65800072080009d080011901b91d001c08181670025bc800e61448800d20f7a8c000608006fb034c88800c0800f3156a080800a08fbb870000548044081db6f00150480045a7974006e91a90000641e9018009e041b1c00de080009d080017f03efc10054080188f046598802203e1540038080041b00772c82ca081d2010002b08102108c2c018608002090071c080a80c99b0000c080357b05a2f8814abb6994007808000a302c4348058080240b00345c80480801ecb0088a4801205919000547d33880024048000004288d64c000e02de20004c0a4118004206354c001808071fb00090c8006069078002a0800a99655f7480060800a6fbe5d38800601b69c00440e2eec0010082383300008480500726940064,
  0x800119018d5c80ce0802921016fa8819e0b869401320805b2b00219880360800971b501ec8054ae079c00480804d510008d4803606c60800060800dd50782e4801c08196bb000c0c802008012710012d48016a21ff8000c0803b21000600806008053e902f940800c0801d990086e8805608001bb1c9cf4802e1476600050213c80008abf124400ac0bac9c001ebc17f80470080121f0122c880520baa5c00d80804be3001f8c8018080062b00e004800808001fd01cbec805a03d4f00124080495500fd3880ec045c5000b48bbe98007c08019490016b080020804b3b00127c80300801223066074807607eea0003008006a3004680801e0b30940032080006b080020b07d4a1000c080446f00e12880540803b450445a0801e08002cf0a2a24803c0804cf300ac3c8028ba873c003c09579c003208082b50001c0801c048a3800e60800e0923fb2480780801f9d002a8c8178303ec40032,
  0x81c3730005f480869cd74800cc080018d16a240813e08011c5000f1480ee0802a73005448803c467070000e08014bd003694802e528fa80042080059904035c801e08083d500169880a805c118000c328bf0002c63fe38003c0a450000186ba110003a02448c002a080050b0070c880604cd5080020080103f2a17c881da08000a7080011b4645fd020e0800dab002c88804a08024cd00063482da03ddd000261e967c00060852015000248800a080153700894c80f60800281019e4881260803b0300081c8038080050b23ed8c80061e3f70000c08001c90217b8802e080b269001dac801e080e3630052e0805a03ba0c002c0801ad70114d4807e0800cb5049678801041bb780008080020b00f9b8800a0801d53009654800c080330704d25c80720b2308007e08000ef00ef7c80b00804a3900e63c801290485800181b5c9800060a14bc0052080001714d8b883cc1c7d600066,
  0x8001df074a6080260800407120034805449f23400462bbea00072096b9402de624a00002408001b1010bc8801008000c51465c88026080b5bb003664806659d680002266c264000e3fc76000700800455128340807e0b88e4001408007b501061c808e5c9d000048080032b4daed0801e0801d5d0019bc80183c9e040066080134316681883d20332f4000eaaea0800e4080016108002f905ba910016080048103aa1c802a080078d025fb081be080156706f34c8078080c42d00015481a208000954ee880815616c2cc00083764a40040083131300006c806e086758000a080154100309c8038080015d00bf8c800408b935900002480200b388400e20801a030008e8802c080085f013280804e719a4c003a0fa9b0007a2691bc00ba0b9f38000604b46c02924304e801460800a9f0037c48004180000b92883c802a080133705e410806c0800e2f005d18811a,
  0x74c304002c1cbe9c001808000b507f27c80040809ebf000204801ab2c3d8001057499800140801e4d017ef0803a08002a501da3c800c081dda7000774803c080024b02d23481a4295a4c0042a4c22005de0803c0106286c81a20800d13771d20800805143000340e09e8002c3dc27000188dd5e000180800d8b0025f0804c03e658003208008c3003efc803c39976c00040800493005cf48056179588000408002dd00510080021dfbc400060891489000050805208001f30174cc802a2dcf78002c0815f0b0006a080a6080136d03a1f4804e1e66d8002608018eb044da4804e0800db7007310801e0302d40066080032b00f8988016080074f04368c803002d21c00140430e40054080010d0102948072081037f004ef8805e0805f27010b84838603a5400018028f70005a01a9d4000a08048ef000b28801430dd20000c0844180034,
  0x800233368088803c061290003210cef4006008008dd0673c48190080a4b900c75c806c86ab1c008a52bc0005c60801c3d1e9c94804608113bd002da880180800199011898806e080ce51000284800a0eea5800ce7f8d04000cdc86c4001621ff7800146aa0c000060805e3901aa94802a08048470406a080be693ad4001e17be48005006b1980028466158006c0803ec3049920800608003fd1887cc801acf0b20005a08002d700ac9480341913ac009e08f818033629608c00280800a39002eec80500dbb9c003449f74c00180800ce33003b480cc9b0574010a0851349000328823408005cf01d6c0815646b40c002211199000363dcaf400380801a2d09da2c800a080139d0134a080b008033ad010300802208a7da300006c801808080150022a48024080521f002c64806803b4f4000a7fc86000060876cfd000024800c,
  0x80039776b36c804e084469b0001208020171920000a0810111002b5c801408032b7005e4c8022083a9690006608050032fc0000a0cf204013e0801b37001cb08020080094f0038b080280801a7d0056a0806e1ca92c004007bb3400384b0bb40006b8ca18004608001eb03348c801e037c80003e625564002a08005090049908058080011908001911ff801018c70fd88016801a058000e29cd1c06700f864c000808000ef29431c8004066f9c004e08000c50fbb08802c09617000044645f8001a0800e5900225480120802c87008410804e247354003426708400501f441c000608002d770d6008070d679a000086cf19000cac86c340062178e8800460802969017a24801404a9cc002a6e0f5000480800fb52c1260800c08000a30bc1b8801e34504c009608027a70007608010080062b012480801e0861d5100003c804e,
  0x806aa30051a881a60800061080006d07b0d5007c49a574013e0801ecb00a9f8800208186e500082c8136080045d29c4d8827c08201770000f0800e08007b500980c8064087d44004e022c500014b3c4b8004c080094314e530802a08dd74002c16555400180803229000e6c802a080083305b040801206625c00280e4e4c003e03ad9000960fdf8400341740fc010408123dd002ce481d4080008b92410480700af68c017c08001fd0340dc800cc31454006a08009f7001ab880d4080086900cca08010080166f112500800e08084cd013b1c826e051c180012083c8bf0001448020080f583000524801011709c00620800c2f016f40801e08000a7016204807008013bb3eb3a4801e080759d0007f880145c6d40007018d7a0001a01e7ac02b208008532968d88408080044502cee8800a086d8af00012c800e0813e010036b8802e0801f8500c42c8012115b7800600276180006,
  0x80014b0800251013c2100560fd28c001208013913fedb080040801223006078803e0809a9100039480220909f8d000018800c339ff0000e0805d6700d22c800608002ab81bcf880a20800067080029502732d0016352d88006023d5e8002c0800805006b00806008021c101f54080783e6570005a08143e100017c80782f128c01ea0800071080008b109de900e437ac70000c086fcfd000078803c08002f9043f8080a2080baa100249c800808002590fd80480a808015c50e5874801608203d1000a50804401be98000408229670002a08066080052f2066648018080062f0469bc80680f8414003c085cb4f00003482b048687c002062fec402560800175177ff0800808003c70af180802405c4c8001008018df16f87880260a8ea400b41168e40042132e2000040992ded00001881389834d80044088641700002080524af0c400f85a317c000a0800089080092b01daa900380805827018bf880460800b1b006e7c8072,
  0x80030508a9ec80100806d9901878c801a08003fb0b9690810614ed4c01c428aaec00060914b000040be9980054a59c60001439eb48005a0d0894007008057a100065480320a9100006608008e902d21480f0080060708f62c80f601a878024a3dc3bc002408012d11f7d54801e081903d0006908062082a41f000914801e08003df003df08028046e0000480835abf0002d080663928ec009e0800dc9001e288064081000f0010e0800c036378009c08ca59700003080b00802f41049490804208030b9008b9c81ce051710000c0801a35002108802e0830125000294803e08001b708003f500b061002a02ebf405ec0806e95001554800c06daf40030645ce4002a0800a61019c68800c236f70000808054710004c0802e2f91b4001e080015108001b7056b9900200802d07008638801602876400120800fad060d38802c173d4002d00dd060005808383710001b08048,
  0x38557c00280801d7d000b7c800269fe18001603042c004e0800989076080804e02c484002a0800d874a80b0806036ee50003c0a1b98000c08003df191040800c408d6800920822cdf00041c8046085d280056080138708abd481b451f75c0084089651d000084826cae99c4033c2470fc000a047298002608122270004fc800a457f08003c5c2fe00006932d5400120803c0d005130803c08001750204a8802a43179c004a08003370920b080360271e4003c08809bd00004480280801c3d06828c809c40c44c00b00359a4000630f638000c080099b00f5e0803a42c4bc00660800eb7039660815c703cf801ce080017f080061700c805006e08001f308003970096d1002e294c54009208000890fbed0806004f010003c0646b8001c2172c0004a832a24005208002e3098a1881f81c09c800383f38680072,
  0xbeda000060800fd314d0cc801a08001af169d608012080f7690009f4805e7d31c00008080139d006c708054021838001008002930f61f8801208021c10007d4803208079d500616080100c39c0003c08259d90001c8803c2995b00062455c44001017f904002ab7bf8800080803b9b02fd38800608019ed001fac804202a328003a08001c1013a048048030ffc00260800b293a1b188006030664009c089334700006481b65c0e88072c3a0be0004e08583e1000254802a2c917000060800089041f148052080010f0cba00803008004c1022560803c080806500124880082be808002a0801543046fdc800a2e61700018080016f08001a300cd8100300801ea1077fa0800227d8340022054828000e310bc400160494100036092e42300000c800c080157f001464804e2b4d9000726adf3400a20801877100788800608002dd01e30c804a080015b0361d88006,
  0x809caf00d74c8014083336700095c800408659990000548048a3a82c0018081752b00009c801401ad4400060287f80018080dfd5002618805808176d5000768801ed79f64000c7b66cc009e08003a903ebd8802e08128d7000144802c035614002a0800823046f6080423f6434016c2492c4022e0a52b80014080582d029f00802a602b3c00ba0f01b800fc0800199a5434080e4d2615802e8083c71b000058803c0801df51096f08058080038f019380802a01cadc004a126508001e0800167030c34801e7f51a000220aa0bab00000c8030080006502798480260804327003590802808006f7023520802435f9e8002459ea70007808005030243608026083401b0002d480780865af100004c80100800c072bf29c80124262a0001a094bac0018080007f080043f050255001608038710006f08014191ae800ea08001a303821c85e008058c10174fc81a4b8c10400f6,
  0x89528000c075170001217303c0088080031d01e63c80720808d0d00a0f8812809f1d801c004f158001418fd0000060b9e0ed000004809678add8010808000e9080026b0cc98901fc08afc0001e08098fb00288c800c080003d08000950b66f5006e01b5f000520962f400060802be701356081a607784c007808240e900040c8012080f3d7000280801e08005db00754480160305b8008a0800dd5007d64804494a35c005e0807a93001bc0801a0800a5700227c802820b08c00ba3d168801bcb412300098123c200012656354001e08003fd66c7c08006080658d003ca480125c2610002a08215ad000094802e0801a690835e080543ecb98000e13051c003408005f3049b24805497f3a40090ca6a94005008013670148b48582080195b001628801008006b9034f388036080a2d700248480320815adf000278800a21f4d403b6022a18002e,
  0xca79a40082080006508000894877d1001408201bf00116880ac08011e7001770805019b4f0002a051fec00703247bc003204fdc8002e3192b4002a080006708001b1030a6900480800653003798800608030bf00ae9c804408f934700002c802a08509e900005080b808002ab041d00801e080a4cb00390c805a0803fdd002d3080722e704c001a08029d50180b881b408005a7b7363080de0cda3400de08039af002ce88006080009d1fdc04c2c602fa80001201ab9c0054080178d00264480100801ca301b6cc801a088b4350000208120142420011a08005e7991d8c806a08001b791e5888026583d14000a01de08000e0806557000ff480a659d750005a0800bdd37203c818204a378019604fb3c00cc08141830003548030080158f00645c806c0275c4005c084a2f300016c800a08761bd000090802a01ab2c00da7235c8000a180000741f78480c608002ef046398806e6ff98c0012,
  0x8001330258648130080452b040644815803fc740022080287502aa3881a00812afd00111880b80800b9b0f5268800c080113950adb08044203908002408005e700b84080100800083044fa0801a09405e500001480e822b11403f80e55440016080003b0800119744781003008029e90091e0803e080609d01322c806401da24002c080259300726480280c88bc002608083d70067288066b38bdc0076080057700f21080da4c42e402c808034e100a1648030081003300254480260807781000c4080180803e57000fd0800604403c0034080076d00288c800802144c003404266c000c0634740014081b36b0000d4800608005d5a49d98802807990800200805deb01128880700800593002e98803808007510045c880340a32f0006204b3dc007206e5d8003a08016af010b6c817a5c3e80045808010f30bc390800c254dc8000608002ab080031d00697d0054cbdf64009c51829c003c,
  0x803b1b03bbc8801808002590337f8802614ffcc0034080014b02390480c208013c30046408136080044f22ae8c818cdd59a4001a17f278000a01fa7c000e08006df1efe0880be08001bb08001c910adcd02840f127401ba255120005a1e2b5c00ae08000d3012e1080140807f13002168803608009f709f25c80460c7950001e0f92c400c808017d504560480181653ac003c080a0e500041c803c08003cb0099c480480811eab00019c808a179e60001618e0f400da0800dc9197d4080101daa2000fc4c74a802e20824df30006b4809608002a50cdc98801a225b5c005448732400242eb1040022080004f375f90800208001c908002570111ad0058062f9401107d44840040054c6c0326176e70007638bd0400425c5740000e0819d290003f4802e080419300aea8802c053810002208069b3001f8c80080d8d4c0012936bc80066,
  0x84583b0000a880381c93a800300501f8002802ae5800b00800bcf012c3880b80dd86800ba6101f4006e023e28006408003590108008164b88e7800120802a2500315480708140740014091383700002c80941ed9a400c60c84d8000208d62eb000044801c0ebb5400cc14cb14008c2d6e6c027608007b500418083240801bd901301880a2169b1c003a4d1180001808000830415b0801e27ca8c000608001337148888002046dd400dc88bef40048080316d07a2bc806c030174001402b9e400040d6dac00240800edb03843c801e01bb70000808014b721ffa0806493e9e8009008020890058f8803c0356400014062e88007ec02adc000a02f5380024081641b0000c080740800e590011088016080003b8df8f4806c080b62f000ec4801e05e3f8001205a39c000c08004c100e664805a,
  0x82f3e30000fc80660bb60800440800b8935dca080280801609104f10801a0e4c34005a083fb770000b881ce0802a8b08438c8052080069d08007b50039d901e6420a8c000208231d9000118800a08008ad2f349c801408852c00b40eb0dc001c08008f50ca64480ce08003a1079c6080dc080074563d15880241681e0000c032c880014080018d1cbca080f008219790002c080d006d56000fc58057801d66441c400820800aed001f9880440801639005e10803a025fd4002008003f5092e3c8066087838f0000b08024080254f0ff728804c08002f500ce708008187e8000520c18fc00380800a1f001d74803608000a703bf008030080138b3513a0811e0800773026a6c8032466c000340064c8000361c638c002675ea58001608025ab0094a4803808001af008da4805e081c117000270800662e0bc0050233674002a08001b721dd908102081f46f00044c8034080008904de8c807e,
  0xd4520005008000e3080013303af4100122b948c00d80802a9d001ffc80420823f83000fb8851a08393e900029480080800e3b00244c801e080a1ed004838801622ad6c008c0800a3d184dcc819c6e381400140838a1900043c80062b1cc80034089670002c03bf18007c080003d040f80802c02c528002808007ed0198d880ce08b714003c0804fcf002bdc8022a28e80002608008dd0388248036080042502c1e88058080020b080029302a049000c080006708000f1458a01007e3538740098aa6b64001c0800277985ddc805410e504001e1c816801f4080118306fad0802e0801b9101898483c201d2f00196057504001a080c5a700013080460800b235d6a8c803877142400be023d4800020816d7b001b5c801c23535c000c0800049080050908247d00260adf980052080081502fbec800c1dc28c000e4c50a0005e081f385000864802464e06c000e080006b0be8808046,
  0x53970003c080671f0208088068217df8006408006d9224fa080540800e171d2278801216bbc4002c05c02c00100809ebd00792c8008080335b06abac8022080e875000be8808c0800d8d004190806a23d414005a08005bf005e98802a08a0c0f00003c80140d564c003c1575ac00520800fd900ce1080200800f0b072130801c08008514cdec880420800f170d095c802c0d32dc003c080161300331c80a0125154051c08017cb0e67e480d2216df800b4080300100dd40806e0800c071fdca480760802d9d000768803c08037ab00228080480800425071f70804e0801edd0a87a481103954f4005a084efdd0002808016c1610400020800653003950801208028610044b4800c0800f0d001ad4801c8f817c0042080370301036880140a105d1000010802a30ce240096080134309713080180800fb3001780803c77d778000620740c008a0817cb700293880280800301037368804a1a7efc0052,
  0x8f1a300010080042700c030800c9e083800b00840a7b0004e8802202112c018e0800a9f012958821603c28c00123e786800460e6d9c003c0802ba50089ac8060081ac1d00105c80420bf760001e0803ec9010ecc80380800653acdf14800c062914000c074254006a0800b9b025170800e0800599010364811417fda4015401b4a400b4706b9c00500802ce90936ac801e080002f08004cf089801014402840800f435673000ae60a50c018c080074b00402c80144bfa84003608003d700e3c880e40800b111c55c0817e081e9170002c480480267fc00140802e39017c5c801e0830f00010080017f080035903705100c00349b0003ebe0634021c08001b7080027700bc6d001c083f5ab0000e480060800bfb01f2a88024080204d11b0b0800e02354c001608007575eaf8880620bc600500000480be01bee80050383c48003c0813b0b00077081bc0800f7f02ab6883f4,
  0x8015bb000bc483262cb780002805523000360803121014a24801802abf4000608006f11d4d38806ec10f3c000a080017f725fb88014,
]

theorem S0 : RSFrame.seg 52999603000000 52999603997290 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000114100004454550145104555454514515514505114555555510514554515514515555515555555555555554545554515545555555554555555514544555555554555555555555555514515554555555555555554515555555515555555555555155554555555555555515515555555555554555155555555555504555555555555555555515555555555545555555555555555555555515515515555555514505554555555155555555555555545555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555515555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999602991808 0x0 D0 8094 = true := by decide +kernel

theorem F : RSFrame.finOK 52999603000000 52999604000000 52999603997290 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000114100004454550145104555454514515514505114555555510514554515514515555515555555555555554545554515545555555554555555514544555555554555555555555555514515554555555555555554515555555515555555555555155554555555555555515515555555555554555155555555555504555555555555555555515555555555545555555555555555555555515515515555555514505554555555155555555555555545555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555515555515555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999603 * 1000000 ≤ n → n < 52999604 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999603000000 52999602991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999603 <= b) (hhi : b < 52999604) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999603 52999604 RSData.cov b hb hlo hhi
