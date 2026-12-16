-- Prove2me | solution 3 for Richstein2001.segmented_sieve_block_witnesses_warzone_24_b52999600
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:27:03.518995+00:00
-- url     : https://prove2.me/submissions/bbe5fc5c-baa8-4260-b736-fc42da9e6f99

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999600. Every even n in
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
  0x3612b80046084b02b000054800c080469d0016bc801e080085103a728800e54f89c00600803635001234801e0803437046d20805a03271c001817c55400f0779b64001c08004ff010f4480aa08000e308cd10806c1bc17800e804060800481aea880186c07734001801a19c0036080155f090570801a0801931130db480780802755003f7c857406bc34018c01f5540002043d680024080101f03bfc080660800a9f001a2c805408007c900286c8058dbf294003e1d06e0000a52878c00323c3b980030654da8004e0803af3001b9480460801a7d0032a08048c79350000208001c1db4a2480600afbf4002208c74bd0000188018080132d02e4e8801a080160f00142480b408fac1900004480303e7734002808008530102e4805a08212e9000678800608008f900249c800e4534f0000608119ad003c4c801608002a502f9b8808008006df4225a895c0,
  0x7f8c8005208107f90004bc811608001cf00c5f8800a08046e503e544803008054e902ec44803804682c00100443f4000c09ebbc700000c8012080008301b64880201910d80078057848000c08fd7e3000010801e08033410004f4800608001fd008278801808536ef00009880242113d000123a419400640800fd10340d4830e0386f803880800f4702392880b00d2848008a08008dd0215cc806a04af70005608002a14c183c805e10b7f8008c0803f7d003f5080049d2ca80006080266903e64c800631af100068080017f28c600803608016f901d21c8040b5749c0012080006108000e31fd011007a080156723b334805a027ce8002a080028d04ef4c801e6392180118080003d1f2d98801808005f3237c788006088a1c0006080b8130065408008080062f00bc508052080074b0065f480c003bb2c010e0800a9f002790822240a7b401b008017f300a9748294080230b03852c8026,
  0x23108002a080c93d00044c80120803f79020750800c0801da7001978804e0818c7f00181c800c16bcdc0076081a6bf00022880f20805dd70183bc8264252994009c080042702053480a0080071f012fb480c01300740030080017f08002ef00ef7d00180c720c00de022e78000e08006a31cebb480ea0801fff000bc882dc08007c300b0c08054037858002208c424100008480067833d800de080008301c3a48014a538cc001e08020ed009d58808a16756c00de08001df01ed48841ab9c3b400520800dc90bf880801e08001c1080032903dca500480800a31005394802408114f500012c806c0800683003564801808002e7005904800c080f4550021cc80120275e800020f8dbc002e08000f108003c701d62900183468d800180800251006a0880e0080029501a878802e75969c031806497400263f2890009633d48c001812149c003a0b9a00002c1aa878000a022c740056,
  0x80e0f9000b188018180338014a4d246c001e08092b9006c5880280817a8b0000a8806802e238005ad443bc006411a54c000c02135400120802867001f50801a080092b040da4802e080076d547fe080260d01b4002a0801a030a3840802a082c23f0001348088080062f0065ac812c138c54005008058730153f48052080065501d4c080c808006d9004c90827a0806745000c3c823a051a9800420cfb340066531078003e387ca4002401c78c00540802581012f4c80f4080217d017d0c80cc080019150e83c80307e5d9c00780803c1f0542f4803e0800bcf6cfdc0803c28c178002a46a08400120821bc5000310804ca8bd48001a0c9c040006080139d00a16880480809f6d00a0a88024080b2c7003860813c080164f03bec884020800ceb0199ec80322c59c0003a08000a702205c80020805cc9001d3880047e1140003222fc640010082171f00021c80da,
  0x7f27a4006e224408008a9f139c005e0800c3109b65880c805e658076808001990167c8801608008e901c14c8014080028708002f9039315001802f4ec000412ab84002a0998b800de13416c003023409c00e6080042d0692808052716d24003e080032b03d3a0c0100800595129e40800e0807f3d004b1c80060800be93ed488802a02a5a400101c9fd400560802d6106e6d8801208004e1003a048052a9af7000d2081bbf900033c80cc194544004208018671b507080bc0c2378003015a1f800dc0800167017ca080bc18b0f801f66fa5cc024c13bb94000e4bf1880024080654b0062808022310adc0014081650100019c800a08003a9005700804e589314002608012b900422880a202dd84000c08001190ed68c83f40f9abc004e0800233150dc880142014f00012081c7390001f4804608006491784a080201c3e20006c,
  0x4097a00054025758024c34596006ba0821c4004208006a101afb8800c02b29000380800d810012a0801602e89c006e0802795002dc8800a084e0b900003c802026a4fc002a08004273864d0801c6d6db80008082d6250000c880040581a0000e11056400a08c82fc005c0a553c0018080080f72ce74802e84af80002c0830b3f00008880a87597d800101abb780056082fc4b00005c806c02758c00660c1dc800780800dff001768819853a6e80264080051500c68085560800cfb21017480120806fbb000510801808013912aa380803805cbf0004608576b90001bc80360800cc7002538807e260694001a023be80046b2df1c003684c5d00020155b30001808002bd01f480800a84c594003c08072250010148056080a9370077d8803408002cf03ace0800c1dfb98000608002c504f2cc80a444797c0010,
  0x10970c000a0811069001440800c08111b30002b88074080003508000ad04f4c10022080158f009bac8012080099b28ec48803c0800449010e6080f0080068305040080080800c73006310801e28378c000c16ba24000641e5d0004059a2d000320899bc000c0807ba1008d74802e95b0c8001808008e90235688036078da40060367f44001a08000fb570e18801c27cff000720813a690013bc804403c62c005e0802ce304dcb8819e08067bd006bf4867206a81801e222018c000a01d1f0000e01a5dc0054080037705600c802808016eb10572c80667eced00044414688000c25b430003602dd7c000630a4a8001651db6c00080802419045b3c80723a50b8001208091030005ec8088031fbc005008533410001fc8034080012500db24800803a45400165535c000140800449ad08188084080be070006b0800c0802e01021988804c,
  0x1dcbf00004086a7800505a9e6800940800aed04cc20807a08103e50005cc84a4045b8c004e080954b004f48801604815c008a0cd06800140810c5b0002e08010080020b08003f500fd81003c080118d0178c880620800b0305a844803a0800eed02535080cc6360a800369dc76400180406a4001e0845c9100006080323b693c000a1a93b800140c5b40000c083bd5f000238805a66439400a608001250109c8823c042910011e080a33100305481b207e47003be085b1d70000b48048080e95f003c54806e08001610135b8800a080cc4d00035480200804aef000d1c8054080074f01ff648006080069d06ef20801e279f7c001e01c378001c08000b5200a90803c080475103e3b880062622540032080f89f000e688022080db8f0034a4801e176568002402b44000a20807aa500a884801404e23c00e80800191010164807401b17c00d212d5f80252,
  0x800397387bd88016081474100162c8030081daa3000564802a36acc8001408001e705cc5084e0080e3001180800419010fe0803e0927ec003a020670001208024430993fc80060800071198e40801801cb9000180656a0007403d53800160801da5015d74800e08061f100d19080580800d0326d6008038124f9000780f6a6000060801c2d0012dc803a08000ef080032b019861005c080050300d5b88028080023b68a6d88120080be7900085880f808009a30e31e880d6091464006c08017c9045834804408001cd0bdbb4801c8a2cdc021e080991700089880cc04f550034205f7d4000608129fb003ec080d20b7c44002875093c0038080009502059480645c295c00782fb7dc000c0a36d2500000c80380801a4d000ecc800a05131800189266b80066041ae40026051ac000ee30b8440050080110b001f04802808023350b0b44803e0282380024,
  0x8009ef001c9c801c08009e302e7ac800c827c04003c38b34400120803e29000528802a08048cd0009fc80060820699000378805c080008b1bc97080221bf18c00b008e774001e03e990000a08001cf08001f709798d000e0237a000405956e0012c08033eb080a18800c08001fd0d755080200802e6f08375080700802c9f001290801a080dfb5000ab4804e063d00000630a95401d2080006d0c837080e00809113001850807c487b4801f408037f3001570807c06d7e803201ac0d802a0080083300ac28800a0800d8b008004803c0804e9b023754802c08002a5031c3c800450c8ec00420800ad9013b48800c0800647015bd0801423d6880052085016b0000e4800c080089b55617c803808014e701fe64802808023ad035a0c801e10a4f0008010000132384b081aa03ff740046080205f041070803c02c2c8006208804e500001c80460a0e78003e355a14002813cadc0182,
  0xd5947800fa0801345024264800c0800061406014800e080079f033bc0803abe074c002438e55402f407089c003c080041b01ef24800e0800c5f904f28801e0813db300010c804207e1e8003c0804fff005890806c0802a650005d8803008000e902e56880c07f8608029e08007c300da648056083e92d000070811e3e322c0062080349700a15080168069dc006e1f5178004c08002410800727006451002a08044170052d4800201e3f8000625321c001c08242090002648002080003d080006506a811003003ad30001608005c9133ecc8026080abd3000218802e06ffe40114080049d0123cc843207c5f0001a08069170010cc8576083a25b0003d0801ea5df64007e0807f1300ace8801808005e73495388034080f257003fc080200f110000121badb4002a07d4f80042080085d0035b4802208009d90321c0801a123fd40016082762b0005a0801e08029e30008348072414fc00026,
  0x202940774081caff000104802208063410037e0803208000fb046db4800a0ffbe80014080051b0a088080280809aeb0093908032d5e86c005aab0e980012080035514390c800a57c6600024396738002a08009eb1ee8448018049f8c00184ab7dc000608033c1001f388024080004f080007111f0d1000802b580002808003471139d0800e29a154017e08009a3003558821c08011471936e080720818dcf0004a4802a0815f4300025880080800853011d9880345bbd50002008065a50035908030061d500064081b565000ac880f004b7f8045634119c004e084dd6700012080020800833325dfc8016080001d32ff7080204eb53000ea080a469003d24803c08043bd0029fc805a1cbdf0007208b1aff0000bc80480829759000674801c083134b000444803817424400420800af1055cf0811208002390a004481b2196988008aa007bc003a0208800056186d540036,
  0x3f9fc00080800b2d01b28c800a076ab8000808067ab0010b880be09c39c00147f9a2c001801e194002208000df01b180800e07a59c001208000a70e9d4080820804f4900da34802c082b9b5000664801e046be800b20fc054001e0800371005658801a0246dc001e0804b25003308800408000c708001a5016ef1003208001bb0df094800a08fb6f9000018801408000b3b17d90803c0d2cb801000802fab003948843e019fec022e08ec20003804bbb0000c08023ef0007a880300800199029c688036089b6750000f4804608000c168b440803223452c005a5d4838000c081a90001e08073bd00046c801008062e90007bc803001c5e400b60801b4700453880161116fc004272d9c800aa181c6400060848da9000148803c0800301618f208088080232f004fb0803c080191b21bf88800206511400784a97ec003a080092f003ed0806e08148a90001f48264,
  0x8007272a1938800e080080501d414806a9f9e280192080025108003a9012f0d0054084549f00008480a4246d0c002280ac30001408030a90620d8806c0800761609050803008250b50000b0804808000b503d400805408002ef923378800608361db0003348018081dc4001c0802bf300501c804e20b45800c808030bf00615880ea0801ad70017e4801c02d594065a0d7e68000608005fb1f6b9c809208002091ffb0880120800ef900112c801808001a505e69c8006080bb2d00072880600801597036278801c0c66f0001a080b53f002be4800c0801a05009e84805e080d09f000ee880062fbaac000c25d6ac001e17c088003c0809f9100f390801a14eb1c002e080006b6d5f0080441d1358000c02426000040800251009d688014080083f005cb0802a0802f4d0006f480665ea7d0005811d5a0000e0802c4100091c80460800a6f01a95880b408002cf03acb0809c2e8588017a021fcc072c,
  0x800b8d00322c800c03576400120f24e8000c080021d08002a5050051000c4479c8007e42f64c007208003e500f2188024145c9000789983c0005a08021dd0c56bc80a208007cd026368801814e4f800ee02f31c003e0800b6f1a08408010042ae0005c04796805f81fbfa8004a0802b3f00335c801c080079d00672c80300801a6905600480122da098002008c882b000028809408006d30717c080840f1e78001e05e434008a08016e1001668807808011831cb4688036081ea1f00009c80c025503c0042144d08002c026e7000641d3718000e080067907b7cc8054080059303ea148012080d29d000a00803c08000a708002bd024299017acb3a140072c4def003a008006fd00af50803205b7fc001801ac3c001c200f0400aa0800b15003eb081020a201c009494e7140084080006b14fba481d401e33c00022f7d30001c,
  0x3b30a4002408045130008e480a81a4e8400e26e96e801f408004d508005650039210220080065502cca0815e02a75401b039b89c001c93255c00300800fbb000f3c803608349a5000300801e080013d08001c100dbb500386e701c00480e8dd4002a0816c910000b0810e4bc61c0040080004f0800347106375014436e6dc0012080316d0007f8803c080134521cff0806802296000120845540012122528000a5197bc0018d034c40168356db40056ccb52806ae08001af06110c801c09348c003602a1c8001408436d50000b08046033474001208000b3754e00801425dfc8002808024bb040f38804408003f102510080cc065a5800662facd400060800029080008b09bc31001208009051e0374805a08000c705f428805e01df34000c12531c00500d5dc400400dfc2c009c04cc8c000e10115000720800c6119a8c48024,
  0x8010c9091a4c804e080408700da5880260801ec50164a480820800bdd002508800201dc44001e08004b1008068800c886790006a08002810ece8c805a08000b30800139090ee9008a0801d6312300c820a08098dd001a40800e847454001c0878a0d0000fc804229b18800180800779565a888032080143b0028cc8048d2e564002e0fead8006808020330050f8804e08e37e300004c807e08006df073c0080880838a4d0000908026080445300dd848076048eb800261f9a2400465557e0002002f26000fa08b1dc015e0800e75002210851408000e3016c38807202919c00088af83c001e0800251058508801025e55800062d54e40018081daeb00107480ec08abb4500001c807c088d565000024804ada58c8005810f7e80014080006502e400802263f99c002c0808cad00054480dc0804bb503ed84801e080010f080048b00dcb100321b9ae4004c0ddae400301c68240038,
  0x92a22b00000c80140800fb5001c24804209c8b0002a5f91c4009c3d96e402a041fa8c010c3062dc00fc0834f1b0003fc803e0805f3b005b88817e080052900c87c80c608005db0140d080020809b9500210480180800f7f0156748028080230b03420c805406eb5c01b00802593000a5c80fe0863fb3000178801e080042d00c8ec809a0814dbf0015a8803e0805c4b00056c802ec561600020080156b01af60802808029ed034d70803808018070027a081aa0800ceb00154c81020801cf30081088198080150b009128801e0801db30f8cb48022022458004e08001f70890dc800608002772c1e70800c08015f700a5788030097de800180808131002898806e153c8c004c03d5b400780a27ea900000c800c092405b00003c80660800b2d0141c080c80bd530006c0802291010018828e0852ab1000034801c44a92400c05f1c9c0482168b00001608001fd2c3094802a080d495000180801a0800ab5001b34804c,
  0x8001674086f08062b0965c00ee080115900177081ac0803577003068839408066eb001c508026083cf470001348012080127d250940801e081bd010008d4800408006f704abd4800e080d0ff000f208034020f58008a02af9c000e02bd78004e2d33f4002a081fc7b000178800608006bb269264800a080017f674e3880540801591002610807a080a4c00a8080016103ad24809404b4740198527ebc003c0882ab3000024800608000c506f5d0800811f360003008065ad00028080ee0a0e0c050408004eb0f708c827648975000023161e4002e8ccc100026080015d0e86dc80063506c8002e01b24c000e080acd9000580807808de33d00001080243f72f8001e35cbf40012080269b0709e880720c9b74004e69b24800040800c83175c208032081e61f00019c8076080877f0001b0806c080001f608da8809e1071dc0070080089f08cab480963eba7001da,
  0x80fad900096082820800761146c04801e080028704626080b402698800203b1148010c08005ad3010e0824227e6ec01180800b0300173481b6b45880002a1aa4140018080259f0011dc804adc1dc8001e0bb89f7000004806402631c000e08010790166b8806a08be7c90000248092021ad0009c0801c73003638800c085f57f000200806013ad40007c080121f009cd880bc080031d00ae1081180800b51024ae08176080059311311c82ac17f17c00ea080ee09002ea88034080089b00c36080600806ddb019e6080fc021fd800da2035b400120507500004aa87e80032415a54001008010513c8814801a08002810c0bf080180801933000d60802a0810d2300010480a80d6cdc004608009d90422108032084064002827cdd400020644d8005e0800c2f0a6f44801e0802db50006c0809c0803dc9000d988030173778005609706400ee08004a3006c608228,
  0x6694800620882f8100008c801229cae004e608a8f8300002c80768a62b8002a053b5c00240812fb300042c80480b73cc003676e510009e0bc5fbf0000048346082763b0009d8802a08011e7020574804246d550001458ca68002a0f50b4000474538c00240800d2d026dcc8014036484001c6c0b940038084c1c003008062d501bd1c806a0808aa30125a080381949f000b2080479902bb54808a0809947003e58806c0a9e60015e080008901b614806420f4b400fe02e520003408006cdd6351881d61ab54c03ba080125314e9b8802e08001b70280a480cc080098f007e9c802408060230018cc800e088995f000040800c0813bc1000758800a04b99c004e084c48003e0269bc00340d124400260801f1b00aa78805408003f5bd1c608004081fef7000408800e0855eb900005c803408006554fcddc803206d5d00042525bd40046,
  0x892d4019208004d505d360802608006bb018f2c85fa080010f08001fd021aa100062650640078080a60300c44c800a02a450004a52171c00882f0f7c00509857440046025c80000208006a303113c80280c3ce4003c05751c00329d3370000ac946a4004e3f8460000208005f30026848076325a700020100002bab8dd0803c50c5a8005804609800020801835045074800408001991f1ab48018092c04002408702c700006c803008036e90005ac809c08003fd0dff7480b408121e1000f2480200809ba70017d4801e08005cb230258801608001250ad664802a09dd880014168620008a08044a100100c802e08075b9008eb0802a7231d400120573480078111d38006008029c30709f8801208013d932d39c8008100000bbfac5c801c0800ce304089c803e08008db08f3e0802801e8700096080042591c0bc802c43a71400ea08005b301f71880b8,
  0x800dfd6974ac81c80802ee703b3ac800e2fc1e800700800a6f1bcfd88156081880900072c83a291d47801ce0810fd900087c802648847000300c337000520800a7f007bcc806c080276b0077c4809e08004c7018748800601ed6c000608000c7015b80805e02c19c001408346eb00034c80060894a5f000050803c83e528011a0bb28d70000048058c784a4003e08000fb030c08813608000bf07ef6c803808008dd00d9fc802e4ad480000e080771d0005bc8060080156b00b29480120801609030880800a0800f7f025f8c828237f54800e003e31804de0801af311e254801208008416412c8803008039cd06cd68800e2e2d4c00040800a63001fd48068164294000c08003d10b419c805a0ed7b80072080477d010cc480a208009ad76b38080a001a7c000020804be5000e548006353e30000408003d71287d8801e08055b10041c4803c7fe474002a0301e0003803bc9001f6,
  0x886c6f00004c802a080955d00924880ae0802d4300555480240800c25001e44801c08008270036b480300802fab005ba4803608008ef0046b0803008069490003308044172b680028080123100bce8802a09c714005c080102500d0e480ae080008908001d31530d1004c0801979007bd880540801d1b0237f080d4740018002a084377b0000bc803c0940cc001c0823d400aa0800c6106f3b08102080165500176c83ba543ce800120d1eac01f808006fd008a6480d802bc64003408007cf00543c801e0804d1b00e310804209d88ef00000c8162080045513b1f880060801511000fcc80cc31698c001e080b5df0002b8801a095fcc004c08001a3308f64800e080006b25b1c08004080010108002e30156d9002608018fd005974800a207a380054036f9000120343d4002a083f9d90001c88036098832700000c802440569c003c16c98c00180805c0900723c80320a72c990000088006080d5c7001bec805401da040118,
  0xc9db0001408007b508b0d8803a0836f400140c064c00240c6ac40064115e9c002cd4365c0052080051700a6e0800204b4f4004208006cd9524d880043872d000b608009a900203c8060080215f08c21c80ac080094d010704804e08001f301d1f0828803e8e0001a080e287000c8c833c081bfe50001ac80340800139013a0480804e40c4001c02e284005408168ef002064804208224e9000168805a0f7fbc0018081f5d3000594800e08000470800049c5a209000602774c00ee0822bef0000c080d29e1234004408b82df000014801607e078002a041b8c00b083309c003c049304005a0800cf1007fa8805408003c7008560801803e330001e3f3cec000406468c002403999c000c0800133080017b02001d07ac0802ba5053564801203371000e20800443028a1c80142c1b5c005208023e30c6c00801208002e303c6fc804a0801247011408801e,
  0x8056ad002664801a01a888004610000d303906c80140815e3b0008fc80220c3c60013e6e68a4000c46c944000e080069d01e1d0804c08075fb0004f8802c01c40000460800a850076448072c9add0009e08025f70903bc819c76f55400500801f51002d4480424d6488023e092091d00002482ae8bea600304080317f000f7880260800fbb07ab648018072a0c00120a395800d0080032901f2a8801e045bf4000608000e908001510590d10042083c2ed00003c8008080106912958c8066080025f01dab0802210bf540008080404500e71c80060803d2100a3d0801608003590160bc807a082bad10000d0803408027af0301088008027f68007e08028ed016c1c80225dda88005c08001156b4340803008079af0006a0801c08017c91b3258808c0807baf005c308096080ade70014b4827406477c009008000f1027e9481100e1f34047e08027e30393c0800e038fd401904b7584002a,
  0xfd7300060084be2300005082bc2e6b48047c0822ddb000220803c01f6480028080048b006af8800612c3e40026092e8cf000040806a080013d00e67c807e0839e5f0001b0806808006bb0036e0802a4f478c0016080006b38c0a0801ea25a24000208045c70010a080420808e790030d480040678b400960802e5b003f1880920816889000514804647b2d8001e08007450026ac80720800b577e0648804208042b5000d5c800243c370004e08018c7146a04801e080307907b86880540800f5b0021b08100080007f02eef0860e074a7c009a0800313267900800608009d9001e3c80364514b8001e7e15b40018080ca4b0001d4802c01dd7c001e0804483001ad88070080919d0005b8803208006410033bc8006094495b0000288070080038f008208802a835044004a1c71d0004c0800305052578801a5d8144000c0802fdb00af6c80466df5000066031b8400a43aa5040010,
  0x80065301825082c20c495c000c08000710266c480620803325023a70800658b1e4001e543ea8001008260330009d8802a08000b3024c5480841400ac0006080006d0800223046501007248cc84002c080031d00c91c8042080085d3971c0804c036a380054080065501bc0080060800b9300b70c805004e304002806714c00140237bc0016080111502ff1080800800dbd021f7080f41077d800aa08013d91c4734821035c5fc03b40801a931b925c812c22f2a4011808003a102c2a4801e0804b49000348801808003c70299b88006085c55100003c80443e2bec007c09daac003201de7800c40821eab00018080060822ccf000774800608a648300007880260800e1702e1148042029998007612237c000208004a3070748806408037f30038a0800658faac008008059210053e4800a027540008c080569b007fe88070080cae5001158801e0800a6301836c80480800595060c6c80b6,
  0x85034100020880a006457800201000065c0a7a88058080159120f14880daa96fc400182b8e740030080013d1f2d0480760812a0f000a08802407a13000247c8558004a08024cb02181480244bafb40048059924002a087b3dd000188802e0547a40008209f0c004c02d504001e080008b08001cd022f6900080803b11038d5880d8058678002208031db010344816a0800db70010f086e408022e10017a88090080595701f6e880460800ffd03e5d480020800f3101bc08806c08e93b7000040801049b1e000060edb1c001a164fe0005e01d43c0054080240509e4cc800c0466a4005a082ef030000f0805c0823b1500008880300801c09009a88801e08005cb00512c800a080151102dd98800e0800d8d005434801c08000c7080017f0340150038080134902d92c800a02b4100048080006b08005110547e1001e14da5c001237650000c0877080003c08287230000788140084cb910003e885ac,
  0x738a8400840805d5b00524c802e080003508000e30b2b31005414cbf80026024cac004610d5b0002a08006a3014e8c800c080191b003684803c080364f0010bc803c0c38f40014080151100842c8010878dcc001e0800335066210810e08018eb0009248014080003d080050b08c03d00ea08061cd000368803657622c004c08c1840018080dc51007e0c80060fb3e800b42ff01000b0080176300b3b081d431575800f4080099b002700838008016970010008354254d88000c2e55c00010080063d0def60801e1ee8a4001e69fee80036082c4d10001ec801208007731a7f48800e0805053000494805460c49c00040804645010134803091a85c00020804a23008348801015f5880042080246b0017948126081a029000d08802c24fb200010080bee7003a8080204a86c0001842ec90011e11270400e401b834050c08199ff0012348016080028d080030500e7a900f8,
  0x4a83f4005808003a9013b3c80260497f800ac080059520c5b0805c076508001001e0a800380814e5d000f088012080262906b95c801e136df800580b4618015e08182710001cc80e40801fe7119d64857008005b322c7fc803a08004270c72c0800e217a840046273e880006080227300321c802a08000c70d2168804a08037ab0165ac801226950001e0084caa500004080846c1d980022567ec4002a0800c0b008ca0800e042ea4007c080055728ffbc8068080052f0272e4801c081e0b30000b4802a040e9000080800137030f20800a081afe300030c801805bb54006c01ef5400320800cb9040160806408019a3034158801e080003b080008b0503f50002079e08001c75dce0005c01a098008808002cf26f95880f209440c00a2100005380ca1082ca0801b230285ac8442501048002415471000744128c80054206380000408173570024d88002,
  0x8000831ea828801808003b908a9b88006c0d8bc00244767c400160800e1d002208800803a2c8000a1e8fac002c0b4a9c00360800065089ed08088066cc0018c374cb800200800de7060cf8811e5abc1c003e0804273000410835e062ba403bc1301e400340804c7f02eb6c801408056b100035c80541616b40006264e18001c08004690ac38080920b1e9c002208197bf0002e88048062958007221990c00263d8148000c0812371002140801210a5e40046080556701203080e6080732101238c804208001f34e5140802208001759c5b5c804408004eb2456bc800a01b4e00078080003d0b4e10801e1212cc027008089c3000354809e1481c8001e080cb8700529c8042080227f030d48837e21552401ae66960000260501a4001c080077300243c8050082c7b900065c801008018fd068c648030132c24007e0800e0901ef60800e,
  0x324580010028c08002ca9b9d0003a08186b300018c802608001910126b080340800f310758b8803c0810e7f000d50804208000ef080026b055ca500b008007e1007874851002e2d4042c01dc3c000c080bd59000c1c801c02468400660d2ac8000e0b68e4000a08042e3000a98807805d1c800121201d4001e080c8ef0003788020080413b007cb88040099af8000c0811b150001e080846a4d78008c0460400006020b04002a04ace00034019f380012088b57700003c800208209470000d0804808008a50502c0804c08506ab00007880080816d170013e880a60810f3700108c821c0801741001494874cd156ac003c02698c0028d7bbb4001a2dd90000100807bb30017a08006100001d1043ac803c0818bad00030c802008019fd000bec803a0776280008081f29b000538804c05310000260805215007f3c80100800815017a54802a080018522f740802c,
  0x800827d86b54800a0801bd70050588014243ee000a0080004f0872a0800e987d340010080008908001b7060c2540b4080017b00c6b4807808338d10001ec81580480f4005a08008cb6b1998808e414ce400c80802a2500177482380801cc9185ba4806c080013700bcac808008001f3080023900bddd00782cc8340078128a4400f48083bc003c0800be9002124809e239f38000c0808021000a60802408008ef0272a8800408001b702d3308012080080f018f9c806e0969b000460802f0b056784805008023dd002abc80040836c5f00018c80720800d3d0f92588042c2cd6c03b008044c9001dfc80225e7070033208229a30003348028080020908003590120fd002608220910001108006027cec001004ab8c000c0808e1f0091d4802a05e398009c0800017808a4080b408004490063d8808c1c7b40005e080007108000e50a863d001a034fd0003604e71c00a008006f11c43ac804a1424f0001608cfdc000e,
  0x8502bb00008480805a781c00062d7538009009ddfa70000088028080008b048798806208000ad019ce480280816bb9001374804404fa1400242a805c00ae0800293008e7880ba0582d4000a0801499004da0800e08a90f3000044802a080058f0813d0801e080404300125c806408001a52792dc801e0809e3b0019508002c0121c009c08194210001b480520801a231d727081f4079e28019c20541003cc08004a300e6e8819e962a8400500802da100061480880849a0b000144800e08022bd004f7080460a4ceff00000c80840801bd119bfcc805c16066c001e08067c102349880460801bd90667a4800617ae100018082bce50000c08002020bdc001e21050000420c02ec0090080097700217c801808002f902648c8054080383300c3a480240800a85044a2c801e4e4000009a0800949006eac80a2080016108007c900ef59009208003e5076d2c800c0ed0dc00069787c00036240e0c009c,
  0x19a98800480808a770084d8802408004930032d0805c08229e10003e8801c179340006608000ad06113480129ee6500042063a2c00a808260a1000f9c800208006f1024908810c08001cf0acc208014956cd8003c080358f001ac0805803417003360813c5d000fe48066073b48001408009ef006d7080180559000018702490003008000ad05de3081360800b2d008afc83840801073098ea4806c1d6124001a0800e091e79d08042080392f00eccc8018031ebc0006080222b00a73080ac080076d5378b88020352628001c0800b3fabc06080f2182474001808079010003dc8004080300d0006e4809e087253500002880520868a130000cc801abd2ed0008403513800162b6fd4009c0800805002ed4836208002830070008054080010f0b4748802244897400061bc5b8002c02791000120800257028eec804602ee00024608009ad00554481380801c450397d480f0,
  0x4d16c002a080013308002cf06b76100e0080103f02ce6082ac05bb3800521ba04401564daac8001a0807faf00e47c80484af81c0028080078b22ef0c802a080283f003db0801e080f5c90001d4803c080007104263c808a08009f71cf9f8802a0e288400060805d670002e881260802a01000894807a0802ed30051f880940800151080017500ad4100f8086d3d90000508046080044f0035ac80a8080062b02975480420800abd00d7108030b84e5000440714f8003c13d990003c08392db0000c8802808000b3273468805002d48800040680a000500800fb5000e80808208019a3001b54801a080728004608006f1031524804a085bf6f000128810c08009c71161308182080013308006fb018f8d031208013d5002a98801215e0e400060f9bf80306080455300037c81063c4f2000080800a63005db0801c0c1098000e080ef2700014c804c0801e2b003534803c0381e40062034268002808630490000a88048,
  0x8012b9007a1c80f80800f4300388c805408be24300001c80b227f49800081801d8002a775484000a0801915002760842e080a5df00017c80a20800d8d207f80801008007c91d5aa0802c1b3808000663c3dc0042080026508003a101ea4900a03e6ec8004e05e044026c0d8ca40114080263f0133b4807c37ca7c0042d1c8e0001a0e9234002809192e100002480e60801c55000dd0801008001cf0e763080720803d9d0038ac80120828ced00031880240802c410834608050020ec0002a04f9ac016c080080f6cc8f4806e0801945001178826a0803fd304019c81985d4b5c014a0802a890029e0819208008830229cc8052080c9e30010c88006080007104f074801e01a6d0004a08124690005e480e40514c4000a89dde000420800f0b054e7c80140814d310007ac80ea427ba0000608015c50010ac800a0800a39015300803c236688000c0a749000c028a6d0007e,
  0x801105009e6880040800287009ae08036081278b003294804e080e8e500061880260800b1b001954820e085e56d0000908038080005908000e505aa01001c08021d70009a8807202b83c00baa3b0f0032c09132d3000028815c6558a0004c08068b10003a880ba08307c002a080005307c80080200800bb70016c0804c08005ad1a3f888012023394000e08d0f801f271afd4001e0800a39003818808a08394b10003c4800a08004bdd4e6e080d80801feb0293d080923a604c002808008ef00ed6c802c080e80100130c801208037d5001a0081e00807507008e40818c04c2f8002e080a64b005f7c80ba085cb01000078802a2966640042261a8000060824ac003c66eb1400142af5a4016608002cf0991f88114a155600276080019100cda4800c08013450100a4800811d89c0052080502901993880088028680064080002f0ba5d0805a12d0d4003818da5c00120801f750096f8803a,
  0x228a000126d0ef40030021d5400164eb430003e01a29c0004080013701a154803e0801ae30019f08040094b3003c80800fd9160de0802428898800ba20db9c002e28bf18002ac2f96400024e1a9000600800013345670800c121688005870f2d8006c0801381003e108084080024b050f2880a808023c9005ce8802418fa5001940802351005698800a0802ea500a8cc801a0b66800006189d0400760809f0500a068815e36d3e40060080035b10f87c8522082ef970001288022042d1400260800a6f0a32c8802a06895400300b4cbc0052b149e000420802d1f004f14800208006ad006608805e04973400ba0800277089aa880360804db300b37c80180a03d4100000c80140802d3b001eac804008005f300afd48006090f99700001880240c42f00018080044901e2a0812ed58914008265400001ac0801a4d00a5888060,
  0x805b01000318806008095e900d548802a08000e302c9048044080246700f2e48048080514700182c8010080116f02fbec807e075ff0004208072fd00092480080800841003efc803408001a301e654804e0939c6f00001880b00800e1d3ff178807cca6e6001f82c5170025808000c102cf408170081b6a3000320805a67924c00120572f8000c047450002238bcd400680a2b24000a0d58e8004296e06400ec08016d901ba6c803607768000940801fa501d95880ba20b9ec0032080028108005cb005f810016080259d01dc7c80020369b000a084ef70020008003b3019f30801cb09ef8013e08f7b4021c080610901f98c802c08035dd00cab4800617ad40004e0800d3f5b913c80240579dc00302e58d4002e10c6e0009c02788800a8056e0800300e19d80026087400b00013480820e713800a2080003d27b15480200a03b400a2,
  0xa667400985b3ba4038a08000bf08000e30aee2100300a84c0002e0800905135b7c807e0801d89000f788002080c103000afc801c0875e9b00003c800e06203000721052bc00e802880c001e08000e5080032905fbe100802762600088080100f1051b080c8080299b002480811e63ae8400ea0761700086aad65c00460cfa98000c0800a2130bc408020080006d082b8080160800c11002d6c801e080189d00cca8808c01ba000058044790013e083a8190000b4802a080016f01a88080241dadc8002a8c00dc000c677a9c0026bcbd80009a0800aed46572c804a2e5c3803ac0551a0003208004a3008164800c02060c003c08002dd096ab481382612740024090c7dd00001c824015d3fc0042671dd000b40800b5d1113688030763fa80010080d44b0003d880605dd9c800e4080267b002dc080b00805ced021320800a080184d008a3c805a,
  0x8004934ef0e080240b0a9800c408001f3037f50806c138e58000c03cd20007a1c282401ea027408013420cdd000a0d4dc3000680801867005120808a24bb6400160829f230000608446277d2c000608001910117f8804022c6980018298cc800c808564790003088006059a8c0024081d38900011c80280806f4d0026dc8042080013900c4e0808a0804e8b032664804a081ba09000b38800a469a04000c080ace10048fc8014080d2650026148136301ab80428080e92d002cc88024049ea0002e080045d2b0ee4804a084ef73000130800602973400120803d9d0004408070080024102f3a080481f73d000242d7608010a080049d045f8c80120be5d00024080c7190005f8801e22276400280800da3002de48018080a32b007af48098080118d00280c800645899000be080277f001a0480f0084840700003c805a1f860000aa08007d302c54c8124,
  0x3cf4a0004c066798002c0d5490004008d5c47000030802a02cacc00240801d990192e48014081f4dd0005b4805ad32d1800400947e800060801139001194807a0801dc5015818806c0823add0000a080648e8f7801ee080151718a474803c08008ad001d2c80583589bc017a08011150410a0805c080ab71000688808e2baa24000e08013bb00e890802a083d0b50000dc817e76abe002be07770c000846fe2c000c08003f500bec480180325c401441180f4006ca3e56c00780803dc9001144801c0807fb500d5548020080a6cd001c348004080102b121f5c800e03b020000a13da3c000205723800be08000c5080010d0774fd006c08004ff0b703c80202d67fc041e090e28008c09b36b50000208010080004903f4808020047840001e1d75ec002a08234b900011080540802795000aa8801e080033d0553dc800a1edcf800380319180054,
  0x461ec000400835e6300054080420830fdf000354801229c1a8000c080026b02010080540802897004d2881260800301009f0c8174a87f5c00080800e875d8c6c806480286c003808f8ac007008006110deef480120d6a5800500832b0d0000f8834c0808bff00246080505b73000046080b40d00015c8020082aea50007dc801204efd000240805383000a188046027384001e04770000b608064ab00035c80de08158ad001d08821c0800ab50072e0805808005c907c0b0802cb64778007e0801279009b8c801c0800175b3dffc8002c51f20004018f2a00036080017b01682480200800067080020907f01d0232079e30018608005fb5d0dec806e02c728002a0e9f24000a3d4e80007208003710111cc801a08010a3002a288064dc10a003963ecf7c022e080b4c700205880482e2f780008080b71d0005788036080045511afa4801e0e2c300010080018d1790d08008,
  0x80af6d003a5080143d8928000a0201cc00028f5e50004210430c003405609400440809a6100017c80c6037a30007c44c9b8015e0b576c0244098d38500000c812808010f100be8482200e1414009e080d711008228802862473800320d2bcc000c08000ef06bcb4800a08084f10005e880200802fdd0086c8801e0800c910101a4802853508c0042080824f00034880c290d9b4003c080a76b0033c48012080bcab000538803c041e00004c0251b8019208000b308001bb058c1500620801fa5012f808064080aa71001ae8807408008dd0cc5f0806408024c50a2528803cc0357000feb095cc0066034af8021c080ac39000b90821008016ed01f1508022559f44001208747950000788080080040905b6e88034080002f080003b5350210020080bce10003a0800a080066505a804802608000ad016300802208090fd008f4c8060080017b1e1a04800e080023301dea0804203280c028e,
  0x801a2300cbb88048080044302bcc8800c0dcc5000261ab774004617a228014a080413f001d4c810408001bb00c454800c0800aa904fb5c80064edaf8004c08000e94113c0800e06f9940048927584000443c73400720807207000c48812c501e100144082c5a50001c8802a0a6e93900000c800e040d78000c030d40007210793c01cc0801639039234820c0235ac002408005d111a20c805469c584018a08017b91756f8800616d31c001a082a03d0005f8800a080025760990c806e09a618007608045a30010d48026d34b40007c08014b70040988056290cd400a81ac6b4001608002ef088c2080e6082a28f000b54807208000b508003a108d11100b80800cb3042780802008001c1016e408034701b08006c080042717e80080c208017631cebe4805e0dbcc0003c080011b080017b05806900f6067e0c00b0103c0400b80803445000ccc811408002e70088a4802a,
  0x6bdb8025e045dfc004608020ef0010508254080006d06cc6880ae101c5400520800755395418801208145f300015c800608006df019998803808016a9000a288016080049307950c803c080004f0800095054a8d006695f0b800ec0801505000aa082528bcf3c004c08052c700182480660800049080017b0baa9900063f3e34003208012fd001f48800a080ce510005f480060800c830016c880c80801e6d001808800a0800607171ffc809c08003b9038acc801e858f90000c083d8ef000468801a1ba6c40004080083f00867c800c0367bc00da0453b0001c9f7428004e01ab1400840dcf1400200800cb50036bc801e1222d8000c09f0a00010080357b0294008108080002509d650800e1d0ffc0088080683b0098ac801a080048b3b4890805808001911af5208048080363b020c108062087be630000f4807008020c50fa35c81620803b110265688026049dd401ce0801091051700837e0800989004ce48136,
  0x20d6c005408000d318cd1481dc08001b700922480fc080762100850c801808000e30330ec805807934400ce0802911087098806008007ed003428801c080000d08000294c92010024073b7800240279f0007208001f701c1ac800c0800a3d003624807226d69000720803e330100bc802c080682d000a8480340800c410fddac803c68eac40078080014b08001c104a61d00c8100002967a63c81e4080045d00393c807201f8a8000610fcec003c08019a3001224802043ee14008a08f7bc1000010802204cf14001e08042f10053d081200802e5b01ec308180bf90d0018e080224b014dc4828c0871d070001148044080037306800c80420a1cb0003c0802f2901a1e8806008134050006288058080004f058488800c11ef5000181356c000200cdf00003a0800cfb002acc804a080121f003c3880781085a8006008005b30055b8800408019a90165c0803c218c28001e14c37c002472d6140086,
  0x8088030007c88062080038f00fc648078080729b00025c80d00ccd44001e080026500dae8803008019150598c880380800b51001828801c0800a8b00f6f0801e0800935099e04803c0801a7b1c56fc8032073108001608df20100002480360d1640007a08005a70036c48016080c8930046e080d459adb80012053bb40406080005908000893635b90116080a6c10001cc837e0801d690221e080100800313396480800c3103c800021c4e1c00640cfedc00140807edf000484802e047ce80018c8d2e8001878a5a80060080af4f0001f8804a01adac000c0277f4002a43254800c4081a1730000908050142510002201c1f4002a169818001a08517bd0002e48004384ffc0024059b8c007a34bf40007606147c00c80800eef00150480fc08168dd00037482920e7e28007a02639c0024080d8d700083c81140ef8c40022037380005a,
  0x1fa0800181c24280046093eb1b00002480080800059080067903091d00120802ec100e2a880221e293400060800223029f88805408133810012f0802a080065bc824ac801a0802e970014c88076077acc0282081b2800080b28a3f000008864c080cb35004830804a31ba6c00280cca14001a08012b306a4c880220831c430001448054080d4ab00042c806009222c001a08001c11da6c8807c0807e2f000540801e08003550764ac80080843bad0000748048019fcc001e08001d308002bd015ea9006406b8e0009e08768e900002c807009786c0014091b38d00002c8030080721700370c804e08002f909ef20801c0479b800061ee67c0030080930100032480140c5e94001e022ce80042081710d0007fc802e09eeb3f000018809c0801c09142080800801e8b000b41160380054080351d0007a0816e08007137bb764811a082492b000eb082a008003d1004a508028054fc00074080142f003f588268,
  0x89f61f0000ac817e075780017c033698005408028bb02f7e0809c08018d9258238804652a46c000609beb000320be384001c86c7b400d80802f75012204803808020b9163dd4801208005c9014f908072cb1dfc001008025310006b4803e4d251003a002c37002be0800a63439824802a3b9ee0001e5d342c004408029e900355c80160810a41001a1080120800af125e84c80c80800e590856c4802a0c9a880024ca952000781958b0005a0827b450001c480e8a75c74002a01ae980008080028d070508800c0953703000010807e04d9440022c53070001a0803cc70060dc802e08000130800125140d6100a40dc04800fa03c3b4002c0800a930159a4871e084ef55000390801a03668c001c111fcc000208004690092e0805408003c7027a78809c081c1750002808030026920007e139f3c00220800a7b06bfa0800e08009fd00860c8006,
  0x32c5c005808000350aeaec801e0800529002f5880080809521000338802a0415dc00f40801d090009b480c24cd9c8027c97183000a6080013901746c80027aafa0007e76e40c005e080a40f003f78801a1105cc00040801b91079ac4805a08984fb00001880e608024d9021e5c80100800047078a5c800c080080f0121ec800e08019ab0021c880041ba9b00050b64430006a080ade70001d4800609e43000b66fe9d4006401d19c04084fe48c0068683884003637b7d000660801e89000cdc800608009f7bda8f8805e2c0364003c0887c250000848468080064729acb4804e082742d0008e880300802c5707d9e8802c08029ab03ab20801c0e77980030557c580024080531d010500804a07e13c00660802f0b019fa08012087184000c0d7dac001e080bbf9002a58801e0730b4002a697b080024519bf000060800f59306cd480e4,
  0x8008ad262b708094280968004e65205c001808002ef36471c8062080319f09740883cc08001bb9f2d80825213abc40004080611b0164c4800208046090004308018447fe0007008000a701f2c0808a080b10500759c80560802fd100a100803c0849a65000338801c0f8f100084092a1e9000018800847db1800520804dd7000324806c0800d7900d194804e08135a9003660818e0b710c01380a94d400e89f870c00060809f6d000408802408d78eb0000308018080275f000840801a0801aa70047e4801806208c0090081551b0006ec800a0a4c2800fc0800b1100a950802635a17c01c0caadb4030608001eb01f218800e080009521f4cc805e01a7000048178a100014080812f001738801e08000a7080049d03158d00240819e890003d4805808009f709954c80386b779c000a01c77000382e2020001e08011d10013c4814208011c503f120811a1aa89401f40b04040030,
  0x1b62801d20806e3b009b64852a01d170006c031628002208055ed023e14801e0738a8003008007550505f880126376bc0048835b54002a0800e2f24cf9080140803f0d00a88882b0080017b0b6388801408023b10473808010080085f00222080141112a8002209a4fa900000c802424939c008c080060d0c73348078033c14000c080486d0004c480040819ce500075c8042080048b003c0080148bad08001644cea4004402b4bc0030080629b00352c800a08002e3009f9085b4081a1d10003688040046a88004809979dd00001880060815f2b00012c80624edbb80064561720023008052c700b740802a0801f4904b44c80b42ff4a4000a446b50000203bc24000a08006b90315188020218828010e0800d69097f0c801c080452b0227dc801208194a7000960801208015b50019ec800208018df009da880127316a40024195a6c000408009d9dbf1d4801a,
  0x801387130240802a4be4bc002a0805a670078e8803008002810ade78804c0e8aa001042740580040080063d03895880300fb65800300801b9d06cfd880500804255000608801608001e730f26480300a5b90100000c80200801b23002c74800408091d900036c8008080022302050480660805f63013f788006c5768c001e9c7ac0002208023d501b20480420c64f8001e0ad8a400aa080152b0011a883b4080047f284a80808234bec4028e08005e73bca60835408378230003a8806208079c9000aac800608000c715f5488016081e2e3000384800c0801b6501cca4803e0800c95011228803c08002230b8e50800410cba8002a08025bd027f24802a0210000020080076da741408010081680d0005a081b22cd85c007e0e254000e8080055d090090803c01f758004408006ad2a0ad080780800335018880803008000c5034160801608001b706cb4c800e08002cf04d2488004080486b000c9080548aa3980020,
  0x811171004608800e444c04000663eab000480801b2f01fcc0800a08003d10cb2148096443400004a080064900e78c8144080348b05ab4480f00801085045824806a957c3001fa11411c038ec1a520000e15ed7400040800b1b0c0d2c801e01d7c0000e0802f410009dc800c080068301c8c4809a24be98001a0800977007eac8042080003d08001eb5d9761003a0821d670000fc80721fcd280038080539f0048b8807e0b636c00a608003ad115ad080302cbb30000603bf04001a2c28b000040800a9f16d7d8803825bd18007c080121d002b808024080021d087bb880860684f400ea198de8004608013450264cc8050080043f005804800c08080ab0001f480ae08027e30026088004080011508001b70d2151000688245c00600824791000474801819af4c023008002dd03588486940801fe700108c803608028030027c0801e0800313021bdc800808031430073b48022080164f12a2308038,
  0x80042702919081320800ac1cda3ac802c0800185015674801e08010c102a0e880420805b2b015694801e08006a1005668806412075000980825fb10001c080300800c89001d60800417b2a8009c574c20000c7c01b8009608023350339548102732828020c58ccc003247db1980004080094d5982f08038186080007e05bccc0012080160f0a9160804cb10e28002c367bb000c40800161dcd3888002085f47700008c803408002b306c41480a89da09401102165b400ba0800209080038f029b79007e080013db732e4805e0676e0000e5daab400708961e40026b53648001c0800167015ae0803c080c3b5000ca8800c084f32d00015080d401dcf800d0080d62d0005e8808425e780021808019b1045290821c0c6f98014208b20d50000248050080207703610c807008014b10ee13481e6080e869000bb88012025ac400180800aed1a3f7c80740800fa300abd4800a,
  0x8000adcfd230806601c73400322e7360004c9040f80048080db8f0017e88008082188f00026880041ae7a0003801cc100042329a7c00d208008ef0023a8801e4007fc003c08b834001c08006bb002e5c8030474474005c0806b5f007dfc800605b618008208000ad0800445031ee5002c080040f0059848198080109302d67c81b63010c002b80807321000a90840c7da0780026080e40b00394c8010080f02b0002dc80384982fc004808014bd004b448028a3044c006006429c00182ffc64003c09362400aa1d6e40001c080074f0071e88036080fb7500474c80260be3100076024c0c001808475870000fc80301b48e40020080043f08008e100356d000a0800053158400803208004ff0157c480120800a970a2ba8802a9ef954006a19acd0017403d9f80254080079d013940804c03c4f80044080007f0333a08078080068300b3308160,
  0x8000c701add08012081e58f0002fc804e080289f012250800408000250b4978803c0849ef1000090803808015cd0620c080220800b23041a0c804e173fa000060800a3104d1e48020d4d26c00ee08011694f75c8802a06183c00680ca9483000004804203a7f0004602bee400de08090af002bf8847008016bd10f988800c21acf0003a08009a901c11c80021ae07800460803841010e3c806c0801c8b001fd48036080013d0b167880480800b6f001458821208013d5002444807c0800d0f3bdf24805064333c00840aa92400460800067080010d1f1149002a5e1c04002421372c00201eeccc001c06d404002008000df0cb9bc8012080029501a410800a540834004a08002770e91b8804e08099c7000244804808002f902980480ee08001af072d80801401f298010e0282bc020a264ec800120807eb900ac1c80166a846800ba092acf1000024805408021410020dc835a0828013000078821c,
  0x800a673fb64c800e162f080046052c2c00b008005cb004c0c80540800abd0711a480240800977004ba48270082e93100007c840208044230015e880cc080013908001cd0ddb11002406be8800222586e4000608004fd3aa2988042028a7c0006080016708002c5012b89002a080040700c4d4806c059ed4004808006830ff5c480606079a400024b9308001c09f2d0003c0800b2901018880320811fcf004b5c80100801ec700519c806c01d0ac0008080020b080028300a47500d00801ec10ae33c810a391c5800d0119868011a08016c30323dc80ae08556990000d8808c08061ff005810801e0800d6900120480840800455484c0c80180826a23000284803a90e7a8006caca850000c08016d90035b8805acf7f8c008c0833043000074809c0801ec501b764802a080041900b4a080dc8129280054362e8000120411b400b6081c687000950827408092bf008568812210efc400060df1780024,
  0x80671f01c4488054080010108006d901592100060817fd1001c94809a080bc6f0011a080aa06cea4001008007d30062948014080083f78394c80100802e7f046efc80540804f7500a314802a080aa1500a758800e080011b01181c800613484000547fbe4800580817e5700022880060fb5740050080b8a5007894828c03fe94010802fd5400060a3188012e08018c7000ff4803a1e124800a406e4500036080f6ad0013cc84c019cdf4009c26028c002aaf4328000c5c45a0001a08008153d14048048094d5c0028080006122e744807414730400100802659011b14804a5f5f70007c086c5800080816207000208801e495494003612ce8000300800c95018820806c36e36800340809b1d002a6080120803ed702259c800e0800b8d015ee080584cdfd00080080860900361080048970780008857518006c31e70001c008009059d6080801e,
  0x8010c9213fa08088078c30004a5d1964003c04e1cc00820800e3b004680807e085884900003c802a08164fb0001b0802a08572750001ec803c082f9e300078c80060c0378037e080bc1d000204803615ec70000e1fcf6c000a04824000320800c7301535c804c080018d0800409010c7500c256fe400012080521b0003d480460800d0f0020d0809604304400aa080d7b30067708012080015100b51c8046082b7e70008a0820408003b90ee578803601af4c003208046c7000bc880780801aab1128b88064125cd0016a05e4d4002a08016150213c88010080401b0032b8805c0428b0002a0bcd64f0000048042023a38002e4aaef4008c1a402c01f8baef240208080010f0137ac80240854c670000cc80240808e7f002904801e080080f006a68800e08016d900156480a80847b1b00013c80463bdfc0001e0800679008f4c8008080ca9f00682480220800eb70024f080a825092004ac,
  0x843abf00033080080335e000280800313613410802cade34800f608001cf05a514807808002e30083a485160800acf0daef0803008005fb896ed0802808002570873c0802a080becf006aec802603c0a0000c0803ae5006b98800a08032770051b4800c3333b40012080024b03a7e880a2080df01000d8c80f002774400120800209016410800208080d700929c80060803cdd00dde080580257d0003654a56c00c6a083180048080025103fbe8805c082d6a3000170805805ae40009e080233504f8448094d1517c000c080336700567c80480cf0b4012e5d04180030735cb8017402339000060802ce101a284801e080260b001298805a08455e300026c801608041330022c880300810b5f000708809608488c900012c8048134004001e038a30007a080a4c3000a1c80ee08046df038ac080ec174ed8026e08000ad120e1c80e606dc40000c6c1f48004e08167ef001aa48036,
  0x825a630002308012080c595009f34800c0a13ec001203c9d0006a0800d87348e1c802608014cb1350d0801e0801a350123148006498b480040080009d0794e8804e02637c0014256a0c00a884de2c0322082fcc50004b0806e0800b8901237c8118a2fabc000208095e9000b20800c08006c51139c88018097b2800e20455340008080006120e2f480ba6fb81000660806b0f0002bc80ae06297803d20856e5d000044800a027750001e03a7ac006c2d75e400788430b40012480e5800240800b470107408038082225f000d7080be7ca22c005407d63400b408018d7006f9c8008040fe4006a2ab6a00138026d9000720810337002dcc800e338ad0006008010f3001cd080ba47a98c002a0801b6b000878812408006df00bca080a407ed5801aa0800d552431e4804c0d2c6c006e2ade10004e0801fd30746d48022,
  0x8073ab002364800e2839f0006c080020bab6b688024080184d183f10826408046cf005708871a080156501417480100838dc500018c8018030d14001a08eaab100001080046246a8007e08026ef04a0348026080adf5001e20800a097251300000c8012080e08f000e88802a08007c38a7584800205ac5000c4069078000205ecb4006c0812b57001234801c2f0d9c0020080020b01214c802863aefc0048080079f012114801235d9f0000c0f36a8000c65640000423a8c0c0072080001f682908802c0509c00010080c95f000720801ea32c3c00a808038e100a9d4804810f50c04fe0476e8029a031e24004808005c90358a480300a0404001408af8fd000044800c0822ffd0001cc803c80a0ac003cdb2dc4004e080332f059b888096d3ef5c001e080fb470020b0804008038a7002bb080145185e80064bc2a4000f013c1a00008,
  0x80018508006a3011751001808001b103aee0800c03d83800340800577009de0807408364e50005f880a00800ce3007f6880021a2214009a080047f24c900807e79ffa4055a080220f00131081260a423c0046cbaaf8003c08005e7351000803805d430004010000172b4430802c0849c5b000068805ea7bca4003e0803bcb007b8080d00368a0007e080954b0006fc801e075fd800560801d5d1bfa0480942bb4bc001a08064c100f560804603e4fc0014364c0400c40808285000a5c826a5bc17000080800f2900578080123fd6c4001e1a2d6000b40803f0b0077c880ca72548402b2080340f0120c081b61ddf0c00360d7478004408146f5001ea0801c08005b302d3d880380935bc900003880ae1b1e2c000c0800347080064700bd7500b8073ddc001a0800d0300136080180800fa7025370801008005f30249f08080080241900283080220801297050e5c80064c9b00002a,
  0x128c58000c0801b471d2ec08026189b44008405776c000a080cb3b0039d8808c08000670d9040811295da2c041a0484c800d20800107080010d01283500920931f2f0000208006080006515c23c800a08000430dbd8080b6080205f0281b48012080015b3e4770802a080687100050c803038098c003c080c71b0003d4801c2246640048031e840020238ea4004e08041bf011c60800c32e888002e021954007a0800e1d001108802208001850ac0ec812c080419300f504801e2c22600008740c3000062a9a34001e0814b3900026880ae08003b300e7d48186080422300052080dc0c8328009e080031d5035ac84da0d7f9802220800dfd0051ec80040a78ec000c0801c191c21d48054080360500885c800c080d3690032dc8072080503f0023d0800e080062f0d3a748066080082119d8b8801c238ad0000608004eb7712dc800602aeb80062080c2cf0047bc803408000b308002bd06e3ad00fe,
  0x55d43400f60fcf50016e08714f700017c816c073fa402900d22bc013001ef9c0008b08b1c007008154b50000e48206080021d4cbd4080280800a63014f10801e6326ac00240321fc007405b114006c13bfec00be0803d370501f0805008033c100407080240815edb0007888004080016f4dbec0803808f41000ac13189800081ba798005268bbcc004e08000950d3e48807208001c1080026900ffcd005c08002d7010f9480b2080074b025bd880564c8f5c04140b43440070080040735b674808615fd18003c0816efd001370804864e2e000ca0800295071b8c801a968eb80024259330001c080cfa9002ef8804203369c00420801169011070801208011c303b54481e8080035b0071d4801601f8f0001272746400480800ad9025a64822e08001bb171420800ea5ad4400120e5be0004608009f50213e4800c08d99bb00006c8012,
  0x8077c500733c800a066120003c04a62800320801f51006ff480e8080325d006ec483aa24d7e0009408035dd0044b880201f394800ac08137c5003720803e01b69400cc08104ad0056bc80ac598f44008a080042701ba208050080181301c3c08136080022d15ab9c816408097cd00c0ec818c07d4c4000a0805a1100e6a0805c2e58c8000a080e101000204801202be30001808001758e17c0800e810e9c002e080271706bbf8801408193790003a0802408019c701bf588064080002b1d5dd08048082ab5f000480818e022664026408032a70023cc83460800bb9006bd0800e01a54c0018039394000a2446b0007808306c100024080aa080e4af00011c8028080247d000a74801e0800335674a60803e08272570001048016027e28000631ad3c00dec5e95000a80800443025c2080184167300092080085d001c64802a080018563cec880041121d00026048fa40024,
  0x8c9217000024803e08006bbc655f0805407ec88001611f90400320ee8b8005a08127d300067c81742f7ff4004608018eb0045f0802410b318001408023c5085940807c080ce93004ae880e40800133735780816a080177700c1cc80e801e33c001208005ab05b4588002952bec000a080189b1e7c20804402f01800580800a3906e988802608026150328548004108c0c001294863000680800eb100dee08060c927a000cc080568d002b7880cc080e90000c0636c8007208004cf0b18548010080019101b95481b20805e0d0005b0829e179f4c019e08002f9009e58836c2069a0003c63cd0800a808c760d00001880bc0761600016123a14007a08004e10dc100803609098c70000348006083ff80024082d92f000140801c08017c90753d8801a08007bb0561dc804e98b468001c154500002c04a668006c4d51b0004208078d300046c800c,
  0x80438b0003d4816c88aba4045608006ad05c190800e08002230946cc80340800257010b6c80aa1ba238000c44ef00002e3adc64000ca2b21400449a349c00d20800d1318cfa080180d1630002e080295d000ccc801e0e8248000e0d5c5c003c02ea14002a080056500e9f0804e3218fc00fc220e64001c0811a3d000ad480440f6194001cb2efcc000e080dcd300123881f20804a87010e648034080040f14e494803c08b437d00006c80de08043e70006d8837e080b0410017c4809804d24c000a0803f7d001ab8800e69a22c002402e7fc0070080421f00219c801402c57c00f01749d4016008000ad01a64c80121c8fa8001e0802b3d0007a48030082061d00056480140803b5900ed9480160800167080022d01297900b0207188002808c250d000018834a0a1cd4000a08000f1080025109d531002c081a705000148801e5065ac00360967b8b0000108022,
  0x803841051588800e1d1a6c00840807b35002f6c80902dd1d40036d86da80036085a7b100007c801ccb8d4c00723a55a000181526d00074080434f019d3880280800293016db88036080134f2f19fc8014a28b94006469e6f4000208240d9000988800404d010003208006fd0030f480c608830c5000020802e7aaf3c007208016a90a54e0809c031ea801faa787d4006c317adc049e080401b0100a081da080120d03ba5c80520800239067278803e64321c000608000b5026f808064d9bbe80006080321700084c802669bd20001c08003370270d8802a08029a700caa48044041974002853a9e400020800ffd0062a880580800455008b388096080ae49000b7c800c08000d3080038f047455004e08011f50060188012459f2400780803119011604800c080031d00ae9c8072080007108002e30213d9014a080047f00483c8008080cb99000c7c8084388f3c00280b44440074,
  0x80124724e34c82240832b6700088480368ca658007e0fe45c001c0802e3300618c801e031908001803bf2800020fc8d4006408004ff003bac81e664a3700078080076d1d4fc0800e2e513400300806521000584809c0866d401ae0800623bbe870806601e924030e8d67a8000c085acd700007080427f6e440030847514004608342d9000240806e7550140034023a3c00321cbf880034192330008008006a1003bb08108080010f080014b022661005a0810c81003f6480be1278f000d208529ab00005480b4082a94000e09cea69000008803602842c0046080692f0229508150086502900009081bc08068570031f880f6080015b26baf480480803373001824806e097360006671e63c006442314400500e8ab4000c11da04001813deac0046080e6290076f8805608000d315273484c80369ec004c08aeb330000248096,
  0x69d58003008001c1080023300c5a900360e29cc014a080102b005cc880283019f8031a0acfc4000603056800100801efd00e8f88036081a9c90000e4805608001a30580c0803c0803661067688804e0800949002b7c82e6080d565004920822e5712e4001e08003e50055088068080d531000158800c1cbaa00018338890004010bc9000b0125270000608006a3003bfc803008016c3001e1c80526a8b40006808002a504cc308004834cd8009e081b8030000dc80485dbc440094737634006c0a9d40d00000c803294265800e22b8f9c006206115000a203482c00ee05379001a008001910466d081320800c7325d074806ccc952402b00816f6900012c80bc0801d4b04852480f6033050002e5bcee40018080141b01b09c8054041bec00540801cf30316bc801208005a7006db0806e0c6c14000410f1ac008a48a638001e,
  0x802b8d0047208298080375d0007b082300800dc9001fd0814e021294001e2cfc28004e2da104003208009e30157e8802ac4f6fc0160080022d013674801208000c503ea008020080d0990001c0802208009770a40f48038080378d000584800608009f7001900807c20c028002636b5f40028080107b00926480440805d3d02047c8078029054001212c97000460861b8500024c80a40838d3100004480e80828a110007d4842002f54402340801357003774801814934c0056141098000404ffe0008c0c225800240801d3502b4c0803008011fb0112a0800c082faf700026880760800151096c84800608632fb000030802c08008cb017648800c0802ba505de208036080af8b001664807e0222c8002408000610659f080181b7e80001e080004f08002811a983d007208017d501ca60804608026c30056c4803e08018d900101880300804e0b000698802408003b304ca30800a355b3c0044080059562657c8096,
  0x80006d022b1480520246d80048dd347800060e6d8400262c87300018087e8690000208024304298002e02229c00140813c990005d480122346b00070080033d0d8b1080260800f2900284c82080f072c0026064d480012b161cc00340391d400021580f800582a2cb801d602092c059e0800bfb75b040802a5c13cc0048ade86c001208008c300f16880a808002390064f8802001b4b8000c0800f0d0010f0802a157a240036080101f00d870802e0809d9700b04c8068154ef4007e080044300f9f88012082df830000bc803a08007792dda70819408082930015988058476778004e0800869242a0c80e60801a4d0027b0802808000110800355448e010026080690b0074b4800403fc0c003e0800167027a90801808137b900010080240802659010d48806c080673700d6a0805808002e305271081b00802ba905ff10802430a218003c0829b790008d08038,
  0x8001f7025c6c80220830e6900045080140841eeb0000e880100d98d8003e080266f02bffc803c080002f080018519f745001e08001a56385a8801c094e60000c62eff800622705540054080159101cd3c808e0801d5d0033c083560830b0500064c80040800dd54b762c806c17fbec004a037760008a0b690c00060805c4d000400803c0ea6e80054265fa0002e0806719000a5c800c080033d2f6a0c8062a157c8020410bce000e408077cf00e27880c00916df7000038800a080160700498c800e0293a8000408000e30779a0802a0801709009354808028871c002e080008908001510604b100607693b0008c4cdc480010080041b08006830039a9003c0800067952e00802c061448004004def800c85f567800e80304f8029408113170010e0800e0c86217000004800a080181300a1d0806208001670a874c83580d7afc023c086940300015480280800dc900120c80140805d550003348078,
  0x8003b901b81c8006080008b05d810805408014a1002598806c080456100069081520918bc003c0b80ac01620803c85002b10835a08000a30dcd5c800a0f2b98005a4f35e4002a0800ec3001aa0800c08a599b0000a8806008113bd00115880120805f570050f4807889123400140594bc005e3563700012216eac022e08004074a535081282003c0003c08005930d5d5881543d76a00074083518000a080084164dd54801408070f90021ac800c08095390069c480100b09040002080025906eb40804608003a1026cdc808003fcd4007c0807d770009fc80c608000250b9190c15e02312c02460947d9d0000388010090b95f00001880560c28c03000004806a46a6b800840312c00026297df4000a080236310b4e08068093420300001080a608002a503af5c8012080109d001620804208020c5008acc807e0800b6531ae20837402e738001c08002f550ef80800c0800c6d0f0e28804a,
  0x4a5c8002053dc98004e0801c73000b14802a08094690075f88012154acc001e0400b800fc08001b7093c108054080035f0754d8807e080023b01348480181a9bc40060152ffc00220a8cd8005601c19c00364d9800007c4d31d8005c08016190037f0805e0813f1900077480d81d9c6404bc06aaac003e0800d5507d6b0804c0225d8000e32833c00a808051f50004f48016080062300a5c0801a0801d9f00175c801ea7bf7000a01da51000c6080684500050480a20800c2f001a4080bc0806f3d00033880960248bc003402835c00b63713c800300818251000208803a080045d178cbc801409193c00840a6ff4004806f40c0052080001d204e70802c08008710031488036080f26900038c804c0800bf554957c806804f4cc0288046b0400ae0286a8007808fb18001203dc3c002e1393c80036,
  0x8000d308000ef0cb8f1402206f15c007e08007eb7b591080ba153e040030ce9c04020007e214028e09cc80041e08009230030e4801a0230900016082254900146480140802f45008f0c803c08000b3028e4c80a2080064100dd0080c001a3800006033c5c0022080028d02cfd0800e17044c0022080006503c2708030080283d002850806e6c514c00280d857c001203d1a0000e08033b907faec802801c7c40012080083f2ea8b080365ef9a4001e0780480018c540780014b5cb5000de08022630026848022080745d0003308306706adc01ec1a8efc0116080031337a18082f20801ead107d248048080bfdd0041f48054081494b000444803608024c5000c48802002c9a8001820bf7800100807ded000738800e0806371000e8c80180800851014e6c804271d038000c0804c99003980802275cbc400ea037098006008001858b5f488018,
  0x800abd0635288030024018000e384164038804d49c00e0080028306232481de136e6000140800b51014a28800a0802c170068c4802a08002bd00699080320824ca90001c480120801fe10ff0c8805a0bd5740112080269f0410d080ce0804a2300206c801803e80c001c055734006c0825c6d000e4c8002085dd93000130801e12bbac006a08000c5022c80c06e04b73c006a09921000d20800815062b5c8162080235900b6e8800e08057610118cc801c7aef2c01d00bb93c04d2080274d00165080025303a40058061554001a0801d3f008f38800a1543ec00ba081fa330001e08044181a68005408036ad00b110802a06e9a40018479164005a0c4828001e0800a9300640c8004080352d01bdbc801411f164000c0452fc000a08003cb2d34e0806c118b480026185ccc0036026870003c3f3da8004e080132700f5248006,
  0x8015b5154190809a0801ac9001314800e20d2c000040801709000a98803008021130250f8800e13df84002e0807fcd0050a0800c08003d111878880c008069f70015a8809cab74d0023c08014bd010418801c080010f080033b0113a100c2080608500895c803a08004256d6d58802a0224f400681fada40040080021d46d9c480f20809b5100f3e082bc0f85c800b408000e301b480800e2c950400400806e33001c748048080183b12e8ec8014080d39300818c801e01f7500058080223900144080267d4d1c01fe72800802b03ac9c80038034988003605c5840022080010f08004cf020e990014cd823000840aaa801000008805e0800ceb007164801e0802033001b908036d4184c001a90343000660800bc301b724835a10ba70000a7051ec001405faf400220800bf5005250800c080442302c7d8806c3ccb40003808008277e28d080181787e000b20a062c002a,
  0x82a5ab000a40803a080be27000b7c800e08058c700a4f080040c6c48000208027ef0494bc80404211dc002608002bd01757880064f84e400160800e090032a080800809497003a6080c4025cf8002469b8b0006240833400ba9236a8004e1ac53c01140260e4004890a13c004003657c00680834fab00043c80c02536f4000c019e5c002e08014e31b5b8080c84e0fd001300800fa10e8b9080d86b3760007e2a104400d8080134503d11c820a0821fbf000f6080200801fe700b9e084a4097588000c080644f000980802408000e508008830106590040080975d0010c880240800283073050806e08001670800359056a0500342ee4d4002008294850000948018099d9c0028080008908000e37f2925005c03f91c002a418ba0002ec16b9c007208033eb0313e0802a080871f0055bc80680fc96401fe08010e7012e00812608785d50000a4800a797b200008,
  0x8038d7000a9c803a08000e900f9d8800c08010030063c0805a0800bfb0aac64800c0807f6100938480180802eb70a5264801408007e146590480d60809a57000210801408153e5002ee8801c03b3d0002c677d68002870a0b8001a65377c002a0800a6301a4e080a808000c7017ed080460800fe9001f2c801217aae000d408001750e3e1886720800eb900cc4c822e0801bd90028a8800a076c7400360b00e800020c169f900000480045c762400360800a7f011b80803c08003a1060f78800608099cd000204800608005290550b0810408356f90007d88046080328d00e4e480500824ab50000a48012080ca8001c08000a7b6e86080180484b0000e067f4c0042084db4f0000d0806a02a3b4002c080027703fa94801e0802d71001148815408004eb003a8080560875b40070316b9c0038080742d007e448046129048010825eee806f017c4a800240801ea10027c08012081e793000444806e,
  0x1093ec0002113d6800060804dcf005ce4803a5397480014080f257000170801e09bb12500001c806608050530032c8800c058150004e0802395000884801e071638007004ac280020080163301251880400809b45007248807a0806c7d000e748012080624b00d00080ea08040b105bb2c830c08002d7033e2c80c0081b6d3000fec805808005bf096a2c80742738cc0414055d6c015c0865995000244801c08001250e0cac802a01b030000c048078000208018370047b48024080195b01393480460e8da0003c0631c800180a4958001a66b854002a0801cf3067db0807608025f7012714800803bd64000a0800b470070e0800c5099e8004e080f403002064802007a8640034080008901e8f4805a1e3db000f2037354000a0bab28089c27f9e0005a080178d003a3c801008003c707593c803008002090074dc801e0803c97001f5080145fe4f8001e,
  0x5a5218001205a3d400300ca51400640801d41013fd4802a080421f025788802c8daa200358766290002606b284002a8209100036acc30400047bd71c002a08002c50137b8808025ae5800720815dd90001fc804c080cea7008b8c80021367a8001c080068313e0f0804808016cf08ebc080140859ca10002a880180a6b31900000880040807efb007320800e08011d10040fc80c028bdcc000406a224000c080063d003e94804417516c0034080829300c1d4800208167cb0005b0806c08765b300002880040800043080008929aab100721e2c9402d608006fd0039c0807e0800047080061f08c60505dc0800b15c4cb9c809603af20006e08172b70001f480180800b1b17320480120a58a1500001080168ddcd40030080009508005030370d500f2080337f029e40801c08947800020800a9301352c801208001cd299c20801208000df064d5c80400a46d0100000c801a0c36b8000c0826887000d90800a,
  0x8005bfd44e908016080037103204c800e0801a23007888804809120e100002880ee08039bb0004a480b019c2ac017ab4dfa80016087259300002483ce113e00014448c098001008000430ccfa880c808002a1344f78806a07adcc006c080e78900033c804e051180002c080044f0f12c8800acabd140018080094301eb4c8014119d440024087e7f900007c803c0800de7094d4480280800265017c4c805a46e918001a0f664400160804d65002cb8809226c3cc00cc08312e90000f481b00bba9c003c043d5400360800e350042f8808e0826e010001a481940a82ec001008001b708005cb01188d00b60802e7f00081880a0080010f104d7880b40801f510917a0805608001af061a7480f40800e0900597c801222198800020800905814ff4803a080007f08001910a4d310036080357d003054807e97b3780192035b5c003c081e29f001134804408fad403726e968000ac0807f6300d6688008,
  0x999511000018800c08001f34a98e0801808003df01cb308014080017b00c628805e0801faf016254801e0674700036047c04001a0cc55000060812be9001094803608008bf007268808809e07bb0000188074039f80027a05ed64002c080676f0057f480a208001199cabd082aa2ec56c001e0a512000300800025080003d1ab801005a08aa5c002008001750189a4807008000a3080015d0661150060bd98f40054029754030208000ad1bb6c0800608001df08003a901750d002a08025f707112080300800713006e0080180800fbb05e370805eb7f36c002a33a2c0006c080099b02629880247f1a6000a47eea9800040803af3003510815e2d32fc007808022210012ec803a080026b09abf0822a0816ba9001064805e080005306582080c00805c09001fe08008080a51100499080846067880004080c66500138080303ea2a00044098af1900002880ac08000a73bf1c081380806cfd0023d0800808005d527c4c08078,
  0x8594cd0000a08096100002fd3309c83ca01da60002a080065302ecec801a034d68007c08000491921e08006080187d0071f480241dd32400800802afb009bbc8052080c56b0001f8807e080723b0004ec80d208054df000348808c0800815003250808a08004d5080062b00410d00e20800f171de9c881b8b39d580028409a88007204299c000e024b7800be0800e8f0d4afc80060801b3b1be5b0806e0803e4103be64808808063c100285c801e08013870fe5988008955a08053a05404c001c0809bc5000534801e03f270003c12e388003e08001cf08004eb00da5d000a02acd800680801b47002998804c111840003c08000e9dba03880bc08093950008908138073d2001f8080015d015d30801c100818003c080446f002f408044049048009408013d5007b30801a0800ffb021b6c804c080e0f3000474804e0802abb012798802408094e100c060809060f8400020080000d196400814e08000c7018a5c8036,
  0x800ae7004120801608023450032dc800e080008b080010f18690900c608019ed03c56c801c02718c0018080125f08c70c8032080057708ab8080780802173000d9080120800ef90015ec801e990170002a634394008a048a880052c099fc00260eca08002a083864001c044154003e05279000b80800bcb1a98e0809008019a3014c40810402e77800a613f4c4005c08b1c170000648048101c8c000656ee98000608010a51ad3ec806a0d5048002603b9a4003c61902401fe0805cc900a74884b60800bb900153480120812a370000f8804e15ba1c008e0e145000141f9e58004608014b706173480483ce91c004208117a9001338803c0301b0005408013490014e8804e0fd9ec00c8080b7c10003a4806a41ad0800360284940122080ad3f001c2880fc42a8e0002e0800e75001dc4802008020fb02d5448010249c840002,
  0x21a80000802ed90002a2b1fbc001c54498c001408037070513d4801608021e5082bf08026080089b0089b4803a080268103efd0802a1786a4004e080010d4f57e0803e3c1a140028080035900453c80420800a81007830804a1a8b940010080d6a500054c803c08000c508001c1032ff500ba08077b3000f30800e01da7c000608000d3018578806a1800005cd491c8032121f100048083fba7000200802e09e78400680801d41002df4810e052ee8004c3d12e0002a030cb4003007503c000e0809a55005450801c0800259010d88800214548c002e08019db08ad38807a210a0c00d608007bb015a38813e0803db500090c82586cf90c000208044db000548836408040670028e0800c080e48f00730880aa01be74002e0c6318002008002ef0053c8802aba06dc001e08028d5008b1880dc0800377139350809208002410913348048080258d002adc801608002935add708068,
  0x5f3b1800040800c95002820803c026988001e8956740090091e6c00c8032f5c011a2d7438007e02356400c6084c39300038080220801139002ff4801a08020a1003e78800c0b4eb0001ec16e34003a08000e308003d7013d41002a08623b700003c800e08014bd026510804208006df05585c800c09688c00120813c7900221080d00800eef0152108138080005306bd00806808005991d845080be060ec400300c56f4002a080aa5d00180086147e75e80184790230003e08017d51d9e1c800c475214001e08002a500680080704c2420004408000470ac7f8800a6d8054001e01a718000808004c1007058800a0803e0f00aa64808a083d3000742d8288015ab5dc04003e610138002405f9f0002274a63c004208002c5074bc880181bfc1800200803217009e08800a6416ac007208001150da88080ce08724510000f48532,
  0x13004400240807e550003fc80020800751009280803a0802b550084e4802a0800371004e1880268eb1240016080139303294080c6088f6f900003c80080800a67004504801e081a4590005188028058f6800540806b9300b3d080a808006f1329a608176080023b080033502b295023e052848007e2fd324024e071560007c080ba410046f8807e09bee9d00000c827c080003b08002e309ad95004a01b6e000128b3154000608074e7000bf08028081df770002a0802c12b818002e080011508001d30e96f5000e08004d500391080060800b232bc03480520801aa70c53a080b628edf4001e42b09800520800f4f003d14804202e950015606762c000801bb5c00700d854c006e0ad708002408000c1080010114c1b100048f593802be4f69bc018e080037318545080c41f9e1800140804f7b0065c080040803dc1001b78807e01e7140014ce69fc00040800d3d05004c80980802d1d0205ac805a,
  0x80236300268881d608006c5002c3c80289152dc002608000890800493087e61006c06aad801421435d400506bab8400584b7674002c4e5c2c00580800aab001fa4803c08003fd00fd5c84740807033004c2c8206080048b0514c080480250d00036080248501083480400802309002bbc80245dae54007205c6580020037c58000c080015b08003fd013641004e08016d91129fc801202e7800046080089b014034805401a4240150319284001e080178d001dd0809808000d38f3540803408070910004088002028304003612b458003608006d30330d4807802251c0046080b54b00048081560803b7100408c83f8aaa10400fa080063dc32df083980800abd005140800c068cf800b2080009d08000c1111d2d0008cc1c0c002808012790121a480060801d410cf678806e08007cd2a473c802e080116318cae080200807a2300e7a0802e0800b5d150594801a3465b0007c080353b005b988006,
  0x1a3d0003c038b6800ae08151190020f480020d6528012066353800d80801a870715b88016090938700003c8036080187d001d70804e2948f4000c0b373c001206454800200818df100009880940e43f000321089a4002e0812e1b000990807a080727f0030d48046da09d000da16f7fc00060802be709e65080100800101059d30801e1e4d1c000c0803d9d01b36c817a080195b038ce8859029de0800640800ce50022e080740800d8d06c2c88018065a2801c008023f3006648804e1b957c002a08002230800281025de9000847b46800520801afb02937c800208005172b50e0801c16630800500824f850003c8810c08011270031b080aa08011d10085fc8028084018d00021c80360802861000a20801402792800240800053398690802a080a8370034248070080438d0040bc803c3ad1fc00262e77f800240398b0011e0807c730119ac80620800d813343108064,
  0x801b310044b8805602996c0010080098f047acc802c05e32400120964407000010804e080071302455480ca0800ef9011820803c0806f8f00bd18803c0800f430028b0800c08007457dc208802c08003d1029c8081f6080112d010cd480fe0cc148023e083225700005481e25609c800040412b00032981a6c004208178bb000118800408000df08006a101782100620bbbbc006a18790801c8080329900067880680800de50065c880227ec4a400b603cb38009c03728000585672d0000e0804a7d0003bc803c0639ec005208009c70108a8801e01ce54004a0b4f56100000880160800cf70dd16c800c0332c400660802d9d001ae8800e30beb4002e08139870008408060c46f8000080803db5023b70804808043ed009e2080b40801c2b01a018818408009e3a87ad080600801e2f05d630806e9f157c00820a5db0009e0b95c401ce8e427802880800b238c0b28804c,
  0x82b0490000848024080202701830c818201d37800100819bb90004388062a8ac1c0024696fc4005ec083d000e6080352d00bc9c80160800d010026e8808408002cf115a1080201486700078071e600022080280d001bcc8020080359b010cac8046080060d02fa308212081e77f0005b4802808003fb0a664480f205af68024408035a100c4b0808401b9780182080452b000adc8072080477100c5c08258b60870003a2d89f40056a5b4b0003408003d1064de8803e08403c70000ec80060824db700008080480f6e50001c0bebd8007e570324000608bfb0008c082ffbf0001b8803a08059450003248006080095f0ea22880440802b3101889080e20800a3900c744800c8fe044023a023640020607fb64045a08000c732d180801a447b5c000c3ee57c001e197e18001e2b690c001cb0ce8c005422017c00209eee340022,
  0x80e833002928800e0abf34001e60f520002a080020b007d3c800a08000b302d25880b6080062f00bef4804c080009d02b88480b6080144d023ed880460800f67027dbc868608003df8554d0823a080453101dd9480340bfebc001a14d0e0002e08003350667a480388fd25c00221e8cd00090432f30000255a99c00220825bcb00013880e608281ab0000ac80d60279f0000608043a9000dbc800808004bd55cc94801008005150e9634801a0807ef1007c40801e19131400404b2c7c00200800d0f311d34802a100003dba50b0801007bd50000c080e54b0009d880680806947001028819e0594c4012cc21d7c000408095e300171c8006232a400078080c9bf000b7080020e4cdc008a0815263000248808e060dec01fe08000891708e080d25eb7bc01d601b8f001860800ae500cf1c80580800373077c94803e2628e8003454fa50007a06eaec001c,
  0x22794000e081cdc3000188807c0803c29023430803008005ab018510801e0409d400c010614c00600803f59002ba48098080009508001a3029d75048c054fa4038e0814da30003f0805628f6040016b081e800124e762c0012080a213009cf08086083971900014c802a0458b0002411f0f800300802383063028807008016af000e88801e0e3bd4003e081fb9100095080ac2448a800260e25c4001c1ea8fc006c0800e4b33c45c80540e1c2400aa08001af2c9440801c0800b51023a78801e01e834003008005b3004284801a03dfe800a80800e57004c88804602d36c02220801b370030a88464080116300103081d8080021d46b4e08006081e9a90000b4802c0304dc00360bc59000240800f4319e368801c2b1850001e083e1af00015c803803f794002a080011901a81080588881e0009808027950e245080220804f7b00048c805043159c000a,
  0x801b9d002ae4805c894524001c0800a217f95cc8138080163d1730c4803e0800509005680805a0801db3000964804608003470324c0802c080003b0635a8800c2ffe90001601dd8400420808a770043e0830604220404e808343d90003ec818a080e963001710804439c128000c080015b0147b0800c08011fb0072e88076085a7090001148084080009d02b2e4803808055c90166ac801c6a7cc40006271650008a0800943014874801209bf28001e080e0e300012c801408051d300187480a06fe244006808a0adb0000a480120800061080017507e701403c0813cb50000f8800660532c000476095c003005337c0078080018d080039700c33d001409cc99300001483f6038a70042c066308013c04c44000200800a754e7a008058081eaf700057080422e5c9c001e8d59d000900798f0001408095ad0044c8800c081d5db000190802a080018503c1348024dd4cec005e080036d2571d8802a,
  0x5d740002e08058d50003e480380c7efc7000004800a0800161016fe08036080671f003b7c80a208007bb3dfef0803c01cdb80026aa248c00b84446e40060080138b38b524803e3668c0005e08023b10d1d0c81b801b9dc00f40815aab0009e481c8027ffc004a49b7280010020808016e08015c51941b4835c08009ad0128cc801821b9cc003a08003710061b080020801bd7029ac48046082a57700006080060800bf50e4d2c800c1067f4005003146c005ac4f67800120805ed900655480180801efd00e76480ae080a6ab0012c8800a01ebdc009c041754002c08012cd00676482b6bb5c4800d4080134f091940834e0860ec00a2080013d080082100ed21005a08020e3000be480060cdea000c41dd9780038080006b0587c880221e090c003207c90000a008047050006c080420a3c14001e08010f318e7008050271820001e080652f000fdc8064,
  0x82aa3d0000b8800408657ad000150802a080026505bfa4809e0800ce500790080ca080013340214483cc08005d102b7ac82d608ae2ad0000a88056080101f21ffdc801008009e302063480540801f67153d2c80b0ca835c001e02c3a8001c1001a0001a5cc62c006a08001c9025e18807a080027766dd248048080a0bd003b6c805a0b396000643a4ef800080631d8003c08154fd00079080c4080a1ed00e928807a682f54005206fff0004e05d4440002080002b0f5e70800604b5d40018080249b0a23ec801008000b302e6d4802a08065110166208036080028100db6c8038080fe57003b74802a080fd6d000290800c0802eeb0025d88012021a54006a082b04f00072081c408026f50b0518804e0800a7500745c826802084401fa0b501801489a7448008408098510010e080025b718c002e0803fd3001ec0805c0801b91006658806c0801ecb0010f080cc0821c47000d58800c080326b0005808120,
  0x93bc400e608047c3000cc8806cdce1f0001c0820a3b000df8801408009ad001850807e559f3400a608000a329bff8800875b2b8004c080453104008080a80805bc90017d0802a0800b2d05daecc0062537d0001e080045d3b71bc802608008290034b880340800067684de080140bb4180046a2cf24005408010c1001f8c801e5656c8001e2fd96c00120801c3d0cbb6882f0051bd8003c2b889000100825dbd0002d0806e0800337021d5480e40976b8500001c800a0801951016818822a01b9bc03660573b8006c08000df080023b04b141001e73765c001c0804327000abc802a31e2280008081b90d000dd8801001d3e800720802ff9005574800c080285d02fe2c802006f49c003a08007ed022f38803008043c7040ab8803613e9cc00060800083049ec080f68f757c00120f1e9000200237b000a808d69f1000020800605a8bc004608041350264788038,
  0x805f5d001278802c01cd600024c6827800e2082388d000084803603bc28003e0812fe5002e04800a62185801920800f59001a4c816a080cb59000da080302ac340001205d94400400800fef04719c811c8697c4000c6f9c1c00120f3388000c0860b0003008066c50013d0823297d394002c4f92c401da04a540019c04d418004e08036f700e03480021d247800581088e8005a0807a1b013d34804208000df09708080060286a400360808f2d0021d88068055e0800160daf34002c0867571000074807c08c69400026d7c9800040800fd901deb0801a087712f00008c8046080058f247a70800e080de61000754805a5fc960011408005e700c78882c4080008908004eb0584f142b8151100001c080c97d000948800608016bd11031c809c4b15e4003c0800fb500132c80060c03000048b6c250004407019801ba,
  0x2f138002e08024c5000a7480140813a3f00061c802a08005150055f08016080100f07115480084d08dc001c08001b101c86c800c05330400ae080139f1ffc68802c3b8e100162081dab3000c14803a080006bbc635880084bada8005a4ef0dc0162754fd003d008028510032d080143a3378001808017cb005a58805a0803f3d00a8bc803008004d503253c80761e358800680ae7880010099d1eb0000188006081fd3f00057c80ce0b9aa000a80822325000070820a080044300358480163641d00030aa7030002a08008e91ea3a480060646500020080152b01c07080184bf26000421de8f400040409a40014028c4c001c19ac64004803c7ec000619fed8004e08040eb0022a48002045c68001606a9ec0044286874012a32ed700438046a40005408c38cb000048805a12374400560219b800a0,
  0x80050b1f94b080d00917100006728f640026042508004654bde40012080028700ab18c1040801f51062fc0800c080590300b1988066080443b003e848018080016f0735a4801608009a30186008026020adc00282aa3bc00200f84bc00b808041110083c48030081d6f900144c801e080005941ef6880300800097cd62488086089464b00001c8022041ec8000c4cce3000540d01e800a80800bb707b7388078040788003e3345d403ee0800175018c908062082030900007480100c2db40008037d2c0016081dbfd00075080180800eb903a2c08036080032908480480e4080089b001a04807a5707e80276080307902be1481ae26a5100062080120d016c9c80180805dc10089cc800604c4f000460800e4b002634808003ebf4005e528a08002a081e75100009c80920800e57571750801c0806f610175c881140807ce500d23082d00801f0f033f30801a080007f5a6f2c802a,
  0x8ef6630000588060080089f1482f880700710e8002c08e5100004c31728001817afa8000608004cd1174ec804808078d3012c3c805a397f3800200804ed10020688024c5a7400034042a6803aab6e1a400a60812e0b00031883da08e03e10000148046080011b00d368813a02596c00040801f9d0095f4802a08033eb0016f8803625b3e400142319c4001008019b101359c801259c7f0002a03078c00200800ab501a0d48048019f04000a046cc8000e080092b021d94805403413c002414059c00284b4f44001a3fbbb8001e08057c500106480e208000c72e114880142652a0007c08007c90086e880086406480034080033d64a310810eb78c04008c304394007c0803dc1023004804a08003fb01be3081c008000710a875080da0805a0d0216bc841a178208002e0800b1503666c813408002f504e36480702b9f2c001a,
  0x8000f108001371187bd00768f28900020083c5db000050801e08025730ba4dc813e0bea08023408000e5014ad08028565980004e08001af08002a10212dd00bc1ad20c005404adec001e0800eb92d3718802438d340007006b3a003500801feb000bc0804008002a52e68c0802a080010d080016f198f25005a080460904f428804e08a2787000054801e08098a700036080d2080d1c3007854804208005db004c0880720800e355cc8a480420e9850000208002cf00579480280c9a2c001e08006070369c0801203cf6c00420361f8009c08000a30cf8a0802c02ee68001809bd6910000088006511e5c004e0806a4b0024b080ee2a768c00080800a852b462c80de08005510733488174080279b0008e082da0abcb401dc08026ef08e7b481321d747000b8a928a0007a50c24c001c08000df080034708b92d0006833fb8003c021a500050075290001c080031d4f2bb8807a03c3c4004e,
  0x689624000a08097b1007c388044080113910a53081ae97e71401e20803059000cd080ac081399f0001c8806609f14400260809f3700e440802a4cf2ec010e04fdf002160801e89001d1482162a22a8004e08008f5001c848004080110b00f06c806c080003509c5c4803201de180016091d4c0030080bd4000c080009508003fd042e4d001e084f27100019880080b5cb800460800059080018507827d00f24ac638000a08009d9063bac803810d704003c080263f062fd480340801297098304803e080009d08007eb01c769007e08000fbd7a6f480c00249f40010080403f016074805a093239d00001883800808f5900063880100857a13000168814a0800b4701ae1481fe0308b800d401db900070716490008a4d928c0008080075100247c800c08010c1096cf4805a080366d0069208012080d9810002bc80c00808491002474804c0a63bc003809901c007c080062b03075c80420feb9800ce,
  0xafed8001208d7bc004274f520000808006a100a9d0801647a54c0054080cc2b002b8c801ac5106800103fd338002c13327002ca26576c004c0c398400300805ad3001b24800c0804cf303222c803c1d0124008c0815bd100197c806408001df08002d7048edd402c080260f00091c8016080018552c830801e0363e4000c08002bd5121b4801e080116f000fc0807e08002f50b0a24802a0c05d0000c01b948001e0801345009dd4807a0a4ab8013609f81c100000c81aa56191800e0080120d10e4b8807e376cfc001608159130024008140166280004607a40c007408004270be6dc8006625000004008000fb070380802a1a09dc03b605884000040802e850005b880d2097b1450000248038080043f06af5480369547d8009a080006d03aeb480480800ddb02010c802a08008271b0ea0802a3b70b4001e1b4410004408006d9002408804e,
  0x1ea5803483b5388004c080008908000e30d5f9100180803b5f001b0080544e4218007e08059e3026fdc802a08045ad000708808615c1e400461079700018080085d0249c080200810bf500050080300802e3f03de2080220368040006080a9390050d0801408364fd00006880cc08001c9080027701ea91010208bbcb7000014822608007270ce7c0801403176800900811881000928816808014b700135884c808198950021f880280a2f78001e109524003e080d68700677080340801369005538800c0826047000c908006080042d00837c801e080064d82af288012080160f000edc80986d4534001cd61c4c003c08735490001d4801408005f30101fc8004060fb400200847cb30000bc80281b23c4002cbf25dc0022080189d04ed388006080396b009774801e08006bb2d1da0813a037e1400960803edb001480801c080040900c9188020ae7c28010208059210072ec803a08024df01cd108048080025f047400803c,
  0x8011a1026a54804e3008b8005408095cf000240802408002b30a98a88002258be401000a1e02d00000c808c13fcfc002e0803551009300801808099d7000630802c080e7c5000ec88012097f695000014803a0807039008460807a29c1c400466941a00030a9e00001260a3d4c0032080037104b7f08070080c93700015080180855e070000c0807ab634c4003c080a3b700125c804870252c00100e1ef4003808474d9000134806c2a588400dc14360400f808034570101e4804001cb3c04a00804c3300059c806a07362000da17029401c0080755f0007bc80c808096310001cc80120802dc5047378801e080250707460c8052080010110c728803c5371e0000e08003ad08c2b4801850290c000c08001c963a31c801c08015bb002a9c803c08024a1087c548032238f180010044418008a0808bdb00306c801e0696780080080158301ddf8807c0805045005b808194,
  0x6c2690000a0463d40462081b97d000228802062d1780018022958001e08005bf06409c80a0051bdc008408018b90772a480d4081d95d000734800a0800cf1001998800c62b6b000320800ffd019204808201c21800da0803e230016c480a2080254300e45082620a8e5a700000c805a0c652800085a2618001208011fb06dcf48046d734a8007856ffb80018084ca4b0001f8801a08001073e1ee4800c20d964000a08006c500763880665e87440050080247f0e84fc802238deb800743226a0011403a6880064154d7000aa50b43c01a45e76e400c00812c1d001e7c807008478c001e080055d0085388054089910001a281e9c00ee01f44000f00800067025e608006080240500ad04800e0804625000598801c32af00002a0806085000a4480980801b5501705480ae080011b1f11e081c8080060d00331083244c4c480022,
  0x8001e7b692c080e808010930025b0801a19c0b400100804d81026ba48024080008308000b3114aa500aa1045000048085e1c90000b0807865a980003008001190154a0800a71451c000801ad5c0052080032b30b71880305e0a58000e080946d0001e480240f37c4006a5682c0002c080a4f30013e8825807db2800045278500042080010f081714801a1b414800060800dff3b9bc48016b5ee40005001e560033407df58005620c8cc002401caa4002e0800011215688805ad3278c005464248c000608038dd002d00801408006530b984880a27ce35c0058a21c8c00aa0807271003e3080461563b4000c083efe3000144800808bd24d00006480b20800c770058c8802009745b3000028800a047d240096080004f08001a50ab1f9015c08002b3005940821e08014990092a4801208039dd022820800a0800d2102175c806808031910792c4802803db54009e,
  0x26aafc000a083b2510000f0802609e6d40028074fac002cbf37d400a05f018400d4080095f00d21c804208093b50001908252089a96d0000748144080457f000404804c08003a93003b4802c0800bc303c284804c080016f0993b48024080006d0dfc148012080d2fd001c5080a208e43f100003c8086100001d09c740824c08003b3005b4880520819ecb000534804266af80000c01a328007e080b705005bbc8032080903b001fa881da0e8ad4002e080560b001008808408026270636f0800e82651c00100804d59000ec48018080375d00e58c801e15d78800b41a1960002408003e54864f8803001c4e8002c08005bf00c0a080a00800185080021d06ee21000808022250d3090805208019ab03bd848062402fb80118086148d00016880120808777000ad4804803807c003c08056f300029480120800c6102f028817c80ba30007c10b13804041b6a70001e1291ac003405e3140026,
  0x62adc00040800a13084ce4801ea7cca00074084ec430002188016080010f2903c4c01208034d300a368802c0802ba500c11080100803df3001bf0800c08005d57ecf4880902db32800180800a9f516318805408055070042608050080c347006380802827ae9000060816501000d14802c080c10900395c80160801f4b032e20801411396800060809cbf005a64801c01e4140002080049333dc90801c08084ef00046880bad4e38c00120800089080013918c42100620804c2d00661c802a94d8e8004e0800115564014805a02f28800be46178400fc0800a3d010c14806e032b28001008322af0000a880200800599036b78807003ee38007e058e0c045c38633400e0080d603000134800401d46c00328a94e8004608183f500015c818608054c50007b08042080e8a50001d4825408046cf010e7c801e67bd7800820841f9f00026480382c9bc40018a2e9540042080004707a120801e,
  0x2862d000901a82b0005212528c00a808001af753d448002697a0800940b86b000502326d000d60ba12c0146097a98004204e4f40042022c90002a0d4d4c001c0802e3308c33480260b32d800040800eb703d89080660803fd30009cc80260800277646df8846c0802ba905088081ca7bcb840136080006b1a628080264f1e4c000408006f71572e480540bd60c00f20800a4900ef60805a01a734009427675c0050080c2d5003644803c097935300002c80160fca80001e0802fdd04284c802c0d745c0018081c2a10000c4803402457c00da0212e000340800935b4ead8809024fa0800060648fc001e080002f08003a108f9d100c808017cb04d6c08012034c94016208062090120c880340899bc5000030805a080619300051c800613f0b000720800503003a2c807e356f1000360803b11001a1c857208000e911780082ee,
  0x80082303294c802608004813637e8804803c938009466483000ea0b28b4003001f55402a01e0eac023c080428900212c80e2379b00011c0b483800241c6d800012080052f01df2c802e990000002c0824f9b0001e8805208000b53c70448084055b240056080009550bed0803c08002a506569880180801613003718809c080011b9955d08060086e0cf000110802208008e10564fc805008003d7080089f00533d002275781800500801b59001708808a080269b00071c800a0800137044ac0800eb0ad0400180c02f4d00000480a2080006108004190315b1001c0800de54ea128805a08001f700cf9c80540803bb900239482e40801f0d01336480160800883004ed8809c080006d08003c702b111007a080357105f78c835805f454000208005bf011b488022080f115006894804a08837910000d080220800223127a1c8048081d2010008c4801e0206a000745284880034080014b08f37080240801e71000f1880664e843c0086,
  0x3c784009a052110009e31705400640d70dc004a08007c91744d880780800287037e08806408017f3003180801e2fd234002407335c00720800c2f09112883089fd238021c08004c71c1ab08252093cd400180724f4004008008bd0136ec8012080062b3eb728804808027a7000d38801e0801bd7008db4804e0478b000440d091800040fc7e0000201e634011208003fb0278b8808c0f9ee0007003c3c0003008001a300a7a0805401bf48001208e3cd100003c803cb5a25c00020a1a580076080856d000a14828208356ad00019882304a519801740caea000a8080594b00c41081ce081293b00101c801008009a9061b0c806608003e56f814880080806631000398803002f3a800700801c33011aa8802c08001190535a080221a9bec002a0f1d88001e080128f000dd480c601c380003e0816699000a3c800c02cadc001c,
  0xcdbcb400023ccff8001c0805e07001ad080ec081534d0001e880180b85c8006404788000480bef5000f80801945002600800c27440800400f5418005408003d100cb40827804411005080933c000f66dadfc0038080116f0019b48066082f4dd0001e8804208073c900104c802e522cd8001408004a907ceb08046ab81fc001809a4f4000c6f7494002603b6b0000a08007c90023348038080ba7d00680c8058035dfc000211a658006c02f360008a03ebac0046080207d000b40802008025d90137808058085a7000143f2d98009a08043e10454a480c606013800bc08002e7aa14f0824c0801fa500351882d006df280004081ed0f00015080d448cb08000a080232f0fb37c8074090592f00001481840800b2d9b2efc803c0a1189b00000c800c080003d080009dacdc95001e08001c90208c8800e0a492c005e080078d029a60806e,
  0x800c410f9164801c09fc10500000c8032080134300bd808004a3c6f8000840157800301071f800960801d5d04f86480289d4514002a080087100322881d60800fa1012b9c841a080864d0061a8800a08002f900b2d480180a3c18b00000c800e0803e6301ec9880040800061080006508ea71003c0803b2d002dd8809c0803a150351c08074080325d002938801002b818005408001251827f0808c0e25980046afc20c0012097d1a500001880266cf4940030083217300020c801e020960007cb41a88006e080fd990030ec80e4080058123c5e48154092127100003c82fc0825add00028c81c00327fc01ec02b83c000808086c301586c806408019a300261c8026024a18005408055c90033808028080002508001eb19adf100180800151011400801408012b3000e48802808026c300097880200801b2f02d988800c0801c8d009c508006080e3d100018480e801babc00120801e2516d4308050020bd0002a01d09c0058,
  0x80062300400880180800059080058f02c02900d20801c090c82d480b4080206500221480660803b9f00087080de080030103e28c810e03ab4800560800239008c6c80a00941f2900002481643ab52c032e08042910005588054031e6000260803611029a048004540fb400620800de5003088800c0803eb9000970802208015110ae6fc804a3a5aa800b203ff0c000e08194bd000908805e0801163004aac805c100003d2ad21c823e080187f02af1880143ccf4001320803095002cec80160802a2f0018908044080682d00b5b8800a04fe84000c09c7bc00082aea7c001c082fa3700066c801ac0c800002e08001910c6d2c8054142d040018087071b00015c810a062af801bc080064d005a40845a08006830197dc802008011fb01496c821c08068ff013dcc802eb606e8001e080092502f63480502c8ae4009608ef30005808003df06cf0080060802fcf00edfc803c0803c110037d480900802267008acc8020,
  0x810fb50017d8805a01baac00220800c113927f08002080094d13db3480520802a8900c078819808065530009d88026c064ac007e0801537001190814a4ccc1c00cc04bd9c06f008010af0094e48078081219f00022c802208000e5010c508018082987f000ba080140800d5500fc688010085cb2d0000a8802002a0f800460802ea30168b48026078880007c0802b69003a3880060e1684000c5e20cc001206c2400024040d88001e080205f000edc801a097d380046080008b0800277163e9d001208971b10000d880a422d050003c035f1800b4080e5070002b081d818000114d4300811c95de48059209f5dc02248162740060022564000c19eac40016080327701036880120800c7700828c802c0aa2fc00060887c05000050803a0803d1f00789c8018080f079001a3480a80800b237095cc8044094324000608027d1000d2880120365fc0010080189b01ea5c8006,
  0x80049d02195c80280800e2f007e24802008006f712f99480fa0801edd001a40800c110fe80066082245d00045c80600802d4d02745c804a0912b8001008000e30ca8788014143d40009a08016250328bc8054080bbb10005f480320820e1b0000808024b918f8003a08006f1003834805608003292e23c88034341d9000260800dc90078d48016080008908002390fbb0900ae29c33400060800c9d002670800c1483f8001408019151ac9f080b23d971c00624280c800ac080067960f630864e0803c89004c5c8006027588004402bb20004c077148025806a63800300802ec3000a38803c0ff9c0000206413c00046219cc003808080210107a48024757c7c0012080b2bd0025e88042080539502810c8036080010d00d618800408007bb055b6080027b9c040040082f5d300042c802c080eb3f00091480c40d3b3c00c8081a98100061c802a081424b0000c8800c0822fb7000080800c,
  0x80f9a3000e84801014d384000c080032b08003fb0106bd00080d439c00720800107088ba08006035464005401c564002e01d250007a08011d7003fd480d6d789b002e804e8a00390080b2d3000f0080201f364000240802f57000b48800c08009251012608012164e54007e0aa44000040a171800140802a8300d5d08010029010001e083bd400e00803f4100c58c803608021b3001a3880880801d8901f9f880020800e7101e064800412a86c001a0802eb7003458811a080d6a500100c803c080038f025aec811e08010a34be850807808024170026a080540800dfd19a65880200856273000188801c0808207000540803801a8d0011a08002f502a0bc846222bc380034600870010e30bbbc003005b14c003818dd54002e14cc280030c11e08000c13c29000420800a6304f77c809002892c001a01a2480028080009d033e288062,
  0x80ca010018b080fc1461b8012ac743f40110204424002808038530004d485c608005f33c59d8803629a71c001c08010fd00a49480027ae34000640f2868002c0802285030920800a087d25500006c80360801c190298e0809e0804165045c2c803404d6dc001e0d0a4000060800a7f32deac801a0803b9b006f80806a0802a2500aadc803e08022ed0008b08016117b04003c080001f588744824208092030004e88030080058f032f7880220802cb706bed4807e1a8308006c0800a9900669080b4040158001e086b2c0068023ddc001e1f88e0001608073c1019494839812e72c01f201dc20001c080011533196880a40819f7f000ee08082082961d000354802c574dbc000608001f3015148801208a766f0000348166080614b00214880aa080017f08001e7013d45002a89d260000c08005ab006cc88040083c35500064882ac6c7530001e082821300041480022bfe700012,
  0xa79c0006c08022a3004eb8806a080071300338480500f96440046604548005c08029a702f170801601bc3c003805ee1c019e0814aef000458806a08007ed00b8148036036a68009808012b9000c28809404f5c0007e0804b77013fbc805a046d100188080056505870080a02e9140000e06fb9c002e08008dd0958f8800c08003cb006870805c0ad9c80036056da4000a0218580032084876100016c803419448400320803a63002378803a6981e40122037010055c080268f0ffd9881881920b8001e097ef4003408004450068ac812208012792304a08004080166d0e416880140b46700028080e0d500012080506c5440000c08205b10006b8802808000494adcd8801e746e2c002054c50c002801c3d4001e08003595ee450803c0800d4f0e4d9880bc0b21600166080307d01677c800c126a74006212fc380084,
  0x8001af1d41748068081eab10000d48040080cce90002f4800e0800ddb15b360801208000c101462c802208001fd0f20b8803c08006df016a408012086ea4d000024801a0801ae30063c8800c080052737ab9080704b2d30004408040db049b88808a17da640016080059f004218801e29c4e40020aebe34011413f6e40006063c080010ddad380020081a6b9000c988030080028301e0c8801e08000e30d9c9c8048180001dd53d64807e08000c101a9b080fa2f51dc007201fb48018ebc7dfc001208017b90fbbe880ca01f2fc0078080009701c5fc826c711934024411097c0014081e14300193c8072739ca8004608043bd000444804a08017cb05f068802809aa19f000018802c1db720002408017f500981880040341d000620801c2d00e11480700809a1b00bf1c80742d7b64005e1ad6d8003c08002690119d0806e029b04001c0aea7402a20c35d8003c,
  0x888dff0000a4803002cb1c00284dc25c006c6ce544002608001eb18cfe880240800b0300e62080060843fd900010480460856fd7000168800e0807fc3008314806002ef7c0018052534000a080042528a3b880ce0343b400160802467002220803c08b48fb000048803803c598002a08025070a3dcc800a08000a308002cf074e5100aa08008401860800175a32eb082260801085108b64808408030fd04f014807415698c00062c29e800a808c3a800c40265b0004a155594003a06b0580020031928002401d900000483d4f8008401fa1000261e178c00ac0801567014cac8032311308002808002dd005448803008060bf0003188014023b300030081234d000910800c59b7380048042788006c2c96f0012c0805bf1023638804c09e94000c0080009502ae40813e050094003c080120d007f8c86320815d490014a8802e,
  0x80040900380080461723a40092081b6dd0006b08012080059902098c8076051cc0000c08010b101ab38803e0806dcd000554801c08d17400080364fc008a0800a570be450809c08007c32440e880300feac8005a02d23c0030080010f012e4481560838353000058834008027b900076882540800337b0d830801286516c001008223cd00009c80380800c0700286480de8baea0008208000e92127b48006157b3000145a76a80046477d44000c08044230084e48020043084002408185e100275c80c408179ed0012e4801ab04640001608003710a8b348008063efc003a08000e3080037704eff10084518268005a03f17400121c8330006e036374029e082109700022880360806859011f7c8462080118304cb1882220218f40036080220301acb880140d70300018080083f00d42080640853bbb0000a8800e081439500016c801c20d834008c08002650102ac8018,
  0x512154001eaabbc0003808117050009b080181850e0002808003d1006990805608008230a049c82820803c0d000a60802a20860c004c042b1c000c08002ef02205c8002080014b080088300bde9001e10e8cc000a050ec800185c329800140570b000420804a7d000cd4808a023d280034076050004202f2ec00668d80a0007808080cb00333080c00e9f10014a080b92f0001448014080692f022bac8018080164f001b6480d208088d30026e080a00257a004620822e850001a4808a08003df0c763880ae0818311001cec80320469a800121b7de4001c08341db000144800e0a0fee100001080b404c0e800100fec88001a5371b4004c99f624009e0804aef035e40804808064c700b450801e0801b250564dc8090ca38ec00360fce98002a081d66f000a3c80120220f0002a08001fd04cedc800c08595fd0002d4801009f5f40032,
  0x9067e900002c806a0d18f8005008028bd0cc0388004080013901b0008032037fac001208046cf000608802a0802a73008b948036022c58001e0cbb42b0000048156080007f01f27080a0080f35b0011d080360800a7b2ace64801e0340980038080013d013178824608016db03314c802e0809eb300261083e4074a78006caec7b000b607953400060800509002ff8807808007eb002d28801c08086a5012e7080680e6680003a08031d502a60c805002fb84003407fd7c0030080c29300030c80323ad540001c020fb800d201d604001406cd84005a07940800040cc180001408052eb0167c8804e08004630255bc802a4f7cc8007005df78002c8cc570000c8cf61800581a6a78000e0833d4900013c80f07bfcac00be0800c7705493080600ec070005c086657700020881480ad298005c10000530464b084420805e210053348018,
  0x27b2400220889cef000108803c0329a0000605f9dc000e08045e3001588801037beb80014c0e650004e5fadcc0042469610001e0804ac300379c802808003711bee2c80965dc5880596939494012c0bbd5c001e08292e100009880240800c5f002a708028068340003c1319280026081f5010003a4800c0411ac0010081505f0007bc802a072e10003008000c502de10800c1367e8000208aa92d0000a48042080d3eb00023080fc0800665003988801c0800f95004ec0801408006f700462880a0080098508fb388032081578700051480d220a7100034080484701b6d88032095e4c001c06e67c003e030e50004608001f70902ac816a0cb15002f80800cbb090f00810821ddd0028e02373c0200dd3bc40040080439300e7fc802a08037f30069008014095a880016466ecc000c08000a7080017f24987d002438c82c0068,
  0x8003b90063bcc07008010b1093e6480ba080047f2c4c008090080119b000ea080140a960db00000880068b847c006c0896b6f00004480cc20857c0082080353300457880303c07f800a40e54b0016c081e9770000d88084039f30027008000b30dc890819a0805a9d00f184809408025cd05b8e4800808007cd00eeac804e08035650007b8800c081bd2b000cd0821009e3b00190080036d005a90803c051a0800143e3dd00054080023b0121b8803008001f71088a8803608024430174dc804c0847d530000b4805a0802089004650800c08f70b1000018814a84c144015c08001fd0283d482940800977003bc481b008016450515348026192148001cbae6a0000c0802c1708cf28800e080020b00ad8c80220800c5b0e0e088050266cd8000cb1d370001c080099b010cc8803c090b400018082fa0500027080d4043a3800128910bc00c437e6fc011a081e8b900007881025685fc0074,
  0x500f8004608003df08007d3003b1d007808018eb20d4bc8104084c3db00014c80f60803d43000d58802202beb4002a083c70002a082a7b70004d48096254a30006e0f10e400340aa0ac001e79359000121d72f40024081e31300015c803839d45c005e091eee3000048800e0e85ac0012080043f0395f880401e8418003205879c000608cfbcb0000288022080878f00741c8032080388f06c22080220413dc002cbcc29c00c608dfb800dc193200005008002e30055a0805e081556b0000cc801a0801615000af080d03f447002cc01ad6800b8031548003808033a3010e688330291418012008743cb00003880340823f8d000ff0801e08001f73c20948020080302300682c801008007610440dc80960801de106f318802008001df54639881c6080164f0846e4800804763c00163e6b800024299c58005c02e280001c3ee518007a,
  0x4242800ac080e1770024c0801a3e89f400460824e750009008014080026b007c48800a0800af3060924801e080002b080004f35ce69004297f3440008165f7c002a1783a00078022430005a0fc064006c5d2a04002e043d58005c08001070bbfd08126b6b2d400960aa20ff000008805a0800239080055d00ab950024247cdc0144295b8c0208080078b339c9c8428095a54700001c804608bfe030000a880fe086cf9b00019c8066d056e0002e08318b3000384801434ea540016080af5d000210805a12f11400120df188005404d4f000240309a80036080099b0c0e4c80c208001a3021388803c0810229000380801e30b33c002e1ce978001a081dd37000b2c80ae0b27197000008810c0800151080040901a341003008000b5015720800e2211ec02dab44b90000801dc000456077e3c000a106d400006096d48b00000c80204d89c4004e,
  0x808f8008005b438009408000f1080017b00fd2100300801655004680805c081a6050020a880280808edb0074b8802c080f0470050e080462529cc00ce080022d013ad880e80805471002bc8804e17c1540008276a6c02be08036d1011800850a0ca0e4001608000b5105e40802408003350215288032080011901a5e4809a4967a000240f86b800b608032350168dc801c080071f0039548006c0d188000808023270533c8801c0800a213ebf2080205443a0001c0800f25019c08803e0660ac001c0801e950ef8bc810e080024bc022688020087545d0001a8801c7f2060002033a460002e080031348048c801a056f5000120803be1001f84801c1d03940014204e3c005297a9e8001e080e38300018c805c21597400a04abefc02580957240240080026b00b0f481da91575000740800eb9002f0880300d23c800a20800aab28af3c808e53da380008,
  0x8038d7001f3c80060bf03000600dfb1000ca0214d40198081402100029482100800e9b4caf64832a0826b19000558808c494980000c0801a4d006dd88030d4de78004808030710063388022080c25d0012248014080c99d0018448060080001f15f89c803c0812bd5000884802a0800089038d8080060804e0500038c802a0817b670003208022081237f00054c800e08744000106ba360004e15f8ac000c0806b890170c48056082624500014080b80801da7005d30806808008db3625008090395f600012156b840012080213500186880360c8ff01000004800c0481cc003a0208e000080800bb7004f1080780804bd900b0e082b00800a3d0c9fc0815e08041f90029848154080401b00b31c803808000e51bc79c82880800115080033d01a72d00480b600c004e0f2090004808021b50008e080461a2f740006080708d009df880780800c77430e18806e080406d002e04805a08e1359000028803aa942440006,
  0x81f2e5000604814208021e505ca78807a01a264005e31f9c80182080166d040e4c81ea091c500014039f880006121b8c00220847bc70003188008080009508001b1158e5900ee08000ad017ebc8072080001d07e9d88080081fd27000338804608018350b6bbc802451470401220a7f500142080004f0562d4800808c11db00001c80043e19b4000c081a70100015c804a080035901106880c4081e9230000c0828408030d700b098800a0296dc00780254c4000e0b0e1800465cdc3c005c136ea4003ac01e6003c26110b40004d52bec006808008519fa2dc80301b37e400a22b56a0012aac623c004468e4540004080d46900018c800602fcd0002008013190ef6508004a0c188003863db9800a0082f7df000258800e03d47400c4020d3c0078083e21b00030c818608010fd0173b88072119d840008344c8c0024,
  0x8306cb00093c8018080006508bc5c807a08001eb0080c8806ca537d000640e07a80134825c80000c0dca0800de0ab4e4001e080276d00263080240800b47002788802808020c3123108800204304c007e04b0680018828c08000c0801fb500229080300801ead000fb0804e0c3e24003408212f900050480020807bd3014f48800608029d7010234800ac059b8000e08004eb5d57ec803614138000400804f9100b1008006080058137fa1c80380a796c00e496487c01f208234710001b880d60838bf100005485a0081222f0042b4800608001c104182080f00800049184200802008003d1454540804808065530002b0809a080524500bcf48054080a0fd0005c480020802fab0004d0801e324e4400100920a8700003c8026080010f0192b8804c0800f0b001a708038080391d0051e0800c0a55e41000008801e083104b00019c819058281c00ce080806500089080100a2cf000140807a5f00252881e6,
  0xbe88400120218d0005008036350073d0805a08028c1008e0c800a080254f01ee58802a073d340014251d7c00540800c9d006614806a08024af0011d0806e080cf0b0008d4806608024cb006e08803a08002f5025ddc8050320c44007010a31c002a163bc000360429e40296b430e80118080d31500034880bc080046302f480819008000b5018720800c08008bf0895f880b408002bd0c1b60827e080006d052c7c81140ae794009a82eb580002d46aac001c08011c5001dac80368303a0001409e5bc3000008804e0800a935d670480280802513000ce48002080006d08000e304a8d9001e0a58b40012080116f0489b8800c080e005001cf0802a16a9ec0030080680900fcec801c0800b2d007224801243e6c0001e08001f30cfe94801e0865bcf0000d88092161b9400be0800599040428816e08ceec02886b73840294396edc002a0800dc70459c0800204bf7c0088,
  0x98ee2c003667e2f800182258d800880802983005ec880500805789013d18803688bdcc008893c99c01280f41d401c201fd78006408002390f9ff08012976074000808001a34e8234803008009050cf824800aa5d5a8000c080454104be1080180802aeb0028e0809008082b10015008500080026b05e300802a0400c40012081b17900099880a208287ff00058c8040080431f02af5481020366c0000815b5d00162080062b0415c481ea08054e90002b88024144c90000898e840002208097c3004ddc801408030a3008cbc801608070c7008628805a081d5b700018c802c08002ab00653c809608001c902de90807c042b880008540218000a08005cb0051cc80aa08046f9001b808084612548029284a56c0252080121d015b108018080013902a480800275cb3c000c2d2854006ab45df0000c0814c590019c880148725300270080025f006e90811e,
  0x80051b01ccd48038082050f0000ec80240818e1d0000dc8030080e65300043c80100801b9100545480720751b0006e080d117005d4c80d801bdfc002821b5a40014081273f0019fc80180800407018a0480220802dc70006a880a20d3584000ed7933800bad7ab8c03a206a4e0031e08fd4ff00005c8010be227c00140800cf100598480160800623114270806cd72ba8000c50370000120800ceb55e9248024033d5c004a0800815010a00800648ce6c00d0166194001e15de18000c0800251006c0080720282fc00067223d0003008034a50007b08050082d1b1000070802e05aaec002c06e3cc01a29241680002081210f00031c804e08209b7000118806408c73001b2037a2c01c01162a4008c0898bf9000034802e0286c8003c594ba0001e60d6bc00f6081bd450014888068082b20100080880222db8440098,
  0x29a1800620919cc00060838b0f000538804003cfd800183da808010401f6f0026a413c140040087ef6b00005483de08023b1001800800e0801877115e4c802408a197100002c800a088208d0000a8805008004cfced118806a0800337004f74800c168f6c004e03a020000e050a5c0022581d0000484ac4f0000e39536c00640801a930a76c480e603bbc00022081c54f00015c803208105670000f8801e08017f30020ec803408006070c47ac801e69f708005c080017b00a880800c08127a30030b880648f8e6000240800bf5565338803c357d20000c0800b5703e478807a18712c001c080062b1d6dcc807808001330117b481b80800611018e9c80e839543c00b00800a7b008a5c866a09b08800020819f7500013c8004095424002a046ed8004808082c7000a6880020801949009c4c8022142500002001d740003008004c1085ea0800a,
  0x8004cf00a4b48010080303b00159c80320a1728001e0901c9500001c801e120620004e08005570043ac80300818ed50003348066080cd9f00062880241c73f000100822b89000b108050aed310004c080085fbb6bd8802a75483c01aa080476f00c6908014022dc8003c08051b90227508060080cfb3003b50817217946c002c0718e400280801da71bacd4801e02809800200a2ff8000402a5a00044080028d02f70880280803cf1003ca8807440e0a0025808013ff01819081f60800d2d127bcc808ccf326c0066080201d008f6081f008019a9005d00802c0e48d80012080027700a244801e080020b0102988022abbbec00ba08079f30069f0804e08007cf001df480021000013080006d429eb1004e10204400280699cc001e08af78000e296924007819735c009608a77000822b620c006c086ee9900003c80120880b6700015080d20802225065934802a,
  0x800043206e8080a439737800dc0802ab900a38080240800a9f0035e88080a8e6a800460a7cdaf00000c80ae2086b00132270c0c010816299c0038080963b0028cc8048080233501502c803645f190001801d0c0002e0800409004a7c82668f010800d8084de510000b880b8ac8f18000c08013af00b5e0800e080289f0008ec8126050378007008012bf0ec5688230080b81300296880a2073904009406a98c002a080110b009b58803e0780c4003c020f2c005e626fe800020801bc500094c803c5120fc00d0094c28500000c801e052410000e08003b3054c1c81840804f8100120c80fc1b6edc000c01a85c005a02cb98004229511c01220800d13015f4080180801115014770807808001857508e080b208079b1001bb480083fcdac0526035760003ecd8c6400b80bf7b4000603919800080800f7f0ff368801e,
  0x806db1013adc80020801541001ae08022080049d004af48062d10288005a08096ef006634802a080161b00c5b08028045e40000e01b9c4002802cb5c001a0800ed1009460801e087378300004480540819171000a7c8048080183b012a0c80580935ac005408116450002dc800219c790002243ce3c004a263788000c0804be5003560803008001373b690080ac08005fb0134b88260030b1801b0102cb80582080337f08f9cc8004083f20300005480360800107016c50803804ce20002208037a90004d4802a08024670349c880180800c5f980ad88014080ce210017f08022484d1c00061e1aa0000c3c868800120800115080045501772500240800b5702accc800e1cde40001045a62000320754e400b2093df8003c080bc410029a080140803347000608805818544800620801e9502eb14802a0d9fd0004e0acaec011801a1b401760801697000c68801c,
  0x800ed1001a4c80060756a8004218e5d400123fdad0002a08007cf0d299c801e20b7a00090080012503960080084cb2f000dc0b35c80092126764002e082c68003033b2c80048080166d010b7880606eaac80002080922f0014848094082a9830005648012691758009648b0c40036080014b0800151010f210048197370002c0800ceb025bf8800608034f10015ac801808005930065b482ee0eaf2004204d122001c81e82f0002a036b2c001201f3d8003c01f36000709ed78000500877d130000e080100800abd019740800c080024b00c198800c02589000240da9b8001a0810d930001e480067233c8004008009a3293748806c0750f000124e18e4006c08021dd073e3c802a08000e308001070113a100d2080f04f001be4815e0ea10001d827117001d4083aa9b000078820a18a314024c080010d537ce4806c,
  0x136bcc001e9324c000180805189003e70806c08000710b8ba880960f87fc006eb684900070080015103a7d0802601ef74000a080012502acf080140632a8002a02608c00d204a3f002e825b50000d80800c912fc0508040c310b00066194f4c01a608002570107a881ce080107326f774817807793400ae0800cfb04e3f08012080184300804c80380800d810276c4800a79810800500ea39800880acb180018080a3e1007128800eab7e64004e1accf00052155124001e952710007e02c69400860803235001378801c2b7370003008035bf049230814c08008bd009e488198a1a35800d20800d13049c2480f00b7b31d000004834e0a5aa5f000008818003b57800ea09485b500001c800a080149f0e3c40802a34e0fc00140352e40046080439303f7088008080016f188768801c024bd000c00293700006,
  0x80085106f934803406d9d4007202c280000e01bdac004008008f50da904801e0804bb300c018800208005ad3db1dc81140971440070031eb40056080a7d700b5f086dc052fc800388ac2f8005440d0e0000608029e900498480400800a392b18a4806201d770009c05dc8800220803dc901418480ba49f6e0001a1ac164001c080576100d98c8002350230006008006850145f08004b647680128080096b04bfc8801208021a10214cc8018090b0c0016088e7710000a88038069e38002204503c000608005cf4e61c8800808cbe801e60800a8b4718848004d1238c007a0831c8700014084c2082d9890002d48334081a569000b34800ed9b1b8000629969c00180802e970019fc80060801a230038f080720806f8500ffbc8046080016f00fa80803806d850000a0801a7b058c5c801e080312d01ecc0800c2479f8003608001b704d2bc8060,
  0x803c97001648802e080037300b1e4801208001330caa888014c259f0000476f99800120800151080028705ccc5004a0fe2700046a446840018b7594c001415b414011408009a30109c4840005226c00fc080010701296c80c204b4780010080061f059cb8803e84d8a4003c0802ce300595c80420801ea1076e1081180808c530003008074080195b02a118805408bfe51000070803408009ad0b9c58803c06135000200425f001060800515004b24806e080a3b70022a8802432b5e000ee34cc5c001813da9c0024080075700374480a2222108000c0802e1f003990802a0800ae50f2ebc8032025618004e257e0400460800287099f30823011a1d0016608b86c02787a06ec01960804e4f0061c8801a0805a2900439c8072520330002208000490dd9f4803e1602d000c4080872f001338800c08000ad05907080bc08008a500651880280801e890009d8809e,
  0xd1966c00161bd5c0000e0bab3c003608006ad00bed880fc2d95c0002409024db000028803a33879c00060221b8001813d898001e03cb1c00fe08006df00b710812a9c606c010e01ffe0005008000f108000fb0b09010084de01580064081c225000270807a2c3674005e081e7af000180809208002e7080063d0090bd002e080008b08002590b40010026080131920887481260800cb50109b881b604642401ea08000a3058548801208003fb080089f003f6d0006176f28004ed6b594008c2feb7c004c08025cd001d7c803c1e915c00060800679007a88802c0809299007d9080060ba6307000004802e0806341000528806c0800d790097b080f20b49c401803af75c0018366484001603a2f0004e080098906f36c808c085b94900016c803408009eb3ca9ec8018080193301ee1c80c20800bfb002380809c08450e300014881a80800a93097ea8812209d9c4002ad2b8600054,
  0x8003b90c50e88074080026b09bed0812c08008c34e0c98800a080166d002484800208000b53fdd608046080091d005a3c80300800fa10060e4803e080153d1565a8802808001bb0800223065ce900300800acf00b268807806bc5800420fbc4c004a080586d0018408196080210d0016d4806228ec10030ab6727c00b4080017b0e0844802c080391d004c9c806008021d7015d2480340803491024b4c80b60802ccb0006f88046023ed402303372740112374298000609855ed00000c800839307c005a089f701000088804e029054001c8f6784001808002230c174c8002173f80000637c904003c08002f503db1c8004080058f04605c801a0dffc0000c08002870800445012329003c1d80f000fa03230400442c554c00fc0803509000b0c80a6080071300ec708236b971cc00100ed4a400b61021b802140801723007a7082b8080023b15bb20800c890bc80066755c040008,
  0x41989c00a805293c005206a4d0006c,
]

theorem S0 : RSFrame.seg 52999600000000 52999600997510 0x410400000110500114000114100000414410014410514504000110510114011155104000555414454414554505441455150555454554514450514555555444555554515514014514455554551411514545554510414115541555415515554454514551554555555454515545555515515551555555555555515551555415555555555555555555515555515555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555515555554555555555555554555555555415555555555555555555555555555555555551555555555555555555555555555511555555555555555555555555555551455555555555555555555455555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999599991808 0x0 D0 7550 = true := by decide +kernel

theorem F : RSFrame.finOK 52999600000000 52999601000000 52999600997510 0x410400000110500114000114100000414410014410514504000110510114011155104000555414454414554505441455150555454554514450514555555444555554515514014514455554551411514545554510414115541555415515554454514551554555555454515545555515515551555555555555515551555415555555555555555555515555515555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555515555554555555555555554555555555415555555555555555555555555555555555551555555555555555555555555555511555555555555555555555555555551455555555555555555555455555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999600 * 1000000 ≤ n → n < 52999601 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999600000000 52999599991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999600 <= b) (hhi : b < 52999601) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999600 52999601 RSData.cov b hb hlo hhi
