-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_32_b52999812
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:02:40.188994+00:00
-- url     : https://prove2.me/submissions/68e58c42-2a00-4b38-b216-2243f047bcbe

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999812. Every even n in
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
  0x8154f10024a0801008006a10c6780808a0567e400d403fe74002e07dd48000e73269400420803cd100269880160897fe100006c806608038710061b08006080005350042480b6042c08001e080041b67e424801c08035dd0071ac804e080162500571880060806b39001d1c801e080052f049e00801208010853e90ac801e4cd82001d40806d0d0007f8811008000c508001a507b4890058a9a9e803aa0e00fc02da080056512ed60800e08003370d57f480160802cff016b188032080baa30007cc802804aa54001a080045d4b90108084080138b002068801608007ed01380c8042080980b003048808008f1c8002a01ddbc001e1782e8003008002932400c8802e07275c0062080728f000d78800608001a500c14c80a6080002908002950fbc1100060812b3500012c80129ec6a0002408b7173000018802c0800b51004a0080c00801c33115a80801e269b0c001c08962ef0001148002082e21d0000c880ee08002c502d894961a,
  0x8f468100002480f6080058f00a6b08042080177b0418d4808008a00bb000044800c0802fdb0055b48046af0cf8000208414bb00019c800c0802135002834805a08128390002c8806058577800dc08066e30003c080c00802a9703aec0809808009ef26f99080be0801bbf000c3c819e020e38003222b46c00600812121002adc842a0ca9e0003e08203b30000ec80125ce7c000fc0809d2700e878809c08002590b5b10804cc0f138002608005c901a9cc80640815155000e04806c08002e708190c802c0806571000524801e0228e800e20fd58400f896a894002e0802ba90239288018080340f009cd880021b529c00160d80d8009c08043c70006f0807e08003770b319c81160801ef70c6bc8801c081e1ed000a50803e1984540256385608044603c0a40042787198003008003d70424d8800c1a02c0012c0800071080009506ba090046080008b080010d07f045004e0800347026640803608001af00e514801a,
  0x802fd1007c48808408065f3003eb08004080260b0048d8801408004450c1d60800a131a6c002026992c000a05f898006c08092cb000c60801a0803a1500b08c80f008004a3029f6c807c08010a31b762c8014081007900010c80160805243000b4080680802ea5068cb0809618b914016c14868c0458314d2c007c028a1c00f80800e7507ab04808e08006d90cafc880600800503048828804408567850001f080100801813004a70808ad40cf4003c030fe4008cab6374000a08089c30016c88012080102b00189c802608000df011588806608016250bd40c801808006fb00815c800408003d70cb4b4801e63e6e8004a486a240012115c10003408001fd080040f012c190032095446b00001c802e044118000e230f2400c40803d85012ec481b2080049301c28080280ae2d0009e08146b7000104808a082420050208129b5000384801208000c1041ef88036087debb0000fc806e08296b1000170806a,
  0x80121f0238d48014082bf27000064801e196ce80004137e80001a0736f4008a08005e70637d880100f6a38002406a590005a0804b770025448008043f3c0046080015d0907808086080040f00377c835408305810000a485be0803bc3019a3080e40b5fc35000008801c080d4c500195080300800101227bb0808c15fda8001e0800649207fd480040800047080008908751d000209e0ef3000010801c085e9010000488062240e3c0004088164f0000848012080759d00925880060802ff5026bbc806011d414001a3069980004157e6001200800b470095a080380806c7d000310807c080085f0d7a18802a0d92cc0032085a25f00020080880800f29004dd080200800bfb0dedd08006114f4c0010080175d0bde1c818c080028101629c8324080098f02efd481aa080134501a310816808000c1080025101950100bc21a47800ae03e11400129ec938000a0c6a5c00aa02d6e0003c24a8880048,
  0x8253630003d8805a43e894001203759000b0080b713008ab08060097cfdb000010807608068b10004a4806208003471bf80084e008004072bb340819e0800e59088c7c801c632cac00121b2778000e0803b110072d4800cb441e4001008001cd01665c8018175e0c0026040ac8001c04236000180801c550017108042080cedd00056480c6080ac37001620807803a170001a081963d000ae481a423c57c00220713d0001ab72734000402520c005c2523440016080049d0160b0806c0800e090036d88048037ab8000c3d341000360800a9905910c803e0803cb501182880fc0813e6d001a5085700814879000110806032d89000400832fa7000210803002b590004e13aa9c0032081d5ff000370801c08d9f3d000018800c08189dd0001e080120cda1c00480801591019dac80de09c1b0002a080002911255480564cadb0005e0800d81001df48024,
  0x800059082884806e23c2d8000411a8d000c6114444004408001d33ff91c802a10aa08008a08006fb0183bc818001de3c03fc0958d2f00002c809a080146f0505f880180645d80048080427d000be8800e08000c502c39c801e09087af000010801e49a4640006080165500312880120800e7d006ed48088035c94003601bf4800060800223010ddc800c445c8c00180801de1008f04800e0800371029668803c080074b005da0802a7186940072037678004208001c108001fd00eead00220837c6d0000608060080023b190aa08008455c50001e7bec6c001608000b506df388030080281f0209e8803212844400460909685000018803232015c0082080025100b0d08078c92c400014ae5ed80028081d4730009188060571578004408005ad00338080ee0802e2d020cc480bc0800305011794802a081cc9d0000c8803a0808f1d0008f4809806c19c01840800611061cd48042,
  0x3c88a800300c4388011a4f811c00d00805e2b001d4c8030080378d00057c807a228170004801e22001560f63d400040383040002058138003a0800125080038b02b6a500420800373006150822a0817e7f0013e480f6080087108f7d08046031f5c001e0803d7500c2e88060081745f00115880f0080006d08000a30510190018084a4af00004880d8191658002ccca1b00006742fac002a66dcf0006a0800ab5038544828e0800175018480800c08017e120b5a88012080010d080035b00f955005c0804223000fec80a80bd519d000004803018419c0016039bd0006208164030001f480a0080a56d000294800210dac8039408006cd02ad80812c2932c800020271dc003665b4c8001c080051100af808020080a603009440800402a4f8003e06502c004e08001a5012820804c0800b93015be881fa08011a70036748244080063d0d8b9480122b2558001408eabad0000408016,
  0x80005936f420c03208000c708003710565f5002a0bada80006604a74009008139eb003a1c804e266ce003f008019b5000f8080100803bb70035a080ba308e8c000805c174000a0521280068474328000a08097250045cc8042081ce05001320800cd90698002080ace8000c6510b000048993e800660801ae3002db4804a049df8000408002e715dc8080060b7054001208017ff1d5b30804e08000e902a0e481e21edb7001d2080097103036c804a08024f705d538801c0803121000780804e083d5bb0001ec800208012b500e7e0808e08001c913607481c20a20c001ac08021c701e75880ca0805f11000f84800608000c701657880140801b4f003da0803ca49e88003408005290aa64081e008007458284808068080064d03d490802e0478ec001e080020b017a48800e080006d04ccdc801e080fa510004408196080d15d004ca4805a137d60026c07bb38001c40bab0002c,
  0x8049df010d2c800c09cab2b00001480220800e170659d080365b92fc0132080011507ea80809c08001a32148788086080025100690485ee483160003a0800be1049584808c08124b1000b2c800a4d9f40002c0b5e6a900000880041996e0003204a654003c08006d902aaf480480806bbd000794800a1fc7a0008a08005f3006804805406c384001e08010fd00208880660802e6f0288e480cc08005570034d48006080f4550009488044524710004608bdf4002a0884e170000908080302630002a3f81dc00880651e4004a129068019e08125210000c4807e0802c770009a0800a5604fc00121459f800140802aeb0794808012080a46300044c803a17fec800661a949c002a0800bcb00be6880420800b8d007854805c08001a3013bdc84ae0800223007f5081380803139002940802a67b42c000c096181900000c803608009a9016d888018080148d04b9a8801e514584004e,
  0xa5f5b40036097cc5f00001080040802ddf000648800c0964b0001e0811593000294802071a2e4006408071590029c480020801a210017688090080143b004378809c08006a302ddd08088126ba0001e25040400147dec540022053d48003c5649c00008040570002a22f414002e08000490f7f80800203ed5c000c080c8db00230c804c4c0f2c025201dec8019e02274c010e0800e8f0987f0804a722eac04ae0295e0002008013df000ce0803c08000df08004cd04c5590028109ea8004808017330102a8807408002c525ce208048a669d0001008005d1967890802c064b08000c0d2c40000a06bb740006a5df2000021e6bfc000c185d7400420806c9700de80800c08002f5017cf880425b126c005a1a20d000360fc37c001004ce6c0098cc804400120802b3f0577908054080ba61002e28807e,
  0x705300054080019100bd78803c080375d01deb0805a08780e3000024803282e5c8001206ef44006c0800b7b0096dc802a3efdb800240f30e0002808019c7026af080322d3bcc001008006f10db66c80800809b17000b448012080a00d0004d8801c0800d7902cfd08056080ca5b00063480760801163053b08801e423b34016403bd14006acb01c001d418d9f8036c080051506d440800e39c08c000a080f0a90067508020075a90007c1b0b8801f808008db004ba880302703a800441ae180000c219c88008a0e806400600835b6d0000f4800a08001af04158080440804b7700d948804e08003b903675480124f1f480040195e28002a79d7b4000671356800020801709001f2480604e718400240ac874012c08025cd03e35484d80800c41008a3c815210a5600024c74f0800160800a3100fb04805a0875af7000168806e,
  0x800a63366c3c801a08000d301d7a0800a2d024c009032ff1c00420801807082008807408100b500038080d80419b0003008004cf0068f0801e055b74007c080103900c98480020fb548001008350f5000438802a08001a309c444801208001f3024720804e08011a700d44c801401e36400181f339c00580800c738b8a44811608371f50000b0814206adc400cc0800db700108c82de0311d8011e0b51c400d20802e07083da880a4080226700e2708004182718001208f73c0012080bef3002b80800208001991cc33480160d77f000843ef5980024080005316260080307927e0006e08020ed00d12c802a181c30000c05f9f800c0935a9800060800059038af4807205a958006a080166f02711481a602180800a267fa7400240bc5fc0432080c49100122880580420a802d281979c0028080137b044c048030080079f8d03b48012,
  0x800c1101dae8800605143c0040080055d05280c80c672f5700150085bce70000308002082035d00123480ae0800f6b1c65708006087014002a06a370001c080222b036498800c0b08800020065fc0000a08000b308002e30a2e4d00c8080991f002944806a0801bd900ddb8803c0fa230008c08008e100309885500803e23055cf882fc0800373016d20801c0802113001038800c106830000808001af842bc0800a0800dab4899fc80661ef7200032080db7300022480246032a4001c080430f0342548006106b30006838b060001608001339ce85c800c21051c00120f6b58008a01b35400720801ce1002f4080c808019330030d08060080242909a390803602b43c009c075e2405f20827e9b000d9880980bf938007e25f66c0010080068302175c801208082df009438802408014e7027c308014028b0800240806fb5019540800408003fb5a30d8801e08014d51990d48054,
  0x64d2f8025803bb3800b056ca58006a0802a9d004884801871ac540032081c6db0004c0801635a5340020c82174005207acd0008c08c915500003880822b167c006008005c9003f0c802611f60800280800d8700b118805c1000025080009514b401000c0b2c18003404ea80003c09239fd000018804a2f41b40042386ef000240800119403328801608045a30045fc8014088da5b000044805a0800e2f0767e0800c87fb380054129e200034080296903a45880cc080010702376080f048540003300800fa10637e08012028aac0470080467b00083c8096453cd000220814aa900036c80141f06fc00be08000c102f4d8806e0a528c000c1032f400180c610c0004062a9c001804113c00022db0f800040800337099ea08002080020bc59f54804e08008f93669808048080024b03c050801e08003550143d4800c0802b6f0007fc802a,
  0x14e4240018080100f0cf6f48082080139101f8c08018080026b4ad450804409e63800126edfa400400810a2d001dac817a01e690020638db2c000c035534000a421f08005c0800c5f00cb00800c0802635003898801c092a32d0000308020051d90000a080385301d964803608008db01a610804a080163910b20c80280c540c00322c520801d20803079008e8c8018080028d4f6a9480120801b730be05081a4080003d68530880e009b798006c08005110e4350824a14cf64007a1268f8000c080015d170170806608013ed01c2c4801c08b3d5f00006c8048113364008608594170000b080b8082a2710002a0805a0346a4002a08002c529c208804a3359ec009a1541d000d40956f8016c04e63001b26c964400060802f4101756080100804e67013d408078080903100c6308068025e8000a20800c6d0ad1ec805408009ef00388c804c07632c00a2,
  0x80050b005020804c080892d002ad88036098bec300000c80020800f29002ff880401c41780036080160900273c801a08002e7016fe8800a05040c00e42cef740020080926b00050c813008002e301551c807e08000c50b40c0801a080c55f000a6480461800005080000b39c00100302fc8e00024080024b0627a8800e08021c70094dc8054080321500163481ae1ce0d803ea2b57d4005652c448005408023c506d55080a0c0dcb00044080222100083880660800823004d8c800608008bd0037f080702eab50003e10cef40046071da8006803a708002a402a54002208023c9009a20801e3a4064008a1c5bd0009e08001fd00eccc80360fdaf800547ea780000678dd74006c0801763000e8c801045bcc400242518d4006c08001f321d07481b0080013701152c801a080f9a30001b88018c8b738004e38b46c00ba0801d5d035758811e0f36cc026c,
  0x6cb64001a32d05800100802a1d001848800e080035b6f653c800a06c7f8007208ce2910000248020080049300d2ac802808047a50006e48006080116f0038b88026041d7c007c764afc0062080175d0036b0803008003291136308082aac8d4000608000ad6a3bc0801842a470001e067e9c004ab09cc0007e02efc4008808011690015fc801408067910016f4804608013af06408082840aed5e500000880d601b6cc018c080008b080009d02a2f501640810c1f00031c80041503cc011a080023b00a050803008032770007b08032088fb69000074800602f720003002ee80004217e5ec002202a61801020804919002ea480960802605022a88804808ad6c5000018804e34d76c002019552c00fa0ad6b8003e0803e1d004dcc805a0e4e380006082b1930000dc859e08000df5841308078080015b08005990222c100386172d0012620913400b4081129100245c801e,
  0x80148d023cd0801e61a5440110028b3400c4021dec01dc0801fe100c2d481c608010c90098b88096025cbc003c0801db30012e4803208013670072408084a3eb98002a33e4bc0034080c39d0002f48012080ac610004c880020802b6d016fb48018088427d00004c803605067800700801a7b00d9388018080004708001b706a8a9002404a0a00030080064108e38080a203c534016423c29c0216084d78f000238842c0800b9b1a803080120804f750209a4800a94036800480800ceb005da880bc08001afbfb0d080182bd780009008006b9274ee0800a080a7c900051c80de76bc90000808000b501c180806a02232c001229842800121b6f840050b7f2140048078b0c003c08c646900005c8034080cf7d0019d48030080033d015774801a080a5e30025c0802808000efb61030800c08000c705f11880e00800dd5003ce886be08050a1005eec80087dff9c00480652fc0160,
  0x5e3b0003c08141ad0006a8803608069a300044480300d05fc008a0802ce300229880320803f590362e480a208016e5036fb084800802ed300ec5081d40801a3f01a158802a6519d4002877d4bc001a0800b11001f3080400dc83000ba080082110f47c801402babc001006c05400180ef82c001e1cd538009608006df00a41c8006084cacf000030801e08000df08003710660850078080cf6d00024c8042060ea000621b1b44009608013070060d0823408dfc800460a0b7d500000c81a6147790014408003b9008ca8825c0a71f0016a0915c9300001c80120800d1f01d828800c0934a0001008002c5177780804808013430152108026126614004808000b30c02d4800a1b6600008a0badec005c08254150001c4800a570d200012080022d071afc806e0cab20000a08085d3002904801e67c5f0000c08001670377e8809c08017e1002280802a08001910d8144801e,
  0x802149027bdc812e14f15000060801c4b000fec80d208fd555000020800408000bf075ac880e4207e70000208002ef00956c80420a27280028080aa590061c880060809e950009cc801a0801181006338802a089e9c001005f25c00ea082a839000330839008040a301395080140769880006065dec000c041d6400700809113000a2c80180800b650ebbe48092080007f080033b01cdb100dc08022bd02ad68821c08001152b7520817608286e10001e480160801051002e6880140800551729ca0801208003df351ddc805a1b8a380016089a6c000c0800c9d00de5480087bd14400ae0802903002608804208024cd01421c8054aed424001256477801480801727001338827e0800eed03242c8246082a21d00073080280801163001fe0802c12f9680006080489b02a79c801e0800419380cc08004027ca8005001dd680028028f08003009d1d3f00001880780233880002080253100061c8022,
  0x8028ed00abdc81140801d7d00143c8004080ddcb000504807208014bd29aeb8800e080169f18abc48066028f90000a39b34c00320850bc900003880a601db14009e5620f002d68e53c400dc080150b006b0481820808f9f00bd88818a0800fb34cfe54801808009fd17b11c801810364400080831369000244804011ccac0036080045dc8bff880200807057003ef8800a0a0974005c82069400ba0807b17002f98808258cc2c002c0800445276c2c80a6885f30026c06ddd800360800511011d4c8010b1b694000e0803b9b001a50814802d000001e16a634001409e0e9b000014800c08143d700022c8024083580700004c80040833a75000054807e080569b022bd8816e0801a210194dc80c2123638039a080539900ea24800214f660006c0202d80022080353b018c6c80120800d870204608084235bd800560800d0104a68c80180801ddb120fa480ccce6d34019c,
  0x800377c894a8808003f4e800120800059032f8c8058080010f013a04808c424f54001808038e1010e1c80e80e4d74000e0805b1f000440804c08001670618a8814608005f32183ec82e80800c610b2ba481142b6de400fa1783b001c40800cbb00ffb8801015b118002a08002a500a53c80120800bcf8e0890800642f51c004402a3a4002a080187d0057e88082047244006208005951cbfa0801e08039eb0006d4802e8c5548003c367830009008008c32ea3d081500801d95046cb0806008a810900003080721ad3fc003e1ae91000900969679000010801808117ad000260804208c95c000408046e50004d48084580c14014008011c50b8ed4809a080017b03cc78822408003d70886f081180800745051660828a1a5ab40136d874a0003e08000fb00e764800608000a7080033b088799001608001990124748006080032b015de080b00205c0000408002a108002cf033df9002a78bc34002c,
  0x6c00002dc08056b100403882120800edb07402c8052080254b0d4b80804e08580c90000b4801208026c302a5408018080486b0007b0808c02add800a21e8d4400a60800f5b02005880260b56f40084080f25f003584806408000bf08002ab05d175006208009590365688040080718701072881a41842c0008c0801a17001df880301ea438007808012b902e018800c080015b0a0cc0800c4807e80040842ef8009608012cd3fa26c80d4083f50b000154801808112e50011ec803613875800160402cc00080294ac0060080008908000c508ff3d0022080002f0d9d8881fa233f24013c01dcf400fc68187c04620809e2300e85080120800f590575ac802401a5bc011a080005308001990e2d11008c0800d87516968802a083b33b00013480064e5518001608000b30d0764805408075f5005994806e080356500249880242033c0000c168c38001e0800f7f001a4480060809127002fe0804008000b508005e702dde1000c,
  0x8001cf00c0488074406370001608c37b500002480021fd3200010080070900a8c08048028890002a028ecc00ea0b2f380018277578000837c6480040433ae80044080023b07fc4080d803c1d0005edb07ec025a01da2000d20805b6700a2d48094083470300006c800808000ef016cc4807c082955b00093c801e080036d02d090801459b71800060807295007f1c8076080442300c690802a080f1fd0040ec8036048db0008018389000b261e7d401260805957000a80817c08001a301a54880b2080018501671c80bc195f8c001c087954014c4bb39c00f00800a63003214804e080a0df000da080ac080043f6e1d388134080006539f020801008000c7080037309e881009e7cddf4001208009c72eafe081f20832bd900005c801608001cf02247080140804fff0017488016085b1510000cc800c08004e124f99c802c17d58c00ac081a0ad00021c807a0536000100,
  0x800aa9025194806208002810072a0805a266b04002e14ab7000aa1950a4011a080335b000e3880d01c32a800b6b1aabc00a2083281f0003c88016ccc2f4001e0882655000030801e0804f8700224480306109d4003e082595b0000b880a8080ee80034080089f07890080620807e050033ec80be0802717003e40827e3017cc030408010c10f4734808a0e5128000e080f21d00119c802e080069d3e69d08032036fc4007c080060d0031d48038083109d0001cc80660801079067eb880340802f83098b50803221f3dc005e0806553001650809c0808893003ac880a40980b00046080188f007cbc801e04b588002044cde8007c04aa90003cbbf42801e60809a8b0003fc8176080ff070030e0802299dcbc00140800dff02811480c011f4f400a008002d78487e48044080a58b005ecc801608000ad0c0a80830e1600dc01cc989ed4002612bd800004,
  0x66a7c003008004eb09617c81da080a0fd00199082d0c0469000ee0895a4000608019cf0271388078080082901273880c0080007f080095f01f9c9004e08002233f77c4824e51940000102b9e6000440809c6700d658803c05f7e00028100dd0004e31482c0086080319100468880761c8cb4002402eadc0086091eb80048a42aa800240842ccd0000508244362bf8014a09eafc00780800167097fa4805a08106eb000ff0814a08004fd061134801408013ff006fa4801208008bf00a25080c4080e68f00295880300803aeb0337f884080fca68008c0800af1063fa0802e08005cb0035ac80143ef56c002a08007d389de98800c0806b870020f080420801b73009754805e08001670c621080440802ea5000ab8800608181a90000a4801838f6cc000abbfa88000208001e708002bd01111d0042019ff000342e2f78001408007eb02db008066080153d001c6c80187d0be40010,
  0x235470001e09e2eb500000c803814860400900802f1100829c810e08e209300005880180800bcb130f48806a08001cf007efc803c02c55c001a080c55100015880b4168a30003c080060d00536880be0800d2b015cb481340811f3900031c81ec08000ef3e283480e2080e02700052880c0080d2350001c8802a0efdfc007806ed9c000808002f500c17c8006167608004094b468008008408f50000c8816606545401d6a06880000605d00400a8035a2c00ac02148c00560258a0009408109990002888066080003d0a323c801809563400242badcc000e6876e800100805e310043f880262e1e240010081c45f00027c82e212e688001408002a13cee60800608511070000bc804808008c301dc54801e080038f01673880124e39f400a606ee680042084cc210001a480d4808634001c809364002c6c32cc0042da6768002a,
  0x8003d1032fe881b20804a5700467c80ac08089d10001a48020025a5c00d00bfbbc003209ef48003a080024b01140c801a0800cfb07b80080542c26880298080ab1900187880081afd88003a08018b91692e4802c73775c001008422330002ac802cd2ae140070080018501be648072516ff000a208006a109045c800e0835cfb00077080303f8470002e080534501b6e4802c080e3770033d4804c080064d002b44812208008415065c081380800bc3003a708172167e5c001847f4540078056c4c00380804d2902cac48034024294003e081d143000d7880640402f0029c0c95f802560800281011b5c8012080195b1cad7880ae0800f1710559480420800125dd0328807a3128ec00040a1870500000c801ac07ee8001824daa801ae2279c400da08019490c66b88010085e8730000d8802a86462400022fe820006a0801e2f00c4d48002080025102dde8801c,
  0x8002ef037b8480060800455032220800c08115eb000258805045abc8003008007eb0087588006080025912bb6c805421d1b4002206d11000c0485b50030842068001060801f8500114c803c5be75c0026089c86b00005080040800b6f020cb8801408011d110e680803a0800049080044f05202d005a080753b0104b88032042074000608006ad01aa98804204ed0c0060080078b00698c80180802ce900684480120f5e700030148f700130080035900ecd0815e3d0e94009aaedf2000208b132000ac040188007407c16001b001f54000e8412d1000266bf1ac002808004b104499480c60800d2101be58809025dcb800080802033036128802a0800a635ae92480280800fa7005cac803203cf10002a08176810010dc800a1b57a8001a07d104000a080048143b660803c081546f001d88801808169e7000138803c080103f019ec0803846325002d4,
  0x6f67800021198c4001e080564b00638880b4cf64300066080c4f1000824800a07ddf000aa02879c008808000b39ff564802408039b30085448044058934000c08032cb0516c4804203f7a0000a08012b9004b3c84be08001bb008e708046080032918e6dc802c0805093022f7c81f8031f6403940ef88c00320858e5f0000d080220b8014002608099290078a080402000003910fe0801a080b98d00062c802a04d618003c08021a107e9e08028080028d080030500c631005601bf7c001008001fd080062f00ca1500260808eaf000ff880469e4dbc0030089cd3900003c80141384f4007648af9800060814cdd000bdc804a0800517005828810e2011840334397b9c00680aa59c00dc0746c4003008035770492b4808608bd600090093640002293168c001e33954000620803dab004fc4806688e8f000be080031d2f2794835a08004c108008bd003481002a,
  0x82db3900008480608aeea4000c08e0933000054809e08002cf01f180822808052a50010d082e606a884006c9de12c002008008e900a7fc802407e5a40016547098009cbef56000600800f170a236080cc0250c8007e7b324c004a080103f3452088114022b70013051f21000740800257aab738804c08014bd00b3108002080025f0189a4801c080008b0866dc80aa08035bf0040608034484f38008005bce8011a4afa2c000a08247a300027080740678f800a60808d37008a248072150678000c056f40008008000b50d0b40821608eec8100002c8184043c74001e0801a23000a50802a080c7f9001fbc8002082d2db0003c880240801f0d09637080520b498400260829ffb000140806601c42401d208001f7032f1082180801459005ba080364f71ec000408005ad002fac8060087da4d000114801a080025f08f128800a080ff65000324801a0802e2503ba10801c,
  0x8016550d54f4802402bd54003a58c4b8003c1759e000740cfe0800240800097080033d08edf101fe32f44c008aaaba2002d419b19800e608122710014fc800608009f700c6e080b8b032b0000c08000b3127a58826c29084000c48915e8001808001df00a30880320803127001d8c8022080024100daa0806e16f3340016080689f0057a880021cc18c001c09f54c0014080d31500049c80d0080e53f000414800201d4700058100002f6508e081269a395c00509d69c4015c080563f00616c81ce3f60e0020a065a1400123c4598010c08070ff0185108062069ddc005408097b100e584801615f0d8001e10000139896348054066714006607663800360800191008e2c801e086e003000060804a08139d500019480420801f850d0618807e52e43c0016080152b006ba0800c0800a2106efe880304bf798000205d4ac0028,
  0xa4c9a8011e1e42cc011a08002b314d348805c02824000d8080010d012a7082fa08004bd01d3a4c006032ef0000c7f45180046088e0e100012c801808000e3060954801e2f6a0000066c6204000e0db0b8002408454d5000230817e0e90640060036e040074080085100dc9480126038d8001c029e50001808b59ab00006080060801073002814802008025e10062cc8016080677900028880ba08026c9000b7c81c41553540274d5e184003c17b68c002608049ab004e4082aa080008908486480b40802da1083a5480501dd65c001208004b10043c08040080004905034080440801b7f016dc8801e0d91fc003a08008bf1ff2188038080050b045968805ec5b77c00b42d26dc00b403a2fc002c080429101d94480de21ec48000408079cd0029d080560800b9900ac3c80880b35740012080830b000f30808408002ab007e1880e00800e87349858805a,
  0x854c6700005880120841f6f00010c805aa2bec00048031690000609ac7c002805c364001e077cb8003e0c99a400524bea180012082e97b000ad48014080927d006e0c8238080a7590001a4800c022c1400020800989001b20803648924400220800b574d3e5080780801999019080801e0cbde4005a080058f5b49d081b80805fe7000260840c0a05a800020cdeec002808019b11efbf480080801dd700563c8004468bf40078081a7d70000cc8014113dbc006c144a2400300cb720d00000480ca0a8048000c08003c70166e0803c52102800600cb6b800720808413012d5c801a08029a70006d0804008000a708000fb01d6d1007406458800700705a8002a0c4c7400021c2d30001c080057700f6788026080353301ecbc80460806965000d2080e408051a10020b8802a08001c111aa4480aa08001f300e47082380802e070ad94080c8174fb00024,
  0x2921001e408ad34b00001881aa0800167014a5480b60812db70004d880340581a0004202115c008608121f70001308028080146f0090c08062080085f05945c8016080013301c950801e0805a4d0009cc810e08010510052c8801201d13c0026080683b00059880160800af314d69c808c08006d9438014801c045ad401c4081dcd5000604805a08003771063f080460804159010af4800e0800293007e58805808217130004c8801408039b301475080160800853002b448072b42dc0004a0800cc7001ce48060202f54005208007614cbaf8812608008bf0cfdec82c405eb6c00260982d80016083f0c10005048150080094d04229480a42fb8bc003c0815a1f00011c80a80807fc90002e4800a08003df09d78880980801fd30007d880880800115078228827c0802605058e00801a0806c35009fc4806c08014b7004b5c802a08000475bafe080361c111c0006784ad80036086590b000034803c080d8fb00089c806c0820eb70002d4802a,
  0x80157f009274803c0805aef0008ec80dc07df04003608011a5001b48807e080011b08002bd09dbcd006003f00c015e0800dcd00334081ea51dca401bc85d04c014a055260001808007131e9870803c030af8001a08018c7000e5c802493cbb4003002089401d20800d8500208880540806e45002a9080e008e07d7000010802422437800240911dab00004080460801727004f5c8108038ebc007a080079f04df308048109d60001c13e7c800d20232bc003008044c9029634803808017b3000eb4802820922c017c0805455007c0c823408032a704813c81bc0808f150004cc819c080062b08008bd0031bd0044080017b032c84801009bed4000608aec29000060801802c370002a0804fdb00713480e0080015b0800269043cad0012080016f0a3708803008142e10002f8803408001c91cdd9080660824b1b00032480080c859c006a08000c701f3808002025274002a02ace80028047f580164,
  0x8045ad008c8480942d36b400080800bb71ed2dc803a080044500ec708024ce8f68005a07fd94001e047ad800b0080055777058880cc8c3e000006193da4002a0803b7b00496080168e0df4001408062ad0005d4801203d2c8003c0802a6b001210813c04141801a68bf3e4009608000c10696408076478674003817a9ac001e0858ebf00005880b40812f5b00034081de0815a4b001d1c82301ccfc400340800557076e8480080800821001dfc802a0802a55006148803a0494ac00120804e35000b4080200dc3000034080050913b6d8803c31422000300818f350000c0801a38b6e400544ae25c01720800047080078d04200100fc08047ed000408802601bfd4003c01ebec00521f926000c608017ff00105c80320808cf3002bd0801c0803325001158805c043240001c0803bb70134e880e6cf072400180809413010fc48162985d9800ba,
  0x800e9500d6bc801e08013f30010808008080247f003430800a342dbc000c61ea74004408508db000244808e080079f32aa2080800af82000820800d135ac8dc80201b0cd40030080b58d0010cc801e0805cc301d240801e11d94c003c0803daf00625c825018258c00962498400524080013d08002a107b6690024073c9000180800061080018d02db8100040a1fe800806a6be8002a080287500470c8034080420702b65c807246fbd8002a08024dd002364800c67683c000208004070cb0c8801008040b100232880f83c47f8001e02ed4400ae16afc000e40a60b800040800d011f4a908042080059f00290480120801fbb000c488054080033708007090055e100800800b9301126080180800a610e3e708010021750000212f81400522fedb8009c08000c70800239024bd1025243266c018c0b5464003c080555b0020948122089a4230000c881fc08000652bf500c01a1e1b340078,
  0x53a54001e03483000300874b0001408000df029428804e080524b001c3c8142393168002a08281350001d480260d572800184fc078037e0efddc005e0e88c00084027e58002608024d7061ff48048180000b980854807c02f3f4005408007550b59ec8242080015109c0b8815408171e5000c3080540803fad04eb28800608011d13aa4e4802c0800e3b004264801208016bd001de0802a080a6990002ec804220618800ca732b4c00441085ec009a0800df3037968801808003550092588020024ab800720479e4004c08009ad00335480360801f4b007aa0801eafed14004a5db4d0000408011050095e8801208001250b124c81440902de1000024827c0803a870341ac822a08006ad0046108022080acab00018c81d6080636d00112080249f18880094080589701afd0807a0809bdd0001ac80e408078dd0035ec8052072690001e044d840044080608500ffa48028,
  0x2d0600032080416b00082c80960800061585b30c0520811351001524844c2b6afc007628a9580014081191b002380800a080017b4dc454800208583870000b8801e25379c00a65560e0002008006f122a6e0800a0827fa9000b64809e0aad70009a3716340018080076122e1a4800c0800eb102edc480b4086a27700003c80b40230dc034a08535c30000d0801001fbf00002080045500463c8012081832f000298802208030bf008f048014080152b0019248052786e880090037b7801be281674007c080246700c9fc806608013070bc868803c2529c0000e080038b021ac4800608051c1000c58801c1c40a000420c291c002c080028d1745fc80466af368026c1474a000160237e4001204fb9000d41f9f2800c01dbcb80114080202d02050082aa02ca2400200802c810007ac803c0808e63008a94802e202908000c7f7880002a,
  0x801f5101faf480264c6d60000a080009d08002830e30f500148c32cc001e376a9800c0080352d014b1880ac080015100c390805608001990436f4800c0358f4000c080792b01603c80700809d5500060c80900803c5b0003cc800e0ed8d8002e08001f3098afc80a2080049300ade882c08c6be800400b60e8001e0d0e9c004808000a308000ef0cbd55001201a538000c08000e303edf0815808096d1003440803c0822b8f000608800a08016c3005394805a03d800000e080136701ab3c80460801e490037f8850408001c1017b50801a080330700bbb480362d85100024651b78002a11b0fc00182b425400720806efb001300800408014710051d8801208016bd00f834807a03c02000280801d23001170811a15cc5400140b3834004608000e3017cb8813a0805435000ee48240080694300905c8036080f38f000e0880ca1139c4000808000c126b30480160803277000ca8800235560c000a,
  0x19f3800080848f91000118802a080d5c7000134834e080023b7a88b8816c334bf0003c024588013e121524000c08008db00e1fc802a080def5000b70801a07bc140058189edc002a08078770047b8803c08082150001e0800e395c2c015008026dd00d124819808210b50000ac8036072b080120270c68005e080013d0b675480180f24e4001e0800de553b9e080840800c77002b98802a08021af0014948008031844001201f150000a081611d00095480024345180028143fe80030099fba3000018800c0800fd1032190802c0802135011db8800a08002a161cf8c801a1624700028080020908003cb017ac10008098261d000010804c08290cf0006a88024080034704e750805a1a438401560344d000fc046f0804b8080860f000ef880ee208c4401c408223150000ec807e08006490cbc688082080062b08fc7c80aa6d789000102e04100032080042706856c8010,
  0xaaf5f80006080001fba0a2c803608085510007508086c2560c007e080041b0800755003a19002e0585fc00320808e8d000a788012021bfc0010c1c76400600800d81002274802c15a67c0024d6d65c0016d365780002081387d0003f48006af3f48005408c5183000040803a08001f32be2ac805a08009a30fa6f8800808024f701b23880700843a690000a88146080059303b3fc82b80814323000284844a0266a8002e23cdcc006608016eb10e4b08002080044f0b50dc8028080011b080016100cbc500ce032380000a0c3fcc0024080001d0e724c80184e96e4000e08032350065088016080199700893480d259458800620bbf615000004806a024930002408245b1000198808a158bbc0080080094f001aa48004080151f00204c802404ef0c007208005812ee7e0800e081210f002da480900801933000b6c808808006650cf3cc808416af94001e080006d639750802c06bae80058,
  0x20dde000d4080cc4d002f78800a25c71c02a208082f9008920803c0801c2b0117f8827008185f5000f388012080004306ae14803064bd0400be080022308006230087d9007e08001fd0086dc801a71e32803a0180e880018a8efe8003c0802149002730804207f95c0074080e0d700025c8010080614b000294803e2b9ee80034080069d4bbe8080260801fe7002bc480100801279005bd4802c081a5a5000404800a443ef8002a352bfc0032b40bb000184aa14000660fa21c00a00804fbb000d5c806e080072700c3c8819c180000b210d2080127732ec013a26ed48012a17ef7400b60362d8050e082f34d00006c802a0f2b9800120a0e8af00000c803208001bb00bbf080180c87200006073d44001e080013358a248803604967c002e08231d7001290806e080021d00b5ac807e08003b900b558801c0800fa117760080d802c910000e034a9c0016,
  0x1921200014080023301718880cc0808c9f008060802408004690089a8802a080154900a114802a0800f31004fd0804202a47c006405399401da0800059080025903177101ca8bef4c00303c36ec000c08014590ad09c80482b5cf400bacecb600030080152b074140802401c10800040800f4d0119d0804808001070481208002b749fc001050892c0066cc6a5000cc0806703000dc8805608005ad17429c804008063f50095948026080325d086fe080240807c0700bbe884a812adb800c2081b0d70005248004080091d50f66481042d9dcc00720421700030083cd630004108016080023b015ad48030026fac01b0076dac00c608001f30155b88068031e08004010ecd8005408ee000014369268002408ecec9000010806008006fb1e0d1080302f2d5000100800709004d10803607ca7c007a0801df90032b0803c0806037008338807e11e43c008e,
  0x7c67800040800071146a00800608000e30205bc80120800d813949b0810826b14001ce0a2c3c008c9b3bac019603156002281b75900104bc28280106080061106144c808a08084ef00a03881f2026d54000e080019104df38803c8fbbd0002e080001308001df1e47f5000e0802ff5075b3880040800185172950803e7b71a4003c080022d228b84802a042988000c024a10002210992c003e0805b6700eab0801c080aa6b00097880aa1dd00400248b55140094081066d003d5c80141884bc004e05b310005e9eeaac04ecb2170c01e608004ff044bb08026085565b0001b48060080307900efa4800628000057be938802a080116300250c80d805fe0c000402dedc0042080119b20200880d403322000ee08003fb861234800208000350bae00806c55c0780016080e73d00030c803613977000560800029b1ec0c8028023eec005a,
  0x3b33ac009c080234505214c80060814a29001728806208114350005bc80de0803143006ef880d01f20d80128035a3803a8087de3700003880186677c80040084f4ad000048803007a508001e08000a3080051702934d017c282e2c003a6544e0028e080391d000b64801a099b27b0000108034080013d0250f8800808954a90000388066080112d067b74801608171950004208006115254001a08010251a2ea080646fe50800b4084facf0000908018080110500db00803c080019108ddc8803c02b35000200800757019c30807201cf6400120803e09061fb8800c080d4e30011f08060080011b0106d081980f2b400204081c39d000b38802e08008f9037dac826c080006b032b5481f823cc5c00120889300024104e5800182dfab8002e081c6a30008f480c20ea2c800820801b5508450480420389100024052488000e1d7f3400700ae81c006c08008dd006cb480b6,
  0x80048b004d1c8048084e7bb0000848012080044f004998802a0e5ecc003208001f303bdb08006212ffc00220811129004320804e0800d1f570ef4815608005d5174ac883781e6b5801b84375880040080037309013880306ef568003809cb48500000880180801d7114e3b880420804fdb008d1c80b80ca02c00140819f21001024800a46c6f801e80800f53010b08800c95dd60003c08009e3001ad8801201e58c002a032210001c0877381000168801208005770341c4807496665c007c02ccac02be0241080044080e2790010f080360802f41074fbc800a0800d0301f5f080120228e4006804df8c01120800683003bb8820c5564c000dc080b827003648831808034a5001908803006fa98003202a39400100802b4b015954800c0257c400020802e9d000548801e131344000607a1b0003c982838013601adb4005c080fbc300015480ac,
  0x8023ef00892880425aeacc001809f558300000c806c0802ff500bc34809608295430005a0810808252df0006f080380d6ba001440800be10053a8802e0e81ac00802ccf740028280b0c00d461d8ac011804f25400bc08006fb0043ac8208082254039c05388c004e21ff48001403d8b00016080d4e1003954801a0800f0b002050803408004cd008688800c11a750000208001a519996c80040804a6b00723c805c0296e4000c080c7a5000fac818c75ef8c003c0803b590074748034080008323094c80020800b51005f188052065e7403142705bc001c05a3fc008008002dd03c4fc80403a4784001e082d40f00031881880acb2801da081276d0007c4805e058c6800e6080055700764c8094088746700003c817c080018d0345948022cdb40800420800e2f00f12c80bc0e82f4000c59c3ec004e1798e8002a09b286d0000148064,
  0x80011500f1d4824c080037300819c82b2031b0000020833a8d00028c803c0831fcf00010c803008002ab00c044801c02b22400202cf4ac017e5abd30026a22590c011ac302e8000c2441d000548ab1a800240807e35000660805004960000903fb4a000180287b0004808a2e0000a082bde7000ccc80720802a55012c4880aa046a6c0042023cb00006080291100e90c80120800a3900aee08022097abef00000c80c03fea84001208004e1002fb8801a080136d0b257c802a0804261025df080186fc08000240800295020fa882100806fbf0196a8828e058abc0010093dbc005c5f04ec0022208ce00158184e7003420804e1d00047c803053ab9c002809276a300003c80442e352c007001db8c000c080082123556c80660800a3d001e90802619dbb400060801885090428802a080004f08003370e702d000a080001f27d350c00c,
  0x80016f05094080ce0ac3dc01da1d76100132249a3c0004080055d0458c48012080187f000ea08024080009702a3488036095aeef00002480060830d6100006080840bc95800201bd9480058698868000c08003b30ac290800801e2800016080035f008a54800608134bf0007988006176acc00240ce16c003e7c0d6800fc08001df00e0808004080092b9015188078a68be8001a080044900b60c80400800425016764804202bf5000f80502a00232ada0cc0168081ff6f000c0c840e3168f0012c080018500baa88014081afed0001d0801c0800977004f38801401cbb00012203f4401860265000006044f14003c069a9c002208002330285a8800c0857a000360820831000bc48038328e1c0034084581d00009c800c1c1184002c09c6dc000c04f7cc0012080019900b2108018d8e2000030080096b88a8608052,
  0x8002ab00c498801a140c440082080267b0020d080aa0800c0b2e89d485c808012791b948c804e0803c43038730800608011c506e81480aa08010c9002290807c0802605012eb8803805a218002807468800ce92b454006c080035f33d43c800a04575000200860047000050801669eacc003208095b9000260802a06dcc4004e080006d503950801e0dae4c00281b2ae400ba02c7f0007208008a57a13b481020b740802f603234400460818fd7000090801a08076df005464809c080483d003f348046080924700b56880c28a8f8c0076ab382801ec272b500042080109d009bdc8072963e88006e2138e400e40801445003ab4801024bebc002ad78e30000ec4325c000a08000ef0125a0801a080041b007364803c08285c100097481b008f5cc00be080543b028ae880260801d390024f480300800443029e04852808521770001c480160800c2500c5d08018,
  0x9175c5000028802208df52b00006c834e0803b9f04acb884fe080545f007d94801828f284000809a90c001208000e308000ef034ec900060ceb54002e438d2000141069b8003c0a604000040803c890409f880500800c250509088036084a18500007c801e080cca7005ed0804228c304001008000e9080018d02d0b5000816f8d4002808035ef002fdc80020800337263f68805a08004fd00d30480547694d400180f707c00360c257000d208030a3000f5c80a004d1e400c617868000c204f56401f210f4f8047e08c4b400260806b0001c081c03d0007688006087f3c1000084802408dbdff00003c804e0816df30000d880d4020800003408016190c22988026088c4b3000064801ec70970000c11c36800060800dc9006f94800c04fd440136080526100142880783fbcb8002c0f3da0010008005cf026ca080180800469004ad08038080384704da80807c,
  0x80006703080480480dc49400420806f79016338805408005110055e081aa6b4594003210329800529936e4002c080f2330041fc8010080002f175c14801408000a73c9cf480340800cb300feac80ce080244101be20801e08013c30366bc802a0802e33004c90806408019db05e7b8800c08002390129f0800208272fb0001c4807e08002230705d0801c0803c110083288054080018539d47080800800a7530949080160807fcd001e2480de0800ef902df48813a14e4bc069c0c295c0036b0387000040805bf301c4e880180805d470005888008091155900002880700800b1b025de8800c0800e5902f5b08030080028d00c0908002a078fc000401e8f400c20855db30000e0802a08012b9000d04810208012970076288030080039704e8688094080540d000300800c0800035080068307a9b9002a0446dc00025f27f00004080188f001a8880840800097463980801e031d1c000208000530377c0804c080b46700be68806051a93800b0,
  0xbc123c004608030d7004ba88038087e680046080480101a574804208007c900ca68801e080263f0c3f9c80069c0bd0000e08017330049e4800a76e2a00030664140000208003f1b4e7ac800609c59000180800f7f0434808004080035b08bae8801a0800a930143cc805408010b1056f0c8060062b04008208127390002b88036185cc40018337a7c0014bb6db4000c0812f4f001d14805aa8fd48007ebc40bc002a08001eb019198809408030ef00249080fe06922c01bc0899dd500007c811a08008e100b978801e08003b309059c80d602cdc0001419c6d8008aa9eeb4003c4990fc008e0ec91000420394a4003c080490d00ce04800e081bcf5000088804c0801df5120fc0802aa4bf2c005a07b258006c08004490dcaa081101c564002a608007c90035d4809a08a98ef0000c0804a08067df00022c8240049814002808000b50280448060,
  0x8006176d3e18802c3e7df0002e08003fb0173f4801230000038bb510c02a7d9e5c002605797000060c228400282f3d9c001e080060703f3d88054080011b08005b301b931007808008cb0242408086abf47c000a08cd60003c0872f6b0000a88048cdadd8001e029ab4012c3dcfbc003c9d617c005a080b387001758882402add000700800665c34dd080180801b05001500801e080166900b3dc801a3b53d0002808005ad430bc0803cbe7f5800720243b4006277c060003a080b7f5006a2c800c83b6bc000808005d10d889c803a08006110035d08038080020900b8a0805e080621d012474800e0800f25003c388034269be0004a081942f0000ec8040083674b000264800808001250cde4c8030022274007208019c7145b08803008047050176d8814808013ff0013c8803ecd495c005808004d510e7a4804a0282b8006a100007f054714820a4d0b2005de,
  0x928b4f00000c806ea64de0002212e3c4008a085818002a08520f10000548074288524000c4bf80c001c09360b1000024803c097529500000c802408014b7028a0480601884540072948e58007e073f8c00180805afb00054c801208010f1019cc88030c8a348000c22f530006c08008f91064b8802a080010108cd3c8062321fe0004608005990125ac813a645f20002e080e71f00030c804e990b2800020842e4d00049c80040d36740030080042502f3c4809c2250840032081216d0001a0800603ff9400880800943020ea4800c080164f0014c48038085345f00012480100444fc001a0802ba902f008801208687fb0000a48034b05f2c0054357e64008a08002954d9460829c08006a11793788474080041b03fd40806612033401b608022a3000758804e081ea570001dc8042080136902fe888072324b2c00280802b4f0013bc805a0801c8b003000800c,
  0x8007130feef08088080002508003df0dbf01033c08008bd079b18807a08561c001c395c640002080091d00afe880460750540008189e5c002a0a8fa9300000880040800c610161a080560804f67005f5c80d80803821006af480ea784a5000308b319000a2080026503c734806c080015d080028105063d001c18081c009e03e740005e814bb400f81b2f9c019208053ef0035f080280805c510002a08042082346100036c805a080c5770052c880240964e0018e01c954006c104564008208002ab82ea388012209814004208016a90c09008018080133737e93080480800a9900b7c0802a08044a102283c801e107a900042685584006e08382810002f0804208006490055cc805415146c007c0800209080033500f2ad002a02f448003008017b9006f78822408121b70007d0804808124b5000ee08186087c2c00126bd91003b40800d3d0014a880040802327006600800c080275f0094f88036,
  0x802947000d3c801eaae918001c03b1f00008085138f00016080248472c8003a080006b08005bf02723500080800269008c8c80540823bcd0000c4811408001af058ad4832208000072cd9c080300e02e00270127f80016e4ec03c001822104c000608035b70080e880260ab3bc001848d0f400421644380078091eac30000388064085956d0000308182080044f01a54c812c07e82c0060081a197000a64802208009e31195b0804e5eefe40038231c8c003c286934005208032c9059da8801205bd34006804f75c00300801efd000c4481740800b9b003e2480ac080010704fe248086080092502412880b80806803001c08801e1ed704034e0804d5101d04080f60802cb30668f480140800cb30cddb4800408005cb09870c8032080082960a6408088080031300e3108080080e243000530800c01bfc8000a080022d080040700d5e5004a53d91000646c4248000ea3b3d4007e,
  0x6088b80024080164501969080c602c71c01ba1dee300228080059f491d6082be080004308001d305834502ac0822da7000624802a0800e9b0019c8803e6d756c0006132ad00010080035f1fc290801a06c55c0018082714f00011c800468054400aa091f700052086b29900003c8020080c89300040c80a808009eb006cd480040800265b989d4801ec66f78000e08002d708003a1005e050024080101f00df3c800a08033ad0133e083840800137296c5880ba0804067001e3c807a08003710051d08058080004708002770958810044bd0e18001e0800c950126bc804c08003f505228480325719c0000a087475900005480800811fed0003a4803a0805a2f001518800e04606c004e080015d522580800c0801df500107880064a6794001e542c2000160800859071b8c80980800e5900218c801208017270033a0804213acfc0046b6a15004386bd6600014080033514e9d8807c080044310a100801a08023a70006ac8054,
  0x803d85000f6c80027910b0000a01e4bc004a080020b133d088090057c68001c0200d00018589b60001204bc540020030e9c000a08001cd021d38801a080098f003d7c8022090396900003080120805029000a2c803c3d911c00b008034d308977c82041d90b4004e071230001c0805c6f008a48801e187284003e080fcfb0003a0803c0806c970004a880161254cc0024027dbc003608008db821f8880c20b17b4003408003b308007c90047f500141fba9400c00f133c006a6573600054ac9308000c64d5e0004e08000df0eddbc816e0800e590a2f4880e6cd2ba401e4080b8f90002f481c47e7a8c001c1a2644003008000a308000c7019d35003c03ea6c0018021cfc0056047860004e08029ed04c8348054080134f00b764802e0831bc100018080184b5b50009201af9c0016132900002001ce400084,
  0x58915800540802d1f005ee080020806caf001774805a0ba058009622f034006a04db980002080111500103c80b208000354d8140801408039b30274488018080003d08000ad39af290010469d58000c0800c6d004d7080300228300012080dd890001ec801ec9fe100060080009508000a72e767100620803f0b00d3e4817440940c039408014a100d5fc80d40804b0b01870c81c80e3d1c0162099e0d90000208006080116300dd9c800c08b6d1700008c808e919aa0001e07767c001e080bc5d0006d8805c089be19000070801e28222c000a0ab4e0007e95004c005a08001e70708f0805a08000c102790c800e0bd260003a35cc4c008419b12c00360c5358002a08009ad17bca480120a8240005c03b678002a02cc14056e06c3a8001e0816ae300282c801483f9ec001c7099140008088056700002c803470650c02a2080954b0005808256,
  0x8f009d000058808a05612c00a8080023308002a103e42d0004080016f080023901425d01040800d0146969c80100a008c00260800623310028804c5cce500018080035bb11da0803863bcf000d2048434015008c155b00008c81ce072a7003942b3458016a0805705002594803aa6fb60005009ee400010080b43d007aa0805a2a8124007208075a70004f880243fc0c0009209572c000c08007cf3ec69c801e08005cf002a98801c08006bb0098d080860f902c005808000671e9abc804e0804be30136c8804408015c5015730800a08001af0412a4808430870c0078130fec00620803fbf00cc2080048384b800a2056d840006080085d0b19188018080095503ae18803829295800cc08038e1000dd082f2082459b00057c8476962800005417d7d80004080021d0356d080020f8534002a0800449085bb8804e0800481008b248022080346d008358800e057ed400fa,
  0x2733c00b0081b9f7000ed4802e0802c870960a8804e1da6cc063e080079d02a530810202a9dc001e0ef8f0003c0800c731176f880460800fad002ff4802a0821455000078806c343680002a080069d067764802008158c50008e4801c080006106f66c803208009d90094708090080044f11987080be086904001208301000660801979000b1c8032080445300706080a01169a00026080011901e584803a08004250140a0801e1f76c4002626bd780018080a2b3005d58803c359bf0006408017cb0030a8801e080010f1319048030064014004e5861d002e808003fdc32a6080960386c4051e10d6f8003a080366d0275c4800e028c780010080006d0800337107ef9001e08fb53900003c8008100ccc0042480c2800183897c8008e080014b12771c80ae08026dd002f1080120800ce3005304806e0800773022130801c1d5a88000e0800a49117a0c801e08002a53fc5c0803c,
  0x1c6be800885d6738010a108d94019e08018c70aee6881fc1a247000f80800af30283c0812a080015140cbb480ecc6e8c4004666a728000e0c10640052080038b153fd880020809d2d000454801e080215f02b6188034097aa0005482dd7800b0088828000a0800c730055a480060800d870262c88032039a940046080183b0009d88192080098933564c804208002595db220816205336400140819de100043480b40801ca300311c81de73bbd0004a0d69cc004208002f9035d68800c08478690000e0803408006ad00a428806c080e8690004e081340804f810003e88054080386f058e7080301fe8f000a8080273505f1e08228080003507097080160c5cf400060ecbf800500833df300011880ea1281d4002408e5e190000148046081273f000e1080180840f990002a0802c367d98011a080266500076c800a0e2680000c0b27e8009c0801e2b009c308036,
  0x805dc100a96880da0803d9100314c807c0204b4012008384430005ac824c1accdc015e290108008e08006d90034ec807e15dad000140b054800060800581008d748006080904f000550803611dcdc0006081b8650001b880fa080116901d8bc8054080220f04dbbc806c0e61e4005608040db0033e8806008045490029c880540800ed102c530800c10b058008208017d500297c800208164fb0008b080528c592c00360b1d80000208001a502d2bc80960389f00154080121d020148823c0805e85001030817e080085100f954844c56a7cc00220821d670002888018081a561001ed8809e07f60c00340870e530000fc802a080e98f001110802c08006d3003668801e1367fc00241cfab40094080019102f604807a0801d750ee7f8802eb3066400120819501000678801e2cb83c0014080075506a184800c036e5c0052669918008a0bbe540084809ab401fa,
  0x1b29c008a0800d81008da0802808003fd005a308078083c6e90000608050144dc000220801c2d06d6bc80084a8f1c005e20c8b0001e080637f00084c80503975140006080c623000c5880be080016f05fdfc80665148000008709e500084080060d17c1f8800a061cd40096025ed8004e080049d013344805a0d4c88001291bec4006801cab4006a0840f3f00015080de08024d9000bf480480800c89436914830e080027700e61881f0080247f073ed8800c0b91f0001ad508e400ea02eac8021c08069650045d0821c0989d8004c0800b930e9460800604f8fc0006080148d0071e880260904dc0028550e6c005c02f74c000a080179f0113a0800e08005b3013c6c806008007c305f3d4805a08004c10167b0801c901c38002408012b3004b30815001ce30006e0800683042874801e0876a0b0001b8807cd18b60019a080003540dda480b2,
  0x2dfec01ea080020b01e8d0804408ff55100002880726ae13c00300800851049acc800a3c38d00012080056512348c8162080109100c6d8801208010af138a2c80600807f4b0008c4801e0805053000558804208002cf052b54811601e50800a80804d6b006f6883fc0800373021bb080188fab000046082004d00020480ae08006410492d880de08054710048e480722ab538001211ed1c002a0800b47006c00803c80302800262f645c000c08014d5009974817a0811a95002c30806031cc100048080000b2e0ea0801c0800aab0148c8800c06da1000660800fd121c39c8024082d4e10000cc8006121c50006208120c00ac26c99400b0081ee1700008c8004080489700204c80549a0c14021e08003b900494883361be1140010080030521f66c80600800fbb00ed0c807e0936c0012c080008b033c48809ea9254400be2b2210000218cc34001c080232900f75c8020,
  0x219c10009a08095390004a480b008000b504d13481f80814687000b44828823348c003aa61b98003608003cb0055ec80cc24948c00ba08556fd0002708062080341b01e82c809c086e1c00060800a1301de28800420796000500801ba7008a80806683532400340809a610004d480bc0802a8300bd4c803a0a3320002c0816ed9002578813c08022630ac830800e080008b0570048006055868002a08001df08002d701183d001c08168df000144803654ec1000300800fa701a130813a087ffe500004c847a0802777000e38819c080062b0b6cd0804e0800fa10049d480e60800e6b0066f88004080229d0f6f00800e27c45400108a140400ba3ee59000661e86340146026378006a0808b5d000aa4800802c0a4003a718fe0002c0809ca3000a58800a08d03c00bad104c0002608c50ef00004c804008008211cf734808c0802c5700127481d80b6b8c0086080122b017ba0819e,
  0x9f8b9c0028080c2930006fc800208005990097f0803001d0f0004c777048005014b558000c080082725be808022024dd400920c7e980096080bc7700503c82dc0cf614000c1fd33c002808017ff00755480127723c800a208000ef080041b013c750042599520003c080033500d908801208000e3080010d538ecd005a0d8390008608006d30ac61c8066084e22900005880a00800151953e08847c080161903a7808150080098900dbe0800a535be4002a0a5708003208045ad014104800a080003b080004750280100a40800f25006118823808000957a75b880060707dc00d810eda400c208030fb003968808e0808b130129e48014056dc4005e0801c8b0011b880060801ecb0035ac803008013c300dca480020397d8005a057904005802cd0c0020295d240030080a70f00046c80cc08040f90007fc80280804b6d0366e4817a080018d1d13488086cfd33c002408008f5002d64805a,
  0x80019901ed10801008012cd01b5d0800201d6cc00460817c9500066080320dd65c049c08066cd01a28c804264b3000020080e4eb00014080160800c250d9254806c075d8c000c08038d5000da480140812a0f0001ac8064080010d080015b02b8b5402acf29a000088ebbf000600830aa90003d0800c0807967000a78803c080042d0307008090081e257001a60816c0800f31533238800223146400300800199009a84801608001b700c918808008000b3022a1880720801b6b00357481060803d79044658804423c000000a30fc24002408002dd00564c8038bd35b4007202c6b00046050db4010a080062f009bb080040800305004c98820a0800065080052f048abd025a080d6c70005e082e0082050f000a2080426c912c00c2c201e800f408028f70021308038080384b02a140804c080e66f001d58801408121b1000800806016ef400004081bc35000af8805623e1140030080244d0f37cc80040800c83007cd48050,
  0x80003b08000670d2ce5000c0804dc900225c80a2072ac800080818df7000478801007be88002c027e30003c08053ff001678800c08000c705c200804c08013ed004f38802c1c1ad0001c2eaa78003008034ff04a8f8804e081a8c30020dc809008011d10028bc80c6080012500ed3080e02445b002920f4fbc00140802047077cec801608000890db13880a808006bb01ed6880aa110dbc008a244b40045a16e3cc0078078c9c000608020c5000a50803e0801391000fc4800a080002b14580080560ce4ec005e4a1288004808ec680018026aa80002080047f07727c80120800d8d504a90801e98668c00463c7db80002043e2c0018744c7c00280801f910043ec800e0800761001e68804c79b9f0001451674801360800347080035f0150fd013208014b700bbf88144080276d000e7080a8080013708001eb0c6ae10020080277f0049608030080605f00ea4080a80805a0d00edd08090,
  0x6fc6a00030115580005809156ab00003080180805c7d003060804808004ff0bb47080125fe3a4001a9afdd80078176b88005e096edc026c07526c004e08034d3012e088028cdaf28005c0814c1100185080840249580072080e8af004b4c80280c09fc00540cc2dc001a08003cb7d288880480812ed7000398817a06569c010865a1cc01ae083818b0003a880c60800c9d641f04800227e1b8001e08074b70011a4802402900c00a20800b1b041ff0807008007610025b0800c08010f1001ff8802c080188f0e1c2080400805179001b60802a080fa99001f1480c697b780000655697401381543d4001408013ff0137548054081068b004c248024080350900463c80647e884400da78461001142233580204047a400046080020b0b7084803602f29800f0641c8800380525f800b4080c1e7005d7083240804831002b58806a,
  0xb067f00074ac161800227c66ec0012080010d013560807208069df002a3c80240c0d8c002c080064d953d7480820804121001758803208002d7671c0c832e08001bb0119888098a73398008a83ba5c0318083235d000244818a0823a0b00099080261f7f540012208be0003608a28a100003480109b9754003001d3ac00241700c400240800b8d1a0694800c0a6ecc00247187c4019a080758b00a7f0801608005d10097a480180800c7733e5748012793e900014b785a80012083020300008c80361d84c80030afd528008e093048f00000c80ba099a98001e080a00d000c6c81d008f493700001c808a0ac95800d80ec8b80048076ef800960998925000014800a08003b3134b38804e082470300006c80ba08023270084d884ca082bb9b0001cc8016080f08f001728801a1a2db4006a080146f0c6120802c02b5080034b47da00020,
  0x128a7800e601ee5c016c080269f003e7c80c20801445025b50802a08027c5001864802809dcbc007271f6e8027201f99c021030409c003418515401ee08ffbcb000020806a02a78c00362d9ae0000202cbdc003c0eb3ac005208007eb001ec0801208fc64000c01a8d4005a080023903153080202a43d000c6080013904cf9481e63e6c38021608078350064f482fa0800137176d88800a6d40dc00120464a0003c08002f924c6a8801e04b75c002008004810133fc8010081a16b00021c8018033a8c003001dc94003c08015672793b4806c080d3a5000474802008301fd00041c8094080c8cf000ce4801405c06c01fe01bda000cc08138950003f880d6080010f08003b3046135000c080022d08004ff00d14d0054036324001a08a81800665b76e40066082d0a90001f0801e1e28fc008215e8b000180800d793f3a208018,
  0x80003b87c8e8c0140816bf10000b0802a0249dc004008002c5a0f59c80300804e1903a1ac8006826a70003e32c9cc002208005030614d0803808003b9240040804808014b10040f0818670ab1c0042687b20002a1813ac0004080c6550016d4808020d7dc006a08047990012f0808c080370700d7f88612096f7400d808000df046574800c0803d790012d4800a08000b508000c7064cf900300330d8000203b0740028080098f333e34804482912c00040803f410006e48006070548002408042890039c08060080009708000b31eb401001e27306c00180819f7f00020481d029d99400040cc23400440affdc00520864789000240802a0804b77001044800e0818c970003d08010080025100c0f0801808006490fa200804208001cd080038b03bea5006c0de00c00200bd4083000004804208001df00f82080341291080008080092500372880709bea2800600809a57000cd88054080133701b5a08084,
  0x80021d75f100800602ef0400340800d010027b4803ccb5ddc001a08057d10016a0802ad5ee04001608002d700ab60801ebde724001408110b1001a8c801c080080f012ad480a20803ea1000480802029f0c00036080a913000c5c809c080020900834480902ec2f4015a05fd7804a6394e1c01ae025ce0000e0b788c001e0a196800340800025080014b10ad61008c080067f004a388076080229d00d4ac807408215d10012bc802e080e1fd000d988032080141b00107c80280801813222414805055f8340082080100f3942c0805033da60002804155000120800419003d5c80600803daf0011dc80ba01e078000c313fe000022d020c003c080b4170029ec8088080023929ab1c829ca4dee401247860540054a979c4022a08016090224f880c4205830001a0801ddb00114480040805c0b0041c4802608008332e8328801c14edd000fc08a08c70000488060,
  0xd05e58000c04d520006630c4d4001e39cb88001e0fc36c001e44a36000064b5c94008a09d5c0002051e5000070023ee0002a0806d0d0021cc80b40e0bbc001e08000e916f0c880e007ad08022808bae39000028837008008e91e0258801e2f5314002008030bf08ce94802e080410b0017a0801e08000c556823c80367e520800200800d2d02c22880400800edb0f5c2880660801d71002364802008004b1004bac80280808447000dbc805c08015c500458c80220800a670021608024068508002c0800cf7001c0080420ad3b4000408000d33a5fccc0060826875000f4880bc0801ea1055f70802e0b3d3c00b009d1cc0042080427300aeb081e409ccd802900800b9b03a408837008000b37ba548801808000530800065160ed90180545058005a0800e59005a9c8032080015d062f60808401df3800841165900006080034700743c80340843e0100012c800e,
  0x812faf000a2080380cd910002a08021c702750c80280802eb700488483782a9b94006c0808a4100d35c818603f0a80194087850001c08009a3006e2880322bfe1c0018082cd130004dc804208002d7007940801208aec7f000034801e080042d17cc6080700808951004b0082844986880042087307900008c80a008f026b00003c804ed51428005646b38c00246bfef4000a0800aed3ecb50802a0802ae30016d480140800e6b1c5c74801201f8100016082ae110004148012024ea0002c06d058001e40a804031604422000540df7580048081dabb000e88805a080074b005d0c803210063000587322a00002080eb090017d480400309cc004408054df00e87c850a0890ef3000040809c333508007c02ac90000208096a9000214800604768000280813d81003cf080362d8ae4000e08003f501e188811a9f6e740064c796ec005a,
  0xfc114004e049bd8000e08032cf003e0c80044fc0ec000c080359b06acd48002173818003a0800065048a44806e3b64380004080e6f3000720800602f18400120800049080039703eeb1001e0801337005de4800e0807e9b0046d88048138bf8000a080496d0040a480300805ae5005394805a2a3de0003832c870004608062db007944805607b8d8001c1b3c000066217eb4006002277c012008003e500b99480d4080017b017b9c806408034af0371048072082089d0016208032023074004003f81c00e01f91840366080582d030af0806016769000fc08005c90917f880b481f790006c01cb6800d6086bbc000c080035b0b7bac800e10c64800c4100065301fbf08014027d48001c0805efd000270806c0800a570efe98800c08017630098408026b7cbcc002a082e200292080003d08003fd15c4bd00480805c39001e0c802a080384b0101b8803c,
  0x6b780001211176c0030a93544004008311cb00090c802c36f85c000408002e72b0704802a080c70d0014e880d208c08ab000024802c06b914005e08000e920e110800208012711a477c802e080092b4ba7d0807802c4c000d20805315000b7c80e00861999000284818408000df0367ec80fc08001510107048402080552b015f18814409d7d000246a9938003e08006f100a6dc806008041ef000de4807e0800883002450801e1096ac00404861d4002c0c851eb000004803008006850671748030080303702df74800408007f7008d6c8044a2371c004608001370122a080120801d3500ccfc80380800b030bbb4c80120340d8000c080b105000350801006d290010e08011d1035ebc808008016a910b25c8060080aa170010c480420801a3f000cd080e8080002f143dc080f2569b9c026a0cc8d80228080e7050050388118080002f08001012ca64902ea08036bb0009c480040a88adf00000c80680800bfb001f248004,
  0x8010fd002414800c083c0df00013c80b81bee44000608023d500ffc0807201b804004218820801640800e0925d69080fa04d9f4000e08003712b0d80801e040aa4002e1a119800120800869050d3c800e62d088006420856000020805bf1004c3c805e13bea0009608510402460800e2109373880f8080082700254881e60519f400ee13b9f000080800eb7458e40807608017a50ab564806008156f500057c8072091efe1000030803e09fac4002a03c2e0000605110c00420a45d000280800f25248580805a080a349007f748042080024102e24880b6080a0db001ebc80a808000e9042d24801c08005ab006174800e1c4a28010e080146b08b57c80a2080e61d0044c8849202b84c000a08058bd01bde0801808001a500dcb080666a5aa40072080010702b440805602158401b63d0088007007744800720800af103faa4801e0802a65004cc88014,
  0x12774c002a23d2700060080eb6f004dd0820c08068170011188078080a279002bb880d00670c80078080062b061458800808002b33a54588028080983b002e68807201aea4002405166c00ae70f6b0006008000c5080015103183100029dc6e400be057930004207a1e4000e3984d0006008057050007708070032730002c5a70d8014a476ccc027c0804eb500169480fc0806faf0003dc811a021c20007e0c8384006c09a70d100001c80a0080036d0800407016345035c66404c001e0822981000f8880100800b154ddfd880800809ab7000688801008008bd9b7528803c0802a9708b620801e0800ab500339c801e08000a301a208800cd2a050000c295b1800200805df10030c8801079bfa800360802239028df4805aa53ac8004208006c53dcdf480f0043a940404081e4f300066480c0080089b001d74801802d304008a01acf80048080079f4e02d88012,
  0x833a73000318805608041bd003e6c802a08372dd00038880a6512d9c002a3c55c800660800c6103165c801abf7268000c0800373014f0080527f1c7c000c081594d0007d480089fd5dc002a0833e5d0001a0808a0802b3d001a4480280d0b8400800800bf50ba43c802a03f2480024080035b21032080042a7848009e0800083080013d039f4501c00803bc300108c806e08000b516444080c008001010580c0801e021124003c586b8c035a080160f0984e8839cbc8460003a080529d01d9ac80023c97580034081e34f000e40802c01a07800100800043080006b1c2b89000608088f30006cc8008081b97d0009f4807c08001c9080077300d19500205aa124000408aa2c0036080b0fb00c0008060033e400038080d643003b308010080001f08001670b7b11001e08008050a7e2c8008080ff4d0002148036080b07b00371880120890cbb0000dc800a080025f080028102634100a8087c249000090806808ee6a900002081746d7918003a,
  0x1038c4007010000e344af2480e60806c19008d98801c080036d101ca0807407277800780d9178008208000c108000c514622d018616fbd801ec05b0e000de08001cd008ff4806602d558010e03761401140ab504003209bc3000fc0839c890001d8804c0889957000060805c28aca800120800fb3003bd4803606a23800ba080926b00264480fa080244d00261080c8045620002a08016e10a1374803020179c00060800c5f012ee0800a04076400060210c0005008004d50271a0802a01b3a4001208012d1026318802202aa8c00fe071f78000c62aa700018089aa00024080035f0c8398801c08038d50229e0803604b7ec008417a8ac012808017d5005014804608001a5056a90800820c3c000181f7a1002aa08000d310b1a4820408047a501fb6c80442d724402aa080008308000d30360d9000c0800313028bc0806673c9d4001e,
  0x83127900028880800803001000ff8808a93ad3c0058021a140018080011905ee5480560800a67024308802e3171540044c7d90c00120802773001a9080040803c97068ce8804e912c0c0042080003d16f60880980800ce501e398807c080024b023520805410924800488c1c48005c08064090016f08028089326900006080600bb1a00132082d7010006e4807e5ffa00038408008db162d08800e036be400603df3c4001e080332b03962080340802cff016ed8800201b5ec005436f9c400180802f7500bc9c807608001850a4d3080980807a5f00058080fa03687c00c6b4a5000062039f34000a059f58003e06539c00de083a5050002f080d20fbfd4000c08002f50245fc80a6080add5000ca8800c0707d00026080322901a8c48066a0cef8001e08dd54012008269bf00017c803c02bfac0018082d99500091c806a080003508003d709bdc1003e,
  0x2498ac003c1b90cc0018080015109938480361580a000140a6ef8006a08019511ce1a480e48dafbc015006a26c02a80801cc903836c80f0080529700182c80180800aab0036d4802e08001d367f440840acbb73c002e0222f00020197f300016050bd4003015c714008608018a701629880180e32780016156bac002a080008b08000bf04a4190026393064006408005cf32184c80ea080002b080006d06576100c80805c3900871081782a4c20008408038d70036a880b408033670006f080440801bef01baa8804e0ec97400340afadc0020080625f0008bc800a1526d0000c0c2058003808001c100cd28802a08001fd0a316c804e0cc088001c0f732006860802fe702561c800c080673f0002bc803408003d7012ccc8024080297502fa0c80360801a4d008ee080320805db900028c801c036aec00909a6c2c00440285bc013c0800de708538c8006,
  0x1773240024080020908002f901a64d003c481cbc012808070190025b4803c917a5c0046080025f0cab6080560802239143494801e080227f002648803a0804b1f0009cc801a342c70000a0800ed10021b4806808245b1000cf48040080052f003594830c4459a4001476d4340060120e3c004608018550220e0800e02da1c000604c3a8001e1f2b2c00960288d0000a08008db02c16c80a2720768003e0c4e5c009689a9b000fa080037300f09c8116b44d300018212e00002e080062b04025480260801df50f0778809c08003f1026720809c08fdb80096081b2d500053c8118081d4b9000c6c8008034ebc005ea518c000da080031d025c9c80f001b6ac021c35b11400220a995000aa082695f00016c8004235c1400320339d0000401d0b80026076dcc001202fd380034050eb000020801f0115a2a4810c,
  0x8008f50175bc8026b23dd8005a033d4c005808006470025a4802a543030008a6077c401800802773006684803e391900007ea0468c00de080174104061883000ca1480030083e4ad000088807c0c1bf0002005a17000460802285004e2480a40409e4002808000df07866c8018bc1abc00120c3d98008c0800407aa8a20805e03291c0360080005308000b50392ad002a08000c708001d315d65101bc0800c7702a048800855b868001611db4c000e080121f12568080549f2498002408018f501f070802e0825939000774801802c19c006e0802bcd09a7d881c8080107301dd98813608009770d43f481ac0804d83008d34800c22882c001e0800223080023902098100100807ba90005a0804a08003133c58648006a355c0003031b22000100800b930ce4c080360800e2f0389c48056054fb8006c08034bb000470818408555df00007883680808eb100c628806a02160c0018,
  0x800167019d248006090c2d300001080b4021508016e1593440036047f20005e08982c005c21d1ec015c5254dc030c1f1ec402b808004cd033d0c8016080038b080051b003fc1003e086ddab00003480061ea4f80004026550002408004ff003288805408001cf080074500ccc1002a08be2400ba080bf33001c9880360da01c001e0800083058d1080540801639004458801a0800407028354813008004eb028b0c80b608002e70183588052280614002a0800071530310800620324400260801979000c288070096348004405bd5000cc03480801320a5ed4017808003291440b48072c2106000360f7974009e082068d000898804608008833ebd7c805a03856800500802b6d0020f8804608001cf080047f029785023a08055c90125e880c261a66c00760800a9f164b98805005b048008a084795d00008c801e0801b3103f688801c08000f108a000800c080059501a0b8802a,
  0x7417b800ee082351f00072c80c65c706002de08124ab00010c801209a940000a080018d02889c803e0805aa1000950800408039e5006b28801a08006c5afcc34801801fd5401ba086dc8d0000f0812c080b6390001688120023b38017c024bc00042080504500ce84806c05dc44000c080076179a434801e03cb50003605fa1c004c5257a400361dd42000680fdc9000343ab7f80108711138000c3df2c000688db290000642c32c002a212a10009c08008cb070438800c098bc000c60ff91c001608036530018d8813817dc18021e0800be91241548436902970000c0944a2d0000188006098634000e08f1b19000010802e08001a500d3a4803653f5680062db8ce4003a08392e9000690804808007570035a0801208002a5890f94803e080370301dc80801c08887cb00007880020800ed10d144c8042080250700a7c08072,
  0x80813b00029480500a1b86d000014813022bb4c006008018e5001f2c80a808007613ededc801a080433904b260801e0800083428d74805a1de550006a08008dd016404802a0800397012d3880300803623000528805c08004e102075080701041f000140bbb28006abb2a74002a14724001980806f53000e1082be0806c7300026480263e10e8001208b58c00360aa318000c7518a000a608001333bdb34802a08010bb006d808020080b40d00094080360803263001a2480220e2cb0001408074390006f8800c06113000240987a210000288048082f2a5000418803005bb58001e08040b7000a64805e0fa5600218080474b000af082ec0906039000018802a252f9c006659e5a8000208001d35d8ef480be01bb58003c0801541305400800e722c8c00183c8c2c00163aaf88002609c56c001e0e7d0000280258300014a59ab800c0,
  0x2288d0003838b5800054b20b5800b4082850000a01b294000e080bb3d004f40800c0801d75001478803404adc0002a08025d90031a4809202208802c8d5dcc803480801b9d00784881460809de70004b4805202e7e8006808cc4800245e8b200004030258000e08000d3176b4c807207c118000c09fa40001c31c638006008007c3005dd8802008b358003a092f8d500000c801890069c005cb5f82c003c8b57ac004208008db03313081300800f31534bd0803808001fd080035f03476100280799500044baf458020808435b9000318805610429c006c0805d6d0002d480d22f4d7004800811e3d000bf0801c080004f08000ad0d1059001a10739c00dca35c84007a0e4e0801120801f0101529480060804165003c788048022c080006198ec4000608001010192608056080a4750042f4800c0802983001444801c,
  0x8010f102ca3880a8080263f0693b8802e0d38540024027ccc0012080008304bea08056044c54000a0815f970031e0801a082091b0002448078c2ce3c000a08000fb0b0ce88066026ff4007a080063d011d98807808048f7002d6884ba080098f001b9c80b0038e3c00cc0802f1105a31c81368d1f2000624f9a8c002e3194400018080236b006330806e63902c002a080b3a50001a0803037e7000006080019900ceec80460807c7300022880720824c1f00006c801e081d6f300010880320803ec501e044811a1aef30005808021dd0a9e008030080350903426080144441e80022082bb400140427dc005e02ba10008611b324017808452830000cc827012992401b608dfe3d00007880780800fbb188c88804a029e9400f408003c701026c805c08064c100166c80520809c11001ec08038081a9ed0001f0806608237f700017c805e08fd74d00001881280aa8e80004,
  0x80855101009c804c08c127700003c802c0a24ac0046080150b248598850a17f57400a80291b40038080832900100c80660f098800400804c3300073880804177b800dc080c979001230800c08005655e852880140801565000dd080100260700048126120010403b9f800480813c970001a8807e0802875008b24801e021f7000a80b8e80009c0801613001268802e08005171230cc80080803b390039f480180804eb302593c80640800101011cdc813208037f3000a80804808000ef08001f305613100b6080098903944c8066046858004e0246a402b008031db0047f481ca080041941afe8800408004550074a08042662a6c001a188078001c08006f1002c70804e080690b0008ac801808003050099e4801a08002230091f08076095e44300000c80b408014bd00c36c8074087134034c08001af080071300df2d00480827b590000b480140815d310001cc80220c4f20001e115dac002c08011a10014e4802a,
  0x91adc000c080027700f9cc80260800aed8c0d20809a1d007c001846aa54003c080ba07002e44802a08034910519f0801e088e93d0000b48032067b100040080249b004b30805008009ef0090d0800a0806ebf00042c8024079a7c0008080069d00486480060836d630000e880060e58bc021408005f3002bbc8084091674003201b8d8001c01c92000a8080016f032cd0803015fa500074081dec100171883d808000d32cbfd8834c08000b508000d3047881002a03204c0056080004f090880800c65dcf80028080071f025f68805c080142100c2e080120e53fc005808001c116e93c802c026884000a0506a00024080008b0a7aa8808a59f73c00a20801ad500618080d2080230b07911c8012089f880066035c640036080004303e8808038087beb30000508064080006d05bf68803608002a505dd8c80260325700084b12288000ad8a4c400120271b000b6,
  0x11fcc4000e08180cb000fe0801e0444ec002206d860000e07012c0048081844900277c80721dea30000c08005171e68388004080024b0fae3080540801b83035f28800203cc1c004008003f500858c801a08006fb352370802a19d4d40006080016f080046302b3710040095d9000aa0800bcb06a8d48048251834004218fad800461f1f94000c0813cbb0004a4802608016a922aee8804e021ca4006008002b32983ac803c74ce540028080007f079584805408002237e989480420802ddf01e7c88030245e68007a0be0e3700000480780cc0655000004804c8a591c002c080478700816480c6029e48039631da1c004e0e6a40054008001d3080028104b1c1000608065c5009c1c800a08027190b56e0806603eb5c000e0804897000cb8800a08024bb003054802402880c00120838f4d0005b880ce094c54000404a73c0024a2852c001208019c700c8888012,
  0x47c5f000529836640006080169720490080180941d0001a056f2c008e080085d004680815607f05c003208002d7005ed081de3ebeb400020b6a70000408002ab0243a8803c38f670003c0ba1680072080146b000b1c84100cc629d00000481e6019f480010082505b0006d8800617f3f4001e080019106018080540800335006ca8800e0c770f5000004806a3aae680008088f80d0000388064080496d007590804207c5cc00d4211e340034080097703b334805006d79c00060802bfd0260f080480801b7f00dac0801c0800641010488800c0801bf702f0d0820a0811cbd000324801e23e860001e0808d370003e480260551680048084bd270000688024b8c24000ac08000e3080017f18724903fc08019b50013b083d8080003d095040802c07b20800240800b8904e5e080220374ac006e02138000060803ff100a9b4802408005ab1bc77c806c01d66c00ac,
  0x52924000a080006525f02080ea0c5c340020080010d084ea480161742a0003e0800fa30261f4800a14fb500042080ebb100012c8018098e26d000024801e0800d01002ca0800e418a3c0054075a040012080074b0efc68802801aec800320801ac903d9b48034282c0c00b00800b29052064805a04fe58002201bcfc0030034fbc0030a64124000e5fd0f8008803c378001823dac80606026de4004e08009fd5f13c080aa080e72f00182c805808000b5092a54802608cc463000070803408000952dbb0880320b43340018080550700c64c8018cf4c2400101962cc0036080008906df98806608002810470f48002080c8ed0005a8806401e4200080080025101c52080d60807b7100051c802609eb02f00000880b40493c0014a0b2cfc014208003b3080042d0156d9006801b2f800b40805a7700049081da20c83c008408020e7011e9c8102,
  0x89d0c006e08014331e81c8845008003fb071768828208bb831000014802201c65001ca08054610074b4800a06ea1800420811aef000114804208018fd05be60801e08016190040148086080259f007978800608025cd0019ac801c08021f1006c6c8048080024b0062dc8006589a58001e1b2a9c000c10077c0006080e73d0008288086080417700a36480107a568c004207f6c8003c16aa9000560839811000154800a0809d0003c08043690090d8802c05f06000460802fa50005ac80aa1c154000823c32ac003c08004bd0f035480500800c5f04895c803a779a900030738cf000309392d0000606a14c00424d12a0000c73771800240800071034e00800c08000adabb5088008080009708002a510b51900cc0e3a40003a100001308000e534740d004e0801c190042f080ae01acf400140803f3b001a14838208474fb00034880f27b14bc02be023008014a,
  0x800713002de480240802a1302ced4802008001b700f04c80300802593000eec803018f52c014a58fc7001c603c51c006e08654010002388348032dc801de0802a8b014244802c08017bf005f0c803a08000710ac3b0802608001bb023a8c8078091d5cf000014801c406d94000ca361640044bcd1cc0046767f7000a408027d1000e98800608017a52a685c80b8080ec5d000bdc8006b0d1e0002a0800bcb0068c48032080ec6f000208801608016250b27ac803002801401ee080151f079f0081840802ab903d2d883f8276f88003601e2840058080003b2452d4802a081434b0002e8804407945000dc03a368003c0803d7900f960800e08004e100331480042e8d5c005ab0c028014c080d211000d708012051f3400100800a99004794800e080109d1062d08004080adff00079880200801d231679188028056ad8001412bf50002ebf9d0c007a612a000016,
  0x79ce0001a07d9fc00280dcc14000608021b30e3c1080326656fc003c08001f702fd64843806322c028e0801aff0a7fc880585408e800240893425000030817c3e02e800600259a800d20bcc79100000480cc6c0f1400181b4f3c006a7ddf78001e08011390016ec803c22089c000c080085316efcc800c0a19c8b00000c801208002d774c7f080320800ae5002c9c800a08000e9b4ceb88008591cc80004117720001e09aaf4000c08094e700084c80180804dcf0079bc813808073c900047480962bae8000902e64a005c4080d7a10055c880023559b4001652bac80012080064789412c80300800df3211524801e828408006e27ba8c00360800469033ca08030185a400088080521f002d90807a0bb15c009a080079d1ca7a880380805dc700ce68800c085780001c080ce8f00025880860dd224000608002c519fe108022,
  0x28b09000080801709030080801609c93c00903abe94000e080b4bf0002c8800c0800e1d194600803411035800480800a6301cd58803006c1f8003c125c7000927d3bb4000c080089b016bac805a08001a508003f500d0c1012a087ef830001748066080016f04aa6080d45d278802be047dac003a081fd3f000768804408078bf004100807808036310007d0800cb13628000a03bf34000c0800e8f211ecc8042036588006208002a508a064828e0802719004ce88348bbb7580010080006d031878800c0db42000aa080056504946c80700803259005dcc800608020ed0aa2e0801a080092b03bdd48042b677b8003a0806e03000f6c801e0800dc7370f0880a2080006b08000bfd0d16d00ae1fd418003c080c09b0004e0804e35c52c005a080721701bff0807a0fca2401260805855011110800c080010f12ec38801c0800cc7233100809c03cb58001e45cfb400066952800030,
  0x8050ef0109e4847e5bed8001141f5a6800c608003130071dc802008915fd000064801808100e100461c8022080243d001db8803608010c100ee44804e042450015ed1cbe4002208090370006f0800808375b50001008078093759300001080ba080042d007084809a0802a2f000eb8809204c3fc002e0806ceb008aa8803208d891d00001c801208005cf019a2080060808bff0004ac80163e320800d413fb8006283d8750001a0804e17001d54804608001c1041010805a080191b054234804e0801bc503666080240800dcd5b2d98801a0e9ccc001c0f689400300aafdc000e0eb270000408003f500af38807408082b50017008040080038b012d80800c080316d00142880024d2e1c00e2080136d113ca080024b20e400042bfe54000e123038005a1a632c00ae08096cb0005f8874408066070012e0828208001a308001f701d89d001c28176c00120802e25011580803008657b50000608048,
  0x8a1f71000024808c86595400485a2e2400b8080010d0308ac80361eae78000c08000a708004bd01dbb10008080166f0a8b00802808f691f000030812e0800047035ac480cc0808ec7000c7c804694d010000c0808f53000ca8800c1ed800001408007bb011498804e4613240046081237f0013b080500800d0338b490806642568c00c68a0fe8071a08003cb17bc1c80100800fbb1631ac8024020d3c00300801159007e0c800c081005d0001a4802a08ab700012aa18c4000e2b72f001323cebb40120080386f02c99c80460800a9f0c522080186f8f700006081f38500084c801a244db0004c98a198002a085eb4000808013370f0c4480840a2a0c0012051518002808006f1bb3ed8803021538800860804be300709c806a083aa2d000288800609b99a300000c803008d6840066080d03300738080ce094670500001480765b4e9800de030e9400e0,
  0x1c71c00380800223018ee48058046df40002100010d22c32880c404a9700078080027763f9c081d408001010dab08804a0801597000e8482860819cb1000d3881948fd61000340803f670042788014644e400036080047f06ea4c802e0801d1b058f6880380801e4f084698818a0800b65013d6480440801183003e7480120801c8b00e1c880280800db705ed58802a080221b01b1a4803c0fc87c001493ce3c0048081f2d70000c480dc0398ac00bc0bce3510000048052080044500372080300801a89000e408026081d40100017c800c0e64f400520800ed1001098808c7a0a2000064c8574009a08012d1016f20806c02e39800960e988c00e4080022d5c3d848012080092f376350856a0226a4006e08001f712af4080900800ffb009460800a0e100c008623998000100802fe700072080480803cf1004830805408614800724649c4001a01eb5000543565e8005e,
  0x213394000408005d501a10c801e0801391003d5080f00800de500ec108174080045d05aca88080080077900b558803c08040bd0006708124080a9d9000258804e08000d3116f048002080015103a3b8801e1000053841fac8004029eec001e09e4d8020c08002659f43d080d8081ac0f0010c081e604027c00b80e511c00180ac610500000c801e0804bad00742880fe0a63f400780808e1f00396481600806b5f002f34804e08011c50a31d0800808009490f2440801208012b90380bc80400832f590000cc80321df07801a20800dcd018114802a0800239269fa080f808015cd2de0b080303d765001ce080092b05918c8210228d84007208002ef0fb5d0804c0f1308002aa0701c003c080020b080097700819d002a080052f10d988800c080006b4df8208030959100009c080acd90004c8827208033c029e02ab2800260800e1d1f057480120800419739768801c0800167030900806e080854b01465c802e1fc6680036,
  0x8a978000e083c2ff0000c48046080040f0f73e08074080098f002b58806a0b466c005601bd28002825168800900801af300c34880905eb588033016f93801202d2838003e0802d890041cc803008068170104fc809c1f9a9c004c0945c37000024807e08001a5051ea08018454b30024c5059c801e00801bd10940c8809625698c00080fe54c001c29fc64002c080042d07f0dc801e091db0002485b1180078080d3690007288042080327700287c80361045a800280808d41000648805c081742f0000a0805a026da40012080103f0033088004080259d00b1c0800608006a347e59c800c080ab4d00038480260816b0d0000b08082c28704004a028dd8008408007eb003050831c057198012608007b5a6a7e4800e08001a5044950800c08008cb0020a880d00800bc303070880d2080002508000e510e06d013a08224000583635d000023b3ad4000c,
  0x806d2b001de080160858513000204805a021000001a082e78300008c8090a5541c00100454d40036056fa000a40bd7a802861afb1400c808004b10246c480220800c83057e88804808000c70f3048c012719ebc005408097a5001a34804408025b110ee24803c2028bc000408fc775000024801202d090003c19b9480080080077304e95880540800f29002c908042db3bfc010e0801afb00163080360805ba300271c81e608000ef09819883068c65c40028107a9c001807e15c00020831bfd0001188004080017508136080547df568002446bc3000a8d811a0001ea72b0c001243ecc000840816147000be880b00800943128548805a080059300ebfc800a08033ad01af708060089d67b000030806e080474b00361c82b8080557900f3ac80220b4fc0001e0808a7700b7b4808a17aff000321de77400a20fca18003608267770002cc800a,
  0xb20dd0001e01a214001a08152a50000e0802a0816c030002bc80521e8028000c0801567093570802c08003d700a4a880100803dbb021828803c08000c5037620814008005570153a0807e0810b7d0023b481b62c6d88000a739e3c00c0080009708004cf017f3500546d94c4003808007090f745480720800617048728809c080027700c49083de08107d100251c802a080052735ed6080581ae230000c088f3050000a88060080ae9d000b88801e080028d00ce64800e01ff00005a336b14006a0803b9f002808802a080009d080037703fe1d00840d227c003e0801cb70012e08058080cd57002430802a081178b0002dc80240800883a85afc803009911401382cc964020c3f285400460801069025f20801e9b942400a40e8994000a0803bcb012ee8800c080016f08001bb05b1d1006e09dce9d000014800a2fa6c0000c0842f6b00004880200ee498007e027344035a02387801f608225ad00012c80b6,
  0x80071f6ca2e8807e08027530068ec82b008b38f1000054827204f558002e080003bca191c82060801327016c0080dc0800115019f08802a080205f00ee5c8080340444000c438d34006601a710008e080db31007194801e0807b8b004578801e34b3e4000e080b5990031a08036080011582053480640fb2ec001a0a5acbd0000088016049fd40012028638001a0802b4f01c9f4802808002ef0a230c802c08003df20fc1480220893880062024f0400c02bd9cc006c088cac03ca1a6c8803aa0801697002f7480405af78c00320800305005c20800601b964001608001610124f880540480c000440800ce5005468800c081c06f000620803c080035902f7c8806408336a7000420805a0303fc00060800ac1372120811a037944002a08002230bbf6880b00802ecd04ab78801202b0e4003608010f1002b7880e41460e0008a0fb5b4002a15a0b80034,
  0x862e09000098802268f15400b40800d131c75448080633134007808002510e20cc80720802e9701239880600800611003ae8801c08001b1080042d0185710038428a40003008003d70c26e0807802b8b0001218d54400120800e7d0042f881aa48a92400100800065080078b035035011a080a89700d3808002087266500003480b2d366f8002008226df0004a88030a8b648003c55b200007e2eafbc002e04498801800800c9d0a4bf882dc0801837006f908134080763d001ca88196613404001833fef4004a080b7ef003608802e0800ffb002bbc80847ab5fc004e08045bb000408802a08000c56f79bc800e0dd7b8001e08008e11e44bc80400802b3d003e0480029e9a58000c0848ba100007080f0083d500058106440000e080d715000a54804208002f51149a0801e74db3c0022362520000808089c30009708024080122b000c9880243e7a00000603ce740126,
  0x80006b0800071862c7100040803eef000c48800e57da0c00720e68a8009c08036f70022d0804693045c00a2080003505550080440298480016083f79700003c803c08030ef0464c4806608061570004988048080038fb4f6d880124999bc002a0800241c3fc008006080253100648c800201ea700042080018d18f4dc8006080015105f0e0801e08018d901d08c80060809f610050c8803a0413f4005a08000470e2ad080380803491015980800a10e2640056080042700ba408016cc561c003e080074b011cc8810e1b6af40184520014007eb097d804ca02023c0018bf2324005a30bf80001008179ed0002a080506274c0010008000430800049036241019208007090c60e4804e08183cd000f00800e0e71c4000a10ef300038082c40500046080340402d8001e92682c0032576d2800280811c3f000198804e08001c106de84801408012b30190b480340806b75017cf4801a,
  0x80881b0003208022b8cc2c001a0800337400268801e08022f700107c80043b3bbc00443ae1f4008208076b7001008800c045cc000380801445002cb080340800515007638801e0399b4008a22dd780032080092311dadc8028080010708001a5027f25003e54e7e8001c080052f3bf9708834083355700007880180205380024039d5000140805c75000b18805a0d0ffc00900581b40018080008904a95480160811a1d004308802a04a1e4001414443c005a047758001e080082100211c800ca16b9c0042080f8c9001c70801c06bbf8005608038650005548024267ab4004e16fc480054080004708001bb06250100067c76a4001e08026f5068a98800c0800d3f01f220801c080141b06dde8808c08025430037708022026e14000c0be89c002c13cabc000a080655f00190880aa02531c00608dd3dc00063d6238029e08001e708898c860e,
  0x8b0420004647393400323d7b10000a05193c00660802ee70163b0801e03606c01c80805527000324811a0808bff002fd08090083e50700009086001c51b0002c0800653085b288018639028002a23d41c0030b3d8bc000c0814c23000c94801c02210400200800cb57abcdc802808007eb2dd05c80b4080025f006dec80aa059b7800481ffa7800160802ce3025adc8038081dad70000dc801204f3d80054478ee0000a443dcc0038520de4001e0800727c3ff2080540932db7000038801c128f40001403a1d8003642f73c001c0800c4108f52c80aa4a2520002a113534001c080358103180c80082466340004081e22f00045c8018080198106b12482de0c61f00246080306700235481501f113401b00803ec3004544816e4ed688000a080780700138c8014096b6af00002c80340801d7d0042cc802acf72f00008,
  0xda1750006008006cd01ec30801e0804e1703d2fc807808001cd080022d02178d002c08068030004f48010080be790015548012238608000c08001a508001b7022291000ea9ecc400940800cf725beac833e01c3100052063534000e0859b5d0000d08060080038f0371f0801c1040b80032083105d000464804c0c65dc003e0bf72000160803901009a1480200801d7b00572c80040805e2700ba3c80a20800d3d026a48802c08004090044b0804203154c000420915402a67229e802d205153c002208000491a7f908014080083f018508805a080013308002230164fd000a3b56e000421f389c002c08026dd01e4cc846008009fd0072cc80560837b8004208006470071fc80163024a800263e5774001804eac4007e08015910b6f308016079fec00445056f4001204002800360816ed700029c803a08033cb000ac88014a60450001ecf68a4000408069470003248056,
  0x800851500ba48116080044f61dec08022080025f02d9fc80841a78340038082993b000104801e0801ad500b6a8800408135b30000c0801e75f12c003c0809b8d000b34800e080036d17a650801e0e5f64002a08085d5001d60804e030dac000a080c03100117080ba080154100216c84a4080144d01fa948002080069d00397080300802fd109b4d0800c13ce8800220800b99008a54802008028610020e4801608100f10004988134084678900046081bcc39e08004008003d7005ec880b68acadc00b2c0c6a800140800e1d0030d08034080a529007788801e01f734006c46ca040042080002b080003d0e4811003808038e1000500802a0352c4012c3c9f44002453dee40016086e20003e1a2abc006a08000670c6630808c08005e704a0a8800a1c0dac0006099623d0000188042088eaa700012c8012081c53b0018908014080a0bd0018f8859a08010730533848010080040906d0bc800c3259740036,
  0x158a3800340837f00066080422f006624800e4e1fb8005e08004090aa31c817a0800df303adb88054080060d056df080440807bef0012f8809c2f3270003c08001cf00cb788006080bd6b006f5c80dc0800955002e74811608048010260f88354091425f000020806456a858000e08020ff001afc8016080282100861081582d69e00028080004f08002a5039c31005603f41c007008001191356fc802a0801a170072908054083190f000828807e080486d022404803008008dd08213480022faa8800580801b5901fe4880140211f001fc08009711443a880020abba402f80805f6301f7f480920803a27035e4080040800b890668e8801e08bc44007ed3a58000d402b59800160800c0b2a3cb4825e08035ef00e19080cc3fe6280038891238002407d4200006460064005808000892e40ac803266a780000608081c70011a480782246fc000608001af069a78803c0ff500000a,
  0xb01e400120801aff0231d88056038534007602bd7000440801ef7000b1880128a8b9c0028081a1310003cc80381a90a40126080094d0170a88064080076d04c53080240800e2f0e53c880c6080085903228c80564de73004ba0804b5901ee94819208043a5000bb880262039a4000c0857c890002bc800c2154dc0012082171b000fc8801808003a9016ee8801e08019a9007f3480044b618c002408001eb01ce84805a08016af0954a880261000011483914800c16d56c004002274c020c05ceac00120238480040080013308001cf07cc9900303b554800983697b8000a080c6970002dc803250882000a00cff6001200803275005ee0842202fbac013609aa1000662cddd4005c08001bb0800509012f0500301ec244007e0401b0000c044f48000422b8d000240a999800140800737320c8080180800edb0080b080401a2dd0005c,
  0x8005cb106218809c05aa200042149934013a0802335003308806a676c2c06ea08013ed00d980800c31cf08002408002230193e0800e0800d0f0953ec80420808fd500608080240801849000b98808a08610750000a48052080266f003d80801408002a50107a88078022d6800400802d9d076518801e0800bcf00384c801408068d70005e480100848ac00140815391000704803c020aac004c0802b690035348078080008b0ed8648072021798001208009590dca948002080220301b1d08126586c4c00220800f4f096360802a0801db700bf1c8054080341303edcc80c0049494009802758c0042082fac7000070818a082836300036c81740898a4042808028d9004a8c80547d1df400965d8fb00052080041b008c4c801808000d3071c1c80020804d2901dc188054bbd21000402b17f0001e0803037027e0480141717fc009a0801f7b014d188002081c28300025c808a749120003a,
  0x80343700bce480284d3bec003608097370025988054082f6830002408048080470f0026d080560801d3908a304800a3192f0001833f6c0006008000130800097224701003e1b48d400d808013450dfbdc808e03cf78001e9b391c000c08012cd053b8c8002096c8e5000020801874ecf0002408009c7985e5880400800419123df880360806a69002964800209f947d000008801c08000c508000c74a1241004208182210000fc80360897cab000090805a080de4d00069c811008015650056e487c00800b2303288c800608647db000030802c0800a8b0e9a388090085f1bf00014880640801e2f00a35080120814ea3000ce4800254db38001c080181d008250804e0810127002004804201e15000421a38bc0008087614006a128d48001408000c5090760800a0802a55001c44802c08000b30800151041c9d000c0800a391b4b94801e0800551022420802a068744011a080029308c2288004069810001463d10800040286200024,
  0x804613031214801e936ff80004323c7000860801bf7000d3c80060582e80054080094300259080467ce83400241db1ac0068ad629400120e5e98004e026aec01d8086ab550001a4805008007c3379aec82d40956f400b41a14ec0026087222f0000e080280812aaf002e50827c0a0e480290089fd9d0000988004080010d0c02d0801a15dd9c0024078f14002a080006b027620802a01ff0c001208002f50096588046c2c1fc002a08000b308003fb023fb9003806fdd800160962e9b00000c804e082f2310004b0802a080385300690c8032085512d000068806a08005d50ab6fc8042080c2e30054c0806c01cd28001208006d906c714806608017a500be68808c0801a230032e080f608021f108d6a4802840892401b20802c57051c4080a80800f4716fd5085ca0800c070021c481e6027530000c080222b0343288034080d973000bd0803008061870004b08036ce4f240050,
  0x8072e300b990806008004eb0f7c308052080033d04c46480367279e0000e217ae40006b3c1280072081cb19001994807e176278000a5706b40042023280019e08000bf02ea4c80080aee8c0060034214005e02fb0800260ecfcc02b0080e32300284481b27e372802e60800833a443fc806808057130010c48004080025f2ac5dc802006e82400c691b4d80066341a94001008035b70392c480360da2e00024080393d049098800c0800665002e80801a080006108001010a30b5005201c728002c08065e300157080f0303cb0004003a650014608a90bd00001c801808000c108000fb168395005a0c3980003c2e8428011e26559c010e0802c3906add080ba17ea1c002a08013453eba58804e0a73dc005a0e7b58018608000b508001610886bd0354ac683c0056330b180006085eb8300003480040803ea10345b4803608009230043388002,
  0x80384b03323081f208010690581d4802841b7dc004e036600002008004251a2940800a0fe9c400120800151197e6880180828e1900010880420801d5d0007bc8012081557d0001b080020d02dc0004081097f00015c8032027f40041a02683c0378093844003423d72c00240801cc90faa64800e04c0d0000408016cf01c7888054080046902682080320245b400100806e9300eeec800c56f07c00260802cad096ad880541acff0002e21296400e01c78e40030080085115b7c4801c0805ba3001cec803c0800293477a8c807e08077b90121688092080136d00346c809a7fc11000500ed9d0000a21072c00300802e7f0096cc800c6560c40012144fc00024197a7800f00834f730002b8803608000c701376481c23cac68029a0800239036cb482fa080004f08002c507170100200801d8903fdc0806602794c0024080321d00d264806c1889140072,
  0x2964f000082c5c4000300800fa323b8e0802208004cd015b34805c084fec00ae35d958002a080074b004a74809a0800c2f00138081bc051d6802180801e17002c08802408b247d00005080900805f63008d50805405783800040800101038ac0801408007270043e88078057e9800640280e00024089e8d30000a88186080046901c65c801407757c003408023330cd2e48048110d6c0038078d4c00520a02a8031a0802db3000854800401bdec000208517d30002a8801c0800df300966080020b011c0018080201b0df9c4803604f0c00040300540003802191000162e296c000c8f8f4404ac08004cd193024810811285c01b00800dfd03e36c804c080187d00adac803c0804ec100099c80120800c95034410800205a35c002a0805135010318804608017f5043bb4800c05a75c003c02f124001897e5c400480fed6c0086,
  0x1afb400100808e51000edc8042080116300a2788038158c1800d21f32f40180082e2190000948028684c6c01140822d770000b4827e0801039001580800a0800a311e540c835408056b1019bcc8018080f3670008c480080808e750057f4801c085fc9f00012c8002a17da8002ad9f4bc000a0800d79011520800808042f100553080e808000290b3700807239650400500846a0b0001fc809c0803daf059c3c802808009ad02c9dc8258080002f146dfc80420a7940003e1aa2bc002a0802c090367d0801c080076101387880247081b000200810b95000af0801c08006650449e884dc3cae4000060800a930804f480160800281094f988002080090504c094800c08010c1019d3c8076080e545000c00800c080025102d3a88114d2294000f20804273002f84802e08000f135f880802009d940003a080de3d007ca4806e08f73db000010815640d6d400460a5ca8000c08005d100b520806008067810007208108,
  0x80037700a6088006080109104b4bc801413d66c00a8089ad6f00004480660246c801c0083365b0000d882907c78a80010080281b002b6880740801517001f908004082eec1000558805a08000e908002a5028705004408023ad002c84803c0800d1f2be1dc80848694ec00640800f0d01397480ec0800f0701589c802a080815f000e4883400804eb5008328804408006830056308048080033b393700800408007d301a2f880841a71b0000c69a3f800240800ae7020af08032080159b0011ec802408469f90000f480281ee8ec001a03caa000640804325034f08829402319002fc1492d80058080055701a9b880440841d91000140800a0800dfd01f284802012dffc002408003c700a33c800408002ef01b21c801408052970003a480a80906dc005e0800dd5023568804e34043402b2080405d001458801a0cdccc0010080077301134c800e0e8618003c143080005e0800371a899e4807a080307d026e708012,
  0x80179f2078f4801407ec2c0066139e08000408004c177df60804208bbbfb00003c8012042828004a0800449003d24816e1f0fa8000401ea80000c08017d5001818809c0800623012570802093abd000e802c3a0001e080025100cd5c80b00800ddb00215c802a0801a4d0155b080ac086751700013880f00536580006035a8402f608023d5001c0080fa08001331617848038080a4ef00059c81781976ac005c0800397006034801c0801d210159b480860801d3909e41080240c159800041c8a2000389245f0003408227650010f882001d343800fa02508c00da08033470389208024080003b05dc68802e0811bc30008c480080800851004724802e2f1510001a3eab7400768ed610006e08007450083d4819608031ed011088811008000ad080010f171b790064080151f07bfc0822e080b1bf003bdc80a20803581010fe0800201be3c002802b37400260800dff001180801c,
  0x2cec7400145271d4000c02cd1c001c08003c786ca84801458b24401562fae680034080013702c58080020f17e4005a080c487000418802220c7fc01ce5f719801ec0800e21038af080120800d2d049aac82e807a8d403aa22fbe80034080095535ce20802625c84c0058080328d00d764800e7668b8003c0800c7300133080300800c2f01b0708030080223908d310801808004ff2e6460802e0817ff90000b480083208c4004c3c8c94001808003fd020cac803608000f1011dc0801407ee98000606991c00e2566778008a216b94005c5363540078353abc006a70fb48012605f78400082973ac004608000ef07953080980818095001660804c080a91b0021488200080c76300173882fa975ca40216081acb70008a88028081599500127880c001a748010808024d9001c08801a0204f40004081001b000c248018,
  0x90923800340801139001590808001efb0000a048f9c002c080146b2e9f7c806613f888023a096404007810012c028e0233d8008e080078b1a787c80260800757002290802a080425302b19c80d60800fa30409508014080014b08001c100ff89004c70fcb00066084248d0004a48132080e4a9003ba0808608010030129dc801208a8c6d000050800a02c13c001e080001708000430ca9e1411a0809413005394801e0802abb06c510809671d1d40026025558001c0800493079800803c08246a10000a8800e51a114002e0806fbb003e1080b608005fb0089e48054084aa4d0000ec813e039880004c0476e8001a5ad10c00a6079068008c0800511003d90823e04e3e4001a08012d1001ea0802a47b1e400f008017cb00551c809c0cd7fc00fc0803afd00283c804e028360002e0da70c00240278940002166678002819f458000622931400b4,
  0x800c91002ef4811208000b33f5ec8808a3fe39400da058070019048bd90040808009eb42fa808050038a200010080155f001bc0806608016550041dc8044291874001e0be790014eabbdcc00ce0966280066080023300ae74802a0800eb701d8b8806c18b00000160801931019f4480320244d000580800fbb28f8c0804a0804997000464803001bbe4003c0a859c00120853eeb000050800a08003b303bd6c803608032c905397080140aa228001c326190053a080a6250025bc8192080276b00076881144367d0005a08065e30004a4803e024c2000280802cb7008250800e02755c00363c5158001e0813b89001ce48066081d5eb000280803680a344004c230b2c00269323b000247ead08001e081f69d000d7c8018019f0c00467724700002080271906802480580800a99003b3481440807e9b000894807a0800065183ec08054,
  0x83edef000474802a0800d2d797d7880a21216ec03da9beab0001c0b7468000612a91400cc080006706fdbc801e080a4c5000c48800c0800f5b533d60804a08007b5094e4c803c1ac6e4000608005ad0a7738803a0800175016fec80066639a80026080015116def4803c4d14b40010049adc003c01ba14005608007130703c0804c080d4f9003318807a088620300013480c45dd9a4004808021e505e16480c808044a500e2548022194868010e20ad5c01a04bd9940436080025900c60081a6080050307ced48004080577700087c80260800a9f009760804209a49c000408325810000548002080296f006c508018080024101d020801e0800eb90044248018150cf4007e0d1d880004080016f00d5f08050080091d0de1f080640622980030376608003009ce880006080eab3000e348012086f0a70000d8801a080191b0049dc801608007b50135d88030080a9c1000378803e,
  0x380534003c080401b00e7c480665e973800220804a8f03ff9c8066080013307c12880449622900028af6560004808016d316977081161361fc005a414c50002a06aedc002a080e97b0003f88142101d9c03de07d4180012083f62b000114801a08007d300f8f0807c08006fd6684488020b641180114ab30b00082080a0db0005dc80321a5ec8001c08571000780800c730bca0081bc02158800028a4a74003608bfbe10000388070080098f028668802c080038f14542080607865e000300d6fc0005a080254f10de6c800602e700001e08008a502144c80dc0800049080016109de0d009c0805ffb00639c80023b1650006608012cd002554805a3bdf100198080a40f00146081b0083b42b000040815a0282e400440626540046074aa8003e025684009075404c004029c9340014082941f0000d4802209df50008a,
  0x80bb4f0002dc801201ce0000500800c77089fe080161b9b64002408000a7060b94803602a780003c08018ad048258803808001010881a880123d6bec00840647bc005808006472b75bc80980f0e24005208b237b000018819ad8c26c000608002e7610a18808408b40490000a0818608991bb000064817a08004e10045e0819c080c047000528813458000027659f4c060080065b01d6c0800601b90400040802b33005664801e080426100189080063cc51c000c08003e50594cc802608013430101808046080008b04446c80020fec3000300801fb5000d70801c08070a5001968800c25ddc0008c041578001608014b10f7c8c803e0800397080048100808100c608006a10e0a5c83f408001d31772dc8074080282108f624801c08001b747162480060800935200460807406a6580016080543500adf4807a1fd668005e692ebc03cea943800016069e0400120802ccb002d3080209b28b00012,
  0x805b9700c9cc80260b5c4000161663a40072324db00030064650000669393c0014082035700023c8024080169308f2cc803a080a5d90022e081a06a35a002ee08033fd003794804c1b192c00c80800f3142781c808208037d5000d08809206589c000a1906e0009008018370849c0802408000adac0788803e437b7c003a3dd71800a8080010108001d302467900b00801e4f001b6880cc0807c6900afc0802e08020ab008c048012080e0b70005408060194b8000022e0784003415d914003c080006d31a88c803808155830000c480c0681dfc00e80807f7900234c812e6c9b80024c036878030a080222b006d74800830805c000c080d5b900484480827089d8000894c688000a08ccf400b64aad5800400800c61002fe880922142c400300ff87400b80802065034704801208000290800083067981000c34f2a8007a1c9d5c0028,
  0x802807062bbc804231ca5800180800f670d2798800636e874002008034d300fcbc808201cbd8000e08007eb047f0c801e0bb870002e0801c8d026b7480a40800a750c142c80060800293016d00800a0800107085d048002080210d000f98803c5c64b0003009143ad00005080c63d8b5c01140804ce101c4748012550958001004bb28002c0802ea508974080b2401b2c02120bf018060c43522000221508f4001e0809b630002a080264114640018080149f00115c8058080001d080003b6389ad002408007cf5da31480420800b15009108801e08a1a2f00008480080625040016080127916d3d0801e080123100255c801a0801867083a40801608013c3007f2c801e082d5d50005e88038a9d768004608084af00f90c8036081210006e08232010003ec80340800c91038a0c800604a6a0006808001af009b90804c07e5b8001201f074006835f40400e402317c02f8,
  0x80866300fe78802e08007e100636c8012080a553004f088048080013d8be858803601c2fc003608002dd0800683007981000808000fbd0f4308016080e84f003ec4803808001b1012e9c80181122ec0028080106903d7c4805c0800ac1002b0480460800097170fd0808601d3cc000c860d94003008100f10002fc800c0c335c008e54835800da05fb5401f8080132d004a8c8204a530d401bc08c57c022e080681100759880b20821f40002dc49f0002a020fcc002e10d4c00012080116f0094ec80480cd71c00022356d800280802a1d0239e8801211dce4001e08011a53f4c38808624869c0004082952100011480020806bbd001040800c7f788800700438a80012767a0c004e08009a9003138800c14f8b00012040e0c00480a8e7c0024080cac9007fec81c815e91c02fc080510b005a04843cd3f5e4008a080025945b460802a,
  0x800d0f02e59480ae0801f49001a208072080366102228c8028080187f006abc80320538e800a2080052f01dfd4800a0814ebb000d508030055890000203a1e4003a053da8008a0800a6f00bd24800c08000c704b5ac80fc081b54d00020481a008117df00184c81fc08000a31ef0fc81ec080a4b90008ac80c08a78540062aeea20000a08006fd080094f00210d0026080118d210dc0805e46bf0c006c1095b4003e0800b5d0029f0804c081673f0004c882c62f51a4010808022870008e48024081b6eb0018a4802e088c1a7000138802408002a50129308012080037100d44c8020080099b00431c806c0800cc7015bec8010080d603001f74809c8ba0c4006c0803a7905088c802c080eef100115c801e080958f0002b0801c8a9cd8005a08037a30016bc800e026d98002e02187c0062080169700176881da08149a700020c8528a04edc010608032290028f8821607871400de080cf4d000ff0800202474c0042,
  0x8003730800529007005001804cea400960828c4b0003d0802a08067790002e48064080189b001f2c80448e6cfc01fe48025000dc08002090ec208808c080003b08001f706dde100ae080ee81000bd4800cd95d9c006002132c003408003ad0071f480141000017c51e848016089df63000030805608098c9010a54800ab4d890001e1d71bc005a105540000e43f40c0006039878001e058e4400163ab990008a080012503582c805a4348380096080025900fbf4804e080019900d4a0801e1ec384019a10dd5000a201aa04025007de8c00424e96a800c80800709c4e6f8837207b994000a0800db70747c0806601b8f4000201d1d0002408001a3914498804608008db009f248054825174001e080232f008ad8808a606fcc00300800b65003d2c80120801f0d000ea080060800be10018b4806e080072700cba8800620777c00f408021c700f6248104,
  0x800f0b126a5c8342091bc1500001883800823a470000888028087df80024640410000c0301f8005c080050b003a00802e1283c400189ce28c0008080092302194c801e020ca800783bf348003a0495fc003208566690000a080b209732c003e0807a05001b80804864f8d0000a089e70100002480260800c5b0106d082bc359b9800081093880090080018d08001b10d9dd90102080025100727480400800e35005394809c080148d06a4dc803018945c008608004bd0fa4c08046080125f14e7c4832a08000650997e080e62bcfe40070084b04000e080715f0005a880240800943010330805e0800e9b0ee08c802a0800959032dc0803e080010d6102648058080f79100218480080e01bc009a0d569000442d76e800523d2294015608007bb005da882d04d03580056081934003c43cf9c006c080001d82a344805208000d303cd98807208284870006e48014,
  0x5fc75003481637e0055c08002ddc9c108809608035a1001b3c800e08078790010a080060800977009d24800a073bc000267457e4004e6d0178000a01f3ec002a19e0f000b4535218001a0a354400044a9a24001208010250047b8806e0800e57006ff480160800167dc842080300d23c0002c080158f0031b880542ce4c0005a028aa400b40a357c01540800e7d03b9dc803c080161b043cbc8104080022300974c83060bc8f0018608003a10bbf7c80c605c738000443167000240801ad70016f880202224e8013c08014b703bdf080240800c31002298801a01a84c0064088ba770000b48086080085d025d808018dd5030002e08000c10546e48114080048103a4948072181b78001203216c0026080100f00101880163eadd400320757b8004606201c001208012370028c8808c0804ad5029ae08070080009d02b740802a,
  0x888a80164080443b0007408004080820700547880240809b1d0012f0801e421d7c001a08039bf000a00808e081aa53001b9c803017b1dc003e0802f7500b4588168080150b03fce8809c02a4000034080006d08005cb045b290002260104003a0801bd709a1a0804e0c7b540018081147100084c802a080008916f2008006100013d0853a4803e0804e1d003148817408506830000b0801e5b71a404c00807aa500210c81ac0b545c005e080a3e10006c0801e11cacc001408001c9a6bb74808803647400060805b49001140801e3d5084001e0806aa30064f88012d5b01c006208002950e84e080280800eef035d90804e0db4bc002007aef4008a01a4e0004c080b6570002b8804e19112400141577d4006c0800a1f626a4c8040080036d02f7fc801830f654007808756eb00005480842d4164006e080183b09d7388030597c0800225e18bc000c07701c009e,
  0x801c8100d8c8805228bcfc0032082569f0000a0801801d59000040800059036f7880500805c2f011db8804208000710285ac80a656c4a8002c08086990090a0827608002650229f48316080efb3001db8806208286870007cc804c24fc540024080838f0022a480380800aab47d9348052080003bd96770806e0e104c0082080064d0050d080780800313009900815c0a4358002008000e506f2a8800a0804d950095ac803007dd8400085a3514000615b998002e08016250bb92c806c14ee24002c02e97c013e6c1e70032a01a39c036a08002ef00fa38802408009f5003c0080200281c0000c080cd5700806880880eab28000e0825e01000e84805a025cb8002808000d301534880600800c2f04e9a8800c080cef5000de0800808001a304c090802808000b302f1c0803c08297b500061880180806a3d005cb8803c080007108000fb184c2100320801025007de48004080028300de54807a08007cf031c40801c,
  0x27252800c008058ab001c4880300800fa1004b58802e185ebc004201fd88006e080a6cd0002bc802a595b5801aa080157d12f91481780800829173b1480b00455240468080f45500118c8004080dc930005c4807808298c30000cc801e1267b0002a0d257c00420bdd080048081443500355880140800a7f0059008006081574f00259c803408beccf00003c800c0d6e9c003e0a72b610000088042081306900283c80040801597000c548038377044017408016e5000fbc800a07ce0000620806f2f00152c8004080115f2c04548068082561900096480160835635000078839008002cf08926882a64649ac0072080327b004cf88090ca8198004a01c5940030034c4c000c08048a10004cc8048080191b0010ac8154080bcd5001b84803cb107a4000e08012370e49108004080006d4bcf188030308928003c080010f012750803e0cc044000a080738d0004808032c7a20c00ba,
  0x80a44d00615c80180e24ac002a0805ae5000bb8802c01a5d0000a4c0764003808008710047a480541cdb8400ea0803db5000bf0806605a44c003c021584000a080092f0eeea880fc0800fa300d9e0800608007131182fc800e0800de53192388016080030502283c802c080083f0e0ddc8034080201b09c48c8032080017f079c48800c0806737000670800c0832f1b00008880240802ee7001db0800a0803599046cbc8084080b58700090c8098080004f080007f3c5b1d005e0804efb00094880200800265560e2881120809d3d00045c82c46489b403ae0805d6d01d16080860cd24c000455ee7c0012080236b0c2f888002080047f0d12348006762fb8001e080259f01441480a0042bdc000e0814629000d00805a024d7c002a100022304b038801e08000b308001851baf9d005e08026f5041100801e19cd040002629bc0004608031c30004ec80120800c910282f080fe08127bb0001fc8076080166f002d7880660cbf4c001a,
  0x802e07001abc80281c6b84006248f710003a1a496c0048080013300bf7c801e0ed5d001560379a400206c26fc003c33a1ec001c0800b1b0217a48020dc9cb4001e08015910096088078471ba80036080f40300010c8114080102b01e31c80120824811000110801637938c007e5151a80072081d20f0000fc800e08000837783e8800c2613d0000c5c63f800341d5a7000860800d8500dc9c805e0800fe904591882d008003d76fc1c8836606e61c015601a0d001a4117a980018080179b002da88024080010d45a3b080723d275c001a08d538001c2093a000020800c3137965480720761f800240800bb704c4908010080136900483080440846c2d0000688024030ec000240800679c01c78801e0548e40018040174001c0806c190031bc801a0808cad000260803c08022ed06234880660815bb9002e54840e08001010b09c0833a,
  0xd16c9402e20803df300079881140800de502ece0800808122270000d0800608001990c2c3c800a0800cfb0120f080560806ceb0006ac800a0812811001dd0800e07b2a4004003486c005c080595d00b03c80a80376dc021403141c00c8ad79f400244998140016080b4e300b1608002080138109f23c807e08001df244fa080ca0801f1b0114e486140803749041d2c8046375fa800b420e7d000388b88c0000601e8d400280838d6b0000b48032050c8000040800b65b38098800e0816bcb0000c4800a025068002008001330c62c88004b81100003808007ed00433080a00801f9d0011d08020080004f080006522d2f1002e0801697000b4c8068080881b001afc80660803217000a48800a0d344c00a808006f739aa6480208b9984008a0c54a000060800a1f0721e480184fae1c001223b400000c237ba8002a0fd51400fa08000b308001e709dfe104d60322540168,
  0x8007375acffc819a10f44800d838cc38003a08004e10d0e84804e089e30f000078800e0801763000acc805834986c001214f4d8002a080038b12c414805608009ef00702880b8098fe8006003ed480024080855d010710800e2c804c0018080b68300275c813208073e5001000802a02155c005a806b780016080725501ac6481fa08089d100249883060802a130058cc82be4d00b0001e5c5ccc00120801675003130801608190bb0000e4802408001eb073adc803002f154002034c204001c080024b006ec480ba080089f0642f080143e8498001c2c8b3000480270c000600801a2d005280803608002690306848096062aa80042094d04009e116a380060080074b002248801c13acd00002817b7c002e0800f290f4830801808001bb11d36080261a8a8c007051aa64003657b6e802dc080107b030ed0816a0807ea700025c8238,
  0x28f3340090267e6c00a00a36440338082503700052480640801d53004404811a164ce8000e08348c700005c802801a46c0032869a080024080c25d0007d080a237685c007890e26c00340800089561e94804a08043f1000c208034bd841800320c3fdc004613210800f80806b59000c98807c1a052000a80800fb508ba10812c080015b08002cf010159006c080f74f000a20807e083cfe900018c80b41102bc001403094c00a8080144d3180ac80f60800239a9bc88811e082143700006c823a08008bf1768c8801a0eb85c00763387a8003e32611c003a03a308005c2a3e60003681eaec0024179c74004e0e4af000060830e4100010c800608006f1012bd880180805e2b0005188024080017502b34080d608011d135184c808a080038f0102008008029d100016081b0dd000a448050023a2c0082078f6000e6080061f0c80fc82a4,
  0x1500c0015802a97000a20393640064080035f08dcfc806608f8c8003e0879ceb00016480247a9c0c001608008150020888080472408002809562800124b851400383984340088080023308c58c8188276a240100103bcc003601f758003e0801f51177644823408008270aae54801022dba40014034064005a08008591424d880cc080007f08000890d34e1002a080008308000fb02a2750022daa79800ae1d468401a6727720004008002bd0073208030080e521004a4080080851a5d000050809417b0f800060807b2b001224801e033840003605357400480800be1130704815e08199930001188124084b8b90000c080de9730d4001408013f902d4dc80420800c5f001bf8804808005d50ee0a8805a18e80c000a3c738000786cc15000c808010a51a7800814217fa3c00300810bf500050480ce08758000540f60f80012,
  0x80358d001338808c0800fef007e4080360806f79000e8c8004080030109017481760803d430033a0801c080094d03f5e8800e0803b390022ac803c4239dc002408001c108001f30a4c55007c0803f790005348050080650b0031ac81e008174a10000a480ae080e3e100044880ea04ac8c001c08065a500cfe4808a0800175080029309f46900ae081191b001cec847c080050b02380c803a0244b0003208031b100064c8004085ddd9000114804e0801b3b017d1880c80841779000118801c0800043037f208048087264d0000f080441f51d8002e29913c00ce080083f841430803a250c5c00660806e75005910806804a5c000760abab5500000c808008006ad0a5b2c800a080085f033cc0802c045d1800240806217001360804608017c905105480a808051d300084c8032082824f000ca080520801feb04419c803e0800a8531634080be035a9c0008080044300e9d4804808029d5036f7c8204071ac400ae0800071062bc081b401fa28005408005cb0a2cf08138,
  0x8046c900f0f08110080440901993081ec080097778c6b8801c080cdd9003900800808b9dad000050806414ee48002008001c900af58843004d388021808083b9002698801c19c5600066080130d111a5c8018034164004208023030a0aa0800808018df19b19080043af4e8000688a88c003608018f5005a90801a080110b002534806405eaf4002c080651100ac54807832a22c00121c40f800040800a8b06e8e0808c0811e800cc08000c1c59e9081900800581c0d4d08014220228000423c220009e078bcc003416dc34000c073a4c001408003711fab0c812008372250002848052080007108000df4f24f90030080193300265880620818f6b000154801c080cdf70028d4808408001d30260348200080011b3e8d3c822c0ade2c0192080756b001158802a3d37ac0062a7fda00016080ae9d006e34800608781510000d880a466eb600030055f00014808006f78159d0800c,
  0x83794f00007481ce07eb08003c080157f053d4080dc080a6d50004388110080217d0009988070707b6800080397b8000c096a20d0000208010080023904fec082d003fde0027022f44000140234c800420819bad0006048058191a3c000e080e1970005f8803475a4a0005a217bfc00c203b81800280800989001788806e080d0bd00016c805e080a759000840809208112e50000ec817e0b5c20019a0830d4300017c8004061c2c0014080022d080028700b7ed01120801c5503e4d88018059ec800502ad05800dc08005d114d0f081d60284a4008201abe001e855bef0000c5536480058080024b06ad88800c080050301a430800c0814fe70017b8800e0800443080067f004c0d000608004ff2770f080100800e7504989080c008002f91f425080380800301080059f009ca1007e0880e400220806fd300756080929f6c04003001b674002a0855c80010080005935de28803c,
  0x8089b9000c1480be080296501305080060802aeb0950c4800e611c38003c0801145005ed080603bd710003a0801807000c8480500548d400700808785005e74806809d75c001c336084023c080cb050022cc801c0812b1100075c8008080b69f0012d4803a081539b00036080145e83580064080042508004eb005d91001404f5c8003c080009703bed0804208000df010634807e0804f49016b7080a00805617000ff08050080067f8fda9080ac6d6f38010a0800611225374800602e778032e027ffc000c04716c00f002079c00fc890e5c0032031bf8003c122030001c8fb1280014080102500dd9080c0044d7001242aa848024c0800b8d006c30803003b9700008080260b0417a0807e080169704e27480420cb02000945252280090088d2800a887d6380008080033d0045b8800c04aba000300800ce50111808024080b6ed003d888072,
  0x801fd3002b488528070cd8002808001b10800283070f0900840800eb101c4a080240802dc70034c8805608023030c5e1c80300808a6d004994802a03a9e8002408001670800191184431004e080179b00a96c800a080008b0a440080660808fc90001a4801e7f7cb800a4080062b67253080100805a67014190807209468db00000c8054019e3c00560802ba5049dd8813208000651a3aec83d62623c8002408024cb0021008002082ad2100008c801c045bf4006e030508007e,
]

theorem S0 : RSFrame.seg 52999812000000 52999812999464 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504414414014151540114411154511504515410014551545145455051550515515055515411555555415555555415545455515554555515515515554514515551555554554455555555555515515555555555555455555554551515515555455555555555555554555555555555555551515515554555555555455555555551545555515555555555555555555555555555555555555555515555555551555555555555555555555554555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999811991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52999812000000 52999813000000 52999812999464 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504414414014151540114411154511504515410014551545145455051550515515055515411555555415555555415545455515554555515515515554514515551555554554455555555555515515555555555555455555554551515515555455555555555555554555555555555555551515515554555555555455555555551545555515555555555555555555555555555555555555555515555555551555555555555555555555554555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999812 * 1000000 ≤ n → n < 52999813 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999812000000 52999811991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999812 <= b) (hhi : b < 52999813) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999812 52999813 RSData.cov b hb hlo hhi
