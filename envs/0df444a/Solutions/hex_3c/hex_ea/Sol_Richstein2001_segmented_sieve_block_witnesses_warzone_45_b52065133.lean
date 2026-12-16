-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065133
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:31:22.978627+00:00
-- url     : https://prove2.me/submissions/d8600eba-2550-42fa-8910-36e42c34aee7

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065133. Every even n in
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
  0x8001510fb9ec8036080008b039dd8805808000c706a1588066049c2c00140801a6b00167c801208002ab019d20800c01ba48000608007e1163db4803468cd9c002a071c40001a0803d190004cc807c0e8e0c001a02cae0002826c9d000d20802a8b00150c801a50ac3806e8147d68000c03dd70003808015c1002620804e080147500859c80ac080251310babc8078080085f013efc80146555f4003c63c914000a02a28800020801813000f94807e728618006a0950ba700000c809e0800935007c188066080ae4f000e54801008001eb00daac8050081a61d0000dc801202fd380004080011b0a1e80c07402fb880004192330006e087946b000044808e0806439001ed880380811fff002f08801c080046953a8108002080050909644c800c4a2cb4002a2ad580003c11c37800360802267064b7480240808293007504800608001b1010a1880360804d8d0012449632,
  0x8025f700124c8012080009502a1c080361121e4006a08000a3156a80821e0dfdfc00c653fd680228136d08044a124a440004b3190c0006080452b00474080360654cc0038080157f02227c80580dc85400360801f99001b188024080557900a080801a07d224000618524000ac3c490800300835a5300007880085e00780010080017b013878800e09986c00040c2dcc001a080062f00d10080ca634fd4014a080061f1b3d98806c080150502f400809605475c0054080025f16c8b4807a0814dcd0000e880240800191017a708004763cf8005008041cb02517880183d782800480803059008548847e0856e810001a482dc0a7424000608002930699a8803208006f141282c804208001b100f7a08006080b1b9001e64802a0e7280003c083091f0002488010084e4010000d880020d8644002209b2e000d20807e2f00320480cc08003d1047ebc80c8,
  0x814c39001d1c806e1e6ae800420800a57026a5c803a0800ddb006e408110080a83b000e60828e0800287025d84824c080be5b0040548016080107900f240802c08019ab162d8880b89037f8002a0816f6f00039c80180807c070015b480d20774f0004808001bb34e540808c080042d00944880822dd5840026080157d0962d88072025354002e4dae8800485fbe780026080022d08006f7009c45002a2882c800042659e0009e080083f0e678c801c08083e90010a4806ca37e8c008c08001191e38448082740418002c081878d0001a0813c08aa95900001880ae0812d0d000b1c802a08039cd063138803c081ef89000c008024080071300f52884c20883b6f00009c81800800c5b003bdc80206bf564010803b00c0006080591700c398800a08009ad002bbc806eaed0e80022081542b0004a48002080022d42b9e08016077cc4003001c6ec003e080295d00816880280800b477c7d1880200575680012,
  0x8000530a7878860c0800a75001a8081bc08004cf4a3c68800608057d30008ec800408031730036548002029050006408087f7003468801452af00003a0800125080037702b74d0026269e40000a0801ab9004bb4803608006792d984080360870ecd00009c80180bfdcc0062086f8db0000a0808e055164000608298c30004f8805401a1f0001a0801efd000dcc801e08013ff0106a080a008011692248208144080029306aed88012080036d00b34c804ec94d8800202b73480004019a70000808000a7016340800610cbf400dc082bdb10000e485600801d39001b7c801802c11c001001b5c4004202adc8001e1685dc001e08000ef080026905d57100260803ad5000a9c800a28da30014657cb5c012a080059f00b2b0803e01d8ac001c08262a90000cc800256db9800ae1d83e4005408489df00037c800603d02800100a1598003205e5a400220803edb0004208006,
  0x827f910002e081980811a5500041083b82c5f80000208008f502a4ac802e0391200008031990008e080078b01827c8030572afc005c08003010f305c804e081141f0001c080ca0800025080010f07a4cd40b4080100f016044807a08053ef0005b0804c4ef1c8004208190210001bc8012080221b1016d081c8080002f054a8080ce18c1540030080018d0b140c8046080091d0719b88008653128004008001df128bc8808603b134014e0800b290fc240819a23794c00480801d9918d654802836d62c00180806bff0074c480060832d9b0003308018080f2ef00024080144276b80024080545f004090809c08000e90800125166689005408001850633b0822e080d8bf00126480c4020f6400480802f0b041ba481bc37064400aa083c62900017080100817abf0006908020bdedd0000a08024d905f814801408065e3002c6c80280800d2105700c8006082f591000378803c546e40003e380e64003c180164005a,
  0x8013f30088ec8114080235310491c80860c0a4800840801f0d000dd0803a01a01c0026031150002294a8140024032244006e08001a300dd1880160fafa400140800869037bac80121a0630001e080621d0099d4803a080071300228080360802b33002004801a080130d0a112080d606f684001acb090000fc08035ef01b0588034b7bd600084083699500010882540243b0000408008ad0673f8801e0cf834000806489400d0081d07100012c800e0800737009b20803c080753b001c7880dc7edcb002e80800089080016101e06100c23176a401ccbb3584001e0832fed0000d880302a1bd800027be704002a911e30001c0802405000d08803e08023a70104bc802e032640008008002090084408034080109d009a3880e632542400fa03199800fe0813c25001424800a08005f3059d78803c080258d000db080300b6eb0009208020890040848036,
  0x139c6800ce1c4c74008a0801279001f2880401b502800b408004a361428082787fc19000224cc4c4001a080029308004270196e9004608237400e02c3d94014a01f0a8009c0815db700010080c408b9dcb000078804e087f0e70000fc8020ca0e04001c082f9ff0000cc806879358c00160801b3b02d2b880240801de104092080321a1f94008419d0e4001008004190dfadc801a08000610c3b608094080e3c50049f8818e18714400ca860148000c062670003208015bb05ed14806a080048b017ef88018062508000604068c00780a3f5c01e808191690000ec80720207f8018c3ff640019608000b508001cf02105502720800581025df08054523e08001c080135d2867d0803008000b308000d30d4671003608006530c900c800808e63c00302880d40016082a6d10004c880d4034640013e0ee724001c080004f0800455069dd5006c080722f00609c8054,
  0x80232f0d00b080141e108800060800be9004c6c802a7161c800160814d31002874801408225910007f4800a08037f3002f40801a081ca51000a8480361cbfe0006c0801b91001a68802208053950012cc80560800cbb0200f88310081cab7000498835603d1ec026808230530010148012080018d00e3e880321e87bc000c083495d0001ac808836e034003c0800c2502b50c800808d886b00007480160802a89002f58801e08001a50921e4802602df1000880312c00018656c70006e08013430ee7fc8034021714005c080024b10ab24803408001c101ed2c802c080027708003b301068500c00804c570008d480be08003cb057378811c10916001b4080a06100025881c40804919019bd0809c0ed068012c080af2b0094a08162080c9e30001dc8184080180702bdf480302ecbb40032090e3cb00001080a008008bd08217080020826b630002e480160808ad1002be0801a080527300064c800408045ef004e6c80300800d4f05de1c8036,
  0x81eb3900009480a608001cf05ee00804212ef64010e080004904b42080b0080076d231e0080ee081395d000bc481d031882c01567f3b88018608f6d40268077934000e08003e500cc208108292a30004008001c10a2cf080062088540018af2cfc00240fcf240024052aac00ba81ef7000480a7e8000200808041007b40804203b204004e078ce0005a37592c0036080863900ca008070bf47e000963d33a4009206c2f000048cbe4800d8237378004e10001df007d4c806608000650800095045511006e08042dd00c38c80fad421a003b0d01a8002e0080169300384081c2080034744d7d4800e080b4c70006a0802808008ef017850801804ad60000c08004270039a88044080be27000b00801e04c2f40024081544f00081480060807217013f10801e08061b500035c803c0800241096ab4805e47af000074383fd80034,
  0x8a1c0b00001c8042102f700072080023900980c8054080492b006c448046071418000208078770003d4803c0800a7f00184c806408021d7013bb48020128134000608006fb0c16e88132080061103f5248108024d64045008006b92938c4803a0800c07210a208012097ca400c8093c37300002c8016080004908000c105a3c10026083594700004480220800043a7dab080b40805093012018806c083358f0000f0801808003a10057c080b408009e3007938802c0800b7b008600800c10d588002208010390048248006028ed8003c0800de5011b2080260802309000b148016077cb8009619fb54006c080c3ad0001ec801a08019db013b708054080017505a23880d60863f400020821fa10005d881a40801253010690814808003fd2c604081340802ccb05309880120801073232b1c802a0800355754ae08004270978004aaf834c0004034d9400a8070b0c002c083596f000124806408320b7000174807e0800e6b3007508002,
  0x8002f91dd37880120800ab50ce3dc80140800a9f49cb1c8006080173300397080181057a0000c080c07d000b18821c0807051001db0841401aa2802c4092611b000020802e0802f8308e05c80242dadf4000608013f3003ed0806c080081507b37880067104840006080006102b9808014080032b08003e5015339001214a19c00280826a230003e4800208005fb2cede0807093d20000300800e5d0ced6080980b731000840800833017d8880400823833000a08805008001e74c82a8800408005d500cfc08048054a5000262e3454002e080275500a3f880420800ffd056c94803c0801f51000f9c807e080457f003570806c08004fd383a1880aa08000b3080026b07378d00e80ee41c0012519030002c080386f000b0880100813685003f7880d20801849006114800c080004f08000a30499bd03900840f6100009c806c0800a390ba23480b4c7680c0050233f8400fcb6e684001008060bf006c6c807e08002dd03ebc8808a04cdf40020,
  0x8010250015c8810e045064000a08002230800335015259001401ee200160080034706b760808c08010f13087e882940823f1d0000a0800479ad1800263b89b4007814911c03641320cc00540806d930128dc800e0800bfb00139080240800851017708802828b52800360854c790002f4800e0899f0002801d520001e081ca1500078c80440f9394008a11f318009a865c44000831ff240072081039f00016080bec821c400600800223011904848808005ab01f144806c3a26ac000a081982b00040880a2080007f0b3934800843855c004808017b3000e24800402477400300551dc007e08001010872a0824008027b30011a0812008000bf0c85e0801a3cc304005406d07c00660626c800101a7a98000c080033d0636c08020080006d08000891a4401004008014b102e380800e02987c016e08008ad0532a88046080705700231c800e08011ab43b320801c,
  0x84d35300029882c40800ed10515e08016377a3c00ce089e69f0000e880180800c41005b58802a0810b5f001f3c8040080725500024c80182dd25400060739c80024084825d0001b080f8369e60027c2b38c800de59de540378080148d0209b4802e0c9d20003202110c0022046db8000c080057722ae20803008002f9196500802a08042cb0027248054080344502208c8006080137b282468802a3529d4004801f23c00140576ec0058081707b0002f4800c187b5400060805bf30171d880f008008ef0148988066080af990087fc80d22a1578002a0802b5500069c8026276478005804f308005408004e1874a708006080010f1fec6c806e0893a73000118803408006a11bf780803e08049e5000bbc80183534ec000450093400b408003a100b034807e0800581017bf88006084be2f00036c80321cd1c80088746f580066373404006e083754d0007408024,
  0x800bdd1c3878803c080332f0005d0802402d34800660804f0902db648020080033d022fb4806041c51c023208079af00370883780802e1f07eb58824e0806a2b00080c801c0801e3d00933c800208008210322d0804808000c708003050232410012042cd40070081ce010006b4805a08090af004ea88006080172309e844805002887c001008002390e454c802608013eb0adbd0816601b33c000e083be2b0001d88042081640f0012d4800cc6e1f4004608032b7023ee080140801c990009f880d0bccf2800780a2cd800680800ceb0254d8805a0800acf00b3e4803a51cbd0003c1478b8008c2e68e00118080065b02aa50802010247001780e2a40002a080064700e514803808111ad002dc4802402ce24020e08015f7001158803208040b100060481cc0df0d400360916bfd000030809008000e3080023905c73100381473200010100005303a980800ec4d774002408026400960803bb9005f508084,
  0x805e9f00c41c822c0258fc0210068634001a027220001008a082b0000c080a4080023906e798801e08001850ad21c806a1ddf78007408023ef00190080de08e38b500001c804c1c3f5c009008bfa7900002482a8084d9e100039480166d22d0000608002f903a8548002508a00002a6e3fb4006a0801ea11222f8800e0800e8f00ca3c806c08001196d3a9c802e080058f12ed1880143b7760002408006b925b99880228021c40074a1e13c0240080032b080038b02240d010203ad38033622b85c0084080033b00b56c800c080149f0010ac807e080028300e4208046312324002a0825345000600801e0802e5b0005f4805a0801b230325b0800809f100009a0800599011cdc8012082857f000138804e08002770302dc805a0800959471cd880720321240008080059500482c801657697800960784bc00a464c87c006a33e130002c514228007c06c720000c,
  0x80179b0142e4800a7bcd20000c08006c5181a5880420a9c1400ce0803a1f00849882a40203a000e469f288014a0ce90400f00f2b14005c0baa7c000a0800259385e788002080072705a0d480101ec93c002c0801bbf001ccc800c032324001008094e70002948048d812cc001a08003c70b09e0801604dae40032080b951003d9081423275640140080031d00b7948048ad9c44001c0214740024080062b0800a210024e500fe080d235000700824c0801ca300336881b00b0738001008001f701ab3880560ad53c0166d718700062030aac00120803029026fa8800a3aed2c00240801d090016d480260800139c14a20802e31d0ac003e977b8801380811299000d58802e080222108da4480482d40ec000e054550001c1e8b0800060802f05077d8480de6c10b00138080020bbab1608014874e88000a081985900123c80ec,
  0x800bb75fff6080660917ceb00001c8028080884300a6ec80240801a7d00d944800c08002d7080063d00735d001e12d93800120567fc0012080013d080016f083161000680775c00b45ad7c4004e0800871b0df90805c05dcf8002e11196c0002c899d8001c080052901770080fe08002571b9dac801205f0200034121338000602e28400200824f5500007c805831c3740050799d84001c9d968c0480080003508000f11b9055002c091bfdf00002c803a0802f09000e5880242167b0001e24015c0006d8a908001408053230012a0810009c360024808004bd3003d081781e97e000c0087b3bf000060800c993ac8000e0800a750145048036082728d000080801e0804dfb00098c801e02232800420839a6f000074803c1cfa5400040800373080040900ed5500020805eaf00ad00801c080d58b00580880801b7c1800a808027e300e1888228080e2ab0001b882260801e071528a48014,
  0x24a4480060080036d060d7880600a8118007608000e3ce49cc805007226c00280804faf003a14803e080155f0049608082034a64000e0822d77000a4080160e4714003e1425b8012c08000e500fac080ee08000ad08000bf31ba15000e08019c7001a388072081708700096481b408010f309284481a0155f2c0046080a2a90004b083c08623b0004e080273502a3fc8006080146b004bd88014ac8f20000a080017f02b4dc8036092e20005608007096194d4804c081c1b30000b4800e080006105dd008028080189d0053d0802c83a78800a60a0b70b00000c80540dd73c00186b6a9c003842b3a4000c3fa26400662fee20011e0800bb9017a2480740bae5c007879f15c00dc080824f00101480c808043330004548216a4d9380348082ce87000278800a136ddc0024084f54008c019b1c002e0c0fa800540801ec7116a90809e080027700b7ec805a,
  0x800425022834800c0540c4000c0814651000c4c800623af08009c3213e0000a01ea7400129620e8004e080e4710004ec80300253ec002409585c0036080663b007128801e06699c00147c07ec005e08003fd004db8800c1d8d4000e60bafb1300000481b6080670300069881a410dfc00420169000002808082490009308140081165d0001708060080011510b1d080240832e810000c8801c08a2f1d000030801808005270078c080020801e3d0007f4806a0801e0b0014288030100001d72d818805407f320000c08354890000a8801e26ef8c002408015912fbc148030083df3700060c80420801475001da0803866de1002b602400c0162080467b00dec0802c2e8328000608051d300a144800c08105250001f4804e081e763000a88801e081c69d00043480160800b470198c0813e080452b001d0482ca080021d0cfcf080b0074cf0001608006a3006054808608028750021288030,
  0x800abd002460801208450e300012c802cba001c00100812f79000744808408005d10096e48012045b2800da0c2a64007e62196800a87e44c8001c080006b0d4b2080cc09397800380801d8700d408801e0800a6702d71c80400522cc002c089901700005c81e6080016f01587881445af43003c6081aa67000b44800a0ec19000128ed544001e2df39000240808f8d0003a88024113d60021008000290e4b408020080025103a00080d25b759c003a08045c70037688084080187f0025e0800e11e0dc005408006bb07badc801e0814fe70000e0804c08000c108000e3022849003c0efbb0003208279d700031c8048080006d047e64805a08026530470188252196c6400460852a800440fd870004245f4040016080022308002a501374100780800071059d30818e171694033a26ae40007e9d8a8c00860804e8b03a56880042266b00048080351d002b208026,
  0x80d4c50007e080062dcb6400060800257015d3880120800c95001aac80361d7b8800262f81a4008208004ff0c30788098080269b02259880700800089080013701daa9038002a6e8001c08036bb06846080020801f970743ec80280d16dc00200800709017564807e080022d080031d010cf100160801b470b8a4c801e0800047080006507ed390002099bbc00342a9d440042251fe8003c080543b01cd40802c2863e8001e08083ff001634803a719fe800200c01b800a008005150eb2d88006080103d1a1c24802a0f7fc801d62de5dc0150b448f4014a0800377221ea8848408f790000e08009ef092104802e08007e10028f8804408000b502aa70800c58c31800420377440064068fc400c606a5000002286bbc0108080009d02a08c800a08000c702f5388024105270000c080029505f148800206632c001e0826fb30001e88004029bb0016807dca00180,
  0x800151080023907f9a500320821b4b000118803c080d8f5000fa0801e08005c910dd448028080033504b3fc8030080051712297c803e2a929800160843d7b000084807e0effd0002c21c8a8001c019c80002c21ad9800d0082c093000a9883780cfaf800b60807a7d0006bc80e205c898008c08010e7000f7081c602508c0182c6af400028080048b090d50801a0800a390ecf9c800a080089f007f388044090e35b000020803c0800bdd266048802a4eeeb4014e079128003c7566c0005403c378000887539800581a602800424454dc000615b7d8000c09147000562452e4007e0800dc900c0c88306ced4cc002e08021c1024060804a08005990ab934804271c248004c150810005c0812dcd000388844a08482110001cc800408002b36062348044032bfc0006200818002e0804b0d01efcc800e2b1e9000f008001c10194f08028,
  0x16dc18001c08006832b5ed080c008000490b9a3080e6906d54030a0800cb30190508026080d88f00073c8022034b0000021857ac007e570800000a08044530004ec805408005a7473e2c80423cbf400002140e04002e03df200036080012500ed3c80800801051005b0480643c5fdc001e081952b0000f0800c0801f67001128803808cb78007220833c002e085094d000048802a080014b01e65480b6080007f02c1f88012080ecf30002bc812c08001bb1c53f482760800a7f2ac100802a08006f702ffd4800a84e328002a9fb61c01162ce94803a233a18400166420780030080181d05faa8800c0801ee30039f080140801f0100c8f8801c081bd51000450807e093d5cf00000c80f06d809c000606eaa800060886d4f00003c80300802eb70473f48032117e3800040ec2b0007e2f478c00500f7a9c02760363280010080232700235880f6,
  0x2b0f800c23178ac00dc08056ad02c97c801a0dad98004e3ab37c003a08016c3095bc881bc080028d08fa6081d608180ef00115c803c083272f0001dc804607d970002603c2cc0006340658002a08001c108002770104b5006601bb380016080002b05eaf4803008293a5000114802408019db0152f4800e749368000c0801bd718d9f08012080024b008fb480d00800355011f1c852a08007eb1b8a38805a0800fd900394c804607c39800a808003730043f8804e8ba7240384347ea40024082998f000354803808d406b00001480480c2e07b000004803408001cf00e88c800e0803b2d001ad8800411f7f0002006deb0002e08000e3072204800e0800095096d788082080997d0052d48036607f08002408017bf0025208014209578009678afac003008059170044a4806c08019990af2bc80c60852e470000688060786458005408066b5019de081c208407bf00043483543d589c0066,
  0x80d96f000128800608021730234948024d47c2c003a0b51a0002c080003b05ea68801208026270870dc8030185414000a104d90003c01df5800060754ec00720800fd90258d8801a1b1a24002e083be4500007880980ace98000c0811b2d00067080cc080a457009bd8801e0801b2500155c801e3d6220009a086b6ad0000548056085695300010080460812e69000684802c73bafc001e0801dd705126080240800119014c48801808544f1000058801625659c0044cb873c0012059bf0003c097a2a1000028808e03540c019a05438800a80a5758057a14fd6c00de080110b010a88802c09869e900001080220265bc0050080373f0008bc804ea7d91000120800fe90282c4800a59b968000e080071f00ab648006aa86f0001608122b3000b7c80180d608c002408003f50639848030083ae6100008480f203563800a09bc3280108,
  0xad7e78011e08010870032c4819406f3140004080052f004b24803c7373040014080d2f1002cb4801208053fb00773880120806c35009b24805e08001d308320880f049f998006e073544000c080134300f1b48022158a00043801c350004a080139d000fc4802a08286510000e8806c10e3b000301968b000a00800bf5003ed0805c04484800280800a8b004878807e0c398400060800b6501a820806e0cfbcc003a0804409000b7080960b5f8c0186245598000203e1ec005812ad94002402409c000e326c80007608051a101ab4480f208ddfa1000010802e0800209059b7480680be4a87000004801c080013d372e7c804a08018671570b8802208001b1080052901d07d006e5c9d580018270488002408000950800359044f6100480807eb90005508040034470006c08000d308000e306ef8902d0080010108003a104a8390570087588004208000fb346df480140801529008b9c8012,
  0x80079f01fb10803c027d8800280802f4b0668b880080801b05171b78800a080443b00d41c80541a082c00ba08038c5000618843208030cb005e44810e08009f500355880ae080022d20aad4821208009350029c88220a9d38800321b8ccc00169784f8006c0800d2d01ef60801e080166f000a74800808018fd00187480460804bad01e9d88026da244400460800c2f0d63b080026304fc00960802b27098080800c080590301e268800c0807be9002090800a09fb04000e111320004223e07c0028083a28f000054867808b6e9900003c804408046790094e480100805ed900054c801406ddb40006080161300b180800495b7e8004a0f87d400166b0c88000c486d20003232e874003c28c9b400ac4ede54008608035bf0005e0800608051350023d4801e0804111009478805a08074b100194c80044e7734014a08003475ca5b8801e0803d97033a5c800208193df0005788030,
  0x989ad400180856f2900002c801208000e9035200801e019bf4008e0ed9a800380a9298005408008cb1965b0800a080025153c82c803208000e3022cd881ae05d74404208b175400381942c4039434ab5c00f00803e870004ec8036063af80092081ca40076023cb80006080100f003c9c80120ff1c8000808005650800653003369001e2e7df4000c37676c001c080194506fdec808a096858006e0800c1144fa8c80180226940024080514700047c80283fb21400200c1fac007805d28c00ee6c5568028408006bb034750815ac4baa400322b7cd8005208002390d58048242088390021c0800eb74f89f8804808004a90084f880527ea29c00240800829150c3c80360349b00002085fb7500002c80282b5c6c0008446234004c03eab4001a0400a0007608010a30010d4803008020470408e48002,
  0x822e910000c080144dee080004083700900021080666b70e40018063bc4002a080017f0d50c080a4080611b002d98800461a130000e0bde140016080284905b278801405b580004603cf0c006e080006592ca6881181010b802cc4cf09000fa08013430d113c831e0807a650007e0802a08001855d6eac818004f6a400440a9454000a020bb0001e080552700bd8480620831751000050809008004fd0107f0802808000970372c0800608002bd0a04c48008080230302ac7c807c08089c3005e14801208002412c12588032080108700166c80ae4f0d6800220bb734001a0800049647c30800608001010135c4806c080138703f0448054084fe4f000344816e08000f102931884d4080136d00bfc081080801f971277b0803407cd5800aa080062b23e754801c077bec007e08001eb0e6ac08036080d2fd0017dc80780801efd004b848066084248d000078801e6fbe2c0036080316d019770800e,
  0x80184d02d7b8804608003770e91b4803e08071ef000370800408006fd06cd388090926dd801d637534c028608208cf0001b080ce7baa5c00161a7468001a01ef2c000ac16b60007439fdd800302320e80012080078d00b1bc8048030e8c002a18db10001206c814002e080576d000330805c3a676800160800c07140afc801201b2880020080201d001418804c08003f1010c50802a0800ae501bd8c804e08005db004500806806e270044a080df13002d148046b41b30000e04a28400104e53040020080002b08000b5721d3d00340800a750023f483ce048fb00048080036d0cee008036080090700334c80b20817a8b0019b080120802719005064803008021c1006a14802a08000bf1848188086048cf400460800293006e408038081ccb1001810807c08002650457c88012090f0c000c025ac40014044774003c0839f3d00005c802e0800017080002b52cce10030,
  0x77b0fc001c7c7acc000808044090045048042889ed000e20698ac003201fe28000a892344006c58fe54004808001c10407f48018546e7c0008088df4700004c806a095bb81000018800c2d4920003c082398002a434e2c001e0347b8001a1ef41c00e208018850059a08012853c14002a10001750101288086080161b001bac80100800aed00d434801a0bdf88008208047870006cc80780800089059e5c819a027ce00258bf617004a80800b2d00822080080800d81330770800a107124001819e06c002408009250595748018887f6400260333e8002408017c90073408010082a991000720804a05759c0028081e5b300063c804a098f38004208008235949f4800a09195000020af6f400521064e8000608e938300006c806e9d2f80019c0800407cb653882d00800f0d04b258800208002e7039c8c8006,
  0x2dec700018080599f0040e0802008015250047e080d60a08e40014180000ba398c48076082a1990001208006080146b006624801e08000c708002a102110940243247b000060b8c2c001808033350047ac8108080006b080022d0e1cfd002c21fddc002a01a848004e08029750321dc8058080014b080028d0177b5416a0612f8001e06a244001e1f700001361affdc01fa18f160004c08c8c8003091eeb8013405adc000dc0800b510ceec8817c08000fb7e0c7081440873b800100801fbb0008e8803c0899ab50000f08014080189b00b9c880400903edf0000188122080102b36897480ba10e37000ca08007c3008a3c801a0800313080040f0094190028080fb0f000408800c034da000540806d4f01fa8880141b8a7000be08079cf0032948014080475d00046c8010081354d000294805409a1e4700000c8042080035f0c26a0806c084405f000048805c0834c3700005082c4081f6ff0003f884c01ac2680026,
  0x800029080072707339900e008035810019e880720804cfd001754812c080010d00dc7c80dc3d9734003608000d343ae38821208418e500031c808209132ff000030804208000972dbae4804a0806283000538806c080028100e740800a0800503005e7480080b13bc000c04081c0028080f80b000654800e082382b000358806408006410b41508026081558900040c804c080010f08001fd0109d5034408009ad02dae4823e08013370023b88060080398b006ee880305668980062080050b01d204800a08000b308004430748b100504e0d9001260802a2500873480cc0b383400d6080023b08003550219c1001e0ed8c40002080049d07c400809c08008f5542a6880f0080089f007558808408004690156e0802a084c7a10000448010139c14003208006f10831588082443acc001e348528016a081714f001d44812a085b60001807c11000540800eb15c2e788050c7c07800de08004450288d48438082020700010480a008022f70006cc801208001990099188024,
  0x8aa070001611352c004e021e5800da080130702521c8090081546f00014c80120808bfd00fb90829286682c000e08009c70042108012081553f0001cc805e049e900006148df40020080018d1d510c801c08000674a5d1c8018082204f0001148168080061100360c82ae080341b0009b08174a3505800349eaea000360821553000534805c2ea66c002a08e43110000688058080011908002650126d9002c853fa000101f4dc0003208834c100008c815c08003fd02b6e480401f887c005a433fb001100800a750031f08102129334001c05364c002a08003b31d49c0806c0800fef42934880a403f2200018036590009a027e7c001e08030e5001500804205ca9c03f20803469005d2880280a1da800060800edb0027fc807e4f59c0006c08047a500c5e8807e0803a5b0004d4801e0801741015150803003d7d000140801cb500222880480804bdf02ebe88010,
  0x80007108003b30566b900ce60410c009009a9f8900001c826409cd3f90000148138082bafb0000c4800a0a0380004808021fb0015308092080028306e974802a4ffbe8001004cf980024b5533000560800779004b6480543982fc002e01f4a000140805e801ce08001610524bc804c03b0dc0006080a5df00d7588042080014b08003fd01037500680800e71002bf4801c08f874017a027ee804565afdd401625f9c88007e0615e40020080059302450c800608009230025c0801005106000323d4c9c00360812371000ef0802a09bdf31000014804e0810ab900052080362b855c000c08004fd007ec4808232f148001862a678006008016d90467e8800602c6dc0008038e9c00069e8240001c0fa63801740de66000680802b13042bb080dc08001916085c8833e08016f9023f0c804808292b700044c800a50764800202a146800e4,
  0x9f5dc000e080169f003e208004210948009815a4f80004023b20000e081b3a10001fc8030196784001e0800ae7439ec880d0cd5ee8004a247bf4005203591000800800185029390807e08004cd022b94807823fbdc00b8080062b00e37c82d2080015b080028703293100580fd6e00012080a9eb0025bc802a0800641026448809c08017f3002f1080600800233bb629080c208dd53d00002c802801c89c010e0801da500dc8081ec42c31800b40ede40006e20605c003c08010fd0f1c34802a08059ff0072e88096087cdf500011c8076080035b26ef808026091f0d700001c801020aec40038080076d005834801208523bb0000808018081f2d70000d0803a0800dc9002bd4808008166a300014c800c33c05c001c080136700339c81267d43c00128080626500a6308078080183506c1008064022c98002008009352ffa0880fc53540000600801f0d1538c080c408003f10171488018,
  0x8001910124f8800e0caa2c002e4f3080003e3552ec004608eae8100001880c819f8c80160086f2802e808000897cb798814a90adc400ba0214b0001a08e803900001480480814bb70000ac80300802ce30017d480042e8a8c001e0807dcb00d968802c0274d000be08042430004a48020080048bdbf754804e08001eb01b17880100d6668005608a8cfb00008c80906e89b401e41d4b040188080007110999c805408b40d900007480460800aa9184440801a08021d7004f248048726d6400ca91984800f8080e84b00018880300c6ae800163c9d5c001e08292b5000750802a062db40050080025901c5ec805882506c004232d55800b0080039708f948803007635800780800905030f3881920801e2b00de7c80ba082c93300014080587029f0000608062fb0156848060da2f1400e008003130b6d04802e0800853021b888228221ce803ae,
  0x66e0a4012056b8c400340dd2d4004a0800e21393100809c086641500002880d2297d54002208002ab09b1608038572150003a08043c700e8a4800c18ed540048080033d097f1480020808077005f3080246cc028001c0800c41014c70800608ac1510000cc80800235ac006408047cb00153c80080800edb01becc800a0a82280062080c5470015dc8082080387d04ae5080420f935400500804d29002714819e160c3001a80804a7d0037e080a8032af0008c0801f51072538809ab62b0c00300806f9b01ee1c80847226dc046e08018a7000d808056b2d2dc000a08004ff7ee1c08038228350001e0d3bbc00644414d400020af4155000008804c0cae3000b00800581009b90800a0274ec00420800371079e78800c96bfa0004e08006d304c554804e1b84a80020080017f29f3388036092172900001c806008026810f553c805408004e11c37bc802e,
  0x80599f00824c800c0805d4f000fec800a5c5c50000608032cb042504800c068f6400060805da9004140801a5ada44005e08003712ab2b08014080049d00cc68800408251dd000360801237d46c0008158d04001608007bb002940801e08e04400120801d2107d9a080320becb40004080260b00b4548060080067900dc2c804805588403ea080bfa1005790821809a460027a19d2d4008c587ccc001608238e1000cd8800e0800745001ec48060248f5c002e0e12d000126983ac0002080210d0063388082093c25b00003c8078080025f00891c801408024850031248046081060004a0801693005d4c80300806bff017eac806a724c380002652f34004e0809d9700125881d80802e2d0007f8800e080823f015d94805457d12400de2aa328001c080e0950019b0845c5aaae8003808180a300011880520800649003e34801a080a7d10066b0800a080092301e7a48020,
  0x6556a0003a080d5ef00048c80a20800a1f005ef880ba23f424002c08002330068cc8018089264000c5dd1e40090086ab070001c480a614fb6806a8cfbb9800c602b5b4000208a38430000388018101f680016080f551004fec80841ffb9c0092020fc0000c6f0ba8000c0840e4f00035080d205632c0024083340900045480428bdf600010080006b02c88080360a611d300000c80120801ddb001890801408016f90009b88024544d80002a08052eb01e94c8090081529500179c80720841cd700035880101313280044100000d08000956d5b81008a084a51b000064801604a1c0000c175f38005013fd9800060805a17000334808e0801ef715e760802421cb5800720801945196c74801a08250870007008018083468b0001d0804e080305501d54c802a0810e1d002fe080420bf044013809070404da080004308001191112d9049e232054002e0398a00002,
  0x280668002a5d24e4002a080382107902080360800c83154c74807a08005a70125c0805ec19bb4001408004819fb36c800619505000187b4f6000121c5d34001c0526d4002608004bd00b948803c08000b506d4008006080047f1d27548162184db0000609acb40352398e800044080076d011138804602f304000209a4a800542095c0001601e1a400300800565004fd4800208009890188308064100003508000df08f6890068083da2100021880e208002590132cc809e0800755549788804604488c0302080474d00054880160caf44005a70b8b800320f27ec022681ae4800660439bc005a0aa5f801983e2d5800a808156910000a8806608000e50cfe7c800808023ef00721c80100fba6c000e08000250c24e08018c385d000120ac4cc001e09fbf000582b2f6001041427a800540244900048,
  0x8018d7014120804c0803cb50084d880500429680010080061f002a4880560813ad7000104800a08000f102e7e8808c696c70005e0800dfd00ecac80300800fa700456c803008070cf00fbf480020800685013030801c0800eb911e42880360801c2714ef5c809608093010004208050188140007e792214013008002c501518c821608417b30000a8845208001078d513480300c7f7c00300800757a3878480160805cc3004c088014080003d5c678080ee01c23c000c1136dc00620800d85005de880181486480028080539f00a2788008080753d00842880300800fa3048c88802802d618003c064b9000661cad840092080074f003da08040080092faa5da0803008006a3003840800204b6ec000c26a6f4009c020774013656b08004ec0801edd00ccd88126080005302b13481d406ca8c006e47ce88001c080010f08009a300f5a10002be2c8c007e08005990048e0806606df9c0046,
  0x80022d1fe6fc805008005957b64b4800608007c900550080468abc04005a080580d0003c080720350dc00a42b1f2c001846c96c0556285a0800029423340058093c93f00002480b62a45b800343c4b9000660800fa3001e5480380801345003aac80520804a5700f750801e3c0e64001202733000847cee88000808005030079b88156082135b000df4803442b304001e02f748007e01b954011a08308f3000318800808000970800175032259001201d20c000a080254b039e70800e080220903877480a2080062f14eeb0803a0b283c00440219bc000c0826c810000ec806a0800a490018a880cc81c8d0004208000c50afbb482120800043b70d588220084fc1900004883fe8d03340024080438b005014802208006bb2705408012082e34900005480260630b0001602cc34000822e32c0090080364d000964803602ee88001008021af013db88044,
  0x80007150c850804802a780009c0801741008cb88024081b0b90015008018081de19000090800601b474001a091550001e0805dfd010784809008005d503917c8040084e2d50000fc81b80801a8700ad8c825e0808ed300faa884b629719c008a08011c5002c98800a08093a70088ec80060800c4115b3b8803c6ebfb0007208001cd02a504800608049b5002b80806808000c102b1908046080526d00917480c2080082304ece0804c0863c89000198800e081186100153480160decc0001208028bd0a4244803005d624005456c2a40062541150004e0560a4000a107520003c080010f1beb08800208010fd00fa0c81204067bc03d808c46e500002c8436393f18001a0806c7702074480162144b80014080013308005170196410034080d355000fd8800c080067f00ffc08006080332b00693c800c0283740014087b7df000164802e01a868002a08000f10283d4804813e0b4001a080b1b9003080806a,
  0xe9b2c001e1ba1b8001803a8a8000208150c1000e9c80482382ec009c3d1084000c080041b003ee480de08001910c25e88076080009701aff480bc0801c1900df4c8078b54074016c080e90f002a0c81100800b8901a9748030065c9c006a982b48012808003710dafa884f2080035b107f0c80640828df5000a8c8012037128001808079d900649880061948a4006668ca90001208cc4c003e0d4d5000300345b0009a0ebf5c004e0800ae7005280804a0801471002c3c80360803701003b80800a0800c3100717c8096044dc00018080a1ad008190806208010c9005744803c080107b04b58c800a3ef940005445db18001e080023b080041b019e0d002c08001c95d0e0c83220804729005dc082060a73ec019e0800b9302b658800c2159e000780807a23003d7080044d2db8002003513800d0080aa5d002c28802a081857d00012c808c08004e1017e1c8046,
  0x80013d66671c800608008f9016af880120802e6f0012c480422cb7f000060801ab1001c34805a0801367085bb080480801885000f4080060807c8b014e6c8022080366b001cb0804802b1a000126e4b1c00740800c6d00ccdc80a663a938001a052c4c00400800dd305151c801408119a50003dc805e0fe6d0000e20b24c001601b318001a01bddc005adb1640026a0837a890000748124383de4008c08004cf004d448280082354500083480440818eab00013c80280801a1100a6bc8020084dbd300008c8028080302304761c804a0802d1f0010d082e2083cd3700019c808e0805a85005fd0800e21bad40060080c11500022c80404d805c0024080030100579c80b4053c4c00ae089bc8005a0a560c002403ffb4019408034450085948016cfece80084086238300003081500800dfd08fa9081440800c5f0222d880300800b1b0a5d98802a0800101010e9c80200816a0b00040c8028,
  0xa5e428001608f259300003c800c12c5c4002a080023b0085b0804e1e04bc001e0ac45800420831bfb0000cc80c208002f91d0c30800631177400220802b69002b80801a062a9400220802a2f002ec880087b081800127dcffc002808856c0060086ec47000084801408000c508004c10280f5001c023274003c04f464003c08012d1005e148024080eb090001d4801408dc2c0054081108300023c810008006d3026b2c836808024d70012d4853e080023908002a505a091001a080ff070042d480061411f0002e0808b9300030c801e234df8004e0801223169704802a080899b0011588050033dd8000a08002510086c4804408075fb00a1d480060ee400000411ce38004a1d25d400a22ce2e0001e080e1cb003ea48028082022b0001d4802608000e938478880827948ec005609f43b9000008810601ed5c03547e5b8c02b2069d8001e6080010702c07c8038,
  0x42c624003008001a308c37c80480810d530001a4803c08007d301cd7c80327eaa1800400804f2503bb6880440800a210026e08028080501d013cb0800c37a688007e0800c5f005064802c08f583300004481b69a92b8003001cd18001c08d30b7000060807808005cb023010802408012cd0075788006080ed4100099c800cbd13740002080138b0a1f0080400802849011b8080c008002e3011d00815608010b10059f484260800a85362f288038080298f0007a8806c0804d1b0003408024081ca15001c28804e084b1d50002d4804608015d72453d0801469d828000c348170008208045110003cc802608e127d000040801e08093f700ab3480ee0800481044fe8810408004bd0046a08094080073700a698800c08006ad01ad60804408001df04f618808808004a90800641004c0900120801ecb00a824805c0805d0500cacc800408003d7003a148048080062b080066500378d00fe09b5d802b802d98804f8088078002e0883cc3000024807e0800d01014760802c,
  0xad25400880d0fa40092059f18009408052b10021f0803c080ce51000588807808026b30024788042080090707cb5480600803497001314800601e34800503bcd38005e01f76400423a6b78008a0802d8908a24c837ab5bc50000c08021b5005258812c0800ac100f2808028080026927a830801e606ef40078080152b001a04800208002b3036e00801c080010d09d008801246e4bc002008019cf00bd4c807c080010f0ee0ec80720800f7f000fd8803819f2e800a8080139d04ac38817410b7a0000a11960400180800ce32966f48006066690005409887a7000018830280403400160800b8d096d98853002acf8003402e590003008002d7183bd0800e09e974000a2ab6a00020081fd210003a080180c473000340826293000078804e13a61c00146c4b8c00900809e6f000694802408004259533fc80100800e950040148006587370001e,
  0x8005510278d480108b25f4002c081313900013480420862b800484534e80012080188f08663c80483db514002a06d040000a0902b9f00005480740cb4bc00b2428460001a085390b0000348004080222500cf548036081663f0004988044080823100037080720806f2f0009148036080648d000b20802e080008b080023b0894b5008a11fd900026418dcc0016083db59000048804808019a3009dc8803c8b0d70000808068b100286081200800dfd002c60863008006cd9490c0824008014450e5c40801608000c508000f11a3515003c1ad74400120800b9902e60880180800a6f005dd88026041f44002a0802777000908800a86bd1c004a91cd80009a34a25c000608084ef00abc0801e0800e5900b13c800602cb08001408074fb000f10800434e3a800a2080002f0b3f4c803608015bb106fc8801e187c2c0038080043f649484800c080c221002d7c808208001751224308024155b98000e,
  0x6f61d40018061c14001a0529b80046080007108006df047bbd00362c52f0001208035e700c3cc8008b291d4008e213c6000564276ac000c10561c003494476c0014818a140060a2b06c00be08003fd94653084c8080281f00228083a80832e75000150801808000d31d0d0080c6080004f0439a4802c2af4ac000403e00400481c64ac00268154680042080904100034c801218ffd0000c080bd9b002a38800608000b308001c914161d003c083bc110002e4800a2a35a0003e067dfc0006080040f9688588024a2d3d0003c080102b017078802413c4500022222ef4002619e1c0001e0800dd302995480301b72a400220359a0003206e18c00420801381065ba880360800d2d096fc480a6080006da6c5c080b408189f5000168827e05e82c053e0801ebb0010e080260a9294000408024c5000d2c8032056198002a,
  0x182b34002a08256ff000388809c0800cb900532082dc08177df001588808808000430762a880680802f83014fd8801c5158b0003604bfcc00240224ac003e06c0a0005208038b7019aac8518081403300034c802aa60d38001e080073714f53c8066020e30006a4b951c00020d6bc8003406c210000c0802e97079878801a08001f3080020b09ee95008a0801387073cf0804808091bd000280801e08108a7004e3480300800b6500259c8052080006708000fb0cc24100361768a4003616699800661d5d1c00480885c1f00006c803c32c52c01b8149aa40028080bd610008dc80200803bad006944800608019ab14976880180802ce9002908814a13a95406ae45d9d8002440eb6000760800f95001fbc800c3577bc0002081484f000158801e8f09d400341b8a6c00120c6e70006c05863800146d3d5000225e047c00566cfb60000a,
  0x80582d00030481180820b9f000084815803877c027aaa2f68008c080277f02c5c081d20804a0f0135e480180319a400440668140012b39ec00040213b40000808034af00b2708096080028302344c8012175120013c03c408006c080010701d3108012080002b086394804a080093500260880100826c29000078800e0800265008aa4813e08007c303056080880800305005250802c2a83080066096c1f900002c800a080004f0387a880429507cc01fe0800dc720d52881e00804445005d48806e10f93c00a001fa0401bc6ca28402ee08004930097988018383dd8000208000e5080010104c70d004804a06c004c080099b01ed148032080079f00ba288006080152b0019e4800a2a7cf800620889291000074804e7eea280018087027700005880400800df30283c8803c065dc0002c0823c83000088800c0392f0012c2a1658000408002dd0b3910802c08002bd0bf6788096,
  0x5e8d8001e08002b32cac248062082ea470007a8816808096fb003fe880cc089d40033c080be6f000c2880460803cd10028d4801499e84c000c183c7c007e040d8000343f0ca800421dea7c000c0801e0b069b7c8080085b16300003480101bd64401220800301151fb8808a623f14001608192d300040880c2b0b1a4004808be6d900001480461116d8000c08004cd00756080de2f585400a808120d300054c800208000fb00ea70850e08085db0007d480ce1778f8000a06ba9c007208ce2c30000608048100003b11ba7080ae0881133000084801a0800de50a3340801210005030fd2ec8018aa244400640805071000aec80c80800883002054801e0800761002228810c4cfa4001f8684bd00062080155f001e94800a080900d000768805c41444000540801ea1001bb880040802f7d0018f0806e12ffdc001e0800c11072d48801c08013f9001a40803608007b50877d48014,
  0x8001c101629080381702a00022494afc0024b9706c0078081c4930000b480b4080063d004f74817c08001e70b1db48120197b9402ac08004cf1c7b848138b270cc00760800b99022d70800603c984000c08001eba0c40480180e6d9c003224a208004c39c600004408001012721c8802408006078c1530803a18431400ba08009ad006f788048080521f004c68803e359bb4002a01f0e8001052d028003e08001070111a4807e6a8b900522036e8c0016080035b050ca080063c8bec003616ae98004a08335e100091c8004045ce4004208001f304ebe880380429e8011e15f5040030083fa8b000144802a082dc79000078803208007d3003bec801c08616450000e4800605dcc0004401ef98010c0f2b20021608008f505a504801a08019c713e5c0803a031044001a17c12801500203c80022080402b002ff480c6,
  0x801d3905a9a8801a4f607c004008187390000cc801a675670004c90670800140800d3f0302f0809008018b300af10804c0803623002238810208009256b71d4805603b4f800a0023d18047409e100030c0800c73064338805a08004c70594cc80080408d4001c082b9310001a48026080094d0027a08016035c64003e080d17100015880641595d00060088ca1f000090803e034b34001207fdb000180804e53003820800c0804087000508806008026f50005c8809a45495c003c08538a300027c80121a4b88010208011d10026ac800208001bba437d0801e0801d41001c6c801e0239a8006c08000c5cf3fa080660a72dc012c1a399c02802c61e40218173b04001608170150001e0800805c6300036080238303bf4480a20dc5200114040df8003c0922c0002824b0d0002a080249b00cffc806e0daa40015a0800ce53f02c4807e,
  0x80068547dae8808e12504c002408014450bde34803008019ed009fb48038188c2c0082090990028a47c1ac003c1e7c9400b81066bc012808021f100922480463520f80012a08b340012080403100b13080440469b800540f2e0000d8022d900432030e24001e08006df0059908012080152501839480700daf1c0030080030108b68c803c4d40cc001808008ad03df74803c1d2434006c0800a1f001cbc80440270ec002a0af8b8000a40116c003c081c09f000cb480200827601000d04801e0a9b7000c4080116300b83881a4080060708d720847c082ea51000098800a2142cc00381030dc008a4659500016093ba7f00000c808ac169b001f408111e90024e8824008007c3c7c328800c3f73700012080180702fd448048080044f0075bc8034b746ec000c0801835001d7c8014c7511c00280801c990011f48036,
  0x86c0a3000048802606a864003025df1401260800d4f00ac0080c40800097648228808a080166d05ccf480541f59cc004808020ed0b4b348014616a24002207cd40003208017c9045f8c800608014cb0119b0803654050c02680a4d84033808fe18300001c801e0a984d50000088034080032b00e100819808021af0139b080e0281750008204773c000c080085300daf480560615f8002a24f58400300800c5f011684803a096ae000147580d800180800727d1f698802a0800a49395054804c0769bc00c20802a8b0cbfd880880809505001068808402a24000a80800b652babb0809ec35c3c00ac080024b01433480b60809cbf00d6d0831208003e50514f483486eef3c002852a334001a0803fdd00b43880040802bbd05ae708018080040f0541808084080007f01ec4880240800bb7003390803e0800a630f54bc803a08006490378c080120813adb00014480020807e2b00fcf88048,
  0x80bbdb000ca4808223adc80006031bfc00660800a813009308036080021dcb84ac815265a4600106080d0690008f48240080004f08000ad1f584d032a57828000080239f000400806cf5003870800601f1ac00420800ef90a2660801808001f30e5f5080020800907d640d4800a414d08002c080271705e3c0801c06bc28000256275c016208008230ab1c080b408020fb001268800c0801ef70f6a40801808002f5112cd08030042fb000ba09e12c00420247b8000408301c30007b080680801a89000fe0801e076484001e08003b902d908803c025ab000241eed38000c1f1d50003c0811be1002788808a0340ac000a08051790119d0807a04379c0154083d65100012c806214395000c48afc18003c05c9d0016408427ff0001b881b608b10c008208b8bbb0000a881a40800089025a7080c0080109103129080680859bed0000408010080137b004ce08054,
  0x3cb54004e9423e0007e2f4cdc00ea08054b30002b0802e08016cf08187c8206088fe0f000058816608006793bed7c81e817eb44000408005770b8a34804e236bf8005a080f2ff0034448002357bb0001c08a57310000788054080b2630014d0803801e820012c16faf8013e0bcd8c003c297bcc00240b3ef4009a103368002408061870032d0801a080485900079480400804c1500389480680815391000f7c802e080044f791550801e0812dc100011480560803fbf017a98800a080010d010194802a08024af00b52080b608003d10b03cc81aa0806a4b00da20829e64c92c006808003b90540dc805e0802363000798802408005c9007a1080ba4376640030080044302318480240817a1d00096c817c080049d014ddc819003315c004a2b03480088080014b0b48288090080588d001b48804808013ed0e5a8880267ae8dc004807cf4c001e06095000e406b30800ae,
  0x4ddfdc01120f9e58001215360c00d4d13fec003ad65cd80024080065b0028b0803c0800dab37e738803208005cf1aabd4803c080d825003c5c80de0800557004a608118126e700098080021d0800281014c010028091134900003080140815f0b00152880f67cbe6c007802433400845ff924029836a53c0254080025900b554801c2afa74003c0801619000ad480483088ec007a0800df3001088806a2c349c0164081e4130008cc80060804205000b90806408044290008e88030080016f01aaa8803e093b95f00001480160452a0001a08e575f000034800a08004a902f928805a29928c003609bfa37000018801e0801459002f34803c250074007404b8bc00160800065054150800e07a18c00308e0c1c003008071c3013894800c08036070073c480780800cc7004a8c80e80800287006d2c804e0807c73012120827c0833221000198802a16ef5400080800c9516ac448084,
  0x8001df00a4c4800c7094940038080046379cb1480ba080006d080007121ebb90064694500001204b444008ccd2bec0024029f74006050c1ec0222080ca37000cf883c408003df02e6b0802c0801763007fe8800c080059301b08080580464d0002a0801f0d0a1e8c8020407854003a0853bcd000078800c08047b1009f90803204894c006655268001c201a4a400781bf16c015c29e6e4009403375c000c01c794001ac766a0002229e47c001203c07800840803d910036f0802a080233500243c801e080009d02d8a08108080008304a250812e085575700006480ee08005cb00a998819a080bee700406c819608786410000a8801a0804be501d7a4805a03e170000a0800059080031d08a53500a801992c00143649fc0052063060006c88db380018092d339000018801408011a5003af0822c94d4d8000607472400327d9a280006,
  0x8004fd58e18c814a4556700006080993d002f7c801406b9d40018080319900c40c80ac085333500030c802c080c9170002fc83a8081bd2500035c807647df00004808051d303615080260806c59000de48010068f94001a0801f910ce090800a0801727041d0c803208005f3086c6880160800b6f1711bc802a0803143001878803c79eba00008029830001682587c005002f80c00b208001a507182083980805fc500025082fe0af23c002a084c6000a40800b3f168e08807cca03e0003241656400060553f0000609fe84003407c50c008470323c006008006bb80343c803c080070902628c80120801583214068803c080103d00372080980800cb30b5c70804808188cf0000e0801c080079d29f388803608008dd17790c80b0081c4410006f48154080340101b51c837208000b50800269088651000208019a917822c8006080f8270017c0803004b02000040477d8003010000117393f8805a,
  0x800ffb005a1886480800a81007368804e080077944523c800e0217300028080004308001eb03e2810026080d5fb000a94807608009f50073c8801e08001253425c480c80a115c7000014813650d750005a08000fb09af74801e0619e000200887f13000020805a58537400669d9b2000120800e1701227480460201f0002a08001d300941480320801e6d01f22880060808bff0003ac801e0800647018fb0813002faf000440800ac107d548805808001bb03f9a880500e81480004080018d2b5630805008008e1258c5080d208128050000c4824a7466e80108067428002c422c30006003c8900054325e68036a09e995f00000c80260800493005de88022085231b00008480500805d6500032c80220802735072a80803c0af698002c2deed0001295da1c00480222bc0028041a8400440804273000a6480760891f8b000048807e7cf0bc017608295c10000b0803641d26c0100,
  0x8000530800071030e0900120801d8902cd04800a0ef0a00060750360002406c5e8000c0801499003240805a08115250000e480121e4998002a080107b14507482061941280028733ae8003c080020b080042d01eb41001e080051702be6c80320258a000360800b23001bdc809a0800859009a8080241566d8007e0ef574009601f95003f258a944001c08015c5002fdc80546159b400784fbd740012019a28002008b148001e0373c40028080dc7500075c814c0805c050079848030021184000a08008bd00cde08012080240500756c804a110bb800060800d790746bc80de080129700fce0804614eb54014c08d8f3d00005c8076b1d350001edb075c003808502bb0001ac80520800dbd514c80800808007eb60c31080b808000a31a8500800c1f6fc800ae02f22c000208083cb005348800c081210f000470802e080c91f009564806e08049e50089688010,
  0x1febc0006047170000c03b948000a055f8c005abb46d000cc080229d000d3880d8082e3f9000168827008025bd00310883120806f9d006aa480442525fc001e08006c50302e0801e080bef3004d84804897d20400520800049044730822e0811f870004ec80360909f4f0000488024c0f120000e2cfdec003c0f0fc4004e080148d0022d0804e080042506962c804e0800257038a9880220659c40032080133700f7f0802e09aa4f900000c801e08007b5004698801a08bbfc300007480045a4eb4004a0801849001048801e49d7bc00064a0720001e080aae90009bc80280807d5900e07c808607110805d002924800340800425076800800607a82c002c0809b9f002194803408701a100008480180860ff70001ec801a02d2f0006021f4d000e80800b570237c080b608077b3002624819e083a88002408001e719445080228ac02400380cd7cc0042,
  0x1a4fc0003c3ec238002c080080f005b1080120825ae30002e48016161820004403aa98000c080078d0038008010908e2000480800db7001b3081106a855001200821649001310800a0803a3104329c802a12a4e8006208116590003d4809044eb14008a953a5002be08011d100196c83ac080036d08135481040802d4d05cda48042080dfa3007490802208000d308006070256a5001208085a3001e18800608001a5008bd4804808098810001a4800c0617ac001e08000c518031880ec08011a70079008004c482e8000c09f4e0000608004d5013d1c80a20800043080038b050f7100420445440024063ffc00d8080191502e3748002080138b0015b08048080018d02c68080180c7210003c0800a679c27088036081ab8b001fc4802a08011390011d880ae0a3474007008080bd001dc480140b9834009032b564002e0de3780054087ccaf000090808604c6cc002208081b30015c08032,
  0x1070b4001608215c90001088060080e98f000168802a0515640002080613901c4c08058080b2c7000b10803e24adcc0040080042d0086648038080481d00037c801c1118ac00304ed9140144080d78300036c82a819a78c004608f190100001883920801bd914ba24805201cb600026080a37900029c8042080030538d7d0804e607544002801a2ec0066080ab0d002478803846ef3800faa9601400120800cc700e7f080066150fc00303b8fec0026207218001e0bfb6c00962217d00018c8fa8000060801565027f74804e08123eb00024880180809715000ec8813c8bc7d002160800683125c4c82468e4448001408465590000b0801e1487cc005a0801ad701f660807808092bf000310828009e6d002300800af3034150800608334850000648036a3c17800180802f0b00c6f88070080207d006798801e080396b00288c803008001c101e81c8096,
  0x80016701971c80fe0aeec803e809c71d7000018800602808c001206b2c8002a396a5c0062081a07b0000e080840801bf70034a880221529dc045207b9d000280749a0003e04ed24000a02bcb0001429e718001c3e11b0003e080020b012754802e08004cf1c2648801a0801d5d01c42c8006158f380018087f2ef000038801c0800b51005a908002080888500451c807c08181670006e4808406aa040066080fde5000360803cd22e98008403ac20007e0801639030264815608008f9134b68807e350334005a153f78001a0803bd702ed14806a7ca100002094324000420341b40018356954005a0aca42d000008801c12ba60002a08005ad018e4c81980e1474039211916801140711100034d17168000609bcf4014c069eec00302baccc004894affc004e1c5e4801da,
  0xa1890b000008811202fc7c004408005f30e5de48064be0dac006203044000f6b40fbc006c0866b9500002c824a062f88008c08081890004d08010080010f0800241106a71001a080015b05b6e480282b59e4004e53d1b000544b8c880012035124000213a5c000ac59ecf800320804fd900991c80240a2d640108080094f0721f48024080028d00805c804006aee400240e372400680800e7500dfb480b40804255000acc852608003357bafc88078090b0550000488014081c8000880844393000150800c08020c3127cf8801248d4ac00ba63f6c000920800acf025d3c804e0801997001f008018080637d0044908064080050300c888804208f01df000054815618e868000c080e1ef000840808a100003b646284800e080160700b990808a081e925000efc800c152fbc000608000b3080041b017189005e089d001000054806e088f6ad00004080720803509001244800c35d0a40028,
  0x8002cf00f9b88048027568001c1204b0006e0b9fec02320802acd06c03081da080458f00404483600801d63000f0c80740c8aa15000004803614df6800600a8e0770000088046a1c9ac00360808fb3003ab0800802d8200018ae24d0001e4c3d24002e65e398000e1b606400420808f4b0006b88012080610f0037348006080015b012488803a039cfc00bc0804087045754802808043e700acbc8002049bc800660e9ce4002e0c5b20019a4c9c1c028201d15804927c1624002a0802db5007bb0802e08008715bcdf48002081a07d0001f0802e080495501014c800629bea8003801e758008208025cf0e3634800e08067c10010a8802e2c05ec00b4080082700d9bc80480a08d5300000c800808011ef0010f4803610c07800227b578400ae37f368003c13ac10007e080003d08d90c806e08002871b9728807c9d9e600254,
  0x80046901b5c480d40800b890014e4803c08094e10016b48036081a00005e0802fe700c21c800208354130001c0800608588f5000154802a080033508003fd008c210058080193109d53080200800bb700a3308070080010d5aa3b080803d7d70000c0800443140c18801027fb2800180454f800120800ed533168c804e0805c0502a64880081e19b800a6084e01f0001d4804a19739800700842a93000078805ca3496000dc080003b0800119061c6900080802831030958807008002ab0179e881980802cb3000f7882b20800fe9008f34821c08001851e828c80362e278000860800d8d003b8480cc08097a500472481ba2427d8003601d91c00025f1478003c082192f000c80801208121d5000ac4804008003ad00efdc808c091bbef00001c80100803d9d04917c802a873390000201b17c00300c496400960c184000780800133080040f01531100280dae800120082cf090009c0803e0808e79012d0480540800f0b0015dc8012,
  0x770978002808104090022f880080800f2542a0b8801e0806a37019564801e235e10001802b78000720737540090379f1c004801edf4009c080008b080010d209cd500046c182400320c89180040223398000c86cc70028a871ff4000a19d4a8000208000df027c74801208000fb0e1aa08022080107b00bafc8008088095900014c80060824b39000b00802408011fb0950a8800a0804643009d2c802602cbd800e20813e3100066c819408032290005fc844a080296f0479c8815c113ae0000c0805b2502375880660800de70010c4807825fccc001601caa0000627aac4006699aed8002a3fcf0c00060805e73006f18800c0801c550036f0804e280000367a8a480441cf6e4002408414d700007c803a08004a301ff50800c15abd80038190d4801240461a000ba264dbc003c080006512e7b4820c080fb7d00088c813e0800c312b7320848a,
  0x1382fc00240801a11013174804e037990000a0800f0706924c808c08b08af00001c802e0801159003ca8801e080020b08003fd01ebc5005408064090003e480bc08009491c000c80fa0804faf000ca882fc723c800292080005950054482120205e8004608001b108005f301065d003c0a98b40008056b6c00d001b354001e0826c7b000f18804208008510082a480180257f400ae08021af01f2a880128515ec00088c60740006080c03b00951880880803df30048a8800e0a633400364c5ca00048080772100b270803c19e4e8001e08010bb2ddcb4801e08000c706ee60803008004b1023f80802808f2579000030812c031368039208006d9007d0c801603ac68006c0802c0f044a3080320d543c003466c75c03de08004cf004848823a084b5b70000cc801408003711d97f48010080c8e30077c4802601b7a00054040658002a08029a10071bc803a0800377021a50800608f904000e,
  0x6032c0084bdfff400240800a75029eb48046080000d08000b32940010068080010d02fe308420080fc4f0032f080220857f4100006c80c8094b04032e10c8c0001e0801609002e8c802a08032f30004b0807a0523e400840c657400220d99b0000e08003a10133dc801605dc1800060804db30048e4808008005cf00365c807e0e126000642dd758008a027edc00123845a00044117c9800a608002f90f723c801403ee0c0012170a8000160ac61fb00000c8116080555b02274881900801cf309136880622ff0e4005e08c268300001884e61582ec0038176c4400100800a9f023eec800e081a9ed000170812a08153a70001bc805c01e6d40064037aac003606ed30005021835000785d94c0005408033a30014d8802802bba8002408034690081008020080010d041140801c04753800360800be1009294804e0994800026,
  0x1dd0803040801d53000de0805c021238031002551800842010c0006208016e5016024800c0800013080016f7944ed008208049e5006ea080a201d82c00020b02ad90000088064b75b5000080800aed0068c0803c080021d026858801e080b1dd009014803ab4f8e800360806d6100060c80ce03f070001c080a26b007428807e08001331830b4800e081c14d0001c0808808000a7018d5080380813c7f0001408012a0ee9c00060490d000180800fef0090a080540a6fd800480244880022128d6c002c080078d013694803c57c2bc014208004bd00315080da0502cc000a08035dd00268880b638077c038e08008412ed04083260a68ec00820800bdd527b50805ca8cc6800465d6d8c001208006f75298d88002b3a194000c08035330009d480a805c4dc00280800e1d0016a480064794c000b40f14e8006e08007cf1aeb5c8016085f9cb0000f0807a,
  0x80010d02360480660801127093ed080563057c400ac03035400304bcce400200859a7f0001048040080003b099bf480260801a7d02f3608034b30b9800140807d1b001c1081500800047070030801e11653402aa080017f0226e0805608605b100005c8438557fcc0162081d0000060806c05007bf480060d3b28001c080007f08004d5020731004e08001cd0121748012082830001e081a79700069c802a08157870001e08012080019104fdf480180800db700132c801208009070e1bb880128735c4009608b5dbd0000488060640b48005a8078dc001201ce00003008000e908001e70718e1000e316edc0054080c8d50019948042083bb8001c0847659000060808a086d6c00360800779069360801e06b9ac00c608008db0c88388026080a58500baf481123da7d8003208001e704a53c80463bb368003808002f91947b88046080110b02b5fc800e0812d190009a0802e0825d890005dc806e,
  0x39fbc4001a01b2b0007c0800107080016f1211e9005413edb000200805ed9002ad0802a1288fc003a19c96800126dae44018219ce80001e1cb88c0018080503f00f1c4803c08003df182b6481ea08004bd0330a88372578d0c0032080020b9e638080460800acf18cb94802602b34800400800f7f1f7c5880607eb778000208020b101f93c80a202416000168aafa4013a0a768001b40800d014059d880064fbfb4002608007bb080087100224100349001c8004e048f9c00ce023560013c04cba8001208008ef016f2c800e058b08004828cb0800360ddb240090155f9c00160b3160020c08124800fc087e0890000508360080025f0256f080100801b9d0078f0800c080672700073880480806bbd005ef8806c023a9000980803bff00158080a008021c70006c08042080016f17979c80620ca3d80024080352d065830806a,
  0x8114c100311481f208001c90201c08090080094d0163e08036080122900ab9c809208032c904a1b080360800eb700368c802a5307500036080017b022c94802408ffa5700001480180829fc00a0068964003608002a50bebc080062612c4001a0800095080041b066d0101a2080766f00299481642379ec0172035a90005403bd48002408a6f610000608038080008301cb10801864bf800018080831b000a30802a08000ad0800137015cd500485de014001e01ab7000060814e670029ec802404123c005a08023bf026ff880f4080051b0033c0800621a8b4001a080169f000a00806408000a308000e301a6590030080103f319f38801808029f3002988825491cc0001f00801bd1050a608018c6c510005c15dbc8017e0fe3c4006e7bae200058080017f00c3f0801e97f9140026080010107e968802a08000b3169504801c3aa604002008077e900175c80d208005db306a88806c063260002e,
  0x8228bb000894801e083735d0000c08024080078d02a288802c08449330000e080049e1be800020374ec005809d582300000c802c082a8390004e480786ace7c028008017770067ec80c80876b1300011c80164e44a0000691e894004e080914f0005e880600811147000108805611c45c00c6083fb090005c08054087e8f300006884620a1764009a080247f001aa0800ead55f4000607f718001670227c0032081f3730006b880a0077da8000c0800a7b0522308044080017f2b9be8806c036490001008009e36281708012080045574355c800c05313c003817e1840034080720700291c801e080220f000cc0804e08025ab032ba482ac0cc33c001a03f72802384910b80014080260f005480800c0800883064f78803c01a4500022c82b6c007208013930a90c880387f4ae800120801ad500dc8480340800b474be184801208001071efa68c1204a72e800a2,
  0x357fc0048c1af1c009226cf7803240809b5900f13081d208006fd207f9c802027db8c004e183cb00046080061f013ac481da071df00024080227f0017e880080800be1023518800c06e5a0003408024a105a28881ac080008926f2a08018080094f0094908024080d5f50002f8800a08002b3012f848012080047f07ffb0800c080276d057eb880a8046f98005009c076f000008802a019e4c00fc2d6b74001008400e100039c803e0802ab900064083ca02d3fc0102180001174e15880320803325022c0c80400801d7b00132c8002080015b08dc408096c1007c008803dfa4003c2eb864001e570d50000ec153bc001e0805cd1002578800621208c001e0800ceb0d07f080482dbd20002a55edfc003a0847f80042080015b00f324803e2048d8022e081a7d70000ec812c03382c00d608000c7080026b0377e900f2080025f01082c81a208009351436d0802a,
  0x80273500dc98802c07e760007c0491e8034a080fbc5000b9c800608001a5011878800401a280000e080038f005c74802808000e501a06480146e3aec00164d6ac000ea08008ef06378c814608007c302aee080280800f4713c1d080980800ae5014fe0802a0d7e940004080151f02deac800c0a48440078083c39b00065480e401b03c02b20432f0002c04e158000c0341e0002e080811d002454802c185a3400785a836c00125379b800f007deb800a008ae2a50000488222024d2c021608043f1000dc8801408013ed06ede0800a08013af0011ac80080802c39000e748004d9fbe4001a0802e330005008126081127f00022c805814befc002008003ad01cdec800a092ad7500003080380e34400012080d7a7003884800c0801871008e6c80220801163008040800eca56ec001808000e324fd6c80ba021500002208046c700336c80380806e290084648040,
  0x75b6a40060091eecb000014801608521170000d8804e036c540026023ed00016191784000201e5e0003008031ed003340808a1e50e400d21c2bd80312080701f00b1d481da2a60d00174145208010e2bf2dc003c0811cb300358480220802ac50b9b50809c08001af00e178800c080188f003960800608009ef01c6bc801e4f4118001a15c36400b804c58400500827e950009f480340801237012da4803c0663b4001e08000c1182a18800c080025f01abe08012585cb400481eba84002008005fb5ce72c8022033fd800ec89cf900274031d28015008593801625dc4bc003c080051b00b8a4800808002bd00f01480360801a510519d0802208118cf000f24800c0b735400800802a5500527c8024761cb40028080176304c97483e60800f53026db08076080076d79a52c80143033740012a982c8000c0803a510011808004,
  0x80164f24dadc801208000d3022dd0803c53d888003e0800101080e54800608000c502d8f08018a44b00002837da30009e08004fd2e273c805a080ae49004c408012080760300183480226fbe08001208022b712915c80080bbc3400840800f071337ec804008004430312848060051e6400de6731a0002608d0799000014803c1cfc64001204d1f8001e25874c00340800623600edc80e610a2e800640800139210c00800c5bea98004208003ad4256c4801e180738030c08018c104785084380805035002220800608022a30bb67480680800e4b0b9c9c80b408ab6c00100d6e9c0032080033714ba7880ea080623b00041c800cb49ed40012080303700404880480800c830020f8802a0803437004f3480300807aed0033a4801608010250030a8803c080075501542080129e28fc001401985c0046081c5850019c8805c07b910003008048cd000730805826424000ce,
  0x83ffe900012c80d4080058f00b7a4824c49e7240028080025109f63c801417d5cc008e1000013344bc880b6a7e6fc00465575e0001804347000503c87100016080024ba1cdcc8012022e00004839ee500014080a05b000208800a08002f90528b4806e08016d90f0a78800408000612f65b0c10808015430039c0811008000c50280a08336080076d01c52c8024429a4c00702d9a7400120801639058a28805008012b903c8f8807208013f329b604803a08000c167629080362d81b400a832582400a827edcc004804f19400061798080078040ed800720b454c001205ac30000c08007090104e8801a30be6c001008039e500144c801a031f1001660800125592944814408030d10170dc804e01af4000863d38ac001874e7ec00180ebd2400880887f8f00006c80e0071efc043e08000df183d18808e155ff4000c,
  0x804bad0019f083729405440010080125302e80c80600839b2300062480180803215008ea4811008000fb1a1724811a080007108000bf025e99003a13e804003c01c8540068263714003c1836dc007201ad500052118adc00b6091c32700002080a80800139066850800c0803ebf0204e880280d6698001e080007f08003d7026935005a091d379000048804403caf000940818757001e1883da09012b100004c800a08006ad277500801249a1b4002605f4b0000c01e128003c0d7e0000660808b5d000e3c80220805cc3017190802a0807b71000c6c810e22218000a2080b465003f9c8288227f7c00a808002d710bda4800c51e424000e082b72f000058800408100fd004860805008019450d4e008066092163900001480400806e770013d4801279d4f0000608044c900e10c801a455ef000a80801aa70239008120082640001c33c768000c08000e3017250803e37b3440184,
  0xcf5740006080032b036730800c0467f8000a05814c0014080a0db0001cc801208002092fc108804008000bf08001bb288ee90080080543b000a28800a080161301109480200802185005fa48012080100f16198081d8080ffd9000330803e0745b40252080181d0016f081f05a4b300024085b8f500007880500b83a80004614520004e0800313096f2480064dfbf8001a0f8834000a080038b008af0807808000c1085b00806c080011b00d788808c0805c050066b08052080b4bf004fbc8446241f6000249d7798000a08056d50137ac800810018400761c969800c0081ad110016c8800804eb38000a080011bb026ec800e08022870348f880960804ce7007cfc809440664401681825ec005c080032b0899d4803007986400161affa0001208011c3001764804e573d2001380823a4700105080620818d9d000154808a081d843000188808408395e300041080d601f224010a,
  0x84aec0384ac16ac000874aac400240806697001fe4806a25ff6800440874400010030c6000360801241000edc800234ca9000720800233177ea48054080444b00047c801208027b9000c80805a080856d00085c809608003051068a08016080010d03576c800237a6f0006cd17f8800ba4c49cc041e12ee3800207ea808000408001513be4a0805a3e640c00140800cf100412480281a694c002c087510900013c802408bb95b00003480ac08003a90c37bc803e081f6ab000d00802a080a93700168480cc080131900101c80640dc164001e0812c47000150802c08002c50156988048080bc5d000638801e024e2400300818d8b00115c801c08005ad021b4c803e080098549c79880f604d714022608006d301d8e0800c787f0800982d93b800105b84c801da0805dc1001104803c6dec84013e080008b317e508116068edc010608013371e7b48812e,
  0x44a5ac00320825ca30000a0802208a6dc5000024808acbe0c800fc08004432271f08054081d1cb0001088060082976d0000a880060f012c003c05d96c003e0a5a5ab000008800a081d7eb000d2c800c0809deb0009fc807809c5340120cc92f4010208047cb049908814a08005b30a592480080800337705b448006080020b08002a503e619001017b998004a4f23f400940803cf7016a04800c0800e5d07f104814608004c10318f8819c08063c500eb2080f28fb7bc0270098354000c080810d000dfc80580800ae7001e9c806e22c2580106087dd4001208008ef07ef4880060802b4b000d2c8018619aac005c3151b400480802e3900377c800a0800977088470808a085db2100003c80180817c59000c9c803c080008b08001370867b5010e08009490c20b880e408003c70043b0805c085df8b0000e880fa22bb1c01820800c41001360801801b6d0002e0800139056004804408efb8100002c80460f45000042,
  0x8124870001cc843601c320003c0fb178001408003e5085580802408000df013d18800a08a8725000024807e0800c2f0336a880120800b2300f7ec800208008ef28af00800c067f58008e0e8bb400c60800017080030564c141001a0809bf9007cf48016080009d0b32e080140800fb305b79880540300d0025e080446f000794800421d4ac00060657c0001e0802ba3003ffc802a0812e05000e7080140d2418001202748401a8080011b08005bf00e365003662e668006653ec7400440800de510283c801873a24c016e18140803ba01d0bc00de199258002e0803419001b6c800c65c814002a0800b032eed50806c08157c30000d881ac0834ed7000320813ea6d044005232fa00002c0818a3f0004288010080032900bbf8802c08004d5026e70803a083e61700060c80240800083080011501d58d000c71109c000e0c2b40007c32a5b8000e3f7f7c004cb011bc0048,
  0x308d2c000a0801b2300dbc084a008071c9000380801c080016704657880181cff0800120d9fa40038080044f0149fc80045061540078081551100033c800c0807cdb0002048062080a98b004b7080ca0c05c4008a0800dc900217880140deca0002803e01000240807bf1000768802006579800640800059203dc0806e080a81d007bac803c04a54c02aa0801a3f0013f88098d9da8800045d50a000380800071364870800a0800be9001fd481ca1d609803cc03c650008a0802ed3000524801c080009512d284801e38b3c8004e09ebd401444c4bd4009e1c30b8000408006fb1056c080120817281001f5c8074092576b00001c802e2852b800320cd27c002208008f501b33080422191ec00501333f400248de80c009601fec8005a21ad5401060804819006288801e9dec3c00a8087d82d00003c821e080438b001ab08102,
  0x6a04c008e4ebb500018080ebfd0033008024080230302ec98800c9e6520001e0b20a400260f2878005e096af9b00000c805a0639a8001e080151f00531c80120805623000318803e0800949016fb4806a4f8cd8001830796800b40800a5716fb60800697b954002a0669000002080a40f00064c80120800b2d028e28810c0807c370030c0817408095270004c8803c080730d0011a080380f9d90005208002870384b481c40d54c400b20815001002760814403ef2802e808018e5000f48800208000590fff14803c0bc714004e527b70001008658c1000090800e051b74002a080004f034760803008003d703310080b808193b50003f080a808042cb00b7c080aa08008e1055e74807208ff7800180803d430285f880220800ce307cfbc803e2c2c88014a08032f900397c81f02ad9ec00300801e25011994802c94bb6c00420a2d761000008802874b6680122,
  0x8082f900d3088050087c7b70000388006055bf4002a8496e800060807bc7018df4801602b9800026080023305a5fc80100812bed000b1c811408261df0001a48068080008b7b2684800610d47000ee080003d080024103cb65007e025428026a085ff950000fc808c0801459001f9c8354080048bc198ac809a080094f0898b08084080a37300c91880307aa52801827c21dc0010080033b004434803c080489b005424800e374d5000780808d5b000c2080300800125036a00802a0805b010095e4800a08008713e25a880ba085097100003c8008022694004c0801fe103ab0c801e2a4d4000127d1d2c000208129af0042288006080181d00364c80b8083abf7000084806208001bb0800377009b9900120205940186532348013e01982c0004080d84d00492c80ba08b96a10000908032154fc4006a03bce801040c469000ba048634031803b554022e03e990000a0802b13002f1c8008,
  0x8005ad04f560801e08004e1009e3480c008016f701c11c8224d99edc01e408ad39b000024805a08000b504e1e08014080079d002a8880400800fd10090788056a6f7e4000604f100008e41466c000c05cc7c003c95fe44006008000431b96e4823a08035bf0014a081d489c9280056080062f016f348030080095f00c91c800a08012fd2e9bd880980a10503000008804e0804919003334800c1e12ec000439b52c00185be09c0008080075700eca48016080980b0003008008080006108001250d0d91003606fb9c02d6080c3850009888046080004f29f9dc804e080276b021e708096097270500000c80c8081c40f0001c4828ed59da800c0bfa41802740d4370003008000f108000fb1097d1003c080015d0108d88002024ed4004e2262f800040807d75003e108026080036d3a2ebc8052c4fb00002c3eaf98007c080122b033e10807e0802eb100d734801e981648005a4bf4140006,
  0x184b24004e080080f1452c0802a080052700b2d48152057f98014e080041b3e65748242357488013017c568004208003d1004ac48014db48a4002a08006d30027c8801e0806ee3002b9480a608146e900024080ba080121f02c0348018080314b001fbc805c20000053f5adcc22682ac58011c0801fa5004660800a08005d508a33c801a08000c108002390ce249002a080327b000bd480a00773f4005a247770002436de480084504d800030082560008c080020b01e6c88010080028306cc1880440802813000b20800c0875d800040800829112d408086294a9c01d20e9d300050648c10034809214bd000020804008001a506c8a0807e080ee4f00011480060801d8701ba68802c080031d02db80802a06bb34005e2b1730002677a28c003c080191500395c800a035d7800b04da9f800040800d6908f0d080083a6ba0000c03fc88007e0ad5b40016,
  0x8178250002a080e601e13c01242c3c040132080016f00b92880de02e68c001408292010000bc804e082988b000118801e38c5fc00404e85bc00120800065518568805a09f89d700000c8014080124700378480e4080a9a300017c81ec03aec40136080040f6cd620828a0ccd13d00000480060857800046491694001808051c1000984804284a2c0005c08092c300327880645b374000120800b6f34a304807ac24ae8036408020a10658208032058b940006080042d003d30806a0800e5d006aa4801e3269a000200808747004ee0800a0821c4005608000e3044aa080460800905001ee4817c573e8400900802e85002f9c826e19bd2000441fcbe80034081f8910005d0822a33dc6400060801633002150800a08006070c8d9c800608004d500a2308036bc894400683050cc0034c64f4400140800acf20f83c805233e400000808a6459000050800a,
  0x194dac000608e185f00001080161b0fe4017a08972a1000090818c73fc680500082245d0000b8801001fe7800440af51000180895c050000408006080841300112480165105b8000c080a63d003bd080e40fba18004816edf800080807d3b000898808201d04c003008001cf080027700de850038332464004e609f9800060f3004003602812000060bdfe6700000480ba538ba0005408000fb1ca288802808027c5029868805409a080020008014a103e18082b2b43cc402f407cb640034095f7c000c15e874001a0800b7b0ad480806419be28001408000c1029590809a38838c004e6456c0006e084490500003480820809e81000ea08038ccf89000a2080470f00060480345cf034001408039bb01d80480281bdb240048081a0cb0004bc802643d5700058080046937884080c60800557094a4c80d408024bb00dbec8016,
  0x801ddb0020b482dc08015c101d0d481bc0346cc058c0800067046464800c0b9244001408004690fd8a480040800d85013e9c801e08020e7125cd08054917298007846acb800020800dff0395bc8072080052701d2d08010080201100b3108050082e44d000190802808008bd0063608086055234003a0250e0008a0926c9100003c8002159c3800a60287dc003e080c27b000640809a08006bb086e2c807808001750ada2480680d016c00ea08082d50099f883223e55fc0006080d57700331883e0085348000c50dc70004c0be9380014087e91f0000508018406720006c081b7bd000278806c07f2b000220f2664008608036530018e0806608358eb000104800a080005908005cb050a01002a0802ce90023f4804408000e32c8f6c8064391674002c0666c400128d082000880803565018db0802a08249d30001a4801e08009773eb5c080b4100000708001cf2b42390012d3eb94002c,
  0x92090000480801b910024d0801608032c90080f48060081f20500030c800808c55b500005c80ac080064d003714820c18c074006c0a7714002401f7b400400800043080089b035575403c4eb8ec00065f12a000ae0a5caad00000c80b401cb0c01f408017b90010ac83d008034e102ab1c802a08005d5003fc0804e08175850006e4804808018371d4da4802c02914c0042120ae80012807f9400281a6f34001e07fbd8003e08002ab2030b4805e567bd001140800a3d002328802c01d4b00024077c1800f44e62a000302a2640000220f1f400780800b29002104800a0803037006a088024095f1000205d64f000063c9b5400180801c09000b9c81383a7bfc000a08028670009f0805608016eb006b4480280818c35000f3c804a0393e0004c0800f290043f8809e081097500045480340800c91004a4c8032080002b0599c08046080031d02970c805c,
  0x191d940048bdd28c00220800577056190800c9718c800022cce84000c0802ea30299d4808a08000610edf8880ee08010bb08541c805c78357401b6080387d015658810e0646cc00761e1620025a080071309cf7c81481a1f24020a080006b080009d14a349008c026a70005e0801a9300107480623654b00024057b68001e03d94c00045601b4007808003cb011c3480120804cfd0013b0800c61ebb80006023d540056080040972d000801c5992f800922c3074007008008db001c5c803c13068c004a080cca300051880300b391fd00000884560cf11c0192080067f04b638805a080e8190034f482940804ad50224548004080141b001f448038080040f00617c808808001a300db24806201f7e000220801b41071db4805608007730afe70801056ee90001208a956700009c80a208000a7027558803608003350204fc8024080094900480c800808000e9061aa48012,
  0x226cd803a82912a800e4366ac0000a155844002a0246180060294bb800120801af310e4bc8018080156705169c800202c1400010053520005c08053db033ea8802e036c6c00d4c090a400183982b4032a09c52000420801369019154803c0802e19045a248058080006b02316c800e080246b000818801203d1bc002208af381000030812c0802519091f38803c0804a4100576080120832867000684803008004d50a68248096080006b08001250476d1002a0801c3d00149480120800cf1002f58804803502800080800e17007aa8802808091f10073c8809649d874004405870c000a080002582ec0080ae367e0c009841cf0c0262081d07b000630807408007d30537c884a80800bfb2b861881fe0800b1b5c6c4c80d2081c3030001c880240800a13002d30800c095cb80020054c8800240800047042250800a080337f0083ac800608abf8f000090800e052a0c0018,
  0xb00f8c0046080009d08003cb03ac8101f80804639000f30801e0800eb7337eb480b40cfa1404580801bf70c450482520807b8b0026d8803c0803b7b0006a0802408000ad080036d030549001c08003e5006ba0803e266bb40046080050b445368809e01dc840018080019900a1ec801c080120d0274d4804402a8fc004018864c00061634a000d2291324004208011d1003288806e080b4e300023c80d03f261c000606b7f0002a0886bc001e080005311ce20801e0828747000384801801b984008a080534b003720806008007d300f7e080de1b30b4003e63b9f802820801ec7001ef4813212c8c000161509cc00608b4c04002a08063eb00bb80803608000bf0960fc8054022fbc016e241d70013e7a1c24023c08041bf00248c80309d4564000606c0b0002a080249b004ccc801c036bac0018080470502f21480423f9e10002006c9d0006c,
  0x800f29021268801608039950004a480140801349000f5c801c080d5c10010ec80123202f800140800869002f80802a0825e85000124800c080320901829c804232fe10002a0843e830003748016080154900237081080801db712e40080600c1140001820e7d0005c1e8d6800340806dc301ec90802a2cfb2c00060803cf702b6b08012107e8c00142a4564002a08005ad005f50801e0800d2b004aec805e08009e3001cc8810208056b10006fc81c80f2694003808022e500155c801008000c708001bb0a79050072081549300015081d08017d00372080033d005f3c80dc08167f9000dd4803e080332f002588803a05de94003e21e1880058080433702023880b608103390041fc80169b6700006c08002ef010cc88008080079f004088800c08034af002000800c23fdc8004c08000e51d619080b4836aa800140800ae5019dc0806608014cb17a794810c03e79c001413b3ac003a08667670000c0801a,
  0x88cec002008002a500749c80a0070fd400e6080101f002818800a0802c8106dbe480440c1cc270000048058049ee4000e084f7570001c0805408003fd021c88800409aef0001e080c8270060fc80740a072c01440b3f8c05ce0c0a6800423e0acc00122e46a0005608003370255c48004667eb4004ecce6100014080018d0f05c8808a085ee59000034808808049e700db848018082c4a10001748002080205f00e65080124b22ac003401d4840014080087100ed1c80be0800fa113b5a0802a3b0b4401fa0d7c18002809b491f000018801a0c29ec000a023f40001a103cf4009605ee200052080045d024c3c80bc080089f0045c480700953b2f00000c8006080017500b8c880740801d5d0021b0800650097400220801b9d098fa080a80324f0005c373f2807c008178ed001c088048452b0800260810e1d000bb480280827e9f00027c804a,
  0x377adc004213aa40002a0802d61007bac8028080047f00f5dc80148b9c3c001803ca040024b7d57c00b409671c0018b4bbb400041fbdec005008007bb01f1fc804c09af5c0014080026ba0d7ac807c0d6e2401d608090430001d883fc0440e00304081fba70000788072024b640006451cf80030080e7d70032588018084a1310000a880f80ddc48001e08007cd00f10480640800233012f84803c08003a9843dd4800c12cda40062080055d0172f0801214b94c000aafe438002c080049304238080160d806c0068034cf4001608001010160f880200805f470008688034085ffe30000308062080789700061c806a9b7408011c08005d100bda080e4082279900011884c2081b679000d04820a080319f0066808022106974000eba5420002e0800e8700b76c801808057d10114fc805a083455b0000608018044cd00002341c24001c,
  0x3353000028762030003e4812d4006a08075a10001e080fe0543d402160ef4b8002a0b7f3401f2080079f001f00826408035d50023c8810208c88c100002c8006433fe8007c08005e712e97080720b24ac000c080070900705c80442614b4001c08002e32254d480205091a4003408386770000fc801a08032cf000898801608006ad0b5674801201d8f8007208021d70893048030080e97b001254803e080010708002770d50f9001004f03800320dcce4005208007b54f6da0802a5412fc007e08006fd0d6dd0801810000b3a187a0803008001af44d78080c0bb4a00005001cf60008a08057130002a4803a0800eef0443b880a2d7937c05e403956c005e08011a7170010815004cef00020065c500042080642b001c94800c08100fd001e8c803a08010910f29a0800e12b71c0006082d22f00021880100800a61003ca8811466e31000780801a690099c0803e,
  0x800ffd019498800a14270400780800a990129b4800c04a55c00561117a0000a02b32c008602960000e24a3454052a1d8888012008018e5002dc881b60809ac70046ac80040802fd1015aec807e14d8280024080766f01ad30802c091bc8002a081c1ef000154808a3aabd00004080468d008bf8802408000c5080011b071761005c082fd1d000898800a02fea40020080040f030cc4801c080078d0033cc804e03330000d20802b4f005ae4806008005cb003d7480728885e8000c0f50a00048080013d0a7970818c0800e95001638816422609000ae08000a308006a1019e95001023c0f4055e080970d005c2880de16632c002a05392800020800a4900199c800605a898003c0800329024860800a0806bff000dd4806808172790004dc803a08e8d80006545d9c001e08015651d2ec0800c080013301f428800e075a24002460451400900802d890765048012,
  0x8001eb3b95708012d76b240024087d4c004e04e8d8002436a1200018087fd35000110806408aaea3000048800c680cd001d00800ed5007b508082080d3c00c008555a300012c8300080063d012f9c80060801e0700342080e00330200018080038f60f4908010080004306b8b0804a0800e2105e424803a085d25900007880d2100001f07fbfc800806f1040036106978000c081bfd10000b0800608043e1002404800c3df424001e08005bf5128d080e803ace00056025d8c00ac0830be9000264809e080032b05df20852c0835ce70000a880c801d0080030cde56800a20d639c011408000ad03d48c800a128fb8007a0b58dc00160a3c68001208008cb1506fc80060a5a68005403cae0007891845000380802c690473c0805e0800bc3002e4480f0088d10f00009c80489b354400a408007575a73048018468ba4004e080003b080035905d701000c,
  0x808af500113080700801a05072690802a080056519ec9c80366ab57000f008008ef003d508032183a7c00ac083013f00056480080800e7d0034fc80780258bc0144080009d07b8bc804c0802a7301b294803c1c66bc005c084bce5000064800a07aa30005a080057705d3cc80b408095bd0006cc81fe080024b00a48881580806ff70081688198462ae801d80800223a3456880b008008230d4d28801c08188c5000450807e081254b00105c800631de68002009c4b8002405c7a0000c5bbc3800360b15ec001004aed4008408005cf0110c481be08005d50f7138801e080348100088c801608001190cb610815c7d023802b208004cf39c0fc81bc0806a910071f4802a08259f100058880383be4a800b8070b18009c0803379047c708062080089b0146ec809008394bb0000448010040fa40036080086900426080060950f6700000c804a1634000030db1fa0006c08000f11c8718800c,
  0x2a064000103dcce0001ecb4a2c000e0800f0b144ab88034080430f0018608080038b6002021478f4025e08000653640e0808408000531b4068807808005cf05fc588014080187100848080d008011833fa4a0815006a74000429faf740072080127303e3e8804a080a29100271c8018146e0c00d008102fd0022748012080016701797080f6025e6c002c161e04003603bd20003c69f838003c253a300012c301cc005a127f280052080029300acec80260806f9d00156880a803ed5800720800fef0071e481ce08001674a1b788238080013d08002ab05f629007403dfc000160801aab0015cc800e08004450043b880780eae680022087a6330000848024080a1c30007ec8152080003d08000fb117939030c080401b00ed40801603a7f4001e05c6580006080008b02385c8012028d88009c080dd8700021080720804e0b000abc802a0800251006108800ea109240006,
  0x8016451274c480aa080001f08002e72ac471007c28ca2801be2d02e401540800943936174800278a1b000100801b7f00cff08036025e2400320800161529820810c0801e95011238803222ef5c0094080166d00285c800e08048590072a080520800b8d6956dc802c0874e1500016c80f00820f830000bc80e808002393ce66480f208001cf013550829e1a1dec00025f9410001008129e30000f0805008012b90234b0804e080889100acdc807c085cc4b000084803208134c3000748807006b53800603bc0b80126080f21d0001d481620800a7525b61882dc080035f022830806c038a48001408000df025ff0800408018c70076088014080a0c90004c0804e0526fc0016065e080006940f440020084a8730002bc80360800a6705cd40806022f60001d80809e6f000ab0812e080eccf000d04807e46796800180836f0d0000f880061d73ec000c0800a5701b05c800c080078b01c6dc81200801d5d069cf48006,
  0x8017e104152080361302e400020804ce102ae90809654d09400826138c000080218b000481cd4a0001c08000c501e3a8801a5d079400a001bb64005608000c108000c701d5d9008208001373f7cbc80262c1e98003ccb56000010084412b000060802c163eb8006615cc8c00dc08005815c0c4c81340807dbf00200c80720c88b8007e08025cf00212c8222080834d009a78841e080bdbb00069c8006080125f00ab3080240825d3f000078808608340e70000c480463213300006080fff10014648032080024100b36080520804f9100887480620277b80004097a10001a033824005e080158f060a80801208004b10071dc80bc0984f400120807705007f4080d80802e1900d1f080d00800509004050809e08016d901000480ae08362d50000e8800409c1b0000e08365c300028480700804f3f0179ac809c2db78401ac1a26fc00be08012fd006eb8809c08002dd04aa308006,
  0x801307290940801208093a700021c8018ceb5b400420617880018028bd8003c02064000080800c5f01f0308030088ce810000508016d5d584005008ed45100001c81000801ab10ba474837408008330151cc801c08001f7076ee4807a1af6f0000c80ed3800040801db3000cf0800c24556800a808dcb890000488036080024100bdfc801209bd4800080800905c70e288048080812f000578803a0800e7500144c80a4200dec001c08018a7013434805a0264300048080005902e500801a08063f50015bc821c0801b4f00155c8174213dc4005208003291171f8804e08004bd007b848036120600002c08005d102706880063d9e44005a082cd29000098800a080009502cdfc806008002f9114fcc8078080a5a3003ad4800e080008b11f6a8800408001d3032700804208024290adea4803805c83c004008051df0053f482b204588800260983cc002e080012502f88081ec080a31f0002588324,
  0x800e870054c08060080d17d002700802c080025101c438801202d974003a080d5f5000b70804a4a512400f6070b1002c2080057700dd94803208001b702378880180b69f800165eb6cc001808367c003808000890b1454800a29c2c8000e0806c5900049480280802f5101a46c802485eb34003e04e338002a08024d901639c81d410b0c400a2080004f03c99880a601b51c009005d63c026c0f172400966e8aa801c60823a1d000dbc8108b1837c004e083b80005c1525a8006a1a0bec003e0811357001478803a08000b30f2ff480421000265098b80809008001750172208014104ee800040800c9d0079b08012080cbd7001554804a083db8002884d158012808002b3114ba8824c16fcc000de04c25c014a0809bb100055081260c81e0700000483ba08001850ce8d0807061adf0001e08009590e2eb480120811a730014708018,
  0x3f18c000240c3858000c1f8060003608005fb0034a4800e08030ef0013a88004084d183000150801a29063c00240802ec300194c802208260450001b080f2041fb40160080513500057c80780800337d4edac801a6f6f3800640f4e00000e0601dc00e41d8c9c002a0801ab1000908806008047c30025d8802808083ed0004c8800608009f77b1e3c8026080019107a02084c204c0cc0226ad3c70005a044034000e050440004008017d50b6ac080060801d5d000b94805a0809203012180801208007e1004fa4802a0800ceb06e478806e08176f500023c80b40800edb01179481e0083f653000554800608022ed1385a880f431dd30004e08000c12a054c80120802dd30177f0801808085a50003608008369f50002434f8f8000aa63284000208002a5005a50801608024170019d4802a59b170004a511d5c004c01b144005690b0c8062e9578ac001e,
  0x8000e919ada8806208018c10c74d480d60800d3f07d1d8806c0800dd50e103080120d569c00182bebdc004a08000c1080ca88052097b6c0078080cd250015cc800222de300024031a6800064f49cc007e080000b17a20080f403913800081f6e88008a0b1d3c01200801edd002a34809a02a1800038b9e2100654d30b88000411ece000020e5bbc007c2e5ce400b40800f4319680c80b04768840100080028d1edb9c8020853334005a0a5fb8001e081f30300007480102124fc002a939108001847032800420b35ec00180800c4104af6480420800c5b00fe108036744b3400260814dc700069880340801639144f90801e080025912d44c801e02089800081a982800a608010bb005a0c805a0811a1d0002e880a4080c857001960804c147768021e0327440142801228032c0209b00058,
  0x4d2f800300802e3306ae78801806b1a80032080019908001f303d1750166ad76780012080002f11da14807a080042500428080fa507bdc00b60801f9702eca080be01b84c00c22c21600034cef65800680f206800f63cee84001c084b487000054800c4b9eac001e080002f08133080ae043d4c020c080c91100083c801027e784024e01b4c000947123c800380803a6304622880820ca3a40048080024b080076d00be8d007a080100f0045a0813c0842523000228805c08009ad58a2f0801e0805a3b00080c803408070570148a480d408008ef3210ac802208002510800277010561004a181c04003008d6ab300001480720abbb1d000008809ad590fc000608be25f00001880300802a650030d8802a0800ae500afd4801a08005d50898a0808e0812ec900041481a480b194015e2540c0042a99cf6c001814a5c4000208000e32744d8801008016b5031f38805a052a1c0066,
  0x803659000e4082e40800dd52d626880780806c8f001328804c10e810002c04b32800046fa530009c080044902aa3880e00a28b95000008802808052db00aa58803e0800593005254805e796fb000200800a932a4a90808ec1c0ec005a080634300e40082d208074b700050c8042080003508001bb05d2c90028036d080054db9f600008037c70019caf87380108064f98008c0aebb0000408009a31068a880022735b40042084a0ed0000a0802808000b385bab080860805d41002ec4833a2742f0001e080108529796c803601a8c80086482ec400460800e6b001ad0801a0800071080016101f3e50030019b740052180708011c08004b10d7720818008015c512152081c2080009da80c748082080037301cb78806616d814002604bd4000660800233015f74802e0802b3d0008e8804a08017f5295384817a0800161078490800c0291980054092c22f00001080160800d790039e48066,
  0x1093ec002601f3d8001c5e37d0009030117000600800427013170811c0fa448010e75fca403d6084c5a10000308060156210018808014210045e080340801f85006048801a9b6b1c000a1ec9900026048e84005408004ff00ba64800a77eed8002608000490a8994800a0800977003d68800c08039dd0006308002081562300037c808210fcc800b00800061082f28804826cff800ac080011b026b20819a0801b470e00d483000807dd50050fc804608003ad8d0d20800808033f100055081fe0800649002684801801fc7c000a4075b0004208dec4100003c8012080993100cee881a0080096b03b1b881180805d3d0024d8800e0800a990048048040080153d007fa4803008094e1002814804407bb6c000a08001a500bfa08054080b66f00ab48806263a1b40058080109d0881f480320a0ae00064080020908003970096490014080051b0053b0804c0801843014ef88032080035f00d1bc809a,
  0x7db04007845b56400b4402874001c0800119059bbc809009f534003c04772400f8080022301214c8460554e5c0066b08530006220f86401203568540016080003d049b60804a0a2d9c002209004ad000018801e195144015637eba0005c080db25001828805a01f00c0034124674006e0800e4b69f0708022080635f00528c802404e05400ea083356b0003f0800206b404005e0800b2914ae70802c080009da1ec78807c083e69500060080300800e590104a08078080f7310002d0804e0801145003c2480140bb1ab5000004820a080068302fb4881c2080909b001c84844a08003590800517006dc100460361bc0078080027704e7ec80060800f5b2ce7e88042050604002a08019ab0084608030080001108004090d2f01403608006651e9744806206c77000060683b4000a930cf0000e4aa25c002a072a400024d43ac80016080001f147b1c803c,
  0x80052f080085300378500100e7c3c006c60dc14005a0c3060001a04499c003408000fb26db1c815e0862baf00011882ac0be630009c150658019c08026530045c0806e080223900073c8028080170903ff3c803808012470320ec80f601f1c80018c5864800f45171a002426c046c0004080020b72bc04806008064db00be1480540801c8100b7548006080006104506080cc14d2880044082cf75000080805888ce30011608b444004808502db0000dc805e0810f33000a9880f00428b8002c08022db105a60837c8fa8b8000e0805aa3001a9c803c0556fc006ac4fa4000540801fbb001848807e080163907a88c804a08030d70045e8801e0800e57650e7c802209ffa80020c3d138004e0976ac015a080023901ad4881e808026350036b8803a08007bb06bea4800e01f438009a0800089080048104b985003cb3931c0024a68abc0026a15c180012,
  0x1f910004208010510011848004080009702250c8048133e0c000608001cf08002690511f9000c269d9000aa2f85c4001c080193302a60c802a01a790005c03d7c8002457a3f000588a4f20002a08044bf0005648054080015b0a31dc801e08314b300013880740800cb3001cc0803c0dad680022d77f2400120e3fa0001a080183b00d0cc8036051bc000240801433002c988004083d86d000090803215abec001001cac40006063360007408039bf01308880526cdaac03de0801c33000d3880060da2d400023c2dc801120808d710081fc8186440328019e19dcf402469f6ff000441246b800220800d550076bc8024080877f0005ac800e028ca000340803611037e188014067c900054153508003608018ad096cd48006033f70002a08003df01b544801208021c10af828803c0800449034cc08054080011501a1388006,
  0x217f800b0670948022c080771d00438080184ce450000e200bdc000c08049ab006874804608000c71319108026023cec048a08008f9502e90807a0809cf100386c803008163750002e4801208014d5018ef8802e0801c99000cb4801a0808eff00039881d80800c770387a88020080041b131f18801008001010fc468810408314e9000230801c307a580002081b979001cac801e0820c110003e8807604bb34003c0bcdb4003668a7f80048036d680036080080f02049c801e080005302d09082300837729000070805a08044d700230c80ac04284c0030059e8c03ec0da77400160554400014b6c0f800240800049090290800a0b3844008a080023900bda880380800fd3010e98803035a748001c02ca6000300801549165b40806008000470800101034501001e080b56700125480068f11c80062044ddc004886513c01f208001cf22af8080d20430dc05d6,
  0x2d3d4000a0800d130018608036080009d61a58c801a0801271024e0080160801bbf1e6e348014080b6b3002384806a080007145dea8802408011c54a7570809e0e092400060807b77004f18802e080224b000a2c8012b0b2180110203ff8000a080121d003bdc8036080062b0053b8802a0805c3902c4848026080007f04f41880ae215e24002808011a14b3ec480260522b0003c0b41b800283319680012082c35900068486120813dc9000180823ac21e1c004e030930002608070ed00025c80240800db702fdf4803c07bde400060807c80004080134303cf3080a415a088003408000f143b6608026080245f00070c80160800f17280fc88026020a64002408000fb08001af03741500c6080004708000b33c9a19002408058f90002c0802a0817b7f000a3c803008024290a40bc804008022db0009cc8008080040f02fd8c800a707268002c08000bf023fb080365e0d0c002e08024dd001c08802c08002dd00fc1080dc,
  0x80037300fa948034083694002a045b5800149e72b0001e01a31400165b37280006080051b03753c802a1c5a680024029d00006e8352c4002e080001f080016fa29559001812dcf8001ea1d054005451aefc02b423c2fc003a0803aa903a938804e080011908001670814d50002080017b053378809608383400280857619000084833208010933fd3d8800a80657400a221e70001703ab2e0001c08179e10001088096080457f04395c800c080389900dc8c80840bd3fc003e08016d31980a0801293601c008a081883b0005c8800a02fe2c005a1276e0000e080316d0004848054080026900a5f4803405de1c006e0804b3b0070a8801c08004c10031e0800c080045d0520088078693408004a778fcc00540826b7f0002d4803c2dd09c007008000532b823480bc0bf0c1300000481145c46ac014e080096b2dce888368080092b00219881c2,
  0x2ccd000a20807e2b0021b480d20800d2b001de8803c08ae4fd000030801e08039a7002ebc800e08088ed0013b88048080061f010dd8807c0801b550298508018080a5e30070e0807e080109302582480e408112b1000264808c4590f4001601bf78009c08003710596a082e80807dfb0135f0838a08000a7021624801e20ea4000200813edd00170080b40800b4700a318801008002dd2115a8805c6d09c0002a08025cd008e64808a0386a8010202183c00a2080020b032690804608331e500021c80080800283054404802a28ae60007008003b9086940803e08080f50009dc80182effac000408000fb0800185013195000206b3d800e208000ad08001610e45ad002a080127936cd50804402069800040805c0f002be0802c0807bef0007888060080a0df0047d88042039a1c005a0881a6300005081260804e3d002cb4829a080f599005b9081b646aef4014a043f7000640800dab001758803c080061f5fc1f0804a05b7440024,
  0x806917001d8c809405208c005c08026d5001864818008011f5192fd4836c100e34001045f18c00a20f1ad0002406c8880018080248504e618803e07837c011e0804393002b20803c080181300f25880200815f79001a98800a7cccbc000808001150397c480220800683075180804a0892e4000a028a8800206a4b180040080300d0a2df8800606b81401020815d570028388200080038b1b97e8802208003d791ca64801a03511000120894b2b00001c80dc08033a30195fc80fe68f578003a08000e903744c8018080453100048c803c08012b909d11c8062125fc80084025a5002fe1b83ac02420799d00054019d78004606ec4c00080800053080045d042695002a080d43300018880340828607000210800e080452b00209c8022080210d000b108024080298700f01880060802d49000624801a0814cfb00011880303b7ed8003c0c4250001602ce5c002a,
  0x80059300786080a2080023b080064100d59d01dc0e863400c04e49240030080263b002c74801608089f5004968807a080033d025874800477bd4c0048036e340014080074b01223c80220801aab190b608086087572b00004c81f8045d540046083fd3900013880600800977310ed880a40f49d0004c11e3080006074094009c7e3dbc01260808563000228819408059e90098c080040801c81089b08800c0805f3b000720803008008e1195840801e080a8c700069c81100801d9500149c8006679b9800180800409007888809c0e899001420803ab7066534825a080f6970001e8801008003472103188002080dab3002aa480821415d00006082e5e90002c48066081e911000ca8803073ab9800320fc3f40084080090518a5c4805a080096b014cf8800c080131912cb20802a080040fb79b5480a607620000e40800151228bb881b8062c4800fc3ea85000220801337003aec801e095ab890000308032,
  0x1796e800540800ef911367080060800a85008a0c802608027ef0707a880420bfba3b00000480220806dcd00657081920804f85001dc480e00800dcd00130c802208030c701d0e8803876d84800961d4ecc0012081378d003248820808064430058c8803c24624000920802e79001774801e3126a000cc08003d701ac388052080007f1435448216140d18000e0381ec001c180000d179c4c803008010030c8d6c80240802a73001104801e080010703f5408014608878003c08c560003a068f94018e0803fad00041081c208001fd03aad481900801c19027e34800236d4d8001e0bdab40006094032300002080420d26bc00180a348c007e4fdb3000402b8b700084074ec8025a0428bc0016022cf800e60ebcf4005402aa0400660800b6f01b4b8801c080044901ee708050337c100046080065b0036e4807808013430d3e9c807209ddd00078,
  0x8ae1070000b080540532580072080263f003db4807808014a105d13480282200bc002a0a2bd000260800da30018648012502940019c43a4d80012080004f080051104e7150036111be8006208007cd015dfc81d408002a5013bdc849e0800125080027700f791002ea6bad4000c16812c0054080157f000f9c800808004b1007eac80460c5a480012080738d002bd4802c021f4c0120081dc41000194802a080286703db988004080454100600080c80f22f000283745e000061fa73c004e08002810295f88008714d78013e09bc2c00160800059080038b0279c10018084bb710000908018080079f022c20803289341c00400654840060080051704c7dc8036080060d009990809c191598003c08002bd0628208032080179f0e5924801e0dfa0005740800dc9001fc8803808042850024b8801c159c90006808003c73b6060801c080b0e90001688018081fcdb001458801e038cdc0042,
  0x8039bf00b73080380800611005a80806008001670d0fc0804e080008365e6c480b410c75400ac0802cef015a2c80c8080873500d55c811208005f3007d7080c8080539900aa20806008009fd2d0820801c021588005008006df0060c8818a080841100020480de0800e71033828804a0806809010f948060c55eac00106fa55400480803e2f03399c80b6192c080058080235100553880240671d000680d9b8000e408d83800a026068803480803ee100205881f4027b00001201b2e4005232ec68002c0f152000040b0a4800180804eb300ed48801e2b4ebc00080719bc003a39ba1800020913fc010608011a5003858800208006f7146a44801e080220901fa988018132f88008e0507e4006208012cd00a058828208004633f41d4801c08002510630b48036080020b094fe080bc32903800040802c5700336080120c0ec4001e115b000098,
  0x11c66401b812e8dc009601bc38019e080006748b5c4828e025ac0014a04ea6c00de0802b8d00389080a208047c301694c802a03c8080058080160904cbd8800604638c00ba0812509002f88802c07e9b0007c0804780042024384000602d9a800900806989013188801a178ed40022080042d05f8b080240801ab1002808801e0816d77002874801a08006410039f8800437db500018080317300054080720828fc70003b4805621fb9000104549b000300819fd3000090800637830c002408755c3000084810a08003a9040ad8810c08004e10965d0800c08001a300e718802a02b83c002a08037d500c6f08038185d80000c080122902a9288136432b1c00840816b7d00090c806008008217d25e4806c02edf4048808029830058cc80dc43eccc000e0858229000248800a020afc004e1ac868002a0800641ae731480120800335078ff08030,
  0x80031d0800551004fbd010860ed540036d4257801fa46c754000408029bf02a9e4802a0968880012080614b003894803e24ecc80006080fe7b0006a4803a294af800540608a0000802dcd00018080051b004be08012051bcc00480800eed002054800a08fd2fd0000188078081192300100881580800cf104c628802e10860c006e2aca00002808023e3000bd0801e04067400320800ce50017b0804c0848fb900007880e05cd268051008010bb009998807608022b70031bc81b0080962f0001a48186080044943bfc0805a080009587963c80840801ad700168c80027b7b8000300809497002aa0800a080016f01149c805604e2e0006008004c70048a0801c08005cb008928803001c72800680800161053fa8803602d1ac0090080013700d2c48006056da00022096267900000c805a080bc83000198803008021c1000f788020082e88f000658800a90de84003221f71000ee,
  0x8004fd04c59880100800823c20bc8800808029d5012518802408046df012ad0804c6818e8000c08001f33d7040c05002f860004209677b900002c80180bc91c900000480a202fd68007205b8ac00b40800b93243d8480f479b26403f8087a3c50000c4802e0800841002d188062b0be1c0034080001d080003d7622f5001a0b96180058763218002a07667400c808180550007e480a8032c3c01744bb914000c0802d4900054480241d512c00220b6388005c113f60002421c84800e421dd3000480800d8b63d300809a02a3e400360800ddb010b6080780801ead035eb0802006b1700046ad2884002a04689001280801087006500844e083d2530004ec80360800517009318800803cc8800340800529006a80801e080e7550002ac80260801223004ef880469b3a3c00128fe788000e13fb4400760ac14000620803ba500175c8004,
  0x87316b00006080560800a630266cc803099bf5405282d012401960c27d8000209f1e8d000014800408008bf0660cc809020ac84006608007e1082e60800e29cf3c0010081526300182480d20800043080005304d581002c0800b11001f48802e13b7bc000e080077905daf0801c03f5b8010a080043f59767480cc08033a300048480d004347c000811177c004cb6e40400ce457478009408037df00594083d40800ac1028588823208002ef0063248090086a77b000024807e3bc5680030121d28000e01c1fc00060805d1300029080241fe128001c0803ebf047a308008080300d000c8080220833811000084801a0800167015928806c6dbc70007c103158000271860400060282f80076733be40078081136500066c80fe0800115080013308585101d4316a7801a208010c10056c48006080130d0017b8818002e458013208001cd48050481d408024cd00507c80f2,
  0x104e14002608092bf0002a88022042b04006ec3bb88004c080102516c560804e080111503cb94802a0ca3500018080010d18708080120751ec00480fae54001a080f2bd0014c880043811b0001e2647bc000608002e300ac088078020c88008a01b984029012a3c4007e0803d2d04f268807808006a1002b48800a0800ceb1f2c3c8018080c56f00075c8008080020b0259b4801c0833d9f00030c80320806d6100110880640800cf7055c80830e0221240184080021d0104dc80c251ad7801da056b7c002ab8beb00058080074b0d5c60801e08031a9012774801a0800cb9043910805e080487900e0ac803e080014b116bd8807c02568000300800da3002160804208006492fd8c4801e0801aff0298e080480801039329d30800c080729501a9b8801e08a24c0044d4f3140040049cbc0164080166f06460480b401ca0c009408015c12d1f74801808006bb00555c8006,
  0x47d0400a00802881002a84806002a36c0024080007f0664bc801e08972c70000608006397614006c08014590999fc8066080089b00e1f080bc080406101ea5881d2080121f04aa0c8132080c941002a3081040800065045268804e02110c00520842ea100007881080353e800080405e8000a08368ab0002f48038ba00bc000408009a959bf44801a08327d70000688024631a80001c02a798001e080033d3cd02c8002828f080058b1a398016808003f5006858822808018710009a8808604cc64004208e13800400801da700b628800c080fb1b0008708158080269f04b0e080c6080201b0aab64813829a01c013e034f1800ba033b54000a0802da107bae0803e06da24001c08016d9001ecc80680822147000094811e08001391be520803c043608000c022bf0004873908000143b0e18001ea803d402a408003730f7ca48014ad1e8c0004,
  0x8119890004808144080074501b3a881c8080059f09dcf88008cff568003c0800c11099920802a080179b004cfc805408001af75b3bc81ae086c1cf0001f880925dc4cc00f408004b104659c8084080410900d0d4800811360c00d60805fc500058880322bc70c011808276400560815a210010288036080116f003a3c8010954834006e05a490000a0800a97002c0480660800cbb003750803e13b844006a0748200128080015b080016f031e51002e02ff1c00508e79fc00660808c7b00f958801c080e0d70071708116c8b64c00d20802d71000c4080ae0804c8d016f8481685a2d2c0222080092b541130807817e460003465d768006608137fb003ce480620807dbd00e5d8803008b63450000b8800c080715100299080b8100001dc3cd80803c08178c90001088006080db25000e4c800c081b27d00156c80080a21fc00de08003290421e881b60de1ac004008088670002f4801208004fd39b8088032,
  0xa5ddd800722642a4024412ac4401100807baf00031c801008058b5007134806c0800175080019103f1d5007e01f698017a08016970313ec84bc5c2b6c0014080014b08003d70130fd005802dc0c00bc0800313009d6c800c096fbc000a080009508000f11384b1000c46a178000e0801ef7045f14802408008510082fc8004080b0ed00735c802019a65400120801a21013108800c1b49f0002808001fd0c198080e408016e50013f8803208596d5000034818a08022f70039c0822e0b9dfc0120080079f202e54803e7efe78005802b158003c08021b5046200808c0800a21002a8880180804c1b000418801e19b03400ee080531d000960827e0eb51c0022038b200092080a5a3004834802a0800f0b41cb4881180801163025788803e80fcfc002a080abfb00a018800a0800b7b014274800802e444013c080152b006564802008003370ebeec81060806f1101500080aa166ab4000abb0e48000c,
  0x807f39004ac8807845e57800043d6c50002008000c708521080401aa7b001e208127fd0007948066080434f0007408064080050303ded880480800ddb016068801e23dec400240801afb00137480080801b9d00091c8028080026577e7f480540800853b467a4802008070ff001754813c0800e7507e39c80500b0e640048505174000c0ea19c000401a10c002c0804be901251480520800407019cc881a0026db803b80800e271e9e88801489a3800010082731d00006080600803373002520802401d1780002db896c000c080352d01213480f05be1c4030008018431c076c80060802d65001fd0803606661c002815603c001e080543b0040f880300bfce800120800ce305c964803e0822cc1000488800c052cc0005215bfdc004a77c968002808016eb00a4b8802a1000007b6349c802008000b308001f30600ed00420800067141f208004090594f0000188024082fb0008c,
  0x1c60c004cafe27c000c080249b01e51c806280cf0000300800de703fda0802a0801549015784800a082f8cf000258805a080ef450008ac80300801c2d0234e4807408b89b500001c811808002f502b4048234080bacb0004bc84e8c962e4015c08012c12ad4a48024080682d0003dc8016578118005408016cf012600801e080de610051fc801e0800287042078801408007d3022ae08022205884005c08000430812cc8030080424300da8c8004080817f000a5c8050081cd41001afc802e0800359013500800e0803413001b1480060801a4d010598807c0fafe000f801bdf000b21000017dae7acc0565aa2e000360e284400280885b37000054802a08017cb030cf0809610b24c009006eae400503bb3cc00061806c8012040f298009a396954007e0809215001a88803e08054eb0018ec852c08052c900051c8012080017f14ec5080120bf694000e5809f0000a08017e1001fd4804a,
  0x2ea0c01780930c5d00000c828a080043f064b708054bcdcf800160802a13003714805a08001c92f18b880144ba1e0001cbcc568004208190930004a480120801a89008b80803e08007c3038854804e08069df000f688082080110504aff4803e0700780028141528017c080008b08001190360e100067821ac001e027088006408072d7012ed0802c11d308004608078ad00d6a48056080016f01270080d008000fb111ba0801802847002be03fb94004414fdec00460800a3d0056a083b4050a780002098204005a080025108ee8080420998e4001e08533410000408046080033d00ec648078080db1100777c80d80812d250004bc81760805f7b0106188048080026907dd9880540801b05000850805408083650045c880420802b3d00745c8042c82e4000120d10d40024080189b00524c8030202ba4002e0811d3b001ae8801a08016eb001744801208327bf0005c08034094dbad0000188032,
  0x620ac002a059fe800800801511001b08800c0814db5000110802e08003290064bc8050034bec00483b653c00120803f0b002380800c08009e3012cc8803008277d90003f8805e0804c07041d5480d2142758001208040b704a1b4800808000710216f4805440ef94001008003e5016524804a0800d0100119880524bba24001409260df0000348030080bdcd008074809c1325b4012605d7e800d804b26806600801c3d018a88805e0837f7f00005480180809d3d000894803cd247dc003c0865abb00017480020801da500a20880040b54d0001207a9dc00020b4338003c136270002e08170e70000b48054080065501b6cc802c3caa74002a0f2bc0008e501ec40044080011b5194c48058080099b2785d480f20812ca1001798805202bb0c000208001eb14242080587da3300030080142f1be310803608001af0548dc80c80230d401b4087798d0000b481ac,
  0x80374903592c8030080428300410c80782f1cac000a0800be1004f08802406d680006008040df01b0c0801801ef30002a08005cf242304800208091ed00137880120815511000dfc806c02ae8c004c032214004408564d10001848084080341b003e14801006336c003627b688002c2a25f000520801f49010284805c08043a900634480de0801d2102976884cc08013ed056e8081e8080018d080025100bef1019808036b900538080220813faf0011ac804e08002a53bb32080ae367dac002c0801cf9004d0c800a080357100b778800c029040001e080009704dbd4800c0801aad00acec80b6080017f0c6a0080103fdc20000829bf7000163ac9ec000e08002f908003d700e0f900be0800ec300a5e4802c080003d0cce14801e25bb18000a133a7c005c0bfa04000a072df8001e0c3e4c005c20cb7c0010b98dac00688be4ac00340fdaf40330035f340528,
  0x8001cf02447c81b4080c0ef0075e483ae08000ad838500803001b4e0000e08019310979fc8060080011b01b1ac8198630a04000a059280003e0800107011b34802a6c301000784657c000ba083f03b00007480249891c4000a08000e301ab50804e0354cc009e696068007c0808ec7000ae0807408038c90031d8807001b9480032080040f01ec4c803a08017e908b380806232d9dc042a0ed2b800140bd7c0002201e3cc000c0af71c002c9c19dc002e0800ab5013fb080260abfac000a080076114e170801a08016930eb82c801e080021d43fbe0801c08003a106352880c86623180024a4e67000fc080005308002c507a009001c093420002430b598000e08023530040648034033fcc002a08081df00e70080140800e57014458800a0800f29008b148020080009504d2648046080060700cd38810e0800283111bac833e08020e3007d20823e0833e1500059481dc,
  0x7bc2cc001208000e502cf78804808026b3002d58804642f3fc00086929d40016080010d0698a0801a080062300b554800409db8cb00000c8024284a9c003649c1d000d210a0340074062b24003a0800115027c3080fe08003d100d6cc800a36a86000f808003b300b63080a8083f96500052080fa0800d8d00c894802008002cf1bdab480a86b7c740214080011529c3f4803e97c658012003f8180028080539500e80881b80389c800a01996c80066080445101949480960804801001bc08002177b84001c04a8ec005a7cb2700030c57e70003c46408800720801e2f0df02c809e0807e79005888809602a44c0178021fb4014044435c00060af090001c080692f000558801e0420b400320804bf1020f68805828ea380014080006502cb0080340800b570023588060080058f782748800e0801a9304b05c806408002f5259b548098,
  0x325098011456b1700018163bc0003803ef30000401a7780042084171f00003c800cc2fab400fc01a0640018080142f006fb48038080022d25372c80a0080015d011c04800e100023303954880180826749000788801208004c73fa9e4805e031398004a2bdd6400a601d688009c080067f0b8a10802cd2ba3800300418a8003c080015d087ca086e808005c9111750809608000b50b598c80500800c113d115c80a2082342b000b0080160852a2d0000848030170694000c082033500017480623739e800960801807003a9c8010084c39900024c800205e76800cc0800557a46d1080183d8e800004080cfb5000a3880200800e7d01c268803a080048b018e4c800c1c4c0400aa0b0198003c52afe00028080820900d9b080560800047080494805a08000df043df0800407cc08007e08292550000b48264b4bfac052a159950001c080187f040b48803e,
  0x1c06800f6054444004a0800acf001708805402e6c000d008001e757b520800808068b100ef908004d33278003008004090390a880320de2240054080035506a58c80280805dd300d4dc8128080033d73f4ec81060808f530009f0803c08006d303f9d88192a71864000e080035f0cea388078080ab730015588178067a28017a3c86ac00740801a11003724805a2d17780040080041b609b588098080e7050029088040080344500f408804a23d01c01000d24bc01dc11828c00820800eef006d08803c02e05000a80805b1f000a808026082da430009ec801e026188007808f8bbb000028807c08062d500057080e60802e7f00094480909c22c4001e0803925007018800a080417b00678c800655fd28008c08008e112b5908036047024008e34dd4800aa0800c8908c44c823823b14c0144080183502c7848008196d9c0048080ec290010b480240807225000484802e,
  0x8033a10084f0807e080037303d824809e09f96800f4362d9001e00f12f002d034e0f0002013a050042a820794000c0800de706f96c802632e088002a0482bc001669d6c800b4080009503d7d0805a4fd1cc000884e8cc000c08f5a5300002c8018080038f005f5c801e198c68003c0800aab3ac31080421597b4000a427de8000e60d28c00ba1a7de8000608002e71f1f44808a0b73f80054177200006c1b1e0800180203a800c402b2f000020800a99001d8480160531c000120aaa8400265d56b00004080061701fea8801e0470ac0012080002b0800151b70d090066082d6401340d1b7c033608015c505fc1881200234e800340830dff000060800eaf76bc002e080069dcb18e88072080043f2f5a4c8032080b2bd006020800408009fd31a4d88024080008308001010293d100aa08000e308000fb131d1501ea,
  0x800f0d03f8a08114080c365000ee882423f098c03ee0800851119e68804215a974000807245400243b371400cc172964004e01fec8000a080025f01a70c80a208005d103ec70801408032ad003308801608c3c4006225e458000a08006fd052d4c806208016930de08080c075fe00001c08000c108002e702c71900500800a81447e3880160801e1708085c80b6029a50003a080059504f1ac801a08000950968a8803c085869f000110801e080471700239c80700852cb700038482660843aef000128819e080111500338c841408008f9001fb480a2080362307c160805e0802b6d02517c8018435bc40032080069d014510806022dff0006608065a500076c800c080009d1a114c804c7e96b4004208003e50b92b0801e05082c0006080006d08007d30371b9003c08000e9022dd0800c0465d800804b30e8001c08002a108003130063c10006080230300138c803208116770005b0802e080280d0ccccc8018087388b000054805a,
  0x8022750331108066080014b1d4fa4803c055a2c002208ec13b000018804808069b5000bb8803208000e9080044304d7750072024e3000060805e27000e24801c08063d90054b4804a08038dd01b30881f002752800d408024df07df5080340803ae5005b3880480800cb50119288032080615700b9e48010080e983000a14814a08005cf1f20c0802a08037f70004a4805c0800ae5006d0c80d6107a780086088fde900002c80241a2db4003c298b5c00160ad25001b00804d2f000630808c0801d99003bf8807e18bda4007c080116300135c80560808ab30002488064080051b01a43082fc6fb5e8005a1c489400700567cc004e08000b5074d78800808006df09a9488018080127103cad880e4095c00006a04b534007a17fcc8000408041f900bbb0806207da34001005bc74002004773400ea082c71f000128800a407a240006080063d00ddb8801e0800d0312896480c2c598a8007c,
  0x80085f0039608014080358f032828800665818c00640800d8d0123cc808a080035b7c6ad0802a09c23400082051cc00480d1524000c08005d107aa7c803008002d7008d2c805e12f468004e0802e93004b9c80bc58c1cc000408005f30a84d48126080486d020f4081ee08894c01fc08000c70b8f7481e20a3d0802b8080028109b67880220807d090002c48026080753d001fb88018318c9801004fdd7800500803cdd002788800a08007c303e9f4802a01fa7000240804b59000738800e08003a100522480120677c8005e0b47d4001a571d18007008001073c6378805a056fc400420800f671b9d20808408177b30001688120d5e4d801221e881c0048080fc73000a3c80fa146c7000321ea3340126080074f4bbc6081c0080043f1d2620834a0f506c00580802e1900986480122a631800540228900006064884003c0802c9f0223bc803e,
  0x577f44007801d76c005c1b5e64002255789801c408004e1018790816204994c006c08803c02b83bf5b400180bd3c7f00000480280800617359d9c8026080029505afc880360801357000d4c8004067cbc003c078594003e08007c9028870806407e1f8000c0453f0001a080aa1500166480480801ff3001b9480460583e0022a08982bb00004c80760227a000480800737023d908030085bb5f000090806008009d9021ab080380e02c000280803f670009f0815c08006a1049f38828208024f701a55c803803a444039001ba340012080727f000500802a0811827001544805217404800380bf6f80028080011901e8e8800e5de0a4000648c1a0000a08208a3000c6c8002d02e0800640803ffd003cc0811608001f30123f4800c0f9244001604f41000383c0aa00018080041b00df10802208009eb01d60480023366e80004,
  0x2c4b8004e08073f3003214816c0800ed100105c80a4080285d0005ec800461a2d4000214a53000043d46e80066304f440036080229f0060308038080010711f080807802ebd0002a08049b500059c808e063ea002f4127ed800ae04f3a4006c,
]

theorem S0 : RSFrame.seg 52065133000000 52065133997312 0x410400000110500114010514100004414414514414504104010510510514414104104000504404100404514100414504110110114500011051510504545504450100550414015151450455555451554504555554555454555515055555455555555554515451554555555555555554555555515555555555455555555555555554515515555455555515555555555555555555555555515555555555555551555555554515555455555555555555551555555555555555555555555555555555555555555555555554555555555555555555555555545555555555555555554555555551555555555455515555555555555555555555555455515555555555555555551555555555515555544555555555555550551555555555555555455555555555551555555555555555555555555555555555555551555555555555555555555515555555555555555555555555555455555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065132991808 0x0 D0 7513 = true := by decide +kernel

theorem F : RSFrame.finOK 52065133000000 52065134000000 52065133997312 0x410400000110500114010514100004414414514414504104010510510514414104104000504404100404514100414504110110114500011051510504545504450100550414015151450455555451554504555554555454555515055555455555555554515451554555555555555554555555515555555555455555555555555554515515555455555515555555555555555555555555515555555555555551555555554515555455555555555555551555555555555555555555555555555555555555555555555554555555555555555555555555545555555555555555554555555551555555555455515555555555555555555555555455515555555555555555551555555555515555544555555555555550551555555555555555455555555555551555555555555555555555555555555555555551555555555555555555555515555555555555555555555555555455555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065133 * 1000000 ≤ n → n < 52065134 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065133000000 52065132991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065133 <= b) (hhi : b < 52065134) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065133 52065134 RSData.cov b hb hlo hhi
