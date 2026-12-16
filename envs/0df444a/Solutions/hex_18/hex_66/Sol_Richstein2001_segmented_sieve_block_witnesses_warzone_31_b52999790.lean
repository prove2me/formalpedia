-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_31_b52999790
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T17:56:59.015649+00:00
-- url     : https://prove2.me/submissions/d50df44c-eee5-4641-8811-772da3294d06

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999790. Every even n in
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
  0x807883000d2c805001bbe4000408010fd0013d480122234b8007807be58003008105e30003d88006080328d05be9c801803fbac0038929e94002887fc54004e08025e10183f08044043648004008008e900ac6880060909e1700003c800e08012730030808018043f10002808003a90189008054021b5800f608002e70fbf4c80b00405d4000408013af02622c802c0803afd016a9c81d8026c7c06a83d78d4005c080022d01d2f480400800269803e7480246f26c400660802f45000f608038673a30002208e14c001a080378d000428802e44a50400e6034c30000602f7ec00d0080eacb000a2c8068080b5a30023848078224cbc000c08118fd001dd4801e08005ab0426b08010080348b02c790804404a408002a1f46cc004608004cf347cb8803008075b901a4d8802aab3dbc004a021c40001e01bd54005408008236bae5c95f2,
  0x3f0c10002a08020650021ac8048071104001c08005990880a4800808b2ed90000c4802808059210012e480140d76ec002208030950221b8804208008270980f4801408029030406c48022080014b122b9880240823b610000908014082bc51000368818a28e954003821a84c0004080665b01067480020859a7f0002c8806a12546c0032b51e4000ca08002b339567c82000800bb900307485c4095a4c000a0801ec7020c10806c999f48003c0800ed50015c0802a1d1c6c00020834e670000b8801c0ec4f000026bdb3c001c3cf294004a080ec6900056080400800a810e71e0805a080048b0979a48014047b24000a080314b034290803233544c003408172f100012c802c01ff840028080215b041c0480ba111b88006c326d30005c0803173001b0880d20876a4030c23c86405f408188290014848030084f07f00005c80060801ad51762a8802808000c708e728805a,
  0x8007cd073728804e080187f22941c800c09705e100000c807408003ad00cb148016080001308003470fff01002c4305c8003608228c5000f348010bd1f44000eaccc0000040923395000018803c080006d08000fb0de181004e0801777001a04805a0805fe3001ef080260804c9300554c802228716000300801a1102454080a4080277f0a2ae880180800d01021ec8804808032c90064288058081ac8001808024190eb968801e08000e5080015d160585003c023fc4003208016d9000f408094d05b8800320802b97001acc80220802e7f0011708012045fcc002409684f3000024806005de3400900a99ced00000c80360800cb3023718801e08026f5013d64801253590800c00800049080065b0337f9015c05e92005fc080015b07fb08807e080146f003344800a022b1800240802bcd0b7810801e1eb5d4000e086ad7d0000e880240f121000780801b6b03484080d246809400968c0cb000068cac1c0066080003504bab88024,
  0x41e648005a02374c02f808051df005a5480240817795001944806808009ef0b50dc803408002abce1edc8012083d9e7000090801208182930000b4803202168800b808017f500a7e8807402bbb0023e0c3a440050080a27d000824814808079f700d31480380800a9701e05c81ba080e0030001e0802a08003c72003348020080041904339c8010080422902b584801293b98800182609b800080800a75008098801210781c002a09853000cc346648000a15747c057808269bd00016c80a60808b1300025881803c3798000608058b501fd4c800e080279b0031c0807e0806e7700535c800a0cfd5000200a245e50000108046080094d0027fc801e2cc538006012ed48001401e2c000484a44d0001e0801c1305f2e4802a095564b00002080ac4079b8006c2cee9000f2a8ec4400e40801319040ef484740ed69402e20803d2100381880700cc0480078,
  0x3685a0007e080374f000724805aa96e50003a111594006078f7a4000e0453e0001e081d1e3000e8c8030082c0170000dc80121291a0000a4a2d04007803b49c00c867a80c0202090e88006c048b70002c081279f0000f880a608006cd002db4801808001cd0dc9bc80066632d0006e080085d3a3b948048759854003a3237f0006e0933c93000014852608005290169988072259e54003c12045c000626d9600024080078b001f08800e2081ec00180434ec002e01ef900024080167500646880262032dc005a0800fad0062c880ee088623700012c8026080006b029a80808e080009d4f7cac80020812193000160801c080011b047ce8806e08385b100008c81260800c110b8a0080a60cdadc000e080860f000868800408002e7058d10809c030d3800ce03efe40154080014b028f14801e2a7c68000808193970003b88018,
  0x804369000424800a0800641806ad8801808000b3080010118f40900080800d6900332880100819f750007c8802436ee20003c0800119080028d0147d900380801b3708c7088016080004708003a111dc25001e01e1b0004208075f500282c802402700c001a08020b10d45d08034080b7f500595880a2081647500093c80c205b2e000a0087426900006081aa1a45f4000e0810ca3000250801008054e9003bd0803208001d3034e1481540800ac10043d482cc338e0c001e0739100004023a1800c80809fdf0002d880060381bc009a089b5990000488036080188505bc44800e073f1000640910795000018805c60aeb0018a0801b59133c14809ca563840068182434005e4ec82800146179f0004808027b300d5808006076d2c00468921280008288a2800040800137181590800229701400d6044d60002008002ef0136a0807216bed400a6080030117ddb0816251636c0446,
  0x8002a50c4d70801808040db0048c0800c080fadf002cb88012081c3ed0016a4801a08137c300025080be02e8e400c20b4c1000c008000c70800125058c9100220800da3046df4803893544c002e10000111b8dc0800849943000520800c310050dc800c080033700ce64803e080110500201880cc0800925040960801e08183b30007848150083714100005c81c0027e64006c4e8c3400e408006a10135e4807e0800c5b0044b881d608033a3013904828e08009a97a516080160800095243dbc8072080d279000210801202cbd4005c080244d000d3c801209a138b0000108030080068508f4d0803c080100322c1a880523833c4008a180d8000901a2320004a149e4c00a00ab1a400ce08004a903ee3082c40800a97083cf8801c080015b06d830802a0852123000054803c08637d50001148006cc8b68005408006b915c9f080382be74001000800fa71e15c0814008005cb1a44c081c21d41e40198080341b0004648198,
  0x80534500073880440ad260000c080130d019a4880181af878003617b4b400421d8bb8002e080035505ecbc804408161e70005748106322428001a0800f2500da8480960800b57004768814e18aa3402a60804d51031110800808163d9000e6080520804327021654803807e6ec007208022e11238c8802801ced8000c81b1000074080e2ff0033b8801e022f9c0046080f0f70002d0805c351d48004c03420000fc462828006607a1b4005c58872400a60800e95016008801808010911476a8809cae64b000480800047080015b6c27c1007e3c94bc00e0080010d0514c4801e0805f7b00b188800608067ab001bc4800492916c0002080329f00f6d0802408002d72caf38803c0800c41015310803c06042800302aa9a8009608000e5080035b01125500a009cb2ff00000c8222087ed6700004884e2081546f0035748018b206dc0048034e040036166ce80004,
  0x305310007408004eb038c088004080090702cb20800227370c0046082c20d0007b08024080a28b000348817a1b5694003e822698043c08028f70827a0809e0802afb0037fc801e155e58004e0800ddb26d4dc80280761c4009608001991707f0807808000c7023460820c080a03f00c298801894d168000a6236ac002c080006b0489ac80460801ff3050e208014248e2800340ef13000260818ba1000464803a1dea70000c05a2b8003e06b3cc00ea080030118bd08808e0806901005ab48152082801f000098809a080a7ed00048c801408028610bf35c82fe08012cd1f71f0812c08017770192188006080071300699c8054083acab0000e4800c080f0bb0005dc8036080d3a5000540801a08ee0400700fe2bc00801759e40022081832f0004c8802617848400880b8c7400021f8f880022143dfc006c04e18c00f2020b58013008ed8450000488060,
  0xd7ae001b4082f6db000738860e08005f301adac8024d6e1840024080051b37a03c806404d6ac00e00800335238634802208002230231008060080032b0138c080060800827005ba4801e7f12c800080236080070029ce8003608030c703ecdc80ce08004a333d100800a0800d0300c1d480182dbd6c0044080384b00539c8034080045d0058448038414a240004081cd93000dec802608001c9047308804808291f100005880280a000800380802c770569c8817e08099fb00f9fc800c20c7e400600805d7900da34814c08493a50003c4829408009e30ea76c830012a08401260800b8d721ef8806a024c0c00320231e00030a5e140001008000ad06d0e0800e04c6c4002e0800095080042d018e290006ab4b5400264ef710004001c350001ad5bb04000a20ca18001e18f9cc000c58686c0096080003d0cfdc880840802881004200806008044ad029ac08018,
  0xc218c002a0a309cf000010804c0801693003fd8807a6a63dc0052ca980000020806f6500f274801c13ba44002686b988000a0800e2129bfbc80120b3340014c08026c900b1f880ac05a6f0000c08002957ad828808005b28800886b9f88010807cbd800c8080344501d4588084103480003008004c7008c60803a0800199015d7480ae033f30005a080dc9d00020480e0080240b06f814809a080020b0a38a8828a08d28c008a109280017ad4278c01060801087220380807208002ab2dbe74805008841cd00002c80060801231000eb0800a0db2f4001e0805e390041a08050080006d0ac300803488837800126adfc4003e08010bb034078801005bf3800480800053337f9880500800aab006ec8801616905c0050082057500070c803408015cd0cc75c805010ddac00064b66f8000a082ee850001a4801808127b70018b480620801ae300944080f0,
  0x21fd0001008000bf077610804408002f50800425012719004608092e700039c80300802d4d001fa480f8b53e44002a0b02e8006404821000860800c5b49151c804008004b1008c04800c0934a4006c0c096c000649e9d80060080172701a1a8802c51bd700118080003b0800043474541001a127064001e0808a4100041080460800af102295c806608cb3470000188008033478001c03b430000c57cb28004aa0f4a400229f57c0000c08016d3003408804e0874bc00180361ec00260804c610014f0803a49d46c002a0800aa90018d8802c080055d1f5910804c142788009008122270006788042080043f3c0b7c80cc0801e490047dc80c2080115920aab880e816eb58008408000250df2c081c4961bb8023e08045d9001584810a09183800f0039548013c0800371004290804a0804e7900c1dc80040801d5d001bb4800e08033eb01d578803008005d500c418805a,
  0xa86c0010e08001cf0250ec801ac1bf1000300808563006670802a0800a6f0036748054a8d8f400a007d54403060802987007d5880de01dc0403e008135b30001ac803408001c100dfbc809e064df8005a0868d1100002c809608013f30032d8803002a6e8001827c23800640804e170009f08018080751f0002408002080059f0054c4800c4572a4002e5b9d8800568426240042080187f003368803608169a50000ac80640800443036fb480a802c70c02420803fbf0013108016080015d010494801e1a1e8800d403fd000028037350008a01b39c010a08021b500438880ba080073700205c804605fe6800260807b19000ddc820e08026150d6fe0801808003472aeb50804808029d50029a08024088d8800bc12dbe0014408006ad002ba8802e56bc4400c0045aec00085a642400fc053a34008e08021d701b16880f802c588033c,
  0x9557580006024f5400809734ec002208009ad004f988002d02c34001c080028300cb1c8038c0661400720809031001da8802a8f5a8c0040080133700177c80020839263000050800c04c3a80016126dd40018080374f00063c805408001eb0c3174821e0800bb703e8888046080008938904c80060810a0300096080da4d36fc06be08008054d27d0801a04d3b4006608005fb5db710802a0ea1340058080095500552c80420e48580002198494001c06402c00060800d8b17aba0800608b0fcb00003c802a34500000380800259008c90800c08053990007a880047c311000240800107080013d1d599900020803091000754828808136c9000104803a080380b0008a0802a95ea340050461d4c000cd8ae4c00e208297bf000d5080021b989c006408d1bc000c080aee500015c80800801da500a1a4800c080029501bd9c802402683c004608000e3183c008060,
  0x8004eb004a848036080359b04ceb0802e0a0afe500000c8006090c6df000048809c034cb000b4080011b080016101f429003c08000fb0375f08020141790000a080a837000444809c2fb95c003c1ca814000c0800b11018a7481b80808eab0013c482888db644016e298e28030008034e101cb9880ba08015830038d480720fce8000126b48ec0022080044925ef48800e080179f001abc80240808b1301042c808808046b10027248012080027703a080805a01a73c00b6b5c160000a0801ba702c13c800c0abd8c001207b750000e08459c009a081762d000fc080600815511000300803008053db000360803e0dadac001007a184002008064a3008c0c800a0f0b10000c08022db0007c880a809805d5000018836e08009e33e5d3c81540819ee900030c82fc0801915066664804e0800ae70017b0801c0802c93000e88808008011ef2126d880d808058c70037e8804c080553d004bf0803008016690043b08024,
  0x800e71002274802008192d3001d8c8010097368100000c806e8be1a800220800ac100345c805c080310900a9f4804608021e500669080d808001852ed100853a025e3c0032087fcdf0000e8803c04da70002811baa0004a2b3f34004c2a594c001e08000a3018888803c0801af3010f80802c08022030008d88070080ca250003d8801e066fb4008a094a2b10000188056a0b65c00060800e753eccc080720a653400c0080093510471c8030a6201c004205b898003608fddad0000448022080122b1129f880f6377f64000220ab98001c0801e17036ae0804a0847797000184803a454278002a03476400aa08033cb001010817e029cdc00320895d290000b0807808075f50003a080d221275c019e08000c70272c083e8081c85b00057080020801d6900fd34805e080038b04a310805a18de0c001a08029bf02ed388082080058f4887e4800e01d398001e93e6140018,
  0x2be88003c08001b113bb608030246d400006352f84009c080762101536480ee0800175db8be087a008001f701c1e08018080467b0008f0800a09c774002408030a9002c648006080018d019848803e0bd424000c08170d50001848088080017500ec04805c08105730001ac8016069fc00054217f380036080013900ba6c8020081106b003ab480180800b1127ddbc807e085a33d000040803a08000bf1b828c803861c9dc002208020ed0057d8802a080040706c06c80b408016f90a346480fe082a08b00016080180802fab020ff080480f08e00510080029302ad0082ec0380580050247568002e08009eb008694801a080127d008138801c080002b08000a705d3c1005408006fd0099788012575454003e08011470040e8801c0800251d29240802c08002650104188004081bab10016e0803880f0500028080118d03f960800e0800d3d00a05480a6080214f001c388026080cce90002b48046082b67f0004e0808c08005a7108ff8812a,
  0x986844033e089ef0b00002082f408002e3a851f8801008013d507ba0880060800115080033d00d41d001408005e700e68c80400800d1318ef1c803c0800137012b9480068995e0003008001670cbf40803e6a0144003a0802a01018ed0802a08aff2500003c810437a7bc00120801de1001a3080ea080010f01bf04817808012b3001efc8054031eb4005c0801a2f023b64802208243bb000378801a082465f00095c801008608f900012c803208003d10052d080042c2f38001e0bcea4001e02235000d80800065028c8083b6517b4c027408024cb000d44801e054cf0005c0808b09004b28803c90c2c00070080386f006420805608008e11d6d64806aae73e000140800d8d5538e88024080006708001cf17d591008408296ed000058801608137cf0028bc800eb3f1e0005208004c701368c804e08016d9022620803208c7dc002e08e5db1000060803c08000bf02cec8803c08011d100edf080180800047080040f04098100140544b80060,
  0x80064d00a8c082fab9ccf404a408007eb0a008c80540dbd7400080802dd306e59c800c0b91d0b0000048040292c2c00203f6f74001208aeb00084080167503cb18800a080156b000b04803c080010d056bbc80020a856cb000008802ecdbb6400c2aaa18800120800fd1012a34803a03a2c000680b01b000600800a753cd6d080ba40000c001808331db0000ac80964d4920007008003771f680080184705b0004e08017ff00cb4c83a40842ea10000d480e2020e6800680800ef900230880ae080246b0009d48046080004308002512b7251006e080d04f00153480780c715dd0000048150277d84005833d7ac0026080089f00dc28800a08014e3320604804e0800191080033b009109004808236150005288026080635f000614800c08008ef59e5d48070052af40024035664005c261a240064c3963c009e066680000c0bed980058080119b0092e88042463374006c,
  0xa756000180801139009130801e53105c0036324ae800105b6938008408006c5c27ae08014031cb800040800481097e30801ac87a9400460802419002df080027418bc001e08022db000bf0804e080b2c3006ff480040800989076a04803608005655d4ce0802008015d704a92080cc1046780058080091d0809e885fa0801127136dc4800808057ef00517c8072055db00018223fc000c408096cb00f108821204f4ec0012041290003c027e3800460235ec0044083a25b00024480280800b8d207f9c80260800053080032b0688e9006408003b30081008056080004908000c5080745000a08009f70017408008110770001c08003fd5c70d880260808eeb0022e4802a0800745072e98801c180000748ca208006091cb93000024800e05d3e800a20333c400c60800eb90015888082d6c134002a0802327014550803c080013d080038f03c439003008017bf01aef8803c080051b3ae4808104080021d00ad08819c,
  0xbb77700046080444b028af4804402c2cc000a644da80008080eedf00233880100801b7f18b9e8804a080275f02a164801605449800840898083000030807e0cc06c001418c0bc011ea9bb10010808000ad080021d01e601001a080017f10d03c807e080010d01cd9080300804bcb0013f0806a08678650000fc80f069a2b402e47bf3c4008a653120020a0800685760d9c80eec4cdd000500801a89003670803a3928bc003e61c820004603feac0008080007f2d493480282671a400a8082341700048c802015b65c003a081eaf30007b080020800b9b1b5f44806cb192cc002a08031c3056a40800c0804b4900ce4880960387640016081fcc100075080449392080010206cb800240804045000ae080245eaad8003208002b300724c809a081f00050a080107341115c80ba0817e2500232880980324b800e2040734027003036c0002,
  0xff17400120805437030c00804e0255cc009608009890155e88066080296900ba54802604ac2000a00800043080009d04b721001806f3f0005c0801aab063a18800408000e501e6f0837e024624001a0375400024080c3cb0040b8805408028f70a45f08024a96af8001008013bb3496f8813833f31801020800a6102b76482e80812eb30003548162080eab3000120803808115d9000110801008005db0bb350801408001011bcd58803c1c42100046080364d002904806e01e2a80028047ec8002c0926e7d000020801008006a302760080480ddcd0001a02e0dc007e08109f70001c080420800b5769107c8048081cebf0000ac804808086cf007214802808048970008c4803c073c5c004204c590011c41e298004e08001d301ca4480f008012bf29350c81240800133019d94805008007eb00929c849208013af174730802e080023300e484802a046c20001a08024051077f481a8080371b07ca6480e6,
  0x80a37300a734803837be9c004608009490118f8819a080f76900055c80660cd528000c0800d1f1f1470803408008c3388698802c080a3210060b0802a1d2b9400ca1120f8002008087350024388342125efc01964acc2800141165100022081af69001e0c80181184f4001e08000ef0167a08012080b087004074813e0800e8f569ac0804a083972d00011c80e2080260504735881760972ec001cca63a40002032e400042080431f0009f4808e114ae0004a1b7b7c0180027f040004023e5c006c08002dd0329c4802a08000e90800167028729000c08001b1080078b008f410012080041b02ceec804808029750116648086080003b0aa60081bc0800cc73aa64881020803c4f000ba481ce8d273800d0900a38000808017cb001c2880280800755003ac880561cdbdc005e715380000c08001c900c558800e0813ed3002374803a0801cf90127f8800611c82c002a082ac19000078802a,
  0x8175270001e48024080c149000bfc8022060168000c059a600008080009508000bf044f5100900800265220630803a0800e59021d2c801808e5523000024802408003fd00d0d4808a8365b0000c025968001e0800c7719b1bc814c42aeec02287b53fc01080806b2300061c805e080021d02fdd880302a271800de08008f500a7c48198037d34009edd93e000180807a9b0006d0804208058f1003f7c80404a634c003e039a700040d08ed000500a0930006ab4d2e400720801d230b170881dc08005b302416082b0080016101aa00802a0df9740036020f40003801e4900040099ff00068080c917005f80802a50ca64004e080060701c970801e330404001001b4bc00ce0800751009988808209fe6400ba02a4e000301eaec0002001fb80001c0803b03000888806e01aa4401440800e17005374803a08028130615308246,
  0x80264b01345480060807f3100339880045e0530005c04b298005ecc516c01d0080222b04f88c800c08002ab00556c8012034280004608000ad07c6d480d8408e1c002a080d55f0004b080b6200bc400460804ed7005e68814c046b20012c08211870016488358580458014015cef800120800c9576aefc8004024384002a1de4280026080079dac6c6c806a080a39f0006d8805408008cb146fd0809e0803127005e9c817a08002e30560608168083f6c5000590802401d5e8000a18d6bc00301da7ec0012081b2ed000870803c479c58003003a608000e0800ab5030c7c8034129b04005401e174001808011053765fc803e08008ef080e0080ea08000e505b4ec808409c44230000148502081351d001ce080022d02ec003a08010c102e0988002080e93b00077c80220802b990071a080ae28c1040002080035b00ad0081e008095e9005a40818a08005ab3963fc8014,
  0xb7a8c001040802f410254d8801e1983d4004c080229100807c802ca0a77c005a08cc180166080479900efc48260289acc0064080554f0015fc800c54d13400840bc85c001e1000017528228802606c30400462fbc50002c0880f2300005880b80807fcd00b6e880ec080067f00dc30809c1c9288030c08000b306d2e080c008a9a57000020800c080122901bcf8802e0800edb0d0aac801233d188001e0800d8700c9e48054080010700fc24805a08b2f0001a3f49c402e0027b4c0018090f84022208001c913a23880060800709a2aa1c80085ca0d400de542b3000280230a0002601d32c0078a06a0c005e1b6b5800621ca764004608397e10002588054195390030608210df000c24802a080010f00e5b0800c08075e5000a9880025d0c74005e080348b0201a88002086614000c080158f0018a4801e057820001e,
  0x80930b00a8e480360800af316aac08036860dfc002a1654800090871260003e08b4fc00ae0d0568036a686bd40042080ee49000330801808024c501a70080c2021e9c01ce080215f00a3a082a60811be700019c80d0047004004e1565e800140800f7f007510802a35e5bc000a080037701cea8808cac2bf00022274c5c003c08011a117af9c809e08068d1019558800a0a4874001e080224f0243188008080049d003638806c0800a1f0bd68080100acf2000380865af7000050800a08004430053ac80b619bc50002e0800955684d8c800288013000160e277c00f8080078b058714801e08004c7006658803a656f7c00367ba968000c0800a63003540807e080b45b00371480c80815ec02444c50cc000889608c00101a21f400f608279050004b0809017139000d2080055d057c0c80120802b69002f28805008001cd0461f88064,
  0x803ec3057274802208005b30098b8809e2b183c004211322800be07b204000c021354000c0804d650020f48038ca16bc00100800b47001f8c800607d730003c0801f970a1ce880661581cc001a0827c550000988010080483d00283880360ace84003ca55bd400960eacd80002061abc00b8b558f4006c08817d5000024807a05afb802ac066d3000ba0447d40204080035501fb448040084dfed0000cc8018080d2c700048c804808001371a8704805a12ba600122080013d030e4482461519d000600801aa70e0d10800408078590002e8800c0800359093150808a0800755029364800c080356f004bfc809008009a305d204800c08b14a500003c805c032374001c080009506ef64801808043690032ac8060080021d28547480846b5a34002a08086b70005708008083a5230001c0801208042550005b48016080041b0a1f7080080801d5d047ae0809008016bd000bc0800a,
  0x8018f5012c1080764b17c40006490c68000c021a2000488df390008a080703300189c80500800ef900995c812a1b00480074bd50200076081a55100033c802608011690da9a8803408000e9032580800c01b07800449c5620005208013af3a8a8c804e080051b054120866030000036edfa0c09e0848ec30002a4800c56a0c4000a080a80b0029e8803834a968003a190374003ecd0d4800c60803b8900317c801808007c30f45bc8010080314302e1048032082502d00104881442eac900010080320901d550802a080757700c86480321d9188001c4c65c000666af464002c0a71bc01d212b808007ac391fc000a0804ec1001fb0801e0800905032acc801408bebe300007c80300801a6b1809d480280cb4e4003c08030ef004d1c80200807d4d007bbc8034080185501a3ac800e0787a000061788f402740801faf0165848344093fdc0084,
  0x800257080036d030d2d003602cce800d20ef6940006072588007818094800aa5baa2c001204cf600066080024b080044300d4e50028080004342390c80e0040a14000a6a7b500006325b5400a2078ea0009808286670005308030080226311e55083be22c6bc01920a4eb0023c083868d0000b8805a588fdc004001adcc006e09eaf8001811ab68007e0800a9f02ea6c80840800623002684805a08148fd003340805e14f844001273b9600030078f00002a0dbe1c006c059cf400445177240066591280001c968f88002a0801cb500f7bc8020363a9c00520800175021a50803617c664001e9cfbe8007a08036f700067c802208058d50017d0840405e7a8031214fbfc0024308e84006a08000c53b413880488e6cf8006c4882800036085f79100006c80089825d4002a,
  0x2256f8005845f828000842ed98006403dd1000200b19100016080378d0215dc8074080125304b604800a08000fb01b46880120800df3004d4c810808007610024b480aa04a1e0007631d63401d41653fc003c0e0d240020350854002a03dac000780818ca1000130800c0804801000d2880280800e17017028861e089ef3f0000b4802a0801b05093d68801409811000249e1668007208000e9080033b02c6d5005808010af008e44801e08000a7033d388032080004908005cf04b3ad003c02ce8400ae05a8e0004e3566a4016e08009e3748ce88022080091d003e34801e08000b308001c108b549001a042224002a1b68e0001608012c100501c81560810a710045a8809001dc88021808044290052b8847208007450074c4803299e6b0001608001cf0114248038080f83500015480a8081222f0007348006025ce800100800097029ec8803c0a0e600018063db00006,
  0x4fb08002a04023400240800d1f16cc54804e08001cd00bad08004dbbdd8001a07967c000a080991700fcc0806016338000060a9a4c0036080148d0fcf18813205cea400bc08247d300007480de080063d5efb508048080f7e700016083040801cc900ed18846e08003e5007e24803e04d080000c646f78007e53d2e40006045020006071cd20000a05580c0012b02f68001a4c1284003608000c704c68880040807bfd016a4080e6025b64003c61715c002e5c2c20000218c6bc0034045b34000c0802ea3062cf480c60800125a7dab0800806d1000030dd61e0002803e130015008039230589508038b4cbc001061e8b2c027c08000c704af94820408005cb7cd49c8032cc12b0004c0c5aa80068080039703d44880b407e700000408002932ae9e8802c0329e0018c822b7800d8,
  0xabe8f0000a08002ef010134802a3ba768004e08019930117e4803c08009890de7a4803e08002ab02f738810c082e8490000c0800e0858b4100009480588426dc000808015430f655c8004080651100024c80301005cc000810cd9c009003e8cc0006084dd490000408018849bb000ba080074f0764a480047817040480080289f000c3c8056084c1650002f8801c080157d140f7084745116f8002a081b3d900021c802c0818013000214800a0815e99002b0880380802d49003098801c08030df09f720802c08238fd000238801e0800a57053104806674a200000a080151f00d1ac80309773c400f80800ad902b0ac800a080015d7097e8800808003a90116688042633de4000a01afa0002c083439f0001888144080077300740080d05fece00194080161505d4b88474126350007e0803209010a2c80763ef118000206980c0016080229f0009a8801208352c009606ee380110,
  0x802291017850801a103664004e0801499001a20801e7b7d9c0016080611b0003488020080059900f968805a080a3a9000164801c08013810031ec802622418000b44305b800103db588003248972400180806b2d00a804804208041770314e0806c3ce878002448fd4000820802c7706a9ec80ecb04a4c007c080094d003f6c80f008072f500108c8560083e89300020c80121abca8007808062a5014858801c36240000488fd150009e01ec940012040550004c0800aab8bfa5880248c1bd000ea080022d190ee4803037d0940102196d88000222a7ac00244e539c000667eb6000300800ceb003ec08010080075701f020800c14c8c8002c0829ce1000070805409f208005e44aa8c002608007d308660080660818707001e34802a0ff860010e0d748c06841847a400e8676dc400062a1f200008,
  0x8081df015f5880421bd91c00060211780006687004007008008e10045fc80260803b230158b080e8080206501ae80801e0801d7b03fbf4804407545400480256f40010a0bd5c005c9fade40048d5101c01b6748b2803900800935408028824608020b908f07480100802ccb009ccc800e08009f700a2b08010080016782d250804808004b100edc0807e0227dc00327085e0002a081ab9f00071c800a083a1d500007880805ec50801b40802f7506c330801a08000c70450c480460800ef90473108012087d8c7000024803208029e30008088046207774002407b39c006208072d700bff080dc0805b9700b9b8818c0494a0003e0801c4b00b8c48030d424a401f60800067080008344617903a28d912c008c0806ff5008174801208083510039b8802a080db1d001c0c80900800eb703add4802271ffa00074080f4af004658801cabccc0003e0257fc0004521e8c0006,
  0x3017e4000a02bbc00086080199704409c806483952c001e2c103000540800a8100df3881520800e2f0831bc81847483ec012e0255800340080acab000300803c08004090f6918805a080035905d1a4809c081a0a700078c803c08a7be100006c80360850fad0000d88044080bed9000af0814862df60002a08000b3020ae48012081005d00010880201089e8003601ee8c0036082df000061721b4002e0c3e88000805a54800060800883001de48018259f3400240800a75001b5c805456bedc00340800c3106fcfc804408092ab0007b4813c080219500165c8596488588007c17556000d20802ba50032c4803e100001108001512f0bc10052080063d0f8484800c080135d00a9a480440802bf3000b3c800608078a1002590800a080015b85c6bc810808003050465fc803e0800f530078d0801c0802a13001098801408031c7002e70801c0800371055a28801208019db002afc80f0163554000e,
  0xb3ddc004201d4f802f408011810079d084a40fdbc8000c1293b00090080ba07005b10804008006bb0b4750804803060000a8064e900012094049d00003c806e09e2f000700825601000e70802aa5d134000602e1d0003008002bd0f39908036255a5c009e056798003408000496c6000800808020e300cc1080163b51940008c772ac001c64c164000c08282b30006548018080277701ad848018083d0c002a8b1910006201a12c0042082e32700009880a60e26440168080016f080018d010b6d01d008069b500397c832a0392980090a46c3800fa051d5c005c0957f4004810ea54001e080189b014740804628aa6c003018bd8400780804fbb0053ac8072c4f800000e384c7c007e081173b00024880e4088e835000020801608008f504e90c801e0e20c8001a086c19100008c80040aa3dc0014,
  0x803b71002850805408005cb061ba8809e25c05400de403d30001c01d68800060805c4d00c5c4806808114c5001f948006082452d0007f0801041ee90000eb33a2c0084091470300001480541b3bb4003008059e3001814800c1614340028080ee63000594801e30f9c0002c082552f0000988016080080501ded4802c02a604001c29180400a87aa15c007a0800c5b00531887ae08038b7010ee48024080259f00a98c8008058144001628cba8003808c8d530000288070080003b08000490b11f900020806fd700032c8028080187f000d44817071a434002a01ec50004e9b31640012080099b0a17708012080260500091c80162198a00012080043f15008480240802cef003f24803c033b3400440800b5710fc24802405c26400401600ec009808001df05d9a480040812c2f0000e4801a08004cf006200801e08617400100e77d4005c08020c30014248078,
  0x2f94e400cc3ea2f4003208275c50000708052080477d001fa480140810e1f00026c8030058a6c0018304b44005a08003cb289de0801c080dbcb001ba88072345c3c006808018df06ed1c803c178e4c004208002c500a408802e0800e35010554824e08001d307580084e4022cc80030082411f000ac88048562788003e2a494c00c604594000880805281001c50800c9862c8005a08507a70000b4802025a14c0010081c41d00104480200803c530120d4802802817c003c0800f290be3d48014035d2c005e01ef180006a7e20c003e02edf00016081f1bf00132c8006080018d123a6880d408021d7013f7080666054a400c61eb0a8001008004c7098f28804a080e22d0060ec802a0800989466490804e216bcc001c0800e5d14eefc800c080be070001448242080006b080030110e6e10604080eb09000348801808001df08001fd080f89005a08c994002408010390038f4801e,
  0x2c25000541619e8000c0c49500048080096b6b376080440a6ec80066027224008803a9a405ba0805afd010b38804008090fd0097388024080094f08e6808006082355b000384805a080006d08000896615c1002091c480003a080042d080051100416500020800107018c0880289647280002080296f00205480a01b3fcc0024080986f00137480141480840016082cb01000588805056748800f608149e1000184805e24b5b0002605cecc003c08017bf00134c8004081844500027c80261aea480046a2f0240008080097141ce7c812c5a7e0400180e4b84001008048b90068c480860801d351a5028800608097eb00e254801e136820000420d19800263ef8f40058d17cfc01200800f95000e9483c00800ddb00a4f482940800da300135c802a08002870c756080140809aff000208800c080346901cd60804e01b4540040328434009e08058ff027c98808e,
  0xb4dd04001220c928000e0c9bbdd000004802a080067f049b0880100800a6306e9888080080a1fb0045f88024080043f05ab3080ee0800f4d0029ac8236c0197803de0f1a0c01440857bb900016480a244a680004c08034af030228806c10bab00014797618004c02af9000440c90e8000a092b0930000248006043bd80002080078d104d34802205dd20003c089b9890000188054140f40007e080ad0500062480ba080657d0020d0811c090458003a02535c002601e7a8000c08003e5418cc0803a0800335a4d15c80541f35fc0050080269f005ccc8072080049301b4a080d6568f8c005008004190325c4837008044450018fc804408002dd07d26c81a816c1340018080166903ee748014080028305515c803caa41e4000417fb14012c384e04017c04d764007e3c1c280046aa64cc000204058800400ed9a8003c,
  0x38ab800305b47e8000404b15000a2632334000e09edecd000010800c080112d006ce880700803ec5005298809e082c875000064803c18ec8c001808351130005e48040c5715c0072a4b3b000260ed47c0030029884007008118bb004fec8044080877f0001b4802808763390000548014b77cac005e4b06480048428ef8004e059d24005a0819033000108802408013eb06936080386cf6d0010e08005bf253bc481f21d47900376a10214006008000530714548006080283d00aa288018080977f004a28804208026d500be8c802c0800be900d3e480100802cb30291e4801e041eb0002a7e3e640066080115901f2f0824203fd1c001c046adc0002a927f00028080628d001320803808003a900fc1080226e6544005008007ed013bd4802eb0e65000b608012fd01fedc8064080026b03573c803e0801d9503fbc0801201ecbc0028,
  0x84324004e074ec80050023fc8011208000d302fed4802c3a4924001e2ea35000242c9248003a08071c9000e1c8030ceac0c003c080040f00407480480801cb5004134801e080007108efb08048087cf0d0001208008dcd3b0000a0528e40078aa65440212080c28f0022a881f603e6dc00080808c3b003ed4808e0c489002a84b3c8000c41092a8011614bf0c000608001a5024640804c0800685022038800e08031d5005ef4812c05338c001008029ab0103ec800e4f0e38002208655a500006c8020080024135d914801c08003d111eb84801e0801feb0b0e80801e0804c73009ce480d2083089b00006080de48b55c00d40fe10400c60801f91008cf080180ffe80001c0757c801b00800f29043398806016ea68042e79183c01ec0801ae3002a14800c64f0cc00220db0a8000608006831a12048018096779b00000c8002,
  0x728e00000a08094090001ec800c08001a3012144802c080013d0cd2a48004080890900027c800208005d13f4e108076080153d0791c480265ad1d8007c080b201000840802c0f7fe800100802921000c48806e22b4dc01e60804c070272e0806405539801100ac9a2b0000088186085839d00011c801209309a300002880820800fd1001914802a14c190008008003fb064730820a03515c001602d990001eabd584003c09c3e400360801b050042f0800c2f54b8000c0634e00012080260f004d1c80aeba40e0001401c438002805b4e800180283f80036041994005a08dcb8500001880c80800dab0454d88034231a20001e09c9ee300000c810801ccd4003c080b9a100063c800c02f544001213d9a0002008001071e1360803c0800607095a88803c0801a6915d970809608003b91d5eac82c42ad934000a031c08000601c26c006c,
  0x8001fd00fd34802224e8e00032792094009a080649f002fe88014100002f217a6080a006ed60003608ad8c002a10000975db52080ba08011fb0222548096080049d07710080780800053080015b0e5651001408e9b803d608005110066fc810208041cb0052f8800805aa480040080028d08003a1009ca9000808003d100b8d8800c0800089034d808006080085f42f3ac8010641d3c00b0080a22f002e7c802216269000b008057a9000f50801c080018d09e47880840b883002ac6c38280068080036d048bc88022bb611c008a0803b110013b0802a080317300078c805608f8d0002a08005cf033d4c802a0a421b3000008801208019330c8f8c8036396f28001c0291600084023ad800260800dbd0033d48292068448014a08000f104a574806e080c8390002088012083f62f00007c80360801253018d78805a080e48f00095c8592080071f0119d080022918b400121d70380004ce37600050,
  0xacb5800a637013400088fc2f400660800161080088300a7c1003608000b56ecc8c803c0801d7500250c82d016bd6c006a08023bf01369881f2080079f024654802062a1e401320800067080060d027a61002241b314004e08005d100dc80809c0800a2115eef880740e1860002e102354003c5cd7bc002655e1c0002208015410255cc800c080020908e62c80060804f8703a9f8802608009fd07291480c41f6fd401be1c3ec8000a0808aa300056480300806b9500230480660816b9b0006188066a5bb5c00120822e8300034880501c0ef8001e08003cb00a21c808a0ba81805880802b7b005e5880e2080028100f474803008253f30009b48038081b27d00092c805845e81400320e171000960801a2d0028cc80102015c40024216a14003008032b70009cc80260800443011710810e082accd00097481bc0800a4901567c8022080136d0b64a8800c733980005002b2a0001e,
  0x100005370b6d8800808043ed002218803c080015d0628c0800a0b493c00a20800d8d0056b88068326eb8006a080014b1b9f5480444be14401f6080003d58773080e05fe2d00018080254b001660814a10201401e424e81401e22c8fc000063155ec010c07edd4005a0fae7800f008445e50000d880140800c2f06bfe0800c081cbfd0005c8803408009eb00246080380853d110002908036131914004803ebcc000a08061c900ab608042081f6a500102c80360881f9b00009080542487a80042025764005a0802fab0005708056040c540046080042701e2588020080118d0059f880de402a9405320800e0966f0d8807805dc1800ba080025108002e700c9cd005008092cb0009ec80dc0800f4337ff1480540820cc50001bc8060080077301854c80020213b0001208011a1001b448016080416500090080560bda953000004802a080008b073000814208008bf15be5c80960807a7d00ca508074,
  0x1b18401020a8bc7700000880ac08005e708006070030c100a4058eb802ac080023b00f26081b00800133029540800408013ed000c18801a08065b90002bc80360802e85003d288100080010f01f6f88018055968001202345400246ca4f4009c398bec00800804541000b4480ac080510b00afbc82040800061080012507eb1d00b40570e400020803b71001ef8803c08002230bb480802a08041f30004fc80760800c95011f40803208001cf01549480340802a0100393c800e096548007001f068023440f8f0030001f65000020b8695d00000480060801541328c00803a0800529019734800244e46800be08002690572c48014071cb400e404150c0022080cab5000a68801e022adc006e9efa40004808002ab06587080060d04bc0018080010f08004d5018fdd003604347800660a5e24004808109930026cc801228da98001ca4b710003803332000120801337030794803a,
  0x8008230224c4803c08002a102f8a48042080f04f00027081a008519670000d0805408000c5015868808e100be4000cd0e93c001e08009f5017238801e0807243000504805a16dce8018c28cdd004760866a2d000154804808001b1030f6480ee0811c8006808eeff30000688024570b20003a6a23b4000e080010d07be50807008002b3058d70806ecabb1400360802c59001a988016060504006208003350076788006080107b027604800ac13e4800080808eab000f8880423d2a940010080015d0331d4802c080c96b0050d48018b3e45c001c0cf33c004e08019a3003858802a080462700209482282a66cc00da0a5190014e0389c4018ca53444023008007cf01ee9c801c0423cc002416e894002c080048b1ca6e4800c08000e508001c90d0535000a0800373a6d71880fe026c540036b449100004080008b163a5880120ba14400082f0f24000c,
  0x3090c8007e080165500b0548040080254b0e1aec80b4080100f00309c800e156c58009c0800df30e85b080762ac50400de08000c1170748804e09e3d2b00000c8012080010d00e8f8805a6500f40126080276b00667880380800c5b09fad880160808a6d0012b4806201b8c80058410838004208003376b50ec801408007bb03142c81265cd8e000600288e00006517e1c0034646044003e2f7f500060021430001608022a30455f48002080244d0469c0800608026350f076c80cc055d5402520ea6f8059a3d20f4001008006d9024c9c803601f99800500801f85005128805802b7280002806cfc0066145a38000608005ad04c48c800a08000a708e008808c0e4f2000160800551003024800c581d840018035c0400020800ae500c7d8803a0800dd502d51c80560802467006d48804c0800137039b708072080060d72546c801e01edb00012,
  0xab098000a0621cc0036080115f004e78803208006cd00218c80240800cf1019fcc81321c07780396081fe4900069480060824b1d00022081620714040034029784000208014d5044330802e0800883001cec801e080065b3c6be880180837fdf000498800c166b300036abab2400064ea5a8008c080019935c0808010458b20002a06af74003026082c003008010c9136644801a0800b11001d18802e04a5ec03861b22d000420ea7640088080099b00494480620b71eb500000882e00801c4b00c3a8815e080b04b00bf0c80347860cc00080806673001b04804c3e55540032095b88008801a928001e8c8c140014080eed500440c801c081423d000534800660d410005a01a394006e0805567004fa080600254e0005a0a85d400d2ae46d80036074bac00e20800049080004f0711d90372080062b005a24806e08003e5301bf88048,
  0x8011450e6c1c802a01ee400008045b5000b2d478f400e008006fd003d9480101dc37c000c080008908002bd176c7d00fe5585a800fadd4d140144a95294016a0818e59001298803003a8c800366b693c000a07d62800140802b9900f980804206a1a40072080009d021538812c08038dd0050c080845ee3e80010070f08000cce418000505d632001788997300144081e97700136880d20800b9b0016d4801e01c4280026051f7c000a641a18020a0800b93201f9c830cc0756c008a540768000e6a1414001008023a70fbe148062081437d0009c8807e08012c10089848006080004904ef2080640244c800660c10ec007e8999d0003e25b494000a08027e30a1f40800809fc50000c19b60800120800065049ed4801e5db1080060031a9800240801f990009b082d4029a480050,
  0x80134f032b7480425c127000780800067083dc0835c0803e050004a88016031344010808028ed009054805008af45d000094807c1e6a5c00660800029080022d0e71f9003e81d9c4004e0800a990dccd0808208001fd170f34800c1bd8b4001a080214f01ff00800629d51400cc10ef4c007208019b1060b18806016f5280004080013301425080808a683001cc0361c8000e080018500d184820808017ff00cd44807e44bbf00066080032b0ab69c804208044a10502e0803e0a111c0012080022d080036d016401009008044ad009020804208fc5c03900800a3d079144811a0b1b445000008804c05bbf0001e08018eb006b4c80980801db30302b480660840f2d0001288016073b6c00061f8600002a1fdcac008a085093500034880aa0351ec0028080312d000b7c8018080489b00d6a4802608639801aa08005a702cef48244632d3c002a0800c8334f00880264042540034,
  0x803b81057f00802a080002909845481862761e00270080127d0081c080f863b150002808018350a2180803ccb3c5800de94aff4004a87f08800603d13d8015a08000c7a156bc81f80803ca702d4d48126419b68000c286ef0004408b6180016080704f018aec802c0344440006080862f000ed8800c0893c0006c080ddc50060b88004080065b15b0a080260801d1b0443ec8042080002508000615edb3101920358040028080018508003d7034bfd00b608077a7002b10821c01c3a80172081dae900009c80300801d7101296c80a4080961f000184803a23ba2800060800acf08823c8036188280000808003970275b0800c027a48000a04e384008a8cf190001408000971658c8811ad6535c015c42ff7c000408001e708004a301c47d001402370401320802983000b6880f4055da000cc080020b0bb998802a2da8840048028194005c11ec64001c,
  0x1aa28002a084328f00007c808208026590c4c50801208121b10002f480740809a1b000cec8060bdfc34000a08b1dd900003080363b8b3c019a1cc8d002c204a67c000e0817d970000b0803603b8ac004616936800023fb38c004608049e7000d3880083bb3d80042065e34002a766d80017408034f10097e882e6097fbb100000c800e0a7230008463ddc8003408174070000c0803008002a100b9a0800208054fd01dbac812a080a0570018d8800c3352b0000c2dfb280030612708008408861130000908006080349700b694802c080095500fa0c803c0673fc03b4668f740184080e6750006cc808c08245c50000dc800408225e50004d4800e0de1d800400810d8100049880380800305500af8804208101f900194c8082087debb0001508026080431f00a4fc804e0577d8008e08a2c4003e0802d49057b90804ea4dfd4000a65cc400060,
  0x8031a90293c0802e080c221000da4807208012b518f30080061be5d4001a0802e25002cc080420b426c007c0be494037e0809fdf0002b8839008001c900acf880c61a568c001a08000b50788c8800604f484008e099cc0003c45cdc8008c081497b0002b0800c2505c8001002f7d80050080065308006cd003099001e0801b4f0f508c80180851fc013e08001f708003050185f1002408004fd3ca9b8807008004a9003e5880020810e8f004454804e0800eef12af488016080071f317c64802608010f30043d0803c08001cf00dd688054031430001808007db5c4f2080d6080014b5b1dcc8042069e7000540800b0300391880140252e0003003700003040613f8002a11625c00360801c55006cd8815608051470007bc802608174b50001c0800a2b4b7400140d98bc00662b536800cc080092f858260835817ff700120191490007868ab40001407fb280018,
  0x38188003a080025102628c802c09c83c000a0800a7f00a218803c2674e000300228c000480802ce1004950804e6f0e4c051e08da6cb0000388012084c4e9000104802221f6f00026229e7c004e0760e800d0081ba0f000978801e0354cc002c0803c6b00179c800ca9651c012c08018e501132c823e42acc80108080b579003d38804247b104000215b030000c080062f013d68801c3aa70000145fee98000a02bb24001e0805683003408802c081fd210000d0800a0a51ec009022a3f400ae21f7e0026cb5a098000c0248f0003a08010bb030a14802010aa3400cc0e4964023a0800b1b00503080ac08000890b85d8800e07e6ac00a0080016104308c80680307e40016080037300654080909a1ca0001e07ac04006008002dd0cd014805008000fb02b214803046e3ec002a722bd00048,
  0x8001cd60d7bc83eeaf54e000fc080082700796881700807a5f00023880060809f8f007ab480461adb10003018fb10005008001a32f9c90806408006cd02a348803c08016db1cf17080421eb82c0018080120d03ae24802a08002e70800301036c49002408011590014a08098353350000c516ce800609f2ab800280841d85000078801e06129c00c60800065445a40803e04423c0082080032b129e40806801fbb000240800b930039588012b6fd34009008009d9015d64821a080062f159a508318b4d08001880808fab00169080060803cf105c38c80181f9984000608fb28b000028800c08125cb0003b080103e8e300006808d340006039558000e1220d4016e08007cf01702080e40801541016868806a08028f700219c801808079930004bc8032a7dad000360802f7d043f04804e17883800762dc624012603bc70012e08005274756dc802408000ef00f35c802a,
  0x5e3dc000240c33e8001894e598003c0800bfb002390804008002abbae490800e02aefc003c080066573f42c805202d1980012080031d296c7c805a08001cd1761c080804a34400048108f7000280542a0006258a5ac008a0f17680084c04900031e387f44008e080150b006888808a01e84c007215147000260804c79006acc8054046b34002e08000f10578a0811c01eda801f0080015d08003e501d809000e04898c019e08004451ae7b080640811ce90006d8802a080263b043a1c800221dc30008851ffc0002a080111501ece4802a1eaa580024080385304a8b080365bb6cc001e100008b7c63688006082be4002a0802fd1000bb8804808008150069d880200807dfb009c2880100801c27014c58806c08097b1001500806808013af0265f080883bf16000ec080e80f0031a880064cd18c006601ebf0001c080c773000618803e,
  0x8022e10023dc81020e409001a4034908016e08157a90000fc810e0800bb7019e90800e48cf1c000cdd4f14000c0804937002dd480640800b6500ca2c8002c714f8000605a76c00120809883005d6880521b55bc002a020f10012c08003df0d003883486db3d8011a0290dc002608001253baf688012080025701bd3c801820a7f4006c259244000c08059b1005aa480120801e71004fa080c0080061fa278a0802e08021590025bc807a512d1000c4080341b001e18830241af4c00a00803f67028a4c80209f4ebc000ab7705000da08004c700c52480060803aeb010b1080120f96ec0082080c5d70036a8809e0805579013dbc80b20800269082548801408011c5001fc08088068a90002c08278270003b8802e2915c4004e08005e7068ee081ec14743801da0582e4001a080016104562080422ccc0c0018029ef4002e0805d5b0040b08068,
  0x530cc002e08015491cef00803608ca24000c080005908000bf04464d0002086718f00024880120804d1b003afc807c086d3c0032cb085800100800d6925c5d880840801aa70401d080d80fa920005c08190610006688090080158f01b9c8802208001a302748c80a40b7b04100000480a01e647400380800f530bf36c8202088de8012c0800529014c708114058968023c02c6f0023a0233840034128ed4003073dc64001e2c07180026083801b00010c8018047114005808039b30434f4803208000a70a002880d00800a39026478803808003a914235880180521a8001e080c77f0029e4807208001c903a918801c08005cf0215708018080050b056c408254080099b002918826401f370001c0800751004c68800c4d3b80001408006fd076588802e080116f3559a4803205bfe80034080005366693080840802d4300079880320800fef00aeac80524f12e0009e08020b1001fb48058,
  0x802dd3000524801e69cf200018025270002e08044d7038b8c8032b48b90001008398650006f080620812445000ed480ee08011ef000e108690685fb00008080b4c7009340803416b5e8001e0808f4500182480e00805fcf0002d4801e03ede0006a08001a3021bc4808c1e2b84002a023620003c08000530d0258802a08028bd00eb04802456866400a2080023b02f708806a08000b52c62a4803e21b9480030c7f4f80004705bd0001e7c0d34000608003a90074888078211c98003e09b3fc000a08012c1000ca8800829c3d8009609be34000408024290d764c801a0e13d00022175d940044080a7ed000514806c0897e310000ac8004080349d015b04804408007d300457482b2561f08021419281000ce49f59403e2080003b08000a30acd7100480801bd1001f20803208023c5002d44801e0cdfc0004608bf7c1000024802408000611d2be48008,
  0x8035990009588010020b68001e0800175082a7c803e7c1a5000160801ead05483480380b257c005e2175180006057a2c006629a7200014033ce800045de8b0006c34f1b8001e0f5b4400bc38fd4c01da099cb0007286c224001808059990052c4800a13fdb8000c08001d3217ef08018180001167f38080200845b750001408034080ff0d000f488008080037189a7888034080a187000ba0806608001df4456a480140800683510d0c80420802d3b00098880046592e000240800b65002aa8806c08001f700c0c0881c0800977238ed8801e4e92ac0018074a24000e080262903e000801618015c002406a89c0026a3a440002408016b50042c88042050c44002808003b3018894803e0805b2b0115d8800c080ab5b009fd0802e06a3ec004e080220f000b2880480d7b68005408f9a000320802fdb0288f48022080164f004b18806e,
  0x905f3d00002c8016079d10000e083d70f0004b480060800c895a8188800403d8c0000608038e300b16c801e581f88002a08173870011ac801a02dc10005e0800fd304b8c4808c2eac6c0046040050001208156f1001464800809695c0004199e3c0098c9c2e400400812cf700023480421c31a0004e08218ab00032480420800dcd14070080200526c000960804b2500170c825808002e300878c84420801cb51a7660801e0806a67004b3c800c08360770007a4803208044a10087b880340d9140018608014210167dc8050064204009c0803d37002abc808a0812c01000f888036080cb6300881c802e3bf280009c01def8005403b16000327ab7cc0004046164001a0800281085000803408001bb080022d019669005c02fba0000640814c0004080492b00270c801a01ffd8008e0810ed90004ec8012080243d039d9880140815ba100083085b808001bb035bc0812c,
  0x7cf5c00080808411003074803408229eb00018c800e08019b10503b080f60803d73001d8c80be306dc8015e08000f100ff7c805808006df27edb4819854f02404c42d5a14002a0394f0002408a6e2f00003880280800959009978807208000590450ccc0060809c2b005d18806e08004ff0b9c9c800a0837f8d0000a8802008011f510b4b881180322f8001e080b7d100030c814008029bf0114a4801e29f9f00070080bacb00789080060ed294000c05634c000e0800d21001e10800608002ef3eaae480181e18a40028750c3c0072080015d080016f0249c1000e08011c300133480100802fb305925c80660802309043ff880864e27d400c4080bbf900173480a80801a9304ece4800e08003b3006d7880a23e1e2c023e080031da53f18844c706d6000348774b800c8080006104ca1880300800233031558805a021b14001e2a92c8005a33e0cc0060080253100c28480fa0801337025470804a,
  0xb0ffc4001a08007790056f880521d048400f008001b700dd048110b4029c011e08003b900559882b408010bb052df080b8080009504e9c08024081ba5100043881446b3070006edda014009a1927e00006080db4000e0440f8002a0800a7501d0ec8106081ee890000a8803808016eb0585c880ac08016d30017708054cb0f28002601d0840048086736900019480400e6b5c000e081d5a9000530803408008ad0776e880420800119080038f04ecb5008001d5b40078138c94009a3eb0e00132b65bcc0056080019102c27085da0210cc00de080103906a6e080e6080357b0004548010080100f002b5c8048381f0c002608179f5000cf880120800a630145f48004080112d000d8c80208b2e540006080033d064d208028080003d1941f080484cbcc0009e30954400160812e270000d8803808013690170d880480800f6708c758807c13b120001a01aeb40004,
  0x10000e90efe70802801a400008408034970344e880140800cbb060050804807e8c000300365e0062e0809881010d3480a808152330000e480260805eb700d8b880340800481035580805c08018370016b880b2080026900696c816e11bc3800060801b3b00150c807817937c002402e02c000e0801945054db880ba08081c7016684800a080bc83000960805c0897b8003c0800c5f005cb08012560734007c0801d870d536c801e3a2c480006080135741beb480181cd90400080803c890034dc807e06bb300114080052958f67881fc06e43001e201d14401860886da10000e080300ea980004e3ee25c00d60812e6b000468800e0285c4000c03e4a400d008086f500024c80de164ec8001e22ebc400905ffc34001e08004b1003ab0803c07d658000608385070000b48018080040f00ea3c80380a236400e4083190f0000bc805e08058d30141a8801e,
  0x81825d0004148080080071f057ecc808426e7fc022e220c4005d008022e500bf20804c0803cdd007cf88078080899b0004c88006098db400140803b110626ec8054a08a1c00727d474800240800329031af08022096a8d900000c807a080199300101880de08019810a09548046230850006c080009d1017d88018089b7f70000188006022d94003608006658979f08006600b1c001825107c003207d6f0005e09d410700000c80720b81d000020d4624000608001a509934080160801c81009aa4800c048cb40018080240b11e1ac803c3fc6fc063c080476f00a6bc80ea566448000c224250004a08018b3001364801012f1ec00080806ac900063480a0080003b080038f051a5d00ec08113890000ec81080805fa100e7c48006027298003008035d5000d7880124965ec002801a5a4000c03183c003003fda4001e18ef70000e1ec3340042,
  0x820357000090807e080325d01044c803c09653dd00000c827c69bd24019e080871f0053b88042080158300c4a480320801139001180806c1e00980016080105131f1dc80080801af304730c803c04c5140018540e2400060a7d38002a08003c700d03480160fa008002084017800c408003fb12bb5080980800241072140800a0d896c0026c73b20001608006d90e190c805a0802f0903a500803e06302c006a0800d55054c9084b215d54404ea0801fe70053e8800e0806cc007e0830fa10006e0801e02b0fc004e0800527003008800c080016125b6b0801c08000ef013e788006082dac10006b4801e02b9b00050080047f02d6b080420800883001aa4801e055af000700803745005e50801a634244000408060bb0082ec80300808db5009d4480126352500032556984001032d60c000608000ad18bfa0800c080b70d007608802008024f500b4e880540800a753d1c20805e,
  0x68cbb0002467fa880084090d8000480800b1115a65080380805dd300308080720c41a25000004801608000b51f42508018305dc000a208067c10031ec80021448180204080095f001c908036b903e4002807b1bc000218ad50003ad4304c00d8080566b00147c800e0274f00208080012500e220818809d2d001aa080377f00643c801c08052ab00849c807808927eb00009c804806f414000c0801183471054800c07e69c00c6080489b00067880f21cc16c003c29884c001c3a7cf4006608007db36f1088074183bc000340fff18002a0995f400801357c4002e08001150118988032a9844c00100800935001854803056affc00560b250ed000008803408016cf0a0050804e0804f07001494816e0805f5700055881be08442a30004c480460c111000622a20bc008208058bd00c048806608000530800071072d45006e0838a470001408058,
  0x32fb80044080309100166080e80801997036270804208223870000b48104080202d0286cc806c0807c8b0006bc80400809d31003a14802a080033d08f6e880ba0800a6f2f3b2c800808002a118ea74807e0256280036023da4001646c800000c088d7f30000488048dd6898002c080085355a300808408001911754a88004080060d0064b08056089ecc01dabaab5000a80801b8300454080e8b82e1005540a1128000a348f0c000e0965f800a002c148003008007270074b88050080051500e128803607726c002808001bb012e04803c4000003797fb4c0060800a39056478805402be90002c08012bf000ea880540b3ad0001c0800175018678801808385d90000d8801208002bd013224807e031578002a08000df121ac480140241e4001c0801d7d0031a480963f91c8007408820150001608222080446500062c80be2de2e000200801337045320800a0814ca70000fc801e,
  0x80035909bc7080300807e790174308008080006b08000f1c5dce1008881765000622fdaac00ba048d48001e5aef5c001e080345500572080100a1ac0000e12592c000a080026b0af0b08020022b5000e4106c48013009493c3000018819addf0240016080113901ec18804e0801ebb009a14815c08002f9080033d006b9503140a6cdc00520800bcb0092b880024ee204001c15c87c002c0803c43002a74800a08001d301c680808c0801ce100a508804016d9e800380800bb9038cd880240800ad9003250809a080ddc50002f480140854ef300007c80040801a4d099f24800208003593c72388004081e445001140803c10000c1038a78800608003fd00d49480f20800ddb0188788010316c68020c07c960012a080281b01b2c484645dfe84003a08034190014d08044252c68000a0800943004d1c801808032f300ef6480740801b7f014adc801e061ee00028080006b08001f312b011002608019a905461c802e,
  0x8000e9080032b0149110002085a8c0058080bd95000384802602971000a00801f970162f0802a0874fff00003c80720f3588001a02a6d4002a929450006615ecec01a80819db30000e4823a08014e3003900800e697bc4000c1d348c00188f3924004cb870c4001a0800be91830d080720802c170005a480b2d3a718000c16b990000879076000c40800139019278841c08042050006e0803412901800c0c4339800c6080119b05d744803e0800e57003c10803c09f7780010080325900061880140796d00054075a28007e0308a4000a08003ad22cc988020080a2890063b8800608088610001e48024083574300040480060800b7b007e6880340803f3b0154b08030115e9000140801b4100390880be04a9ac017a0826f802b408f39000280800f0d16ff8080b6048d8400a8dda69400fa01aa90025a08075e5011eac8046,
  0x8151db00011480200801c4f019a74805a08036cd038a38803a080031d025ac4801208009a9245b80805c08026cb001238802a0352e4002e29ac48002608006b90094b4801e14755000ac08001610b4e888302085615f000154801c0806fe90002ac802a0801d87011f58801419e3800054cc7d180004082715d000e708432080df4b005cac81e6081f35d001560803c080b713000fa8800208064c70181b4802a89fd70004808006bb5432c0801c0801a7b00145880920621d4002462f014001201a548001e16b2e400ca080208900a03880060330cc0014080321d085cb4803a0819769000900802008032b7064dc08040081684d000840801e100000d2a9c6cc0440802275000b6c803a5320c80080051788000608054490004ac807808000976558bc804208001371208688012081bd4003cd3306c00d2186308009c03b8100018547fa000ba0e99a4002e0800d2d00177083c0,
  0x8002ef450b50804e080191b002bf480060b0af8000609eea4d00001480345139e400ec1bf154002a14c4680294080317f0026c084da4038c40070080e027001c74804e0800137336f908030081d25d000a508012143f7c003208001390164c880101a8668001a0b296c00580efbbc00a208001335a4560805a038964006836c68c0018080296900149c80de08001910f6130801c080130d010008803604e6b40074690544009a244170000640f62c003805ae6c00280ec51400420800139131820802008000a303db208058080006d0368d0800c0800ae7006e588012080078b003804809808f22ff00001c84860bc048005e0a52e2d00000c800622a5b0004e8c949c01c8531aa400a80800ef912ddac804835928c005007b86c011e080017f0096788002040ab400065cee68007e68b06c00220800d87271d288036,
  0x8317ab0000a4804e080006d08002c503ea09023e088a2fb00002480a8100003558f44c81e6080122b004680804a75586c000c0806899000dcc80a8080ac61008d14800c04cc9400180d69e40024bfb46c01a40cd2a5f00000481f2080625300c27881b00fc2980006080cdfd008b4c8016080189b0041d08030080038b2ef950804e082dd0d00018c800208000d30800503038771005a080a187000244809a1374d800120768fc002a6e061000060804ed1002b5c803241c260008208a87c000c080416b00e3f4801a2029f0001808004bd04d32081ba084ab7900005483d81000061065cdc816808007c3b027348156080002f1d22c080200801625013900807608b6db500003c80080e9f6c0070080006508001c9046015003018159c00420282c00038080540d003bb080a0020490003008005bf14c550804208000c70451448062c5330800301ceaa8007808011e7000ed88054080065505bdf08024114c98003c,
  0x84a16700008480a8080a81d00cef4817a0806e3b000db080fe03471401784f913400480809bf900099c8048081849f0027b4801a080273500089080900806401021a10800c0800a970051988234080170f0074f0804608001a308e20c80920803463000e8080100800049080030103b6a101e80e6210000408004a302047880060f46bc0054080059900336c804e080741b011058802abd4dc4001e08945c10000188038856b08000408113b7000990806c080002f05f028c06e08003d1014794801e1688c0003603496c001c080023307d3dc80063af5f0000e2a2c8c012a080006d0800097659fa1002a027f3c031e081fe5300159081bc29ae8800a8028308000c08005650f14d0801408000c1610fe88012032f2c000c05aea4005808008ef00474c8002080007f031778801e0816a77000eb48006196f900046020d3c00080806c7701bf64801811a49400ac08004e123589c807808000a7017cf48044,
  0x525d50006c15cf180128084808005808004cf02ffb880500c02c8015401f050003275c1c4002e08011e7007a10803e0800151bc0b9c80e40cba74039024cc6401fe0800061bff9f0813e02abb4000a01cfe0003c080a1a5003fa880540318c0000c080032b031b18803c0800fd1086df0803204811c002e08003a105b770803c099048001837012800300801f9100163881349281000022084560100006c80240875c590000b4800c08057e500e91c8002383558001c1a142000960807d59004cd480aa0800101080026900ec6100de08046f903d0b4812003751c01500bae8400042e26cc00a808001f703080481107fd28400760cb520000808005d107d5d0801608000ad0821f48012080dcb7000240805c080031d08003cb00bc99003a0800ab58b779c82180807c730005e480ae0800f4f0e4a8880704d9fb8000203115c00160836a030004f88012,
  0xb99d80106081b331000ccc806208001b73129c8800a0802f45011184808408025ab008ae480a8080689f0006cc800c089d09100005480480802e0700314480720800cb91700a0806802d0d0009c0800751590d988216983a34036654706001f608003770276fc80361b9828002c080078d00ab10803c080f563001e988010080017508001a3052d5901220802a830009ac80600247f4001008000df0206348036080023901c2d880420800737066c2480121affa0001429f3a8002a0ff62c002801c5fc012e137cf8004e08016cf0010048070081522100035482ba0800f7f5b5b08801e080020901f75c807c08000470ab06c85000801bc51768dc800608005110055288004021b4000186685b0000e3d78dc003402a804000ed7bf70000c08006d9b120d88004cfccf0001808000b32911e0801407c778002e0ac25fd00000c809008030230a74b48002c96f58004e2099cc0016,
  0x80071f0208108030048b9000b21800007080003b222b9500200801d9f0008b480061bdfc000700801a230131a080c6080934300894c809808001eb0f736480e4080008906c54480fa03fb58005c0802be701b0d080ee098a4c300000c800e08000a708001d3200de9005208000e33dc37480240871d070000b4802004a2340060082b375000d0480221a341801fe026e5c03f01a016c00669448e0012822ffd000600692b00064082a2b10003d8803601b5f4001a080783500f5a8800408006f740116080727315d40038081c4a50002cc800c08031c30005b48052518a3000500800509010570804608003971016c480b0080089b01013c802a0826fc3000b90800a526c8c006e080035900e380810c084413b000108802a08039bb0327e481c214181001d02b1050009008008db05f1708084062b8800523893c400061a1d98003c088b6000060381b4002408000c1138e048032,
  0x2ebe7000c6370044006e08018c126e3d8812a04f16400442482ac002208010870453d8806204e21400300801511042bb48054080417700b24c800a31174801280d0eb805521b529c005e262068002c9dcb80000a072bc4000c0804505002cc4806cc931d4000e080157d0066208028030ab000da47956401380c44a400a608079ab0017a0800c0bcef8002a080061f00c504800213b3100096a6541c0010080204709db0c801e08008db00bb08806e039b84000408001e7080021d00ba25001a0800e6b0059b0805e070ee4003c22ee64001201db6800c008001f7273e888018080067f0f172880141e5260001ea55e64001008052c702453481940875dab00012482142e118400de08a3f7900001880c6080da0b0007448294080009d28c314800c080006d0800101ab549d0080221b7c005408049b5001c24803c0bb6b19000004801e,
  0x16d27400900803509041c64800608956570000c080664d7b64001e0800be9008e0880840801613018630807e08889d9000084806805fc14002e0358c80036c2cb8c007a0dfcb804cc0800905048f90812e0800cf10864948024aeddb400520815af300055880080801a7b000b688028080a7d100b0b88086200000b1d3bb4807e0ba5e00078026c500040067dd000300805c6f000cf0816a0395cc001c354bf400620802543053fc08046081626b00065480e4704ba4004a08000895a062880160809e3b000b64803807fe7c000a080b54b0003488068080015d01fc78807e16bdf4032208fa619000048802a0813e0d0021b480e0080becf000eb4807046b32402a008000b55794ec802608009ad02cee8800c08014a1004b80808e0801c3d011334800e17391800180800aab0015f880580831edf00016881580800bf50016188018080ed6b000a1880046a1b800002080d5590042748046,
  0x100000db4be68c03c080cd3d0011a083c2080283d000664823408009f54a1a0c80d21ec3d00064093df80002088b6390001048078085eb0d00008c80280803b1b04d5bc805a0642300030081198d002250803808000a30800329017081002408027e30057588022bbcd4c001808067190008f481760a339b1000008817a03cfdc000c08000bf31613c80700861c190000fc804a21381800220801a7d002394809c0803533003dd4802408000c508001bb027805003208003df00c550807e0800067080006d0cb9bd02b208031db00073083000eb570002e22adcc00060803e33000e888066080055d245b8c80420800aa9002a48800602055c001e093c3750000308038080008b1668e0800a08836db00012c8002568328006408000e50a5a808026080259d00105480040800ac100471c805408001df021bdc8024080008901e54c812608002a10bc970800e37dd1c00d808a7e400240806f610120dc80100804a81001b6c801e08115a90007808044120d280046,
  0x30110010c0800d3d00181880d40803401000af080480801855015ec080580fb310006c2a2e08002c0d00600076024f54017008006a309eaec817803102c003808a14fb0000dc80cc082e79f000094806a07168800029386fc000a08bdc35000030806008000ef0309908084080013d08001c103af99008add93f4004a08015290010c08060080006b08000df33dd0100be09ca0d500000c801e0828e2f0001088048080be0700034880980800b9b024d78805a0213c4003a4903e000b40802291001ab8828403b05001a2080037709362481dc0804eaf03bc2480100804ea101edec801a08b64b50000a081da030f0400ea08014990c3dd88082080018dd602b4800e532c7800340800cbb068070809279d27c000a1b95b800aa79a39c001c08004d5008394803e08058bd000550801c08f694d000018802008031190288e8803a08069d30162e4805427258c004e08142000326ec4040052,
  0x80014b0ecf3880060ebf04006408056ad0087e48074080025f05017c8018118a240010080087105bfa480360811f87001a708006a57044002619dc08008408000ef05c17080902ac8b00046080594b0004d4802408002f500f744801e080021d08002a5007801001206348c0272d9d498006a022c2c002c08abd4b00007c83f005ebc4022c030f9c000208018b923f2d0803625ff4c005427ec5c004808085fd0075948046080017f60bee0800c312fa8000c792bd00042082e3a50000b48044402cdc00fc056dec000a0216d80030080040f0145f88032080d0bd00040c80226d3230001426601800160800869b4e43c8012080dde7000e58802006c4b800a6080013308316c804808006850112a480380801a1701c364814e04719000560806c9b01c24c800a08278b9000510803e6e6a04000408009d90019a4806c09d9bc007e02815803a4,
  0x804a45042b2c801e2e09d8007834b7a8010c08029830ce40080c206522400060800af3002d5080d63e3a9c0090081411f000cfc800272d12000163783fc000601d1a8009c0808d9b0003f08140080654d013eb080220800ce300147c803208f9c800ac080000d08000d32a6b1104f80a7ac0007408005a7062df8802a08010bb0037dc8070080933d000504802608005b301010881260ead24002208010fd0023b88150093a98001a080bb4b0004c48018537e2c00300e071400960204c80028beef780006080ecf30009b4802a043878009608085b7000f3c804e185640005008bd58100002080606a12a0002808058f9007b308038080020904f7e0801e02c72c001c08069bb004374802c08005bf080065500616501fe048d88016608000c703aee482c408008cb030414809807c13c005806f0e4004208059bd004f20801208023a702937c81f40805bf3008cd48006,
  0x1164ac000a08006f1026c40800c080114714d5e88072080178d000d8c804e0ec4a80044379e2000047102f800120a683c00200808eeb00099480466a3728002c229b70006679219c0004b4009c004e0800071030ba0802a08005f3007dac8054bdc1ec000233aea0005e1504d4012002a96c002432103c0066487a10000c080555100b898860c080274d000960801808019450bbb3080380818c97001b8080400800089080031301e30100360f4764000208062ff0036b08082086669500021c80960800035080003d1e32a1003008028f70b1c0080660802467002184802008002f9a5c644800608099d700252880420cdf4c009c0801d6306d3e48018080009d37ee9c807e08029e901180080c033988000ee080467f016b0c802c080065b0905bc800608000c1351c40800c0803f7d002368803a01cb24023065afa4008a08003d1c09140832202db040012080749b00adb8804a,
  0x37658000c483230001e08021dd00526c80180fbb7c007e3a3018002808185e90025f880bc08495d10002208042080b393008c5c802e204540004a3eb4ec000a0802755052308804a080136905242480180f338c00240819bb900217480d82a4b3400b40800b510cae5c83de2df998027a4678a400900cdd0400300805c47008124804e116628007a0833fa100008c800c0803d1f00b23c808ad94798000a081539b002cc48008d85624005a080082900d090809608a2d4002e08011ef021c48804e08008bf0b12ac804404379c0016080084101c3c880240800199065cd080380ed820001003cf0000080377900040b407b0006c080fe69000348801e0800641639f0c807a08278db0001a882c408000c7080055102a261069c7e6da8009c05531000060805fe7025e14801208001af069040806a0800de7012bac801e4e81f0002a08002411764848044,
  0x17fca0005aa04a24008a7c6c680002282db400ac4586dc009e080078b005f00818408009fd0245e8837e3a245c003008000c7012a5c80127c00c800c2092e6c01fc0801ae306b36480c80806d2500247c80360800d870c37008010080010708004550169e100181697d00060080048baef51080540ecb38006e0801e070cd84480400804bdd0019d480180800409d64814801a0802ecd001bc880180afcc53000008806a0800a81005c4c802a0492f0003e0edd4c00ba1fe74001921d860c001e081ca8d0000a080124b9d3c00100807d1b006da48036080015b096ab0802008003d728faf0811808004c16f0540808a081943b0016d4800e5e8130005231f28402040800bfb025044815c09e640100000c821603db0000de0e56a4001e08002dd03e0e8801e0800a1f4cf68c80500800cbb00862c8054082f2a500066480220800f250018c08050524b60002e080b21f00138c806e,
  0x805c7700f30c817c169c8400ac404cc400087916d4001608220670001b0800c44326800505a0e7800040804d27010f50801a1522040096ab93d0001e045364022208032cb00569083d29d3fac000a0d7d78001a02b384011808009a9016824805a0802479002ac0804e2d2f340060080521f0008f4800c5416a4003c082317f0013ec80620802e030017b08006080d27900016480120821da50000e08010083b94b0000c0800c080d489003138809e076204001808000ad019a44800a0953e801dc100006b03ca30814a0ca384012601a53003f03c45b0002208057b50160ec8074080040902bebc80129248e0006a04cbcc009c0800503002f94800ea9b1580004189870005008125990049108088080059506060080ba080403f029874800c080158330a68c800c33f69c001849f9ec002a08006f73be188800e0b7c0c7000004802e,
  0x8005d109126c807808007bb0402cc8014080064d00c5e4806422c554008a2598a8002c7e178000601a9ec003d078eca0003003bf40000618597c003608004e1003e28801eceb2fc007408145d9000d7c80780810895001e5c801608057d300502880367be0c4044004fb0400a203fa8800068c21fc00160800955029b20803c08025e10017b880b0080556702f078804c6ec010001e22677c000807481c001208175a3000dc0800a080094f0223bc803208007eb1ec1e8803c0801393001a908048520b4000660808c53000964807615a0080038547eb80042080127d028bd4816c0800a4900f45c83860901f0000a08042e3000ec480201846640076080064700663080180a6d4000a4496e38004232b0b400a60800397024f1880ae71bfd400080803067026efc804e0800edb00596080480ce7b00076080057700d9bc80b4,
  0x5181bc002208003d106f3f08032b1f11c00160800443b77500803c2a3ca8055a7abffc007208001150719f081de14244c00063ea3d8000e10a01400060800f0b002f00802a0800d030016e48018aff28c00820800af1044b98801208149e1001a64803808297cd000d4c807802110c007208016bd136010802a080062b00405480121bb498000a15c9b4007e08074a7000fa880aa08161f90000f480880226ec00d208004a3019980800609405c00c808120df00044c801c08104090001d480a20803b5f0128b880500807669003368819c1ee190003c043758010a6bdb0c019e09d358021c08009e30037d082a008dd90000608003370181dc801801bc6400646343ec001e08004cd0079b08030ac4c10001428c5c8002e080dbcb0028ec802416134c00c8080cec900034c801c081b03b00011480421fb7c800480800e7d00b748801e,
  0x81374d0015cc827608000893491d0819a0803235009d9480b408001b708001d308069d000a08055790012c0802608149a50004fc800a01ba20000e037144000c08030230550848018080060d0062a4806608002771748f0803a0800e5d000ffc80360800a6126f310811408009e30169f880320c63ec00283d42ec010a0802c39003be0802408e454b00002880340800cc70045f081c80800265366ae0801a02f6b4004607ffe0001e0b337c00380802b6f04de5480c6080fca70001d8801808009d9001c58801e0800af10e9d648070150ec4002c0d691c05b80833aff0007ac802a01b140000a2bb1bc0030080a5e90095dc803e08049d300061080301f0f3000a01e027001dc24774800040581d000120800107080020b1201ed000208256bd0000f8804c01d190002c056d980012075f1c003a080011508003b90552c1005608c349300001c802e8d6dc8015ea21bec003a0eb8a8001a,
  0x80b37d00015080061d892c002a080207d00e2b08110080020b0800233017e7100b40818f9b0001a8816201e4dc00ae221198000a0840b25000144800238d0d000303974b0006405f50800060dd40c0048973b3c00200d0484001c0a40c40012080576d0003f0807e2c0814004208000b51cb8d0814449b6a801ac0807f150009d08088081c38500024082b80e72100068205700003609a25c0280080016106542480b403d9a400122b423800180818ca10002e880500816df3000688802e0b8a4c000e08005090037c0807e18e944002a0bbff0004cad74c8000e6c6634001c08090310003848026040c28006638af2c00b20d2288016e080036d8d81fc800e9826300006081520b0000d480420802f4104628081860801d2112686c80760812eb30000d880a408144000240801cf3000da8802a0800607002b848064,
  0x80341302391080a808004c708007c900342102a208048a10058b480343a8654002408008831bc9848048080433701736481c808032f3052374800e080000d080028d53d2f1003008002d71b58f08004086238003249372c000a0efc70000e08034af0072bc800aa9746000680800ceb084d70800c080042d926d3880720803d7b04b92c802e14f568001408552d3000170801208068870117dc80120800623043eb8800a0803d7500e7cc8426082248100073880741c4780001e0801f910040fc8052080002b0be6e0800803677000460800a9300e96481d00800eef00a73c80c6080010f080046901af69001808002e7012128800625e5cc007620307000200800d8b6559f0800a04b744007a0803f0b000608802a33a5bc000402e044002c03e4dc0084080591b020d7c804608006bb77b860801e08027ef007df4804408014cb27f71c80d0080033d09bc94806e08001fd08bba0829408007792e7548837e08123bf00013480280800065056cc4801e,
  0x8002f923a168803c389a00006c076ab8004a0b572400460800a85006078800608033f102a234804a10046800f6a9a4dc007804e824004608000d36e4c00803c04522800500803d3f00b3188054068d40004655725c0132080065b01b1b080c808324000520209f400a2080ad5f000df881e2b173c4012604752803180802267074f1880181f5488006a1604f40026080203305d4e88016080047f022f7480e608005db185fb08004536fe8003c08007b502b65080140800d211123288040cd5a38003e08000e3050f14807817faac00307dd39400fc0800d4f00206c807c0cd95c000608007dbc7b96080b60800b990050748010080359b004ddc80cc080051b013d34806008005bf91e2c4800c09118fb00003c806202b220009a080091d036564804208002e330ba188006082f555000a748036080062b5215b0801834a7c000240800e3b0243188084,
  0x800acf007f20800e16be2c001e08004a90094188004080080511e380808c14b918025808003010936688198819188000c080f11b00035080280e77e0002a080a75900bab48018080009708002091592c5002440dfac0008046bbc0052080018d2a4320804e08004e104466480b008003d7582c4c82dc03f124014a03d4c8000a08030d1009a7480360801693001cc880cc080b6ef002ac080060800d1f002b448036080017f00dd88806008002950aafe8806c081330f00033080020805c4d002a74801c0354b4006608005db015408802c0280d00036d26fd403ac02f0040024bc10b4001e087929b0000a880980801253029c98803608165ef0006bc8010080009508001f3219f6d000c08082f9002b14802004663c0054081cd1b000134805a080863f0002c8801608005d5013614806c0802da1008fdc803c0803ebd006e94800e306280001c0800f4f1015f8804aaa6df400b850fc7c002454b8bc0042,
  0x80010d5760bc80100b61fc00541fb474009c08000e51da3e480180821035000bac807408000b507cb8c800a08011691bf5d08008568de0004013ffe00006513fe4000c0801cf900e04c80485d89c4003e329b30003a072c3c005c045064002e16d2080078080ac45003c78802a08b819300009c808c0800dcd023b94822c12fdd400180da40c0012100c20000c080336b079698806608010a50036e48018091cd1900002480560549a000820801d350ac2fc806008000fb018c54813e033660001a036b5c0006107f20002850d390001e08011d102c934800c0365dc000208150730001488018080305b001828801608001070115bc805a08002d7131988812c0f627002000838f000660819f2100009480880e022c00da21824000342cdbe80008279d28001008011450071b88012cefea4006218a2400130,
  0x2c1f40016084392d0001b0802c054c980040080a97f00028880ec0817c95001160800a3d865400c20811aa100077883a8024718005e093bf40008c3d5ac00040800bc30088148008080d50b0002fc8028080161b128334803803a4fc00220a9e9000023b281c0046080002506930080080800377020930804c081ab4b00085880a2083df4300003c80fc0815bfb00027c843e052c200014080155f1fd8d8801e1ce7fc002a0806c19007b98803668c67401fe0cc680000a08000e90a0c2c801a0e9f98004606e514000c0800e710a3074801222af1000202924f000300331300012080396b000914802a0805f7b02aff8806c0896b3900008080d68706fc00d40de6dc00046ec4b4000e0801147026a58803408050b7005a608008080159702123080302540900028023460014038fc20021cb32ce801e0080144500fc588126,
  0x2403002ea088712500003482e00800dff155acc803012c33c006018a40400180800c3100c21c802c02500c0076506ec8000808005d52d4bb8804cabb520000e02519c00669b70580040043e780068421fd8005a070b74001e0807115000e48801e08034130006d48006adc1d00010081263b000690806609a205b000024800c055e6c0026c7d36000061536ec00a00268140020080008902e9648202080118d02b1d0866c08007cd021d38816208002a100f7d4801a0800a930017808006085bf210001fc807609ba16f000018801e02ba4c001e08006fd013050806044de10000208002c513e4e4803c08005771a66fc801202c530003423a9d80014087c5b30000a080182e59100040086d8790000308014080074b00f518802408018fd000d0080040800a13010308800e95399c0142026ce800f8081fe47000088804201aa940054,
  0x8008e195c67080143a4108001c0bd390003009beb0001e027894001e0828aab000528803608026590c92f480149d304c000a08029c3001a7080180800eb9045a80806e080009502195c80480802669024d9c800a080006b080015d0de30100201dec40001001bd200036033b64002a08000ef08003fd033421007e0801e71001e3c81b6040f9800864467ec0088080777100719480060801163005d9085d808003fb433fa0807650ce4400380800727011a7c80ee080fa6d0001388092259ccc004608003ad02911880140a55361000010801602079c0012080002f1e3e40800c08000132a9e28802c16bf50001208004490183ec80160803635007380801406ffe8001c0c43e000440800265017c78815c2db6200126080dd39001c2480fa080051506f120800203c9ac000403de54000c08c379300003c80020abc067000008804e0803c43035494806408071c300074480320803d1900799083a0,
  0x800e5701bc7880240808c53000cc0800c0b00b80020028828001e44ef9c003c24d24c002408057a100182c8066191c2000840800049080017b0ba4a9007e0816789001e2c800a0209e80074507aa000040405a8010e04ed8c00c062990400026ab2f8000a08000fb01dba4803c082584008c8a57a400a8097e04f000014812414879400b63630b004ccc11e0800268a596c005a063c68001e08000c702a9f480360800265068770807608006d900dbb4807e0fa458001a08143290026148072041a1000520801b05009f9c8066029e2001400803565006ce0803a0a92cc003002b3d40038085623300034c806a08017b903112880506080d8005e08003d700a2b480140375c40036082abbf0000b8800c08020c5002300805812d47000e008094010003d083d266793402ca88e8a8001801f258004c,
  0x22990000605b4140016080011900cb28806002e4880024080096b00cc3080560801b37001d9c80a0085324f00003c804ecb0478000c080239508df90800e08022910012dc805408087a100578c80cc0955a8300002c835e06cd9800125bb0cc001208001a308001c902cb510014050438005e06738c0218080247f02f65c81a2037338001e3f183c0084080c211000dd480a23d7670005a08f36400061523d0000e24af94002a08001cd009f8080060800f4f009754808e164b98000603a5cc00b0080013714c2e4804008000838c5dc480325f5f58002209a586100000c80204923ec0018394e3400240872f670000c4801c080101f008e14813e08007f700a488805a0800409029e1480d408007c300259c80701aceec0050080059901df2c80e2c3a668032c04ba60028c081efdf000138807e3f40bc00260800fef00e200806a0802e6f0021248012,
  0x5bb38006c080041b006b80806c23ea78006a0800b6f283fec80186790ec00c00803a8700326480da082e8f70001308466080ae6b00057c803608006f10e4eb8800e0800b0301fe7c803c334784000a08079b10090f080cec0b9d40016053e08003e23acd400340849c6d000234801e2452c8001e10035c00cc080067f083a3c802c34a36c01900ac854010e08001fd50a840804208006ad007164802408394bb00009c802c30232400040845d39000234801e65bb780014080243d001670807008006c5011c708014080438d016c488022098752900000c80562c9d58001eda128c0012080010701827880420ad20c00be080004705f9b8826c19ec80001e0801087038894807c08015b5005f34801e08004094fe5d081e208126710001948076080006b09d920802a04574400da08000e9080042d01554900100ff28800560449840024080026502b96c835a08001e7080057700aa310060,
  0x5e5eac00180800c910195cc80140830d570001fc804633beb00032477cec00103aed8c00020c4318006c0c11b000a208002ef16063c804c08006cd036fcc800208006a1007850810e04e05c010808007bb0077bc8024071bc4018a080bedb0004c8807240e5f4012208003f100dea0800604f1fc01840800c89027f54822801c19401040807e35000a2480e2068970003001de500020080204d02f030803c0800e3b002cd88022188574003c9f4344015208004cd00df88806003f02800040264f000141530f8006608000fb080028100f91d0042080012508b718801c0809301005b8080b60801795000eec80e8083f76100005481682776d4006208009ad007d5080ee58ae1400020644b002e8080020b009a00809c0801d4b0150b880040ca2c0000ed35844002a081d4cb0012708016080795d005844804215f1e000182003d0008c,
  0x1852e8001e0801f0d003544803a1a13180098089fb8f0000388036228b3c011e080044910d55081041da60800060802ccb005dd48016080138709aef0801e4984ec001e0a9098009e08098dd00049c8306091497700001080c40800427077718801e08031d50014dc804e3f8670001a0ca49c000a02119800540800d6900c240805408019fd06598881100802d3b00284880be0f276c0006a56810006208033250156ec80ac0c4734006207993001b4128b38002c0802e9d00da50800408002653c43988102080079d43ac4c803208000b308001c90362e1001e235ba4000a0800b8900a5f0807208010f346dab480b022090c00a00e10b400a40a9324021a82ddf0010408c922100003880e207d45400ea08003f50133b0809808014710cbec08088080025708004a300de31002604a5f4019e0a4766d000008812a08000255c475c80ae080ece9001a58802604b8e4001c,
  0x80002f08002b30b7bad001a08014b10b17b88072397fcc0028080260b044acc805603ae28002e0809e950007bc803e2c7470001609501d300000c800e302678001e183bcc002407ec94002808047ed004f448116044d580012080050900ad5c82fa0804c3300c3d082d0080138b004f7080d203ccd40060065d34018008064f1000bd4801c08010c900945c800c080457f00063c802a069b28008a2e0a64001ab55280008e080963d000a8c8066080413304b1f880240355b000149b5c180028080004f07b6a880425b842c00180804db100060c80664242a800480801279001f0880122b3464000c26be3c001a080010101b0b88066080017b23c5e4811a14d178013c080006b0d45e0814002b3a002500807c3100b7c0801203020400180800d3f4ae9ec8012080101f23f20880260800c25001c54802e08022630e8020808a080051500555c805035db84002a,
  0x49ac40036797f4000063c66240050087332d00013c800407b3e4001408494c01067356d80036093c8cb00000c802a04dd78001e080aef50002948036080030100def080500605b0000608132eb000104808e08008ef002d48807a08025810008b480e40ba29c0042082d98500087882160801b4f038d64847e04734000600804021000d80800c2d304800aa08026530b6ef480b808005fb099d448030d15f14001a02b3d000100802f810006f0805403ccd8000c5a933000087a7b60003ccd0048010e08000e311a26c804008004b100b814817c19b13c003a0538e00014081307f000b18804008000ef020658801810cb18000e1955d400668f756003700800161080017b161a0103d808021f50007b0801a24c2540036895c7000043aa838006e0801b650010348010080427d0046bc8054080204d000d448012072ba00012,
  0x801b550641d8806c0289d0001c17b218000e080325d00ed3480240803eff000cbc80520829fa10001b0800808002332f7ce0801e0801a5100132480580802d9d00435c800609c0d80012082e5fd000054804408536ef0000dc80840800e355f9dec802893bf640008445cdc0004080011910c43480740c6854007c0815001000b948054dbeeec00b608000d3014f788136394b6c01ca08008bd010418804c2a090002661cbdac003408064f700120c80360598e00008080010d0124f080a8bc3e0000040800b5d009528816208007b503300c8108080d82b00066c805c038ef4006005cabc001edd3bf0003408022f7002628802a20253c003601da780002189304006c080031300604480100800025080c4c8050080686b000ea4803c062fa400280804eaf00366c836208008ad0b8a608154080092b05bab881760802d4900fed48006080009778cf8080fc0809b77006bc8802e,
  0x3aead0006608023330cad54801c1078a400780a781400140817afd001fcc801e086c0d10000c8803610b34c000a0835b9f0001f880600810c8d001338802c0f23600028080119b008af08152d7bde4025612da4001d608022b7039fbc8022087e767000090804e22fdc4002a080380500702080b00a0a0000540803d7b005008812a08081050002c4816a248410005a02ab74003c0b5e04007608092030004f88038080036d36270880340802ba30012c08002cfac04007008127c9002a54809008003a904362c801a08019cf001ac8808a080003508001011fc22d0076201a98008408006d9006c0080de73f6d4005a100016f0137708008080083302908080ba5130a402f256305804ac01e970000611b9fc005805627400260926b39000028801c117930002a08a7e4300003c803208001f703f778802a088dbc004e08012fd0016a880226c70a4006e,
  0x80005908fdf4800a057f30001202a534003c081d3cf000114806e610e58001e46ac2c002a0aade8004602f1fc000808001510460fc80060803f79000bc0802857f750045c08005c900ade88276100002b11c574806890f14c001808008db57d52c801808023510669ec80940816fd90018248026080a243000718800c080017507cd3080040a6488002414eec00044080e3fb002b78800642d96400420803c01010838804e083e240036085420b0002e0804c08008bf006138802cbfc8d00060b57b300040966c3000da08003a1102aac801c0803fe90003b480560c48f80018080050908c3d8809a0800ae5009834801408163f700023c80100c29c4005a080024b22ed088054b616f002ae08031ed000b8c810608006f100b928806c066db002d22f5544004008000a7080010769849d0014080ab89000af4800a0800e870010508008061d60007e0aed0c002a,
  0xb2ee970000088004089271700006080989871f0002811a8a00050080bbdb005f00804e0cb464023a082464d0008b081f8d3de00002808000470800089044a910012080014b080028301631500080800617392a14806a56e1e802ae080079dad249c8112069dc80218031718000a8923bc001273a340000c080029506e988809e3e6f44000a0803eb90055388024080010705c3708056080008b08000ad1cd48d0084688b0400300801acf003d7c8034080883d0010ec80120800a7512cff0801e85a46c00020800b9b002c30801c080024101baf8803c08031ff000780802c058388000a08108cd002bec803c025944004208001cd08bf38800208005ad04e40c801c080017f09e12480360800a8502c9d080da06b8c4003c75cddc00c408384a100039c802a08047990016f8806c080019104e99080500801b41006010804026c3d00258d308c000324c411c0012080169300a708800a0ab93c0050,
  0x803afd0005a4802ea57530004a0806641001c1c80362e8c50019e0800dd302783c810268d2b000040802cb704a4a88008dd32e800480802c93014218803a02b404009c08000c70d08848020080109d06db8c800a601a580012083b54300069c8042080013d01ec60807846ac7002c6081201700320c80120807bd3000b0080e20801d390027fc81442fc82c001e1d33e800e40801d7b09abf0803208017270f8854801c083bd5f0002f480424bddd0005065ae300036022e2c003608017330a347880580741a8000e0801b2f1c6abc80780800445043ce4802e080009555140081d0082ede9000260822c0bf92802120addf4024c05899c00c00929dbb000014801208446b9000038808808086b3001488801808004d5003cd8800608050470035648038080045d1cb4fc801610ddc000240777a8002a1ccb54002a08062d700eaf0804203c1ec00560801bd9086fe0803c,
  0xae5bc002822cf8c006008013f90078fc806e12f0c80112084ec6d00011480c608003737d89f8803005de8800325a563c00900806b9500298480166371880008978ec80030080483100bd888022082e49900011480120816bb900015080bc0826180276080032908006c5004e5d003602176002d628e0ec000a116520000208058ab02aa9c809c145904003c080a4d10021ec800a080df330001c88098080246b0014c8809008081af00062882526d5eb4001e0acc1800100802417002fe880d208332330000fc802c08011e707661c801608005bf02c2e0803008003591e9480803c080013700d9c8800eb11d8c004633eee00024bb3e780054080e851003330804801eba000421b7a4c01080819b8f0004bc839c0c2a84011008007ed0045ec811a085f72f000040801c02dca800440800679598700803c06fa780018024118003a08c617b00003c802c,
  0x800fd903ba308020080004908003130362910016080e3c50035f4808408003c70bc6648026872dd0013e08c331300001480f4096f0f7000024838408040eb03de2480620814c3900124082b80810e770012b0803444a04800140d26400016061dc401040800161080026901b0f5000a081716d000fd88060080c6b9000f18802007cda8000a03672c002a49d550005a0c98040030080181d0ff744800208001fd0463b8806cc2722000ca10a8d40032089006d0000f8804c0811baf0009f080560803c6b000494800608004070303b8801e08005291ce224801e0807051000460809028d6c0000a0802851029fac80aa03f4d8039c08056390026e0816e08883400f6080098f3e20d8801e1426ac00223359b800120800355024f6c803008009772bbf24800c436524005a02470800420ba15c01940801edd0c034c819c08005cb003aec801808c9e5700008480980800ae502ba5c8046080033d080044f0072d90002,
  0x739380012144d14001e08145f9002fb8801e08001e700ebbc802a0407b80030d384f8001a116fcc001e08014e301895880300e2778001c080a4ff0009608086bb541c00641800007cd15d4c0262f4e80000a082a63d0000cc800608011c521dda0802008002810112608066088aa99000034808a08015c1020bc08018080041901b0b0802808000830c414080f612069c00300dd2bc0054053d9c00606a4e1400e00626cc00760804d0f007da0802008001010195e08016080055d262f2c80ae9c4b4800d8435168051e8214d4004207b8180048020ca8008429cd7000300800337004b70801c0219a8005008020e3002eb8800408000ad0800305020191003c081458b0001c8804208000e90308f48086034538001c08001a308001bb014b51008408c6bad00001880500818af3000f688010032a780062a23ca40034080007f0a32b4813450a7fc0082,
  0x20aa80008bb1d3800728bb6c4002a0d22c0005e080019104224c800c1d5c2c0080080202d012e2c808412021400220800c9d08e020800e0de0a4004008013d50c897c80305393dc002008000e508001df0a30b5001c080113900189c80020adde800581105f8006e4113c4002208dc7410000488038028e8800cc0801bf70010d08088080006108000b302c4c101626236f4050a34879800140802c410304c0801e0801bd10009bc80dc083311b000234806c0382a4009814ddac001c080275501382480260800a61185ec080121eaabc0016080013d0962d08062086866300005c802879cc2c003e1bdd20008208000fb080049d01c8550008063acc004875450400661688b000820800469003e7c800228b9580094080118d42ad4080504f652001f2080be75001dec84b0068ac40046080009d05091080a40b6068005e080089f05a24c802a,
  0x1bb9e4005e0a12b0004e03584400440c6e6c003a080386500cd98807e080020b009f0c804408034f1008294800c0aa7ec0096192010003a08082c70005c4800604fcb000180801a2d00cf608060081101d000120801a0818761000614818c3dfedc04e0080013d032fbc82b810159c000608632ed00002880280525a8002c08001c907397080940801b730186488032181e64002e0800b1102e6c8800e121d5400ba08002bd1c08f8803408063b3000e108078080011b08001f30ce9a1001e03e79c00129135000054247d280006035bbc0036633f60001e1f4b8c0012d3ba80009e080022301867c8010080018d00f594849208024d9094b00808cddb10800420800623228fbc80280803c5b00083480f0ac8bf400720861ddb0001b081b20598fc0040080cbd5001f748080268054006440da6c00365c49a8002c08013f3000c2080ac,
  0x4c7e38000c1945e0001e0800a75002754801e080044300b5c8801e0800d3d0b931c802608ea60004c08018d7001728807e09ca14300000c8006100009d1f158080661b606c00440800b290084bc801e40d8f00030080a079002270800c080a529004cb88022080f21b00018c8078080110b004fd4806208000e3688e808136080817d00782480840803f6502052c80060800d211491008008080446f000fb080780800269018e0080225c25fc03300a6e33f00000c81c40802fab00d03482701ed4d4002e081dfc30008e88018080015d08001cf00d699000608007e100a9ec804e08004815e5b408006080019106fb7c801a08098000160801db31b912c8012080041907ac108018080001f0b370080680817b4f0012108048028d2000a20800cb3130dcc820402f53c00f003b234001e9b6048002a2146fc0094080081500258c805c0820a65000f8c80542a2714003a07a778006c080052f06ab3080d208011c3001eb48140,
  0x4d88880004080227f01524082d6036d14048608012b301369881f208228c70000b480180800593080f94804408006f10055848006373060009c0707c8002e3848ac00680800b9b273df4803c0800293038e4c800a0ecbb000a40634d80024196fa00012084b9c001e11df80001234707400040800373043584801a048620000a08006fb00e40c80140954d40052080008320e14080440800599015338803a0800125019d948488393a24000c080022d00a03c8096080683b013e708018084f96f00034080240801a4d001fb8802a5afbbc001e0810ad7000218805208033b900d44c801e0800097080040f05e189001a08013af24395c8028080005308004c70c579d00f20804ed1015260836401d8f8002a0800175052f8c80b00811f6300014c802e1000013524b988018055a58001e2e96d40002080010703b8a880120a3fdc0006257258002e01b60c02de08012370338f082ec,
  0x6518c0005e08295ff00015c801408234710002d4822601e330002401af2800f00801fe1157e4880ba080125f01f92c80862b9da800548e93c0004c5b43b802480812ca3000a1880dc080e585002a60800616d55c002a7260000054d611d8001a1000029856eac801e0825b7d0002a880a2cd6d5400f608016130972c8804601dba401080800d857f185c802a0805471034bd88008085d79900021880480a7158000611f5e400ae08824000c4081a53f00016882524bd88403b0037a2400ac08004cf0a044c8012080341302b038800627e4cc002608018b31286e0803402fa1800320820fb10000d4803a086cb7b000060803c080235901f098801a08d9440006080017b4acf0880a040afe8002c17bc7000548e143800300800e570166e88022271fbc0054319f2c003808086e900ad748058080012504dbbc8044080e39f000dac8036,
  0x803b2d0009ac803018254c001c080076d00ae248020020a74004e08003cb9aa65080161d1b94004e5a6b580044086df9300020080dc035c8803ec080338300169083c60803cbf0005e4802e0800eb9000fa88006080b477000f3c800806248c00700802b27006b1c803e33c6500012080768500125c801e0800ffb131230801c08002d700e14880060804be902f76c80aa081a4c700008880a6b34f84005c084103900004c801c0801f8504473c80362d0930005408002bd2f3658802008077f900ab6880ac0800f29131a30813803c0c0008008009490a8f4080603d9400015a6f297c00cc088637700006c80ea07c86000840802335001ff882e40801a89003490804608024670ddae480721706a0009808814a9000050801c0800083080020b1b8bf9000c0800097080055103dc21002a06f24c001a08058150003b880601687d8008a25e364001208000bf027a60812c3604e8003c0805ed90005508288,
  0x8df93c0068c69dcc014a6a498001842d3738005008055c9000338801c56e320006e062174004e124bf800180d5c98003c080064d027f808034056d48005408004a301ca10801eb2f22400b608001c1080026b042159001c22eff0000c0805a0d000348806e048f1c01240802e0700669c857e11ed78019008267250000d8802a080006d0340bc800e08cc38002e5aa0140068133e34001c01c1940044aad4e4000a03e8c8003c08005abb0f6d0801e0668dc00780800053080018509d315002008005b302536c803007d71c000a08000c50537f080680801b3705ca208036080055d0b5fb4805401dbf400340e2e6c001ac9f4f0005e1000199011e74801a080017b08001bb091001000c9bbd48000a87966c00440800557003d048046082308f0012c08078318f30000c0812f31002a18801408031ed008510805808007eb02bb60800e,
  0x6e7c0000ebf1c6405402a9dfc00600803cd1003c1c807c081001b0012b4803019026c0066080546b0015c080300800dbd48a9e0800e0804bbf0008bc804008025930a722c803c08000c707eb7c803c08050770203f4805c080b1f1002c9c801e0800b8900992080de184c840046712128000c0b6e80004208009e301584c802ad4da08013e080042500e39480de70ee7000263b9f0c0018021bcc0082080139d003f308242085eaa500016c8436020d0000142398a80016080122b001014801a089a477000058802e0815bb10000cc8018214734000608000c10213608026068b4c006415e964001a08009050031a8803608052450130dc80060801a2f0ea1608034671088008c08001eb118d20801e25240c008e098ce8045804e1780022080051524de2480a2041af000180dfaa00026070e74001c080179500111c800208017ff02dab8803a,
  0x803929049aac80de49552801c22fb5b4008c080122900b65c8094030bc40044080486d00f32c80280bd60c007405b1b4001208020fb01b23080b205c18400148d57ac04ea20adb0005c09f718008408001e700ead08024081c6750000b880166f79bc001408088f300134c809a069480005408079a3006be8800c080006b0459c08020027e800052080011907530c8044080013319f5ac8010080014b012a8c803ea27da8001cb9a48002280800757635d3080020804ac3008e648046081b7c1001920806202bd2c002202d8b8000808121730018e8801cad769000080834a230005c0803c080ac0900c6388036080955d00a57c80b2050d4800f00800557483ac8800e9368ec001246e8d800100bf86800c2176a1c0064080c14500033c803e080065b00d31080be1cac3401d0080955f0002fc80cc1c6db400d80802a6b000e2c80a6,
  0x37860001e08084f100a4ac80240800301030dbc801808064a301965c80202247640046100000b08000256167a1005403bb38004271343c00189a9c5c00607ece94004e3bb968000203a30400168b4e9800264c17c40058080015b06b124800c03870c006e0800edb31d19880ea0300c4002808001fd013f8c8096080006710fcf88380081041b000118815c025fc000700800371007da082584deb30003252b58400220258a8016208004090308ac801aaeb630003a08003b93fbd54801e08010a5000de0808c083d453000068801e10000bf02b5a4801697e7e00024080103d237558803e0800e8f0048d4804c08092d700123c801a0216d0000a0801445006ec4800e080015b036020801e080420700091480dc89eaac00b00802b8d00739480220800aab13c6c8800e2e47140034080aa8300042c801a025b70000a081192f000834806808aa9c5000044804c,
  0x81110b0013188034833730000608000b5505e9c81b208005d10037c080300804c57001760801c08002bd6bec988014111e8001300800481080064d006f610012cef4e40024028d7c0020080319f0205e4800c0800a210d3c3c80120baab8006608042b50129a48166424aa00186088d00100012c8378080121f00801c81da0803341061e3080080b52200004080156505680880680a8718002808a341b0000d8801a2113f4000408036d101008c802008d1749000014801e065e00004e08067810007cc803608003295e71b880b4044a5000fa100000d3580ec800204a3d800585ef8780024080065b030120803665c58c006e789a7800301a18c8001c083f5bd0000c0820408bea990000a881220219ec01b613cca8005a08004b101590483ea08024f70d2380804208bdc9d000014800a11758800780807ef1000348800e0811f75000fa480060a6310001808005150039208040,
  0x8007d3016560825a3b94440040080743f005f04802c08029a104bee4802e08005110f6ee880901c9c68003c080064100d260800e084e28f00005c80e20800047080004f2721c1002a0800463223bfc80624f0d4804d8080a5970001f88006080817f00188480260800eed004960800c569698002808033470017b88014080e6390036d08018080006b162520802e08003f108999480500807b1d00300480e208030e504ea2080360889101000054800e08053f500168880100800c5f01fa88807808f1f9700001880080805cbd006868801607e27c02ac0211a40020080454903e83c802a03f46000460801ae30518f4800208127b7000350803a069fe402d60800265080032b00cc3100ec17df38009c08000430d7d20801e083de7f00017c80a080091c008408000a3151f148192080160700d0f880380805c77013ee8802a0801091002c4480060800283017dc880b408d8c0000a034284001a08002f50078088010080307d0038b8800215f014001e,
  0x805f33003dd880340e37900036080021d006d14801a0800fb520f0f080220800301080056500633d00482c1dd4000e080062b75a520800a0800cbb07a5ec800608007c300a500809608007cf00830480320a86b0005808041bf0005408162084873100014480020869c59000068802e0828c43000474800e03338000100801bbf1cff20800c2a3828002408000f11d91008036132f9c0062303590012a081213f0028a482d616f9b0013e2ae0c400fc6b784c028e08005b30183c08002199aec002867389c00025dfb68005a0801d710029248042080134f01f7908042020cfc001208011690024f88006080443f017cfc802e075ea000240801087001ab8802608003c708003f1006e2500060853cc5000100804c10000178f6ad8801418c0400076c0f8c400660800305011d78801408001371c57a0806c081b7ed0000b8802a080076d009b8c801e0811ca5004358803608f2c21000034812004f43c0196,
  0x8000ad08005fb028d49003cd397800040255600001e08465f70002348008080341b001ef4823a180000d30544082a6b15134007c080170f0dddfc842c0802405001e6c800621e9580002081474f000adc805803ed9c002008013372c3c9c805403be6c00280974a9700000c80060803d910005a08072080009d26a1d4801e0801a350d2a808036138fcc001a200b60002e11f9f4004a08079f7004fd0804208000c502d8fc809008139eb00025c80a005958c002c0802b31004064802a08698c30000a0802808001b705d39080a4305eb80024080003b0543808018256c70025e08001df03477480520800d8b0021f080121ae974007a1fe148005802ed88006616d57400bccae11c001e0824d6100011886300803ee1000c88803a08030670036fc80480801615046e6c800608004bd00ab18800c670320007e5f74d4000e5cb748001c2328f0005008084e3000d70800c,
  0x800e09015878819c8f67900126080002b107844c01a08002ef0340d08430080597b00417080620800a67028b04802a0951680078080927d009158801e08004fd007ad4801c028e9c0054080403101857c801417c5fc000408010c90025d480721be238001e0800aa901aa3c801473538c0006080089b2830188036080074f4fc534800608018d10cbf30800c080eacb00011880c003b9380016080043f0ea51c83f001a36400480803bb90020ac804408037c9009bec800a0800239a2bd6080202d0e2000e203753c0120080161b0b5adc8444080016700fe4c806c080420500d1dc80140ead84002e13ab98000e08003f500aacc800c0d091c001825ef4c00300e6fbc00280800fb50077f4800804e854001e08003471c6ee8808ea3d3dc004208000970800335079279005608007cf0074ec8012080042500af88809408001df0a7d0080140800761011af88054061e1000721c6f34002a,
  0xa49e440002020338007e08019a90016fc832a126db802a420d2a0000608000ad080024b02f5bd00300800883273f3c805449640400aa30b798001202858c02940801ae300b324800c8c55bc000c2fdc8c0058080280d009534800825f9cc00760800f250885f080ceb4827c000a080485b000360800e080010108005990172350040082a0a70000848006080080512c228802a08c0dc00361b28c8001208003d13e208c855808003471dd60c80200800de5017a8c808204c920000204b4cc0004486dbc004a7a6240006008006f100e18080282937f0001e08003710f4b0c800c080164f0116ac807208141c5000138800608001bb0e8b0c81200800067030e0480d876e11401be080832d000c80801e20ec0c000a100006d288750809808000a710d300800c48b488005408002ab128ec0806408003053ba198806e08020c3000c3480420804bdd004eb88046080027702fb7481b2,
  0x8000b30800265062f8900380800e2100eab880c60802c3505d244803a16de3800140800599019cd08096080293f0395448066146258006c08001b100ffa08018080096b124f90800a081399100033c800e08026150034c0800608020fb0096ec806401c17c006808f33a700004c843008167cb000384803c08d6ecb00003c802008160250006ac800c0b38fc004c080006d264fe4807208dfbf5000030803002ce50000608206170002c4804208001e70999008080081ad1900040080b2b0c3040332080156b001238806067a6a800ee08075d9002b748056080484700097080600809b8d0001f0801c1ee688004411bb10002808199450001e08030020ac0003208450350000f4807201a58801ec05dda0010e0e6be400c40348b400180808cab0048fc8078c5a324003c080010d013df48018201c6c000e0802d43014728806a080184d0028ec801a0803607012a90800408017bf0d4a18803c0803fd30300f0802a,
  0x8339e90001a88016024084006208142b10023388030cb0cc800120802273004cfc803408000430800049214405003c080150b0069b481b80843a0f00044c80520c7e90001a084c5050000448040030774017a080003d08000615e29790284096da0004e08009351c786c81480f10a4000c08342230008f4801a0801a35090dd88024234aa0001e083965b00025c800402898c00180803cd100062480622ade88024c0806f8300a2708084b8bcf80046084d9a100030c8002080518f0005188028169c680132080ac2700624c80ec080028700d72480120802429040fe883be08001eb08003f10170ad00320814def0006b8807608f5a400061076d000120811cc50001448042297ca8000c11d0f00014080153d002a088054030e6000be0320f4001e08001f3063108807224f78c00b608065a5000cf8801608014b70df20c8204083c62f00066c803208032ed00cf4080521799f4006e080321d013240801c,
  0x2c22c802561ce33c00b603148000d008029650010e0800c2b84f8002609ac93300001480040800829019ddc80120800f5b240510820a0800c910035948242ab134800340834357000630801234098c00621e05c800520250740008184da400c0b7c2cc006c47a07c00c61ecfb0015408000e5acc2d8817c08011e70062b0800a0cfcfc006e01a5c00006080058100a5ac80600807993013f248130080035b016fd4800e23bfd8000408006fb00d8f0801e08001150e5a64805a08005291c68008002080232900ed0481d20802d3b06df3880982afa88003a0e2374006c08007ed00357c801e080475102b9208162804a8c003055c224001e064140001e080003b809d3c81940875e830000c4823e0800071080011b034fe101320531fc000e080788b0051208036080900d000484801c080009d0272f4808608016190178308060080028d007d50803a080253d04577482a2,
  0x80066501b41480d8080282100c594803e0801675000d1080460801ee3001254805c9117ec004e0e43d000e40b97f800ae0801a9303a98480d2080011500cfb8819826d32801fe08006bb99dd44824608024670252d080ae08116db0007cc8046080013d01f008808c05fd10000a0800907006954802a15ee3800300800cc795cb98806001a77800180812e1b0022c8801ea81e54001e080402500a7a08048915c30000c025158000c3c17a0003c080ccd1006fd88038c94708012a0805d170235d480f201b5800004089f6830000488042025044003c080a7fb001e3c804e084bb5f000060810a0c57d40058063144004e08003df0800481008e81007808000ef0ef9708008080263f01168080d608002dd027054803c1d5f44002008205b100038c803c32b60c01da0805e9f0004708208080157d18b3a080020832b3f000104802a0802867001b28801c2c00100036080055104f8cc8026,
  0x8073ab0130bc80069332a00086153044001e691d7801260802ab9001754801008e379b00005483bc82970c02ec0800a3d084dbc80020800209014be8801001add80026080142100113c802408085a300118c803008079d500880c80120803509011c60803408003d7077838803e0df84c002447bd3c0040080028308004190062050054080008908004930280ed00420800581005dd8802c579410006a1087140006026d90002a08000fb080019908628d005008091c9000afc8078037c2400dc080c763003fe4808a070620014c080c9d9000178801e0801bf70af7cc8178080122900566480fead9360026e080497300197482482e01d4005a3aa780002408001910c4dc8802e78be14000c0976d0b00000c8096061038002a4ce42c0086025b0800420809ff500073c803c08009ef156d6c800601eeb000221b16a400140810651000164809488dbec00b452e09c000c,
  0x3baaec003c08001f301be0480d410a1f4001008578ad0000548038063a94008a02c978001608001330878648032080059547f3688654080177b027cb080ae08002e32d1b14816e081235b002228803a0814cc9000174800c080013d0ffbc4801a08002ef010018807c08008ef01ae80801208002510168cc801408007550214b4803408013ff3ca85480362ba5e000e60808d91002d94800a08013f9001c80806608061e1003e1c80023de9d000a6080040f0208a480241b17ac004208000ef00fca880360201cc000e08030290008b0802e0a42ec00c208030fd0004d08034080038f0481988078080017b0800281061ff90030080fd6d000108800e0814f39000af481ba080026500e4a882580800a13002c5880e4080094f307dd0812cafe798004803ff1800180808ff90070c880020f86ec001e0814545000118803a7f8e1c002001f5f4001208010390248c0809008000a703eba0800c85d91800f008008f90c6338805e,
  0x1591c80020083d9b5000208801601eb34002a080006704e4c88092c1deb4006608003d1d55d8880e408000b508001a3014a51008408058030017388070818478001203dee401b8108ecc006a080273502f460809c0803853043fc880800808e7f007f8880342954400012080091d2df6e480203660a4004208017b90df778803405b6500048080008b08000c701b1e100140801e8f001f5880360806085029f14806601bf800070214920025a08530d7000164816608002bd5c60a0805004d780007808765a1000110800c031c48002e1020fc000e097a0004a42978d8004e0800c9541a62c801e0800989001ea080460800b51003ffc8048080125f0087fc802a6ff4b000e408003a901e5b8801208000a3088734805008004ff2c7464800c080164f0108dc800a2d9618004286eb3c00fc0812e6b00030c803e3cb0c0000c080082909e7888010180000b4a66b880a20801d3f135b1c806c,
  0x58d95c00580893340044065d740094072fe400c808017ff0a942c802a09952000160664ec0002283e7000600800bcf00c530819c0800f4f001d5880802d89a802528a82dc01260800503002d08827c08211030002f080641e51a8005408046e5000720805a0285fc002404a694003037a07c004808002410df3ec800ed4cab801cc28a340005a1d073c005655d8a0001c0801f9d0061988026060a04003608030a3004df0814408010fd003988804c08005930a7790801808001f30e8560801e761b44000c0800259080040f02592d002c0804417022abc8010080236b006d74800c08e6e45000024806e0800cb58f5460814a14c32c0030137eb4034608051a1001260809c180f480356b9af2c00160800089080009d069ff100680803c53005c00803a0800ae708298c8048080bf3900026480682ffcbc001eb69ed0004c47b9c80018,
  0x8d96b700001c83160800b510013e080cc08007bb00cc18803008032ed0022388036b2718400183edc3c0006c6d380002608012af00118c816e47fed80028080017501735880a4036ac000ba08de5e100004c80660802cef0a708080a0080001f080016f102fc1004402846800040bc19000aa08092b900052c802ead22000006b69f34001402794c00300488fc00120bd8f8000408004eb06d8c080440c74d800a61111a40020080004736a63c800a082f3e3000348806e08bcf2d000014804e01b2200004080649f0031c88026081d12b0002e480466345c000da0800617012dc4876608007510051c0803010482000200c5420003045fec00022080083f00465c8012130b1800a20800265036474802c080a939001fe4802a08001df026098804e080dac900010c801608004690041a0803c0800e8f002e688002534d5400340802f7d000b64807e0800925014640800e,
  0x8000f108002d701fad1002408d7a2f000048800687df5c00200800f67008f6c810208068090051b880128f752400241ad9dc009655b6a000240553e8000a0800955464fc4805c01a7740034080660100063c8012080004321c3008008338e70000c0802fdb00068880164f94dc00501501dc00060800095213e008030080097733aba08052081204004a08c453d00003880120800dff00b86c80c003e6b400720909a0041a080952d003ae480a6137e200074080142100188880400dabf80014080022d4d8b70802808069470019808234130f68000e2c9af4011ed5e7c0014613c8ac003a57a740005c171b98001c080279b0024f0803c0800047080006dc49c39003c080016138ffa080840ed948001a080148d022984801208005930ac28080180a5c733000010800a080026901c73480301870a4000e641e4000f008008ad0aca60815c07d338016e,
  0x80160f049dc0824a240cfc001e42c930003c080a691000258805c5d86c0011e08001330f404481a43c780c01dc080d1d50005a48040081c50b000114800e04f13800d80804c330412e8800c080041b016b208036081aff50013fc80360805dc10015c88016080e2d9000b04808c08000c108002330221b500280806b59000564806c0803e29002694817c32c08c003608478df000068803a0800f315a78b4800c2a126c004e01eff0002074cc90007009174910000308272080285b01430c804652134000120800e950fc35480321cb56800c0080011b080017f099bd904420807e91000474802c0800cb593ef6c80461f76d000180800ed505766080b613b53c004e09bea800600a7d88000a0664440078c0746400a8080033d028d94800608034bb001398803e0803ea1059704800c7d689400420800af10aa8608052119bbc000e0b0b6000c4080622100ab188660080003d0a84388204,
  0x800d810f04f8801a083ba73000074801008001c1080035901818d003c893c9400b60f6850001c1c6f3800022a4abc002403dcdc0042080468b02360880580800ce3002568835401eb7002420800dfd329e54802ec1f230007808001150288608068080055d185090802417fa580036080718700df4c804805f3440064bdaa9400b00801079005974801608002870059288026080009746cd148168087e7400d6081df4d0003f0801e08001e70105e480b0028c1c0030c22814007c0800dc70065648030080067f011634806e3e74c0008e0800b5daeca448062080031d43c42080d20b69a400940817eb50006e4800e0803acd0207f880d0022998008c08004fd3a82c08064080755f008688800208005a701220c80a21ed1f000d615285c002008003e5022a248040b5887c015808089c300110c80c401aebc00380800edb0d95bc800a0800c893fbe98800c08043bd0418b08098,
  0x1e9d00060080050b0de2b0805408e8f750000388036080202706c5a4802a08017630b36c8801e6bd26c0054080026b2233248082b1f360008a08001c100bc94802403ef4c005aa09d10002a052b84005008000d308d11c8028080061100f99c845608005d5297a20802628e6c4000448d50c000c0800d2b17d0b48062064db0001e0940f4002a08004d5508ee0809c0802203001658801208001c101ce5c805a022670001e01d0bc0004080821f002c1c803810e0c400960802c23000850800a8201340038036c1c00120fa74800840802a8b017b0080ea37db34004608002a10061e08090022080032c081c201000178801208207d1000094801008279dd000f0c80240828b53000d1480cc07be34000c08030ef001fa480fe08017b30814f08058064440025808024f50010b080622904dc00120802987004e0880cc7f6490001208005171e2bac80b2,
  0x80029500c384801a08006d95e4630803025a9f0018473a3e800860806e4500115c80305d464c00460800be100189080062be63c00923f040000820800d85001a9480120800db71df5688084080fc41000210813e0252b400080820ce3000a6480f0080021d046c6c800c01ee44007045f564010a6d4048008a08052b10008ec82500802e33003084816a08002870800293019f31004603c5ac003809b86400b80a1f57d00000c80960800209069a3881e20806253005a448060550a3c00360800ffd0024f8801c0e7e70001208022bd035f3480d2080539902e518809608004bd0125ac802a0c4968003e047adc000408003f500c9e4803208003970cd5e0804008083d7000ba0800808b46fd000050803008039dd00bab080480810cff001ea0849608000834f5f0c81b80800371054874803018db4c00c60482380112080159b004adc80ec83c534000a061d28000c08011ab4aabd08020,
  0x2e43a800520819f3f00032480060807e0101885880020814ecf0007ac80060800fa3015f28800608868d90000bc803a08003b902467880800806db7001c4881f808109c90002c8803c081045d00548080400800827012000807e08019b513da9c800e0260a8001008001eb080074f008cb9003002afd8005c119d7003160803ba5017b5c80a8ddf064010e080ee73001398811603fbec003a0bef68000c08007b5007620806e34612400409aaafc00f893110c001008006d90022a4809c080139d000c3c80320cfef800a653e7c400cc08813950000cc804208000655c1ed08048080131905ac6080500755c0002a08009d961ff048072082d5db000088809002be98000c08036e9002050806c08441770002d8802a08003fb00628c809c08009351dd4f4807208006fd07ffe884de08023350041dc805001a374005208004cf003108809c0802513004ad080f008004d50c56d0808c1910a800041a6cd00006,
  0x38844003e0801541004e7080300800db7476ef0806608053b902a22480d201aea0004008001cf1c2ae0800e080fa1300016c801857b0bc0046080058f00a0688002b0f3a4002215678003f81ccf30031608022e5000774804e05e5a8001202e64400080800b110271ac808212711000140606b8002a08e2d2d000014801c1403640018140b5c006c0802ff502a15c800c08ce79b00006c80a80800067080006b02dce50026124720004008000ad365b20800c0d99c8001208001af16d96480a20805d5b004f2080680800b290093b0801e043304005e08023bf0fc34880600805c4d00de18803893f02800068357d4003018877c002408045ef000b848040080836f010e84803e252da8006408024d70ae6f0835cd92bc802380250c801a40802273002ac0802a6e1d740018994adc00a80801d9900114c80e406b10c000866170c0036,
  0x80d96f0076ac82d003947c001c94a22c00060a8828004a23410401000803a1f001cec8038081dcb90000dc80ac34a8ec0056081d9f500043080481900a00118bd849000bc08016392e8238802408005270455f0817204f8b4000660324000ae856d4c000608001eb080079f007a59006608152a100078c801208023c50107e880d40800685004ac0803402cdd80150081312900016881f8080062f08007570030a90056080127900314c802a080f529004d48801e0910ef300002c800608016cf137000806009a64000780803c1f000bf0804e080007107f214807608004492b7208828220007c02a0036f540062b2dbc0001208000672c653c804009378c0074080078d00e45c800a08006d9002760800c08008531808288044a84a8000640805c750017e88084080017500b430810a45866c000608118510011b0801203dbc4003055558c00542a0afc0054cc94fc0028,
  0x23911800300bd3a8002a0800df3043524801a080242901f7e0801850e4b0006a0801ddb00ba0c818c0800bcf002e8c8008096b440010049314005090a3ac00ae080092500ce08802a0800c8900364481204db6f400f608024dd0556e88010080047f023cb880f802f5d801e60803dab00065c804007640400060322b0003e16e0a402ca081563d0008608010080005908000a7041641000c0800de72671f8800c080307d05c19080500810dc5000470814808453d7000360801a080090700674c834c085f4cb0001748032080085d032570805213a27400060800b9919aa00800c0800eb9001db8801a0801619001084800a0d93e0002c080028d005b88806ad9593c01920802ba506fdb0802a022f2c0020024f74003c0915a5100002c800a080038b0c5bb0806836f26000ac08000b5191dd880960800c6d07614c80080803f8b000a0480060800a3196374080400830ddf0000c08218084fea90001f080ba,
  0x804faf0156e48044080051112164c823202aa8001fe082b71d000474802a08000ef08001252c29b1003802f3c000341a46180032080ba250002e4809608021d7002be880160890dc00266fd79000a20800cf7057244804603078000440800c83004808806422ad3000aa0365ec0094080159700621c81ce0803623001d88805008022b7007c88804e0619dc005a15d83800220a3fad100000c802608001bb076d18804830c838003c7d0a70000608008a5012374800a3e5fb000741127a8006403ce4000140587d80076ac386c024e083bdbf00013083ee08005a7d1fd84802c08313190004fc8010cb151c00020800551009ad880120802ba90041a48018297f74001608b6d31000018805a08041210034a4807808003590e92a4836c0cba0c000e65d020005a09a6cc000603bf60002a08002bd0433c480340800b930249fc802c20bc340022,
  0x823080014679150008208009350028748038088d44000aa5dde800740802fc30143208028463c5002fa4c143c0546080351703d0b0809c0761280014713110002208019a30010748032080a6250008d8800608007f73a56f4800c38bd8c003608006b9003428804c0804061001c20800e73298c00600800a8500986c805e0804945015468801a5f2d8c00a20801613002830801052f29000385498800040093000005603e54c0028080033506351c80061fbaf800781215d800c8026f4801a4080dded00113081c03d73100024064ff800b408006cd009c008050139a60000a201c0c000e041270003608006bb23bce4800a131f70005608136490001c4802a0804c8d00217080fc0ebd0804ba0877d55000174802a1cea5000140800b23020458800408029ab000fc0800c687d3800087b4a180016,
  0x8031db012f38806c080036d01405080280378c00078c41c10001808000c708004bd0191a10054062268011c0800137056e408024080080f001fa88022080288101b6248048340c8c01140807c93013e0c8438080266f05715c80a208005d59be60880120806c9b000e4c800e0f9b980096488a1c004013d84400140826b8500070480e207f3b002040abf18006802a598004e020a5c0006080008b08002ef08765100360803e0f000b14801229ffe000d02d09c0001808018d9075e108006086eaa90001bc8018080067f07c46480260818b3f0013d8802a027544000604151800188e8e480012080089b2f605c801e02b4f8021c0800067087e60854a0801b05009834802c08021dd001d84802408058a9001bd4807c0805e1b0028a4800c08653f300003c80263fd69000600910d000120800a4918a0b48042020228000403c8a0003e08008e900b5dc80b42387440022,
  0x2e7110004608004b1b2661480a8081799500098480067c4928000e1b21d400b41e954400a0089f6710000cc802a1443300008080107312e200800a5c9424001803c204007410000b314ae148004080013d08001bb015c3d00320801bd70028d8804c0812b7b0008108048078b40000e0f9e54004008001990208bc801e81cf4800c07654f800142f1d40004608003d70052bc801808001eb1dd474805408032d10019448020d4c18c00a81d30cc005a08032b30016d88660c3b8d8010808080030020488012080224b034124801c080175d007224800c0800611124a64801acaa32000160800655002ea480300808f710032ac80241e654c001205df7800660803ee101b384801e08000fb053a60806e4b9f04008a552b300016086bbc00120c2be0001235799c006cc68b8c0018088135900002480020d7bd00064080019100a2188080,
  0xb9ae7c0092080364d006b50804208029ab005024801e077ef000105a8bb0005008005cb03e5d0806c080032b008c988010160338001a080050905981c801c083def1000204805c0805bd500319c80160d8708001e2bc73400381085440070084999700021c801208079b7002f888006189234007e0801145021750800e080cd4900218c804e0afb43300000880961c9c34013e08016d9003c5080a0080338307f530820c080e33b0051c884d4,
]

theorem S0 : RSFrame.seg 52999790000000 52999790997262 0x410400000110500114000114100000414410114510104144140045114045155115515144545555045545554504545555555555555545145155555555545545555555545055555555555555555555555555515555555505555555555155155555545555555555555515555555555555555555555555555555555555555515555555555555555555555555555555555554545555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999789991808 0x0 D0 7571 = true := by decide +kernel

theorem F : RSFrame.finOK 52999790000000 52999791000000 52999790997262 0x410400000110500114000114100000414410114510104144140045114045155115515144545555045545554504545555555555555545145155555555545545555555545055555555555555555555555555515555555505555555555155155555545555555555555515555555555555555555555555555555555555555515555555555555555555555555555555555554545555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999790 * 1000000 ≤ n → n < 52999791 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999790000000 52999789991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999790 <= b) (hhi : b < 52999791) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999790 52999791 RSData.cov b hb hlo hhi
