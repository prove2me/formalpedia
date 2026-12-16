-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065205
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:38:52.141553+00:00
-- url     : https://prove2.me/submissions/d8fb461d-e7fd-4f82-9f31-6f4f5aa9400d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065205. Every even n in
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
  0x80d04f00015c80500800e71001b0480460a4838006e085bd870000a4800c1223cc007e9de658003408213cb00123080240842b510000a8802a080004908002a111529d002005bb8c000608f2bbd000058804808045c700048880167bc09c003c080033715171c80a808011e700a6a4803c25e1bc0012085068008607769c0064024a5c010a08006bb020980802e080630d012eac82303cdfb400ee08000c1038ef8802464d76004ac020bd8011203a73400a208019cf1710608032116aac000a0801c4b184bd88030080055104a2f8805c0988f0000a082449900030c800808005ab003154804c081cd1b000534808c0417140012080303b008788801e09a70c003c08001254ae144801608002e72344688074080257300a870803408004072b099880083a50e800229998ac00500c03c4001c08053ff000aa480620822e310004d8800c0a1da0009c0514581638,
  0x80005908000c51a2391003c09a35800160800679533ed480389b2acc004c0832ae900057c80d8080041b00ff3c80ae08002a508002f9017b0900380548080028080282104f5d881760800511095a5c8180080052702decc842a3acff80042a27ac40002080144d0f3b90808808002e7006a208024019f38010e0800b65145674802c08e6c5100004c8016b9b15800145959700054150b480006036b3c0096080326b001c70800c08507a700017880fa08004d501065c804890db6c00620800a1f157090802e0800c314c1c3480b601c2c800280800061080014b1a5d89000ec639f4003c16e524003609e7f630000088004876c900024080044f0074288054080002f08000a3062c41002a0802dc7044b8c80140747440040083bb6d00005480aa08003df4c4d5081ba080007108c58c84460807e910006b081260a061c017208010a31c5e4080480828b250000f0806219a23400040813b2f00126c806208009490055a08016,
  0x7fb45c001a08001910952b8804e0299a4003408000651ae8fc80620801147013160806008014b70715a0801201b6bc03f40800133080016f029e2d01dc080026500a8ac8168080a757000eec825608001f708004cf0124e1001e02ed1c002c0800833003efc80420c63f800062ef28c001e0800fd30023c0807c6d93980006080002b08000b3110cf50006357c300012086a075000084806608001eb4ceb4080322e6db400361392d0001c084154900040880a8080057701f8d88036080163d003a1480300b8f4400140802291000a84806a9d0860001a082b1cf00007c845a08032f30203888006125fdc0042d5e8c8008c082d7cd000af080962ef57c001c43ba8c009c04547401408bf624023a2f0e0000360802f45002efc800a0a9f80001a08011ab07a3ec8022080032b514548802408000e303e640800e080554f002414802e08008bd001ea88036099dec005408000e508001250148750062,
  0x81ac950002e4803008083dd000c7c802a08052a50281188078080031d39f2d8809a19d2a4005608072cd001c48800a08009a900f21c808008008dd010c54819e08000590366e883481425880048081275b0002d8803c099ce0001c054d98002a15aecc00180800943103fa4803c9f11c400360801f4b00090080120820c4b0009248012080446f00079880240802f5709333080a40807705002108807008081590037c8802611b3b40034080269b09036c805a08000d3012660802c210f3800040801a35000d80801a080025708002dd010685007c080f94002a080000b1419008018080007f07d670803830386000f4041a18026c0802e7f00aee082ec0989e0900001880de083a7fb0004a4808608176a700130080f4090a68000632cf4c001e08020651031108092988754000401d4e4009c080275502163c806208012410553d88046080033d00f0fc800c0802c570347ac801401d054009a18e5080006,
  0x800737002448809c080015d3449a0803092d180002c080085d008b28801297384400120cdd60006659699c000a080001710b30080621d7854005a08006070300b880840823d95000280800c0800dff025ca8803406000000320271fc00220800bdd3c16688240080047f02d288835a06383400140803d79003014804e1dcc200034827bc800260f70e4002a08019cf007a78801208102ad0002bc801802f434015008001150800335019d5d000a0807879000870804a0b7e31d000004801ed5128000460a1eec0012086bb000b60804847000f1c8036a9aba8003c0801ecb005a808042080111500537480360801f7b002c90802a024af4003c0834dcb00017c80b4083474500008c801c0803a1f005b8c802a0820177000690800c956d18005a9d505400140860107000034805a2327c8008e9f0b04018e0800185732f7081540802b9900ab488044037640005a,
  0x802173000d5880ac0800bcf00e400804e0800dd523f52c8024080036d0876e4800608055c900045080bc08003591e7d0880240800a1300fdf080280800823010500800e060934012c11d73c003a08004c1015c48805c0806745006920810c30ec88001808053b9000558805a0692dc00c60809985000828806c080003d13b00080840821a790001388186296cf401a008084a900fe8480220801e250ea1f8803e02d19c003c15c31c0040cbd3cc006608003770093a880de0800a850164dc809e080006d08001b70ea5b100e80800251028920805c0dbb38009c2500d000be08003f10c876c803cb5be0400c60809a7f00bcd080b00377b0004205378c0064b7c74400089b9ec40066af368800ae08014e3002464832e0248d001b001ea5001ce0812db70010d4805601f238000611f8fc00103121bc000c080eb5b00219c803829ef0400720801741053d1080ac,
  0x80041901758c800c53c244006c0802cdb0b760c802a0831cc30000f0803e05aa4c008a0806fcb00050080dc0800c5f002b98805a0802665011e2c81ac0800bcf3a052c84e408a4e0d00003c80c60800133457128801808004250284b88032080349d001774804808136ab0002ec803c080006b04d264813e0804a6b002b30800608001cd01e4cc803c0804d81002104802a080681700f6b8805e084be9300009c8006072c9000180800977012600802618e93c002a0920c43000020801c05c1d800120800e7d001554811c13c0b4004c081007300012c808008669c5000044805a01c58000060801aab008b6480c69ae758005236716400e608086d1006cc8801c08007270048c0806008024cd115980809602e164019a080016f0709a080d8081b8930001708324080568301a578810e0e46d400b8080095900600c80381a7cd4000a089da470000a8800c08020ff000f00807808005930110d0800c6457c800380806403004b388018,
  0x83541f00006c80024b80c000349fcb880024329550005c0835aaf0002f8800c142f40001c098328002c085844d000170802808008cb01aee08008085cf93000110800a0804963005b8c803c03d8fc008c08000b50800175170cfd001008001070450e4825a080277f00098882700800e35018c28804c0802e03025260805c0e9cd8002a0801d7d00388c800a776c4000d204b504002c08006ad00884c801608051d3000528801408003f508005170072b1000c0ad9323000008801608129310022a4804e0800ac105d3308024080c775005a4880b0080023902231880580a1448028a06088c003a07adf0061a3e6e04000a026538001a049f1c003cd218a40024080766300153480063b8238006408030cb0005a0800e0c4bde1000004800a08024f5009ff080421f55f4002c0800e590f1c7c81321cdbd0003a11bc44003608001df88d9d080320801ab911dd6c80284ba14c0024,
  0x80164f2c40c08066081fc6300117c806e153a28000c08005b30067008010084af050001e0804e08000c501e96c802a080015b080066500b6d10062080bdeb0025648006084d2eb0001a080180a043000060529fc003c080133700154c80060805789000fa0803c3bc1580052098c44300002481f40800b653feccc83640800c91002c4c804a04e80000b8532170036c0a96f8000647e8fc001408000e3080034707f01d00122ac8200016293cf4002610acc8000608012fd2254cc802e726780000e0819bb5000c7c801e08264e50003c8804208002a504a1148046055ed8002608000df048ee480040808d710014ac810a0258b00004080075500b8c8803e084999700004c801c08008bf001974802422d33400140805bf1000c8c80e20801b25000cc0801e0800c5b00212482604faecc035402bf2403ba080332f016c2880be080da5f000ad48014b5b89c003408008ef00ea24800c2d72fc0060,
  0x86d5c7000058803c19586000fa08006a36cc1bc8002080015b0141b88036080016701196c80100800c110236f4806608012fd07e750806c0422e8004a0efd5c012a0a56f000d425c19800041b8220001e084bbd500008480423727e00050316400007e0800d0304881480ee0503b8010408025cd020ea0835208000bf08002a106179501923605880032081240700017c800a0427200020080e2d90018e0806008a3c5b0000208004768fd8004205748c00fc8f127c006608a3a29000030800808000430800053067e81005a05a3ac005e3b667000620800b15022694807049b654001a080025105b1f880220800883068a54803208001df047e30801e080e35100299c803c0844c0900022c822c080010759b79482a802a18402b65d59b8000e04274c00c008002dd01165c809a0800da30166f8803808007cf0c7d08800a0301ec00322f80f0002204341c0006,
  0x18a890001a080079d34ef2c80dc029ff40036038ad800c687be2c0066033f6002720800223006784802208032cf001f988008081b4ff0000e8806a08000d3080013d0259750002080026b1503b080360c241c0060b1899c004e0b1458b000008801827a048008214e8cc00440809f4300076c80480800aed76858c8046a9e87005e20800293c2ddd4802a145758000cdb1e0000620803b81001004800c1227340012080067f1f4f0080700afb6000443bd69800040802f0b08b9b080180805d170251a0804a027a94002a47ac68001e10d444002202062800421cd97c006e0868c5300009880c60b4af4006c01b454000c0804307000de481a4c75dfc011e060bb8002a3cf29400780814e8b0004ec808001aac4015002bd5c00c4872634003c0801ead00f99c807a08009a31d0cc0801608069b300045c80fe,
  0x974f400260802831005a28800a08c91a900003c802a066e10002a210a2c006c080028709cce481380816579000e948080080067f0023248094082ddc300012c80440803eb900a45c804029ec5c038c080096b145d0c817e50691000e408003df10402880a408034970005e0811ece77140008107fec000ac8ebc00050097c29100002080460810a710003b4801a080cd25002ce080180804bb50029508066080399500835480180803bb70018f480180801d410b39ec80246f439c005e080026b00e5808006020acc00920421d000ee08312710001bc801e0800a6301b018811001c7c8006419eab0018e08001c90f8e8480880800251019f2c801a310150001c080135d001ae881460647fc00ee08000c58663108008066bc0003608d2a3100004480a8080bb2d0005d4801c047b44001e03d590041c08002871a5df8802e48b6ac008c080121d007334800a0264f00060,
  0x80263b0219e4806eb597a8001208286d5000094803402ac24002c0800647003524808a02bab0035208001cf69a92c803e025d30008215c05401700b95c4002aa3ad08017208148ff0003b4800e2522c802d4080020b22aa30800c1150c80056080e5450064b4800c07accc001001bc5400320808189016af080180800971094400806608015050bcb34800408017e904d3948020081f73f00008c80a002295c002a080405d0014e8802401f17000601f5e70024008145c700069080140e60c800660807781001cb48024080343700089c809614a068003426bb000158080062f005ab0813008006fb003db080020800fb302a274805203f498004408002ef00e24081020b004400c42017d400bc0800ed5002a04819c0c20ac00262fbd0800120800b1b0051f480160d7aa80026087b013000064805e0f7f200026087006f0000d48028,
  0x72e78000a080bfe3003774803e08000a702ef18824c08002f5502a20814e0b8fd40140085841b00005c80160adbf8001e0800a639546fc805404fa640092080327506a15080300800c770024b080be057d44006008067450191dc8072080026b0531f082900800425011230800408005db01f398809e080029302dab480be283a70001e08000ad08000b50303cd001817a8ac004e08010e70c8568801401b680006a080013301013480420815a990019f880329c7ce4016c08001cd0348fc81ee3c4a3000960d4974002aa4f69000a0080009d08004b1016fb100ec321f68019e085053100002c81b4d25a3c005a08000e5027ba0804a0246c4001e0800d8d1a37708004046c98004208007db02d5f4808a3adaf00012080004f08003cb0af71d006c787f2c00180ac980d00000c80380f095c003c19312c002e0801381166a40803c0c1f08003260bf9c00402cd9b400c0,
  0x1a8e4002a08010930011f880be04d4cc004e08000e501b600805c8d2f48001608024cd000eac800608000430b82f08038045620001008008419ba780806c080b0bf001c688006080e7cd000174804e0802da1024f008026081ae8d001e8c8262080092f0db6f082104af1300084088ddcf000078801803c798004a999eec002e080017b265428814a0807669000a2c82840802b4f03b2dc804808030b90689d48046080081579e0f0801e080445100038480500801e0100e1dc8022080c70d003ff0800602f4cc003c08001c961031480026cb45800240800ddb001300800c0826eaf000b688072b5c454007206032000103747000024080110b009588803c0954c0000208003cb03bfbc806c0f600403427dc7e0002e080006d063204812208000bf2ca7408028080115f003570802608002e726c734801e1d7ed8002e01bc6c003608055070016e0806e06005c000c20b5340012,
  0x18fe70000208034130028c480480800d7900d364804c0aadfc0018080138b000d8c800e082aa390000e8800c047e00004808c7b00058033540003c0b85d8013e0800b9382713c816208000e30800191063b5900300854ae100007887ee05bb1c000c0800e21002f9c800a08069b5008b20807a0800b51373a44803008018350a4b54800c080037123032c8006080116f3a90a8801808011690b5418801e080f2bd0031cc80060802507000cd0800a02d564003c080051b01e47480181784f4001a7e0a400022080a5d30006fc800e08002f9034ba08022080554f01f53c810e0835cd5000300804208009230cc684800201df380052b43ec400a202db70005a98d45c00080fed14001608031b10685208104206f08031e080fd2b00167c83660801a4d000a10810e080142f0bf51c804e08029750485a8801e03997c000428d8d4008a08015d7085f8080740b6588006a10e3b4002c,
  0x80115f001fd8801008097b10002e88074080215f0357e080180842e09000130800c08328e1000488803008047350003c8802e08000df08002b301911d004e1230c00038080038f012910800a08086d10007a480420801343000ee8804e06c03c00420801e010068e8819a0803c65002bdc80ba080052f021310812c020d8800580adc880042080467b001efc803c0250ec0020080475d0017fc80c009c300100001c80c408007d3026d24803827e9b4002e08003a90048a880363ec064008013330c0052080fbe30001c880ba080fa9d003e1c80d20800b1b004a10802608057130034ac803c951f74005a0803d430057388060044f08005808032cb008fb881142632e003840907f8011408002391a1cf080260bfee400300fb48c00cadb7f50002608006fb1578a4805a0800d5500f5508090242e70004e0739fc002a10af60002408030d10024b8801e067f0c002a080bb09008ca8801c,
  0x8112f9000228800c242550009c08006070868f8800c0823a5b000180803e086200900004c80123b94e0001631a49c005a048f000006080026905175c80680801b41002fd482100800b99006adc822e2eb1480354080033b026b0080060f40f400160442c800260800e6b0027a4800a1a7b2800502ffab80070080159b010428809008867850000d8801214502c008c0805a77000ebc81aec1bed0001291a0dc0012093dbcd000018803c08003f5084a50803c083af67000378806e1f424c000a0245580020309f580064080092b34f80080543800003cfa318801809cb8800600800bc3002b38800808075d1000458802a080a64b0001ac800a08002cf00a29080421099ec00bc26017c00cc7115140238082b4ab0000b481220413480262080074f1160ac80680892040208080014b00d194800e31d67800a048a27800a40800a75051ce0803c,
  0x800e5d01fde8801470423000160a38cc00123829e0001e384ad4003817c81c002e0801aff06f79880620823cf50004ac804014720403da080019125a56080a206944c004008025cf044ea480080f985c004c0f5694004a0802f57016e208016024e7c004e0800c5f0a00988044634610006408004fd2252b8800e082a8b700064c8022080f60b00532880180b044800da080094d392114807208004c16dd56084320800bfb387a2480220601c8004e02d924001e0818a7b000d20801e027eac00480d8594006e0800b510056c8801c0800305009240802cd8e0d8002812f1f800120800cf7002b148030080014b02493c801e080021d8963b8800cc636c0001202ed4c002a08032090445c8806e02f09c01984b242c00700800d8706ffb4802603e1700190384ff0001808056e7002340801e0931b1b00000c800e08016a900b0988040,
  0x80048100c83c8102385f4800640af0800098080015d1ad1f0810c05065801b8080e8510043d8808e7c2e64001208028df0349c8800608a4d4f0000cc8006050eb0004e080380b02b524804a080011908002f50820c1000608093f7003e2c8078080049304b8b480040800acf5ca21c804280ab28005a08023bf014a0c800e0800d2b004e6880160800f5b56e7dc806e080118d0130a080900801105241c4085520a4f9c01020831ff90005a880900aa18bb0000088078019dd8002e1c27ec002a066558004a0805cd701684c805a0546b0005a0804a03001a6c80820801da70132d8804e0804b1f00ee8c800608000a708000e516ca710024080038b00cc188072aa73cc0018082353d00015c80d2080038f01bab08002d6d86c000a168e28009e1f5884000a098bc8000664ffd40066522510000c09b5321000018807a24937c004c080302900128480c2080103d0461788184080811d000fc082f4,
  0x746a1400160806fcd01252880240800be1035d90801e0802ccf0b80ec80188aba5400060800151080024b09c8890096080114708ff34804a4f4f380078086c9800d608001dfdb3a2c802a0272b8002a2ff0dc006e15126800e208001cf0caa34806e0800185080024106fcf900820800223116db48590589bf4004e11c3a800540807d8d0086908042b92d140040080189d18b214803c0373a4004a080810d00d9c08040080011507a340803e3b736400400ea21c002a080e46d00393080080670a000182d76f0004611f694001e1da528004e03d20c00301cad6c000206cae8000a2b89b400861f1db8003a0801b91026ae480b0021c0400180808d01011c6c803445453c006e1bf100006c08017a5002d08819c2f3f70000608004bd03ff84805a08001b1114f9081e208000ad080013d03605d0016080007f08000b3192b41018e08011c31d8bc4806c,
  0x77521c0064088aab700005480060800a990021c0801808007b5002310806c12b5980038080c25d00086881801265f800d20836cc025653c2f8001e08176e3000294800808000fb0164bc804802496400700800449107784801e0807e29000a8080c827e95000dc023ce8004403dbd002d00803b53010f90802803bc40001e0802b4f017d54802acdd1f000060800fa301143c80743a1d4c0010069ce40002b11738000687c554007209f6613000008804c1ed770005a04b89400066b7cf0008608022b7001934806608026ad002cd88738080139d001d18803c32e4b000b40800b11080a2880ac0800be907611080300805d310009f0803c53f2f8000c080004f08000ad1667a1003008012c101e6008078083576b000150800e08046e50040dc8046080005917eb78801e23a354002408009eb002d248002081066d003ca0806408005150bad38802c0877a7f000040804e,
  0x3904c001e0ec1b0003c08001f7036788801608000e5080043f05c97d008070d42c006409e83f300000c801e02a948001a08d6aa500003480965ea2580012591d2400240b0dac001e080050b007d2080466a79040014908144003408002f58247cc804a1bb710008a0800779058564807e08018070026608336043d8c00280383c400300802d65010b0c8078080863f000d8c808c080f847000344808e08121cd000d20811c08005b300479880be080364f000ffc811c02167c00a206473000665a232c00343a8a8c00aa025888000471fa60003c0800565bb4b38808602b63400fa08001f7017d78814a0296dc00080800025080003bb8980500b8080009701853480240807c370044ac80180800cb3003bdc806008000ef01ea14826601d530023a0802ce10008148024080042d6c4364808a16e80000640840243000048806045fa0800300805f99001bd88002,
  0x18c2100002080e56700014c80586965ac0008031de4010c0800dd30033fc801e0800347006a38802408000653065d08030529230000843abc00004080227302f8f8804408000b50186b0804811a460010e0801e4902144c8360080114700a664823a0800337080036d00caf1007c080215b038718817c08005d142ce6080e2082a347000d74803e08090c5000320800486e3f8004e7881cc000c0802a5f0a551c800808009f5006afc806a5c2200005408003fb00952880500800d2d08247880b208000710df9bc80780801bd702718c800e037c88004e0800d4f4eaf4c80303c7d14005e080fe5f000150801a1af2ac003a080022323ec08801a0795d4003a080016708001d30f5c41035441671801c25287a4002c080094d002eac801808040f70014d4800c07db3c0022d59c30001a0803ed703c18480f008005cf07f804803c08009250131a48012565480007e08004d50095d480180ad1ac0024,
  0x8001d3029df0803008016ed118590803e41dadc004201a1d000540c0c98001e08001a3035144800408001070218ac800604b67800aa076a6c0088080006708000df04f705011a08011a1015a20803812fcd0000c08006a1006dd8802205e55403001b8c6403e0080650b0145c480360800c734d48a8816264b82c00ca0802abb0bddb080421af1e40012080eb07004938801809214db00001880381df5b800160801d53001a0480203800fc0042080169f02ff6880480337e8001e01fc0c0058c2fd84005a08001cd080021d03049900500ff278006a16ea8c001208001e70223b0800c03415800320800ed100662c800608eb4e3000028811a14293c02c2080024b0800757008c1101680800259ce2c8083a40802eb100d9a8801808001610800191025689000408000130800035d1040100ea0801ab10028d480500805fcf0111648006049a800022080cf3b004b8480561ba150000c035bd80034,
  0x1553e000060801b9d00163c800a080a5e300150080140607780028080038b100698800601ca7c0006080d4830004b08036080015b0cce4c801e40678800360842a5700024c80ec080042d00486480cc085fbaf0001fc819012ffcc0338080bd35000e2c816e080003b08df80805e79c44c003013c73400a2173be0027e1e7684000a0800cfb40ad3080260801f750268dc80160800b510f91c8802c0800bcb45cac0800432a8b800241f2e7000920804511001d74804049e00c001e08bd9f500003080080802dd30007008030080564b000aa080522820cc0006058dd00066839a3c00140326cc00de2be2c0034602349c001e080022301f6f8806c1bace004a663f0ac00360801609017df880160800409076974801a029c9801bc09ad900004959538000c207150006c076d88001e080017b00ce64c0020958d6d0000288004,
  0x80082300279c81d0544e3403f0080009508000e51186ad001020f5ec00fe08245d50000d08030d973300156077d4c0010b687340024080390101e9548072115f680006027c84003c318564000629c3b8001e08e56e500003c800e0f689000060805afd000f8c80e461b0440052080050903a458803008845b300010880a20802443001af480320807c490014508108026320005e08394ed00005480740808c9f0033ec801c64656c0014aa2ce4003a0803a27056b088012087bacd00009c8018080c18b00084c800c0806aa300519c8042080199705e308803208001756d996c800c0838a1f00004c817e08004e1213fc0805408029a708ce68800c090600005a0800445013e0c84ce771e1000f80800d8d0016c0807e08003e50063dc8162cef200004208010c91bb8948006080dfc7006c7081085e54a0009608006d9004a0c8022080010d19cc50800608008f56a21d48024080037700b5a4803e,
  0xd9dbfc00423fdb68003608076c3002e6c804e08073030007d0800408056ad028698829c0800f1700a150806a047ebc007e080001f08001c1100ec1017034d9e0000c3a3378000408026dd006840807a082345f00017c801c0804e91026a248002045470000c08283b50001788058063b2800de42b64c00060821727000d80802c08298c30001a88124084a16700006082e208243d700008480a860dfec0026165680003c068f48000c08006f10070d0803618e8b4001008005c92489ac80f80806917000e548162030b50042a10eef40006033a5000300802329004b30802601ad4c000a08006b9c0c8d0801409b2a8000c08002d70e9530800c0802b97008d3880280801c130037f88024b82720000c0571c80008080cf4d0037788004337050001a08009230d5b74805a080b25b0010b8801c0800a1f13dbb0802a0800f4d0052bc802c5ffefc002208009050022e0802a,
  0x461220001809b850006e0802333005dbc801208000ad08000ef1a8eb1000a080094d01db74800608000c102241080180440a0000ca687f800540800c5b0095a0835c1a3c7800c008000a302c948805e0822f0700048c80240801073004efc800808046d50007fc8018080092f2ed02c80e259df60043e080448f00e88c801a08002bd008b10803003c430004808008bf01dd8080480800c5f002d10802e08007ed0eb38c807e080224b00b9e880303d0ae8002a0b3a3c000e085a5590001d88042080031d06d99480ba08deddb000050817e08008050147cc803c098244031e08001b10169e08086081889f000c64808208080e100027080260801723005e04805804c89c000e031978006002dde8002a080020b016784806c0802755009d9480163a39200078329df000da080d721004de4809608019310025d08048051f80003acf5cc4000cb823e40008080425501edfc80041a54c40080,
  0x800a3d2db8b080088033c000401cf2c0000c01bd68001a080490d0162ec8054080a5e900cd4c802e08322cf0002d080140800af1002a08800a042144002008001bb010b7c80e208000a30368708186a548fc0020082e97b0002bc80b4081ea39001874802ac47f08000c08074fb00a810801e080276b00d574801c080020b02a69c802adb13380024080113901ef00803008018c7002160803e080016f0477d4805e08002dd03a488817608fd9eb00004c819c08023f9035a8481925336a00186081568b002ff4804808092bf00f95480e40235ec006e39c460001213f1b4000c104774004208001fd4479e08024168d58000a0aa501d00000c80d2080146f000de080420832f2100021c80c8080ce650001cc81cc08009ef0491c48080064c24001e0778780024080124100301084c208028d50661b480c4080142117498480067bec58000e331cf40016081280b003ed08054084b1eb0000488024,
  0x8169b10002c4814608016750958d0804e080088302eb4c800c08005ad00305c800a08015970bc59880140800db7015c2080225f604c005a080e73d0030a88026080146f00278c8066080042d0035308108737200040008001610a3e008012080e17700030c800c080951700699c80060800f0700fa38807426bcd00036bab77c0010088f429000054801e0800251009ac880c608051c1015bac80aa0804819000ad8819c0eeb9003080805f1100dde0802a6bac6400100800c3100c81c801a2a40d80010408dc8001222107c004a822fe000640891ea900004880620803c8500116c802a080013d361d80800c0801fd30053c88004080035f0c61e0803e06d90c004e0a8b6d100000880460a8dec00320801e4f00143880040801bbf006990809c087cf8100004881da0808fb3001c2c813e7c459801100a6ee85000008806408003011a3400806c08007db0a912880b60802047171644802a01ab7802d6081844500094c8136,
  0xba26bc009606e7e800300805e2b00069880e8080062b00385880300801d9905ecc8803e08097a50034fc802408017b901bddc801601c84800380741c8002208001f3039b94801a195070006acaa30400ea1f6e4800d2081cb4001a01c1f00004ab2ad8008c080145903031080ac16915805000870c99000028800c083ad3900022080160805c390157bc80684834f40016080044500f9d8804801bd08017a080125f02d1a480080435ac007c1a47a4005608043a5014740803681d0f400660805c77029f38804e02c674003c08000c108001a51796b50048344d1c00104f8864002a08048b9001fb0800c090078d00004880da081227500290c8024161414011213b2b801ec210720000e0800407315224802a0800713006b30803403da88001e080142f005fac80327e171800823e112c01460802f4d006fc881140817693001d90800a,
  0x12ebd4001e0800305034710800c19fba8007e4ec2dc000608080bd0010b0803c17b5a80012082a90b00006c801e0804b77001728800c08022910c33608030022080008c04a578004804f5b8001e5fcb4c0054080e6090012ec820277751000620801d71003fac80580801a050016a480064a9010005438ce9800240800b3f1ea3808012080673f00a8e4805a08007e1004e78800826dab80064080e101000870800c022ba8001a080a63d008fa4802e0501d8001808125db0000d8801e02d0cc0038080c2ff00695c80780800c610015bc808a0800b6f38e868804602855400480800a3d0037448080093754059e08000df080011b03db31002c0806c5f00258880120c93a2f000004802808006a30115ec80020800f0b1222a08040080033b0266a0802a04b12c001e08523e70000f080621b82240078427f9c014e080043f0126c0800682136400021c52f00036,
  0x800a1304f80c800608017b90015d8806c08017ff0876f08096063ad4015008000ad08001332b4b75056608003017c6ac8805a0804e9b001d24807228b62000100808c27000780800208008dd008d5c80100624cc003802035c003c08000e9080074f01c67d005e0802a25003348802008009c70073788004037890001e0849e400380800755007774811a07a1b000a80800af305ec4080360800151032114806a080007f08000971f1d01001408002ef03c4d880520801ea108f54480060860593000288803608006bb0053f481dc01f80400d25e5e60002808c8afd000030800ec75094002e096d65d000018805a080107b296d2480600cba24004212d860000c0804a57010218801e480000352a004c02052294c000608001a3016300800a3ce484000c563ebc003e3546880046126fb400f601e1e0013a25a50401f802620c027008b2ac01c20807163000218800c032b00006a,
  0x82245d000a1c803c080012526e2bc813002a81c004a08035e7010d788010080378d00292880180806f4d0011b8801208003374bcd8c80303aa5a4000e080a31f00428880240800dbd186e0080100869a0002408003a1566058806e0801ead00fadc84e608004490bc4b082ee10bf6400040a5b340006080e2af003900801e0800269009fe480620800283264400c0463a44b4006208003fb00c6708004080015b481c68803c0830c47000450804208b29cd0000b480900801da501e8f4802408004c1097a7c80200857ff70000348010d336440024ab576c001e08002815f84a0806e08f89c900001c805e087e071000138802008269f9000118800402c58000080a69300076260a0c001408398e700010480300b81a790000048028089604d000054801808000a308000e333cccd00140802c9f0041cc800a0813a410000c0800c0832f770006a8803201e29c00f40801537000ffc8066080620900f2d08062d0f3b4017e0800ceb008f70804e,
  0x956ca400720915b8007808099cb005f68802e08ed1c01380b70fc01ee080051b1657f0859a0803457005cfc805e080357d000a20800caf1e08004e080a8fd00069c807e08102790001b0803208449a50001ac802e08001e70c89d080b0277090003408003c70fb7d88008080089b1cf2288022602c04001825e87c002003aa0c000a0800209280b90800e19f59400180817ed900048480520800049087d20812c082a829000078800c0a0350003c03337800800902fa9000028801c2217c000b6081d405000424801607597801703b297801020800bcf0017cc82e808322690001c4801c95b3d400200800cc7007a74805803fe94003014e23c003c08007b509f3548074433cf40024084bf8900008c833c05ecdc000c08012b53199e4800409254400180605dc002a08026c30423d8801e080074f7bbd6c804808115090000cc800c31eb940050,
  0x19b3c00aa0807de90069e0809a080013308001e7028615001808004430182ac82f061baf400360801e8900265081600843cfd0002d080fc08495d10000d88020080bf890005688006b403d40036b74900008a97b7e400e208001393d7ec8806840c8b800060803cbf056c6c8004080f18d000fcc800c727f140060081b7ed000294802c28f06c003a08002cf0acce08026133bd402082fddd4002607c918002a87134c006632efe8007008000670262f881be0802af100b32484bc080390100bc24800a080079d014e508032080e4c7001f94803a0800ae5ae2b08803c0804c67010fe080a21106dc003e08003c71478208010076d4000680df49000041282c8000608277cd0001748008122e04000c9e840c00760264d8000c2ad2f0004e0c65c400d2183f9000060800eef03cfcc801a080309500085080045cc418000c051db00062,
  0xc866800581e80b8000e08001eb2c68c480060a56b0000c01be68010c2cd660000609d17c001a43efe0000a19d30400e008006cd146c44801823e37c001620eb300002b8fd5c00161f52400024080000d682428816a8a9ac4004e7433f8005a047dc400820801583014730801207733400240801d7510b27c8012080013700e940801a084f7c0082227d4800320523e40640385d7c00a4080074f0039dc800a80395800240805eb7024a80801e0802135000bac806607bf4800080e3398001e163fcc00460800101071e2081080800aab002bb0808c0800cb50056f8800a1e6eac0006041f88004208008712a7584801a26066000720802d49021bb4809c080026b1724248118082a0e300012c8080080022d08009eb006eed00060800bb9005018801e042c7c00a00802c41001d94808c08006fd00f49480a0,
  0x8001af011e74807e67a0e800f878df780240585898007c0806d0f000330803c01d29800060825eeb0004d480180f939c001a0933483000038805a0800d556ffd94802208002a581f63080920807f6d000694809420cafc00d2080fd85000ea0801426043800e808002ab05008880360d72a4009c0cd4f400064ec438006c090360004207fe0c004e080013d080018d0f4441009c0802113006438812208002ef0076b4802a080976f0007d0802a080405d000a1c8024080006108001a30d388d030c0804faf0042bc8268c065c40030080336701203c801e080085d0057f0801e08010bb00153c80b4080007f08000e90674c5006e080f8ef004d50802808005b308006cd004e01000808004ff010db080cc09614800065058d4000c080641500082c8016080217d015438804208007f77aa8dc8014080011b1b793480460878700162080cbb30001bc819402bf9c016008015410062348318080031346a9f481fa0800059129400800c,
  0x80031d089858802e2d1cd400a2080869900aea8802006f8c8001c08001c1494f70801408111eb0001a8801608015c103990c809e08009ef011600812002bfc0022e7febec019208000b5183940808a0d27f400160800e09150900803008013f9019260807a7bf46c026a080276b06054880160801307003ad48032080019908001e704e729000ad894ec0018047db4002c8b988c001008001073480fc802c081331f00347c80100800f0d21f5dc80180501fc000c0808fc9005514801e0804751002df0808c039148001c0800f951245c0819208002771708a480680851ccb00002c8094083fac0006080006d080057704dcb9000212cf8c005a0800cb9010ea081d40a85380082182844030e972ef80048080864d00b58880160800dfd012aec80120801a050186d8806208000df080016727c61d0078823bec002208032ed042240801e0801d7b000abc801a02a530000a03f78c001e10000131491008036,
  0x82625d0003f8801c0800407019f508018080a35100dbc080240802bf9021048802a0fc2f4005a08004a30cced0801216e054001208372c50001f8801408560000ba08cdfed000034802208003552f6088803208057ef000be4806429f01c001a0803d73009e7881660835e3100006c800c098a34f00000c8060080008b023fdc8036629f8801dc0800ffd0083e0819c1288c80110080074508a418800a08019ab007b54803809456df000014801c09765a300000c804a071cd8015002bb68017e080306701881c808a251e3801560ef4fc002c08055c900d964807c082306b000204800208038c5064c58805e02c64c000e080264b00469080b808022e50abd8080600be5c0000e02c924000c080060d003af4809c0800e2f031c0480943132fc002a080006b2134c88078080268f00115881ca080127901789480040802417002d54823c08014d5002f2c8024080274d0a6ff48022030be80044081451b0001c0800c,
  0x22870400240801d690123ec802e08005a7008e80802a3001a400aa02e6b80012041b54001c01b9b400aeb63b20006208009eb00187480b208003a100e77880ae081b3b3000234850608040a304c690800401f27800142e8ee000580810a2d0011d0809808002418a748080121f3ccc00340800649005c34800602a6a80192080064704b3fc803c0802c9f00b0f4803c1607c4002a0800115031980804e33b814001408010251df77c800a40b52800441862600048164ef00028080047f09eac0803e0a676c01143e95c4005e3353a0000cc8b66800c60800737246834801205cb98004a03bec4003034a53c000a37551000320c75813000004825808001330119b480466e829005a20205340024080a207004f248022080001f08526080320368fc0004046ca4001808008dd038a24800608021d7004b188068,
  0x8072cb0002c4813a11291002220802b33001ad4837608000590326408144052f680054080061f00dd10803e0801241001f54802203ed90000e0c3e0c001e0866835000218807caba980015c08068450009d8801e08009ad03c474804a071488004e886e64003403525c000e58926800400424f800380bb598001e08077a700941c80421a5bb8008808002b303cd9880022a5b1c000a0800af14d7c00809c080014b00f888800ed0c1bc000610cbe000400b30a004ac09ba09300000880880801d411621688050080636d000e18805407a9f000180800b9b219640804c084d921000048805a0801a87000e34806808010a5011dec826a0809b51000410814a08003d16cc6a4802a0489e8000a01d96400240c58740090080013702c9048038080268301c1a4801008009590057fc801a080110b0033688022080e6810003548092a6b44000360800b2310f2448018,
  0x27874c009608079c90133a880048a23d00018080008b080010701f3e100020800977004114803c4463bc00840a9ec40034080254b003864824c080697100f11482100800c6d03c834800e080321500056080ba081a66b00067c809601b9400096786f0400160805fd50024d88026080baf100026c800c080067fca61bc802a02aa10001808018c101e38080182466100034025c08003808003fd003e0880360846ec003c0802a6b00bc54807c080a745005e5c802c0c1e2c001c080e125000a8c806c0a4154011a08000d3080015117d9010020080063d002540804c1ae87800aa08003df00541c80d208032f3000a1080703999f000d4020068001c01b210000e035ddc006004b3ac00120dc210000a08f49c0036080018500b0108038029d80009a08000ef027cfc801464c8c40042148ba0005a39d7b400220801f1b000d6880741609c0002e,
  0x80bd710001bc8006080017f0a4e68802a1e25bc002008070870004348024020e34001e4359800010024d200080907660001c084a6f300025880121e54b4004a08373a900007080129d4504002a21f15800600aa068003c0802e3f017a4080d60800611080089b002875008c0800ffd002f9c80c408005c95a222c816268d750062a08002f900936c80180c57cc004e079530003e080065b00d57c80060801af30ab29880281df7180002028804000c0253f4003c0808021001b74800a0c4ad0005a080a49b00b64c801a02cc68000a08027c506f6e48018081d50300053482487ffe34001e03530800480bb238000c0801e8f004e1081b409079800140bf1e0003603761c009608000ad08003a906a9d900e457c38000f408020330044b880120802627000bc4806c0807b5500030c800c0800bcb00ca748026080032b494af880220ad1840038,
  0x81e58f000f8c809a06ef4000380d9a30005e08009fd11e0d4800e8a3178003cbb360000cc9835d800120800eef0082b48066030e9803341ad03002e4110cc80016022c44006005364c001223371800320800de507262c80823d8e10000e08250390000ec801608001fd080035f00da590062082b98100005c804e08062d700a9d880c004b428015008005274bf568804608004c7080071f00465d004a04e718006c080a2af002710803c0804df90284d8803008005fb7989f8800c081d3ab0000a0800aa6656c005008000c1080020b038825007c0810ae90038c48012080155f000d50800c1d197800240801a2f040290802a36eacc00666d5f90001e04d25c0008080015100d84c80060d21d800ac04e660000c0819201001938809c08013bb018690847a57d0bc03e4080571301811480541a90c40074080a30100049c8048174de400240800d69003e5c8004,
  0x7614180054080049315141080080489e0001608000c70229448006084618001e09ac09b00000c80920824ae70001a8813c0930300348080472300a8c0808a0812ccb00017480c82dc49400f43ee86c0060081d81f00036c801a525d40004e2498ec004813cd0c0012080290300119080340800301004ed8800e0801f4b0032d480240b389c005404a5b4004008008831599e480ba03ac9800248c1e400032d445740204080011b01000480460800593009678817c08001f304db7080041b6c1800c8080351d002b18809a08006239f0cb4810e080546d0013f884ac140290003a08007eb00ab0c8032080c76300164880060b20f4002e03b7f0001a080134f072cf480305d7fe4002e080013d080015107f0e100060802c57097a04802a0800b2d06b1008044080009508000f1064029000a08001fd0601bc80480800de700852c800c0251c400ba1a6aa8004408000c504f1c08066,
  0x30dad800408c1f48003c080101f0228f0801e03c414000c1100640008080309504f39c807608005d502e2c0800c08013d9198be8805008002870076788006080013d00e03c807008003a9089ae4805408055a900051c847a45e700006601f35c00b408011ab006dd480080807140048100654000c080bd8b00082480060ad818025c93327001500dd8b0003e0f89b40010051264002008001f7037384802a08002bd0230808006084b7c90001948018121dec003008ca2530000148066080095909b00880c00800347464368806a595a4c0066041a48001e08044ad00222c809c08001850fb28c80e68b2b7800a20800a1303bd9483ac08289070008ac802c08000e90800277021635004e080105103f87880a00810f730006d8803e0813faf00013c802e0590100014080e2570002f8801202bfc4006a08037450012f08062082c1dd00077c8052089b6801d608001a5512a648022,
  0xc3570003208011c500aa54800616dd80008208058150014c480320801855004ef88034584df0004a080035bc6673c80882b839c01f4080013301357482800800577035f34800e0a05f8002840dbc8003c08068ff01aac0806225661c001c080e9b900030c801e3f7de800360803cdf00042c8026080033702b810801c045858003c02fee0008a08047b101848c8098088cf7700008c83220801319004068816a2487440004080154104d76c800c0817b3900038480540804c8d003b04800e08018850e50a080360812c2f0011fc8048080018d03535c800a03a530001408ce4d9000058800a081c38d001b0c805627cf68059e0801e2b02dc0c800c0804855000a8c8002080019900aa3080580801b3702ca60800c66b4d8003c0800bf5049830802001c79000460801c4b00ee448096c110e800440910c5300001080f008009c7120530813c0800269080032b01072901641916500006080024b00df0c804e,
  0x81435d000f60804238411400301bab6c0066021450011c9d8ce800106d75f80056089b4770000dc804846558400ee081008d0012c0804a08052ff000544803c084a7df00016c80300800dab005cec801c0801d87026b74800e0801fb500298080580804337001a10802001f870003a08056d5000d2c8012056748002a08000df5b9d4c805a07041000146a42d8003a08002510f648c809e080074b002df8807e08006ad547f64801e049a6000300c7780003a6a2da400fc02a66c01aa0802f57006fc080fc080091d034f088158080db730004a8805808001fd080075700b1490038033668004208000e50c3734803608018a7009868804808065a100354880284fce78000244bffc000c08001cf01c9cc813e08002e31f3450800601aeac02280ea77c020a080009506c5e080ba081ec730008ec803408004fd46d21480020808f690010c0800a068d0c000c08227cf0003e48012,
  0x311424000208011d100ba5880640800b990529b08038080dff10001c0802a080052f35cadc803a080878f002bc880ea08002810948848014040264000682aa1000400f8010000601c70400202f635400d2080051b023000803a08024cd000bdc81080800061080021d04b1ed019208027550056288008080144d002e48800c080e4f5000110803a08001c1650a8480141ee6bc001e085676500006880b40809ca300e2f080341fcb48004e08004c10034d4806208001cf05f398848608a4b401ced21b80004e08010733e65f4808445bb54000a091848000e1aec3c005801e6b40006052d10002a0814a97002ea480020807133000248801008005a714d52880a208000250d9e54806c041454017cb238ac0132080259d0407008022080028700cd5c801a2ae96800223f5a24000c0471e4005a0801105002238802c08008e9745960804c0800be91511e880fe0819b6700013c8496,
  0x4939c00580e1744002002a1f400fa08000970b0d00801e6157bc0050c38f2c007e17906801a80800955007c98805c1078a000180804dfb0357708064344118005a0800347021c24810a081b167000ce08024080248500c878817e08000e5080059f030dbd00b40804e8501f50c8038155a740022b4c600002a02dd2c00c804772c007e082462300032083e80f6f900036088d1750000fc80620810ab90000e080280806e29001530800808004a30157c08046080a5df002ae4805a0800223382980806e08000e300fdac8016052818002608027530c6e44802a378158002808ad08001e0800577013374808c08000ad0b93bc80340800a6710dab480ae13b750000e314924001e08006f10547788010039048003808001190ea968802408013430071c08004081a8690002e880bc08005950029c0806a2c954401be2a845004840801bf7042b5881d608000b537670c80a0,
  0x801b4702b37c810e08031d5000640803408650a70001088006145614002a052c38003c305e8000180800a9911dc90803235315c01f201dae800840800527005200803612d7ec00f0080011b0426d48046ad3c5800a225a9f400440802185000f7c816c13c53c00060801b2f0021a8800c0806aa30005a080440800071080023903b60900480dd068005e081d12f00084c80560800ac102576080960ad23c00e809785a300002481160e1668004608003591e8124842608024c5020520801e07b0e40008da30cc00180467cc00a6080010d080029307b4f9002c025b40004c08000ad1a4438804408d05b3000020801608015912de844800c2a198c00740802f0b043ec480060805e8501de8880240801ab901c6608058173eb0005c141478002202d72c003208582350001708076080392f0015e481f488c9fc002e0ce52000b009ae800040080038bbfd000800e,
  0x38aea0003208004b101250c801e080005908001d3049701009001e520004c08000b501aa188012087700500002480cc082305300063c808008085a3005f3c802809ed540102080ac63006e88806008251050001388014140d500144a38c3800660800d3d0aea4c842c08001eb01082c8298080143b000eac802a0800fd3009d2080249178c8006c32c100000201bbd40070ba72cc000201a4f80012363bb4013c122e2c000c5db9ac003208000fb038900800a080132709b33480540a6ac40032169fa000120800dc705a19c8028547c1400080f481c000a1600f800080801645000b98817e08000672371d4800e08000bf08001c9017da1003a08013eb007014806c0802c350009248008098014021c129adc014a0707f800a60528e4005608004692ff80080ca4b5de4002616fc60003408006f7004b1882242985b001241ef0a80026,
  0x82ca670006d8809c080169700bd60804e3fb1fc000e7f151800580801ee300e4488026128ccc002808013672578a4800e8f97800010081631f000420803e1dbe4c001e085877100002880180800095712b38801e090bb71000034800a080013d0da298803009a8ff30000188264060600050a025374000e080b2bd001870802421daf80030122008004205383c000a08012b9027b10809c2e84c8006208010c14087648048235c3400040810d63004f5c803e08001f70d4080802216c734005608000670226f0801808049970009a08036080091da95ff4800608066eb0049888010103e48002601e4b400d6080276d02769082d20852b410002148010080648d0012fc80200801b0500c49481aa0337b8022608030fd061b5480c2080025f2ce478801e184b8c00525b0818007e02a24c0012080039700aea880060808baf0006b4802601bd300052077f640006,
  0x1cef4004e9f5ec0007099e460001e0807aa500123c808a244b90024635c9f4000c6ec7e400321098f80012080075100d8ac801e0800355014878800a0800b89004adc809c0800b5100e36481460533f003c408b596300001880360802abb0119348038857bb400060800cb50026e0802808004930f0630806c223998006e080230300092c8052080085f023d788062bd983c004c48defc001a0800101080058102ccd90042238b4c017401f7cc003471513400740801a2307033c803a08000fb00e0b8813a270a0c002a407cb00072ac831c000406858c00063549a80038080139f012488803a673704010e1e925804d002b1f8000a0802cb30005c4801e8bfe78006808002ab0f8f18803408008e13563d0807203090c0006080094300546080200800cfb39abe0801c0805c1d02adc8806608006233d39ec816e08026c90006008114,
  0x10ed98003c0800373438b40805a0244140078241b8400ea0801dd7001e4880440811821001dc08058416a90000202f47400a20806d7f0002d880100800823002238800c08000fb09bc70803808005f30144a0800c08021e90012e88066070e74001e0800223040a00801e0801c1301daac806c2fe2ac004e298030005e0800e350075848260548c9c00ca08001a32e71c0814cd1dc580204080b79500b4a08030be484000100846b170001208006099ffc011008000fb06fc0480a2082b0f1000170825c080003d08000950a40590056080263b000f74805854837c000c0431dc005a01bff000620f77a4002408004690213ec800a083f03500015080020323840348080476f009c2c8016086aaf3000030807e7ed8cc001e79ec48002a08058c1002cc4804408007eb11f344802205f4a80032a33c9c00300807f190012d480b80809467009b9480300801e3d00108c8014,
  0x800295786984805c47fbf400062717a8004004bee80008083b6cb0003b8805208004cd0137ac8014cf85cc001e0800043035780804248623c01620a81cad00000880cc08039410009a080ac08002516721688030095778005a05a45c00320b2ab006be0e613c0030080139d00606c8044084e6c500015480182d630400220801a23015df8800c0800241019aa080aa36edf4002a027758001c0802a73012c0080120800b470072fc8018080007f01dab48026080025f031ba080580802831031170800e080097701198c80d80bc66c00d61e62b80134081545d000370802a0808aa3010064800a08e8741000018801261f3140018b5a154007e08000fb04d05881020800b3f4f08b4859c0da92400060818f110009b0805a02f38c0034b2dcc400389dc25c003408017cb05ee0c800e4d8540002808002bd0800737005a91006001f3b0001e0804fa90004ec801e,
  0x479b4002aabac3000660800347015cc4801008001d31040dc818879eaac0120180000778080c802a08012970075408114080c293001da880e808016d90039a8800c0a3f500002b5261c00280814a170001d480360811d110003f08020c39d3000300802beb012fd08054088318000abfdfcc000c0802195000dbc806208469730000688114076a5000ca080982f00990c8168080327500099c81980821d9100134481dc1d3c5c00640f1cbc00120803bcb0016388024080006108006ad047f71007e9f0dd4000605d318000e0800d1f8c3d6480f0080ea8500023c80120b8c2802bc08002e30800641007d11004408001d3018ad8806c0803979004b7080840801a35020378801e08000f10139ac81060800d013a0ec081e8da287000fa0800a930795cc803c0b52fc000208001df070180801008000c5080028d07afa1002c08001b1014a588016234a4400e00800cf704b30480480800ae50d7e2481a20800125040ae88036,
  0x8140350027f08060080833300621080aa7beadc0010290a54000e053780002e0813b8b000654801e04c518000e042c1c010012aee400360801e0b01a6a08090080015d074ac0800604a9c400a4076fb4029e068c7000021de80400a808007451118ec800c081d3f50011bc802a08002590ddb10801c0810753002d7880180880a590000a88054d3f02000200280a00118080009d0800335029c7102588f64c002942fc26800320805093016904801c080a53b00582c8006080010105517080380800f9500cf8080a28fe27c000c0dd8ac00420bf72000220226bc00440848c6d0001b4805a0800da309eae0802a5f6b34004e0801b470026308012065af400b8098cdcf00000c8008080004f08001bb02f8cd004c0217a40018175ecc008c03cfd400d00818b57000b0480c60801c4500648080b60800b47001e8c83f40ce64c000c053d0c0038,
  0x80132d2b3838801c08001518ff820802408001cd00d3c8806c313380002008dea01000040804010ca400024080cac9005478805a081c361000234802623ac28007608001af00a6a480e627ed400126080045d1dd07c80464cfed8000608004fd00fb7c808c0800f171eb284801c081795900036c80ea0800cc700c58882180ffb78007008000c508003d7064c09004808002830d9398800605b34400021d8d78001cc9da7000380b52e0005a0818fb9000184811e08017f5004290802c08dfc99000038805e083ae1900042c804208006110030a8805416d670000c080bfe30038b881e874d15801c208ff2f500003480fc45031c0028651fe4004808d69c00141e60440076729048001e0801b910061bc80480f948c003e0801915001990826a080114502c97482b80361940004080970d002ba480120817701001860803203864400580b6eec0018088d7d30000848006,
  0x5e2a800420800509008bbc807408003cb003d7c800a082787700007880660706a40092080353b000478802e50f0f4035ad5145800380814a01000598806a080144d0023f4803844de14002a083bdd90001f0804e0801445011d148076d39c6800486673f80032100000d08000e9960105000a01a220004a0818095002974805a08293c50001d880f60802681000fdc81c607b7200162080fa990002ac81bc978cb400381a249c00060d11e8001c08069c10019b0806008005650076b0801408017bf000ba88088099eb8002c080051703dbe0804c99520800b008000a70418e880901008e800f60800de703550c801c11d93c003c01abd400240a3b54002ccdcfac002430829c008a022fd000f608407870002d484a80801ecb167cf4802c0800d2b06f944800a0b2e780024081f6a50003c0805a03a05c00da05a5a800a60e3b74001a,
  0x8002ab00a50080082e5230000a080076102aec4801e13b72000b4080025700d008800e082308f000134801c0804045001f2c8026459fc8001e08035bf003ae480a02be17400480800175cb030480e408082fd00ef7c80e00f1e7c01d408035bd001e8c82821016d8008ab041cc01e4162684000e0801a2d0058a08024080153d005e48803632ce3401600649740012bb16e8002a080bef9000c6c8048d1e644003828ffac0006031eb800360801091001b64800408001615336dc81100349c4004608000710800139029149005a1da05400240c4a7c005a08009fd3f4c3880d40803497009610814813f920008c0806faf003bd8824c544810001808db1bb00008080120803775000b5480ae08017d502f20081ea0800e8f61d904801e08000ad90b2b080120802d1f032f948024080be790008648060080afa30001bc800e08054f700648880ba20ebac000466792c005a,
  0x80058fc5f10084be08000b5017bac80480f1b74000408008ad001a64802c0805707000bbc800a080060d08e680801206fe64014c058ea4000c3a19ec00d82a0a6c000a08000df1208b8801e0800281124c74800e02497000b2080187d1dae94801e0804cf3000bd0801a080ed590002b48046067fb000b0080120d063a7080d05da7d001fa081d50d00009480f403ecf4000201db90002e01dc04006877b364000a9349b000080801319049100803406a968004a08002e312e0848064080007f08000e503be8d01fa049b6803ee08014d50024cc80020840477000568800a0802b4f007d0480260801433008ea8801e0805219003b24802aa583f8005208044ab0006b4814a0800cfb004a40810412f42800e46b1490007009260f7000030803808044bd011260807c082865d000498801e0800c91393cfc807208007f7394f98803e080d5b90001f480040801c99000ad4801207b4200030,
  0x80030101be40805408004cf007ea8806008009c700caf880440fadb0000a08bccf3000024803206a8b8002a0800c771dfd94821608c189b0000888222080c8b7000334831808004250c6bb4801c080084104043480260800f31001120802e0800095080013708f815004208000c1371b808012080061f0030cc80240802bcd0163a480241ea35c0002638368000608031d500052c803c129a0400044a472c01a00800ddb003334800a0804eb3037038803601c5e40006080917b0001b0803208111830002a4815a082d5bd0001f8806008000830242e8806202a04c001019fc14001a6c1d80006608008bf001f4c81680806b27002a1480ac02fcac0120080025f10f47c811434f3740054080cb9900036c800c044eec004208000e913bd2080c6080616f003a44800e0805dad0005f880a80800db700435880b40b248000300800d2b001de0806008029a1011f6080720800d0f2b5094800629ed9000a801c3600010,
  0x50fb402b6040fe0000e0c6259500000483d808006d900a10c803408ad51900006c801e5cd03000060800a6f4ad60c8008080015b080059500a57d0054080127d0072f4805a0803d9d0414c8800a0bba64008a080156710a310817a089aa810000548006086c41b000030800e30d2dc0046080aa57000378801a08001df074d348042080035b063650806c5ff0a8005e051e4c003c080022d010b0c8012080002f08000490f6181006c080038f0800577003fd9009208164a7002aa4809c03311c019e080364d0016f084420808f1500186c807e08012bf05edd0801808001eb02b9208006526aac004a081efe500094080100804e9b0005a0800808024cd0b5f308040137bb000303b853000e63c54c400e80822d8d00015c80021c20d0000608005b303596c809001e40400220806e7500e760802008004eb025c60804602f9f4009608003730762788008080368b0825b8802a0802975017cb4801e10934800360800517006ed4802e,
  0x6cf680016c280a400540800821002124806803fc7c000a039f00000c149508004404e9e0003a080001daff35c80480802e7f00d3448048081994500105c801a080038f08004c10062490018291808017201fb3c050408001370350dc801e023040000e7c285c002a0c60b00010b04690000e639f6400420800035168cd080f00834405000050800c080438d041798801c0800f5901626080300ded80002a081a32d00038480c2044578003608241730000ac803c080098903aed4802408000f101586c801208186e5000278808408008e1002390801808000e302e3a0c03407e2e800260800b8d0b82648006089a1d1000020804e080017f01590480240807c1b005dc4806608006410064f080d60de09c008aa69e300020b14bb0007e0c3a64001e080016f3554a8809a080a5110031d480144f0c1c002e1000013080006d487ec1000ca19058002003f758016e,
  0x603038000408709f3000030800e0b7fdc007e08001151b9908804e624e74004c0802a7301f434800c081744f00120c802008007f7001f6c80be0805855012ab0800235e82c0004080a56100066c801e0269e8000c0800b6f0188d0805a08029d5017d54800e080014b0106a0808806c750008610ceec0252080aa000460800e571033ec801a08000e50162e0800608004c700727481560828fed000148851030baf8000a0805ed9000b94800c080050b0310ec800e033640001008004691285e080300800c832cdb408056091112100001c80041a622c001a16ec58003a0802eeb0100bc806e08003b900e438800a08a271900002480a208073c9000750805403ec2800360800191d539848030219bac00140801c27046a1480160811239003cd880120800151080025700f47500180800dab10d96480c60814cd1000af880560552ec014208034a50316c8807202bac400443bd614001029a624004a,
  0x45528003e13736c000a080014b2aec88803c03bd60004e05aedc003c0813c9300078c80aa514bc8000a13d3f400240e9b8c0074108a1c05d04a00bc003a08055a90005a0803c080007f02f9b880180800cb30013c880080815c41000518801e24a67c0012080f859003188805847ffe8004208000b30e15ac801ed13ce8006c02568000380804e0b002a70800c0800095080045d01a609007c0800191010b00801420c4b800040800f67030210803e08000c7046244802208005092eadf08026080052f080069d00496500460800907381ca880480803509001578801208287c5000354800c045b94003008002bd0bfa6c80320c162802a606287c00f008003fb013b6480700802063091efc8056576550007e4ae6dc000a087af6500012080120800cf103d95c805ad7a37804805ee3d8003c0801fbb1330b0800e2012e4000a0802e570004e0805a12da4c007a,
  0x8000a705f94c8032039aa8003c02990000720800281140624802e23334000144707e8002203ec7c00262327980046021c6c0012080010f04a448804e08082f1000b94803601e930004e094a3400980856a9d00007480be0803f3d000fa8802a080046301422c8126080022d47587881ce080172317b77c80f20809733000268802e21c18c001a08005d52b1a28803c08097930061a0802408000ef010568803a02cbec000208022e110b9e0805409bc79d00000880b20800eb100414c80b48f88b4006e0800c11002ab080340804e190023e880502126480036a41b44046e080030508b5808030080b993006c2080a00dce6000fe04846c003a3b7150002a0865459000084806c080d5770001748008049214000408003ad020b4480260270e0001c0f2c88001208004a90433bc8066649a880096080064904ef0c8014063c2c014a06f9500214,
  0x880d5500015080360800a99003a7480020802cff0011808048085c2190000b0802e08003a900a3ec80140f617c006a08000f1013068801408036af02e5108294080058f080074b003059042c630d9000a60800ae50a092c800e08003fd08006ad0061e9022e080012552842480700800b570038c480020802f0907ef3880280824ba70005e8800608c15400120805efd00058880180800e170036a8804208003f5052b9c801e0805a13005658800e0b40740010080597b00093c800e080009d550480802811c31000424bef1c000c081c80b0000b4806e08000bf3648b880400801da50073f8807208000670be65c80380805125006404800607a73800220802285011d6c80540825d2f00018c804208001b1015348801209fa94500000c80800800cf1005a8c81bc042de401b60801a8701b8e081fe0ee48c042a0845100002080138b004e5c803a71bde80018026838001a0250fc004c13cc2c001e29ca600032b03df40010,
  0x80961f00e0ec801c2e07dc00b699421000581d1480006e03788c0054080493d02db3c806a08000a30351a881682946d8017cb65d20013006e400045c081342900028880200801279012868800a2316e4000e080a529003a188024441d30003a080180700f894802033c1c40016083a300048080078b056e2080b02cbdc0002a0800443003544802e08011a5023f708002080008906f11c800c083eb850000448030050adc01545e29b4000e2319d000120222dc001c080074b418d0480786076ec00140802345078c9480540ffc5c047a01bbc000280800a933cd4d081f89e5c80001a2af83c0072080021d040a088006080930100bcfc804e1e1240000a1792a400ba1c58280006186384003c04eb4c0002040750004e09365c000c21709c004c0955f0b00000c80a29c19e00018,
  0x198d6800085621980066080022303efe4800c08005d12fe6b4804e080029500e67880340809725002dc0806008001d300bd0080061a9afc00360db4680060022728004e072b4c007408004090800511007c95011808004e1098c34818808006d9019ab4844e03dd28005624bdf400a20800a49001658807c03df800006080020937e114801e0800611029b088008080025f080052900dcd900602ca6b8010c030810017a79449c006208006cd080099b002349002a080605f009c7c8036081191b004208800609c6463000014804808044bf0006448030033644001c08138c7003dd480480801069003264832a080001f08a0c080fe0bdf2c015404b00c018020d6240060082dcf7000594800e08031a90047c0801e298f8400100807c7300d38c803808026ef003d54801839f26c00040801327135b9480a408251c3000bec80de0800c0b006d48808a2812f4000a469e30000851c2000096,
  0xc4cf9f000004804c05b76400142605cc0058204d14003e08000a76cb0008082080017b03cb6481c8080694300533484c41020d4014a2000005b97190804808c61a50000408088082559d0002708006bde85c0006029ec800e4083fd0000e0c0074001cd277c4006e0623e00048080048b00b83080640870f310001088008032668006603f16c003a0800bdd03b80880086828580004080043fa249e0805017bfc000422bb4c40016080004f02d870808a080007f0ddc7c8032080096b00311880280800aab1db5a880ec0803fe9024b50822c080059316cb78826c08006a10035c08048043cf0008e08279f10003cc80189d5f0c00a40801139006974801e08000a31ffee080ee2f888401760b444800184d7368000402856000064117a4006e080827b006f5880a606e37c003602334000320f81dc0028359f34002a,
  0x4f19804da08333950003048040080032b0110ac8042080303701c800800e08005e705077c80880800fa1048c3c80180803e29003414807e0800f0700637880080ae72800303463b8000c315be00058353a9000180801a4d011640809001bf60009608005d5004b248002080385303a7508054080020908002830312e9002e08011c30dfe6c80080801a7d01af448054080035900d484802a08000f10348e080540f65a80052083e4c500012c802a080033757204080840800bc308cb0880188fb3680048080364d0007f8800e0ec2c4013008008e10062f4806604ddf0000c1c0d5805dc080011b06e9a0820a073ddc003002fab40056080016700bec0801e085a7730000448016080047f005a78801431c810001242848c00600b8d013000004800a09aff8000e050a4c007c66f21c00a208001a51148a080080863ead000070801e0814b5b000cc4806c080038b080074500490d007208034450016188036,
  0x85cf800c808172390004188030080035f0133b8802a080098907be848004087cff700009c801e067350002a0807e67001af4807a473ac800300818bd500075880581cf8d8009610ac04004a084d3a100008880dc08007cf004320803c080169f09b838802408019510b11e0801401a1b8000a08004250882e4803e080003d08002e32b9199003c0800de538897080820805eaf00047480ea0804177007a2883de0808eff00104482ae0a8e8000e817d15000120800cb945ebec80260801db7039f40805202f094006814974c0006080007f080014b0a2441000c085ea39000268806008093a7005b5880481169080018020d58000404b4e0015608008055a065480300813c1b0022d4800e300de8001e08cdd8100001c80580800d3d017f34804e0867f0003c080022304ea6880721ee64c003209c4b0d000010802e0a50f2700000c803c37c1640014052eec00820816781001290806611682c0296,
  0x8005b31e98d080960800071080009d02001d0032100004f14ef608036986bfc004061fc5c009008061b5002004801201d1f0003c4a48b800080802db50039b88022080029500a8cc80840806bbd01974c816e08039e5028c8082ac0800b470022988230080154901707880d62ffc04000c08001bb00bf0480a8024a8c000e054c2800060800bfb2926f480160812b810001e0802c3d1a9800220801c8b00233480786a1e74000e324158000c08031ff0093a0800608082df0003ac80be0804a870007f880807ae8c801b4082b963000090800e98abcc00402bbbc400140a177c0028080c93d001fd48056080084123f1708060061270017802a6c00014080011508001b114fe89007804a998001c051e10004805136000440805f3300d65881aa08004eb071eac822e08421cf0001a8807809e1d93000008816002932800120804bcb01d94c803c0800a99006a7480ba08f7a800d8,
  0x8058d500126080144e6d78000a085d6a70002c480540800aa91397ac801a6aedb801b4080049300a1a08042080008308000df03492d00f00802b9900954c836e84e3e0002a087a3c00580779f4001808005d100563480380807133001274800606ad9000040800e590014e8802a0220ec000e080079f6c2b488024080db85000af0802a080474b000de480060885b0000c265fe8005e080271901f65c80ec037c6c003c0805f950082dc8058080e963000714801843ae8c002008693eb0000f4802402f8b400640800e350ea114804e08006a1014ca08096080001308002812f264501f424641c0162080d21f0008a881b6080015b095d44814a080009d0e21a882be0d46e400520806b5f000408803818ce7800300860e21000148802e0800557263f94800e0800b9904ade080180801c81072e90806ad40a3c001e1930e0005a156bdc000608039790568e0802434852800a80803d7b0007c8800c,
  0x8000673f56a0802a0808c6f000594805a08003d1003df8801a793bdc004608012b301f1588030080dc270045a880960803127003f3c803e080263505d6b080a2081e44010208117800040471c0005008016af0e6ea080a8080037704571080f6c096ac00060dceb8002812e088004a086f9b300016c801808077c5000274801c05b98c004e2155b0002a08004d500477c800c0a3734001a0dff90005e12693c0006a111c8002408000d31f08c080d80800083089a30824608008f50471b4819a088b52b000070802a085f9cf0000c480220fb688003ea7c11400700800443140dcc81dc064dcc0028b82774001e090c547000018804a0eaecc00281d6acc005607fc28023208020ed012cb4802a0468f0003e049aa40058080064701c284809e08013070e8828809611fb0c001c0df25400360800de500187880620801345000c44803a,
  0x89e3a400263042b000a207ccdc003008002ef0800347023bcd001c080175d115d4c803c4b07a40066080006523c2b0801e3bf574000846f73c012c08089d1002b4c8064114894006096e01c000e0801327317fa883a60a22c7700000c80300803c8503294c800e080010d08001671f94810010080008b0800199034da1403e0800b5700211480ca04fcb001800847111000330837a080078b00730c809c080036d2bde7c8004ca51740024080adf300315c801a0ceae000528d11c40048084663900018c806e0974b0003c0804db1009a188006292c3c000a0800ce3713ec8800808018f5001688802a0f4d44003c08004c70039bc800a031d58006c080b62f0001b08002136bf400041c055400d20b8c800036080954b0002f4806008c10c01280804be900759480123afd20003612508c00580800c41001eb4807803258c002c1c4da40498080ef2700565481f6,
  0x8035d504773080180817d73000ae08062080c83900448480ee0801471015480809608001a301070480920801efd002110802e08000a79f978c8002082a523000c508048080030500a1c0815c302b88016e46ad2c0412080015d08007ed00c649000c6944100006081826f00018c802a117c9000020809805000a2480520807e73011bc8804202b23c004a092468d000010805e08096d1005754803e079dd800a0080083f0205088072164a9c0044082731d00013c800617eae0005404028800700801acf00208881040801d3917e630815408084a90054a88012080038b23451c81a61f403800301a1388000602e7bc005e0201300042587574001e0801a7b0f60f0803e080019900b5cc80a80bc0dc3000004846e08005770dbf9880b412e7400012949ae40052080569b007cc8806208059e900076c801e0801bbf036e98800a01d664001e43a508005a080009d08415c803008051a30277bc80cc,
  0x156ef400300801e17063f0c802008000bf080017b13cacd002a029698002a080254f0521ec80065f2738051605caac03401d45f400141e635c002808019491ddbc48054071ae4000e081c8df0000d0802409b558005e338e7400440dd39c0040054da4000e080b9990003588016019c440012047a4800560804fa50169e4809477c3dc008408010af05883c80240800337032514805a0803fbf015cc080020de02c00700348fc007e080028300f96080980863b6b000130804c0801fa50170b8801a35a8d4003a0802af1000c90803801c40000be049b8401d008020e701db0481780ce574033e080006708000b50b5439005211808c006c38504400321b1028004813dc38000acc99e4007808007550ddd9c80d20800b89028aa0800e0800d21002c5c801008015bb085e6c801e100248000c0802acd0021f0803808067cd00ff208208,
  0x800e87187c2c804a08013d9004e40812c080202900162880187ac1f8002a025234002e0800c111cfbd8802a08fc2ff00002480120800d1f0013b0808a0800bcf141f9c80360801d23005f70817c08000c7028678810001db08032608009550393ec8004080a3af0002f480980707ec0004784284004e080440b0014d0803001bb70001208030a9002214824608027c1002760803e08022630007cc80287c4b8c00262fa8c8000a08014e3006c0c801408098b9005bf48034082ee0d0000e4800808085a500169480b4556cac00301f4c740016060ea000260800dff02845480040801d090029c4808c0804a870051d481361ce9a8030e087b07900002c80280800a3d0a401c803808028bb029f54803608054eb000380809a08001f3080026504484500d407b6ec006c0e8d2c0070080127100765c801e080008b019d70800c033138009c0807bef0002a0803609770400800802ba300b84c813608041f9003048801e,
  0xe96e8002608135a9000244805e080052f009f3080060800a9346cb84800808a104007208009f5002a70803408011591d089880868c172400182636d400488700bc0024080f5fb00049c8030c7e34400d2054c10000c856cb8001e080c56b00553c81b00800d6932ad4c81b683dbf0000a01e3fc06a4080039700be3c801c08002090800679006ce50032080019145b09880520809d0100279c800c9fd4c4002479797c00060b6898000819fc28000c0767e000100800bfb03390080260814863002cbc8004bdef7c00480800737004c5c800603d7700020043c700028080151100f180804208012b3014ed480203b278402a0907b74000a796bd8004e080ba7d003bc4800208119e10041f8800a09d764006608079c900d038804e18687c002a08008c30205c8805408000e908002b304ed51000208346ff0006f48028270c54003c0801bd90070bc8018,
  0xeaab00086083d46300005c804208000251b99a0801c080075100c58880500802b310005488006080016f0c048480180802e0d0049e4800c03b344002a09352000b20faf14002002f6cc05fadb3f88006c0821db700055081800b2af00054077f98001008026dd0425e88018030078008c0805815001b2080281c821000067497cc000608001011b55088050081947d001bf8807008001e7019278809835348801260801cc9009fac8010036b4c0024080013904464c800208189f50001f08028080024b08002ef017a01000211444c005839cb4c005a080013308eed8803263362c008297acd0005a0802f7500053484d40808db500027c8228033144001208014b130e8e0802c0d0a18008808001150946f8804299c9840006cebe18000808b0b8000608002a56e58ec801869edec002408316670001c480880800c3102f814800c34c3ec005a,
  0x808ef700982880480f7f08001e080026b1d50ec809808014e301a09c804c084249d00054c80421b8310002c08ea4800425963540058061a7c038c081a1a9000104826a080015137cb88804c6cc720011c0801aad0008f880423efee4004008044f9001104801e20818800180800ac10016388012080207d00b34c80b4080015d03267c805c080214f00b56c800c08061870013fc80120804d8d0196a8800a0802f6f0656dc80260800b3f0202d8800a1ff7ac000e08267e5000a1880a69cf14400fe08100a3002720838e08003b30094bc801808a4a4300006c82400800773008cc4804a089cc000060802cef021a54800408000fb016fd4803608a5b6b0000c080561c040c002e082349d0006788270418c08016201d70c0020081f369000094800608001a3080079f00d04900120811e5d0008248066270cb80028b2f9f800300858baf000048801408002595f4b80800c08005990042b8807008002bd00e658806c,
  0x474e10001e064c44008008a3ac002e0d2fa800421d9a0c001e081eafd000168808002495800420803b390038fc8018100154004808002ef00a85c819e0c7e2802f40800ad990f65081c634a214011c0802e57001ec48016029400003c0f9fd8002c3df61000040800a6114770880781a0c28003e07de4c000c08051a1001ae480780800827121bc480c408021af004f5c801e11583000d4080043f008b88815c0802737057410800a10c29c0006027090003208039fb00056c80303e1e74005808009230029f4803c4b5a3c006c080bce1001d1c80ecd7c41406360806bdb0083988022037f44002c085986f00004c80b4032a440006045058004c08006b903dd408026081b497000e2c8076080018d222108800c4ecdb0000c028908001204466400780803bd102c45480325d6fa000464de4940006,
  0x8005f314655c808c0805f5d01a254800402154c000c4736f4004204f470006808009f7002b60803a0805e21008574821e08116b30004d086a802fae0000603c01c001c08062ad0008c4801e088d7f1000060806c07d4d800141059a0009a05442c003208002ef00f538805e080052f008724801e08008a5002430803c0801b37119f8880183ff1c800069e565c0002080274d01b0f8805208007c90affd480020541d000300801f910df63080300800e21058ed080a80d4ce000185ce0d0001c37417800840805d050147908114080009d019f98832c02db90000aba174c0002082e7690003b88010080dae9001548800e080266500523480880801db70a109480360340e0023a080493700491483de0813dbf0005d0804808001371c4220800808475bb0000b0801e08001b701c834802a5c55400010609960001e080232900c06c800208048cd00ffe0800655c0340052,
  0xdaf258001c0802519053340800c0805cd10287888012780dd40002036800003454bdd8000e7e371c0046060ff0002a01b594000cd3470c003c0832d01000054801e98ac3000485becc0005408207a9000a38807e0504b40092089fb95000028803c08000890f0a00801c08020ef025b18800c024db0005c01d7f8002408006cd0093708006081fa1100007c80b2080a4c300084081a07a0c00001008001fd008b20808c0800565ca743880300817e970005488078080588d005048801025b108003208020ed004e7c80ca080017b0800265020ee10036080008b039da480c80801e89178fac811e080d687000258845608005770056f48018461c940026690200004e0803a130054c48028080536300792c80fc2f1d5c01b80800fbb007414804e329bf0004833098000601bf4c000be02175c002008008050cf65c803401a904009e0800a9300eba0803a,
  0x801d3f01ae14803c0800223080050300a80d0008080050b14a02c804008315730003cc801a08010e70058d883f4b6fb2000de0800fb500126c80024685e0002808018fd0224d0801a552634003a06f4980038080fc4f00027880062db734001c08114dd00393c801808002e3008c1c81980396fc03960806c73000b8880c0748e480026dab6c4001e082605d0007a08006082e2dd00005c801e082f1550000888030080448f0035f88028136e4800980800101067438808a0501ac002409ca840024080a8a9000674806c041f2c006c769c9c002a080026949e8b0806ca9a3080054024df0005e04449c003cbe0b9c0018359d540032080398b010718812c08004096a9610800c0802527029e588004080de9d0001508092080184d009a648082207f1800ba0801c3d0b9e7480b405337c00200806f79000a34810008018f50077dc81be08006072911f081080299800504,
  0x80ba5f0008ac80360800779002a0080681309d000162fe11c003c2aa404000c0804bb500309c80980b5fe400ba08008db0250308030080b5af000a7080ac2c9778001808022e50098b880f80d92c8000c027620000a0807f790014ac80060800c9d10cd40805ab45dfc00ae045ed00654080118d1f37288060080004f08000fb064ed9004a085fe40042080b15b000730803c14444800a808022090748e880100803457027fa8805408e4a0000c11de88000e0800a7500947c8004080c5ef0004a4805a082c5a3000090800c04d7d8008c0800a9907328080543350480006c96cec00cc0b84f43000004807e153bc800340952b8b0000308020080003b050c50804e080a2c5001d3c808404d3fc00b80804f1901008c8032b2401802680801307004ab880500807af90004e8803608000ad026c44802aa015b8002808001150e63e880628e3544003c037d2400ac,
  0x31440002c0361b8000408005ad0800623002821000c08002b33ffdf8801a08001a50540ec808a0800a9f00a180801e08026050006ec80a23c5f000046080017f32a474809616a8c8001e0808bdb0003fc808017e18c0040053a6c002a080024b048a3880e60e000c016c082d33d000084810a02b78000dc63d0c800ce08016c300100481b001b41c001e087a3f300017080100800119a9a550807a0800199080025709ee9501360824f7f0000f083020800e71044ffc801e7c7db00028100000b90df808036a6e15c000808000b503f11c80280800a4962b7948024080074f0cf9b4805a0800d2d0202688024080006d0800071054b1100a808002bd0062a0802608004191385bc804ed50b68001e08230b10003a480b80816c9900009c8006080017b1e9180808c033308004201da2c00040800c77002754820c03a544059459f2540012082a7df0000588024848dd00076080c8030006b4803c5592240030,
  0x80121f370e9c806c6bf8a4001406443c002a3a1ec0003403e5c8000c080819b00954080542611980006094d63b00000c80240800e21123324802c44e09c001c0800e750030b4801a0f670000ac02b458001208009433bd99c80f0080730301412480680f5494003a0800f29052da081ec080092b009a6882420800f0d0420f4808496bac4005a32c2a800640809c7f003180802001e440001018a560005c080c0d90002c8836c0800b2d5a1cf0804c09ca431000018804a08001c1039e3c80d88a475c00601001bc0004026acc001808000c508000e307ddb500060801619014d908024046c08000c08010933060308030080008b08000a737f7d101340821cc10000b88070080103d05eb788188042aa8001c0f7da000fe1744dc012c14b04c04720801ec500abd8803c0850b0006223fb5400121de168000603cf34004608003475882108078,
  0x800607027a9880ae080125f0244bc8050a6e31c00160800e7d1f8d808050b24620000c080f74f00236880285811a8000208282130006d4807e025be8001c080016f1e81c080b00976b430000208006080013d0535848048186e1400348ca1d4002c3a444400700800eef001eb4806c0800e3b3410c480660800c414e840080260810d110004b4804202a1f0001808012b5002f0080a208002092c845480c006eaf4020a0805701009b188474c8ef400042082fd9d0001cc800c0800295080061100bf850046080013708003d1013ba9009c01d8e0000c080007105e21880a40c2c8000300804a57001060803401f6c800361d319c002415f29400184ca19c00ae08002e301f48880061546440006080023b00d620801e7314cc003c18b6340006082f03b0001e0802008095210003a0804cc108a800360829ad7000174801e0801a511e25e08060062e20003c048798002a,
  0x14b71c0014b315540030082ca6d000bcc802a0800821039c50816e23a8a40060643864010c08000f141397c808c0801a7b04151c803a843ff0001e08025930595ec80da08002e7029060801e1af5240036080669b00759880122d8d0400901003e400280d1b44009007d4cc003e080335b00ae38807608005030046a4804208004c732ac1880a80802a8b0342188084080399b06e34081160800fa1002714844eaa8a58009c469ec0002057650000a6080591b0002ac80ce07065800ae479fe4003c31645c00ba64c610003c08017f3001288806a58af34004e244c9800e00801d8900e9c8802a08033830005d48024080a5610010f4803a8d70c8000208000ad08000c1086985002808404ff00003c800c072a8c000208001a35910b880c408003011591e080722cd024008a08effbd00001880b41620c002d6111eac0126080041b2848988390,
  0x80045d0038ac80082977c400c00216bc00c4080055d00dd7c80303bbc740066100003b0985808002d94bdc003c080015100c7f480100817cb300009c8078020c94000606175801022865fc002a08a16750000308080080033b018190800c0bac68005808004fd0ef14880d408038ff03152081000794a00008080042d38785080289b5a40000c050a7800a808000e30800287021d09015608002a5047bbc832a55327801f808079af00463880506547b8000611c81c0004660ad4009e10c7180006025ce4001806b4bc001605c970001401c558001e080a7e3003154809c080b9a1000d0c80589363b4000608004ff3e3c88800e22e694002e8c0ac000e408020470024d882640839d6100009081b2049dfc0036080037700c860801c080010f0137b880440261a000240676e80022080019106861c80060256f8004e,
  0x80556300238c80ee7bfd80002a08000711a6c4c8026084958b000260805e08005cf00ed84802408004d50aa7b48002080014b00d868808e109fbc003e09ebc0005e0deaec0006080008b080041908fbc9004404873000b202628c00185c1324002608033cb01c030803c060fe8006a0801d350083ac800208000e50193c0801c0800371007c98800e08070ed0011ec84e02b6c54009a08003cb0f7098801a080055700364c8214019a4c004402b304006c8a20fc007004d274001203f468002a080028300594c80720800cb500df80800608001c903bd6c803008b5cc000e87203800120800b99505dfc812a450480002a08002c50ca74c802a7e1188003008016130c415880bc1fee000036080b5010037ac802a080103900d040804c0802a9d0252d881b2c5470402b80d7a64010e09afd8024c08011c5053720800a080346300072c801a081792d000d58800a,
  0x2e1e8001e08018eb002a0c80260808639012980801e042acc002a0800a9303b690804630db0c007a0801981010e70809c0800067027da8801c080046301b900801407281800e80393780002080fa2500191c80606ba71c002e080021d1239a881e807b058008a0800139055c1c863008032f9000ca4802e0865e33000078803615b3c40018080908b0038c48014aa2214000c0800dfd00521c80162832c00020080013d00dd0080940801bbf0017b8802a0357fc00380800407017a348064029694003c0800bfb038d24803c5258dc000e1477c00090031de0001809df4c1000010800a0800251026ed48012025b4801bc05e8c0005681ffec0076c894180024080024b05e6e080262d5c3c000a0800329038a0080780800d3d103050803201f03400b407b274030c9f154c02a608171bb0003208022186e040054080531500bba4814c,
  0x811539001dac80c6086e3c30000d8801a03393400180b8c6c00300818fad000104800c08031990532e4800a30dbd8001a04a38c00240805e45025754809a080042d00451880145806700156259054039608010c1000e088042086e1530000c4805a57b26000d61a8d7c003c08022730019ec8036080009d104a9080983e6e60006a08006170123cc8032072998001c080048109e0108048080098f01482080680326b0009a0801b6b00419480240801a3f00621c80380801229159ba480047cd8d4006c08005930055a4800c068c940054082f55100066c80c2080f0a300074080d803515000820800db7026cc4803608001b74c002080140470c8001c03bc40004e0c273c0018b1f48c010a080c4b7007d2080841822e801a20803aa9001a4c80ce4127780042080181319553c807008010850027e4845c8fa954009808008270036c4802208002e70f6b888030,
  0x14b88400ba08000470902b8800e080332b05a05c8036080082702d38080220800fa7032dcc80da080060d015ba880227eee5c00140fbdac0030089765500002c80ba615128000a0d881c00b6080099b06ba08839c04af9004500800e17002290800a0806b8900045c80065ac2700018abe760000c08006a10f48a8800e9801f400107cd724002c092faf100001c80040804e0b00117c802c07b25c00760823327000258803008012b907ca2880140807e050011608004080005308000b5bbdbf900020775b40004080a0b7001adc807e08003a132d8d0801808004b180dba080020802875000ab4805ea7a4200018081a2a3000090803c081980b0000a880420800fef0036fc80068926c8004e0800e1d003a44800e080026b81e230807e0841aa900028c81d84f0c2c02d208008db015460802e84deb400ae042648009e080035f00dfac804608001a500906080721aa8f4015c19889400c0,
  0x3a00b40024c4a28400040ab92af00000c800622ba50007808001010dc500802689da240036082ef330000988034052860008008b4e0002e0240e4001802b77c00c008017f504a67c818c080b2ff003ad483ce2a3c20001c0800e8f0353e880240801ae30061e080423090fc003c080025134eccc801a0800ce5023e10806c10b7b800d8080163d009d2881ae08003012dfd748080051104001e080201b05b43080b42c4f38001e08001670dc5ac80102d08c4002a080006b02f058803045abd80086a2cf14004e080143b0d2f5080ae1d6c3c004203ab10000c080041b003f38811802509803620879fa500002c804c08016f70f89f4808a130818002408008518e8210802a080c63500012c801208007550069a8800201a734000c02e3b40042080038b15ecc8816c08001b10f64e081fe9b26740020402d34004c0489cc0108,
  0x81284d0025bc800c05a1140078080045d00e6c4802008001a56e957c802e0803a1f053430800ca8a1e8004408002dd04411080821be5a4003e08021c1000950811e09fce40002099430000c09180800a808023f9002b4880160804fd90139ec8038081da0500070c80ca0818ba1000168820c09be40060408011fb000d68801805bea8000c4d89b000023ead6c0006081f627000160804210f0940010049d7c00a808000170af434802c1f747c000a080009d146880803202b6b400420802ec300e4f8804202908c0088084f2cd00003c804e08001c168b998807408000f1021880800608017bf001b94811208006fd00a4d0805608feccf00001480a808021c01c605ad080002082cea500014c80301ec76c00600801e010d24ac801008041ab05109c8044080e257001abc80e408000f1018a4c81cc33354c02b4080061f00be5481023060b000161d64cc005c,
  0x8f385000605a0b70001ab544ec000c08006a103610480b20800dab02a6c0803c080045d08006fb0046c90002080178d00317c808e3395b8000e18fe8c002e080357b020f10801808000ad0dfc80826408002814f666883c02767f8019e555b6402660802a89000bf08022080bea90086648024624414002c2fec4c00666d8c80001e0800d6906d234801008005db005b2c801208011ab1c0b0080140801273002fd88024081068d001e708012086f65b00016c800c042c64002225ee7000020806191002ecc801c08005810432e4805c080003d08002770688e50030723fec0042080b705003f88807c080413f000fc0816804b3300162d151c40236080d4f500844081a80804393001f50822201cb6c004a0800b291d232880120800a97067c3c800c594e14001e0814e870036a08030082640005a08000ad03d34c81181b53dc0026062ef0007017f61000020800f0707f27c801c,
  0x8008ef16f5d480820800ed5004e0080d208281870009b4803808004430097f48016080006b0800115020f410048019ef0000608020c3000ce480140801393000ba4801c2e3a34001408318d7000304801808020ff15850480ca095e38001403f6500040080094f05dbd080f208156a90004c4800c230fa4000a0804f3f009d208078080ca010001b086e098f9f0004609657c01fa080017f0461b0800c024298000a067d7c002a0473d000066dea2c006e0800e35006778803408000c72d2ee08018084702d0001b0806c081a4ad000288801202ea04003c3f6dbc000208000ef08001f31a2cb90012d06de400040823bd5000084801808024cb000a44802a080078d97afb8803603ad640006388290002608002b300a4cc804635839800022000005a5436c801e080bfe100048880226ca16400780e02ec00380d3874005807839c00180800aa98a113480261d6348001c,
  0x8002cf0af460800c186818007e0318c40016029220002a01afc4001408079af008d4c8010137a840054080017b06201c80600b8c4400d208017b30162a88054725a90008008001339a475080c606fea4000c080285d0027ec801c080006744c97c801a08024bb0052c081980800b650027d080a0084feaf0001b0847608003a927226c807608030b904a3b8803c082076b00018080d808016bd031a7080380e2660003a12b4e400084f7af40046267690003e080b4b50004ac80522f9850002c0803e090018588072056f740012080284903ed508064082a3df00007880020890ae100001c801c0fd2b400263b2480018c0800fd9007b2880040803ba700462081500800b8d0da640810808001df0545d0804a20bb7c001c052b0c0044080060d00546481c8080018d01208c845a08007cd003738806e08967db000034801e0801c1300080080780800419013e1080040801327001c688002,
  0x13e774000e0801bd70d67508034080a5e300aba8803c0803c4300db30800e0d756c001847c824067e079628002404e34000c00452c0000608000ef01a4ec801008037f701e7d4805a0530a0009208059bd005b7c8052704ef800304b7788003c08016f70288c08008084741d000130800a080007108000e91b2bed003608000b30e0bb080120800c9d04d454803608070ed0002a080a8ad4bd000bc0a6388007808001eb090088800a7a295c001808002f900b3048012080138b385200803808108eb002ef080d60800133b4d82480740803e77000a4c811e056dc00014080074b3106b8801e08010730043dc806ab447b8029608000e30800239061dfd02040800175145eac80ca08007f700294082421981f401560803d43029db0801e7759fc000a08013ff07b0c0800e34a23c00045e3dc4007e0801b6b00b0a080180803f67008c708090da10f00050068a50000c0851c91000058809c,
  0xb4eec000a0803bf50440e8801e08a6c6f00003c801408005fb005a64813808008e1096fc482a40800a1301ff4480020312b80016080244108658c80120800be17fb7c8801408000610283708030080164503fd10800416f998001218180c009e161b4800100804261001398802603adfc0058086a15900003c806208207d10003f8858e0afc1c000a02f23800180804d5103d1b880c815d798004c0800a970092408012130e240048080443f0026ac803e158ef0001c080511100043880140808c4700cad0801c95be78014608013f3007514810208044590006f88048080c1db0002d880040800679008eb080980800a570c89608046428a2400180befec0036080161500175880d82d6e88001a0807121005c6c800408179fb0003248008029f44004c62bb54005ac970b000ce0817d0d0009dc80b21ed5f000a2080015d08001c102cae50024080102500b7fc800e2c94b8005e,
  0x802fa500372080300800ef9411b40800808008413807708022080015b0800185011965006c04e63c0038bd571c000a08002830707d0800208021af007f6c80340a9e9c00120b478000621fbfc4003608040250506308010080095f005a90804a08006111e53148016108a500062080425300079c801c03ab9c000e52386800a0080019927145880e60c3ba550000048082029f58013e4292dc00f20800dbd007268804608000430376ec801a080b9dd0009888040080429100904880501257b80054086e5b1000020800a28767c01c808023c9000da48044d42dcc00460b05f80002071824002208022e50089a0808c079c7800104778e8008c080002b1b65908006141ff4008458207c002a19a9c8006a2b5c3c02600804f49010c1c825008010fd000dd480a80801cc90059dc802c0800d7900551c801008020690283bc80b0080121d00a2a480d68886600002,
  0x8005fb0047948062c026f00004080dd35007518801a08264e3000a64801e33fab800cc08132f1000100807e0802b69001004807808005bf006fa4803008128e100295c80546f94f4009408000a7022ca4802c080e8750001b482ce080187701a19080060802011022be4807804c4ac0024080096b007104806e02299000400800305035a3083d89370e0001a01b8bc001608004b10030c08018429210008c08203450000b88094031d10001201b60c00261af6200022025c8c00b608011ab0010f080540818c97000e18806a080058f08005db004d4d0080081ab8d0004e48006220d78001e0ecefc0036080076d11d580801c080003d08000b528fcf90002a99c5400121c26e000780800c6d4c39708036188dbc00785e2e0c004c08031db089db4815808000c71594f4815a1334b805b44aecf0007208021fb00074c801008001b708d66c8014367f7c00eea21cf80024,
  0xc3e59c002a2320900096bb331c002808000b30c279c802a08019b5046b60801248390c00020807741002638802208016cf05baac80e608001378bb388841230000035baeb4802a80d15000020802b6d00064c80600800a9f00e4d480900a61b4021680f26001ec091acb3000028803408075b5001ce0806c1c8d3800180755e8002408001d30089d0807a125474002e04a280000e08002f91034b4802809fc85b00000c80440801f4902e4b4800a08009eb001c98800c04ad600030080000d3fcf00802c08012cd006f0880723154c400fc1c1f9c001c0b3424001a17102000fa051ef400ae08005bf01083084461cc364001c0823cf900012c804e2ed370003c080238f02ef08804a080c3e3000d94806605b40801540385b0013408001331bb64880280802d71048ac8800608386110005f480360802b99045f0080260800c0703a78c80540813b6d0018ac801c,
  0x576d0800ae081d1e300011480020800779022268803a02c4e400840800e7d00137480c2258388029808028490212b8801e0800751b0418c80b60318d0003408018c1024df8806e6b823400700800f0b0101c4803601f6e000840ca4b8000208002ab01352c80c6080061703f868805e0a011c0086084111900008082b8080350900097080220807e7300917480020421a8009a433e6c002c01a564010602157000304e04b0008408009fd187d8880ea082a6d3000204807e0800c250aeb2880663d4cc4001e65d21000080649600012080a28300cc5c82fa43aa080058080042577c68880064e5c1c00ba08000e525ad7880621c696c0064050184000205511800d01a53c80002080122b0d03cc809a085f52100021080420801003011e2c802c18a76c0010b54064023c2b5db40124080148d0025a482041d3e2c0014,
  0x608380030116e180070374088000208012bf0129d4802801ac1c00301039d4007204488001769d340c00900802135000bfc80ac08024190011048012080ab190005e8801208021b5000924807204bdb0005408020c30016c8805408000f1901620803829a67000340804d33019848805008000e501605880ac08058b500057080560f542c008e08091bd000258806e777e1403e8080010f04077c801845c7140024153b64000e1523a80018374368003c081449d0000e0809c10fe98005e12b8d400020da458016c080074b23bad080c2123ddc00287833b4001e056640005c9cc9f8004008036f7009e2882062c4014011402d83c001608351e900052880542a3600000e086aa0500005c809a080020b027e10801e0801931015c3c801a452b400018080006d069cb080100800949028e3080206f94100004,
  0x198fb400b088f09c009a08003f5013fe0800e0a973c0010d149240056080e58b0028e880040b45100006063e6400380890e630000dc8082710610002a0fc0fc00020804807003a788004a65e7000540808687004068802006aac800120800599002894803a160170000c08073ab0155e8804808080ab0002b8812010c06802540808fb7009500820e02fc04008c19f84400e40801a7d09d00c807e083f167000128821c080472903c290803408003b9321108802a0806ee300372c802408008417a9c1c812c093e54100000c808637f238001c080003b0800043054151000c060b28002004488800460ec13c0060080a061000ec480120809215000318805609a43c005a08082330007e8802e02a1d4000e222bf00064080017f0230e880aa08001cd08001d3019db5025899cca400280800d8103c9cc804e08710170000d88024069030040a0c1751d0000048012,
  0x2e18b0020a081265300443482700802bbd08ced480e604fe500028bb5720000e08047510296d4812610b938002e031c440050111d9c00040809d5b00069c835a03ed000026267f1c002e08001cf00c4f8804a4b073c000c30b114004e08000c708003e504fa31000a1797fc00021f1788001e080036d008854800c080d5fb00061c80a60fa8d8002c0857f2500010081187b09f0005c080e61b000608803c080017f02236080400807957004e60804a31aee4006049079c01000800a21002f4c80fe0801471133250834808005150aedc08264041488001c080251300444080060801d71000804804e08f0580030083a51d00016880180802e070947588036b8b51c0038066034001003177c002a86af1800c8148b080088019908002a0802fcf01f0a4800208002f9024ec0801008d3dd1000060807808008272161b08018081c09f0001808006,
  0x800f2500135c8006080028102fb98801408008cb085480801208a09370000a480360812f9b0005b080a0024750001a2fbb34001e0680c0020212c48c0050027b0c013c32e0bc03a20800137080018503d9210038036910004610ee1c0006080121f3ef32880500800f5b00129880480800335013d48803a03b40c00e0240034014808019ab002c9480f0080079f0050c48008080552701174c801c08095390001ec805401ade4000815f20c009608231470006b880f433b37001d009a45000100802a5501b2d0809e21626c002a47bca000a808085a50009d0808808175d5000240821e080467f0413848108081242d00112c805e080668b002208808c020020000a083ea0500009c808c6a4914002a08000e3080035b025121405228355400140845c3500014c801c0d391400261a321000de028b04003408047dd000ccc80060800083071760803808639e90000b08040,
  0x800ce3008f8880440800293a11260808a080ffd90013ac816e0804e4f0008508286080022d1738ec801e0809103010ab8805c080058f092b10803a030e940068080011b02c39c834e08075a7000d70802a07568c0084019984002810b8ac0018076bb4000e0807a05000628801602043c004408008710d517c80160800c07232de8804408da3000be080cfb500108c800202de30003608007570708448034080013701af7c80180800c73003ccc804e081594d0001b08014080011b06f128803a09e73c005c72bc3c007608000e305e0b08084067b78021e0225d403c6080004358c3c080ee0800053080033711e105000c0800e5917442c802a05644800b60803c710132dc801008000bf08000df06c625006e09f3d00012080438d0548d48004458bec004204dca000c808017770776308034080017f0173b88012340494002a1ca0700018580ec0006c177978002a08012fd020a3c80f0,
  0xd7d090003c0d1838005609619c002a0802fe70230c880de080003b0d241c805a120f2800821210a40096027ac800560b6dc4000c19ae4c0012080e329001c908052080035901f824804408e1c3700007480180357c4005a542c80000622456400b8095ee4f00000c800c08195130003e4802c080c81d007ffc800c080163d0034e48034080100f044b2c803211027000580951000096080e879000b7c800c0801f4b008f94801a357f5800240834ce100044082f4b276180126ace8e4004e08124090034908046080084100b274808a14ea100002022a84001c080293f003e1c803c0dcf1400f2080210d001be8825e4ec854012c0800359388dfc8046119268006016af28002c080422f02d580802808071fb000e70803c080e7170001c88006080004f080042704d3f5000608058a9007da08018a7db70003603180c00660822db30003488048,
  0x8006851518288022612414003008010030098ac8002020810005a180134002803459c006208014e70012b880160800c9d07da9c801e08002ef0239408014068278004e0bc42b9000004804e788de0004008000d322a5e0804a05124400281d5d7c00600803d33001a94803c0588fc031e4825c801fa360724025e080b8930025788006b2f96c002808028c1007b0c800e0800a21133d60805a7313bc00761a3dc0003008003fb0c5ee0806e08c8ac0184b3dbc400b0d5bdf40030080e1ef00025c80280885e9500008480127e0f1800200806a3700024880460801bd70096e48038704d5c00060802063001700801e0803871003254804c0801ca30255e4804e2abcd001aa027abc0014080028d077794806a08000b3a36740808c4abd48007c06f690052294953c000e08002ef08005d500b751003c080051b080052900a3b9004e087dffb0001048016,
  0xa7fa000a20807b19002d6c800e080236b077200801004e36000322a6cd40022a5e658000eb33cfc006a080029308003a90268390018080676f000a0881040801fe11365d0813e889474025627bb980042029c7c00baaf52d00014084d56f0001b880340800fa71c1be080ec08026b3007228813808000c50246f880ea08016f700e41c800a4b71100104086d6c10000388010080007107a418814a08003fd21a8548008080036d0b7f7c80b4055094004004b0fc003c080006b08001fd0b86d500ce0800b03004b588082080006708001af026c7d004a22a17000341c30c800140800209044ec080a8030ef0018c082b8f10003088340694c68003c36a92000180804541004710802c080033d008ee8801008037f300fa98802636f41c00d20802ba90007b8820a080048ba5388c81a8975c2400c0342d440036cbf2f800323174ac001e0809c8003c0930b670000208024,
  0x8000b308002390753d9002008001df03ce38801607bd14006008053e900147c80380801e0b0130f4803a08009fd06a8a8807813bf480074080064dd46f60814a080443b010bc480ca080647500c288832008932350000c8821a0721bc00324a392000060806b5f00043c8076080074508008bd0021d90066d7b584000808036e90009f4807047f49c01140802507000a14814c0d91e40024080037300c8ec8036132d58006408000df2cb8f08002122dc4000401b714005418a5e4003004f7f4002a01c60800d208016931c92548030080997d0012848032285be0013679c5840080d3c184008809aee4000e0800bfb03585880100802c1704b2e8802642d60c00a20809c2f0001d8824a0800d3f7f6e6c819a08009e301eb9084261effc400100abbc40066066648000e08269330000a4803038a45400420812dcf00059880160888d5700012c8030080022d00b8a48036,
  0x80df2b0001bc801e022680002001edc0003a043cbc001ea45050005a090d14005c0361b400280800be101b0e4800c0813e6500096c80505fc344006608048a101be3080960803b4504d87c82f803f15c001802bf44003208326050000e080c008013d909b6e080120803d1f015134803c08daecd00002c80100821c0b0005048030080134504b9fc8006075a98005a190a34002a0800577037b90807808008274a790080bc08093ef0001e88118080fe95000d0880845cd87000c2080175d2c014c811808fe1dd0000548126033c30000e52dfcc006c08013430023b4802a17a608019c029a3001c808000df0fdd40800801c5500054081196f0046d8800c08018ad09bfb0809a36722400b684f49000be08001f303ee2c8048080279509a92c825a080060d0445d0804001f650005c0800ce30cd02880c0086e21f0000888042080847700030480280ff2ac001e,
  0x800059080006570cd59000802c108005407a8700006190b4401b00832d1300017c80a801d33c0018080028304ab24800a1f3d7000200bf6f000a80800047033bc0801208762e3000064800a080497300c82880b403dc200068080055d074330805a080a29b00052c83660f79d002ac0802afb000e7880400806ff1003eb880560800da3189c9480043ff36c000632d16800240362700008080bb4f0021a080104ae74000420800d4f31c44c80600c2844002a03157801020800d851e639c803c080010d09af74803c08002dd08008210053ad00367bde180030b6179800500808495000b98815c08ce551000050809a080ace10048fc80240800be93fdaf48018cdc5540032085d00000a080343700b24480380804739000c1c8106080179b00d590800208029c300f664808a64425801682ce9280340080d44b00046880600413e800b408000431c3fe0800c08011390017b88006,
  0x80085f1e92d4807208096e5000440800c08118bb000238800a080043f008c1c801434334c00220800b990077288098093f58003c08047b100c080805acc739c007008030bf0009e4808a0800053080007f047ce9009608426190001a48188080557901bd7c802a080010100e968803a126c3c005008006830132ac802408236ad0004dc815409bdb40024084f44100018c827e0801d87001600824673edfc00ee0804f85002ef88014d23c7001780d2180003c0394c8001aa9fedc002408c8f590000148034096cfeb00000c8038196eec00040806d93009b1c80bc0c0ecc002a08001cf011660805aaf77d400c472861c00d408013bb041794800a08005ab056388801e080eabb0004748048024c2400420f628800541ebbb0003801c2800060080089b00284080300818200280081558900216080b40800239c8cb688264080be930007b080e438c0b8001eb479140012,
  0x50bfb0007812ae60001437812800180801fff0015c880280c4f3800260e0efc005208004191625e880480803acd035718805a01c014010802a3fc02b8080eb3f001ddc80380836bc001213bc700034084f2df000348800e08009230544b4814e0f21f000baa6848c02065e48300118080085fbdc5a0820408139bd00130880380802849002b1880069a08bc001c0806e1500b40c800e0800e7d004dc880060dbf4400060804c61003830802808066f501ce60808c67c058007c080083f08ea70809808018df030ca0803c28e3f800b20c4e9c002a080137b008bb08084080009d080010174da0940a2081297f0001d48008895dfc00669bee580270616fa8012c0abc1002221da0dc00723c3d780046080219500840c80480801ba70670d4806c0d0c440072080106900231080d84f686000d8080075708008f5001e91002c080018508003a100b309005a,
  0x80c9bf000728801e0800883029cbc8078080fe5f00253c813e0805e2100308080b208138eb000dd4803608381bb0005d080b0082b3370009108030080eee1000110801008229970001b0800808011ab23a1c0804624225c00240808cdd000f6c80ce138890002e0f1af4001e18000471886e8812601cf8c002c14d78400240b83a5f00000488521e0f68001e08004cf00fbb48036080001f443c80807c08038d50102a8804e0801f51006fcc803c080089f0521ac8002080004908001990bec91002e080307d00273c8018162fe4007808086c50005c4808c3147c4000c01aa640006069b68005408051790134f080100fcd5000320801b4f003fac80040808d0d003dec801e08002f50076f88054080283d01e120803c0800097020ad8c02a16739400de080028707ec788012086bc6900003c80960803df30044e880300801d23001b1880205a0028026208000e9daaffc80c20800a61799220836678b4940018080033b096464800a,
  0x1bd34c006a84dad0052208067bd0003548110087334005a0800071080016101fa19001e08010e700f67c800428c2540012085877b0000308014080472300035880480204e8010e47d9c400a86eb154007608250000482b839000200800b6f124370800a0814be100057c8014103634005a0295c0002e08001bb080033d00ea9d006633c3d80032080760f00775c80ee084eb8020008024b5039c58801213a894040608006ad0036d8800c08001c968c07080661035540014087d5400360a3e74b0000108040081f6cd00105080d40800d8b0060c8800408001a300ea00804a9b491c003008005d1031e34803c080e6bd000104800a2000005861780806e32495c019c02310c00aa08005fb00b668803069cf080040080279d01b10880cc0b3be000b608b91a300001480182ca34c009a08003590094b08174080011b14b248801806658800440801b730379308084,
  0x5ddc800140801f010ffe50802e081018900135c80140813d0500029c813c357f9c00420800f67000ff0804808029d7004080808a080f2410017ac804a08003d1038188805810432800620804087003b24807208015d7001e80804611f964006c080019101454483ea0805213005c28802c1b61d00010080000d08000f18f4db100360801a21163a1c802021cc440028064974000c030d5c023608008e907d830831c2148a800c80800fe900620880240350c0007608009a3112b8480680926b4700002c80120240e0001608250b10002ac802483f79c001a0800529007c2880182407b8002210362c002608002e731ad08800a08017f305d174803002c76c004a4e1930002a07197400060805707004790801c0800745002ce8800e080224f00a8ec801008389270002f48048080099b6bed4c812050b35c003806445c00420801139009bc88016cbfa24013e08054e90004b08026,
  0x812ce500354c80200800d690a783c808e0801445172ae88026080010f2b870c812a20d468010a79c1b4001e080edbb0032a880600804e9b0016a8832e0bdcb400180816f2d002afc80480802fd10a8ffc800c080030567bec4801e571ed8002001ed1800127a5604001608008bd0075d881940800ad91a9bd0800a08003130800427008c7d00b40805c77000e7c803c031dac011a080f06b0001688032191c0c002a08000ef02c8f080760800bc300515480ea080049d2ccd90801e1453140080080016f03a7cc802408023f90f24ec80a25a8458004e3d712c001e08007271f67f0807e080d711000214801e0805a13000808800408081af000b70803c0801e4f000858809202e1ec00e408012af03191c84c008004b10126e4805608001d31161e0809a0800b93005274803808002dd080045500fbd5001208038c90054f8801e080011b0e0ddc802a03faa8002e0802345012da480a807e564004a0211b800240814dcd0021408004,
  0x83e3b3000348800c0433800008080085d5690f0806c0d05380016080029366f684802001b5d4019c1973c400540806aa300096c826608013f929a98080167fa8bc0068080023b120a54803408000adb879648018080264b007ee48054140904002c20c00c004e8540300078080003507436080760800869024d5c83d811a09c00240800e59003ec4806008005270e10fc8074080181d007c9c803c4e742400e858dae400140800b6f0c8804800608000df163d388078a6f5280006080ef7100122c805408009fd007dfc80726ef6b0002a6e1094000611143000c0080696b0011b0801c0841aad0001688162080201b019c5c808c8825740018c2c41c00463a8d20006608867cd00012c80f80d354c011e0f93d8000e08784570000d481243ee0a4032408113e3001bcc802611fcf000280807ef1008820800208020e7125dbc8030684554004c,
  0x80014b08005d100e9350002427330002802a960000c080028d09a458808c0800f5905c69080044cca58003808008e1001b98800a086c9dd000024803208061cd0028c0805a0801f8505e72480b2080120d003348826a08005a706d344803c08005651247c4800e652540001008007cd2927a080300802cb3066240803c0800425080077900376900361bc624005015879400d259f9a8006a080085134a48480fe08022b700194883fa4840a400a40800347014144800608001f72c380080a002db400032073fdc00227dc958002c084155b000040802202507400140800067025ebc80120800305056d10810208537a700020c803c03e3240004080028d0b7474802a108978004208022bd002814806204cd50000a080d3b1007254800e01db6000841e29980012080268f0ff874801008007d300339c8302080a0d90002f080480803b2102ad00809a08007eb0054e48170080146f086dc4809c080b2ff00013c808e,
  0x3993c0032080075107a998800a08011c51b0a74802a029040004a362d5c0036b9c140004603c81c002a080000d4569608096080028701ec6c80320801d41000cd0802808008152bb6008030080035b0260a0804a080147519a73480b40800a7f004c0c81f208025b1035d4081b608745c300004c81d80800e9500461480a405c83400040800a13003fe48096080058f002b08806008026ef000f18802c080011b01dcb0800a0dc05c0072cabcd80002082a0110002cc8024089516b0000dc800a06da8800c206c0bc0042082542f000f50800a0c8ba4004eba2d00002c0802807002ea880941d538000260804d6b000ca4818c05f06c00a602fdf0012008000f1077df0801808002870784e0802a081f787000d2c8044330574004c20ef44006802d0ec0172080d26100037883e4076cb0005032c75000240675c800420801241158204801208001b101dae08016,
  0x14831800721330ac00f008001e711cd1480405cbbb4000c9e99f400860808587000ac080640c5988000e0629a4000a0d705800a2080139f00549c8002344080002811fc7000ba02b404002a080063d024b588030080947b001b48800c372b700044081bd6f0001e8805210d2a4003c08003710f1194824e0809ac3005f50815601d91401d2080265306ee2080c80801c3d1b719080600802231004f70804006ad70000c080050301a9288080171d18006408002830abb1080ae080040f003b3480b6081279f000388806a1d5bb4008a080029500660080360850d5b0000e4804e082202500043880c2080063d11bff4801e08080e10081588036080f3d100013c803c080078d28235c80220818a3f0004508060af6c50005c0800b6f002968826208021491191e481623d3cb001be025f9400480c4c089000004807828ac14008e082cb6f00067880301311780006,
  0x5469c0006080ff71000948802008b8a6b000028802208001193002f480541628340006080021d080052f013d11000e855d340010134d84007e08000ad0800397068719006c081e29f0003008002059b64000a215688001e08005931e4344802c08036f700070c80ae0808663003028806a0577d4001a02bd900058080f74f00024080180800907010e30821e08013ed00149c8382080042d04fd1081aab0a65400ae080266f0832e0809e0801ca50044fc8004d1877c010208c688f000048805a078b3400140d929400120815a55000578801c02f1600002082461d0000dc800a041118002a081746b0000cc80140af06c000abd33d8002a234ce4001208148af00018080260b0f2c000c5a209c0078080029305599480120800e8709ff38800a0a701c009808016a90ed9ec802a08007cd03839081fe30ffa4042c080023b01dda480060800b990037108024daf6780150,
  0x443580066080187d0049bc802c08030590502b4800a175d70003208007e105ceac819608001510be9808024080277f01060880026927bc002808110410045548008d174dc009021acc40042080009d08004ff01fbd1007828384002b69f9b1c015c05688c000852d53c0016080f9770002a080481a3370008a2f589c00e408095e3001914800208001010206b08084687bc80030117bf8003a080042722ceb4803e023018000c465700014806f990008a083284b0004ec81ee78628000d80804229021430803ac0ae84002473838400682de234002408069010002a480180800eb90067c4802e0805f2700c1508060078e100044080092b0021b8801e0ab214052c080034701308c809c4cf3a4003820d284000a0867ee50000488014c9b270000a5dd7c400865d82d0027c080f38b0034788162080078b1085448040,
  0x80cfef000404808e93bd30000e1b730c001094896c003008002b302046c800c09aeb1f00000c8006081de150000f0801813ffe0004e0808617001d34801406abdc001c08001250199ec805a080041b0bb35080a2080dda1000c3c8006080006b033c608090565080018202401c00160850dd10002d080020e6704002e0a3d7000180800e27287dc0809208005d501af9c802e0800e87001140807208001670b325c801a019a480088080003b0800151052e19001e0800cfb00f7bc80301ffbfc0042046d28003c08006fd00858080c80804d950224f0819808007511b6bc08156149f8402b808008f901f694833608013271e7bb880165df27c001a0800293014848803a0809deb00773480185a0dbc008a0801237006720802a081d34b000aec80bc1858e4002208096fb006930801e1ccb0c004e0657a8000605e80c002a0802e570008e8802aa62984001208009fd36bbe0800c,
  0x5a918c00ae14dd98001a88eb2c00120800043047c00808201e5c40054608a6c006c080b05100227482160807d53005250800e020e2400ba08121b10005c08078080e6cb0049f0800408002ab0e9da8801e080076d002dcc827008002a50278f481680800fad00c78c81e608000e341ce5080a20800101080018d04c98d00141386ac00540cb1501000004808a0802dd300729880060800869079a3c80100807d77000504800e5292a00054283fb8001203af0c005e0800b93027c488032081f675001444802415c41c001e0804a8700b090800c1de258008294560c0032203110002a08006cd8bf42c80120802b1300fcb8801e08382eb00022c808a0805b01004f8880401cada8008c080abd30060108042080d99f0003ac82e2087a6f5000158805e0802065001c14803008009ad2ae7848054080015d0336fc808c085a48100010c80240eb51401e00801a4d004e5c83de08004c1043b988012080606b004e2c80cc,
  0x1f758c047a080006b02ba108006340be400260bbbf80030080152b0048f8801e08032cf03dfcc801608118db000bd0801a08054df0022cc800c01d9fc00a208061c90004c0800c080a745003c688012776864002a0801543002e1080c407c0380044336820011205d5040008080235906ad9c80120806295005cd8800a08000c101fe54803c0812733003954805c05ad3400960800373021b38801890de5801e436cba000b42772d80002080a349000424801606ab18000c01cb90000e08001cf00922480420203b0033082dc50002a0801b251bc5cc800a0b0e08000602a8c402dc080038f004d9480980806ac9010a8c81b0080161900cb6c8004080068314ec14801e063990009613bd74000e080016f0ac2b88006080185507976c802808265b500008480721cae98007e51abfc0036080037314d240804e08036e3002364805c085ca430000a4801c,
  0x8283df000104803c08022b704f7a4809a2fbf380026020564005a0800c9500dbe8801c0829b00090024750000e060a9c0060080549d00293c804608016090f0108801a09380ef0000148022025a1000500801da7002450802e393e4c004e0e2188008c0801163012740809c833318026821bf88032003c848014258ccec00440800089077efc80043e8b9c002440167c0014026c8c029e0823d370004388012080f115005e5c800e19f298005a1af09c003c1b11bc00a601ce00001e0847e4f00006c8056cc8668000a08000ef4932e4806208171df0001c0800a0fa92c005c0822b9700027481984892740024105274001e0800e4b47ee40803435bc68000c0800ec312474080c00800d4f3dc74080260c62bdd00000480523834f0004240626c015e080a2910001908112080003d05bd6481e6080019104272080de,
  0x1da5480076028cd4003008057ef001e3c802008006f70f6cc48028080005918ec0480bc080022300ffdc80407f2f54026a21f4b001a63806140060080f01700652c803a0abff00018080038f0334e0803c080f3af000b888002055e04001e080e449005f68804e0801387002194800608044590212c0807c08001a301d65880d8a9465802c60801349002164800608001c9096e80801e04ae6c00760ab76800243d5ff0000605556c004235fe80001e04617c00b6080f30b00014880529636cc001a080004f07ee00803a0c0c6c001a04cd98003c08000d301d5a08006425cfc00660eab4800280804dcf0191888092080c0d900106c814a064c00053e6ccbf4017008b25c700001c80460811317000738802a08051a101dd6c8030080b98d000aec80c2cb81e0005a0890d1f00002c80100451d4004a08653170001a880100802bcd0009788002,
  0x803ea1003a5880062e1d8c005a0805f3b002d2880280800f2501240880903d5be8012001ae3800b408a0900008080017b08004a3014f0100a2625b1400100865a9d00024c804a0ea4a8020418000130c0500807002ce20008c080080f26fdb8809a04deec00800c11cc00300721dc00040803db50014ac807e08000c5023af082240800581002ba8829a0815091000f7c802e080083362b4e8806c12d5c0000208055ed0003348016080029308004b100ff91008a10f5cc006e08009a305e6a0800a08011c500909c801208779d70001988098081199b0021e88064080e7df000c308036ac8d2c000e6ea77800360d6d7403660800e870920b0802815366000f008135fd000a8080060801253011484800608001911190e8800e0b77c89000004802806da0400180791dc009e38ae5002760800fa100231480c008051cb00757c80a60803ab702f568804208021950ee134801e0800a81002e388050,
  0x2666a00080093fd7d000020801e5fb3cc002808005d10d055481920800283045c90801e080136900155480180818587000a4480560801ce1009308821414559001ce080089f001adc801a07cba000300801d990072808040080153700b700802609f65e500001480d0081d00f000aa481e6080023b1e2e0880f00805b1f0006d8800e0801bd101a2dc8036161c60001c08034af0044e880440800a81454be0805a271e640084080010f1b7d4480041b31d4000e0802c23003640800c0802ce900f89880127a6c2c00900c5ea2b000004803c086d58500009480340806a930046bc83923051a000184b8db0013c080045d1e5fe88002100005328292c801e01989800280800e096845e880784c2318000808193f10010488046059afc002a0800ce300b83881920823837000594801a080061f012eb080060800fbb09e02c806a080008903f7508008080122b20938080b40800fa3019cd8831008031d50099d8816e6c6234001a,
  0x6af9800380b5fce30000088012080013d080041901298d0012125f20009a08001510800259018ffd000e0800cfb04f0d0806008079a3013990806008011ab251570814a082d73300010480480800b030086e480a60800f67410160804808b29000120801bef09b904803c080141b002cf4801a0840985000400801c027af8002a66f2f400600800c31001914800e189e18061240545400240800407081f64802223c86800480806f4d0034f8801e080013334155c800c0ef1e400020e4d0000b20800251096da48006028890001e082295100009c805408004c107d55c800605a0600006080006d02e1dc80622ea6b0009408002ef00a578802a0803c170032c48002080059388561080241b9c98000408009ef45180080300807877000360806c039be80012080134f0c66e4802c08c54c004e9f23b0002a12ff1c002a06aaa8009c08001cf253690808208016e119d6c4801e100d100078,
  0x8004450055308006080332f0191cc8090069b8c00120340a0003c0822d0f0008188012080067f33a324800a080003b08006f703ec11014008056710020308052080033d098fac8014022cc400fc0805fd5003734804208045ad00f488800c1163f0000a321ef400140876afb000044806408003fb01b9fc8006030000000c0802add002b9880aa0801517004024818609300804502042c8002e026fac000c3306b4007a0826ecd0003808108724270006009d6d0000408000590f8988807e08041150023c48042aa9808003c3651f0000c22bc780024041d30005c165b98002a0801549060f448046080109d008148801212d2fc01bc1611fc003807b034002a080d65d00042880062136dc00ea0800cc748cb4880281da048000c4b5c100024110b9800c00f4578051208034c900044c805208006dfb521808038d20c5000dc,
  0x25010400320800c730060888024083a4890001c080900808e7500c82080b808955000b608027af00838c801208151db0035e081000800683049560807e28000073d44e480c60840bf700004880de08003f527639c80e6080025101ee9082ac0812943000928801e08087bb002c3c8066080004708008e904349100722e081c0028080016100e51480ae080006107ce60800c0824e1100034880d4927b20001008003df1d5440800601d3c4004e0804ce10042d880146b6b9000343b4468001a58c7bc00ea080383304360081b407ab98005c1af7e0001e075584001015954c0042080067f029d00800608003a10dc7948012080ea8900225086562bc67c000a0805123007cb0800e03c14c001008be6cd00003c800812152c00104510bc005a0800a6f00687080080802a890bb2e0801608003c758b78c804208199a50002d0843208006fd002fdc800e08002e302c1d08010080030500ce108026080102b00b5dc802a,
  0xe5ab8001203995400f20869600064135978008a08000950abc0c845608390c500016880cc035f400014477fc80040080076d024ee88258376d2800ea20bbcc00620800e8f002170800c080ad05000388800657e65c009c3d90cc0078582eb4000640346800408969e8001a17893c00180803c6b01b7cc801c032cc4000cab210c0032086e9f3000020802457cda800a008001bb0089588062080247f001b648018080139f0018bc8042080402b0043a0803c0809faf0004a880420231d4003a31f3b0000208affcf0000348058080855100ef9484263b5b9000680808f7100b62080480800d55005d70800408008e1001a888008080f475005f3880423cf2a4002e08229cd0004c880421ab0bc00320dbb50000c082f029000568801e0eb7a4002a08000c70d6be880540827b750009a08066083819500017c8048c67dbc004c,
  0x8001af039d38802c3c9c70000408a5437000048804208014e7155094800619e438005a080082737890c82300803ee1001f0c82b012dac40002080244303bf0080229c1fd4000c0803d9101d0c4807a83e5d0000a0804e37000d8c8030080042d00486c800e02c6e0007c089a5170000a8801808eae800060800599628d04800e093be6b0000108034400ff800623703dc008408299030000d4800a08002cf1c02d8801a350f84005a041aa0006408035770008e8802677a2840510c74ef4010e08000a3215b9082e2183604007e401c50004808008f9006400802208063b30002dc801a0801c3d02f008801c08057e501bb108018080275f003120800c08001670aa6888006080089f018984806613293000501b8e9000580b2b60002061b460002e080078b02c5bc800c0801b2503546c804808008ef0234b4803885ae0400040802659001df48006080223902f2688018,
  0x863a0d000140801619308c003c0d0b0c003c08005d500b66480240800b23a3944c80380867f37000134806c08005fb1c3564807e09c69910000088018085755f000178803c05e6100034081895b0002e8809008001d304cb488066207f9c001e080303b0005a0800e0804fdb0002ec801c08002ab021b6480440362cc001e108a88006604b36400585c8b5400b60919183000020849c08002a102c6b8800c0895b450000308030080103d1742708044080188f025a0880a2238ec4006608118ed001768803a100001fda09dc80262a3a7801024ff75c024608035ef078cf880360802add079bd4805a0804729001198801c081f9fd0012308020024470002208059e300045c803e08282e50009b0802282aebc000616ab20001e0800685882d2c8096add10800540839d5b000150803008038530025b0801a080931f000314803455aa3c00ae022f6800b008002ef016a08842c0803fd3003500804c,
  0x2f8dd00072087b83f0000fc805a5963580020080046901b4b8802a01ad8c00100800c250051fc806e08022310007e880a075b8c8013285e0fc00062522b8004e04628400500a519400220801bc504ab98802016248801aa08003377d704480ae0e51080424d629c000fe0d5a2400de1ac45800300f51c8005e41ef8c002408013df01aeec802a28d7f00062117974002e086c883000150805608001617b5444801c01f16400e008057c50035548042192fc80070083d15700007880320876b250000dc80280803f0b0222cc800c0cd1340096084407b000390803008000653f831080180335a000f808f3799000010801c080160f06c9a8802c63c760000401b13800200808ba3000b68805a080010d08001b70bb09500ca01fa7000560807fc300088c80400f0c84050c0ee6fc0334082043700033c800e78c1280084,
  0x19052c0004086b0e300011480f208013df022120818c3ee658011a3a9964004c080018d00d86c80540801231002f4c80060802291000b888036c8384400482bd724006e022ed000e415735804ae05328c00680800e1d00a9fc804220e0b80028080649301cea880540e60400038089f30000a08001b703b0c4800813edc400287829dc0060080470f030bf480120fcd980044080006b080390805e08140db0001bc805608139eb000118802803a8180048080015105df7880840c58e000cc08009fd0029588038080038f008378815a0809023000b048002642fe00006080159115327481320da470013005a9f005d208016d90018448036080092502a9808024a8ebd8001e732c94006412d32c000c05094c000e080008b0800095bf51010010695be0000c0ab648002031f9a800640800241080033702fac1001408058c10002988064,
  0x12e130027203656c0018080ba5f00a45c800a0813171003738804215f96c001814f1fc000208012b9007d90801016fcb0003260d6dc00be08004ff76d8b08026bd30ac007ea735a801b4080002507f9e080da87e80c022209faa80010080b38007208048a1001b3c802c037edc00dc080f043001fbc8002100001f08000ad1549110064086fe9f0001688012080024106e5d4807e32a288000e0c0ce6b0000048090080017b00f1248172b554f802420b97440018082d455000b148028080055d06cf54803c10095c001a08000430800083064ac90046080319f01ebf4800e463ff000c46b4e2800501fe1b8003a080017b039c5480540fd16400a80800043160d64824804d62c004c0734c4007a8421400052080413f05385c80e008059b100e98c808808022b700d7048036344a60001a08200e7000454800408000b306b43c8020080008901bcec806c,
  0x853797000060803e080114502f51c80fa080075700a05080b61ad32c01a208004cd015540807202c364002c583724001eb60728000a477f3c000c080357d000ec48014245dc40070080071f00c00c802a0800c25003e4080440816f8001c08000c501518080260800337151e14804c039eac010803d5b402ae1a60900208110e20008c0800d550052b880760817e3300015c80f2082c180096080a52b00091c80100800115013fec800c1063740066021798003201c3b4004208001997990a080405f98e0001e086d9c002c1fd88400289096b400180801369010ddc80120800821013c688032082dd7300006480120851a5b0000e0803cad2b080160080562f000528801808000c70afcc8811c2abe40003c08008bf01847880f40a70a0001e080128f00aa1c827e080036d08005c9006ba9007208b8ac00060803e77001888801c03eb800108,
  0xeaf0c0006047bf8000ea26ab400042c9ea40002d7b7c0001c05785800240800c950da1c0801a080026500ad0c8046080175d0bbf8080a408014b7097d688018080790100b0488064044040009808012d1007df0808237736400c29576c8005e6f159c04344a435c01900801df9005094801456fc4400220510d800140800fbb01ebf082b60837ce50003e48014080193300e42c80301e6cd4000a08006d90085988048080388f0011b8806e080903b000d1c803c0535c4006a4a9c70007208074fb00090c803808023ad02149c80280882240054239d3c00022aaae0007cbee048004a080142101276c811e0816a6b000cd88090081d4cb00022880380bf6680010439f98000e2b53bc01f6080070906252081109d0600009602e87c00c6080028310a88881da97f444002e080ba4100025880180800dbd0817f88054,
  0xac60b8005a080215f002ad4803608645cb0001488028416448001a08265f900046c800c69c1ac003c08d0a2900008c8486021f68013c065c10007e0ddbbc005c08013f900c22c808a7d18d800160806d7f000edc801e0800b2d0bbf20803012ed00002a0427440032c070b8000c081141f0009d0804e427964001009b63400660802cef0a8b88801e08007db046884816a0815ac30000e880100809301002448801405abb0007c6fa3c8005c1762a001a2279204001e209ee000080802027154a5080460ecb4400120803c1f02bfe0808c08002dd05c1f8807e080044f00478480040811291001ee48006997bd8003245dbdc007c080074511af0c8110026444013801cc24012c08000e90cf67481b00804243008d5c803a0689a002060809dc3001edc822008121c002662bbe8001c0800cf7031a1080aa08001fdd553cc8004,
  0x3e216c000a03f28800861fe784001619cfe000360c4794004a02b5e0003c03f2f800160805cdd004ddc80b40ffe7c00180f687c002003021400ae05b148007c0d8510000e0e16dc00b2080006d036c908032073d840096080005999a340803a080009d080021d15549d003608000c71102e0800674db1c000c28ff8c002cad1c14007e0801fbb00377880048dcae0002c03960800220802f51031f2c8008080065b007184811228bcf0005a730d94055e0f792000fccf5f58003e026fa4000646ff600024ae5cf8001808024cd0057c8801605c094004a0819b7d0006c8804207a1d400403398f4027c0801faf00cb34802a080051701b7f8806c08001cd08002830201c1000e0800a132561cc80060804e4f001d38805a01f16c000c109f940024021d34000a0203100014,
  0x980c800a88e7ff8001608000c708001c906a2b500123ca098000c1df61000780800233027180809670d81400440958ebd00002c8016092b20001a7e5edc000a080934301060880301ecf180054080373f0005d0800608b0aa700006c800221c8c00058020190000e0800511002c5c80f6080908b000e48802801b408003265f024004c0800137080045501ae45002689405002a4080ae9d00277882c00fed28024a080275f016af481bc08003fdc21d8c801e080f67f00462080b0080037700e180801008018f5000a2080140298e80060080092f4a31e880040801069009d5080240800e71078ca880800843cf70000888016055bcc005002d67c000a08122ad00070880020bb9c2700000480760802029001158805001ffb801386f51e800a203cb8c001e080862f005368811e080005307b714826c35348c003c15b33c040608001a508004c101ec31003c681e880026,
  0x80003508000d356cb5100b6080f3c100094c808208006530096008048cd46d0002608000d3080021d02770500940803be1001b9c818c02dffc00620803f910010a0801208023d5000794805a08053ef00d5e8801293664400340e86d4001e8a3180002c0803a8700f99880b8ac51f8000e08051df00073480286dfeb4007a6329a805b0082364d00043880900f8ec800600ecec8006202c96c000408895c900002480120800de700f3488014a84300001c0802a5f017a18802a08002b30d36bc804a080947b000860804e080629f00843480100801855000aec802c08136ab000364802802a36c009204d7080052080098f01a4b48050080077900222481fc34c1940018086f6650000e48008030ebc0012046b88003c0cb8c0001808002f9067490806a6423fc007a08018eb07d7088022080277300291c8102080007f18210080d808009d91a9bb081a0080336b02155081da0aec5c029a,
  0x8039b300080483c2adb6300040,
]

theorem S0 : RSFrame.seg 52065205000000 52065205998142 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400114510100054540555410155454414115504105514441055514404554405114505055015545101544105545514114155514154505455454514515544545514555551555545555155555505554544545555541155555515555115555554151555555554554555555515555514155555545555515545555515515554554555515555550555115515555554555555515555515555555555115555555545515555555555555555555155555555515555555545555555555555555555555555545555555555555555555555555555555555555555555554555555545555555555555555555555155555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065204991808 0x0 D0 7647 = true := by decide +kernel

theorem F : RSFrame.finOK 52065205000000 52065206000000 52065205998142 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400114510100054540555410155454414115504105514441055514404554405114505055015545101544105545514114155514154505455454514515544545514555551555545555155555505554544545555541155555515555115555554151555555554554555555515555514155555545555515545555515515554554555515555550555115515555554555555515555515555555555115555555545515555555555555555555155555555515555555545555555555555555555555555545555555555555555555555555555555555555555555554555555545555555555555555555555155555555555555555555555555555555555515555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065205 * 1000000 ≤ n → n < 52065206 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065205000000 52065204991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065205 <= b) (hhi : b < 52065206) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065205 52065206 RSData.cov b hb hlo hhi
