-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065442
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:08:14.084078+00:00
-- url     : https://prove2.me/submissions/fbba0d1d-4bfd-4fb0-86c7-c48b02e2a3f9

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065442. Every even n in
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
  0xf1f90001611958c002a08001fd0729908012080900d009fb480020ffbf8002808017c90a0128803607e3e4002403435c00420803ec5011d0080980aeef0058e0bae81500000483001e1e5c002e0800c8300de78801ed8209400240324b4000608083e9000438801807f9c800240831cab0000f080ae0800e5d1557248024080011b03d4dc800c099e66d00000c800c08041bf01c644800e08002f5005720800a08026650009e4803e080015d6d62d08022173d6c00260801ad509cac0800c08006110afd68801c1731f0001e0802681037e3c8042038d30001e080468b01e1d48018080588d00e9f4803008003350258b48050080004904e64c8004080634100acd48030080016100f8048008080167514c29c802208018a710609880c6080009d0c11f4803e0800737779900801c39dff80020080076d39dad880400801ff3000df8802c193c10000a080008b14bb3c8012080032909d78880fc08005cb0800883002e811544,
  0x80431f0016988018081f2fb000b58800808001df03d2e8801c080735b001e308006080013303399c801809e544003221ac7000a2200b34005a096248b000028800a393384001408451db000244800c080010f0128fc8016098a48002402913000720806f1f0008dc805608011ab00104080f00510e0000c8b826800422b48c4002e0801253032f5880322f4614003008005f300964480120800061026200824c04286800de01d45c005a0800eb7002738884c033fa0000408006c50cd3f880720807aa10196d4801a0800139080038f00fac1004008127fd000240800676c86c002a08021fb00a6e08012080148d001fd480020803d0300395880822b839c0008080a5530024348052460c800030048960002a080061f003bc480445408b400240809f77000d9480ae0800859005620801607380c00300802d4d003b048002c519d0004008018fd002010800e0802a2f0009a480a2,
  0x80163900120c8018080285b00240c804e0224b8004208000531068fc801e0e8bd8000e8f1cc40016080119b0019b080184fc7a000b637b1e4000a093c60001e076f5c01e22046e0008e080a27900104480560800d2d002cd880dc08031b101536080ae0807d33001e6c80c80801de100536c8040548d6c003c080078d0ef61c8018080c149001ddc8330060ef40018084dec00808c3264014e080004f07c860805616484c00160801c55118e18806c0710700044753ef80054128200001e0ccf4400de0280e8001834ed28000a022c8c0038080044300a6dc802408007c3068a4c81120800377005e688126123c5402c0061c0c00602b46b400180800f070ad024800a092da800660806401009fe4801408027d10022fc802808003f1016c8c800608db889000078805008810f500002880480a308804ea0c312c004e,
  0x8001dfc3f7b080360802287001d1c80060336d800320800ef900592c809c0800aa903c29c818c381f94010608093f7004e18812c08028db0029a0811408029210006a880381a16f8001e0c185c004c4c3fec000e080821500b438804008002c5013d288002080003d08000bf0939a5001c224d6c007873aafc00680831e4700059c815a31681801221df84c00366b2328002e093ad4001a547168008201f05c001e13f338002c1d49b000283d074000e008006cd0126808240084c03f00020080220800fe90dcb84801e08076c30049808006236454000c08005d501827c8032645938001e080030582058c803a74ee7802001175d800ea08003a103e78c84aa0476600004518fe8001220b6740050081074002805006400680865b010001b480180803383000b0c802a0802b6f001c708018080b069000880800608001672091bc8028,
  0x2d6ec40038080c763001fac804226c5e801860812afd0036a4810208340630004b880ee0800295014514801e080155f0873c0800c08002cf0aef48800828c2880096082a07900008c800444969400301135d4013408000b536badc8016041a3000386aad800084080055d220a3880040834f7300015080545c9ef8001a0246f4007e08010a3065ab8801c080026b0a2660814a1c1eec01947427bc011e0853d5f000048801848c3d8005a1e824400620a6540007608230a700081c807208001f700b4308078031e0000020c35e400960800c410056b08004080016f08cf58805008000fb08d3288070024978022489830000420807b8b000494807e02918000640897b29000078804a036ea4013008007730b12f4805c709b1c028862138c0016082b7510000f080140800dff017278805e25e624013208000c501d448800c0838d490003308060,
  0x80d0bd002664801a0803b9b00aeb0800c0322e8003c0810d890000e0804c08003358f3868803e08065fb009b1480282a3b7c00020c39c80010028a58038a08078d90004d480146fc0f40088080019944b9d481b646d220033008002f90134408008080018d25abd0808a08000bf34ac74805471837c001e24f4b800120800c6d01c3dc8006c08c18008e342984012cb11f5c002aa39ec0001a048704002482fc0c00120800dfd247ae0800c08091990058b8809008001012821a8807e080c12b0004648196080c91f0047408138088571b00003080780801e4f0460e0801e080063d00261c802630b0380046050fdc0002080049d007e38802a3fb06c0064088faaf00006c800e080007f1b9e9080180801d211799608024087b36b000058803c080ac270075a08024080015d10bde880405cff8802fc87062000166119c4000e0826f0f00042880420e7404001c,
  0x80035f04b38480140d1aec000c08051d30118c4800a080026b4331d080020838bf70001ac803c4a5e4c000402775c010a0806863004d48800a0800fbb00114c80385739c404780800c950055d4819a3e27f002f2080420500098480540800a5728c554803808099e5001474801e0800f6b155e5880821b00b400209f923c000a080006d0e1d20800c080335b0023b8801418d0a000066227d4001e080657100f1288016080444b01feb4804e335d300066080181302d1a4804a04ccf000300801a690134b0801c080c72d00061881087f0d5801220554e4006008068450174bc82501e3b1c017c522a94019246295802a60413ec005804ac7c004e2747d0001808006851f85408098119410000608000ad319cdc800a05f9100012100f44001418666400180800d2d004bec804603ff7800422f4d8c002a0800b9930e0d08036,
  0x8017f301a454800c05ac6c003c080128f09234c803608000a708000df415681005a08005bf0d0d1c807e080009d08001a310f95101e20807673004dcc801608210b30013208024080084100ceb8806819a678000a0800bc3004df4800808b484100007482e009ad83300000c833611fb98002a080029300d4f4806608f383f000018800e080041b30586c804258e9980004080220900fc908092ba50fc00060800ef932bb8080160800e27003ccc803c0800e950012b480300800241007224803c0801279050ba48008bcbb04003651080800422e41d400d808011c31bfc04805a080037114ad6080dc08019a30049c8802608057050037fc804e080049d8b6f00805e081444f0001d480a84e6b9403480821c2b000f548074080032b125b6c8234080098f00a00481b408010fd048da480320a5e0a3000008802a2392cc00401477bc00067f99c8001208002c5014fac800e080107b000f88800c0df3f0000408008bf004c98808cbafb900016,
  0x8002b342285480ae0790f0003a07e3fc004e0809ab700bf4080080801949032c50802408299f30005088054080066526b64080a03eca00002a083b66f00003c80660801a89000ea084d0080118100f2c081124478dc001e42e22000b00800b1103ad80808801dd3001620800191080035f01413d000610000430493e0800e044344003c08ae54001e08002e301f7f0800626069c00a20805ddd020d808006967b7c0034080022d080023b00f12d003608000c7039720800e0a3424006408000b3726f54801e080111504b18080200b2ac0003412b238002a08394c006208024f7001fc0832a3514dc035a04c0b801900802e0d004c68816a0800dbd0385e4803001b88c001c04488c003608083ff000540800c0801237001f08800e08022ed007a8c8004905d24001208007db44b9208062080160900fdcc800c0800a630018ec80f406e664000e082e9a900098080640801dd7011fe8801e,
  0x82b88c00061f18a8001808007510036088006080119b08d13c800403396c0024081dc410006248072080006b032778815e08021410aca14818c0895640076090f78009e08023090009ec814e156ae000360800335036a5c801a1000007cba800801008000714414208044085dc9d000038801e23d19400340804bb30082148012368550002001dc9000940800f590383b88048080012539efb8801291dd6c00b408000e3226a4c801e0818017000450806808002ab03da00813204a17c016e0804ecd0007c08112082cfb10005c4807878555c02b803fedc01bc73a55c00668f02c80002080028101091c80700800f4f03abcc80240d44cc006808034bb004a5480244d586400f40320ac00240802ab906084c8054080709100060c80060803701002c10802c0808d9b00519880060692e401240a1e72500000c804408002cf00db74800c080038b20ef9c8012080da15000820805a,
  0x8063b301331480504fe95c000c1829b40030432afc003c03b6bc00240f6484001c0907e6f00002481100800175080029302747d000a8c4bd000600b5950002a03f7a400c6247890006659ef44005ca6fa84005a04e0f80030038c680042080e34d000ac4807cb5f2240032114548004e0801f0101a5cc8046080139d0377d083140801ce10a298881da0c52b40274083d12900003c80c80806ff70003ac800422f4dc0006081e701000438803c6f1710001214381400de01a6d000500266b00124224838000c0e3d90002c021d5800220800b5109477c80260800c410042b8801840d2b8000408000671831b0801e0800329034ca4800208000b31263d0802a0809343000274806c08000951c300480360804a8100245880240c02b0007608002e3058a04804a08f53bd000010801009b670038a08025cf0880748194,
  0x8000a305643c80260805db90050908028088800000c08006fd034a58800c080046300ff90803c0818c650001f8802a081bc7700024c80800ac1b400dc080acf9002c1c801aa96af8002e080071f737d0c800608000294f6050805a0800223012534808006784406c42ce94401ac0ade3c002401cc54004c0d4b5c00180800b23030f3c8006087000000c4252f8006c081ae8d00069080300800b47139b90805a0800e5944fba480e00811cc5000304800c379ffc003c08020c5014aa4803a0805c4b0006788024080bc990001b0801e0800a6300887480020800599847d3080180801999228b808012085115500032c80420317980040080022306cfd88048080023908005ad007729009208008c32112a4801608013070062588030080258d004f3880f06a72c800e6080099b246184800a0802b6d02fb9881da29642403f008030fd031914807a07bfd00006392ac4000c0645f4003a0521e80012,
  0x4bcea400a82da444000a081fe610007b0803808007db0791c0804208001df093184801605b41001383000003080008b5aa3610030083d9a30000c0808c080bdef0001e8804e6d2ff4004608000a70800985015901017008000650800139068661000621f6640058080f91d0052ec800255f9a000ee08e6bc0030a448f400aa080227f0dac5083b40b24d8028208016d314fbf4802a083942b000070804c0dcd280014080ab73001010800c1d3ff800a00834bfd000078808a0833dd50002f4800c06df74003c0f8124000c080702700063c806c09009c001e9923e8003e4aa9a4002a08082fd00f15881f808001a3080037100e61900280809dc300e5988018080024108007ed006a3900620965dc9000014808e15fca803e4080091d004d408002080042710087480be08006cd0891c0808c0279e801da02682400e47cfd5400de0800e09129f508022080055d0096e480141d5f7c001809a06c001c,
  0x816da700104c80fc15721400903b5ec4007c0819489000204815e08009ad01442883120826e4f000164800a080035900e070801808001eb07a0a0802c08001bbb83528805256a2940030080e72f0035dc80029034c000d2483a94009c14977c01ce08027190c9db8802e08008bd001f74802c080539f02bd148048405dac006408000e50c249c801a08003b3291f5880040802333002280808a08003fd8da494800c01d8d400ba13236002a20806c8f01a81c805a9751d800240837ead0000a0801c03a6080018080c8b70001c8800c080e9830007e0801e16dfac004e01b1f80020080005908000711cb869002208009c703c804800e3f7c480066080048100784480b88a3a4402d608318590000c0812c40c8a8001208003731ae0bc80a8080098f08f8a480440274c40042286e98006c05f810004c0802ea3014658801808064a30130c88044080002b08004250b02c1007605988c0020,
  0xe1e080550080062b11b5a8821c3e1120000c0332e8002c0639d0007e08021e9001324800a0800de5106da08062082dddf0004648024080e07b0062448022080033b0209d08020080023b08005db0073f1000408058d500bb388008080de97000aa8801008084910001f88014805690006a34de2c0050058b7c0024080328d000f64802205dff000b00824bfb000910800a0801b4f0e633480e61706b0002208031b1006c3c80560816255002bc0807c0801de1003be8841a080184d01d09480b402e1ac000e574ab0004c080abfb003588800e05e37c002a0800bc300efd8802852af580404080030100d3708036a99a14006c082e99700008c800c082169b000afc802808005ab01ef0c802608009350025a880820803079044c64801e56b9680002534434000a0977a00078860fd00014082588001e0808c2700038c80280804789000d1480300851e5d00012c802011b1b40024,
  0x8006a3444ed4814e0800d8d06db18827608151b500020483a408029d5005b7c809608196bb000118800c0833173000100800c080008301d278800a080007fdb1ecc80960289f800180b3a48000608004c002c081a3b900064480f608016cf008068802808015b50049688024080062f1623308008457780007008000e308001a3085b61003c080059f006108801e03a05c004eb9a1b00002b4382c00ac0806c65006e04800c57ff0c000e0802acd000ac081fed05f94029404609c029a081ad590016e8812a237a5c001e0aa8c800060819b79000d8c8006080010d6c8dc080240800a210182b880080514880016080136701a16c80128435b800960807f1900110480b001b2540010a3715400b40328d4008c08002230076ac802a08017f5015e38805208345f50001748054caff8c005c080cce50003ac800a080001f080033d1141810002091f94000609ac63900001080845c54180198,
  0x84e23900017c800c1eaa7400ca2580a80062422d4c00e20800cfb003240807a08041e70085fc8064080dd6f00164480c00800df301602c800208000fb080022d0e42810018399d90004c01f4e80062080d46900043c80ee0356880348117df8005c0803d3700233080c008030b90512b0802847370000620800a312f045c804e08168d10000a08244085eab30002588018084c02d0000a8800e08003df0048f4802e5df2d0003608003c746d25c81b240b02000f608097d30002fc80241c5a1c003a080091d0149e8800602ba1c0068086a4ef00004c8010435a2c00d208001b102aca880f60903075000054804a02cae8023208412a900029481040801afb16d9ec800a081a173000bb88002080b4c7007174804cbace7c0050a162fc0010080059901502480800584a40034db4f2c0006088784b0000788008ab9148001e48bdbc00ea0713380024adef600006,
  0x5115e4000c57a62c003c0b25e400440b50f4032a0809d9700615885ee7511d4008409b5dc001202582000041190880030080083f781068801e07ed74000c409a1c004404919c00168e4190003202e594001601afa0003c080139302a9a8803c08003b30b5dd0801408005d5007df8800401c080008c08102790005a880060bd83c004604179000500804d8d0004f080c404fd58000c3233d0004e08b88bf00003c80260800a974f0558807c0232b0004e0d7d0c0774080e5070001d480140800c6d019b6480420800943001a80802e093eeef00003c805c0800edb0010c4801c08005d500a6a4802c83cc0c003a9bda08007412c680007c0801d8917dc78803835dfc8000c08000530f0a00807c080006107ecd880360800f532ac17480380800bc3001f0c803a63433800120800595c4c32c804e0da1a80002,
  0x36ec30000c02fb480058084fd9f0000a883c608a063f000054820c080254b060514829808026d5024dbc802a0fa4a0002c271648000c08001372bfbb0805a0459d4000c082c3270000f48066080017f15f4a880360800cb903784c800c08002390ce4dc80040804b8500ad6480360807993016920800e08092c5000394804e0803191000f28801c336bd000540800a5700c07880140c7660013608026b301a97c802a080100f000ea0837e041cac006e0800e0900492885d6080526d0077b4803a0801ecb065838802c080007f408d7080100810c4b0000f080021c903c001208017ff01f6a8801808000b5019e6880044395f0001808f9a0003008003cbd3c5c08030085cb2d000060805034b640002a08326930002bc800a08002d704f038801428f7300004081ab330014e8800e025c1c00607739fc01324be998000a01fc5c0062080455502095080541739f800b40a15000076,
  0x8037d500163080280801307010c2082120808af5007b5c8264083c58f00019c825e0800ec30b2f888160080d481000168805001c3b80064080017501bf3080a208007d300be44802408266e3000bac802c0800239027d9c817208025270143b880140803f3d02c960800608074b9018dac800a081840005c1055680018039178003a0823cb1000084802402de1c0024019d1c014057be2400760803cf700730880020579c4004020d24c009602173801801e217802e401a8d0000c0800833007b08800446b330009c03b4a8002c0c14c00046500f3400d8080149f0c8d9c80540800b5707607480380800c6102fbb480049ad43c007e08206e1000d08818c080033700e1f0806e080e6c5000244800c0800a9f08e7e4807e08c8d0b0000208024082089d0000e8805e1a75dc0038082268b000acc801c02d72c00320402d0000a031c8c0008083d62500035c804e,
  0x818ad900009c80c802dbd4004c7cd40c00840800be901a61c81520800409205f9080100800125885c30803808009a300eb00802a151c04001208000530800313147e190016053e5c00c008044590018fc800608011a7011fd080200b2490003cb72428004208b33ff0000a480608edad4004608001cf0674b8808a0801ec50011ac801230237000500fb3b0006431a808003e080068301b82c8066080042d022820843c08e7fd300001882ee2d132c003e6d9610005a0a4bdc002208024d701ec4880240801b47003cf0803c03e7d80002258c2c002a9fef8000360809a1300a93c80361800007d18678812a08128150015cc80140bf644002a08000c70adf3880461e018c0102080040915a6f8807802d25800801a0e1800c487eeb0000ecc3694002449601c00281b2afc000808daf6f00004c80061583000022080045500906c8026,
  0x802c930004f480ac04aed400260800a930020d88024934a30007c805ab8001e136df4011c080721901073c810615ea18008a21cc0c001e309e880008908f08010827c958001008001eb2b8a68803e0800dfd07649c804608019150cf960808a08006df028104801845aa94011409450c005001ca8403f008013f9195ca480ba79bc80002408010732781988018080c00500279880540a4fe0006601a8c4012601e5f800c605351c000a080085100562880440bc660000a0800acf06d0ec80a80cf7bc0006080004f080028329a6910012080b07d00afd4804202617800180a0608001208008bf0037148098080280d0d7d14803404878c0056080023908fc508058080fb4d0015c0800e09e324027401dd6c002057769c00640800409043614820a0fefa0028408073ab00a4988010080683f007ed88014080024b0216508076,
  0x8024cd0f3ca082da080007f080014b02b05d001e08090e9000690805408253c70000a88038080222b0107988030080585d00af48800402a510001208000e31c09bc803017f9040018af71b400420afcc800680805cdd0009288148089b9800080820155000098809a081c9c001a09e0e000160230dc00800802719003c4c819021c96c00420800d3d77b1d081a4080010d7b9858802602cbc400460815841001710803c0801709008448805c08174b5000400804e203fe4004855d4640018119efc00ba03a3f0007c0804f490002e883e008448610004d880180802441062e28806408000350dfc8080ec091749100002880520800dd52c92bc803c08000b3080016f10ff4500420800fd10016c880860802a9d00217c8064080db110011dc8020088d9bf000034818a260be001500800481005f40802c105958000c08082b1001130801604e15c00503b9d740096080a1ab001b68806a08043b50030248014,
  0x8007d307742080940806fe30060d8803e191dc4001e089e4000844c9228002a0811de50005fc83520800e7507bb40802c082c180054064940008a0257ec00040806b5f00105c8026068938002e080f0170002ac802c0242cc002e0810033000318832008005090ae1b883100801537002838803c08001fd0800377016c510008080086982d3e080480803703000650802e080014b080017f03129d0060084ec9500024c801e08002d70114a8806c06e8e0001a08003fd1bfaac806408039bb000a5c80e6080092b15002880a613ad8401d608f4a0001208004c111a824808e030f60003c080ce930041e88054080006d15c900802444b57800060b23a4003e08003fb1735d080840b554f9000008806001e208000461f56000ae08006cd06f09c803608219e3000198809e0800067080011b03091d000a080031d01e528802a85262400260803ba503c758804602f184008c0803be3006f2c809608034570013d8821c,
  0x80521500058c804e74d610002801d46000180801a2108e4708008c0c1a0003a4c8504008630356001480848c4f0000f0811608030e500086c83480543d401da08002930381a080e4744848002a08946400240803e65003e84800a099b28003e1a3bb400303b80f400100a77fc001a08000e32681088096081f7e90002bc8046080002b79d100801208f80230000248018080648500063c8042081be690000d8803e080827b001874800a08002c50a5ac880441dfc5001120804d6b000b1c80f0080035500483c802401c284000208004690184c0805e0220d402dec569c801ba0808851003354826a02ca00000c080003508001cf1fc189005a08077ef015aa480443651bc002a1727a8001e264c4c002212c978001409f95000be0807ed3000324806208004b11db390804801b3e00024027cb80004080236b03b070802c99d6e8000c,
  0x9ddd840242082ba83000110801007d31000b0080018d01fdb0800c42ad980006042ea4001eac9850000a080a931003d74807a1dd418006608007db11636c801215bc38005a08013570155a480540fe20c0414177f2c00fa0201000036080127d009ad4801e08006f100b2f8802602130400640801d7b018984802a3bf7f0005049a17000a80801273032f0080ae08099cb009c94800a2120100006085e27f00021c801808001150b33f4802c080966500446c8034080594d0201848020b71a2c001008002d702ad2c808c0274b400b40801e1300162481bc15086c025608058970073508066080789500044480bc1bd8340262080667d001d88806c0ed690017408003d10095888032080e83d006acc80128086c00018080048b004450803a0800427005d84800208025b100d6e8801c22f920003c08162ef0001688032080002b08000532c2bbd001caf98240020,
  0x5cda8009e0801d71000c4481b6080e755000260800603dbac002244d330003e03f37c0066c320380010060b28002c43e6b0006c0812fe9000118801e080020902a3dc80283fab9c011c082ddeb00037c807808064db00246480221900800050080026502bea0816827cad0000a08361db0000e4809608005930027f0807e8fde1c00260800abd08771881c88da1d800220802d430065c4801e052128000c023b20001e4a265c0018082482f0001bc80180d362c004e08003ad00e8f8802a040f2c00206bcb1c00640800edb00435c803604cda000423abb0400181e04bc002004c1e401680801cc9001bbc8550080157f02a6fc801e0801cf3122640800c3c54780002084b57500021480040801e890edb7c8048075bac0008172804001e0813b2b0004c0800408023ad004ab88098082663f0000e8807c080cb3500327080de,
  0xb2b3c003808039e500f49c816c0231e401b60800623297c90801256ebcc003c080156b02637c8018538e24000e08050d50029c8804808000e588ac48801c080051100eb20800208011a7218f5480ae08000ad018680802e04f77c00ae08000e3c21288831a4c8314001e05bbc80034080020901aa90804a080069d010534800608001bb132310812602da240006029e28003408089db01215080980334600006080dd1700017c8018081428700079c804e08031990022e8829208008f9049c14805a0800c2f019410801408001370a7198803608007eb008b7c8096081bb590000d08004080175d0cd45880180814ed50001c880840800527179790802c08003f5004b388034080d3a50011d080de08008cb34ae4482a608003cb00bec880320801c2d04962480280800a219f1e9c83420801f8501fd708006340fbc00022c42600048080151f006650800a093946b00000c80140800aab00bd94800608002a5163d4880a80acd0800b8,
  0x800cb30546c880a8080003b08000e90d1699005a415d1400ae2a435801200265e8013e0215bc014a082687f000b48806a3449ac003681ef2800180800d8d0ee398804e08008ad00738c803c08006110388ec841c074684000c02e40c00220462c0001a08051970012ec805a0800d85022ef8802217151c006608009350b95c8801e08019b502261481560430e000300800125085200816a09deac005208028c100e4a8801a080aa4700116c803a17fa60003e0802eb10132a4803a0ebfb000320800295017bdc804c2637cc00ccbdca74009608002b36d6890806888246000a80815f430005508198b38de000e20936cc0036080079f049b30805402f6880014080511100caa080120800bc30027ec80ac01e714006c01e3fc005a033018006c9f210001920e36ac004a4dc4c800365b75cc000419989c0048,
  0x817b850013d0838a08048ef01f6e48004b86be40014246f740040081068b0000e48084082538b000384806c0800b3f05b2b4804a0bdd48003c1bb720002808005510074108084085e4800140200600222081bbef00024481ce030e0001ce031234007e476b48001c205a10001808000ad046b00803c08025070016c8800c0800529096b1080425684ac001208007bb12c318806008256c7000768800e08078d3004c348004080008306528c80420800199080078d0098a1000239038c002a0c4dc8001cb2c050002a02be8400800805381001aa4803407995c01c4084dadd0001648112080115f05b488801809a84800300868a9500016880080746c80006080949f0004cc81360800053833eb081280800f47155900819217aa7c019c08001f356b68c80063944280012025974002008036d10014b48016021a080012080018d1bcc5480548c44a4001a,
  0x6bae4006e02ff08000408006ad0b29508012080034700c00c805c081b3430000bc807c1595ac0240082eb3100086481ee0831dc900010080460896de700006c80601129ec005a137d0000ce080a1a5006eb4800c08004a3023b0c804c0800bfb004d4c8014077924015404346400360803ec50242288002c6e414007e0804223001b08803a080017f00e51480d408005d1019ba4802a0807f15003a88800c080685d000950811801a1c001225ca3ac0178634f5c003e423c5002c8620b80000881ca300046d6d1e4003008000c508c49c804401ae9c0046080000d24edf081b8084cbe30001008192080095900265c8016084e1ed000090801208002f500675c800213e6c800343c7fe000141dc218005a080169307ea2482b60808c3b000198807e28f7c40006080946700b6d080080685c000460802f45010a4c803e249de8004608007610083f4800e,
  0x80c401001fec81e206318800b428b470001208e811d00001c80120800a930023c8801e08061f100044c8078081251d00143c8058022014007e01d370002408052970017e8804a0800f6b24ccf480280598ec009202dbe000e4085335300005883940800f6705685081265c633400ea05a210003e0245ec00300887cb3000034800a08006a10071a081203337e0003c0800355b9089880aa3ef684014e323b68009208040a90005b4801e0800d1f00908880120818b4d0006bc806a08001b101fda08056080018d021944801c024f24000e08077cf00572080700861f4f0000c0804a025f840004080051700789c80de08019991dfb988008a7dfb8029408001cd098c50815008004c100f3b080a0080575f002550816208019a900561c81a032f9e40022080041b9fb148801e0e91cc00120804159043698806230380c00600805a2f000f2c801e09df2800640338a00006,
  0x8011d101c53c804408009fd090cec80101d474400540814a4f0000e4806e080016f012a9080dc080078d0098e884b6080058f009f84805603d4800006568cf4001c0803437004404808c08007e1015adc802e08004cf1dd6188038080022300d0e88018080a3f1000478803c0e75b0009c08037f10264f880160a4ec5100000c801e0bba10001419fd68003a0313bc000c080028301fe54801a08018350071a880160800ec3005d0c8026261350007e080103915a744803c0c82b400760800b470060f081504d60d000780800883020c40803208001856f040c801808011c3000efc801e080013706821080b4b17018000c08012cd143ad0802e0805dc70079a4812e080191b0014488030475978003c8d1760009a0321e4006edb3cd0023e0d6a9402fa08005fb003a2080080800397100d308036080139f001c94803408006230054cc809c080092503cce4801e080796900e44880024c3d5c0064,
  0x80052f003bc4805c0b0594001053546400181691ac00140220e400fc63835c00400801733000a44801869c00c018291de600138080002f080005378c17100f40803f91001728803201a52400cc080017b080019900ff7d009a081406f0004f8801a025e4c00224ccce0000c051be80074103420001608013af027c0c80440801dd7038f2c856e080158f0089d0801e0800557257a9c806e08005e7009e988034080043f3af5308006080217301218c800c0801475019f14803608008cb00a5c0803008126f70011a080029f6e5400060800aed0131f0835a080254300126480f622e73000d8080018d080022d011301003401bca80008080539f00e0d8801c080020b008e50801a080325d001d8c8024b9c954001c0800cf700138c80921fff58001caf3740001e08000f1036d8c802a08054710005d080182818800060071dc0012808334850000508250041f70001a1118bc0010,
  0x1244c8004608003d104659c80140804ec10038248048512624000a100001d9e3f4080200843bb50003808006185c0c00de080037100aca8823a13de7c0058159d7400180996b4000c4c400402ca24aa8801040800fd100e9b0800419d5f800740a2dc0000699964c003008001c90565fc8178080094f00d01481d60800e2f00c308800a08099bf00429c80380800959487ab480640bcacc00322ad3d8001e08014b70787ac80220d05780048081930f001c9880180de5b80024381a8001584d37b003f6085b9400be26c6e8001810c5d8001e0820d6b000114800c2810dc00260802da1001948810c08007eb068880800e817444002e08029e3002d78802a01a2a4000c080075500a1c480380802beb0255bc801208002c5bed798807c083ecc50003908020081bb1d0017b0814eb1875400065c4bb800f02b9ae80006,
  0x87c6c00080801933000d548022c0ca08002407af10002c9695f80046080055100fe3480020800a8b001768801e0809fc100899c80280988ec001e0d4c4000446a7e28003c0801625000a40800c080142f02c9f8800a08021e91052c4807208031730028b0800621bacc001847180400420a1430006e095655900002c84cc08020b90020048006037a100056d4156c00180802d1d014eb482be0800853060c98803a08029870008dc804a100004917f9508052080586d02dd7480ba0801f6716bf48813808006fb0060d8802a06ce64009e5d76a8003c0800565260600804e08008a51dd724800c09908c001605646000a4080843b005ba88018081f5b50015888034080025901a340801a080122306e62c808408035dd000b5c80e20849f870000c08072da4dec01b665bcb003b00801a7d003c1080120ac22c008e4bc090005645d7ec00b808457c000e,
  0xbfcd0012006c3300438080401b004620800219e64c0006809b7000540823d3d00015880460a9ef5100000c801e08018550194a0804a080051b01b55c805e4f82700014297568004e0801a51000c1c801e3ff9d000180801c990f68208024081242d000fc880ae08001a5016d84805e0802b9703e28082e4081c0fd0008c8807c0801f9d09da40802008a992b000080800a024a14003801c804000c08017c909933480062b7d58002e080484700a4ac803c0800a1f18c3b48090081c6c00782d285c003608000a701f4e880260812ec5002c24801808013f3231c94802401ff0400b808004ff01565480e6196778004e08514570000bc805a08030590009c8812c02b7e002a4059f280150ad212801285f7e18000a057bac003c8ee57c002a08009f500262880080785780040accdb800b40802fb3002e50802608011a700e57c809c0800fef0057648160,
  0x801ebb00cf288010047838003201bc74003408040b1006d8c8032038188001c0811ec90020d0800c08004cd00d21880020b4e2c003c08023dd045d24804c0800151022ca480c60800a7b0260b880540800c0b1636b080e408000950614b8800e032344008a085237900003883764c1f7c0056080059500f700804c080026508005db00ccd900020801c730ed2fc80100c3edc009626c2c800740800e873ca97080241100a800640802b130032a0801e08000c508000e306e06500120816ae30000c080c008012fd001a40800c06a038000806362800b44e589000644489c801e20859c7500013c80e408000c708001e710adc5005208000fb483498803c080051100aa4080300835b070005a0803e08264a1000164800c27f1cc009a588f78001808003053397c8805a0e8cbc000852f42c004e08071c9006c68815013ac7800d8297868000423b83001dc080033500a52880820697440072,
  0x8006cd456b18803aa8446400060ace480030080f2b10042a8800c01f6b0005a0a2c6c00060802581000870801208093f70001d480320c98f8008e0800b7b1d17bc80326d30a8002808001f3791aa8800833d1d8002e0801e6d000e64803cb6786400a80801f910c1d94802003c25c00c4308e8c00e4021fb4006e0801bef000ae88016038ff4002a0812b6b0021d880324b0fc4004208006c5002db080b808001af05f220801a040a54002232f8c8006c08000c508001bb0e30d100a808001a509174080360801a870023ac8020080060719c1e4805e029b98002a08012bf00297c80d2080003508000c18995e1020609281c0046080164f0bac78807a01ba1c000a080183b00564080f871b1b001620803b3900fa6c825624612000320807163000e24812a1cc218002008094e7000578808e314c4c001a54ec0800d2086618500016c8022a3d190005c,
  0x1ce984001e094830003208004499f025c805a080472300641880521bf95400b64dbbe800dc085d58f000030833c08005571623a8824c376020003c08091c9000198800c0804357003b10801408950c5000028801601b6b4001a08090df00473880601b17f8002408003b30116c08030022760000408016390101e8803e08003730c23548036081a62f0004f0801e029e9c02fe277698008c088490b000160802e08008e904644c8012080247d0020a080a401a2d8005a91a66c00160801733007ba880ce08d65530000148004080026b0174cc80181530cc02780325dc00cc01cbdc027a0800a3900f5888038a38398004e5bf79c00160837655000210801e080bc1d006354803c08004070076ec807ecb37c0001e0800287006c84800c18f15c006608011453bca60810a08033a30010f4803c065dc400c60c89a8000c2d8b1001b0027e300594,
  0x800dcd4be100801408053db02cee880465ab16c002a023088018608202a5000234817a0bc3b802e8083b39f000048815808015410aca98802807c48800020803d97002a1c805a96253000280800dc9120660802608af7c002e0e0ef800080801e2b00513880f608105cd00013c8016059010015e080ca8d00094c80220800dc724b7f0803208008dd00254c802808013930016ec80c20804db1001cb88010497298000802e26800300970d2f0000288064080184906dec0802c6fd14800420800c6d079b94803a08001c101497080c0080275f000ff0801e080082300f99c810208000677bf270805c0800b8d12cd48802811488800b60ca4e4007008222bf00072c83f2d755b8020815d54800604c114800320ad14c002205070001be080502900058c801e080048b10e20880700808a350006a8807439578000b404be480018025388000a0804c010067ec8024,
  0x410ea400b42ddb84004a08077f3006050812608000950e158482080803f8b0017648008703514001c080b80f000504801a08024850042e880d601f1c400600802b6d01851c8036470ac00032080351700640c80a20800b1b22b848803603263c002e08008cb0020d08036111bac001a080b0870005f0801c095d649000018805a08dec400a40472cc002e08004eb04d220800c23e6c8008a0801a69001494805408096d30004a480aa13d5d8026808004d50feaa880c808376070004e883c604703c01d40800071140054801c08004cd015234802a08014e7006168806208014bd2c9c1480961ce1e8002204da24000608004811352b88054080051b0c8490801a080188f00baa4801e08005ab2da000800a0803e57025a1c800c08018a707c47c800208004450116b080721a3ce4002a08028c100e5888034030e70006e11237c000607b8c8001608240bf00074480aa0800f070061a88064,
  0x1afccc000a55968000180818311002550801e33492c0030372d8c001208003a90ed27080145419e800162378dc00ae0806305000660800e08005cf574e44802822122c005a02f7c00006080011b290c7c801a080012545628080360808c1700aa6c80f6080022300e1c88052080c019002de4808a08006c581b37081c42d258800fc01dcf0012a08003975f6c1c809608001cd141b1080ba08034af00a98c80f00efab402dc0800d550896348002080556f00d720801008001010c5f40800e080038b004954800c08081df0094cc802219447800560855d6300007c80460800821007ef0806808001b70f31408054046d0800480802e5b0023f880180e8c58005e1640ac000808038c900125c807c0805827014e4480f8088de1d0000c4807008165650000fc80720807ba1000ba0810a47614c000a08058df013f08806221e0d400940e004c00f8a09414016802522c0010,
  0x82114900037c802801ed44006008034e103f834800c08d144002a1d2098002465bb0000901105e0009219a5fc0088037ee4001a0916a67000028804e0802cdb00081480be080380b0008a0826c97839800dc08009ef32b4108066021f840050235b04009a0f3ab000088e2e600078021ef000522eba1400cc0b349c035408001a508901c800e184510002402c2b8001c08018c100ac508006086483d000024801e05a22800b4021000006208785dd000044800608143fb000c708048080002f04f7e08012080215f0cb72c800c08a8e8100008c802225596000740804a5d001b08801215119c001e080019143d6088108083b017000508802a08002ef01cb44800a029520002408011fb000e8881760804e85001f64806008d2fc0190080141b05b2fc80da080223100137880a008027170032e882ea12577401b603f1180042,
  0xd19550000e13355c00043e133c00320800f170043188066081db6100013480040800d2b01c26c816408022a301e40c800a0801085001d58804e0821445000e1c808c080096b058d8c8102080028d00cee0830c0811291003d18815c0802849001030823a08025190691ac8004080067f086244800608156c700058880cc08007e100f030801e0800c6d05664c805c080217d00a4e4807201a998000445f75000080806c2b007300807608002e726f2a48024080214f00093c8012080118104d3b88006085c55100015c8006097350002402d9d800b40802a8b01bc6080142f9e28001e04b8d4001c094d49d00000c805a08064490008d0804807800001e202b1cc02a008217d90006d48312080389901b8c8801e08002590800449006e8d0034219414003c18708c000c080060d898eb4807201fec0002cd94c38004e08000f108002570dcf6500040357fc001a08005570ce090801c0811c170005e88018c2d0d80032,
  0x8001cf016944800c0dcecc001408028f70462ac80d808013f301b0bc802a44d0800084080003d080011b059189007c080152b0eb9808002835f7c001e655f4000c603f07c00f42310b40240037a3402fa080001f080011931d9b9000e08037450246c4800433f8640032066b9000064dadfc004e0800599008e48806c03a61000de08003718eb7e48052080374f0023d080060800a570083f4807a08224330008b080a660a74c003ece5a6800160e861400080803109000514801c0803ec500c18c800e054f28002a7174fc001808cd51d00001c816021e09400f223d2b003ca08058c1002a84802a3289c8012208008bd02e2a48060087116d00006480161fb588001a01d8f4002e0848c2f0000a8804418ff400058080019110b7b080084ded8000240803a27020138804208004cd0c623c80dc0800b8d001c5c817608016f9000d1080760801bd119b714802a,
  0x8007570a5abc803c0806d27003384804808008ef00a35c80620803dc102cd2080ac8837b800840812c1d00318080f00800cbb008b208042081bc55000804802c0803aa5055c9c8006c251d800220804f67037b3c803020eeb40008080ab0500203c815a021a5001d608c527300001c84003d1e5c008c694354000a38ce68005c08003df005b40801808002bd00a450806008000594a17d0800a080088304bf3c815e08004e11ac200801c53ae28010407e64000d2028624000608000f108003c700ff7100040800df30076c880482b8f1800180801db70624d8809208003d700413c805e343db800260695d40076088d10008a0800c0b00863480900800251052b9c817408b782d0000248006a565b80582104c1c00360800e1701eb28802c080139f2324c0800648de1c002407801400182ecb5c0030045764001e04b220002808064f9000570803c080206900aa58814a,
  0x80815900041c80a2185de00006080634300616c80180bead79000004801e086ffcd000068807c044af005101ae7100276083470300008480560800943014668800c922b20003a080013321ad04801e0800407005550802c199198003c080006d09c8208024110698000a1000017080004f0f14dd003e0800241080040f022ac9001e08008a500313c805206a098005618052400460806ebf005eb0805a2e737c000e0800133013ae08006080357d001c84801808045f700122c80100a7db4003e0801a7d004288806a0802353022a34800e0800e9500bbe880120204a400366149f8001c099c300080080037704ae70806c0800bc30051988090082c2d5000238810c080365900618080980eb4900030081cf85000730802a0812cbf0006448096aa0dd002bc08009adb5c5188074087da0b0001108082107f4c0230080043f0189dc81aa097df8001c506820003806e9900006080222b00d1cc807c,
  0x5e365c03021ae7080036080128f000fd4801c0811aef00213c80420800985004bc0807408000b3025e08801208a8fc001205e970001c24d54800200800d0f132ba880284a27e80030080c4b7004f08804807fb48009008004eb011a1880060800ef921dd4c802a080205f01ac288038081db09000c2880340800577008e808002032f2c000c0800509080adc803008c5d8b000034805a081097f001b5080304e09d0001c0800b11009e88803c0804945006240802a75957c003e08003a1cc2bf0800c08023ad000e0880a00c7ab801b22e4dc402140802e1f00128481ca0a1eaf7000008816008003fd007968801202cae4001e0861d80060042ca8005656023400a2048338006019d15800e20811ed900357c80f0080647500249c80120803a4b0052e0804408000a3073b68800a080006d08008e1023fdd004408974bf00004c8052080023306be6880503e68180018080d8bf0002488012,
  0x290200010080015d0e0c4080ae83f1b400620805fc5004460808808001fdc718b0802c080114701d9d8801e080020907b36480660800d8b09c3d080646421080006164ff400180ac14c007455c33c0084880cdc000608013270ad510805e2872d400780800de70bb64480a80852f0f00003c800e05a1a800240802fab0108b08144082d8650000e8862a080083f1606e481c00657fc000c0391440006094470005c0802051001018801602a1bc0006158160002a0801c2d00d5fc8008082cf2f000164800a081c14b0000a8802c0a879000461000025289c8c8012402ea00050080004f05ce40803c0800ad90638f8801298026400f00c573400407c407c0008199c7c005a0db100001249711c0016080165511cb5080a2080007f02250c800608007090289e08006080020b8a1cec801e076788000e08002ab0120ec806a5f3988061e,
  0x80335b000464800608137b900016080100800cb5001e00802c1f32280024142ee0000c0735b8001c1e7530000e0d547c01723ab8700018080f0f10007e080140806e290006f880041267b000300800c9d05325080200803b21014d50803c4465e80012080011500d28c80460800175b660e880680b976800180807bb300f728801e080025901d30c80100803afd00da0480f60d476002e408236410005c8802808036d1011c88806c130d10010a0800d692ba28483b40800305038a148100082c83d000114803cd326e4002c08a1b550000d480060b657af000008804c08b1ac30000c0801208068ed00357c800c04d76c004a0800c25001c90802408007090021688010082391700052880360803071013c7480080804c67000d2480160815197000ea08014074ac8002408003731c65b080280800935009420804808008e100a110802409bd33700001880900800b515b3e7882420817bd90002bc842414aa8c00fe,
  0x80130d00113881da1a7c44003060c2140004080136700402c800e0ada400042076204002e2af120002c0800de5042aa8806a08001c100ab54804a505b2000220d2f8400a2080dff3001ba8801e0b9a3c0012a97a480054bf0190002a08a06c0026019a3002321efdbc014014fa2c01e408287e100036c80180801e250bbb3c803c08006ad1307648008577024008a080395b01c1a8809a0813d93000114801208129070001e080d2080305500998480080800b2900d864800a52b378001a02a8240076080010f0e4df8806c080cc590001e0808408eba8016a7cc54c0042080010100e600806618ac3c007e072d1800040800233028c50802a1329cc0014080014b0130dc801c080481d01fdf4800808000bf13a25480a008018c70cb7b480a2bac1c8044008073bd0010b88040080204d000eb882ca08017f500105c800c01b4a40008,
  0x800419604fc08064082f2df0003a8803c6b6d0001b8081ba3d001910822217a5e4005a60a19800346c5bb002780308c0000a0804ecd00090c806608046270077a080861b15ec0126038938003c08003fd0063508048080796700020080b40801feb00e2d880a6080060d011094802c221c9c000a084498300006080120800a9f05e7ac8042080774b0002b880900800eef0290e880c00800c41004068804a044e9c002e080706300cb88801a08008c304d40484600451140288080063d00696c801802ee0c00020809b93001930800a090bc95000054803c080321504c77c801e079668001a0d703c000a96ae6001020800b2d0017dc8020374984005412667c00043366cc00d408018eb116a34806c0803085000994802a0800d1301ecf8804623553c002a08000c7170bf880023034ac00181d12b4003c0800a630487b48196081acef0017a0813a0c39f4023a,
  0x801a230069b4800e08094a5000448801801b4d801180800053110a18800c08000e5b9a000803e3a423c00600803f0b01f294811a1f83d0006c08003a10044088006038b64002e080626501ce30804e082c5f7000114800c0800925015b948026080ae4d001bb0800cdbce7800120cadec0072a64b30000c082e0390006c8809a228174001808006650099b4818e452338000a082bd930006cc80de025fc8014c0800599013e5080400803dc901f4108038080024b009bc08060085369b000280801208097f700575c802e080009504b60080b00800757010ae081f801bdd001721eab9c000e080127d006170802808c86a50000608018921f9000440837e3100048881cc396750014c021718001608001750d7b8c800e080128f03be90800a080061f0037d4804246dc8800c24d0ffc00400874311000024803c13da3c0032081b7cd0000b8800a08012310190d48024080010118f834800e,
  0x83fafc0024080233306573c802c01db7c005208003a965b4b8831a0801549000cc4806a0803d33000e10801408001df0201e8804082aa1800560835dc50004c48012080d12f000298804608079b10003b480b008001c1046bac801e1e86f000ea68656c03e408016451ec40c801008000251de2b48008b521340010080136d35abf4801e08005c900eec8803001a80800b008351eb0000e88156080011b08001af0fb6bd003a039318000674d0e400300411840002033f3801d40814fab0004908034080015d064f08801a080009d07a6848078290a2c0118d2029401a434df64010808000fb0800241039b9500360800b93004b9080480800517006720802c099c38000402d2400050191660008211acb4014a06e448002c08059db001eb0800608f4d4100002c81080b6b6c0016080051102f8088450084a285000048800201d894004e958d38009c274630002e,
  0x8053830008ac82100800aa90072e4809006ac2c00440800fb30c68cc8018040fb4001cc5fcac009608003fd01d95880f87b6308000a643e6c00080c30009000004800c08008bf09d594808e025e3000501041500048080050b0095e08042080b747002a1c803ab97b58001a01b7cc0100046d34040a0918831000020800a02618400140de58c00067540b800340804be5000f9080320804be300052480420800af11d2dc8801e440a8c00240dd08c00420807dad001040800a02781c00120802abb00094880720800c4153d12c806e080271700483880d0056bf8009e0bef3cf000004802203bb98003801ecb8001e0805597021a94802208008ad49c698800208030a905222c8108237cac0036087e2dd0000688312085bf390002cc8280080019108001c110221d006608018b3007a58805408000491034a0800804d0b0004608345eb00057c800c03ec940018,
  0x215b9800a20801ab10f6c54804a08002bd00b5308022080062b01662c805a0860c23000048802603d43c001e03f4d000280205800002197cfc000a08017e901dec880920803feb04574c800a0916e5700003080aa08001b108001d3009d9d00420809517002ba880ba13757c010c0808fe10002c480b4153e0402960809f05005c08836408006d3011130811408135070001f880c80800cc734dfd8804c0b2b6000480bc370000c0804639031848802608008f5203b3480060807d63005ea0807e080b21500055480d60db438000e088a00b0000bc803a056b08003608060d90049ec8038080184d046a1480580804e3702430c803e2d0e60003a08008cb191eec801a080067f002f68801c0800f290f8a00803e1d946400ea0800ce500475081ae0b2f14027008007b501e864805c08010c94e4ab4801227b228000c08000e50800233015381002e589ecc0044080011909b264803c080106904b5fc8040046b0c0198,
  0x4ef3a4008a080277f0031b880040464d00006086b255000024801468a814007e080091d008b408126080064100d10c858e08226b10000c8801c207660003c01e0d8003c035130001e02ce8c000c0801a2f003624808008002f9007cb480ea0b949800521d3424004208008710079e080320801b730013248084080d217002adc805808005cf00549c80500800f2900125c800c0871fc001c0800b6508f64c802a08001b7043e00806c08000a719c008802666d5040034b97e04004a0305e00022067b6c002a08073ab0142f88018080141b0104b8808a0838c41000084801e0800fef03fd98816a0802443014b9c801c080470504c74c86fc0800d3d03cb7c80140801b8305b1bc8036081f4cb0000d0801c0800ec3004728800868b20800168babd400122a49c800180802615000ee880300802ea3001db8803e18547c00240399f400181db75c001c080004903db54805a,
  0x800d81001e9c80260c2e000006080016f03186480a608000534c54f8809008001751c846880e6080335f00281c801024e664024808034bb02cc3c82dcd3cf34003a16cfe0002408001cd07a65880561f877c00282cb8fc00320801f0d0046788040080210d001e4881d408fe4d300003080aa080abb900239c802e0800329004e608006080500300048c8078080010d08001850b282501620809e510017a0802a080052f5819ac802c08013af016ccc8004080207d00a2fc80682001ec00300801d530ef72c801608018ad128a30808c082928002e2ca15c004219c578048c0800083069a808020087c37f00014080180884419000070805e0740c4012e9f2248001c0806073004a408050081a9950000e0805a0807e9100472480343801e400e44c9a4c00a203310800b428b9f000862d76e4006c080e81900065c801e080430700bfb0807e08003b31b9d1c807208006550490f080d0ab27f00032,
  0xd9d50004e08016090094cc806a03d8000008a13050003c112f580060080008908000c7106e59007e1f0e9400101ab65c0020080079f035fcc8070041cac00b0980cec01064b6d50006608018d900c09c801a080c8110009b08012529d6c00600800185080035900ec25001c0223a40066080008905965880ae080015b08001d3011f4d00323ec648013208001f318100c8096046fa801da03354401f008214a900018c8158080022d080032b014ca50034080135d00837c804a0d8d580024080007f1ba5d0804002ab10001e0802753005ed4809c0801669017c64804e08008330e4240801e264ec4004a4c367002080272a0008c01b368003a0cfe7c0030081dea50001bc800e0808675004c28802e08008f5388d7c800e098ea0002808014bd000bd080128b833c00a40800d556fefec803c04f604015a1d710800c80488c8006c18797000e2,
  0x400a4001208000610367688050080aed100084880582606e800200800065080065502fa59001e07f814000408125c9000a5c801a1e433000840c9098002e4afa54009008006b9007ac480300800aa90067d481d69acb80007c5ee4c80018023e080006080111503a9ec802c089fe2900002c815ab9904000741de59800040804729039930806c0818fad00235880240861649000150803c129ee80014080003508000ef097011000608038d500145480420801c330ece0081fe1946b40108071684022e08008150021088114081620700011080840809a0f001568806607829c006a080025707ccf8800c08005fb048f30805c0eb4c800524739c4001a08010730060e0805808004436210f0800c080120d3ca758802a08006c5010e6c8042080033b0b9b808036080049305406c806608c41870000188050299858009a085ae4100008480fc080013d03de3c81e0b8266c00e4b78de403c2,
  0x8000fb017290809a080141b03fd748134080033b004e348082452c70004e0801aab0879fc82a2080017510d41080dc08046d50005b8814c080014b03c4c0801c11d0a8001208efdd900003c801e0802d9d00fd98801e0800b4774877c808c0800f7f02a134801208002950308f0806a080bb5b0050f480140800409029df481260804e850004e880ea080016f15b1f480ba19fa6001800357e001b4676a5800480a1ce8000cb5e8100006080351d000fe48036022ed80012080007f480e7c801450dbec0064080116f0ee9bc80a80801ad700e55c8006634788000e09e0cc01aa6e720800060807cf7004bdc8378068e040006051a10002e9a671c000c21728400260800d0300857080760800083080076102294500782b1e740036080046900544880620804b25000424809a08d042900003080f00b313000120f6204007a08c9a5b00003880120278cc011406932c0298,
  0x579d6000be08002870e022c80120801a05004f80804204577400120800655c6b418807e0808041000d2c803e0802c2f0103608036ba1d2c00366c84380028044ec8003e080358f006acc80160801f0f013e3080060800abd996fcc8036240b8800928640f4002418c494005a14f6c800402fe218009c0399c000182fc6d0003e03f3a4000a080001d08000b52d5281006808007c30053b0803c593048000408005c946f3b081ee5cec7c0256080004f08000ef1cedc90108089c479000018807299d884009602f718007a080038f00b39c808213fbf0014a0800511117204804e0949e000060801ae3012f5480a408092b9005b1c803c60dbac002a6d27c0008a052fc4001e0802d71003530804808833990000a08034080009795b008807e0800d030071c4803608024a106a11080027c47bc01c0089889d00006c80420807d3f00bbc8804a088eba10000a48132,
  0x10c05c006e673db0004e0801ead00a4e48022080ca07008190803c0806fbb00d1588006108b7c0098080a65100a58c802a0b07b8004808156590001e880404fa3b806d29dd22c002cb235ec00100800f071d7a8c806008004a900d23c800c0214ec00121e186000b60801f39003cec801e0800bb9842248801c08001e7ac1700800215e374004293d1c8002e0943440006080391d003cf080120804f090015fc80020981e8002a01a134002a08200f50003408036538c640052230370000205dd64003015ca0c00120800949005f688006080c14900014c8060080e4b5002b3480305cb574000c080105100904c804808043a500ce8c803c3a1fa4004e0844c1b000140802a0828d1d00058480c45c58fc00e008001f3009d3c80a006338403da084535f0000d08294029ca8000c080026910b0d080820801acf00495c80cca1bd1c001a,
  0x8095270003d8801a0803599080c448028086e8df0000fc806c0978cc00142b823c004e5a6bf800120800b6f067b1c8018035254001208000a362e3f080a0080052f00c0308018080001f08004810ff061004a1ed72400160801d4b1040a0800236c66400240a8b2c002a08005c905b04080121694cc000c3967dc0004080010f08004630251c50018080164f1f4904803204d278000608000bf080031d0155d5014e0800b47065c40802c080051b0033088012080123101331c800c080746b000d3c801e12e9b000d02efd1001e8080004f117d0080de14959c006408ac2eb0000b480b60800fd90519d083be082d6c100030c8188090780f00004c804c08014bd04916480021000011b4e858803a02ff7c0036082387b0001c880440804f81016580800a05805c0008099d0c0022084c963000138800808001eb00ed58804608006ad036a748036080015d0256b08014080aa5d00a3a8809a0801c2b0015e4805aa8e100011a,
  0x8005f35b3830802a0880357000084805a0800bdd901698802a08004a900d1dc80621538b0001008011f5009750802a36e8a40030080642b0063b48060054e64001808010c1001704802408ecaf1000054806eca96d800060803cf10003ac80840238e4003a080002508002775b98c101ac31f6e800040811939001aa08774542568003c080003b08000435ca3010002080a86d00c13c800a08033cb00ea7880982657f8002808001eb01bfd88086080010f0397cc800c096eb8d00001480180826b670001dc800a0282000012081bcef0015fc8006031350001a5f2a9c008a08027b90017388024019f400024130ef8008a082db030009d48010080ac5b0092dc80780815335000264802444bf5c00440669140088111a2c001405728400360803d430007a08184080020b006c48803608217f100045c80740802821003a3480168375580002866d74007601c33801140800107080013301404106cc,
  0x800e4b04a9a4802e5bf14000aa0800cfb0436cc800608045ad01a360803008211370000808046131a9c00ec537aac0136080416b0411f0804e08000a308001013d469500b60800aa957f6b8802408005290bfea08046080279d00102c80e65c3e88017412a7e0034008010af108c6080300a4940001a0414dc000c0d2064000c8c674c00c404a5d4004a0938c001d20802c2f004044809608056710009308014080228700347880a0080013d080033506ee09002a0833de500012c80440871acb0000348096080b62f008a80809a023fac006c0808225008994800c0716340026021070001e08002b304471480540809d5b0050748028082f95300015c8006080006508001252c439100360800427015984807e080051701a74884280820e150001888030080071f005038802a08052b10009ac82c4081b9fd000134806c081662b00080c802a02755001f20214e4000a08016cf001d88802c08007ed00f160806408000950499988024,
  0x479c4000c01f4940026066c58002808070190004f880080800c4102447880540800821002cf0804e0805179011624803a080017513092080120b2e840036080023b219c308060080701f0029d08024274c6800240812d9d0003c08048240570008c1f4c68007e08006113a3394841e08001c9019860c1043bb238026e051fe4004a1953f8004808004cf00ad4880460844ec30003848002081dad70004788024081225300308081861e9d8400b808007094ef9cc802408042b50021e48020025814003a080075195f5c8803c019ef0000e40bebc003a24ae0000361041e4003874c5340082080025f0166208168086447d0000f081940800869284ff881f004a62802dc086cd00038080051704642080060e73bc001c080335b0008c48002080085357473880b408008c31af9908018080092f00f040805203cfb4001201c968004a0800239134c548024,
  0x81265900222480cc2bd99c00e21a3ad8009e02d78400a6081228f0007e0809ea1b48c0048388a2c0030a4fa5c04a405bc8400220801091001c08801e06ad040018082a5ed000054801a187358006a43b264004e080055d01d6888018094c9210000188030081bea700016880020c3374004802005c01720d965003084eb2400142080493d00299480060790b000149f33b8000c0801d090066d0800408026f5001878802623a3bc008e08059890291008050080007103f920800420fcb8001a9888f400641e4f5c002608941000e8ca3bc0001a0800fe900c88c804e08e4b00048626ba000340eb728000609a71f900000c8054080137b3e7c2480b00c17e9b0000048444151e7c021c08379cd00010481bc0806737002f5c80360800e2f00a0c080c4081a25b0002b880081a3608002e0800dd50037ec8018,
  0xcff1800f805fa2801b6045d3401a408000c706e91481bc0800a97004ea480c0080032b026864802e0213900030080051500baf08066069384003c080247f0260ac802c044744001c080006108001a5041f7d003c16fd04001a07d93000100821691000db0803611d8dc005a0a3590005a0b637c0042089350900004880aa844d2c0186080138700125880a867862800160d44b400505213e4002e08000a3106bc0809e261094001075b49c0006080050901984880020810fd900019480a008091610094bc81e80aec040184081731700035482c00804a0f00b0ec80063afcd000340804b31001c98801e080009d08001eb2619850048082b549000a74801ec540c00060029700001a0800f4f017e7c807c533154005a0800ceb0aae2081b008000ef04ac4080480807361001d70805c031328003a6f7a04003e0b401d10000088018050548002a,
  0x19bb000580800cbb0012c08026080029501ec4c800c080ecf50001f4807008009250092dc800608019b500129080180811f050005408114080377f0020888054080033501a5b080300800e270b5ef080080800161039100806608075fb003dcc8012080029303ac7080cc1b3368009c0800a8baea34082040803dab01ef68801e080022d01368480420a8cc800040800025d5c9f080142f7e38004608003ad01394480120800653002e088030084696900016880aa316a8c01262e9b38013e08c410f00001c84080b204c00220801c4b05392880a208031ed0016bc80082c5ffc005208000c108001c11c9ad10012041484000cb04dd4000e080023b080029502d3c9000a2a1e8400181d22e400aa01c420001e306bcc00460814a97002568803c0816df3000de0801e080016fa3e39c803c04c68c002402b464000808142c90004fc804c094dadb000024801408005cf4c571c80ac0803be300819c80aa05de080160,
  0xd9939c00780800251bf3d1c82da0800071148200803c16ae6800de75090c023a0805093029e38819811dac8003e221d740096080017b014f808016076b0c001405a31c00042f0eec001a5580d0006a058d7c00da08013ed057298805a0800167045b24805a080189d080e008010027ae000321a12d4000406ef3400500800ffd10298c801008b20c001a080051b063880803c08004431fdd0881ea32bc5c02e825473c04220800841007460805a01b6dc0012392998000a080026b0133bc802a50e260002608095b900026c800a043f800012081495300282c80742a4bec00280800191050cc48006029ce800141d155000360808edb00223c8036057958001008001014fd448800e223e140096080207d15d75080acadeb4800020c9d3c00e2bf2050009c65125804e8080010f080062b00fc59000c,
  0xc34c18003c0800f4f05c080800a08006170508d480180a7ce3b00000c800e081695b000160801002f4000050082b9070005608010400ec000540800d2b014568807244d00c00140800259222a348052080037103c07880cc50dd50000e08011f50033c4800408001fd147f3c8032080069d0eebe88006521ccc001e08004b1019b8080cc189878001c3194d000980800b6f012880830401ad18035a080025983c61c80dab608f000ca081bf2300051c8002080098f00182880100821eab000078800e02c0a4000608063670043308028080810d003660807217430c0068517e64001e0800f47006910800c080074591c5f8801896cc58008808000977c4b3880260800565043ba4802a080065b05160880949540300050080a6cf006670801608001c9108bdc805a15bfd0005c080099b3a2508805a080356500a40c800a08000bf08000c704e4b1001a30572c00160c8730005a080009d064e9c808c,
  0x80036d009dbc802a080188f08aa3880203d39a8009008006ad00c9c880160800f7f0c4be48032a6b698007081ded800b00b1fe80154080092b80aea0800c08009a327efe880da080191b0014ec81961c7c8803026e35e4002408003a900431c803a08014d52119c8808408019330014a0804808003b901d730802a08003f50ad45480309b69ac009603fa50006c08011ef0027d8800804cac80024080074f0b830081fe01f7440102a277000010587b20001e080c98f00027c802a0b13f00012174fcc000e081b08b001150800c080224f0024c880420800bcb1e01f4803a46fb000054097acf1000018806605495400900804be500defc804a0a4fa801720803611006eac806ebf0cf800160800455173d54801e8deb50005a082ea0300006c803013ee6400e408550c017c080035f08004cf00aab500486e399c002807971c01c8080ac3900813c843a,
  0x800821016cd4800c08afc4b00002481320800f952b872081b0080009702250080ba08053ef00156c8042805a280014080a39f004220804008000b5c4eba080ba0800757005fc4829a183828001408002c5428ab0800c08175e5000d58807e08024af000b0c80f00800623035ac4800a0810dff004db8801a08052c900872c800a3048c000540f553800200800463016828804eb195b400460800c9d0059d0807808023dd011dc0802002710000120373b4000408ed94004808006490162cc8038080194901e4c48030080c7a50040fc803608015c100536884840264000020080022d00a640800c04b8c8004869a918005e1c24bc0084040d1c014002e2d4000a080023b0774c080620a4a64000658a0b000402c76f001d00800a63006b90806008082fd004f908004203718000c08002ab00e490803808038d503818080720802807023e1c802e080011902bd40802c01c618002e,
  0x8017c903abf8811408002b300efb081020803341003ea48090b5954c002e1136d00006390504001a8b2770003c08020770de41880a807c918000a08009590ce5ec802a6faa40002a080023908003a102784d007e080010d182f10801808004a9013bc080240eef380078080016700b148802a6fb01c0048080052f031dac804810860c00081a08f40016a73ce8002c0834687000100801602711403aeba3d68020601a5f400f4164e74005001f94c02100804465006674801c080059f94311c80200800eb9021f8c8066080134304d48080124ac564003c0801697001ad480be0805921000858800c08011270038d080080800b99006140806c080021d00b24880640302a0001e0800151128004800216202000f60802f090005cc812608e178005a085fb61000164801c03b22c00ae08202000b40801945000e5880180801849078a6880200800bfb0088188016,
  0x80f6df000220861e0bd109300000480a009be2c007e0802195006d38802a6fa9d4000c0edf3c006208003d16014088034080004f09e4f08042c2ac5400125b2378000e01c07c0016d4f0a0002403fd6800140f18b0008a08007b514985480180800dd5001afc80100877ec00020800acf008db88034080010d080015b18a26100b453cbf8008c0c66a0003c180002551e6f8803c082538b00017081ae0801741001e84812809043c057a0819bfb000ff0800208000a708002a5024db5002e08000a3035790801e080281b00225c80202d779c001208505cf0003b0805208087c700aadc80263b33e0003608064670038d480282d1e0c006c08f46c00123bae88000e08003fd02ce248034080098fb23d94800e081df45000748802a088bdab00006480301314140006080e0350017388022080098909906c80327722e0024a0800df300186c824e08037a303db1080f0098d295000010821c,
  0x83682d00015c800e08005cb016f78803a0804a7d02c5ec803c3a320c00a808001af027bc480f605103000260806c830002d4801c90d224000e07e3500046080009d02472c803c72876c001e08004ff05ceb0802408581f3000168802639dc4c00601199ec00a80571c404020802c230751b880700800d8b0028c880481e6f780024093e70015e95ef4c02f4080468d0057648006081f277000fa080220f6f84000608002773578708032434fcc00580d6d7c000c080586d004344803006af44002a080023907fe90800cd83ac800080800599107228804008003cb017b6880a8080800f000978800639eb74000608263a1000360802403af9800080800493099118802221ae54001e080002f09c258800c0f2c70000e08006fd18019480040800e9b011e5c800208150f70001a8807e080064d00268480721e8ed80004083a6000a4cdc928027c,
  0x800e59002124825a0802cff0b1418828276562c001e084248b000038805a0318c4007660d128000808001b711ed78804c080022312b0d0809c080035576cde880680823b3f00006880220800233049614802408db0230000248012080085d04b768801465bc70004e1dbb0403ca080008308001070e1961001408007730501688016080264b0548dc80b40b9844003208014b714680080a0080247f0b7e4080320802a25000854800a08000ef080033501ec490080080490d001b088166080b63300b754801475c494001843a5ac0010080004906bd0c806e080b1050036e880061274bc001c0811e2b0002ac800608018b307b4c880920d5fdc007606e05800e60802f4b001e2c802a02018800a60228e400fc080026b10eaec808c0801bbf002ac480a0080065301f08c820053133401a21d94d8016a18260c018c083bd2900008c8048b16a7c00420809ebd0014488052080ba07000384801e09e958008a,
  0x80026b00753080360801e2504b48c802c0800cb302cecc80280800bc30065648014080f9370007cc802202fd900012080010d08001611d685d004e08000430aeed0804a0800d13015674800602ab300018080220f0e1d60800a080008b11f3948098080195100c4dc8054080074b006ee482fe0229f8013a080cc0d001cb4802a7ea6d0005408002b3014128812ab54d3c030c08028490e0fac80de019ce00032ae137c003a08d3480024080026511e740802016b98000f0028460001c081b9370001088032082e80700075480660800161078b68801c2a0900000e72094c00b20800097080017b079681005a09eb74002007be8c004c0e85840032d3df500078080035504af2080646de8e800200d8b0800480a70fc1000008807e0812445000844844873ea8c001a08001a500f8488048033148002e0867d1500018c8042adaa3800240800a81001770800e09956c0004,
  0xa583400180870595000084800666253800080801d7502ecd880360802aeb008fe4802402674c00de035228000408004271c035080122411040048080356f03cd448056080028dbf4730804608007eb240fcc8054080010d13a3dc84b60356100462080166900e3c48002080024b0138e8801808000ef08001d30c5e49008e01b7740036a9de5000389dd1e00012080013d00f79c8066058070000a7b91d40012123f7800380815d73000628801e36f3c400100806f850184d4800e0c629000040806f1f0051488002080039702d3ac8036049fd80054080004f089f908036080dd7d000254801019ff44003601e46800d408000890ce0f0806008000470822d081e00805d6d0005f080cc08014d5001bc8851a9361ec008426fe5c00da5ed1e80046080058f82c38c805c1791ec002e08ae25d00001880425a7914001208016af001440801e06864c008a,
  0x80071303db6c8084080074b003f6c8092022f0000540b414f10000088096098f0c003c02f0a4001c2ac18c000813f1ec0072080276d0e1ae88058cf92e8014c080232f018d4081b405c65800a208000d30174e48072080022d020310815208006f7a4d02c808e0802a2503213083b60842ca10000c480360c75b800060809fb3003cac806009682a1000014801204cfd800ae080047f18539c801e0b39f0004238598400be080044f0894308048104a000012080e9a10007a4802a0803c0100a578802a080223902a3fc801e6657a8003c0800dd335fb80808a080004908000e3053c65002a8a4c0800de08021b50108fc83d4080020b08007cf0092fd031e020ee8003a67508400fc08003ad01cefc8002080032b2fdb4881c22e36e40036048b080040094578000608012232779d4800ead9810005808046b101b6c08030080a74d000720800c05caa8005039b9f8000a,
  0x290fc8002e080015116b30c807edae3200072082fd5b0000cc800e0874bf7000020805a020cbc004c15e81400ea08010fd01fb00802a08005b30150b4800e09edbb9000010805a080bd4f0006bc814463672401f220279000f40813537000e28806c0807e2b00033081f40a071800e2082d6110000fc809228b9e000fa080015b013464803209f988004007ce18005c0800119018790806c08007135aaa4880060801bd718bdbc801008006c50141cc804e74361000560ae67c0076431898001a081c09f0000948028019b9c001809ba6c0012081d7ad0003c081a401f9c800da01f7a40018080015b30cf9482040801f670011cc854a06ca68000601e87c009608000fb0c7140801a08002f50418cc80c6445d8000160a3517b00000c802484abfc000805cb24002a080058f03e55880164abcec007437a3ec00245f8a740010,
  0xcf3720000e03961c001e25f0b800660800c11990afc80280800eef1443e48186080329901b1208134080e27500026880b80314b800f80802a010b628880124cb154008808132cb00117c803c351d74002601d9e000ac08078ad006378832a04ef9c02100800cb5187c1480140e3ec4000c0907dc0096080056500299880301275e800120816bfb0000dc8058030e3400780800115023b74808403b574002a096cd8000208002390a676c801008001e72a510c8030081251500015c814c04fed4009008531fd00002c81c80dc7e400a08fa3cc001408052c700dbec805aa665800018050090001832ea20003c769ce800b403a6400054045ab800a20800bfb518bfc804602a22800e4026a0001820e2724009c8773ac013e08001a302ed98800a0818271000e34808a08008cb0050a0803203fb7400a2,
  0x8047a500f1ec8020080986b0083b4807808005fb88808c817204b318001a78d0fc00de1250d800dc82bc0001c401b5d8000408003a1004e30810808002efa16520800c08009e3005aa8804a024334008408003590851ec8030200000b2640dc80460832e810000c0822802193001100806dcf002410824a0800283020a0c800c08001990478748036463998001e04424400680809b77000f1c8048080250702989c80120484a8000406e0100026ba09640066cda18800060802a730043ac800c06dd4400220cf330002408016f90043088054080033b01140080148feda80030151d9800a2080051534b79c81fc0458ac033608004437cadf08024238ea8008c032050006c080061f1949788064147ff000241ab7e80012229fa4012c080089b0bf424808c1298a4000c080038f014cfc8030080f6ad00028c802ec43fe00060,
  0x4c914003c080086911c664826c080076d008b24801608016eb00faf8800c080831b0127e080080827fcd0001f080940811b2d0046c8805c080003b058630808e081bb2d000c248222080006b08000b5054e7100364fa67c004a023ed00072191c8c005a03dca800060fca24001e08006df034610807c081ac29000588818c08b43c7000060814a08c876b00005480d208000530800199043639000c08190bb0002d0805c08009890e4a18807e6e696c00060801327000c508090080099b3caab0816c169a5800420801e7101b7d4801409cadc005a08010254cd7c880240801f91013730800a08464810000fc80060800083045ab080500832a9d000370803608010f10013cc818a09251c500003081821f968404000802ec3013d64802c037fac00e4080585d00076c803008006fb006a64804007d1b4005a084d91500010880200808f71004be880a862328800302425e8000a03bde40018080296900084c800612121800de,
  0x83249c028035232c0038669b0c001608005770e80f8804e239a0c004208000c7080014b05d79900e0080048bb0208880420804cfd0007cc804c566ea4001e019e60001e064014005cdbbe840010080016f065cf4807208004e123134880f602a5dc001a08014a100111880c4080e6b7000f0081b287c75400640803ca70200f4801a03b4200018c7d690005a5de204006408017f300492c813e3c226800421d0f7c00744f433c001802999c00ac0808c1700f4ec825a08013bb007cf08016085a4a300006c801e09de98b000018800808003b30667188012c15854002808021c706efdc804a08034970647b082380810e770007e0805608009efb841f4820205be30035415706800260accdc004ed445e0001c080085900c438803808024190e98e8800602b6c4005a055438001c08047ed009f00800e9119fc001e081d2ed0003b8803a,
  0x2496000aa0802047005114801e081bb9f000d30800c08003771a5888802a141afc008ec7af58004208000c5c9336c80a808004e10ab2dc807e061e78008a095994004e080060d2bcde8808ac7442402be0805f65004d58808608101a5001ebc80060876e0007808106c7003250806c0c90e8001e693dfc04d2412bd80002459a7c006001d27c000c0801079000e14803020653400180807edf00311c808808004c70159b4801208016db00130880060800305110c1c806c080013908001bb080d85000c0804bb500063c800e0809fe5002d80800408008e902edb880269342d4001c080008302aa2c800208d3f67000050816804772000280805e45008070806658c644001408170d50026e480be0802c390031e080120805e9f001284808c080071301831c81660800a7f4dc6b8803e0800ad900a2448396a7cb3000040942180008080001f11c218801c080062b04686081380b5b30003e,
  0x80526d01b738802a1000d401201e6b1c0050080057752fae480dc080013d01287c8002084b9430000f88046080d84d0034a48014025c1c001c5a747c001208004a30069a8802c08007b5048b0081b00356e0047208064390043a4805a055e7800f0217bd8005a0800cf1130284802a08018d9000ae0800e2fd8e40052080052f02a8a080180804c7f0008d08074024608001cc239d000c00800c1100ab90800e86f9ec000608009ef0147f88036080f70f00640c802e07d46001c41488280016230664006e087182b0001d080603c9790003008164a10010d0801808017f304b1c084bc080891b000ae8810e080e44900406c8010083ffd700003c801e8ddbf0002a080047f08006bb0033b5002a0375a800b008026b30593a8809408000ef0623a08024080025f039f48800608002ab12ee2c803608001c10559e0803808025ab0018b082929ba0e4001808115f100024c802a08002690ac3988054,
  0xa425a8000e080044500b2648058080134900be8c808c08000e30337fc816c06ac7403d227a7e80012080032b006c8480b4080035900e13c8018080016108001bb00b4cd002c081546d00018480040827c0d0003e4805c0800d1f00df3c808a13df2000700801345050c40802408000c708005170305e901e8d2ee88002808010af138ac8800208cf397000014801c08050a100d89c80a202212800120800c4190044480660808e8d000708800e1ee33c005e080dc850014d080200809e0b0005f080fa080033bc4ac348018167ba400120808a49001128801a0800469011fcc800c3a36e4000c08d5b3f00004c803c25a41c011866a8cc00029b3fd8080208059e300476480380800925059704801e0b8ad80004081590700084080121c089c00140c419c001c524f04001e17fe80006215354400883d31340018080083f015954805c081af8d001acc80decaf3b8001c080004f0800167031dd1003c,
  0x800c25026c7c801801deec000e0826f8d000580800a084b6bf0001d4800c0800eef19e24c800e081480f00054880880800257888738804a1b459400240810d3500298c809002d2ec001808001190fc6648012045d58001e08002f9080043f01a3ed0018080074506a71480362e7000004c064cc8000e0800f170e768c80540b82b7d000004809401d13c0780123edc0072080531d009c4880181c9d58000209b35c003008020630328f48004080671f00071480f8054394000c081a0e10013ac8028080152b01a9c48042080033b463860800e0d0e04002e0807c07001668802008074e7004b288096081c13500049c801c5e740c006e080011b03af7880180803fd30010a880665de84c00040d4de40038080184d01213c80e21e717000203e3e70001608003cb00fa748008080ad450056ec801208001a52d9fb0801e081d5910005b4805e0c12480134081ccd90019d0804818e7e0007c,
  0x800df30439808152080118d0071bc830a06844800021c849c0016081a7010012d88032080065501103c80060806f65000758800a0800199011814801e080065b003048806c92190000920804a8f000e5c8004080763f0009cc81fa2c8ae00082021fcc00740526ac01da8273c0028e080359b017204801e08007ed008fc8800408019a312e6a0804210d304001e437520003808071ef01d3f081da0f54ac0090080024b006014803c967534001c1d2284004808182510010d48012080ae4f009d08804e080a5a3002b2c80ba081d587000888801a081ce89000104802aab35e0001c087366f00007880200b6bc41000008805810d71800f80256d80010281d4800540800b2d02190081080800bf5037fb0849208019330fc81c82ae068f30001609c32400300748a4002008006830310c48004080025f017844801e03c6600108080783500e9d0800e080c8d500368c8034,
  0x8001b100fb3480120800de503f180802a082b7ad00035480060800067080017b04f1a100800802e01001b20804608007bb195414807a080055d2feae0804008030b905e86080360808f3f0012e480ec04a84c001c3cfd2c001a2e8550000622558c001008056f3017cdc80145b72dc003a08000b508001bb28b0a9007e3cb844014025c34c02b2080a561009578815c0528d0001008001f3080049d01dbb1003207a0d4003c08008bf00679480d22e7ff0022808003c7309260801608738470000fc806c0b5fa40030a62b640072081a951000a6880440a2850000401cf38004e81095400603300fc00383f98bc005458df140010088da690000548036080094900235880780800c5b51ef588024080036d009990808aaf863c003c081ab4f00077480020802a9d007e8080100807d030010e080e6d2bcd40046080007f071598803c08000d30d42b080540800e2f01a8c8802c0e94b00088,
  0x80138106d1d88004084be5300006080440516f800782753a8003408000e5029100800608018d706e3f480b01f1f9c001c5f7414001a28524800a03457980162080cb05000d7482d601fb18009c036cc0003808001c90617b0800c0802cb300a2988094080006b101c1080260be0119000004804208038c50031c08076335c94013408003a1005f3c8190080160f002bd48068030f7c00180802cb700200c80046f49d400420800191080024b053041000e080035f0091cc800c4550d40072080f7eb00440880fa080d2c7000144803616402800c8080026900ce4880d808000ef02f25880cc319df000340fe478018c080037300f2d0800e9e7784008a21ddc00048af3870001808004450478008004021ac80002d9288c0064080aabf00089480f8898afc005a02678800d008000c1040b7884a6080b8cd007db4803a032718003e0f5bf40004,
  0x81177f0037f880380abae801cc9caaa00038080058f029810805e080007f1cd9c4806e2005b80010478f3801800829c2d0002e88068080477d0026f880480800985121a38801e0635ec003c07e464026498417c0204116f44009acd8f6000020808d4100064c801008043eb00e7cc805002d49c000a08709d900007880180dea68005408a7c0500003080540815d8500055880260800ac10a184c800c07cfb400105d563400cc08000e30242f4803e05eeb000420207ec0046026520000ec715e404e608057d30042288006080016108004fd02b485001008005bf2b5e1c8048080954b0001bc803c11adbc004e0651a8000e07d0cc01a4080835d00ab6480045b085400180cfe3400740803f7d00050c8046080975b0042d8801e4f4b14000c0d88c4001e08001b17eef2880de08009070885e4800c0b9b7402540800a930015f48012,
  0x85404c00326661700022080286701812c80060800f470c29a080ea0d608c003c49308c006e08011393fe888804208011a106b87c80489130ac00b44cc9940018059cd402d41a1e94003808043cf000994805809695400060a16e80072080606b01038c806608002bd00a9688086080607300180482c29da298020c08023ef03a120807249a4ac004c1d343c0036020a78002008bdf6100008880420800be93061dc801e198c280016082ca8f0004148008080037102191c822808005270331b480160d2d8000240c64f8000c604c2000a2045ef4001208008dd002a788240020268024608005ad08006ad003f8500a83888cc003c08f4f0f00002480380803067008a04802e080010708d4c88050080249b008c788016c2a6cc00020805945001178805ac9db2c0012d5e6f00078083093700008080060800e7101717c8124085aa5b0001a48102,
  0x2740c003c7de4fc003a0801c2b001f38801a0800cf10152bc803c08002594d475480360801bf700d490807e0807255003cd480580800c07019674805008134350000d4802a08014e71d9410804e6064fc004206bab00028080df1f0025e08050040c00001e0815b4100085480b40803c110006ac804c2dc66c009e08025d90013a8803008020ab000b6882f805bc980054a96350001408004a912cb3880365f4194000601a350000408022310007988020080100f05c968804e034dec001e083472f0005308016080b8a5002c4c8018080a7d700aefc800608017d5026fe88008049fb800100800cb3003be88056802f3c00963ccda0001608020330007a481d6067f1803ee253b84001e084abd5000090801a63910c0046080360700ef70804a08000e9120d34802e0800035080006105dcc100420800bdd9315fc810808332590000cc81a4043194003217dc80008a08002cf06e96c804c,
  0xdb6128001c08001f31a1c60804a085eb7100029c81e008068e10003bc820e080022d020670806e08004b1003b74802208920210000308060021570013408000bf025d18802a080006708001af47282d0018b64fd400300e81a4000a080026b08004190178b1000c08001a56ee578804e0935c400064401f00006080842300081c80bc02672c001215c908003a0800ef90053f481b008000f1080010f032c1d00840800ae510784480c80cea6401ec02908c00e4081389500226c82d60ace50002808227d5000480801e655bcc001e263cb8003c1d091000542aeaa800da080245f004114802229d930000608002510800373011db500300819f39000a74805a08000ad6d61108006080210d002064809e08118800060813d1d001ab4801e08002dd1dda408060080555b0038808270080115f13afe0807008001df032640808a080013301041c819208089b90003488090081d61d0006d8815c08041ef028d10824008002a5093450803e,
  0x801bf7000e4c825a07c28802ee08008dd0c9ed4813208743b10000588006080a8fd000c2c802208011d707ac58807a04e3a4005208058d3007d7080060848f4008c0800f0d056564812608026ad0005c0803008003730aa1e080040945ae90000188030080015b1a7708800645cc24001803335400260804fcf00055080468dc2dc004e08019ab0012d880360e8644007e0b4c60005406fe88006c080299b03af2080840802c7704372880060800c310042e4803e56aa900028c3a500002a0801d69006024803c0805273000e9480020806e7701e35081840808f65004bd8804206a1c4000c3f5bec02780800935cbd904807802bed4027c0f0d1c013209e690b000010803a0806d270074dc8012080042703fe58806e02bb740036080013308c95080280801b730013e0809008001c1031e0080680800959005770802e08038c5007464802409cf00300000c80360800dab001020802a08073810034bc807a,
  0xa1b470002666349c00160803119000b28800c136560002c63087800360800fb3001bf4804c080c7bb0003cc80180802e39002cf4807e080004308001390946f900502665a800a00800409007728811c0617800088080e4010037b0805408028db0607f8802a071b44001a175840000c080048b511d68803a080150b0415148054943ca4004a0807a690006f8836a08001010800241046ee502f6027808001c0806b5f003d80801e0800a8b0065648006080044f0039d8803601bc6c001a0802f6f027fb8801074173800260950b400a608000832e42e0808c080b5802e8462b1800180801bd10038f8803a0800b2d00de6c804e080271905626880062ec29c0006072ba0006e03253c003cd1905c00400800905005ae4805ac7a77800362a6bac00365c87400066080c4cf00363c806808000351bbf148004081780d00011480260800dd52895108246080ac37001bd4801c,
  0xb03c0c0030491a34001c256f5c013a2c64400054101bd8005208022ed001fa48048a62e04003008004490bf9dc800e4339580018080279500b6c88006082b0af000074803a080006b291c488044080158f0045b0801e57e98c0004341a6c004408000f1080013901b885003a01b3f00168280000394b2e080260800e0900115480e8044f3403ea0801eef03e73082d608010c905f874800ed89368001c0817c8f0004b080260803d210004f4804009cf24002009953c0072122fc0007e081d5e500013c807e0719f800840800827d2b8c0801007cda00068080259d033050802e0800aab001e6c80182157cc000c080152b0ca73480381173bc005e1af2800056a417e4001e08003b3aa8778803649dd04017a080493700140883e4080032b01ff10808e0803ec90309e4801806d4f401e8084e9d9000284808a0832c001b00cc2200118,
  0x80134f0ea63080920894873000104801c05d4d4009851c214008a0801fd30b4d3081540c520800e602815c01960800b2d09615081280276a000301be440002209ec1c00420800581113ce8803211d02c015608cac8010e08023d50351c481bcb1457401f008010af1c0ee4800c18bb44003008004b126f304800202efe800065377340048080105100490c80304d3e3400220811989000af88074080002b080024122151100340800a63016ff88026091bbc0004080039708a2f480960800be13d3428806c080003507daf0801208008ef148c5c8006080025908006cd00ada10030080003d1c0080800c08255010007c8801a080058f01930c801c08084ef00024c80380ff9dc003a0800c31010e48808c0803e1d05cf0080461ac10c004416fbd4006438cd5400c208022e50ec32080280888429000090832a080392f00126c82fcc531ac0040082c14002a08001d32eda908032,
  0x1416a800026252040060b375bc000a044c40004209987df00000c801a08005295fd1888030b4498800cc3c6d90003008000e9080024b03c9b1003cae40e8005a17e5440072080452b006b20806c080269b01319880100804c1b017fb880180cb29800060800e7d0514a4802aa85d18006e419fec03060846f3d0000d08096089ed2f00002c807208001fdba99a0804c9edca800320954b2300003481da04ab10016e08003d1010b7c8022081002d000330801e08043a900249c803ed8db280028100003b23836880b604fce4002857300c001e08001510738f0806608005bf012d7480a80801a890020c48032080c77f002fb0803402afd8001208d7ad1000054807402d0f40016080094f0098d0810e080008b080016105d3cd0008037c3c017e080078b0044e880de08044a503da1c8132080102132965880180801e0b0670c8802a0359f40026082e68000c08041150475008028,
  0x380480078a606e8002e08065ff01410c8194080af7f0036dc803a097fe00078b800b00002083d90300013480420802c09052228801e04ea040084080a723000424804e177e0800780803ffd0011c8804c0f4e000024080015b0820c88026088275f00014c829e0b87d00122080134f00236c82e83013fc001c080983b000fb4801e080008308001c907d4d900360801619002ebc8006080305b0101d0806c081088b000498802a0800119029874802c03c4e400f60803f91013c408030080143b001f6080820801c4b0d66d480b602d9b0002a9c3634000c08001f7129acc805ab3179000ae08018770041748040ae8bec00207f4ecc0058077f64003008000490a1cac801807a3ac001202865000140808a23001498806c08558eb0000508046080075103ba24805c0e78cc019608174eb00216085ac080e0e3002238801e020a6c000208b0d2b000088804e080159b01142c800a,
  0x80022300bb2c80667c70b8012242e654030008065ad00334c804601b07800380800175017798801c08004b1061f208042234a5c0048080006104c374808c720c2c00ae0809bb7000b3881de08841fd00008480da08013c316b54880d0637bd8002402f7000036191184002c080549d0005ec802a0ecb8800240803143003020801c024378000c08060bb020490813808005513430e081f41f7978004808074dd0010d8823e080077948b63480aa08007c9008888806a0800cb90072cc804a6756500028082bf37000120800608957d300011480aa312e8000129e824c02621f3c9801820803029055fc4804c080dff3000cb4800e04e760000608dd7c001008006d919161c80e008009e379d3fc8040034434009808002b30221b4807cca299c00780af734001e0800eb10aa3a0808a080079db47bcc804877e7ac000802315c008408066e301d464804e,
  0x80b37d00030080fe0811a1f001d8c818608002cf2e5fe8803a0800049080006b076c150014080094f02dadc8034c10e9c00121dd2100032205d1400dc0802419020184814c01c79c0222080491f002de8801e2b7e1c001608000b501db508026080098905ba2481187b86f4009030446401c82aea9c000c0264e40002d9c19800063c149c00420ce828007208025d903270480340800469213dec8036080328d03afe0801206a5240276d4e4100114859ab8002008717170000c8801805b2f80112ab3c6c007a7bcfa0007808018c106dd30801202110c00420a506802100a75d8014a08001cd08001f701b13d0066042c58004e080028d006064800c37e72400a0081b8db000144802408001a508001c1111e9500200275e4001208005c9010018808408b22000060920be3000034800a0800593002ac0800c080099b0026e8806808017f5002368809a,
  0x8013eb001b10810208100730005b4806408002ab0056f48018386d54000e081cb9b0000e88024080010f90be70802408008598e2358816208014cb02f4bc8072854740002a080062b1ccd0c837c0802a2f000c2480147e242c000c17c534004c0800f470a0c44805a0800e95004c688012118f4400141e6dfc00f00b58ac00606410440036029290006a080637d008ba4801e6c1800003c0905e8004296a3d400200800ed50b9f2c80460511c804680800c83101418803208001150b372c814422d14c001e0801b3b0109408028080183b283b308090050a90003206e5cc008e08001af06f27080de080008b08000d301be650060087da3d00014480fe081a7590001a8812c08379d5000080800a081affb000444801e080037301bbd080080808c470006e08016ad394c004208003e5024ff080b60441ec02c8080007f08005d103c87d001e4323d8005a08013ff000d448026080013d083e28801c,
  0x801e070b6494807e68e2f80030080064d02fc6880100800185080031d0160c90006019b0c00d8761f4c001408002cf00961480540aa9a400041e7344003e10736800120701e4002e080013900b7188006082848700012c800e0800a390230c0800a0ecde4001a080004308000e30456290084b13b3002624b8cac01020822c2d0002588062088e6df000034803602229802462f6f74004e0801e6d0089b08372080823300184480120ed8a800060818883001544805e08012d100ed008048082004d0001508012d44264005a0afc9800803ab1780040036798006008031db00598880b692834c0024080034702baa48052040b00004a08000e5020504800a080095f0125888006080011501f82480ea3655c80024080003b053d90803e082793d0000748060082b19300007c815a0811fb300024080060a4484006608260a1000b88806c294690003604c5e401ca,
  0x80d93900035c80a20834b710000b880820800101021c6c80500805c4700674c8210080817d0009748346023928000608197cf0000e4801e03243000080291e0005808df90002a080006108000e9033565005608da10000408041bf0492d8801a0816ba10009bc800c0807d1d00260c8004365e440024223314002c080063d438a4c805a0806ddb0012808118835cb00050361e5002fe06093c001e0647580044082d50000ada36640150080383500060c800e089a02b0000208004080222b00e2f880205cd148001c080164501d5e0805003cb000088080181d00fb1080060802719002dcc8074080422f042a7c801801d32c00100806221009f2480c2080101f00702880060800c2f006d9c808a08006550080a880420485a402bc05b4c4010434daa400a00800db70b3724805a0800f3105d8d08042083ae190001a482a0124aac00ba08001b7079008800e0850bc100007c8024,
  0x80023b080038f00c35900101a6c28002c3ce95000160229d4006608416650004c8802408014e7002130801e08097b7007794800608006790380e8804208001150800481036dbd0036080513501e0488338462f2803400800359007b4880480913f81000018801a517d0c001e08288850001a8800a0800cbb17b944809807c31c000408005b306824480360800089080055101bcf1001a0ab0440004080110501a03480780820c710000cc800e02b828000617a8b4001808435b90004e480460800527013800802008000b5033d40802e5915dc004a4543d0010022c950037e0800b477d2b3c808a04584000a80dbe70004e04bfcc001a08009ad30436080a8080bee5006610802a083c43700016480280808077000f6c80260800f43017360809608001bb0401ec808a0804789000820800c04e42800e208026810a257c80180295d400020805b4900691080ba080af6d000d84804e0800359089600802208002573f500480f8,
  0x80058f0172bc801494dbdc002e0801777016c08806c080003508001eb095d01006c3d9ed8000e6de2a4001e0376d000f4080074b0051a880385199980012080658d01b7e4801e082b4e30000688048b79b08000a08001c109b5ec80ba080018dcd7d00849a0cb22400160439e0002c404758000608001b1230e4c80480810d3f001924800c06a6b4002208072d900a710800203749c003a080051b049c98812c0804297000480804208044ab0004d480560827bbd0007308036019fac00b820706c005c451fb4010211e058019008059e3000588807e464d3c0030039744006c14efec016a0803437011750847e2e97ac00bc0819993000424802a5875d8001608809ed0000fc8072080121d00ad28802a04ead400809b26cc00060800b6f04ef28802e161dcc0014d6f39400180c7b1ef000004807e080363705e768824658d60c00ba,
  0x80183509cef081a8032e200012d28b5c0056080078d168650801008004e1010290802608005ad016e94806402c96400d425634c01260801085158848806403efa000cc081282d00094882b80800df300fd08808c0874400036080020900f23c804e080ede50001b8802a0c8414008236bb2001c408011c301ed28806a080010d02ccf4803e080ae9d0005d88028080015104762880440800233080060d0086b1003626b23400ee10ae3800de08032b300348c80e0080187d0050e4800c048e2c0040132f9c002c0ed604002e080164f000c60812608004ff02c24480fc0371f4007a03f9b8000608004d512b284802e06780000b008009a300ffa0802a08013f30513ac805808000674531d48002461f78004602fe440062146d88001217f56400420eff200064080033703646880680801231010828805e0574bc02d862da7c03700f10a40030,
  0x809a8b00f97880420834901000114802a03ae30008c593878000a149394000e33d2280028032f88002cc5d1c000160804e4f00297c805a0801d7508f16081ec183108006e0800125049b7c801208001fd0309f880dc08010b1006bd0805c0a41980222085ae9300003480160808785000348803008000b54aecf8805008005bf00f1a881920800a8b002c748378082beef0005fc805a08018a70224e0800a9e3b8c000608483dd000240801a0800e950c655c8018085ac83000164802e08011ab08778080180803bf50070b0807808002e30128a080140b81d80028080002f39b478801e142e9c000610000e506a4a0803c0804549011508801208006fb00516c803c08002a508d60c80e011dfc400460800607011ac080840800dbd0288d8803c2b07400042080585501f284802c3e77ac018a0800151080021d0291f100863687a4003a0810b9500195081400801273009290803a145df4001e0551a00098,
  0x8003c702c124800c4f7d2400620236c0002203713400140484b4001e4e19b8002e10284c003608039e5010a70804456e4d800649e1d80008008001f3040b8082080d8ab0017c08001078037b8802408027e3000a1080282a73e0004e08110810015b480c0085cba90001bc800808001371e886c806ad12920007a080319f00b0a4800c080165500392c808a0800f4d004c40819038d7e000c608001b106c06c8060331af400241149b4008c080028d11dcbc801c4db62c00f002750400144b4c0c003c0803b7b0095548016081f8250000f08002080019110faec801c08014cb00b8748068080257301293480c6083f6fd000038824009f45fd000008802e94effc01163eaeb00150081889500011082d40800095080064703f9d900f20277fc001c56ee0c006c08001cd013fec802c48cb24003c0800335010ec4806a08000b301d1f0805008000c5018d308034,
  0x8003370c2124803008a154b00009c803208036b9000538801e02fee4004c243b4c00680918eb9000034801c0920d3700003c80c0080102b003d14807e01c6e0000e051134006c2d63c400720800641002f9880100800935208a2880e608037a304f63c80be0802c9f006ea081b27fbdc4000a08043ed023ec8847cd9d990003a0800b477a1d2c804428775c0018bdc67c001608017a509844880080802af1000658800a0841ef70002dc807402f4c400960b1fe0002e0800b6f1536cc8036080008310afe8800c0816fc700078080260800fb500124c8034080dc31000294804801c3740014080045d0276bc804c0800f17029d8480a401b4fc003a080009d0b2d4080669abccc008c93352c013602223003f8080001d080006b196a81000a080220f000fe480d801b26403620801ad5000e38801e08007371d87ec80780800107235a8c801208006650134a8803c08012df009950800608caeb90000348004,
  0xc0b0c000a208011c302146480f60800dff0e2730800a080025108002ab0188c5001a080194902b9488006080325903c104800a08157e5001068800c08008f5919b3080f0080038b004050802a04d7fc00060800e590d917080361f146c0014080624b020f0c804e080037700a8a0804208008830db07c804c0944f400a8081fddb0004d480422db850002c0800f173d9558801c0800c41322260808a05ac84000e0803aa5003010803405ff88002408052c70003c080120809c5f004d64802013539400340ad8d4006608006a1a1e8188018044c58002c1bf7a0003a023fdc000c0800dbd05022c802a08000f14092c0801e0808351007674804205370000c673b33c02a0080c57700029480da084eadf000080800a0800281017934856a0801eef019ba8818608001a3031a64800e72abd000360ff99400287a988c0008080006b16c27c8054080326f001c3c8064081c693000eac803285fab0000a,
  0x28f50005c08028df000b7884ea03eb5c002c080d5310001ac801e081dcad000770802201f3a400540829c0f00009c8044047b6c002a061718000c0806ebf003350807c080010f032fb8802c7b158000280801073002370804814cca0008a080b46b00098480201d0c9c001c080111503098480de0f8508022a237514000a9951f0001a04767400e208001510405d8808cb7a520044e08151bd00248480da08014990256708034080078b3295688060019c98002a0d2bf4001809000d9000054804a08017f50052f0800a084bdf3000054800c09d044000808009f5063c6480b4080469d01f08480720cdd68001210131400340800af3036dd480bc08070ab0006f4809008332290000ac801c08004816894cc80a20804bf7001b18800606b454000e03fd00015408008ef0627188038b87ba80076080010d09f8ac801e0617400060080025f0cd8008560,
  0x802e39024c58801c080644301b3f0804a16c784000a772e18002c58a9f0007202081c001047c39403360800097455e20813e08137d5000234805008a695d000034802208001c90bac00803c080f7510003d88012081e575001914801413abb400481b320c00060803161022ca0804c09c13800085bb02800dc080013929d54080260801e490039bc800c4e3724004e0801b410a514080180d0fd0038220f1b40062080220305499880580810aff0001c8804a0802eeb09692c801e0856f110000b8812a12aaac009e0810c69001208800610238c003a2f7528003e55430c00ae08080bd0010608010226440003670e90c00061fe13800ea0879dad000054802c72cdf4002e08328910000c0800608db7c0074080032b07d3fc8064058c8c003ec99f5801ba44b3a401b254aed0004c5be6d800122770bc0012,
  0x80958f00059c83fa0802b3f01c200801e080263f000b048050080276b00350c8058080422f02372480420803dab02385080060826b850000b4800808015290058b48034830a540014ca6cb4008208006a15f6040805008005c9015d608040080552701e420800e10201c0078080854f000394800a080018504440080061227cc000e0ddc080024045b3000360224b4009a50dab001820801e0b11d46c82bc4349f40036080101f000fd880024121440024080d5970003d4801290d318004001e97800ec15e2400112081bceb00015c81ce08011810013808008060df0004e08130eb0008fc802a0800ddb006980806a08000590800359092e5d002a080370306c138803e080006108001252ac645004c54b2ec000e05c2b80094080031d30fc0080960800e6b11ac2480a42449cc009c080025f17ba2481c01a1e3401320245d0002c0801a3f0323788084080038b004510804e080013d01015c8036,
  0x28a3c023e178b00009208cde43000064805808026ad03a65c803213e57800100577f8004a0800f7f097e2c80480801bd90616fc8084037964008a69804800faa10b44013e4704d8015e0cbf74001008016bd006da48012047ad800020eb55c00b80451ec0006080247903ddb8803238cbcc010008002ab01ba448080081224d0000d480ae0818780462080d51f0059e480820803f5902a0f0806c080259702dcd880080539a8002a08008f5001b048034080872b002a0c805602cce00036046d6c000a04c560001297d4240006067cb0002a08003a90115bc808c16abac007c080008914493c80ce6410900022080085f0b3c34806e08000b3080031d02473100060ecf2c0028080052f00e4fc80780802b3300722481b60804531000588825a2160c4008a34eeb0005208004eb22077c803608004c12e71c0802408004e12f0aa88002,
  0x52f24008e080092b00694880080803dc900b638802e080085100789c803e08000add891908004080b2130068588054035fa00066c49adc03c20857f65000070833c028ca80096080046304991c80528908f80002031c64006009de8190000148022080029500d38080320837def00007480102c6514001208006fb011fe880d4080013d067070805e58392c00ae08030e5036cd880c205f684000c080dd870002b4806a924d980026080078b6c6d04804c08001b708001f300ad65003608021dd0c4db88002080004f08000670c236d0030a5d04c0034086d6c0378276da400c20d75b80088031428004a08069170002a4801608005e705dd38804e080155f0048b483020801c2700e078800605588c002807a064004809270c002c4e4bbc003609f50800041c34d0017a080033b71e1ac80320800665005708802a11b24c004808d49c003c082e59d00005c8060,
  0xb9fc780088080283104df2880d80800c9500d368845008057d30005e880620800edb00277c802808019a30f54e4804e080035f1d8c38801808017b9058008803808051df000488803608943bb00001c80b4082b77700056c80120808ce9003ce080280800097038850801a024a6c002a02bb88018abe0d64005488044c00b4337c5c001a08a8b000061c44a400120803be3001780800a022e540038da041400900800ae5006e54802e0805617013680800608002d719af6480500807fb5000d34821a0801421012720849e6a971c002a08013d921d8f080020803c4300079c804e0803a87055db0800c02d9c8007c027ae0000e0807a9b00043c800c0801efd0144bc801c0800b2301491c801a08025930009408046481dac00aa16ee60000608d214014a1d5540001008004691793a0800e34316c009608207df0000888010080037100ceb8802a08015c5000c2480804622240048,
  0x8024f50063048010020094001818c6fc001208005db0106e08002080112d00307c802401c55c00040a683c00187cd9ac000c083f1df00003c805a080116f01bd50807813dee000aa08aa12f00008c801808193db000a7c80103df464000808031c30034dc8162044938000a1173fc000808000b308000b56903d50004080157d0022a4802408020e3017cdc808a0800b6f004b6080380e63300010084ca410002d081d00802b7b001d5081080800971005920813c0802f57000e5880420213cc00900827adb000aa480ae080857b004a588156080198104dc4c81201ca61c00740801f4900256480e202a2100026bbb3d40022080169f000cc081b001e7e000420822c850004ec8002038fc8000c080007103fc40801e080841300a114806402453400144b670400540a09340010080092f045744801e0819a93000150801a08003b302867c803001cb8c0018082171b0008a48222,
  0x497c0005e0800a7b0028a480aa6dca50019c08062e9000258806801973800240800e4b0226a08040080035902c22080500805a1700b8408094299ad801141143300072106b6c000c0219cc00920800fd90057d0801208466f300005c801e7a4050002e0800281008334801e08006d30033488018037bd8000205493400ea081dabb0015d080b89b952001ce080060d007134806c4266540276080000b330c0080a20800cb3002814806c080025f007914803eb434a800b402a800004e09bf0c0036080e6210001d880240800cb9004a5080540458380006080011501c5ec800a08089ef00022880e0080067f048b7880fc0317f0008a8ac70400d20800119031238800c3fc3e0001c01d478002408017cb001da0801818a1d0003c10219800326ec37401602be39c031406367c03be080025f10bf30800c2d71580002,
  0x210c1c022e1b140800225d396c007e069d98002c080220901e4a080240679a800040804a5d03fd50803c0800641698bc880306198a8000c0ee6e0006e05e7b400a60800a3d0016f8802608015490119b480060802ec10769a08036560a4400340800c9d005e7481920801279001758803260a67c00a606103800020800233027344800408912400600807879000564805c08001910609ac806a08010c12a5a608060080011b08001bb0c82e1004407ee3803300b8eb8001012c918003c247320003201e1dc009a1a9f58002c080157d001a508006080e01700014c803c080093500322c80542fc08c003436a5fc00d2050508002c08029ed02fa2080646f3078014c10e50000a0b2c14000680801849000e30801c080015b080028d04b739400608026cb04f91480f2080e2bb0001b880fa0800bdd1438a482ee0a633800d4080227300a4f08048,
  0x3f8db4001e081276300055880de08060df01d25c80ea08035b703d5788020080f7730004d880d0034f3801da08000e30169d4808a023370002c080582d007d988040081daa30001088096080c03b005afc806014a3cc00140832923000304801802c4f40004083f1750002ac8132080128f0135a88056080028100725c81d235fef801c208905d700003c808008128e1000bec8018080064942fdb4801e0831cab00059880240810c790002208036081f4400a08ebfb40174028d04000ec03a9000180800139080044500d581000c02142801de0800d3d0015fc806e087f543000110820e33c6e40014023174003c0a8f640010080812f00027c800e08025f9028288802a0321a4000a183990000c05ce98001208001a3080037102ca250062c0ca30002408001eb254098817a080008b033e2c8030080013910efdc837008000e30232bc800cb0be9c0080989d4c003604c690004e,
  0x3f0000030808000e902a11080120822d6b00007c802408025cd000c14800c080302900b02c80280800e57130d94801e0802285002b20808046efa0002408005ad23d7d8802208095bd003b1c802408003b90c4e0c80542330c400cc08009ad22221c80de0800013100650801a080243d00440c803a080d3a5003198801a022afc009c0800c7302d2e48030036104009c77f87c008a0804adb0056b080fc082fc710001a8807e8ab36c001c4d81dc00240800313014f4c804208007b501e2588048080006b028068804213f02c00a20d9800014a0802f090004ec83ec0805a11025b1c80463cb7a80068080b639000f6880480800a21001e28802808000591eb74880500800e8724ba08807c039cc000120801ead0208bc811606be9001ec0a3e98007e08099290093c48006080013710a0b080a80801511000ec080300866f470000a08016080139104b8c4800c03ea3c0024080006d2806a4802c1552cc010c,
  0x95148300001c815a08269800f60803079080bec8036080006b027000812603e76c001e0808b13002b688014080b1d3009c50804802fbc00094080060d01c008805c080683b005320800c0800ae709c7a8802a08008833c944c80100666fc004a080003b080007f19c341007208ecae300002c8016080017b125430803e0802e1f0879dc807808028670092748154081a0a7001aac826a08000f15cd43885a005b2480084164280004226d7bc006e2029a0000a0814435000c248074080062b002c2c8018080238f01c24c800439b2a4003e038d50001c0800ad90020b8801208004bd18d56c80a4080222b001ffc800408004a308006230045e500020314c0001808002590bc8108054138c0800483b1c08000c05c3c0001e0800d01005f0c802e4e2aa8003e6b79ac005408039eb0017ec80040802f110167f4806e0800a390090a0806a46575c00680cb45c00846bedec00463801a803b4,
  0x8002b33b65a4807e08002ab1774b0842c080221b00568880147aa190004c1d200800a8080312d0051d880320800a9300c524804208039b3000b0080ae5d50a4002e02971800368efca4000c4919940060046974003c255b34002a104538001e037fec00200eb7fc00240803a1303235c806666908800068c449c002a7b36080030daec580004536be0005a0814c75002034814a080b713003198821cbfd72001864458b402960819dd700009880180800295322a7880b4082be5f0000d0801e023abc00780800af3073d14807808016c30bf43480220800565009870800c54b448001805bea80092080b71d00562481120800f0d001260800c083ae1f000438802a0800eb100345c801208007cd2f76f0802008075a7006010801c08007d3007008804a1dc2c400881f0f2c005c0b314c0102080ae67006b0881ea1a499c01ac,
  0x800f1706dfd88022081799f0011dc80123b2440009203125c00240810cb700227c80060800167b984f88046080040f004a4c8036080044f770af0813e063c3c03300807dbd000c2480ea0a752000080800c9d00401080220813987001b84801408204890009d48090061a0c002e08b02df000018800e08000ef3be06c802208013ff02c86880740800fef5279e0809008009770022c0803029e1e0000c0c5d88002a0cbb0c0012439fd000648c3e98003202a754006008896d100007c83940801a210381cc8092136118005e080689f0020c480380808023000d34800a080046300b388800e0804c5700031c8012942358001608013ed017d9c800608000a708000e50c31e102600800167061e208010026b8000380801a2f003250801e3d70fc009604b7a80036080a9fd00050c818c10a39c000a53241000080cca00005a046e64005e08509090001b0806c08007511ea2a88036,
  0x80096b01ad80802accd81400c6080028d080033b0105a10064080692f0004688002080045d03fdcc80520800335021270806c08003c702c358803e4b68b400880801d390ff42c81440803a1f00668480600800607021dbc828e469bd8015202a0bc014e080d40f0028388062322b2c0064080047f06e814815c03d8240032081057300028080284f94d000440802c410515c88018080135d03b3c8801e08006bbcbe2dc803a034b48008c08005e70345d080c604861c010069b85c00f80859dbb0001c4800c169b5c009c330acc0034103e9c002a20f718005403b280047023dd600004080013d080028100f1f9000208000f1534f1c801608029e904d268806e01addc001c08008a501962c80a2349350000c14c9e802521595c400f00805a1f002a84806808021c1005d7c800679d618002a0818cdf0000dc80180800b8d063a048024080008b998aa4804852e904008a,
  0x8c6e0900003c81b00800a3d043eb4800c080006502bbe485a608013f30334c8802608191b9000284802a0800557010108801e0800f4d01133c806c08016b5002444805a080d3690010c0802a02acec001c080028751f8f4812e080af4f00921880300837c8000a0800089080013d165985004a0f7750004801cf40002408004431159b8800c0804c93001de0800608026290094648022524c10001416a158002809ac08004408052db003c50807c0b9f88000e6ab64c000608019990028308058080188f02c7c080060458f4008434ec8400680801a230356cc802208001df144138802c08021c702a7c0800c08032b304b808800a080e287000aec801a1460e000e4086c263000038809a083b6bf0000fc820408153910002c4801408008f908d3ac837c03e3dc01a60802aeb00fe50808a0801c7306ec6c80a0214fbc000e0800b9b0c0280804609362400260819f7f00008880e8080303b004de88006080009708000c77873150026,
  0x80002f0c0378802a080035b1097648020113ee4003a069cc0001a081808b00012480b448cc140010080bce100131480b062eea40154499a94016a0837ee50000688006080317302a164804029865c00b40820345000c0c80f608003d765ce9880fc08005030035708008083936700004080e8080164f19f23080140d8ce800360617fc01c60800d0f03003081ec01d44800480800cb36b0448803e080149f000b1480c60e9e60001e01a3b4007e020528002a08e3c77000064804032a06c00ea0800d8509a20080380802b97003550806a08001eb080022300e75500260218b0009008045ad000850801232698c000c736894001e08012c1001468808e080023b04dc7c806e502e2000600801b5908ba6080181b81100030080207d01cc70800a08005bf0354cc80600410f4000e08001a5599060801694a9ac003208000df02d6b080a00945c3900003080da2e1f240058,
  0x3089400ae08002c5045f18800e080c2a7000e2c80c60800b930115d0803c0801f6701763880be0801e13086ed480081f8eb4000a108b88000208026590075bc803a0801a6b047940800cd8d8a800500f2be8008a0ac38401b4080009d080040709729d024e080dde70006d082ac0800137033028800c01c480004e0be6d9d000004803c15df34000401e894001e0800e7d00dc38801208090070007bc80320847869000460800a307e2400a4080159b3275fc80280800119012fb4801e30e3b8006c248520003808013072d02f0802808005651a526080200805e39000be0805e080476f020ff48012080045d03f30081345d5ae8006445051000a808f88003568780e401d2080013d08001e702475102340800517d1fe08808a080033d006cfc80e604b98800a208003d706ef6c8006080d23b000778800a6d8c84006e080008b0f3e1880240d28e0003c081c19b000f08800608058d500bf54800a,
  0x800e590b884c8028080acbd00489c8050193154004858c21c005207f0b00030b510d0000c0800347016ab8803c08019ab0341a0800611e07401800800047188a0c845c44034c000208003050800943004b29001c080040704ce6080420800dc900e634806e140a8000a02472c002400803bcb06a2c0804808178af0027f0801a088d92500004c800c08034550135ec803c08018c11de37c8052080321500ffa880020801c4b004694800a08b84bd000030804e03660c00262458d80022180000b5272d4808c04a62c005a02e3480030138e78007e3eb754000a08000ef08003fd0253f9002a080d925000e4c80683f98a40036059e28006a08a3099000024809c0800301021c3c830e08022e50035b083580805e8b01d82080a408059ff00ec98803408025f7009a508044080040701a49880a8093d28005a0803e41004d4480ac0236640074646084003c1452a40046031b600006,
  0x2ab88001e080015b01e0cc805a193a580042211824005a02a960007836c51003240ab9d802d013ace8036605898c003808008f907ef448024508f34000c8d49ac003c08028bb00752c8048190dcc000a2e57b000300800463049590802671686c00343249e40056036710002a0802159001cfc800468a38400242bf9bc004a080357d00baf880181d7508000c0801f9900b45080e4080017f01a19880b82abaa800260800b8d0045c480040f1f7400500800751004a6c806a080119b0011d0800e203d0401d408000c103789481ba08013450042a880e0080093506ce788088080018505ffe8801208045f7025fec80440f0d340096080066503bbf080360835371000544802408020ab00233c83360801885130390806a09d3d400060a54500050265010001c0b5c6800242a5250000e080e35f0026bc8060,
  0x8034910037a8802e0800c2507c254803c08029650035ac805418125400360800101080024b03e7010006080089b0556ec801e022668000882f9280082080f017001c14800608408fb00004880720800f67015294801408007db809e9c80061df7800070080003b080059307b661012008ef2000060800463018d14802408003a907c9d48078084aea90000b48080a3777c0034080002909c234802c51ed640060085eaa500006482760839ab100037083ca6d90d400f8209c7400364b02c0000a08006850032c4807875540c00240a0a940006080642b010938805408018b30048c0807e0827fcd00062480c20800b23002ec080240488480004080cd15005fd0801a5e489400547b827c00280824415000fe480922b2020003608011590460fc806028489c002e0803d1f000438800c02ca000006080017f02220c800e07a72800241f7b30000aab10140020080062b2e96cc803a,
  0x1b158000580e58300122080096b059614805e1dfaf0004a31fcfc00280800d2b00450c80920801df50049188046081268b000c8480420808441004b78801408006d353cd7080120801223000dc480060214600012080371b00088c804e0a10e000525bf86c05e80800425003744817c1ef224001c080245f003abc803c0453fc00d4083d4470000a4804202da28001e08001370519148018080038b0a1f6c802201990800500800293149f08800c080002908000351072f10034071ce8000802316800a0080013d01abf8802c0aa12000f608099cd00b23480222cfdf000080800175234ca0801608014d5000d748006080189d19f0c88018233bf800249a263000aa72115400760eceb0001a080064100377c808a08124cf000658834e7a19a4042654b780004066a2000030169da0001e0805b010072e48020205b64000a8a91b00014,
  0x810321000fb4803006cbdc00020802e1f0011a8800a080ac15005d8480120809f7700063080180803f67000540800c08002b301b048803c362cd00042081cd2d000924805a0803445000708802608a199500001c80520810b5b002148803c08000a70a8ed0800e080348100784c800a089b1ad000060801a051fa4001c0a573e700000c80060800529006c188036d347cc002a08048e50444a882060800119080013d025afd017808017b3107c1c82903248bc0034081f30300033c802408002650094a48018153744041a6e2458007e08052db0057b480240801f8500b5ec8008497aac0012495200005408064c7003e988012094bd40012bc5d900030043610005208004c1017afc80200800fd304f99c800c13a53c0004135c3c0074080aa8300046c822c10001750cef0482c4083356b0000548002b6b2a000a2099884004e080352d000500801808272f30004d0802e0805b2b0152ac801801db740062,
  0x892c27000064801e021610002209d614004e080191500d9b0801a0805b67007024805e080139d00b460800290a61c006c25ca0c007e0803bb704313880f0a92e98006a4d856c03ce08009890d035881da03f484009c080ecd7000b0c80ae08006fb095d50806a08011830358bc809c080007f0800151163e6d00180cfa2c003c080564b00cc0c8002880928001cc0204000180800ac1001b908044085fe39000028801e080108500e1dc801c08000674bd4dc800208000e3075170804621e3dc005408000bf1e58ec8072080003506be08804808184f300043880362584d4004e08000a7021120804e0801bd7000ce480ae3d4058005695d54400461000011af1c70802001ab9000301b98b000ea8f53e4006a08000bf01dbc8802a3be83c008a0802ba3006180825ab9fc8c06f606e2a0004e2aeb2400061d9b2800040804c1b01f3508008080152b003020800a,
  0x800e350b007c821c0800115080015b01692d0002080a8c1000340802e01d91c00380803c53010bf4800405718c000e0f8410002a5a15d4003a01e378000c2c235000960842dc00a44406840018220264002e046470000e08042b50004fc80349732b4004a080046301ec38811808001df0a34b8811c0f8710011e08000f1080010106a95d000e0ec64800669935bc00065b66c0001e082746f00008c803c08003d1007774845a9102d80006080028708640c80360800a3900dfe080600803f370041a0800e080109101157c80104688f400020ec8a0003a05939400620b36f8003c19bf10001008002a1040a70801e68b044001208070cf013d70806008006fd01c8308368080016700bae080580803307002a9080480b1120002008de600046124e0c00a208022a30f28b080240800dd3002058805008027b90f3f98801231c4a4000c,
  0x2a9e0004808029c3005e70805808002ab0800329013921005c08007cf02106880160801b6501140c805409f761700000c80480800c890a14b480f0080024b0662c4805c0256e4004e2bc730005e17538c0284088257f0000c4818a1953d8009808014e30f67d8802808006c5105438804e080d3c000608000531b8250805c083327d000398803408001af017af0801a080073700533c8066ad48f0009a06b8a4001e0813c00026081a61d0004e4811a05b940019e081202b00068c828c083220f0000b4804a5ca568005e08006411762ec8024a95594004a08086d70002c0804008005290234c080b67340a4003c2126d4013e1164200118080616f01e81080f0080060701dc70803c08035dd001968801a492b24000c080188502a134800c08052150168c48012080d50d00505080a8105c8000168d5acc00d208197bf000a50801232a9cc004804e69c03667c2450005a,
  0x808fd5001258835a448c84017228adc0000e08008e100ce3c807c2df9cc003c080040914c73c800272b9b0000a12276c00300804ee9002bbc800c08003d700df5c80ea08058ff0006f08012081a5eb00054c80c0084a58b000204800e14f110002e1a07540018080c8a1000a44801e16f218002001d498002a91216c009c080102514d604831c08044bd00081c8050047f9c001048c27c006608fcaf10000188032080539900ccdc817e39e4d80324148b9001c4080007f25eb08804636d6d4004a06ce18000608007ed06c3a4803408ad12300009c803c080298f000b1c803ea3a78000ba1a6e54000a080bacb001c988066169e84006208007e15b4ac88018083cc4700005880282ad008002c0800a9731e91080ea08020b10007ac802a147e98003a0802c09000ad4810a08024cb005da08034612c18006608018eb03d2cc823c02719c01aa,
  0x80013908001a3011a81023e0805449033b4c804a08015291c9bb080040f7fc8003c0d21b00014b0040800a801ea78002a0804e3500083c80100803e2f002604800e088e6a900005880422545fc00540814ca700127c8058080741b000c6c80b670232000de1aee34001c080099b1417bc801247fbf800182632680074080051b01ecd080160ac68c01e05493e401b01b2fac0032080857b00a0c0809003376001cc0804d2f0030d883ce08005650800577007e4d0006960020001659d0e4000c08002f901e41480600837e110002ac800c15246c004a080c9b5002dd080540824cf10003c88018049918005a02972c00160b7378006208372b90006ac811408057b5007c1c8022be4fb80008080546b005c088070079e480012a64c9400201e8ecc006c08000d305788c813e080446f04d66080340a67e8005a0234240260a06bd40036,
  0x63b88001808004c7080050b002ec9004406e0500028080ee0f0001e080260ebc540054080c92f0007848024019bac0006080263500113880280800445004938809e03af9401fed36a50018c080911300071881aa0d9f9c013211800002a65e428400aea53988001c34eae0002c0800a9900df58803a0801d3f001f14801a080392901a4e08046232ac4001e0800cc703f3a88018091dbdd000018800646a46c0006080847700369080065836bc001e8e933800300801eef031a28805cb5e050000a080006b0a8ad4808c0800047080010122228503220800b6f009e408002080a2d10002ec80280804729000fe4819e04809000a20800061080009dc77e1500e008002f904046c8018a4b64c0034080c7fd00099c80200833d39000844800c089f24d00001c80220232c800144d17d0002e09fa8c006241ac7001540200b8019202598c00aa43fe7001c8,
  0x2910bc0058c2382c0006171a680038080db1d00039880b4081aed30006e08018028d50004e10000ef21cc8c80480dfc3400d20e4760007c0800029080065b067a5907f8cb5d88003203b8ac00220800c9d00783080080800101938b4080400805d0b023340800808000d308004450297d1005a099be40024049564000a084a0d1000060808c0b3a8f50000088078080044f0254d880240dc97000100804c5500dc50803e042f64001008018551340c480489b7f6c009608008f50060188002083b73d000364803a0b09a0000e9f3554001e0806fa30009f8802808002dd2cf9b880120800449c22efc80d20f897000240800c0b002d4881621782b403de5816b8013206bcac0014081381d000734803608203db000290803a080026b022d9481ce0806ac1001b60811608096fb00b2ac803c081689d0003ac800c0892fb1000044800c2ae77c002e0276f0008a01995c005a,
  0x8000bf080017b256495017a080c2d50001c881bc173e2003842209f80014080276b047ad0804e01aa2c0022079710018c04eb88000e16e334003c50f77c002e5d4d28002608016e50016fc80286c14940050549e0c00548ff6e4001e08013ed003e1880120801ee30011e4803c096064007808088850019dc806c080016f10117c800a084ba25000030807adabc0401120745c8019a081a3b100014c8022080224b000720800e029a440010124434000e08038470007d88024b5f8800028080273509bb508032080032901891c801e06a57000dc08024af00de4880902ba74800500dc0b80286130e24030608011d102640080320801b91000ac4806608046f904bef0800a0800bc308a114808c0860440006080026ba838d88034080092502e4d080080275600004080009d08001fd01a2f9003c1e7c20000608016b50d9fbc8008080150b0061048048,
  0x83cef50000fc81bc0800755002d5484fe08001330800337024b5900125d28ec0006080017f0a3008800e0800e6b02479c80640801ec100132c80060801b411821d880060895cad0000b4800e02d7100006080384b02da3c80340800de700141c802a026c8800301121880048081123f0006788044081ead3000130800c03b7280072116b040006080b3270017c880cc08077d50003b0800608001510b1c5c800608052e500101880b80805093001e48801a2ac25401980800d790014ec85ca08007790034d080180c1240001c08001c91721e88048080043f259bd88026721cfc00f6080025908f440811408004fd005518800a080042500ec4c800e039f880018080df55002998802808009d90016988042080040f01491c801a0800335007010800408003d13909a88066183e04003e0943f5f000020804c08008bd00a038800e0327ec00782ff974007e0deac0017e0802309083e14800c0692f40012080100f031128801e,
  0x80023b0086f0805808027d1029fa08050080084102c800802801fe90009e081d1c5000884800a08014990c26a0802008006d9004ea0806a0a6e54d00000c80b6081e1cd000fa08120c3bd20006608fc947000014808e08002a1065118804e091d8db00003c80506a04b40066080e575001cf080340803c11000a08802c0800c6d0c36b0851008131ed0002908022081abe10002ac809c644514003004ccbc003c0803605011874802a08000b308001d309a2490080176db8008e080af570097748030048b7c0006076c2000b63ffbec0022080002b11bd10800608002f5080033d013f75003608001390f46988072080035500f0fc802c0807fcd00050c80161a11b000140461a800247923e0003a0800d8500a1c4803608001190465c0800208001e700f78480f0081ba25000bfc803a081c30f000e28806c33b490003e1c743400b2c05fd0003c0223080036080029504fa348044082e1ef00048480963aa9980286,
  0xb327c0016080106902dfa8803e0d8664004208b448001c0802b33070fb080ba080ae8f001b9c81fe08082d5000240822a090037300004c80e80800371008b74802c05f324001208b231500002080420802e1f02e2c4800a08003f10050888072165d74002008083b10047b4802208ef3ed00006080380814d0b0001108006178e8c001226050000280800d2d096ed080ec058ca800780800b51021238801e04749400220263e8005065fc08005e081af8f001ecc8020080052f06565c80041eacec00028e4cc00012080a6cd0009d4826806b1e401340800f9502432c803a01b5d00036080496d0020f480ea08003ad0092708510080b5af000150806008057d1000e10802c0435c8007e08008f56fc854801ec0a6c00048025970004e080387d00076c803633eba8004202a8b4000a09993000542ccb38004e08008bf8781e4803888dffc0006,
  0xb94080216022bd4002808000c5017c0480180801d9f00129c80060ea120000c09fee8003008016eb0cf5b8801a12035c002844600400085638c400065d6dd8006408044a5000a80802c080468100a7988046b077bc00c003c54c005408003b36babc48086080cdf700032884744e088001ec05d02800124c451c001604b678009c0806e3300c4e080540801d1b0b4eb8803c1b240000380824781000190803a1326cc00180800f6b0f43ec80a20d783800320800ac1007b64824c2d6e0c00c018f32c00041a07cc005c080bf6b0057948058080015d08002dd010c75004808000a7080030501647d000208003a9006268801c0801b310011d080266fc48401060859291000078806604a6f4017c08012bf0011ec804e06f8d8002808014212ac2b880840802d070623a083840805efd00e8988038024778002408001d300c1608004bd9a080002,
  0x8261e30006108052497db4001a06a388002233b64c0006080040700fac8800e082c5210002a480100803325002814801e08002f5011a30802a19425c00300816d350021fc8014080036d008d2c805a080582b0305c08028b1d050002c08015b5007d38815a08000492812d4803e0805585016bf8801c080064759367081ca0c7722100000480e2247e180018991fc8007a03d874005807794c019208055e7001c2082ca1783d4000ebdac100066c84b8c00dc080031d0071ac80260625600006080071f012e8c80cc080199700b12c802a04d28800223d3f1400d8bf8c2c00da080539f022cc0804604ad9c001426588c000c0801e4d01ccdc80181be8940004aaad8c00240801db7003c6c80060800c730b1738800201a6a400100801acf00f4d48006080029500f67880ec18c5e000aec8875401a405b21c03c00800e1701a25480d2,
  0x675ea8001608b0bc3000024801a080963b005968813064f128002ab295fc005a2114d0000622e3cc003001ac4c00421e282000c619764c01c2080262900435080b001aed00324b6d6c80094080000d24900080da0800833032d74803c094182300002c808e06da88000e0800aab06ef2c80823ff948003c080560b0004e08060080061f1c52a0807276509c0024a78794000c08ad1b3000024801a0cc8c8004202b34c002e3b2f680020a3763803ac08080150007b08042c0bde400ae754890004e080060d00a8848014106d14001e08007c901af908018081d2fd0003a0804008027550073e0819ebf78ac0276056898005008000c508000c70e375900302156d800120805d31000844808e2cafd8005a080330707eb1c809608000a346f848807a167bfc0012c9ba80000c35fa68001268f114002a,
  0x8003ad08d084808c1000355004654810007884c01bc03576c0056080179b01b100801e591cf40010a3b36c002a01a5b000120804c570006cc802c0caf0c007208010a3036fd080060808d5b003cbc805408012d10010ac820e15f4200006038bbc005008c64c9000014801e08000710ed41880be08025e1002724800e8199200006080007f08002ab05c7c5401c08000e51b3fe4801ea2fae000aea9017c00380af0cc00ca379740017663ee0c01aa099e80024c50751800240800b7b005da0802e022bb400a808057890268ec801a4eab400024742408004010cff8003828b0b8000a08003290b00f4806e,
]

theorem S0 : RSFrame.seg 52065442000000 52065442997026 0x410400000110500114000114100000414414114410105105001140111145010004144100544105041044510001500444110551444105150550514545114504014554511114455114514104505511144510105515004544145504104555004501545511114114140045414410500114544115555114114515554554555515555555555555555155554555555115555554515555515555554555155555155544555155555555555555555555555154554555555555555555555555555554555555155555555555555515555555555555155555555555555555555555555555555555555555555555555515555555515555555515555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065441991808 0x0 D0 7534 = true := by decide +kernel

theorem F : RSFrame.finOK 52065442000000 52065443000000 52065442997026 0x410400000110500114000114100000414414114410105105001140111145010004144100544105041044510001500444110551444105150550514545114504014554511114455114514104505511144510105515004544145504104555004501545511114114140045414410500114544115555114114515554554555515555555555555555155554555555115555554515555515555554555155555155544555155555555555555555555555154554555555555555555555555555554555555155555555555555515555555555555155555555555555555555555555555555555555555555555555515555555515555555515555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065442 * 1000000 ≤ n → n < 52065443 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065442000000 52065441991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065442 <= b) (hhi : b < 52065443) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065442 52065443 RSData.cov b hb hlo hhi
