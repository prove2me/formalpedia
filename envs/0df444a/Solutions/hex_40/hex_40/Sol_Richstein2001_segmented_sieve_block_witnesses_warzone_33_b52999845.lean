-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_33_b52999845
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:07:11.371162+00:00
-- url     : https://prove2.me/submissions/223f89a9-54e6-4a15-9aed-7ae0ff9e837a

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999845. Every even n in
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
  0x2becc00060800049057ed080240800493007d28803009dcbb50000188024118fe000186de330002411bde8000e0802e0d00311c802e0802ea300567080260800d55005d14800c35e484000402a03c000e08032e9000538802a0838ac003c0800761007e3480040b65d400680cba7c003a08004550800511003571002cc201080076769f8c0024b48de40326084cef700003881d208066070013748366080175d260a4880c80800af103e0f8800402ae700054080008b08000c7091129005625fdd4004e0308c000340800779008e98801403a4b0003c08022e5002128800a06218400080a2f4c001608000d3080010f040ae9000608017f30c36cc80548b6b6c00080be19c00120801c13020300802208002330800443023acd00240803571001e3c80024eb5700006031d54006a049f50000e0864ee30000a4802816fc14000e11e7c8003408001b7261d209614,
  0x25ebc007e08092ad000668801c1433a0013a08092210061b4800a724d88000608033670113ac805c0492dc00523000003d348b08032080729b000bd480f608006f101b820809c2d663803b4083b7610001008016080017500a2b4800612b538001e080067f07c95c80bc8190a400224d8ad00066080082701b9b4804e08d55fb000018806c4a385000260803929007da480241a22c4012a080aa5d0001f881dc0801ddb0008508004082537b0001088006080093501314c80680800aab842b2480523f718800060816cf30002948036049fb000083c9f2000c608a668700008c802893894c0048080722f00024c800c5ac11400561f29d0016208006bb01e98c84603de204011618cb00002a446c0c004e080222b10b3d0803a080729500dee4800e08005cf03578080c6032fd4003a020580002c080cd670003f8805e08000f101cc5c808c0fed6400dc,
  0x4a20800240806a0700beb0800608007c31ed9448032080748d010cc0802a080046309ffd4800608004cf009ee0804208123df00032c815008000e30ab694800401b3fc00420800097023af08044158398002e3402e4003608000890800185077ee1401808c9fbf0000308048080064d0194a08224080470f0045c880e267aa3c01041dfd8c002415c24400360bfdf800102a54d80032082fdf700005c82ee0805cd7009cc8807e08001f30823fc814e080056500402080180b295000d40a63d8005e080095500204c805608008270ef420801208007e10140bc806408004070309b4803c14514c00420953785000018801a0e57cc0052153120001e0800a21752eec806e08004d51b0658800c0800935c62890804c062778005424fc9000305d5c7000140800ad90023f88064084d40700006080980a5bde10000108078080815f004c008238081d59f000090800608012410046ec802408028750172bc8014,
  0x84e925000060800608003731955348224164b4c042a08f4d80186081cd1100039c802a08002ef02ef688044080010f08002ab021791001608001b1018f9c80181017e4001208009a9029df08012274d04002608002cf009b208016080009d01edd4805026c7bc0070080158f0e45dc802608b80800182f1bc80058080469d003cd8801a0885bef00014c804808093dd0015a480523610200092080d7fb005204816c08008ad0b1c0c80144f498c000c082100d00104c805a09bca6900001080602401d001480800a7b0029a0803e08000ef029324801e02591800405642b8000e0b9b5c700000480360e55a0000a0a056c00423eecc80018080e66f001638808acb0c640020080202d0c478c801c0800d85005d8482780800035080015d071bcd0436080b1d300a05080a208036af008fdc80b62b3840003c24c7a8002e080161300c6fc803211f648008a0800335012a6480a2dcd890001c,
  0x26d204009678ba3000a80800209d73e80803e03c84400280824dcd00071480bc07ea5400121bced8001808d208002e08121e10036b4800e0731f000160804679002e44803c084157b0003b482900800d1f0095ec80365bfdc0002e0801087001c5c8036037f080008080166d2e6fd88016080028d13442480600800139012624802608034a500d09080a018a17000060808d5f00e5bc80a8023f94000820c54c0264131edc01ec08129c01983b302400060801d4b00cfe8805e450ef4003008f0de100003c800201fbb800420806ef3001264800a058b30003c080062f219b58800247a734002a08014a100202080be1a83a4003008124b10007bc8012080dae9001320800cd9a6e8000e080013900c41c804c080036d00936c80b40800abd06e7e4800c548334000c35039400720800e87074a78801e0476040018080006508003470409450006,
  0x708ec8002408058f90008c080a808012b501259080521703f4008c0800a93019f3c80040569f4001808e9ec000e080002f08000535216210084080a75900047880100803ec5000ca880682117a8025e0845e9f00044c8040082e9ab00033c807808033a3000b948018083a8730002f4803e025a3000360a7204009a810570008c0ca4c804bc0591a00016112d4c005a08000df0162008014049298004c0821b810000c0801e159804001a0ea11000220b28b4005004741c0036716980003408003771eb1d8803204505c0028152f7c003006582c000cdb51e4003608003590e118080b408049690003788036080027706876c8038dbd3e4000408020c5005e2c80500316540034053274016259bc6800420803191021b6480440801e4d1a48bc804c58503c0182b69b4000c608cc7cf00002c80120832dbf000410848a,
  0x3c920000a1f3c14002608001b1080022d0137c1001c0dedc800780804be303b178806c08001bb033840803601dea400020800d8100c9b08088080050333b94080140f705800180a1a08001c08002d70119d081c41c29e8000a062fc4003806fc3405f80801d3907c6bc800e065b4800280801a2d0ee7e880300800347847c68805a08001fd07d85c803e0bb628006c5dc6e0003a08001e70082ec80067ebd600012a3766400500ce842b00000480460ae870001a03997400160955b0002c08015cd22f468816e08003050151e48090080a35100217c802408000e50120348030079f34024a01c920014a080413f01d06481320803f5f0556688084080085125c0e0804206d9a4002c0807685009d9c803c08021e9074b7c800c75cadc00c4080067900f3fc81c20812a4f000438800250f4f400a220c66000120c1b14500000480420802149001df880d8,
  0xd585c400460c0ea00038276910005a223904002808210050006cc80e00803ed7000acc81c60800e35037da08122080003b122f6c806417dffc005408003f503daac803e79541000580804ac5001200801e080022d011c94802a30c930000e12c2b400400432fc002611ded8001e080003d23aadc8016080086900a9208008080157d036bf0802822ac4000620800a7b98e3ac805401d65400600e76f4029a080067f4d4b6080101ebf40004808001eb080028301f6b1007e08004bd222b7c80de081b487001e788356080bc1d000a54807e76331000fc080545f0007788046081558300084c800608002a1005f40804808001851668908032080013710228c801826fa8c001808005bf01b764800c080b03f0064dc802291e99000542787a800240800083080060702046100d2032ed4025408018f50025e481b6081a34b0000e8819e03ddd40226110820001a08001910fe4148006,
  0x800089033b08805a033c3401b00803e8100eb9c801c06fc840050a0f1cc00121dcf080046080a2f700048c800c252d44005a35ecb00066070bcc0002080424300c020802802541000ba9cb2ec006e99ea80001211198c00ba09146801020802c170026b4804609ed48000c080658f01f5c0804208002f5007fbc804e0802849052320806843c9d0022e0800eb100d0ac80ee0f9618000c0803eff000f00804e080fbe3000774805008052c300131c841216c1a000140817f9f002a588120083c1bb00051880220800455010b24802608009fd1bde88805e7dd8dc001409d894002e01eca8000c052dd00044080023b03a5e8803408016f7002fa08008080396b051c7080520805ebb003054800c08050a101a63480262f027800281bf04803f20800f5328064c808e08000bf08000c10fbb6900380ef9980082080cad900021c802a3f0db00002,
  0x8652b500012481a80249cc000c081cafb0008348002954c10008802f2e0017c08002c5c8213882e876760800484b5b4800760800e1d01106480320804115002fc880160800cf138082c803008050b703c69c80420800bfb181188800c0800c73004650804e080069d11b53c801412925c002a080863f004b2880be044fac04820800c2f00407880120469640012310970002212bf94003602b8c00006080d3150059ac805608042d3006fb880d0080413500715880f60800c952244fc804e080a075004b60815c07456801b008001cf08002ab00e509008c0dbdf0000a62b71c005c0a096400180804bf10144bc808e080016f0128b88020080042d069e08800a183504000872b5dc0012080833f000310800a6dd0dc00e60a2a70002a08072cb00b32482e608056230062d0817c0800bb9001cb88030083f3a1000398805808003d101f758801409564af0000208066092374001e,
  0x54134c00063600b80022aeb16c001e0867f8d000108805c1253c00028081273f0006308024080015b08002d703eaa9005408009251cfe00803608000e50fec6480360800071080013313eee900780800517015048804208c412f00002480a2034e9000120800b1108cdcc80020810327002dc88016a62d14000c080089f01b384804e0802c3503c2e880140800655198dc082c40808365007238802a0b46ac001c080259700d41c800e0492b000820aa934003c0800727018cb480600802a730005dc80d2080045d0af9b0800e72ac34005828dacc000804cff40016080aa570034c880a82220180120081f3810002b882de0445b400340224f4001ea3b438001e01be4c008a113868004808015830051a880060800e27001914802608019c7009e00802a08002650109b4822e0802bfd01df90813008010c9002370801a0ae89c000c0800f0d00b464808e11b0f8000805ea3800ae,
  0x7dd1800020858a40004080051717a02480140800dc900122c8018290b4c000a080007f7f746080ba081019f00054c8008352bd401aa045f2800c408001cf0493808018db89d0000e198f64001c0800b2301d7cc80de08001c1034d40826c5cfae8014a14c53403dc080018d08003f5029b45001408004ff00fd0c8016040ba80026080014b0f21d4803408000f102382c801a080f9a30007a081180800c2f00e8b0803e2ac0c400120800ab51f61f0800c08002236e9df88072080f84700473c80a608000ad04c60880f008004550413e88030080022d27a578805c08000a708003d7027fb1000408f5a47000018802608014b105e75c804c0804c7f020bec801a0800fad1789d080584e420000620993a405280800fd30018c4830c084219d00008c800c0814a2b000394802a4ff6b800580927ac9000048802405cb50008c080730300ecc880220800f7f00105c8032070e10001e0800d2d14771c80102827d40068,
  0x80009d01ff38802c2627000060080032b8ba6c0816e0806ec0016093199f0000188002080664d000b8480580810da5002acc80120800641003a2080180800277006ff080c6080079f0024fc80422c29e00042033a440294080047fb7b70c80621b0070004e08337f1000064803c08000e50196cc800a71be48003ca041f0002a403d94021c08e53c0008033acc006431ca04000c103494007408002dd017104802a08038e100a208800c218ec00066080003b044fe480420800de55858908028080553d012a208020173ce00058080017b07e81082300803085008c5081848a06a8000c080026900d89080260800acf04bd94801608000e5080011b0a1dd90026765fc40090924ed40420068a9400fc0802923001b9480306f7a9c001803f37400a6080446f0298f8802029d718004621b40c00022e6e88002808001f3093b2880300503e80030,
  0x94625b00000c80300800287013ac481a63d3c58012c080612d0007c082fa0808f690062bc80060ba2c0009a14b61400780802e2d01dba48026080fb1700077080460db0b4003e06351800460802c9f00bd3c801208006d9004758802a080a5dd009d1480380fcc4c00160804b0d001b18807a1c174c005a02d200002e03366c004a022a500096050a7400e208198d30001e0802a081f6c002a08fc70300001880aa08005ada4a5148148080008b08000fb132e35010a080015d00aa8081544c80a8002405bc50000608004a917ac3c80c6080071f002ef8800e0d61a400840cad2c003612b0c80052036dbc0090048a140062077c2000c451dc3801761000025080007f11c99d031cd0e93c00600800cb301ab2c8012080040724d11080200be8d0004e0802d3b036e6c800608082850006388018080332f000d58803a08023c502c8bc802c027784000a,
  0x665e8007a08000f108d82c801008007eb032d84802a0800683b0f55080480291c00024081742f001f6880ae08d30f7000024800e080509f00f70080160808dad0015cc803c0802f11001c5c80081fd31407e0081992700023c80060a5c8000041c4e080006080039764dd548078080422f00549c8012061218005a083a0c002a08e710008cd4c768000c0800aab0020608042214f840168080178d032d14802808015c1001f5c802a0250f80078b4bdd80008080179b0018e8802aab692c00160837dbf0005e8801e6619a4000808011a500341c800a08b96ab000078805a0a242c001e08001910a3db8802c08000df398c0080121ced0c00582037e400720c88c8000808458b900008880ca08001850373ec807403765400cc08024b5007c6c801c0800b3f270c9c807801dcac0006123570002a08011d1338574801807f7dc00245f472c01b0,
  0x80066501cf70849e044cfc03fa0800745015540800c0801b3b00b058801e08002a508a33c80122854380026080095900b3b480540801e0b017044806010e19c007008000df080028d0a63ed0014080100f053aac805e080f8f9000150804208000c508003cb069c6d000e08004b10042b080420809f91007ae480121e266800880800167080032b013ea900060800fa3365c0480202ad5c4003a0800a390eb0c8800c401160004e141d74000e043bb800240801d890334a080ea0859a7f00016c800a0800e750ba1c880080800287013958809c02e9d0002808029230034e080f0072fc001220801a110011a4809008138230003c48424a65804001e081187f0000d881ca08057b500132481bc080891100e57c803006a1a4001e059a50001c1c513800aa0cabac0040080624b003e048030dc5624007808077810019ec8066112608002408000c16a0a408012080401b00fe64800c08009ad02e3ec801808d444004e,
  0x8000a308001eb288001000c4b1b4800082d0f98001608022f700ea0c80440800151011714802a081d9ff000590805e0836f77000054800208078dd00aeb080520800f4f00cc6c802a080cab50042488036080034701379480b40800097080011901a815005c029c0c00460800029080004f079e0101520800fb300e75c86ea3bfbb8004c9e81100068081c4db0001a080f00803c0d0177408082082c9470005f480380808803000274803a09b0e7b00001880300803d370057a8801e080148d09d8b4801e0e8f80008c0b1418002a181ad4001026bdc4000e08000bf08001fd034d3900160806785015294803c1773b4001a023f0000640800059950088801808031210007c8804e09402c00080803bb70084948004085ca07000084800e08715800100800427080062f0067c9006008004cf00b1a880024352cc0028080189b0256bc80241f9a7c005407005c0012027c90002a08008510023c4801e696c60002a08001c902b8b480ce,
  0x80a5a300074480a4a8c8ec003a08002cf008e988044b20660002a3bf8dc01320801633267f3881780899e801f81e226800f0adf0b8001a0801b7f000964809c0801df901589c8012405e78001e08026810248b48072203c78007808031b1001bc8805a082b7c50002cc80a20786500042100001774e8ac80541bd2040076080020b4c372880200800d2b03ae68802802a2280006c395c4003c01b2c400440752bc0016341f70003e056954001e08028db072bf88006080d4400540aacb400ac4557fc0414103cec01be0e7de8001211c9b4002a08043f1008050800a317a840050081d13b000904804608001c1027cf08068080010701280080787416b00048a88180005a031bdc001208003c705e6188024040160014a40dd7c012a0801b37000d08802a080215f003ce4800e678e680004,
  0x4c053c00420800101080027709178900140a10b000060800dfd06c5fc806c080715f00c44c8054238ea40082080006546f440809c0700c8003217e31c008427662c00400b0e740116225230052002457002a6299a24001a0a2011d000010800ac7fb0c002c080074b00e464801c0800eb729a234802616bec00022048b94001418f034000a02d6c0003c080160f160548807e0972df900000c8006083f6250000c080d20841a79000084801a15cb38007208008ef0e426c8042080055100be0080cc08008e9002de880363b76a400de080138700154080ea05bd14016208009890a2f8882222d257c01e40a4a3c029408017f501abec80020f49700004081c41d000108805a3aee94000608000591d5a88801e1ef30c00140809deb001f048066080405d007a4880100804c67000318806e080010f06596c807c080075702a6cc800808003ad05eb148028,
  0x1c08c00420801de1000f008002080022db6c1ac80280801ce10ff1448032080143b001448807e08420f10000ac8132057638022e28b1dc021414c694023008027e30013cc804c20e5cc00660800aa90020a080480800a99446070802c0807bd30045c88028080025f104dd880323054dc00280afb9c00140801d3500142480880f8b14001408001a308001e700d48d002208a27000a21af784004808005290087848080080236b0030d4801e080018508005db00aa0100700847e4f000060804e0814ecf00056481ec0818f59002664815c08255f5000474802c080077392c3bc80120802573001dc880a225aa8c004e080348102f81880780805e490145b883160800fa7001ca48258085237500006c8122082be8003a080413b00fec4804e08006b9002388801404a8f00048080068500b2c0801689f7cc00089c22dc005e19f068002c690950000a082715100063c80c028143c00141bc664001c,
  0x8172e50015008702080100f03e49c804824548400360800287034e0080020848c410000dc801808167ad000214802e08004e11ef2d08044072428003c08001a508001bb08b2d100060fbc6c00281edd6400261bb3d8000c0bf8d0004c080122b486f48800208009d9005344807e03ff28000cd44e000018080280300355080400800347080083f004d7100540800f4307b2b8809e08c36bf00001480160801ae31c4640800c03dfc80008080139f23301880420860eab0001dc809c071794005408001850d59648246080bfe300863881680801c8b10b508844a0812cd9000d4c816c080ec2900086480122024e8007208016c3265adc80240800c8903cdd48012630ca8001e08037a900deb48006080078d01c71080060bd27c0062080d6e1007ba0807208130990001ac8070088a0590000cc800808005112afd0c8006043b800006119aac00041a7abc00060822273000360804e080701f001164807a32bf100226,
  0x20b9f40018c3d8bc00100811a79000324803608256b50001508096080156500984c800e1f6b580012080094901ecbc8076b649180020115eb801ae080040f01f6bc809e5347c0004803a57000b80381c000062e5324000c08212e70005c4801e0800c737549e08032478d240012080015b02a4b8801c08002cf6ca32080602f226000440e32180046080004308c16c806e1d1a70036c0800f5b2e44688352396d14001e08eeff3000018804205fc0400a8afadcc0020080930b00031481c002d93c00b0081cc490000a4801e0800c2f024c3880360803d2100793c800c0636f400760800557d114f88008081907b000208801e025abc0048080037304bb8c801c5a65040066048528000c15daa0002c08019330a572880161db4c4001e080170f0bf2208054080137b007c08803c6186c000860807e430068b4808e1b1548024c,
  0xcdde0008e01cc8c002c6a0c4c00060800065056ea0801c253b78000c08000674a63708018275d6000180802089000810811c07cac8002e08030cb00273c800c06f144000c11a9e40030080be6f004ca4808c0c04cc001c024834003c631404016e0804fa9016cc88206208e0405aa080130d0a6638805c08018fd005b7080180889c4d000020800606841c00280800971011dcc801201a0a001ca6e34bc000a1803a8000210955c00100e9904000218ea7000540809cfd0003c88004080017b02d2a0801808058a90003308038044380006a08002e7998cf48062080552b002df8805a0506440066a910380004080010f0c3ae0811c08000a354948880ac080058f0044d08710080035b2066f080820801f750271a48012071d18000e08003a106e6bc80640e009400120801a6b00648080620804de103a64c804e08038d50048a080ba,
  0x80cf3b0001bc8018080f60b00516c800c03bdb4001e0815ccd000330804408003c7015e1880c40801241016ec082d2080014b00c5e48094060ec40456080049d005ad880c808438f1000038801008909df000048803c032a600018080e6ab0005d0800c08010250016f8801e0800d8d50355c8012876b28001a0800ed500329c801e08003a908008ad004259001234bfec00c6100001d080003b8741c9003a080067f0a12bc80b6080032b0860d88048021478000a08004d5062d9c8092936650002414c5e8004c08003b35e3350806e0800bc30161fc8028080268100120c86bc0382c4009a035fb8010a082c8430003ec803a085f345000090805a080089f01899c8020cb189c0042080112d0010b88022021aa400383d2944000c7cb67400520800665003cd8802c08000b5080011b07a6b100280800329039660800c08001fd020f5880120801bd90d8fe4809c98013c001e08008a500ca5080380800d135ba540802808000d308000e503d3b10008,
  0x80020908002d700ea71001008c9d0001a08c65c0022087ea3d000048802408002a1072390806c0800e7d0963d8802a0804e9b0073d4804208000833e8e608030487800004a0800e4b028c4c8094080003b080005990234d001808009491b830480120804369001110801e0c40140008080227f0664f48030080028100863c80b80806949003bac8024083fde100008480e00bf32c010008015052ecfec803608000b5041760804203ac74000e0dfcc0003440843800440373300102418c6400660800ddb382300809c080077314181880b80800161160f38815c0800359027f6081926730ec01c40249040028541b3c008c08005ab50d6f4804208004cd04e868805a08032990038a4801805331400a0083e5150000e481340b06d401926cf6c800040801e8901f7d0803e6d6bf40018072e740046080144d0dd028802663415c00e408251c3000d8480227f05c000080717b0002e,
  0x193e34000608d7f6f00005080780800095080009d3c1221000a1382c4001408034ff000f14806408005b3085ee4808006169c0034080031d080065300803501f408007574c516c8058a7e9d4017c10b94c00340800233c59ff4806c0807b1900041480140800e170013b4858218fd180010083ddef0000a880a48d6970002eb963ac001401f2140004025e240074081fcdb0011d480183fb11c0054271324002e08251650000a880480802969000618803c26c460008407273800080800b2d014528802a08373c1000454800c598f3c0006080690100451080c051d8b0002e0802b3f00072c802c083b2c90001248082080e681001548851205b1bc042c0d552c000a537dc8003e0f73b4005a080080f00b33880041311300012080103d00b04c809c0819d21000b1c800e08036af0067d88046080337f08accc8030633fe400360806751000300800659766c0002,
  0x80164f00cc5c805e330870001a1b980c000675ff7000ea1fa10400a6087b5fb000030804e683604004e0801ca50f2aa880200800ab50019a8808e0d5b7c00560800af128bb308142066ad4002608002ab27db20807c081e58001e77f4240012080493d01b438801a090f04004c065d0c000e080089b0020e0808808046c900117081a009a6f0005e0801a030118a4802431a6dc003e067a5000160803f8b0073748032d43fc000120384d40016062d30002c080010f01cf8880101b9cd80036315b1c01e208048a10093f88190080013d0beed8808c0800c070c8d70800a080018d05175c802c3bad3400be040968000808002bd09d3d8803a04dc4c01b21198c001fcb94dc8027208009a94283a480a60a5558003608020110015e48006ce4f6000240949f8005c080a7b9000c208016080095917355c808c,
  0x8000ef01930c81a24514e800aa080065305654c800648c6e8006a08000c708003b305bfa500ae40b49800601a3da8004e0b07cc000e253db000940806ac1011148803e12c5bc00582899d4000c45e79c0056080782b0082b8800408028f7004230803e22774c0010080134900120c80ae02518800b41602300008080511101886084f8053f30004008005ad0de2708002083cd6f0002e4801202eb6800881c666802e482b670000a080016f2789ac80445e05a4006a0800125080035f02ef810054080017b08001d301bb29000c07bcc000260800a4900406c801c0800ac1268c5c80624845380046086ebc1000054803c080723b001b54805c0800fa104926480283dd8440014ba11d4003ca69c9400e80af5cc00fc08076730117e480620800ed50851c0809608007ed002d7c804608007d300cc7880b0080083f81456880cc8fc33003e8080050b08005bf003241001a,
  0x80048b3cf3a88062282ae400181939ac00100804b65002364800e08001399ff8388030705298002407bfe0001e1c61740088045e1c0026080da5f0004b880ca0365040092080009d080065501c25100340bcf5800f263f7340406182aa800780ea228005a2cdaec012011b2240014300e7400300800bb9124f1c808a08011ef005fa880281dce38000e08054fd00ead4809c080a45700ad3c800c020d8c00300887af70000748042080394d0148d8801c08010b13578a0801a7c914400460800065080042d0577210156080587b02088c80b41239b400a408f15a100001c80220d2c00000e0803f6700db648166080059f022a8880c858c348009a01a5bc0056080314b00d2c88270adee580072083aea90000ec800a0800623003b70807408002e702412880940dbcc0007e704c1c00060d6848010e5f2bcc000e0db08000a2,
  0x1456b400400810d35003abc80141dd574001208024cd055af08090080010f2b32b0800606da74000a03fed0003c08004a9112a88804a03056c001e080025f0240f8801052d028008aa32ffc0182168850032a07ef64027008023530074e4808203aab8008c0800407006b0081b408137cf0012188006abf5f4004e0843013000450805c080004f16ec98807690e4cc0006080166d0252c080080866bf9000110801672c38400600218040020080cd2500541c803a060f90003c0b506800200804531001418802a01f664009a08295000180800745003360801a08065e3001b64802a08000b5080010d05ca5901900806bdb006b58872e0e62dc0136026490000616eccc004e08003fd00b3e880441e2a80001808b97d30000b0801008123d900069080500803cbf01dc90804008064f900b730801e080004f0fd284803808006b93392bc801208008710070c08004,
  0x80454100070c8040080f0f7003654800c08004e118bb148026080f079001b10805803ab600030466500005408000ef934848807a0350740292080c8dd000cc0824c01c9f8002c7a75f0003a080399100be448032082a6ef0005a880f60804ffd00160c8046080015d06fc00800c02d9d803c20800335027f4480160217f8001408006b9c7d57080300800a21003d308034021438005408004630542a0805405b9680026052ea4001cdb12fc025203ec70006603231c000e08008690024588066092e8b70000148012043e88003c08b77a900008080100bc0a000140807f390048c8801e08004a92b2e6c802802289c002c709b3400662262580022dcf50c046e08005810fe86880ba0809d010002f4804a080119b038ba08040180a2000441aa74800180805f7b0005988018159f6800363554140012080023302d1b8804e0be8bb90000048078,
  0xa441f8004804bd98007202690400420800083876810800c0801763004638803808045490003b880c02b4b480034041b2000327a2a5c011418704c002208001cd014df0802a0801565085ecc801e848d00001e02291400ba080031300825080c8080266f0ae74080fa1478dc03141b26fc02088b737c00d80819fc100057c80920814be700014080282780d0006c1f3f68002c080035f018940803008003b90e3da0802808001b77e72f080020810a75004cdc800608575c5000080806a4b52a4001a0cbdb800820803ba700288c80180800e351725848032080035b090ca08022042da400509f9acc00040802f8100249c8218080e77f00142483300817a8b00018480640800269692e74801e0802a2f0a48e080a808061130185d0802a01e7ec006208009070557d8801e08066c5009854811441863400f60802627011f9880a608076b500029480d40802011017fa48060,
  0x27d14003c0800a6700d4c4804e080002b0534308020081fd6b0017b0804c0804bbf0009788092093ba4000a0272a00012080134f2774f48038081aa2f0001ac8010080017501ea5c806c080f6890000fc8150080092b8f9a2480ea0356a0005608002dd6a4b9c841e06ba18003c4557c000262bde3c0070291474002008010c945df9c80e4080061f7fbab480be19fb3001280803191054f408066080a9bb00088480482dfbe40070080005305ee5480560806db1000c08801c5d86a0004208ce5c01260811fc90002708074021128000402baa0007a0f085c00300b8fd7d000004807c282b94002404f53c000c0800167080b74806801efac01440806a2b00031c8312118928027a080114710d2bc80380802593001fe4806c0804735038b3c8046b50b90001ac054bc001e080f02b0054808022237a74004e080003b094b60805c1323580010,
  0x89a61f0000ac8058100f74002608000d308002bd052cd9000c08000c70186108064080bf6b000a088044080092590268080d2080024102b0ac80302def2c039a080df5b00034880f8c6693800ac080000b0800427762001000e09599d700001c8022081997b000de0801a08062db000ca480060c58a000dc08040450045d88044440ce000160801e2506822c80308a8c6400060800a1f34471880140365e0004001d22000f00800e210ace0080383f78d000d20808ee7001afc80243b11f400cc1a46740064bb479c003c98b25402660800a93011000807ca70fe8002408550030000c0804808013670ad43080026512bc0084574d4403c6087848009608001cf0136b480520800029080008905cbc900500804a0300038880480807255002a28801c0800527080d60803c175a880012082a9970000b48008080a58b000214803408046d5000564802008006fb02603c801c0800c61206214800c082074003c,
  0x801867004604811e0793b0021e1c846c004608090170027488060dad7c8003e44bfc4001608009f5043500803e0800e2100ac24803a084a2ff000090801e08001c1080042700fffd00143a786c00120d0408000408001b14cc380801410000254f5748809c08008e10271a0805e21b9640090080f9cd0000fc8138024e6405f40a0efc001a08050e30095d880d60abce400500800293080044300d21d001c03e28c008435f874005408001071ee85c803e08006fd8d54c8800c08125a10008b0800a081c739000a448008080022317a21480120820e0d000f38804062aeb8000c080146b000d50808c081ee93001178803008008cb2864688042957d3c0006d62458004e2e3e64004e08021e5009010803416f24801b0083af9f0000a880261eeaac00a84ee9a4001e080042500f410801e33d81c003a0ea18000200625c0001205c03c00424951b8005a,
  0x56c4c007409322c003608005db00329080c42844a800ba0803cd1000954801a2dfa0000940820029000e5880020800191017354801208008ad0085d0804808010fd000fa080d0080f377000180801e08015c500264c806e08073bd0018c880f4080143b0112808012080094305f0dc80201d59e4011e04f4a0004a080349700262c81cc16931403e021c59c000408001a5011154804a080396b055be8819208011a7063d34803adb24c00012080089b0303cc802a28d0580066bd1c14004a0dbaa8005a14cf0c004208004090066b0809009daf000420288f40088abd52400720ac4e8001e080071f005c4c808c080ca4b00100c806a235d700062153b24000a080044524421880681cec58001c0242700170a10e30035e0dc44c005008001f307fc4c800c22d96c001605af300056045254007c080df990002048140,
  0x8000bf080017b019579009008015170058f88056037dd4051c080aa8d004b04800c080096b907cac8028080052707bc3c80c2080008302c9f8807c08007570820e0803c12e29800540800d8132d6c08030059a60008403d1b80060081c621000138801e0fc7d4000c08029650006548030081a47900195c801a0809a550004d081a80801073001aa080aa211ec400600705dc007e083404b000050807607d694006809f67c000c081cb19000d04800a08003fd013758804e8dbdfc0050080782500104c8048080768b000274800a0e34a8001211c604003c08000ef080014b03c80500084992ec0052099c81100001880306420a8032c08000b3058900800c08a028002822f54800145a01700018bc42c0007808116f5001250800a02610c003802296c00d8a382d400520d8d080048038fe8023008009e303f29881f008012b30243d8817c080049d9901108016,
  0x819b970020b4809649898800760906d15000024801ad913780252082087900068c829a080035f0c232083480801675002a70803408007139773b88018080010118b688802408067810020d0803c080467f00403880ae194274009254cbf800045a7f50000e06ce2c000a074940001808005290fd0b080080804c99002800803c114388001e69cc4c0016080006d080073702cee1002a499dac003608008510094e080b4a67658000e0816b1f0018ac808894e504003802e15c006a080080f702588837205861401100fd4d400a00c93fc0140a845a40168080917b0017cc80360800409395b18806408001dfbacb40806e19672c00660eb7f801ce080025701888c8012080d397000398800a58ce24006608a3f45000018802677c144001808018c10bd634801c08220c30002048024080804700777c80484bea9c007803ea6c00540801e171767e48006,
  0x19cbc8002408043f90319a0807208475910001c4802e08103bb0015608068081313b00011080100816f2d000930802008081c700dbb0800c0a0a68000c0800af300284080600804553001400800408002b36372a880780fadb8001e0801fd303dc14804a7ff0e8003602574403280800ddb06ed0c80180803ad5018b94803208cf545000038805e08be55900006c801e080e453000570801a2512c4002408006650042a4832e766818029c080061700646080160800cb51069d480a80800577003dbc80a2180000b6d596080720804f0900054c80200800f4d04540c801e08017b3000dc080042452f8001a08039dd00c224801808002dd08002e700b4350088081ce650006cc808a9c9330001ab9665c0024204ff40046083c68f000078805c0b6d100070080292102a0f0800ebc25c400720ebdb0001c11ccb8006c080095f1ed6808050081cb2300182080223ec3c400c00f33e4000e01c000007e,
  0x100003b173e20805a0a2414004a080065b707ea880100800281a7df488078079fc8003208218570004f4807608260f3000558802a0805b87002de4801207bb4000500294e0001c08006470035e880080800223009cc8802a08007eb2513cc80483b5bf4000c0800125080026501186d006c0800a7f19d8348064024b7c001e08007cd1d9a0085e4085b5bb0001188058080f6eb000c48801a08090430002548040c48414006808054130003f48058080013dd6dc4c803c060edc002a077d4800a8c27018001808024dd006c78808c080280d001af08006080188f002d8c80120539c000040806d73001bd8800808000bf08001bb0eb169000c595a3000480f49000036086599500007c8006080fc65001ad8807809ab08021a08003373edef4813e08564a3000348815c08006fb143550800c0805297003a9880260808d91001174804c08007b50058bc8078080142f026a6c84f208074e1008ca080305bc800000e73e674001e,
  0x8001c11c4d808018080017f1a5ff08066084ab0700007c80180802b8d06c5ec8010682794008a0801ad50a63208038bb8bb0000cd2e858000c091580001e083dce1000074800cc6ebc4006c0800c6d02848480167cfcc8006c080546b0029708032037ae4002808027b300345c801a0840bc500018880705cb54800260ed20c00f63c3cd0000603b4ac00225aa2000024045df8004e0a4602300000c801452e1b400a2080008b05b09080f4046278004e080169f0280748050095e12f00001c8058080247d001af4806801ca3c009c0803c4300169483d60801e6d05f478801e08038cf0006fc82f00add34001213c988001c080037100ed30806e087ba4001c08020b10034d4806004655400128b3368000c01eae00050080030506e900801c0898fe70000188026099f5c008408006f1009d248030080062f00303480280800a9f0434f48072,
  0x801f7505e5bc801c0801669000d8c806e9ecea8002408057e500d310808208018350109748018080003d08000710cbe5d0002c17c48003a0803c5b0017f480620800ef900118080220a9130d00000c800e05f3e0002405cca8005a1c4bb40028045c0c024c216d14003e01a0c00024080ad81000208802a3228440024022e64001e5ec8a002ac080062f0074c881f208082c700026c822804c36400160939d8f00001880a46459a0000a02f9c4001a080fa4300108880220800eb907b4748074080c22f002114801c11580c001256af90004e25aff4000c08098a700db9c80080803f5f014abc806a0801f7b002478800608003e519f53c806208003ad08005d10097790072086af4b00002c801c084d09b00003c805c0804db10006dc805808054eb015b94800e01a1b800a809f722b0000088076080544100378c804e0f26d00228080013d08003b3019aa1062a09a150500000c80aa354518003c,
  0x33470002a084d1830003ac804e1493e001080863aa50000d0811808001fd00d260805c1d6b280010086c18100016880987353f8003a080004735244c804e08000bf080013d09e5c9001a08015c501ba9c805a3d8b60015c3f1e5800b408059ff0021408010075d20004813a01000300800373013590848e08011c5001c5480d6085788003608007e1001ecc804e395b2000146de8680048097418006c0802bcd03c050800429788800304bfd0800082253f8008a02c014008204914000e00800293006b00803ccfb1f8003408016e50106e0801a08011d10015a48076247b000024b92818000e4121240016658830000e0b8d7610000048036081daf7000148808208039cd0722ac840808019ab160ddc848c0801115086034803c08013573c4914804ac839b0006608005170109b48018080f779003224801804853c009a08003f184cc308002,
  0x3562cc001c081bdf70008c480840802db3011e2c801eccc2e8003e51c664022c080218500077482ea08000e91525f084360801f0d15e54480140814111000934802859f4cc0042036228000e081ea6f000074804608005ad07d94080962ccd540042080031300a4d0803208005c90085e4804c080544900b304801a080029508004690087a10004084b937000228801408111b30000d0800a9a8aa4002608df019000010802e59cf34000e0945c8001c08002ab01f86080320800b29006bbc8036020890002413e77800f4080038b005ca08092080727700157c80a80800829009c44809a59536801860825d0300009c80c001b69c041a080098f003df882a60297540002302e4800180803565006998803605d824003002d53c00121762d800224ded34001208007eb140460807806cb10000e080028d275c9c805a080065b008fe0803001cb40003adb4c8c009e,
  0xdb092c04fe4e15880168086d1a100011880dc08005935efbf0812055f650000c086c0fb00007880084feaa8003c08000a70dad5080423013f400f608018ad1b0bc080220802fdb00390c80184a223c002a081b57d000168809008114bb0000d880087270e80016081276d0018fc800802893c002403645400e2080388f07680081040800ec305933880d602205c00960800287007920800e07a7dc007008005bf0800727003055000e0b401c30000088130080686b000c18803808001610d01f880360802cb700a084807806050c003c081ef0d00196c82e6083c5803b608001c9141c2c801c083ae6500005480122c4cf0000e05219c00b201b27000140803bcb0065988034080f44b000e4080440801f49002798801008037450030a880480801eef1251d880da0800a1f01432c8054277904000625cde0002a080009d0a87b4803a08a03c9000018805a080060d09954c8084080078b15741c8014,
  0x80158301476c805c12a18c003a08000ef023118800e08006230024dc80d00afd640048080046900b6c480ec262c9400a208002a5080033d01b2c10078088576f000070802a0435ac000a027eb80030080269f0877c8813e08010af021d2c8200021554031c0821eb9000b648290080026500e6d480240802f270045c480040800dab0017f4806c56a1ec0056083b3f50005608010080060d10d640803c3b0958002c0804739001c9080220e4594001e0800a671a7330809e0804c0f00314c8096314cc80030024188002e47ce1400120802d650a24c8800c5098b0006e0808909000394802208004450e7330802008c106d000050803c734038004e0803a5b00e46480220801b91000a6880780805395007f388014074240004208f34d300004c800a08934ff00004880600e0e380038786d88008e08000ad21d71c81ca0800167080051100b4c900220638c4001e080c0d30006d88096248c1c0044,
  0x819469001b308072037194004e234f90000802d280009464954800500808ca70063b8802208021f513a42480384c8a840078080156b004c9482fa52472000400801ab903bfa080060800f5305a12c8002080665b00b89080be0801dc50f615c809e7f9dd800fa0800043047784800202c020040208003f50d220c802401b484000a05c28000085c33b0007608034f1013e0c801e100002511cad880120218c400960b7ee80084080d7b1000ff0800208002091a947c802a080016700c0688046037fa400868a94000004080222100343880140810d8900011080160554340006083cf470000788032089c9c01c62546e805360a7024007e04b5c0023413f468000a082452d00098480500c626c001008068e1000aa4800e31691800220397a4001e0800db705830880660515dc00060801c270040b0801203c75c000c,
  0x801d21004f1480200800b1b007544800a0b26b0000e05129c00423a6b50002208873e9000084803252e938003a08059b1012bdc801a83378000705ac4e001c4024148002e0802f6f000c0c803e0bc5c0011a08015f700fdb4857608024df002260800408156bb000b28802c80344000280806a690112508006bf7d14007e081dd0500052880de08042290011dc800c080d53700011480780a1e5c700000c80f8080532300efb4800ca9087c001e223ba000180717d0000c7987b800702b1d78003c038ac0001e9df1040074103e44008e08004d513f38080720872040030031d34002a080428302c3b8828a02eb34006a59e2000066c5b47c01b6026598016208025f9028a1c8380a17fd400227097400012417264003e1a9fe00054081230d000bf8800c0803749010720801808016d3009df08010,
  0x51f324017601c8e801da2af5740034301f7400480801b5901b18c800c17a05400260805abb00e3d881205e616802e242ad2c002208016e1088c80800cc801a80036099fb7d00000c8032020ac801aa03ff8c0082080007f080017f081cc1006c08145130006788044080094d0294a08034aa8968000608004a38acd44803608000611a9400804208004ff0039fc800608008bd002250802401b288003e18c5fc000a08006ad0369d88006080d2b30011c480380803b210003ec805408030d10006d48022082d149000090806209329c002208003fb7c5d6880249ed3600080028760000cde0aa800400806983014c88800e0800ed109ef44806a024738022a777fc403d008aef401e808008a5014254800c8887dc001c0800061701e2c808a09a0b000840804d1b001de880800800ed5000fc8801602cd0c0002086b35d000038805a0803e0500929c8040,
  0x794d7c00ba080095f0ac940856208000830c5d54802c2243bc004c08002951da2c48006080013700d38080380826dc10009b080120801f9905a47c80cc0800e95003694802a080a187001c00802e6e8b9c000e0b7bf80022b2437c00140803be3002164806a340578007e08002e3be44fc80320832abb0000c881ce49a074000a15f8b80012606c9c000c091f74001202fd78000c0800eb7073ec08014028478006408005030933308012842844002a28456800080918c4b000028800a037a64003e4fb9b802880800c31002eb8819e07b55401206595e4004c108edc004808029ab099534806e8695e800160801639004584806c086804d0001a480020814cff0001a08082a0c974009e0800059080007167d361005820829000742738a8007674550c01340a94fc001c088532b00006c80480936fc00680800175011f9c804c,
  0x80422f0030a080700d8cc000080807091003a30800c01a42800e408017cb000a70801808003290199a0803008827a7000140807808001010800371051b3100cc08008cb9d5518851a0414240002b27d80001ec5c0fc002a083cb2d000070809a0800cb90030e4803803cff4001c08001e760d62c80842cb4640018b8adb4000e296240000a081e4eb0001bc802a0e41f800080804f8500b348801c0806157002850802a08019a3003dbc8008083007700008c805413822c008a0215b002940628880064180000d6fde0081d60be746300000480061358180046080025908005110092dd00603a458c00c861a69c000602c560000a19260c00a81f5e1c00a437c53400581b01d4003c1cc35c0152093e08004859df080028080112d01f518801e080143b00713480e6047e00000408006070058088026080085312cb0c802826784c00d4,
  0x800a2101e0dc80660800ab50021b0807e2d1e1c00421870d0007207ee9c006a0801391003a3880420801ab1000dd480a208683db000030810a087e35f000094836a0801edd15c8e880122cd68400a208013672350808026084a753000064809a0800829003000800805e6d001320800a9f35ac5c818a08008a52e3fc880da6ee36c00d008245b1000bc480b086daf40006181ac80058d40da80006577aac00083e54d4001e080314b02d010800c08030370016188018080050b0aaf68802208040b101abec806603b118001a44cb5400b20969c001a408014e301828882823751a4015c080e76700093c8374080013305716480161011a8003208fd48700001c800aa2aa70007e5391fc0090080016f25f0d480060800a31a1263880180489a800504277f8001e0804121022c9c80120806493000238802a1f81f4001008004ff05b194805c0800ac104af848006,
  0x18af3000126b9bc4004c0aab14000c080025110f37481340800bcb0242ec800c0800527005564801c02082c000602c328002cc48ee000a0ce0b200144272d7802fa08003c703513c834ec27f180110374f480042630eb4005408006cd02f614803c0f8924000c0bb9f9900000480361a0f00001802ae300012080008b08000c164a71d0034080de970002c48084063e7c00185be18c00140800d850f4694804644f6b8021e0802c810010f4803029441c000611aa1000100800db7134070810e0941e0b00003c804402be74009c0ed0ec018402bd3401be4c9570006a08c328100006c80061d9f7000080800b3f003740800c080016f00d6d8809605909c001c084386d00024c801808006b92702dc80481343ac0062084a54900004080e8afcd10025e08163f1002184804a08004bd03a220801c080069d247f088026,
  0x800841012024806c08007c90182dc8026080121d163dc0801256722c002e080115f096fc08006080062b01755c8050b2b34400760800f0d021078808c0ddcf0001e221aa40018049f94003c080105101a764810c04e87c00ea080b3090002408068046ed0001807f340006c08eb50700002881803f651802dabf1cfc021208012cd02a91080041847b800b008002872888d8805408006d92a0380804c0812ac7000198804a024a6c000a0802a5f002ac0802a0800829a641cc8018022dac00540257ac006e0dfa1800180800a9700533880be12b55c00d201f0f8005c07fed0003a08002f5066264802a04339800e60802065017ca4800608065e300bdb081367d10cc01c401d4bc01c20803979001168812a0818dc9001644817c385d9c00720800dbd0099c880180562d800040813679000150808c08014a100597880820801a6b00240c8002,
  0x808617002b148002080052f013ad880ae02e754004e0e4010003a080004708001070b52fd000208007ed106c48804e77e12400580a6b54000e5f39f0005a080e69500271c801c021ffc005a0801d87001770801e38c9940036093618005427a4a001d008008cb08e84082260822d7700125481a008000d3031fdc83e8084f55900006c800e0804db300230880120801c4f007cc4800408006bb05e314801a019e38008e08004bd064eb4802a022fc8000e080015100d75c805208008e927c6a880660a7784006e080881b00c9b0801e0807c19005cec800ac71940003e03371c00064652a80034657c90000c082b8f10001988036026ba4004808036350353f48068198ca4007e04231000dc08072cb000258819a080010101500481542c1fb404800801c99000fe4800623eb90007e080014b080025100d885000605b15800021b64c4004e042f680022,
  0x8054df00e89c8054800e4c0048027cbc00361076200042031694000408010735371d48002081a4b300041080520801a210096e480a25ee8e8007205708400182a084c00c69aaf88015e0804243043774822e229fd000049dd598003e0800ceb1ef004801e1684f0003c08013f3002e48800a0326dc004201d2e00026136cdc006a0800cf101e8408054ca81c80020080d99f000c588016082c3cf00009c804851abcc000608000df0548d0800c082f4e3000a08804e080722f003d2c80ae080250102e380803202374c00540808cf30001fc83f404ec3c00488970b400020805ea50045e8805808050c90005b880060800dd30033fc803c080004f08002dd05901d00ea048ab002187c4a4001240800d3f0028c8808a2bb1d40140080455303775c8064087d423000024800c08068630060cc80020c6500000c0815d73000508801c03ad100042,
  0x800551297b54803a0812e410009c0800208302b10000d4804c080010d21440480020426e0003008000df08002ef077241000a08063670004ec805a1cc1b80090080118d018a988012058c74033cbf4384020a08001fd0d2408801a99b87c000607a66800300801f97098858802a01bdac0060081073f00215c800a080011b138c60801e0801f4b0cd53c847c0941ff700003480102e19ac008c080019100ed74801291e3700010080051700e910803c08000c137c998809c118980000e08003712d4c6480660801c3d025af8801e1f63b4003a0800eb7004338804ad14dc4008401c63400360801ca300206080e201f35c031a0800cf70079e8807c080072700ba3080260800751017fd480180801da50008ec803a065a0000420800649017664803804cd0c000a0803bd70027a88042080c205001af48012080004747151080026727940076709020012824ad5001c60800647080079f0041ad0140,
  0x80013332b2b4801e08001e704a77880140800b51005c00802a0802fe7089ddc807c0810bbf0022bc8170080297502eb6480520804e530049b0800ea2b464002213e27003aa07464400ac0810079000a2c81e208405e3000260808a6301e4004608000bf2568c080063fd044001e080359b01acb880540805eaf00027080300804973000870803249fafc01980312bc014208012470878e88002072b8400240800dc9544c1c8016080107941d2a080500800b8905b540807606ea24006608007ed0a2648800e213df4004e081910b000170800a11baf4007e382bc000060803a2b0055bc803615a3f800600730080024785640007204fd04011c08002f901cae480f610a788024c2ceea0002a08236d500025484ae08000f1080024b05b831008408015650a7a7880320e48d400240850cf50000dc801c4fc50c006e01c5f8005a0854140010080374502ccdc8050,
  0x8027af00ac2c805cd2f1c4009cb9ab2c0166080034700c1c8806e0801c2b00d10c804c1e2cdc003208086d1000f2080280943b75000030807860dc20007208043af03b4b4800c0577ec009e165c080082096ef290000248084089c11900003c8014080046937346c80480819f6d00111481020818e630006e0827a0887aa30000fc80ba0800de7040038839008000e32b3ae881320800d010036b4801808000bf080037102aec5000208002690800347008c8100600800655003d4080189146b000542e60b800420801f67001e34802808002c50054b4806008008f53afb9c800808055f3002734803c08015d7000e548010638f64008608019ed000a608010080ac63000480837a08002234987f4804e0801db7000a10801c49d0b800020802069014594803c573b8c003c069f74008e080f0d3000288801a0802029000f8c82700757b4008808003d70ff6cc81109520dc002a0801ddb036c70808801b300002a080281f0b04848024,
  0x87cd8009208905b9000074800408014990255cc801e080016108001b100eb8100123c2c4c006e08000170e4980809ab9abdc001e06ec700116081ea4500013483220800e1700132080921dde5400580803aa9071c1c801eb47650002a080074f0023dc804a082fb3d0002988004207a20003811abf001480332a0015c08002e30b3088802c0dc7f0003c4a52080090080612d002c7880c4032310001e085bdb100015c8014080af7f003bcc80d0080242901c80c801e0802ff9001470808001b71000366ebb6400720800c5f2d26e080160800d3d05ea4c80140801597015acc801608001518de220802a085134008c094445500001c801e0295e800900801877028f8885201ccb18017c13d26000340801ab9010f08805a02a5c4002402f994002a08035b7001068802a07cf440048080036d02f5d4802c05e4240024927ddc002208685570000608036,
  0x800e95011c04806647aed000b4080399b057c188014080c7d5001fc0804c080cedd00499880120f471c000c1bc63c00260801669003560800a080f8210005c48024318e34001e0800805002e08801a0806d3100157c81086f0724000a0804bcb028b30806e08038ff0004048004734b2c000c080078d081204800c082f44700033c803c06ff3c000c081a5c0072080363701cff88146d8238c030a08019db000fa8801e08112a50019ec800c0804ac5000774802c1ca9a40010449ab40036083d447000150811c0800f25001a48802858e528009608002cf08003fb018b7d00a208232010001c8801217333402dc0800a7ba858448030680bec005008011390240ac806a08004551bc22880c808001cd1dbc48802a08010c13b5c04800c0c387cd000004806a0ac66800320800761003934800605469800420b622400cc1100b4027c0826d2f0006a481983aefc4000608005bf00b1b88058,
  0x9e523c044608001e703aa0080641ce168001a08006bb388a248004119db400300800f9501c17c801208000f1080017f01240900020fa714000a16aa6000021484140006080083f322df0802a2d33bc00603c658c001ea90900016c10c998001a080204d0008b4800a1820a0001808016f9038cd08002080003508000e922a8b5001e08061b500491080120ba775b00000480642f5f14013e080e9e7006d388018080af9f0016c8821c081ffcf00036081da0806f1f000d4480d46ba90400407f082400a4083648d0007cc822c08000c708003010987cd009208000490800067549701008417cd880076417e7c004a08010f300c7b8801c0a7040003c08000d30cdcc8803e080038b00b69c8006081a75b000640806421cf7800447bf71000ba080843b01256c803608003c71cb7d0809a030b94009c07ece400ec07de1c010832078c01ec080013303c3d480f0100107300cea48034,
  0x8013370070d88064067d70000e03355c0022080141b006d50804808001cf37ab20801a080049d0e5de481da082ea2d00005882ec08016150fa560809e08b84400040802c770170c48012208878000c08000a702fa6080ec055bb800040829e9f000540801203a0740008370834007c07569c00ea5196c0008c0802eeb0008a8837e2fc5f4001ed8b41000340800239008988806e65f4ec0076035f40003203e8e4001c080863f00f12c801e08018d7000bb880b40aaa0000960801e13058d04804a080010d08001eb0b29c1002808006bb1190d08038061a80001e08003590110e4803a080026500b9708038072d6000540865449000148802808179e1000738802a080178d004344803061122c000608029d700724880cc08022210196b08096084e9d100032480425af42000060ebf8c004e0809dc3000be88024d3f2f000540814cd10002b880de080387d03960c83c0,
  0x2ea7000260803cdf001e1480d0421464003209c80000a0080015b025a408020ad6380007203aabc00300db3d4004e0d8c200034075588008a0811c1d0007bc802c167f5c0042050ac8001e077e840016081f825000120807e57e58c001a0dd8d00072181f94002ad46f98009608043bd004dbc80906ceb9400ba094742b000028805408003712ad4f0816208002ab00bd1c80540407bc002e080002b0b92c8801a080058f0030f480240b82f4000a08091bd0075a8805a1096a4001208004cf076ce0802c0800e8701b6b8807e03166c00f408150010005ac81d6083b4801ae08028ed03e5d480de0801d090035a08014080085d0c5fc88022193bb400060884c2b000048807e080bb9d0034bc80e40807b770057b4844c0803e65012f14800667a60000128ed06c007608b8300008080026932ea20801e08c58bb00002c8006,
  0x272cfc0094080f15500024c8458082132b00024481e4080201d04e66c80062a7f38000808003a949dc1880340691e0003e2b6d0c003c0806b5700068c80060800a8502f020804c0805a0100c10880420800133080020b042235002629f21800240804c5503ec308054b80918001e096b63100002c802e08002a508003d100b49100061396ec00021140a000a6244b0c0048080170903168c804e080116f0013688572080224f0024ac817208000b5406fe0806e08018d7000b848046062fb8022408007c9018830801208019b520219c806405c9c40006081267d0011e880140800259080059f00e53100240ef4980040080039702278880140813d8d0003e0801008001e704f740805a080e8a900021c807a025e98010c0e8800003c056ec8003208051e3015fa4808a080321704e59081b408005cb0076c8826a0800043051774800c0800b6501bb4c80560804e3700055080dc08002bd08f77880140801241001450802a4fbde40046,
  0x81e7a4000a080112d00dc9880da0cefa400967b02c80028021f480078085bae70001688032090e335000014811801f0a400080808f4b001394813802f92c0036022e28023a3c2ce40414133ed400ae661be00028092e94100003080320800a6779a4f48070080219500129c800660fcc0013808004b1016b90801208086b7004a4c800c08dd7cb00002480240801511013e3c801e035eb0005a08d02400ae080062f004e0080201a95c000e4082855b0006e8811e08083b9006d1480061d2110006c26e1b8004eafd4e40026918af0000a080038f087534802a07627800080800d4f50b948813808006f700be78801c0804adb0044d080060d092c0026082250d0000988046080102501176c801e44e6b0009e0802867000d84804066ea3c007e0811bf1000168811a9b586c015251b9e0000408cb0bf000018805a08001cf080023900890500b0,
  0x80c4550011c4803c6c414c006c057a4401a408003d77c059c823cb22e14002e080acbd0002b880022a146c003603fd280030080026b3e1bc880dc080164f0029d080922e71140342082827d000178806601a90c003c03d4fc000a09bd3000740b5a1800760a8729f00000c8042080289f01fc3880800801367000ef8801c080314b0079e0805a51ce1c002a01d5f800381a2a6800dcdd9070000c027a3800500807e55010108801e08e6340036080011b080014b05d0d1000a08003e55ad1948074080005906278c81068ce48800c608008050070bc802c080087175715481c670c758067e080507701002c80080803d75009314802401a834006456ff4c0090216294000608905ed00009080320cc7b7b00000480120800dcd2194a8802a01a33c0036080076d02c04880a6080448f0314948038105374004e081500d00143080460e8e0c002c,
  0x8618d3000160808e08000c501910480360800407003f1883b0080311900af588040080007f022ea880262bcec4000a126ee8003c0800161045ba0801e9c63b4002608090af0038d8804008004cd00cfd880327ba84c01ec01f78c0004095c60700000c80cc0800ed500843c8002d6e268002808077ad00d2a8801e08000d3014ea4801e0d78500032080037101649c80760806b39000420802408008a507bd98801a066f34001e4ed80800cc041ef0008208000df02e0ec82340bbe9c0044080092371875c801ed5c6e0000c0800409878d3880108e64b8001a0804ad50013ac80820b1f90000e6f4004003c080f7bb00043c80360a608b100001083d6481a94005008030df0037fc802e0803bd1002e68802a08003cb00aca4800c080041b2ba63480320801b65000da8804e4e049c0016527f700038080006b043d00800c080258d0158088012080119b004204801c2f4aec0054,
  0x808eb1003b00807608002a55b0464802c0805a6701c25c80040967ec004808008ad01836c804e0806fbb00d4b8803e0800f3103ed6480f0315f74000c178174004e081ce1900093881ec081e83b000620848025a5a0001c0800ceb1f8f78808008078a1000b6880043c1da0000e468dfc005e0800305004a5880124edc5c00d4de1d9c00a622c890000e349aec006c1b3fdc0046cff5d000140d3f18005826587800020567340022080cc1d002250805a0800b8d483a5c80380cf83c018a6a20780290080049d00e128807009bd9fd000018807e057474016a083ac1300011880d6873eac0014081a9450005748082080127d01d490803604d004000e0237e80010066168002c0802a1d00137080100802b6d004530806e08007db0032fc8066039788008408136330011e080460800fbb00543c808a0806db700618081a6080040f008f6c81aa,
  0x71f9d8002e0590c400140801cb500bfa480400804d3300947480ae080510b035d788066b65314009e39cef000729dcc1c001e081bfa7000a10806409bf8800489cf8b802300c63f80324080152b2bdfb0803c08002dd080031300ec0900f4080034701bc30805c08006170b7538801c0813895002220807e08000fb011d24801e04453800020a02c73000014802805d2dc00c80910eeb00001480780820cc30002bc80640322bc0036080100f1696e0801e08000b31c395c80260811881000718815c2fa76000340803c17016cf8805a375e64000213fb40002e345c9c00020804d59000d6080e808007270ac59080e61150cc01300c94bc0090025c4400b4080075700f2dc827e080007f16daa08250159240006e080186705b63c80520de540001a74b36400ac8a56dc0066082634b0005b880a8abf618005603572c0018146674001e,
  0x3783800940801c1300138081a0080da0900034080161d0b14004a08002f5025d8080120800b650788748030080a72d0097f4801e0800293007e4080281875900012080095f00a7048090080172300507c80a20e7528010208008bd00410480240680640038021c2c0040047ed4005a4654f8005c039bc0001201d15c01bc2112ec028065604c00200214dc00220801855000ba0800c08014e30374888068080348000417ba70006e0d8a640006027a58004c0802795009c90824e080d4330007e48028052fbc0018049974001a080009701e460802a08408a70002a4822608001a508003010135c101220801c810021c4804208027a70054088006035b84000494fcd4002a08002875d1bf0814437978801f2092988300000c805c0948805000034815a08032cb000f788044080155f08fe9080061459640006088e24d000028821a7307c40056,
  0x7d66bc001e08001cd0d62b8801808009556e643880045a86d0009812f5c00072b606e4006408032f900bfc48042040a100078105360000e0810d350008e48078107344005857429c0044080adf300125c80520808fc9002fe8809e922dcc00540886dc003aaefae00030080020b036d80816a0a591401740226fc00dc6d218c001a08011810fb10880040800f53006330801e0800b6f0ab59480ea2b74c000600801d69002100806008009ad465b4080ea0b41d4010416f96c003a0a2f90002a0801ec101365c80360805b19005a90807207db74004408157e50033f48064082075900012c80a8080286708355c812e080422300415080668564bc004c080184900405c806834f2a4010c080007f056d9c801408009d9006964849e080044302906080160809ef9000a7480080249ec000a8a3c3000500800e7119ca90800c08043a5000e488078,
  0x810a750024cc802c082401f00040c808208e3db5000048805403747001a60805029008ee481800808945003d9c800420dbac005408071150002c4801e2344f8001408077f300083081480800035080010d0585c1004408090c50008188028033e58002a03e10c0066080051b1b17b88066080026b66b70c8036025dd0002c080040f2db58880120802a6d00c724801c2cf8d4008608ab7e10000b080d8082225f0006a0808e08ea17b00003c811c08003e51e91cc804008005511034c480cc080553d002d2480420876a0b000150813a08001b1080064700fd1d006012a474001e4a9b400052083f5cb00003c80b4080025742291c802004e54400060800d87097b3880100220080090080dabd0018188380351fc8000608003df24deac801208000ef08001070537e9007e851d34002e01b4e0004e08080e1000d8c82b408018a700231481ae080019908002a5053ac1000c087e5c9000108800208058bd00bb2480282f7e4c001a08017e10065e0801e,
  0xc7d18017a03921403be14ed5800260824c3b00025481260c12b003a80800de724d1c0800605144c000a01eba000bc08096c1002228802a0888a4001c0830257000a5c80480b751c003608bb1e7000060805a08006550c7764800c2b68e4003c082fd85000a148050080215b00229c80700802353000da4800c08031210019ec80366ebfc800140800fe9080b308070080134f002a3080b40817e31001248806e0664cc000410412400d20235e000da08086c500bbac80520869e3b0001388030080343701735881820425d4006a080076100273080080d60400010080008901d0a0801a08010f100b7ec80243bc2ac00d008059170096e4803608083330029e8803807d1f800a60ec844010a080077900e498828e08027c501f7bc80ea0ea9b80022ce4e340020080bb4f0059b4803a0804d8d0098a0813e080008b08001a517037d0170080030500c2b480cc080038f02a1e4801c,
  0x8c423d000028803c0800397005c30802a086dc1500016480de08000c1080049d028ae1001c0806719003e28800c081e265000ed0800808023270011c08058b208900012100013952f674800608021d7000ba0800e08049e701f12c80220800fb50c7200800208020e701321c804c0847f9300012c804e09934800602c9178003c5f3f1000541f1b0800421eb7240042038d60002a0833be70004bc800608144c1000480803e04b2e4016001a9f400c6056bf8001e0210fc006608000f108002a501ab51012008001331fdd308176080048187c25481fe0af3317000008803608001d30bd674807008002812a7efc802a080029501741880200801faf0050d8806c026330004c08001f300970880060b47a40060080085d004614805008004eb3189f4803408083dd000b1c805608013ed000e18803408001fd030cf08044080015d062d88806044af38002208010fd069144800c0356c40012022578002a08018e500be14800e,
  0x23a0c005437cbe400300800c5f83ba94800e024a00006c6fc6c80010b66388002a14526c0044074024002e0806713000270803608002f9058d1c80b408df24000608042610080108024a7767800200c0298008208018d10054e480ba080136d278130802c0812239002ca8806a14e28400866d68880052080371b002ebc825e4189f801d608056ad000c1c80c60802c5901922080463cd4f403a8080d6550003cc803203c760005e0800337004bcc800208036f7005aa0804e0800fa7002dbc800609f4b4300000880100276780086080006b08000c7033305004e0803d1f028330801608000df027654804a085ff000ead97284000a5b85e8002a08002650a70ac803881d904001820693c00041569e4002408296b9000bc4801419ba6c0024080aac5007814859a035ba001f2080025f03670c8030046244000a08005cb1876088050,
  0x158190025407fa480082080142f05106c80963e9b6800060801bef001b0c8036080067f0318c08050158860008208390250005948018080048b00351c80020ad6985000008801e0821df30000c4804c080281f015b1c80e63275f8001c0803d3f00639084b6156dec003008b71eb00009c803208091c10010a080300800f530c0d0080760803ea100054c80900805e3900417c80020800841001ed080247c33780084116c2000160236340014080074b02d904806408318a900096c80260800a61009cc8806c08011a503bf60801601e9b4001403191c003a0f5118000e1be95c006c0801ec1004cfc800a0a557000f20a88fc0198c2c3fc01d40802e0300170c83f609db6800d81005b8007c0801fd300e1c080aa0801145398864807c034c44000c08049df0008ac801e08007ed01b12080960801a87009dbc800821fb8c0018084782d000214808208000ad08001850194d10006,
  0x2480c0016080032b08ed2880e415618000568aefa4001c1f404c00620ec338001c0800035080017b82152100f0080022d015fc0801e080f40d002a9c802c085a28300004c824a0312a801380826680044b260a000100b8c800006350994000208075eb003950803c08019fd040dc880420a5344006608002e3080048100791900a20801763021f4c80d00671c4019e080091d022f9882c408065c5001b008060735cc00018080051100a890800c107f28006e17791c001e0802f110015a08060080002b08000353534a1002a44100400480daf6c00240800cf70013c48028080022d04f5248020080017f086cfc803c08046d50166b48052028e18004401e4c0006c656b48012c08001751f4e1083ca080a0c004a04442800ae0800a850225bc807c084ce49000054800608128890008288036080010d00edcc804e0800cb5003c00808008024190e4d0080ac027768000c,
  0x21a5c00cc080044f6cdf148062029348003a08009d9024324801e0803707001518803208007ed0b539c80a008002098c2cec8098086ae7900016c82bc33213c006c08016450201fc80f208005ad073b80800c0811eff000e6880400235380018080011b00eb6880020a95ac002202d630002407033800140bd800003a08006df0c983480d408081af00548c82c208004b1006360815e22cb1c017a080202700169080fc080793f000208801808065710058b880643d1ac001be080050b0a6964800a08033b9072c9080e4082ff65000108801e080e2c90008f4800c07263c007a3669a000067939dc005a08aaeb7000020809a0807b2b001a3480080800493005a8c801c0823437000e9480f00689dc00a403ed74016608309a90002d080f00801e3d000a5080f2080055d00357481600803dcf01e84c81d60803eb9003bc080b80801537072c308014505bf8000c0741d00040080c623001a70800e,
  0xb384e80084080016f220ec08044052c18008e7372ec008c080026b007c9c8112080cf79002a608008026dd00006025624007e07904800040800067027b40803c0893d25000048800c08007eb22ad30806602b61400ba0961b00018080158f1df1c0803e0b9e34003c0800c070012bc802838759400c204806800040801f0d0038d080f20800c5f06487c857603fe200084074a08001e7bedac023420e7ec001e080044f018f988022080076d0026f480423518100024027e8800180a4ef800020802f7d008e1c8046b8e228001201bad4005c2a790c007668a660007a1c756400de080163d0a87108030083df070000508016084b26f0000e4803c080050962d36c801262ac780014080048b0190a081ce497704000a1f36b000d808000e50ebbc0803c7e5e68007233af8c00240801acf00fa748084,
  0x2effe8004808630cd0000b88040080b30300121880423b4b34001209d92000b0039d40002407a7e80030052e58000a045f3c007408002a524f274807c16305c00120802867000780809807a7500042088b29100001c80d6953a6000440800305573578810e080096b0064b48486080047f5ad19083a804202000224cf854002a08013ed0dd568803c0800dab002fd0805409a7c01000018800805eb98002a57a004001c61c9ec003008043330016bc805a08013f30b8128800c0800907001ce08044042ab8000404db50001e080307100258c8086080ca93008d5880102754d8008c53659000060cb3a40028477e940008023804005208004191e9d8080c008016cf00b700803008032b70005a0804801bcf000aa08125f50036a485b2809fa800720801319008b1c802e23dc780014100011901cb10806c0655480028,
  0x261840006080448f02ecb08054138a38002084b6c80018080f44b000278811208003ad004554802a0802831001da0804207c68c001e11d5a000300801d2103f780801e52bbac007808129e50000e48074038d5c008201a5f8009e0b9a5fb00000480dc09119730000548386045598000608002830f72ec801c8158ec00065bea98004e08008a51231ec809c2ed60400028f23c00012697a8c009a30eb68005a49caac01020b7930017616f03c00e4080046908005d50039ed001c0804751005334804e0565c80032081250900014c814a323710003c0800d0f21c8c8806a02cc94000e08001bb01299880840806439002e4080522800003c6eba4c0320999e8004655bb640048080067f43e78c843408034c900067c817208004810348f08066186f84004ec7d5f800a408030ef0005e080240802a550149d880404b98e80080,
  0x1000013249bc88022313434005a04eae0006008021e9017ee0801a08004d52a119c801203eb780036081fb0b00007c801008023510006fc80020800a9701dfd8800c27782000840c5d68003c064760086a17c254002208bae93000018801461fea0000605dd0c0042022e50000448ea480078080354100de18802c0800313065740806a080063d0117b48032081082f000658800a080078b00465c802a217e6000500800ed525120080340800f6b002f888020772238005419897000400800b8908dff08020083ffd70003b0801c08039cd01ca888026080017b08004c700977d0096209540004e15c014002254fa200012080010f2478cc8018080009508000bf09f39d003c081eb6b0015fc813e0811cc50004688032080de2900247481c253b21005c40800dd31e9188821c08018b9000df08006080006b0248e48036055a48001008025ab000eb8801a4c7a5c00160800b9308f628801e,
  0x46b32800180803071000e98801e0fa24c001e08008410358a08052091239100002480060802b7b00c3f0801e080031d00891c818e05121800040767d0001218c5f40014080551b002b84801c080d9b50001d48002082322500011880360e850400be080164502406080da029104012c5fa9dc012a08032f9000b4080e6770e34008e0a3f6800bc59c4a0016008005d500696081ac08006fb0e553881a809dd5800fe05d65c0046cf8790002c040fb8000a0802197014a54803e5cca0800244991c000820807b4f006aa4802c0bfa927000004801e0800dff1aa718801001fd88008a08003353c8f4c802c0803be10026548334100002b2db49c801e08001c9548b0881ac080051709952080be081b2c50020948174d2cbdc004e4dfee000e008216000060807ce50001cc802808001d308003590122dd004e08008ad02593880c00800b9b04d508802c1278b0003c,
  0x84480006208011f500172c802e173ee000c23f55c400a008062d500329481680801dd7001d34808a08000ef080010d041a79003203c44c000a0808fb90012c0802008003055cb400800a08016af0085a480020802b3d0025e8804237319c00dc08012b902e98c801e080296500da708162080bc6f00053482400efcf400140838f5100053c80ea08046f90208708078080047fbfa1c080540ef1b80054080657d0177d0802e21768c0254096e8400d20807079013e38801c0805dc10014d080123d48d4004e1b7b90001472de28001e0a741c000c77a524003a06ee20000608546250001bc802c08009e30114dc801002fa3c00143929240090a0f73c023a0800e2700116081743f56d80028080ac4f000528803c08000b308002a50b3011015e05d4940058080015b080023304fa7d015008005cb10ddfc834e01f6f80002081b6dd000b0c800a104b5000380843441000040803c,
  0x80f2db00279c80265e838000420800d812da1ec801808005fb67238c8084080169f0074cc8048080022d11ded480a6080044f0661c8828a081918d0000d4818a13dac000146a298800760821dbb0002948050a4801c001208340ff0000b88034180000708000a73dc98100541816c8003008282eb00022880062b6e54002c0d304c007e01b938002a02f33c0004b0634c001a080334103c4d8808a080121f0044cc802a45d8a0003008071690004c0803c02d56800884a023800080b195800d203b57c00b40267c4012a2c73d8017a0801bc50808bc800208000c529699080360402dc0046080035506aa88808c04acc0028e0cbbf402be0808f59000e3880e408027d1001f60807008001b1859080804e08454c002008317830001cc80400808c5d000c8480240848a870000b4802a81f4f8001e080004719e5348032cec168002a593bf4000a,
  0x6fa0d4003e08026c30009d0809008000a7150d908250080121f0329108338080253d02b28080f608054d100141480346ab45c0020083fac9000184801c052fa400480800df30028a480d80822cd3000924800808054610027ac806a080222b0dbdb0803202c9e400c40800ffb002c4c8156080af09003e288050060f58000a080013dc95c7c803208c1553000020802a01f9fc005e08a3f000a4038b88026a0804dcf00166c803c962e7c000a0811abb0003488018080d7a7001098803203ef5c0222080022d0ff3708172187eb400fe0f7250001c08009f7002478802a0800335080043f00fb35000621865800440802983022bb0801608366d30000b48048080247f015f2480daa5ef6000e8080001f107910803c0325980026062d04001808061390011b4801093bcdc00a8080121d0091d4806608000350800047223da100500809feb0017c0809405c47803fe0349cc000405190c0024,
  0xdbcbc003c08006fd0bf3d480160800bf500b298800e080281b00097c804c0800fa10320dc80180800a2156b7f48014037d74000463adc400780acd7c00c008026c902b5fc80020b4c10003c02b088008808006fb003648800c08000df011a308030080015d080095500c0910018080076d7015808002080521b001fe48150200000588327c8258080c37f000514826a088dc804a8080586d000ac8800c084dce3000090801408066eb000728804808001a53e3cd880460804be5017364800808004d5006064802a437698002802bb780018080001d2941088036080010701599c80061e8df000060ba4d40024269364003e08000d33bff8080161793040006080319f088d88802a0801aff18228c803c0800209080032b0450cd01dc2fe2a40036080235301faa8800c080013715d6c08030081ad770015a082460809ab7000a84800469cf0c002a027948002a080052708005bf002d9d0006d29d9800060801d6300aca48030,
  0x8005ab0036b0800a08008ad00279c804ec5b9200006046b840024080de3d0003fc8036080099b00ab60800808006a300c3d08168080030102020081480801951065c7081b85000002c8c71ac05e0800a3d00621cc4ec0811f510019ec801e090a50000e080c739002ee48028084975900005480840800fa331e084802a0800d2100136880b0023b280004127e0000020851bbf0000ec801c508044004408028ed000ab480844074bc003408210dd0000cc80420821bff00007880120dc584004a080025f7dfe308012082d47b00008c800a08006fd0bd948802c08003fb0ce600801e0985fcf00001c8022ac488000d8992fd0004403a348000a479b44003208011ab0472d08042080d0ab00174480842ca95c0034081d7fd0004a4816e09ae0000482f20b000b60a843c01f203f16000ee0579b4041003847c005e08000fb080010f55d7a900c8080009d0422f880640800047123e70801a,
  0x8017b3028a10802a08002e308002ef008d550084080025717a15c808a3818a000360c3d44000e08013af08a358802852f2a80072080055705bd048060080011b1f518c8002080005308000b303aca100340812aff0009788002080017f010b5c803c05328400460817317001050804e080116332d0e480a808000fb268a7c801403a78c002808059b1000ec48002080862f000548800a1bd95c000c08040eb01bd2c804208008f50afb18802a08f514002444391c007e23d9000006080035b039fe4802a0802e070034e0803e0800f5b0045948118080221b00570c8014345cd403be0805003000390821c8b7b98003e2c6e6400e25113c8005a0840c0f00029480480e54f400b0081b6230014e480340800e8f00210c801e9e83b0000e23dab400b40803ec50019248046184c80008002d380001e080215b1572f4802a080690b01beb0806c0fbfd8000626035c007208012af0035a8806c,
  0x88e9e700002080a00807267000ba0803c0229f8000e1e547c0024080075725daf48072080089b00b02080340816dbd000588801a080109d0056a480640800359cf312c803208008333826d881bc080025f00efe080cc08086990005a880fc53e3f0006c8d71a8042007ea28016e64a834008eb6694000780fa8f00002083c60d00018480040801529001794800c080001f178d4c80960806401002580804808e8525000030800c08026270a1f2880242832f0000c06e6280056050d2c00f40800241080069d00e28d0030080038b00549c80a808003a150a6fc809808039eb0355ac80180801ec7000b8c802e0a72380018042c18003c08257a50003f0809e14e714000a08002f982f68080660aacc40032080076d0022f08022080016f0800833009b7d00241c96ec00801173dc0210085822900017c8120080179504bc7484ec372e5c0034080bd670053ac8030080b1bf0015e4803e02b3b8001c,
  0x177e8000c00826ebd000200856a0241940078144f7400400803a51001cbc804e0801c4f0424e08014080078d117d48800a6e757c002a3b62b000800d17d000a6080030500564c800ebe28d8001c357ff0002601d03c0040023f1c005a0801bd10315f0809c540378023c086d783000140801c0800443004c98805608005fb29fbfc805401ffe400b40805035000a348010080045505886c801207f5d800f64ea6a4009c08853c00b015ea8c028008000ad080013d01c5fd01163e05880114080035f08375080100811389000870800808000c7091a80802404f2c8001c080026b96db0080060dea14005008012bf006b0c802a08000e5203000819208006c500436482ce08498470003c080d207cefc013e0800d795c2fe0800608156a700033c801e190f3800066e1fcc00080805e390002fc8040030aa4003c081c631000084806e0805e690014488024,
  0x8001a56973448002113a50005408010a3015148802e0f4d1c000208000a708003df06557901b40496e000ba093525700000c801e1f23f00062970904001207ea18000a080f1fd000564802008003a9135004802803021c00028457a0006c03dbe80052a205c4005008003471ba234800a080052f06dcb081b208002cf00700c802a7d19c8002a01b0f4024c03ed8c010608002c500828080800802519001180800aaa8d0400a2080048b08004cf004ea90030080005308000594a800901020809ef50064ec840a087d4fd000070800c2243c8001e080044f7ad2cc806408000b3015864800808008bf08a3dc800a08001b7080029500acb100ba08015d700c834801e0327c0005613b7c40004080091d00c03c8014081c645001994801008005a7006abc809c0487ec0012080797301a718801e0806053026d84800c12a9bc00a2080014b11a8d08038080035570052081780dd610000e0701e400ea,
  0x10f434006005405400020800ad9008408803662acec001c08090e900039c802a0802d610460e0801ed8f4ec00ba083c9350000f08030032f70001a08019cf00110c80580801159041f9480140801a6b000a248060d57264005408821410000348096020c90001274264c007c26786400b008017c90337ac813e01c91802980378a8010a7afbc4011e080007f0800089b26d8900504610d800460801c3d06f36c802c08dc17b00002c812408001b708002410149c5000c07e5640032080bf710008908016b7fa140012080dfc30008a08008080095f778fd08160080010703d71080421f295400a404e134003008040bd000424803c0c9d24001e08118bb0003708030035290004208040430088b4808a08080d701553881661c05fc024608127bd0028e0841a6a5f3c00440838ec70000dc802a41329000b452c328000c08001370af0708054081fdad001768800a,
  0x4339800060806553001794800c08008bf96d7dc805c3134e40052080010f0271388006575d3c00260649c000100803bd10051608170083907f00004081ba0801ec50cedfc81c85a774c04a406ef4c0048ac065c0014179c2400300825519000944800a01ab3800380801a111b9c08805e777b040048080016701a7848044082f54f00091c800aa81050007808005d517b50080020800095188c9c802808263ff0001a4804a08155b90003888006984cac00120f5738003c04e970003611b7d40048070664006c080ed41000de4804c080028756c01c807408054a900154c804e01af8000520802903001dac8062c66958006c1efdc0005acb93b400ae0800e75060fb0807608041e70003b480c008007bb4a58cc82a8668bac00aea888a80004080019108005c901b87100386fd3a001900859deb00018080140ea398000c080755f01acc08232,
  0x80024b007b408160080327506990084d60806a87000c2c806c4ef50c00700839c13000054807468398c00ca080026b00b5e0800208012fd008abc803c79f78c000a0903d050000308080080079d0059b0803c080007f151238801e0823d910000dc8082080292104ee5880da333a7c00be3a7f88007408101330004c08004080a351001c68800608000fb0800287019e85003608007c955c2c080240801cf3001038804e0800c11001b0c80060800185009630805c1456b8004e080060d0f691c8028ac967401d60d9f00018c1affc8026a1c9654001004367400200802eeb0105a4801e080044f49ba88804602351400e60803fd300fbe083f0080319f01a840805a28430c00040cbde4000c080a5a30003cc803cc45954007e3db918000c08006ad023ee080140381c8003408000650800241093f91001208005b3058134803e068ef0004008025730014d0806808000b501cc6080100809ebd0024c08054,
  0x830af3000688803601cfdc00061bf560004e08006a3507e2480280801d35004b54801a4fe38000820804f870008dc807e08000fb0199808012081ac5f0009fc800c08013bb00a644801e08cd40500001880300dc4e803de21032400126b4c4804fe080052f00c3e4801e08005b30dcb308032080452b0073348084080a64b00cc4c80c0069f4c004e1ad9980022055ecc001208005ad0dbea08020b4ce6000420cd424003608007610559d080102adb900008080049301cb40801008201e90004e08044159998002a0800bcf001ba4804c03b664000203bb88001e302144000a186be800500801ca307680880480806c350002688006119f54002205db2800380800b8d11d578803c53e7b0000c03ba68000608021410008cc806029be34004c08002ab007bfc801e0805df1028758809e0841ca100025c80960801e01000ef080c40801c2b012a088044,
  0x4afd00090082e3c10000908018080078d38df008008080d51f000190800c08003730059a880520802e93003c548032090fd00018080050330f6a08078db0ad0008808015370124e080680cd670003608334ed00021480a0080ee21002a9c80080800ae700a15480346215f400741ee6fc0052080024b2a71a080320800af301a64480580eefbc042008127330003b4837ad1880800044a3bb0008408022bd003048804a14acdc004202161000282b07a000080e4e9000220800e3b62826c80380809f6d0008b48072080d21f000c6880122d22c400a208003a9668f3080a80f8c000040023880003008012b3000ea0808a0f8034001e080d289008d90802c19b6980012099694002e08040db0327d8800c05bc2002b201b51c003608001af08ab70801a08f0ff7000014801e0803853022ba080900805453000f808036743cd40024c1166c005a,
  0x2f2f74005a08002f930ea30801e098184003603aba800065d8694000e0804b85001e40801c4e4038003084fa08003c08018d90130b080300d2090008422e138004e28dea400380809841000dcc80720821301000ab8804c0698400018080017b1f1010809808008bf3800e08028030390005408029e3044cb8802c0803749026e90807e08ee87f00001c80288e545c00f608001eb0f8ef8803208015410b8f2481b6094c4800de2805dc00401f8c6c00500e9c6c00820a1808001858750800840800737002a30800808007cf0072e0808408026d501871881569942440016171000001208077f90070ec8012080007108000df435a09005401ce9000240800151080019902b459000c15147000020800eb100334c801c2e040400de0988af500001880e608012c1001574809a080405d01921883200809bcb00fb088352543534000e7c28f80034,
  0x800e6b0f1f2080b005ce40000c4509c8003a080450500f30c80140458bc00460800eb90052808002080333501ed04802408e7f3700001c802a080002f080003b2292a10058080014b08002f5071df1000624a71c00620800805006760803c0800c4100aa68804208006bb03cd24804661b0a8003c030ba000420800cf701cf8c80ae0804159002b8080360dd424034a15a78002fe080028d01d9ac8008032e64002e080220f0078d8803805b8380012080009d61fb4c802e021d3800bc0800305342e50801c0802ae30b86c8804808bc13700001880140800083036640804208018d700cd4c802808411a7000114805a08a3d1b00001880d408023ad002d50817408004e11216488058a4a678000201a40400280a6674004808001af00d704806009d2240080d0ac0c0024080393d001864830c080467b006064806408001f7a16e8c82604ebc140034066aec00120649e00030080042d094980801e,
  0x2e23c002c080017501031c8022080283f012ca88050d2128800160816bfb0001ec8026206920008a03b20400760515a00072023a24002a1c91b80038088dc97000028804e03ee4c0060080062f033b2c801001f1940044082cfc30002b480060a85199000008801c081ab8d0001b0811429e63800981ff0b805be0803df301e9c480de0800af3009b60808a0801a6906d7a480049843cc001409058ed00004c805408004e1028e8c803c03bf54002e0800061c6b160800e08026c901ec2c8016a5e1780044080f75100275080040800ddb04ac588038080f2ed003ad880ac080032bb71ec0802a03498c00c00243cc0198028854018608022030cc2d0802a0eeefc005608001370cbe30807c0dcc98013a0816efd00235c811e2cdd9801280800241093ff8803ac35afc0056080130d007628803008016b5038a2880105ba418024008007c3007ab8803c,
  0x5b1cdc00780802773000bac800e0800a752d4b98802402e7e0001608192470026ac801e0800427070ff8802c039a600094098ef80026081823500067c85080812c25000a4481f43bb48c000408043b5000c84804eb3367000507690300016d8bbbc0032100001f13d960801c39c948008a0877ab900006c805a0316e00024080085f1e712880420801931004ac480087f59bc003608009d90051388006cd22a4002a08010852438a8807846697800041cb54000320806ae7005e5480780831009000184803608035e7000800808e391aac002a0925e4f000030800c0800fbb3f1518803c08028c100060080303ef5e000380816d8d0002f0808408006bb00def882560808675001d3485f61e48100060080dfb700203080040809ea1003fd8808c08014751b4e108094080134f003648803e08047bf0009d480280838440042083917b0005288026080335f0005848016080d495001a408036,
  0x800277034c8c8092080183b000a288058080c641002da8800c080009d08000fb03a021002a08016db10c5e48032080e18900194880100800137c80d18803e06ad2400160808f1d0031e0802a2c62a4000e080357703a3708022074244004e08080e10013b0800e087f6af000134803a08008f506e880801e080346900f6fc81280ed7dc0046c8713800ea0215f40140080052f02cb3481060800a13008418810e39b52c04380800709002c7c819e0800dd500eac0802c0800241013918802e080037100a68c80180251c400448da9640018068f84000a0800d8508b95080aa048dfc000a586c08001a0a20681000014808a081d52100056080660800047080015133b865005408098fb0044248006060c20001c08007db659088803e03b7f4003c1a4bcc001209be519000010802208053fb00062480241a4e340032032ea00042c82c540078080d549001064802408d91bf000014802a082ab35000530802e,
  0x1bd0d4002a0804f19003420801a1665ac005208053f5002388802604117c001c0fc2640074080017537e6ec800a080028d060a08801208002dd1513a48032b5a9c0001ece2c9c00240f2efc003404025400080801e8f001e7c809c081d13d000b3c8076080326f016920800212f04c00220589c8000c080022305c940808008004a9004ac0801608009550816b4832a21b4c00558080b9ef002370804a080142101d0d4806c080059902b4e4802a0814e9d001ab080460801025030bf4803e021bf80030192308000c0800053035950801066cc90002a0800b2d01c1f480024444280004090ae8100003080b02694d000b408000a708001f30bdb4900222a783c002008014e700314c804608000490336a8800c0808f2d000ba08008080892300127080400f1e3000b0037190012a2f1bdc005c08001751dc6448642087b80f0000208016080163300573c804a080188f001fa0806a,
  0x805567000f9881861398c401180d9a7c01923a4d78012c084c8e30001e080080927f51000010800c034be80058080003513a778800648a2cc006210f4f8002a080417b00405480a86e0c84001208002bd3656f08004c1da48004a04882c000c0800c6d002954803c0803ebd006dc481740802d9d00fa948544903c240030570ec400021bf490005a08002930eff24809a0ab318000e56a53c0022080328d091068800608401b70002648036082d40f0003f080b60800443080064900923d014e161c5801320a57ce100000c805074f50c000a019ef000080857989000080809408000650304f88008080151f028678802a083c5c002808001a53d809c801253f580000603b9f4001a08001af187f4080185109d0001e08044ab02447c818cd66d8401540e02a400901800007a098248072080ce47002e50850c08030bf01ba5881200262180022,
  0x801bd907426c80040c13ec00601b075c001a080044f02a08080c00266000028080003569783080487f9e600092080223909040c81fe51400000720ebdbc00c4a8d7ac00ae1584d8002c08001b100fb208018314ef0000a072bac00121cb588021e0ef0fc03b848e9f400680800f4305ef0c801e150c4000067b1d5c00360800c7708d5488016084e6070003fc8044a0f04c002e080052f158928801e081162900206480240810e1700030c80260802a83002218802e09462c00120800853078768801e0803635004b9c802a0806629018d6880423097ec000e0805efd004a6880e2656ae4000e097408000608517df000154809608015050bf720805208023090860f480020ff27803b204905c004a064300006408021950014e880240811ba90031b080a8080009d0241e0805a0804c150005ac80540800e092f310c801a080bf0b0004d0803c,
  0x800a8b0029708006083b4400620800b9b10b6a080fc080433300093880485a63280088080cbd1007668807a6f9cbc0214b8cd1c000808007f700687480520801727001cc8800c0b4ea0000e0c9c2c006608357df00011880fc211d00001c027fd8003c0da610004404d0780112084575b000114804e08047bf001608803233476c008a05eeb004e40814a47000ac88002080032913b614801e08000c501a3f88060080013337c5e880184ad818006c080c1970049c0802204bc9c001e052740004e0800ab501767c817c50aac40064083837100008480601189bc024839d484001208009d9004c9080a88ed720003608058c102107c80760800e1d0011588018080003d0662b8801e0801d990a038c801e02142000080956539000010803a0802a6d0b598c80665c217000b00805551002db08054085eba90001e883be0800269829bb4803613aee00032,
  0x10000950217d4800610000e505d720804a0801b7f113a94815408037f300303c84520806b2d0040c080d04d1c60001426e2e80030080201d0c40b8803004c288000c0622a0003408c4c87000048804e10e6cc000c0803bb9023d548026d918180016084752d00009c80440ba004001c0814c7500023480420801237157d58802c09aba57000010800408535190000d8800608083e900924c80320800dfd0d2868803408ddb001a441df4801880829ce1000178802e7e18cc000e08127f70002c0804c2f2e1800381e31e80006081d869000cbc801808004e102e7a481146a3c54000a0c60c0001408003710534f8801e080d5b900132480224cf4b800b084b0980030126418002208000a318a6ec80d2080017b44d7b0835405cda800f60ca5e4000e0802e6f0884c080f00816e0000648d9c4004008020890064d4801a1307e000a2069bfc0016,
  0x4e444003e0801d35017cf880580800425010068800c08001d34699b0806e0a8db40078350bb40006d354d8000a080586d029ba4803e0806a6700089880340f51c0001e099edc001e080006d9b0b3880a2080d17d0064a4803008000610ecc04800c01fd04003269a508000a5b29240014082306b0008bc80b408007d340057c81de2ee3d8069224c08c00106005f4000c0800065080013358dd3d0006083569f000120802a0800191048f6c8032080050b2e371880280801c19073fc8804e0a4bb1500000c803e0800a970053c0801289ae5c001808fb840046cd6ce0006e080571f00034c800a0800377004f508008080008308000a30c3821000a087f7630000b4802001d47400300c19e4002207ab38000e080007104e844806408087b3001b3c801e0801ce1003858803c0858e6d00003080360808ef7000204803e125518007e0e9d7c0144065b4c018c6e170c00d0,
  0x57ec7400041b8c7c001809d2aab00000c800c4598c4006802c3240016080023bcf3ac880900801efd0019988026025e74003c081a4fd0008a48088c2f94c0024023f4c00260411b0007e022334010e541838043803f9b8022208009f701e4f4801c0802da1001adc80c85b169c0058067aac008a0344e8004808000b342f88880500471f80016080276d000624801e08009d9012900805c98ead8001208023350338d4806a08029a108e11080720800a390b3cac80480800cfb02ab64804208016091413d8803006c8e800a205706c0020080006108002e702e87d000a11cd600030080003d080006b087f01008c022a38003a0813cbb003dec803208004ff0082d0807222e6ac00c008011d1185ef481082a2b04026808000e50ec6c483f20293a8010005a61800800801af3030d78806a0931bc0012056fd0001a08003050070548034,
  0x800029521d0080300806ff7001aa080420893c25000024802a08000f101678880020811fb3001fdc8046080067f3f709880320fa6e40012080099b686c3080e404ad88004008011c501d92880028439a402b20800a131be500810876d5100174785a28003c2f1d90000c084cd7b0000388034080015100b0108006080214f0030fc801803f27c003858dd4c003cb4fe24001c08005170800551003b95000c482484005a08000952a57d880128782d4005003da240004080a0fd0001d4801408074b1000304800a053b20009c080013305473880020802b99000bcc80d20801ca3055f00825011682002f0080fc3700068080a6080006d080014b0635c50018203724005a0a48b00078080038b0b0fa080247f7538012e01b6c4001001b75c005004003400040800125080046301563d00024b0df0000a58c9a400060800167023730801ecc6fb4004aa15700001e,
  0xc25db80014081bff7000710800604ca3c005a0634d00468080076d0270a082d008000470db5008244080c02f0018788012080074f04c3ec80501ee18c0004084413b000084800e0ffad0000409dc7490000188014080289f016ca0802453e928000a034e8400185fc5a4001a024260001e080443b00048480820800455015de0800e01ed1c00160805d3d00c2e8802c0811b2d0023c0803cc8c668003408006fb01ad60801811d5d00006995fac007808001e700bd24804e01cd280324080037100f15080c8080a8fd0005c0809c0db8480042080055d080065300311d040e02ddb800b20801855009b6480080d912c00de0800ae7040628807808050350004d88016cdb5dc00420a007fd000018800c080061f009d80801825b690001205da8c0042033618009c03d2900008081cbd90003e0801208017630009ec810c080031d00624c830208d68110000208010,
  0x84f7c802162480f4049a7e2f48002208c65e70000848054088346d00006c801abf7b1800780809203000278802808c0919000018802c8b2170000c54819800460802e0305c01c800e0c23500012080145900fe5c800c0db21400100c99b400080dcdcc005208000bf10c7a0800878917000240807aed0003b880360801b650be01c80f0129074002e08000b5080015b048ea1001a080a45900017c8052032d180012795cfc00cc08005c934cecc850a08000832013a8822e0808db500114c800808075a100080c80ea0a4228004e9ce614004c29670c000e09f988006a5de244004a08002ab006c80802e1c34c4000c081de8500021c80aa445e58001c04c3800048080001d5192d080200802f0b00be30803c0800a49016ca8800a080554f0089c4803822fa14007853213c009c0a6574002e083f3af0000f08002639934006a,
  0x5cd754001879612c006a081604f000db0820a080028304b3fc80080476ec001099efc4002608049e1009b2080160802ba301251c803808018e5009524806c30ccdc003c08ee1db00002c8048080024105b3c480128cfd40001007b9600008080013902c3b080843280280132081484f00042483e205b26000180fbd30000204487c0030101624000608001c100d4c08004081870d001218805c080006d7c5100801801bf70005a73a11c001e081534d0000e0801209e794004e3611e0007c0818b150002288054034c80000e0800f6b0024d48010a279ec005c08073f30036ec803c49b68c005408003fd080044f00837500041000025633534802a58287000480801af302ad8080989b55b0008223415c008607cf400052586b3c00500e89cc0018080742d0002a4803c080226700099482f20802fb304323080140808af5008f7880a0,
  0x38dc0c002459d2c400b6242180001c0801b2f0215e880c608005cb05fed480a257a3c80054046e90000806c2c000a00805e13001980814a080008b04c4f4812805e924005e0800e3b003ea0801e0800ceb0082ec801a6cdff0003c0fcbc800360801d7d001394803c0800c730029d4806c080d2e900373c80185a4b5c0040080428500f00c81880287e402820848f410001d880660818c650000f48196080006108000e3073c8100bc080006553a4488004078900004803d0b0002604eb3c0028081bda30000e48006048ee800060858d210000848012080005308001af4f2ee9003e080157d0142048154082118700104480261d8018018408000ef080010f08eda100480fc4b00048080007f08002c505ac0101640807415000cf88066083522b000694800a08006cd02647881e0c22f38023c080048ba51ca0810003b6a0000c0800c9d226c98804201ab2c0038527e6400060848671000488808a,
  0x8004450052c880740801931002a108046080904f0002dc80120804db300324080080412300028250da000624938a400900800e5900a46c8016a1a33000d8035ca0001808008e100255080f80800f5b070a0080d211d31c03481a86cc000c089837500007c8270561ac400b808005c903939c8026080075500cf0880c00801fff00a1d88076080677900198c802603cc20002e08001513e235c8006c609a8000e087d31d00002c801e080064103e7e0810808015f70b3b7080060c5a64000a1bcbd0004e0800b6f001794800657d7e8001e080d415007bb48018080062b0263dc803e08fda000405ac960011aa35f84000c8f82e40020151c54000408830d70000e4801a462838008202c8d4001208014b7013b90802a03414c005608065a100c850800403cc7800600800aa9055ed880540800c2f00150082cc080025f01146880400809bbd000378805a,
  0x5cdb000942000003d81bd8c048080040f011358805408012370349b08018d67640001a339fec00460f1b0000180894fe700003080241e6d08004808006df0daa48802a0890cbb000024802459a08400a4704ca4002a080004fd388c0809a07b24c000c084ed2b00003c807208017e9000f308018086520002c0af55800c6080013702a29c8018080dc85000b24802432698c000408086c5001404800611c5b0000e0458140004080ae2b0008c4802a1424b8005a080006d1aeb5480980b20040010080302900156c801e080232f0b5f38801e1f502400660800e2f2678708030080003b042570800c08045c700034882c64e7d0c02e8d4355402860bf8b000265bfec40010080041b276aa4804a0803f5f00575080040f75480038062af8002e44b0a4006c0210b400420831d1b000120810e23451c005007945c0046,
  0x1abac007008029a70a5a14800c0800ffb02fcac805a0800d130155d080aa08003c702a694800a08585910000a8803c0800139016d108026080d169001cfc805a080445103d450803408004a30758b880ec076a500004080eea30002e8800808008150a84a88064080033b00483080500800347007a30805a084b67900006482aa0803fbf02a94884a60a2dfc002408006790235ac8034080e4f50006cc800208003b30927c8809c080249b057f50801608001af854ea4803c080058108005930042cd005a04c33800500c9158000a0801faf0161ac8008080075500264480ca2b9f80004a08451d900004480240803e4104ec8c800a0801eef009e7080840800935025ae8808c02c390000a03ad34003c41226c003c08015f725be64803c0801d39016674801208000fb08002f50575d1002c080d09f0015288064080016f03f870806214eb2c00be080074f0103508062080033d00841c810e08001a5009a1080e84d664000f24ee0ec024c26cdc402fa,
  0x65400000480804133003330803c18a1b8001425ff9000240960680006080169f000af480ba081af530001188568084c2eb00004883200800257c8e4c8802e0754a4000e08215ad000080801e0236fc001208046390445a0806a080009701de2c80240800373190fa4802412e724006c080f763000e04800208125470006e080460801933016b0c80327cc9f0009408001a302b698800e0808baf00022c803408001cd00a92c801808066470037bc800e08011d70a814880060cae39300000480520fd90800200800599002b78804e0800a8b0386e480523511f80044080103d006f408066084586900032c86ba0c7f0002a61976e4003408003df1bc324807204a5080002080177700763480040983caf000024807810c1f4001421d57400220801105310500803208004270113d4800a0800c890268c8805c08006bb0059b0802208390400180eccf4000208017f500a7a8800a080001314d2648044,
  0xc3d12c0060023d6402aa0812193002d008026027e1400340830c83000654800c30cfe400080809a75003034803a080dc6f0056d0805ad18eb4002008001d302a184841413601c002408255a10003348046519b40000e08007bb0878748036088778004008000ad02dfd880020800ddb0dfbdc801c11eb0c002a2fcf5801400ddfa8001c47bb90002a0cf02400065cad50001e080052901dc04800e0761180054396fb0015016303000f60932d03000014814a6248f0004608002bd080043f008a85004a0816b3b001010800408708bf0000a8807e07b45c0054343eb4000c0803b9f03384c839c1d3d9c0056080036d013c1882b2b7b98400343ecbd4002a01a9e800148613e000040800fa70042d88068d43f98001c08017330d6fb080900800035080009d059c110050080dbad000a9080180d1fe0004c57ffd80024,
  0x1f730008808004eb0132c0807a080357d0006a480520800b658562a88030656aa8008c08043370061d080cc5d8eb8007c08020c3001b6080560d2914021a08005030033c084ce10001af0a60bc800808055b7009b8c803c080026b00995c802ad29ba8003a578d0c00080787c4007c059964004e0805b0f009c90800208039dd0058c4806a080028100925880147d5ab0004c08fa3ab000018805a08002d700cd448068080045500352c801e4c836800240983bdb000010803008348e900025080240866a57000068800c51a450003a636c8402fc080399b0067248012080003d08000710599c1004008001910c21c0812c08008cb1d758881d408031f700864080080854a1b00005081360802359000924801420c894001e080008b08000c70211610018080074b0fe59080c408000f1080013d078d99002090618800faae83c4001208000610800469054ab1000208bc18f000034803a09df080068026b280054080753d0003a08126,
  0x8001bb00a5c480480804ec1007574801208000ad024e38801c4eba6000020921985000034800607d29000060805a5b000cac804008012bf0b6cac80200875d4900008c803c084a92900044c801e0800683c96cb0800c080089f0075288042080035f39d27c802a08000590329608048080008b04c3908016022d04000808013df00be24801e05ba780078080226713b96880125ace54002a08240cd0000b0813c080280d012bb881320936cc004a08014a1064f4082bc086f3850000a88014080017f0376a08040084d72b0002a080025a89a4000a08002a5009a68807241ccf4001a08026270dd8f0801024e370013a080626500095c83420802ec30038a8802a023b7c00360800059080006d086739002808003f502281880180804e8b03ffa880607472e800bc045aa0002e080044501d244803e5f1068009a05591400ec08001fd08003e5007ef5002287dd8800aa6a8274001008006f12051ac8012080015d0312608068,
  0x800fd1032460803e1ad7ac00280815d690004bc80de08073f3009b88802c243a00007e080654d000bfc8060505424001c12c9fc006e0814731000a9083fc0800a6700b5888010080017b0124c8804406b410000a0a013e900000c807e080d459001c808038081428b002050801c43dfe8007a95b4a400d031d5d4000208483c5000040837e0266cc005e06aa28005c09fad19000010804e08007eb004b74802e0820491000138804a184594005808008e16705fc801e13fa88002a082af2f00009c801e03976804fea0b8c4002608154fd000380807008001eb009060800208114c10026a48010080041b04e7448002080024b00f898807808023bf014d988018227f08003008020ef0062c880160807b770021b48062a49008006a080667d0015b4814410323c02d00800649007af480082a400400a8940ea40006080103f004460802808000a7027690800e0358640054,
  0x8004ff051b8084180315f000200801df90354d0802808020470873c08018080033702a930801216cd7c002608004d526aca0819808037df00215081741be428006608015430c70ac82d608055ed0119308004080a7450002e8800c08002870163b0801e0271ec00600801867000b7c806c06ff84001e64ba20002c080299b000968801e0805a0d010ccc80103b0fdc0014090221b00004c8004084bfa30000548060088a86f00009c807803225c00ae745d7000621ccd0c019c256bb400f808013af0019b48012080201b01712080280886629000030800c080100f0044e8801808006df070a28800e0800269053434802e08001cf20a9f0802668d3a4001c171d4400d208008230ec83880120e5e9c013a08003730111108148080007137aa0081040826aeb00039880580800139080016708f50900901053a80042020d6c009c03246c010a08002d700674880120800251038cb480cc080158f00246481de,
  0x3f0b00028080094d0cba00807a6c214c0136080008b0b1ae08324080a2830013c8812201d174039a080071f169c2080660801cb700183c802612f2c800340386a000020809fa300041c8012080159100d4c8804221dd8c001003219c001e0818f950000d880600316c8003e127774004eca2380001e13dfe4005808062950018fc80a4066c7c000a91ba9800c6099174001e080003d0f20d0800809d46000240819e7d0014688064219ed001220e4f7c062a125e880118a86438000c08000c1080069d02127100122f54ac00020828d350001588018162e78012c08011150302c080641370e8004a080b839000374801c08011e70aaf64802a0802fdb001968801e288c6c001a0846c330000b880540482c0004c01cde800209ba0c8001c110c700060098cd000180800029080006d0b4cc10002082dc4f000b2c801e,
  0xbf98d00168080c77500034080d058d5e0002c07d3c8009c2076500022bfacb40024080d1810004ec80367f8b280006080391d0678cc802a0e8bd800020804783045ddc801208017270196f0800a0809247000edc80422d93180038035198001e973acc0210100010753374c80280814f3900093c80806d6604005e1b77a0005a9dc4dc00600800f0b2ea9648080081656b0004cc81900806f8500309c850c080690d00094c8018657694001008022b70021fc806e10000e9610b98804004bf48004e7194b4000808d34c004636afb0001808020b1130620803c08148c3000108800e0801d6300290c802206e298004842bad80074080004905a550801c04ad48003e08293c3000a3c8004020424001e0979f29000018803c0804e67020ca080380851bb9000050804e080580f0051ec80ae08007cf0032388016080025707827c806c0306fc0032,
  0x8a0d10000a080a3f10001d4801208086410071e8803c08aa2000120804aef01860c809289bb0800040810543000150802a080127930da7c802a0804b07000c78801a0800d3d2d052480220af590010a08005b3044e0c80160844ba50000f0806e0803fe90198ac8004083084d0000fc80aa047048007208007570ef8dc800a05400000c07ea680007802427006380800125244d6080580645f0002c080d2bf0061d8807c16d760000c08001a502b81880320801c550177648004c46adc004a0800ceb67fee880180897c8100003880300803c1f0084088022237264008a0800be9025f20806228297c0064080701f001914806808017e900102480240905895000014802a2c6f4800480800c111abce880060800e755483b48066080f0f70013c0807633c714002a0804253005b80801a416ee4000c02a4cc0012098c6d7000010802e0272dc019429acec036608002230aedc08018,
  0xfef5c001e0800fd100c890800c080684b010108804608003a95be1a4802a080024b02eb788050039ea8004609b5bc00240cfa74004808000e50800125028c45004a69662000c608025bd0cb60c80760cb68801680801aa700868883c808084af00567881d2086594d00006c804a080017582913080224fc254004855c6bc00ce04cd60000a38ec44017033aec4005a4782c8000c0506e000c6080b0cb00019c800a03b28000380810e17000490802876ecc0001408031db080d88804210250c001601fc38004eb7654c000c09081b50000248020080008902ab74802e100001d6fe2f880fc30ca20004e0804a5d0321cc8086080606501625880721ac74c009c09b77403a6973350002007d7d00004bf56c800600268680014080020952cf60809a0806ef301f79482cc08121d90004c48234080268100151480420ba6f8000c,
  0x950385000014802a01dc5000580800dd50045608018b77170005ad176fc001a62fcc8022008003c703085880f008000c707c7888026d05374013808068e1000b84809a08018550815b8814c080732100032080b41d9b8800e412d070009a049d9401700800dcd007cc4801608007b51dd4b0800c0d1d48001208001af01284c802024119c00ea0800dab005da08096081612700052c8048080008b0a3a0c8004c99bac009608c53890000308006080092b00e31c804e08274f1000cd8817c19bc50018a08136fd0001148008091183900001480dc08010030015cc833876cedc016e08006073c9f8880ac0801cc9013590802a027474005a38c0880024bb404000129ac6140038088e36d0000c4800408064db001674800e080039718bc38801c08014a12863b080980800dfd0034a081d80bdd5000bc0ad4b8000a07bedc004408abec016603b2b00032,
  0x11dd98003c080004937fc8080ea0800167080025f036805001217a9d803122db55c010a0809deb00365080b8080202704a4608096080b687002664800c080041b0083f4802c82c52c002e080a2230053e8801e080413f00dfd4800e0800d3d0011b08004080e7f100010880320a2f7400960800493332e78801811b028001008006237b1ba8809808002e7260098819e76e6dc01842dba84006c1d5f7400720800265007f68800e0246d40016080008b04f470806e0800dc9008f84808a08018df00ddc08096b802440024080cff7007cac80d0372b4c02d20416080030be1ca80264082a2630009a0802e08137e100021c801e080042d017b38802a2ecbb4002408006ad0061748042080014b00f0488080477d58000c0837fa3000110805802496001fa247b94003608002870c898081540800b6f0821588060080055d007d88801e08012b300131480020800e1d00444880400805e7300ee38801a,
  0x8021af070f0880a2080febd001c8c800c0ce274006201c3a800a8080549d003cc8803c0811255000190804608003df018024801210fc80005402dd6800a208001fd0a4e74800e08006a335d7a8806008aff97000058803a640d1c00260801a7b0097b8801c7bb340002008011c52b688080d608039bb04a85c810468484400cc0806fe300174481560c00f8035a080096b001d84827617687800602685e800060802e2d00116c80464d6070001202fd6c002a023d480012418224000c080228700459c807208537bf0000a8805a08055ed00cf84803642d0f80032080017f81b24c80decdd81801200803acd00167880224d142c005a0806b5f001980806e3cdc9400281f8c9c00120800d7901e870803c6b3898000e822bbc0022058c38002a1b2394001e01ef78001807afe8002c288bc0004c0802333129a3880d8,
  0xbeadd4000c086ffc00ba080637700c470804c08008db002f8883ce080040f01cc248028080249b0007ec8074080173300e82480ba4189d000540806ebd004ca884360800761788ba4801a0818233000098800a080024b0ab62480060800a6302d5e880420802da1005ba4800c08005cb08007370038c5006008000e50558e4802c14acc4002a08000ef8fd08080183370d0008408077a7000938800c084a6ef000070802801b360000253a6dc012a08012971ef91880b60c9ecc0102177bf8000a08002dd02f52c8012080169f002ee0807a12a1d4001c258834006c08009f50584dc809629643000b60c493c008208009e322e840806207577c000405a1bc005c085a5b7000214807208030e500ef48800a47e4ac000e72258800820803067002214841c01c0dc001008016b525317c803c080280d01cdf480480800fb5001b24801201de20015c080006d080035f020ef9006808015bb00314881c0,
  0x343030001608069010006b480540269ac00920a5694500000880060b81b40048080018d017314810e080046318aa8081fc0810777001518817019de78007e080014b09557c804c0801393002094809002db34000608007ed3984d8808a08008e90048cc81100eb2bc00341d1edc000611d9c0002c08013ff0242f8806c059c90014a08002c5122474806409413d900003c813a0a19c0007e0800c910073dc803a02a810002a08071c9000474800808a216300001c83702e0a4c00860873ee9000080801c0803fdd01b0a880086890a80028080220f002658803c080020b0800295006d5102ca0aa235700000c812e10ca80000a20cc1c00360800359081900809240ba0c001c081fba7000084802688bf5800a008004bd0b425880140801d63001270802202c8ec0056080092b0bdb008028aeaa10003e0d8bec004808a4a59000094801008002a505634c80123b5aa00002,
  0x8002a504a1d8807409be10003408344f30001f8804406a720009002aa400012025574002a893ab800465eb4bc01347a95ac002a7730000004057e28002c021620000671981c0010728604003608004e10058c8803808d48f3000068803608019b1002d1c8016080006508003130a6e01005008006a100eba0809a03435c013e0809445001a1080121d2c5c002003bd74003a08007bb03c528802c0803d1f002d80805a3f90dc00780802f1101107480d00cb79c02880800acf00891c812008003b9007014839012bc7c0002b524280058113c58002c080093501b5c08018096850001008006793a3e90802602ec3c0046080157d0d6e18805005fd580030173a68004e08002b3ad65fc81260808e690003d0802e080082712adc4801a08422410001a080240801d2110d2b88016080450500116480620a0d98008201ad9c025a,
  0x3fa36c002405283400e8080009708002330b0e15005a093d50005a035ebc002c0808db500021480281007f4012608080d7000e58819a081552900010c80400807fb500036c8042080036db6fb5080206ca3900004080110b003918808a24aa64001e0847b9f0000a8807a100000b670454c0e45a8fe4019c136404000e7b62a80022028c2c001e0813435000dc880500804e910013b8808e04b9fc001a29871801c0240bb800e00800fd90b4188818c0800f7f08618080660801b2300436c80520382b0007ab3aa34003a0800337007ab8811a08001a5077304811c080a40f000e6c800a080058100370880560801bd109efb4800604ea70003a082ecc900008480141d0fbc001608031910414d8801208050ed02232c803c843ffc007408000e50117f480300801583123d3480fa108b7000a808000bf57288080680800a3d0355d0812a08000f1080017b03d05d006c082a479000bf484e6,
  0x46f894005e152790001a08044d70035a4801e080332b015280802e080006b23d00c80b408004c72d470480260800cb90baa70801008012c10015f08078080cd93001620801214127c005c0805045000f5c805a0803847022ed080460801d71009684810201c44001320804c6100e16c81fa09cce8b00000880b808005cb048b2881d630976c001644b1a000b6080577d02278480666627980018240cc80100052d88003008068ff007728817a0808b91000474804e82b918000630a56c003808000710800329032cbd002a0ba2780024112610009c097f4800060800223242d04801e0826a19000410804e0804a8902569c80040800a6f00876c80320ffd8800520816e7300093c804285db800054032ce8001a080653f001f7c80220d6aa0030c080d1b100154881e0097db801ee0811e93000a9c807e0527f00030083d3af0000b0802a14bd440006a6b710002a,
  0x686f7c0066080028105101880120812cf7002f7c8144082fabb00015c8060080024b03ab848068bbd74c004e0554b000300804c93030a30806a0a7ff400a8080b705006cb4802608000b35d2c8084d22fa1a4029a0800107080028704b079003c080050b2e10d0804a7bf724001c09900b700000c800201f52000124cd0bc000a061608007408a42d9000040802a08e061b00001480120ea2f800040800277019a40801e3635040026080160f124f5880586bf1a8001402c86000ba9372c40090059e2400ac0cb12400e408004a30a2714809c080198100e97c80ec08010fd012a0c84e014bef4002408004bd005044805808000490437348030080015d00b694805c08002cf1ef5a48028173904001208005170832988036024ef4003604758000200802f7d00104080fa079194000e0a6e10001808035bf04df008090080037700b6e0808e056184008c,
  0x1ade400260800a39006bd8801c080036d0041a0806203b6cc0018a65ecc013ebfd970000a0efde40072083808004408006d928a5d080660a207401660853acd0000a8805a08024df006894809e080566b005fc881300801ecb0041888140080022d1cb818802406dc40003608006410279dc80040808939000ad4800e3cdbd000701b1dd000604f0a10003e16542400ee080013d2c2608804409d9fad000010817404085800180d088801480801ec10743e88048080c1970040f880360765cc00e008673ed00014c80a006ba0c006e080be5d000670807e080a46300020c858808e7c3b00002c803a6d2ed0002664975400160261180026080025174c69c801cddc3c40032a66b5000520803e81002454800c093a57500000c80082f5184002208008f52be9c080320c11fc002242d7e800240800dc937ab5080a40587f8000a,
  0x1a0d70003408018350159488014080044f141a00806408106010001f8800e0802b31011c0c80ae088573b00004080ee080238f00387c803008097cd000234800208004a310e280802a659c8c004808102c01da0808c8f00600881b4269b800074819db80040073218003c076ce000ae43c9ec001e4231980072185cac000201e0e000040803c29024a98805008013490095a880dc9d524002fc080036d0eae388012080a2d70002e48078080d5230008d480648c292c012008007eb0079148006080051b1111e0800e0802273000ed4800450a72c001408001b700a4e4802e08000590800061071e39002489dbd0006e080efc5000394810c0af674009245ec6802e6025b0c00500800335064d5c802a08143690002c8802a0801b4700094480043e10e4000c0800dff06a98c80440355f4000c0800fd9002a1c80dcb4f12c011a0802719004bd882d2022a840028,
  0x800359163cc880360c9aec003e0800c9d003050805e4f4004002ab55cc0011621160400180801a23052304801069a55400360800347085d58806c08001253b0100815e082c2930000dc80ae08011a704f988806a09075cd00003c801402d0640016080153d24ad4080ba03bd24002a12784800120ad33cd00000c80b0080151f0106b48004334c74001a03eee8005e06aadc017c08099e5000e0c80fa080df3d0008d080d42974580066080c9190001b480128987a8000a08038710005dc80660800175b6a618803008003c7016ff88008081275b0001e880060801c55001b6480283b03ac0090080020b0071dc800e458dd000d2c4ee5400fa020ad8033c08021d706270080440d92c8001621dcd40044080561500d31c801e0683d800ae7f37ec00160eb800018c080015b18a4e882a6080471700a7c4806e08108cd0001c080100801f0f001e608008,
  0x8a826500002880a808000972243788310661398003c080016725d400803c01b40800925bb4fc001e08074fb005c6880880801b2f000c7880560834baf0004c480180801b55001e04817208022f700370882e20805705010a1c80260582c8003c080002b4a17d0803a08002ef006e1c802460b37c00542eb984003225adb80028086028002c0800abd008060804e08000df2994c480480804d83005374808a07e4a0001c05c1d8001e1e4c8c0002080026b010838801c79c9b00078080080f04548082b81af5b00036af5984000208002ef92fae08012080198112b9ec80780800191017e34801e04d8700042084671b0004ac80780802afb0376c480103076a40320080006b0a22ec82501ccd9400080800d870022c48084080037724cd94804208000b5189a40801e1a4964005ed92f180024291600001a0bdb0f100000480760e75a0010407caf80010,
  0x80024b0a7b208020096ca0006608013af000d948030a7642c003c07c594005808015172111dc803e081825f0000d0800c053ee8009613b7ac005a75e70800120e50e400161d5ab800500809053007bf8812a0801f1b00bdfc803c0ca5fc007a028c8800a808032a7000ff8803a093d92100003c800c0809a5700024c800c03c204000636da58007208046430023f480b00800287052454810208005571b3ca0800619fd14063a08002930092a0805c0801915092ab8804e0804417000484802209a7e8002408088fd00a2008006080035b030f9c801a1183c00094087d93900004880200e8e68003c0800295035b60803408001f30225488006aab14c00420800d872afac88078124c9800a80807721002ef8803004b8e8000c044fd000b4080de9d000138800808001390f2738800a08a8ebf00003c80a80808c9f001f8c8032042850003c0800b930e3de88048,
  0x800167022818804808000719ca8d88012080011b184f1480140802c69006ebc80a20510680040080111507bb5880da0800fb30bf88480280803eb900060c803808000e3060724801004080c002c02b6dc000a0218e8003e080b7910012ac807c080b73500318c805608030370008988004080045d0d75b0801417132800ae06f41c001808223a500032c80066d3f70007c03ef88012c0800115aae0e08486354b3401685c699400440805d47007a2c801ea96580009c4d71e8001c0d161000081bb200007209c2e400600817d2f0014148058440ae40074c1fcac008a0584f0013c0803b7b003648801e0803feb00b8bc800208041110373e8805e080008b080031d01ce85001215af0800081256380030080014b05f36880520800089036a7480d2040ce0026a16ca7c03b60459e000b4476d0800520758dc004862b4c40012,
  0x962ad8000620001c003608000890800161045781001e344394003608a78250000188050091bc8005a15607c0108080086901be8480dc08de9cb000024807408012b3000e2c800437cd94007a08116fb0003388078080aa390038c8814805b93801a601e25401183db96c003c080028d01ce9c801e080160f0012a880a8080159b1e3678818e0213f4009a473fb8004a193a44009ad80240001e0f90b400483fb3ac0006080030512ec8880020ae71c00241c4944008808009a9002d0c800e89fbf00064b59db80006085394700036c8090080191501115480485ccb8c002c0cb22730000048022080013908002c500d471000e34156c004c04a94c01220834327000598800c080033b02e04080ae7b4ec4002e080011b36b3e880a201dc1c024208091f30035c082da08015bb0141cc805408a2df900002480246fd68c000e0f11000004,
  0x85852300008c80c0331f9c001c4b68c4004a0800493137e90800a080098f0017dc80060802a13004470802095c8700408081d3c3000100820e08000a3051b1c83ce060bd8000a047a24000e0802ec105e2888006afba9c000482b4bc00a2080458f0092408032045b8c0040082385d0000cc800e3038c00052080069d1028f4802a797f280024080205108f28080246859680030080a3e5002898800201d74c0018080e52100019c80101f6a34000e7b06e8007e0810d1b0000d4801c080a41d0061a4804e080041b682158810e0229d4017c080985100033480300822ec01443afa8c018c08333ad000644834e70548800120a62040060080033bb49274800a082a3850009308036080006d080052f07c5550030048d140018c64e84006e083f8a700015880580800851009d68806c5c5350000c080031368df48803c75f600000c0b2a580078,
  0x8001257450d480241272840002080091d001d6080760a31c9500000c80027ce250003c091feb7000028800a08004ff0b949c802c02a0d4001c051dd400080628f4002a0904ea9000010800a06b6f400f20920c800220805b6700161480360801b37006078806c10ee1000c80a8b6000127215f400d201d6a801aa08011f50d19448010022bb4001242dd40000eab6a0c006a01cb900048081c871000b408158081a2c10000b0800a0801f49001cec804a087984d00014882d60800259697174817a08470b100005881b003bff8007c0307b0002a08000ad01f4648030034a7c00060804eb3004110803012a5f0001e150eac00b40aafeb100000c800208065ad000b088024080051b006d608030032b00002202424c000c0800fa7001adc80060491880012b5dacc000608075e50004f880080803c970045f8801c0800fef099de08032,
  0x5ef23c0090080022d00bf4c82f60800d13420220811a100002b20751480100800cfb00816c802008f86cf0000148004080549100bd54801e08065f3015768806001c188002a885e340062080055717633080a801f3a002940807eeb00ad388052080027701881c80307c27bc000e2d8bb8002a22de3c0024710c14001c0800c9507b99c801e08f7c69000018801e08040df0005048072083beab000138811433ef4000c801db30002e0953f4f00000c80da2451a0004e08089ef0008fc80b40808819001054830a9c3b88002c0800133267d30801c080036d0189488018d8184800240801697003c00803e0bb7fc0058080534500210c803c052b0c003c070b0c001833630c00ea082bf0d000120801808b7f01000030812e0314e400f4534fb400c20804e9503c7188138080f0d9000bd8819608005ab07fcec80080802f0b00085480480944e400c008021b5007ff48460,
  0x80094d05fa8c80dc0804327001734803286c770001889b100002e04b29400e4086e8c0024909d74001a080637d0105e080941c1118003e0b683c01803b2ea400182fbd6c00060800139a55d80807c0284b800cc068370005612a4ec0474080011b4dca2c811a4de10800165225dc008c198c4c001cc20c7c002a13c458006002a7080054102f30000c169998003008010f300a6f8804e08003f10176c4804e0802507006b40802c08008ef0071c8800a080383300068480480837c9d0000e48036bbad48004808006070034f881561e7af400320803ebf00249880245cc89000e808113950005a08030080026908003a102a3c1000208000fb2bcb7c812408003fd25530c803037e89400301c54a400180800b9b0073a480200894e0b0000ac80060bbb980082080110b10e7bc808a080018513dd60802c01d758002e,
  0x4494c002408080cb006b4c803646a2200002090347100001c80100800623012da4802a08000f100f6488074715240000a080504501c20c807a2f933800640800059045510802a080015b0800355038a9d000c0800c31009a148078350724000601f158000c08027e3001470807a04276401620c60c8031235e36c0012af289003ea1a177c00107559040002080005908003291b5c99001c08003d1511bc0801205664c001e01fce0000608150910018fc8014083c1cf00019480100bf9dc00326cfa4800a00804fdb022d58801203ec1c00020800b2304b640801202d434005209094800020803d1f0087ac801008b08c00547cec9c00d8080055d05673c809008000e326f754800c08017d500bb8c80363365e8003c4625a00122080017f0298cc84060800161960930800c9bc9b8002c0800b15009460804e0803e2f00159480585b21ec0104,
  0x4d8d4008a3441a8001407477000300808d5f0053b0803c08cfd43000058801e08022db0150ac821c3633c402140800cf700a2e4817008041b70149e4806608022e50016d080160800a93002ba4807e08000dfd201f8800c1f21b000365cbca40074080030500b734816c08003b900f90c8014031bd4004608007d306ad70807e080025908003d7008bed00120806ebd002130803207963400540803847023dec80640806b27000804802ad9c3380078314da8002c08002b3060440801008026c305b1a0809c0800025115a58804e080002b08000838ec825001a0803ee700d618804008018df145158803e1090dc005a08149b10001b8862a53fc2c0006205d68001c084f4350000308024607f38006e17ee9402dc08017e90134d4800a024720003c186258000c080002f7bda108006080241900813c806608145c9001c9880121c548c008c0800fad025d2c80520802e5b072b28800208009f522255c80a0,
  0x30c06c0062080063d323200802a081a7710006dc802850c34c01a40599f4015e0a4b94b000008835e0804c3300252c81260367b0001a0856e6f0001648058080138b00bc94805a080008b09e028801408fa775000010800ab3bdf40026080a2f7000910800a9e910c00e404fb9c00480814bd300102c80020801c730b5ac080060811d770016248052080004908d2708032080c6f1006a5480ae080089f125450802808026cb016b008044045bd8009c0fe54000421276240024080438d0003ac80280800340002080157d1ff2e0803008027af00dfc0803c0800259406d98803c06e870026e08000a30c866480aa08003a901c7e083847ddce8021008002d7172d9880c037f888002e2faf3c00d808ddfe70000248036bf2080005a080a6f7000b1c802c192bbc001641c208001408028810014608076080279b0a1f1c805a141480002a081d42b000e64801e08029bf0017d08012,
  0x80041902148c803608002a1a5fc608030080004308000d3088a4103ce08023e3000ecc81c6082308d0013f8801a10a18c001202efc00204591278008e08000e978549c807a90524800344c29c0004e080187d0216cc8024b09f4c003c01e3b400181c79f400200b40ac005401aee40006080429d0074c08058100d700012044034005c3aae7c00280a0164002632caf8042c08001b76a00c0827608004690034c480040802681002d9c80300f8994004a0800d030013b8801e37bf1c01f2080468b01bc6880b208009f7003ad4804408007ed0078348006080017503014080060826fdb0001f4802214a210001e09c21c0012152d3000140807207002608805208001f7a5b994805a080037101a9d0805a0800029062e74802403b8bc00320800dd5008e30806408005cf0048a880363cb3040090080f03500023480067dabd000380307a0008e,
  0x8022ed08e6b8803434c62000c804c7b0000a14a594006874783c000c41125c001808000c50126dc80104be22c00323d766000960800233006c3480281ae8fc0002080004f080007f93c3a1001c081619b001f68804a91007c00120db5900006100003520611c801680b8a80008080221b001fe88022097bf9100000c8024081e05300147c80243ab1440032080745d0001f081b6b98d6c003a02d69006cc0829ac10007f880320800095026c8c8082080011503aa70801e080028104ee1c802c08010c900791c802802cf3400540721d4002408008410e10cc8018086774500011480360802ec1009720805a08019cf0f8fdc80a202fbc8000e179ad4000c080122914468c801808aca4700004c801c080051b03c8c480020868ac500018880460801b9d04a0348054080128f40452c800282cfd0006c080463901f1c8800402259000a20ae62400122a4a28007e,
  0x800fd300386c803a8daef0001e0acbfc00180a69a40068080276d007b948010080180721e61c803808007790f1ff48028080042501cb9c80f008004e100f4ec809ed3ac780064080109d0158d080380800e590112a081e4031c380038913bc8006c092cb000b20800755019e2480360828b0d000900808008003d713580081ec0801b3b003c988234123c40016c0800071080062303bd190006037b0c000208022bd000898807c035220001808f6d0000608001510196d4801204de800008080020b01d8d0803a19c5cc002408020ab0179c4803251d850005a3bea3c0046080078b4cf710807e08b140700003c803286515000ac6551e800d208003b90306e4806e01ff78002408000bf080041b0145310024d0ae28003a10001cf00b63480140815d450009d4803a0801169157ea880180577f800f608ef440126080063d006e7084e002f9d0008a28b144007a,
  0x83cc9500015480542cae24000408002ef0095f480020800cf7005bb88004102ea0001805715000660a977c00b6085445d00027880d01788d803f20801fd3019d5c802a1616e00084cd7ca80036080470f00c754804c03999c000e02bcb800600805cdd00440880288607d8009008007cd0764b880a40c1580001c080020915bd7880020dc8c400ba1facb00010080011b08001d30eded1001408002ab0055b8801e072d9c01f0461004013e0800b2d478d70804a504554001c342e3400260800641003d4880be0800251411444804201d0b8006808044830016d8817279c314022806db3c0048b0637c00740802c35001834800c080204d00094c802208011a70e8b00800e060ee4002e0800a570099d88056028fdc006605c83000526cde9c00f80210dc01e602fdd0005e08011d7001d1c832c02a46c006c,
  0xc46b880598080017508001fd08fef9006608034e10010bc80260800a854c991080182680600024080d7bd000118802216c4dc00142563640006081affb000e60801608004eb080065b004c15001a1ffa00000a04416c010808005a700d464804247a588021608000a306ee448008,
]

theorem S0 : RSFrame.seg 52999845000000 52999845999056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400145540010011550115400415411051545555455441450510550514515155551555554551555554515555555555551554555555555554555555555555554554555515554555555555555555555555555555555551555555555555555555555455555555555555554555555555555555555555555555555555511555555415555555555555555555555555555555554555555554515555555555555555555551555555555555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999844991808 0x0 D0 7611 = true := by decide +kernel

theorem F : RSFrame.finOK 52999845000000 52999846000000 52999845999056 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400145540010011550115400415411051545555455441450510550514515155551555554551555554515555555555551554555555555554555555555555554554555515554555555555555555555555555555555551555555555555555555555455555555555555554555555555555555555555555555555555511555555415555555555555555555555555555555554555555554515555555555555555555551555555555555555555555555555555455555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999845 * 1000000 ≤ n → n < 52999846 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999845000000 52999844991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999845 <= b) (hhi : b < 52999846) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999845 52999846 RSData.cov b hb hlo hhi
