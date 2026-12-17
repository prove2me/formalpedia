-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_57_b52065432
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T23:07:20.667302+00:00
-- url     : https://prove2.me/submissions/0060ec9c-e443-4643-aa27-2c6c4fdd3386

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065432. Every even n in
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
  0x95c728003c19c2400024081aaad000158804c019aa0000804b970005408006790843b88058054768006e2e9154003c09d8dc004e080010d0800737015db9000c0e399001907323f0008a088ce5700011480860824a7300013085ec01af2800201911f8000a080010101953c8030081681d000894800cc34efc000c05cfc4004208024670c48f08056083e73b00040c805a0803b45003710806a080020900b9648020080e9a100271c804e0dcd200102080024b01440481120801127000eb8805c2335000012080396b001f24800a04ac28000c09ec700008050360001008004490ee380808c0dac38002808092870004c88066080038f5cced4802c08037490275b4803a031680001402b418005a0ae3ac004208001af063260800a3630fc004a08013df00aa68803c081762d000b00800a080101f00c48c803002b50c00540804faf00bd6c95f6,
  0xa7604002a08175f9001ab880840801d950085b0805a08377c30002dc808403ecac01b265eb500726042ca4000c3f30f4002a1b6418004c212c40003208014bd000e0c802408064f900a10c801e0741b800127d4f6400100197f4002a3f8f40000803f790000408016750179288024021420000608008150022148024080013733e7e480540fbc7c0072108480005a0802507015d14801e083d55f0003f0804808000ef080051b03570100200800a311f5bc0802e083e6ff000354802008002930bbd14804683da38000e081f037000b448058785124008a51196800f24e4b94001c90009c0098883fac0064212f1c025e065e6803060800c4109f684810a412d98004c080194508c97080680800d8700c5e080ac04189800d2252b64001254c0c000660a440c002a0800ac1007ce08014131c780060,
  0x8015830254188012097994005208003770e30d080180801c8b10c50080140803aeb00ab98801e0800829008d7480362ca89000222ff694004845771c003c08004c711ed94814602979801f2080907300c4c48034050244012208210a10001b88058080f7cf000d6880668ac7bc007211c0e8008c0d19b0036c06c2c80076bd2e2c00509de614007c0801fbb02a7a4800617e278002a080033b2cd8dc80120800a49002a90803609e52a900000c804e080085f0c2ad8800208000f10304f4803c0806b9500ff7c802a082d33100051880400800565007f38808c080090701d3008228080364f001f9080ea08024d9001714822e356080001c71608800660800d87800e5c80260800ce300127080940d2a98001801cde800260805c7d00148c800469f4bc00c2080668b006200801008063eb013b6080080800463514f70801c0d39c800540803bd7049230804e08108f5001c2c8024,
  0x265724006a08014a1005cd0800e080123700495480cc0800139021224801e080042d5bd00080101a60a0006808002830212308072093afe100003480780d3e7c00340921b4001e8c97480006080348b067c8c802a08a883900001880120800be10125ac80447b4874048c01def4008408f88401c60393600014088696500006880180803cdd018de8801c080000d0800125c99e11003e084fd0b0000a481a2080257300a23081d409b23a5000018801e01e66c003e08004a9042c70800a080031305abf4800e2d9500003c08001c9008e78803a040644000608181a90001088024080014b1431c0806008000e3d2c3008036234abc004a080026508004c700860100420803c290004cc802e080015d0d3c2082b408002ab00626882460c7c9400f63140c00028080004708001370624310008082b4690004a0804c080bf4d000228802c08024bb0211d0800405065800480800a5712f7688050068f98004008a8e9f0000188020,
  0x8000ad080018501ad41003008004d500a0a08034760488002408001f7017b508042080148d00cb94803c0801db700251480ea0800029068ee0802407c0f800324acc4400d008002ef4a07e4808c6044d400f608069490025f08202080136d0069548206080009702bc00822608001b700e22c8054310a94003008008e14d400c800808028df00088480ae08018e50c674080d6080fc4f0015fc812206d9d00016080b5a300459c8036212598000e0f48c40010093a7eb00000c80300800209010674804208020b90204a8800e089d5a700005c8006a29b90005203cd5c00189391a4000e289480006a0801a93048744805608008051c750085c205664c006008001a508002a500cc25002a436668006e116704002408006a19977b4800608335210001d880100800a81042108801e08001f30e3c4c80540800f07006624807808001df08002e300993d001208013f9007560804eb7cd5c00320802e3f00122080340806811000228807a,
  0x80490d00223880080800cf1002d0880480800377377198800c1cc490001208e46e300001480280a21d400800cc0b950000048046896b50007408014e700203880066531dc00940804c9901ab5c804208e088d000030801a01999c000c4b0374003008000ef04c70c80dea75b38000c08287930003108090a2ea1000480303e000840746780060080020900f9f8802a0800d7905648c800a0ae3300036080822500033c803802c7f4001c764f7c003e0800823047720811a080804b0040b4816e0801df900379086d8081cc970006e0802a235624001c080079f003e1c80201472b40012436390000a0825d810003fc80b42d873c0002c41bf0000a0800e2118876c80500813a9900281c804e08178910000a080ca032b1400060804e4f0003008072346974000801b4f400181112fc000a1568e800240800517024180801e0730140002,
  0xdaf58001a0800bcb006404800a08085ff001020808623e6ac001879303c0010081a99300177c8036083a547000048802608005ad0710fc800ac42408003c08000ad08000d3076d4100c808948e300005080ca0800301019fec80ceb50d0000480800989b2f930808208032f30007bc80980894d9300003481920802ec10008d881c60800f4f213da480483a1c0401200807a270108cc81b0019cbc00e008000a308001390b1c5d0040080044f080046900624d003c029ae400380801ea10677a4803c028cdc007e0829aad0008c080521c443c00840d0ddc00368840b8006001da7800380801e25002f0880ae0b39e4005412f8fc009008c335500002c801211bf70002a5d50ec00302573e4003c08636c001e08000d33bd05880b808250370000a8833c01d22001b001ae800062080127d00326c80063162b000700801e17001770803608009ad00608480680231740016,
  0x26af18006e08000bf21275c801005547c0032063688003c0800685070f00800c08079b700039880520800cb905a75c804808272650004bc803c026e5c004208007610061f8802c08001df00bc608006080667300042480120805ebb002ed08010080410b00b25080560202240112080221b0072c080300d8f600134080de1900534882b64b221400e00800b290021c4831c08030e500acd4815e6840b8001208093a7002c848006189d7800241a9f600054b0c348000602d5d40018bb99e400ac0815dd900012c8008080651102347c803408039af00092480180800737003c84800e080103d012260802208001a5080045d01995d0020c8a0c4009a0801997000a38801e080366d03ea3c80020f9a88008205148c01ec080083381e8ec811a08001b18959388632084f07b0000dc800a080006b14c3a0804a08000e301266480300800185009ea48016080904f0018c08008080758b005ed0808a4e0d04003a,
  0x800943003ba0800e080035b08003df01b39500783ab224000a12c600000e08004cd05953c800a4088d0001a79abb400540806d73000c5c802e0800e2f016f9880360803ae503f7bc81c4080aac9003eec82ac0725440342caa75800d2080092b03253481320806ef3000a40801e0807087003e5c80222bfec00014181a38001c082d3010001e080540800a1f035bc8803008170ff000978801a08034d3059f4481180808995000444801ed13448003c281c400020082634b000c80800acb2f14003c0800d813094a4805c08004190800761005625000a15b5c80044080356500122080760832e1900054c80240800977002c3480381d7f2c003a0545e8005a0809d9f00027c8018a6df34004e080042706f798803c3293d0001e0803229030f84801207c4100006080089b2b422c80364ed968007e0801f6701349481980411fc03b6080af430021e0801e080016f00d0b4817408010c910dcbc8292,
  0x800779031530819ead7b340032080065b1248d0804c08001b708005ad00c409003c01efc000c00aadc002700b5f2002520801597000abc805a08c1001000018801a0801ba7000cc4801c08004fd00ff54803008032cb00047480020800a57002fc88016032e2c0008080155f00226c802a080082747d83880d817f4580030512d28009c08009851545e0808217b26c000e08028bb01d440802a080116901543c80040801eef048dd4801845543c00380d0324005a04dc300024498748009616538c001c0806e950042fc808c569b640090081a5c300144480ba08013ed00c9e886a008004450212b880180800dc9002a488032085445d00009480160551b800200cb3a8005a080cef5000cd480a00e87ac018808721c700007c8028080064901770c80307fd094001403bb4c00060f9c1000281416c00038d390d0002809c30000ea44625c0006,
  0x80010108001b11ef8fd002a080cff70013b880d2225874006a080033783c1c0805a080ce0b002bbc807e02b230007804e7e0018c08001a3150f18815e0802ae302a47c80220e0748003208006fb98976480360803e050342988070080622700124880c29e341c010c0801a4d0e21c4801208024df056b08802a08098150082a48044134ad4006608114bb000530839402e278002a035cdc0012080028d026cd080561af62c003cce700400120802c69000f9880960800c770015ec844a080111501146880400800f59527b388006080078b3d5414802a0806557000a08801a6100cc009a0817800026081701500049c805e01d0b8001e0800139019ee4801457ed64004208022750343f08016027a44001e080040987ea4880661521e400140197cc002208001f344073080ae20a66c000202671002401149500064080835100124880020800e570a65d480460803b450029e88024,
  0x2977800542d8460000c08007b527916880120802867001a348026777388009a019f44015c082fb8d0003248084033bc4003681e4d800ae0804ab10005ac803e124660004c052008005c0839e23000350800612126400be0db9a8001e1f6ca4000e11f150006c03f778008e0584640198080332f003ffc83864a2580004c08000830800313054c4900140802ccb0101c080180808861003a30802e022e5400020810f370023f080120498dc00f0080122901e61c806a08002cf0467e8801239f054001e08048ef0039488074082f4bb00047081ae081a7590011ac81dc08a333700004c8004176fac0054080ebab0009fc80261e32000040162780007e08046c902315480a288cec000740805435000cc8807e0800dff0155748198080031d01997c808a0801c45000a28809a288a8c005469cc54000c6f3b640078280000371a9e48014,
  0x3922f4001c080b9ef00066c80180802291015e1c805a73c3380014138410002a08005fbb0e45c801c0808e0100275480322df3e0000c0813cbb0007e8807c080074b039450802002ca100016081178b0014ac808ad7fcd003ea0547ec003c080016f059814802409944ef00000c800e0809f6d0001a0800a310dac001436bca400160803ec30008888056158a4c000a03cd98000208001bb02f17c80b208265810004b0801208015250017f4800277c608004e05084c00820800241532d58802a080314b031524803c050fdc029c080fbc5002c1480d20802d9d0025a0801e22f7fc0004082d00d0000e480260801ad705de30801e08003e501133c8054c1b0f4004c080019102bb248054082b80b00006c80bc080145904045482f4083aa9b0000ac8126080018d01da80822c0800bdd10ddd880240801f9901c260801a0800107014d5c801608014b102ec808020086e9ff000040803a08057af0041048042,
  0x80163300138080180800455073c5080025fd674002208025d90034988060080014b11bbd88062083c9c00640a842c003c080078b13053c80660999a8012c0803daf0005a080a20805a85013df4800204ed28001e080035b01daf4806432d45c00240818dcd0001a4800e039730003c080021d050a58826208021e500710480dace228002a00803841000bc081cc26260800600305e8002c08059f50125f0801c3f637800500825e4900081880420801d4004008168c1000bdc80021cb9d0002408002810c2128806c091e13b00001080343bb848008a1b37d4000e033c28005a08019a901ce2c801e0801c3309a928803a020b5c010208008dd0e87d08168129240008c039658012608068bd0002cc800a07cb1800300c2448009608006d3226bcc8014044854001209edb0001e0484b4000c0800fb50846d483e20688680182,
  0x80120d001990800401c998002a0805179000bc481aa08001bb1199a080f208016d900caf480162be6f00014b0bec8000607079c000c84f1b4002e2f17f80006038cc400061f2b10003c080f8cb000ac8803601e9e402b201a5c800e0073a18035408020ab0a7c608040081fee300012080300bdc00001abb47c400181b0c1c000a2e9ff8002a2a0bf400a808024c5000b4c80143da29400ba0308d800600800a97092078824a2136e4000809238e100002c8018080010f018584801c080b82b00963c8036080094d027f308018a77960004a0940c2300001c8076add7200170080069d38d080802408000e31a2cb8853a0cce30d000004803a080116f0020d0802a080280d05e1c480802f6e6c0004080011b01bad48012080e93b00561080d408007bb01f8e8801229a764001208044d70021208004179e9800900d18c8009c,
  0x6eafc800120811f8d000ebc8034228c9c00020802897000908803a080227f005f6480aa080042d3c0370800a0aa94c00320808225000a288082121434004a0803b23000ac0817a021d24039606f22000b808006b97d9850802c080534701a3088034080017b021930804a0806fcd0019c4800402b1ac002a080006702ee00802a08017f501bd5c80b40822f9900069c800c2f43e400360800059034d40802cbfd5a8000c082a211000070801008002b3017430800c0800d1f0061c880260846ac0034640e3c0042163b60000c0800283008d188098bc0d3800ba03b1ac0010080334700051c80c208003fb00ad80806a080062f01ebc480e4037644003801fa8401e63613a806de080026b06e65c801e08478e5000130800c080103d004748801c08337df0000608006080c311004b6c807a0800d133c73a0803496c348001e083ff770001d480480800a9f06948c800804fa540006,
  0x26c688000615d4940018028fec00140805107000b5c809608005bf6311d880ee0810d1b00021c802a0800c2f00208880480801a4d0031f880c285508c00d6042d9800320801ae30024348622080bb4f007500815e063fa4003c080249b000bbc80062e394000360809f95002e6c8058809094002c0801247000ddc80121076f8003404b6c0001e0802e970155dc80600871bb100003c802008028030043cc8016024df8001a080092309595c80760809d2d0006a880504dd158002a04b17c0022c35400000e080a3db0002d4808276f6e0009c080164f001278803c0806a910014d0801a35bdbc007c0804bb5004ecc80360800b5104bf188014122150004216388c0024080028108003df013665028e45ede802740800281501d20803e05be3403462e912800080800bf5009088801c168e7000480806ebf0083408030d336e00036080243d0012248026,
  0xcd20c0002a08008f907ecfc80080809b1d00082c80162d40b0014a6afaf4005a0800c6d00511882e40800dab0ee160810c080098f4a863882b40804ab10051e080fa1b7e84005a080058100dea88062177b0c003c0bd5b4006a080003b08002ab055d8900140802dc50b5b4080d20801b910a1bdc800409fffc0024177e0400500800d856bf1ec8018085eac00ac08003a1cc5de480023390e000280807edf001b90800253252c0040b3709c004808001750bc8a4805443403400b006f73408561013b8001a087e74000422c50c00180801855054d5c805c4d542c00700800be90070a48006023838000608c034007808001d311109c80ba08027ef008688800e0800ddb38414c801e0806e8900a3d080180802069004c0080040800d13873618800c08003379a69e0806889d1f000360f7c0400420809395000b608004083aa2d00004880560be0ac0022,
  0x8014e7014cb8804a0804fdb024fac80d80d98c400ae0807f63000598808e0e664c018e080062f004a308010086cc9d000030800608dc15100002480ea6cf1500048885cc000e408018d71479d8806e08029f30101fc802a0802ce30005c8804808001c9189b1880ee0ff654005c029a34008a0812ac70019f0800401ca58001a0836ceb00008c805a4d6de0004008002a5020a60801e11e56c001a080016f2cda308052080191b07e06c802a08003fd0800509006e5900060ccdbc006e03845000281800003cfd000809e15b98c008411cf9c05ac080e42b00013c81a459fd4c0024149e1c005e0d0428004e0800773003f84806e0805eaf000820804e16340c002a15cbb000700e94f0003c08065ad0050b880440800449264530803a02f4fc001401d83c00181977440042374f800040019800000c369e8800240974a00030,
  0x80337300f0bc80101a71a40066d69b60000e0800257022694808208016bd06780081ac2e539800b2147684001e0806f2f01948880c80800ac13413688022029bec00621627f00282081f069001534805e08b9ad9000030803c08020ab000af8802a080008955143c802c23948c0010080002b0d0aac8054080028301038c802c0850dc009a0801d39004908801221e5bc005a36c3600090033b4002b8080080f00ab9080200800623042c10803c080032903a74880120802c590125d480181bfcf4005a09f7a41000010802209e3f5300000c801a08081b3001f5880826390b4036202521000341cc908001e09b844000c05d5f4006835722400a06486cc024e01ec68000607abb400880800cf1045ccc802c08001bb080074b0106050060080260b0010548016bef03800f20801a2d03fb0c81844668fc00063273900086080763d0021dc802e,
  0x802d89010a6880160801de1006bc480b60c0b5000f0203c90001207679c0034080009708000ad04bdbd006c2579dc00205ce31c00103a62cc000c08006657053e480142d2dd4001c0276b400540a6a4c006c03cf540078081c1b700009c80203af72c001e404218000a0800d8d0010d480541f69ec00060801ba701f1a080240800a63062fe880ae0800d3f49df1c800e08001f701d8a0805408024bb001088810608036b90768e483925aa6a802bc0800e0903f4b0802c0fed3800120800355016954800a08000e308001cd0d8541000c2ce068000c08000ef0119d080120f1c74003008002efaf97f480f2dac0f8012408000b50bdd2080680e9710000c03d47800cc0817aeb0021e0806a09e1240008080025104eddc803408001df05dda48014032fb400480808d23000a0c806c08008e1965ce4800a0942f0008608026ad019e8c804208088fd001ea0802a,
  0x2820800180806751002f188054094ae00022087ae75000024803c0802e5b09779480927717c0002a0679e4001608032cb005340801a080443b0453ec80220801fd301e948803c08003f517ffd0800608085eb0001d4806e0b1573f0000088040080157d000a98805a1ab44c00441cf8f4000a10000113c43f880aa080060700411480a004086c05e80801bbf10e24c80ba086282b0000c0802c09d7aeb00000880060d26ec001e0800c73007d60800c0800565d8f658802a08c3e2300005c804e01a6f8002208030fd00048c801a01a0e0004e23522c001e06b318000c1eb2700016080a0c9000174808c2e4cec002a0339b800180f240800f0080066569839880403040c8000620769c0074038c7400180803ba700b524807c08417400060a272000422e419c00083139b4004c0b60f400500825ef100010c87cc08002ab00a41c801a,
  0x8019fd00aa14810c08012b3005cac801a08011a137595081a408005db3bf18883d2080009d08000e904681501fe085209f00005880060800239015e0c8088095144b00000c80dac71428013608116ad000c54800c59e8fc002c080052704ed648034cf9a2c0012361b300048032be0000c02ba2800d4080267b000c20802422f448003a080249b065dcc800608047870028f8804e08083dd0006e4803007a01c005a2da938002c05e250000428dcb8000c0add90000208041f30005e480dc06d5e401ce08001f33239e8809637638c03ec0820aa900074c803c270064005a0aeda23000008802e05f28c005a08010850439f880140801169002f90800a51fa8c000e1d8480015a0320c4000e0806781012710807e0908d19000034806a9c7f2000500800049d5a840801e08089ef00a3ac8016aaca78006c1d7900005a637fa4008006b4dc002a,
  0x4c68880072082e49f00091c8018080452b006334803008007cd0bb88c82ac0618ec00100800e09016cec80140809e6f00044c805213d550002a0803109023b5c802608006bb2f3750810e0ca894b00000480700800097017694802409e8a4000e610d9001a4080475102103880065443cc001c0855ae3000204800e10f7080096080004f0679c4802e04c140003204528400280801c8b004a1c80540802ba50046d4803c0809faf001d1c803e7855700376080004708003ad0f88a502780ee2040016080fe1d0030a8801a18c914000a4e06600012080629b00033c804208236ed00058880e40fb4900198080002f08000b3305701005a084f8610000b4808a082b319000858805603874c001e01b250005e05e584002c01cd6c0006096d10004047c670001401e0e8008e0801c1900b484800e080134f00121080d80718a0000a08001cf08006f7009e7d000e08000df021fd0802a,
  0x8005cb0063d880300817e39001398801e0800481075dbc804823eca4004809af0dd00000c82d8080548f001fcc8036bf3aa0000a1ade94002c02b1d4007e54e578003608015c11a888c800402396400f608060110002b8807a0803feb0037dc8016080033d0e2f0880ce08116fb002dac836c08002774b3224800a08008f9009c3080420800175647364803c02af6c002602b44801c842f78800f602f51c007008064ab00032480aa0807a1b00a7c8808e0fc21c02040809953009f248014080018501573480660a3d20004c08003c7010cc880180803d19001e18800820a5080028083b5cd000528803ecd004c004808001e7153e24803a080116306f46880620800f950412e481484b1b8400f608010fd008538805408001b103fe70825804a8e000fc08091db0007f8803613d5ec0038085e09300006480a2080062b7fa6c880060801db30c0fac80ba359d0800760804f0700126c807a,
  0x800c89014ca480d80822c2d0000bc803a0800ec3008d30824267b614000c059e9c01063848580026080ab1900199480c4099726d00000c80b4098ab4000c0cfe7c00360801bd114ecf880bc2a2410000c0801c8b0642e8800608139b50012ac80d60800097080016709ed0100360629c403125d50d001b80801a351c0d008030093689100002081240800e6b012c488062080d9eb0020148012080357b036470802808002e38921a08044080020b042178802a133774001e20cc68000c7e2710001c08004eb069bb880c608001390800167012f9d004816524c0072b512f8016e3fa32c000e080032b0088c0801c01c75800c008010210059e88006060054003247cc78000a08011c52c354480080808fab00023c8016080064d008b38804a0800923003f74803c080263f0019cc80be080002f08001510cbc4100e0080044f044b0080901bc5e001023341a40238578784011008046f9011ddc800a,
  0x81dc210000cc80540803f59029904800c58af64000e04bd000052080000d842de480120817689000c188122080808d005f0c805e080341b0016988038080122300120880ac0801645003b1081ec0800ac100b8988056d797dc002a080004308004fd0395f901080808b5d008078805408933c5000020807e01a16400105ab7fc0048083da750002c48050ac852c006c080065b03613c8262080dcf9000168801808fc52d000018801e01d6f4005405954400de08001a30106f8826c0423100142080524500aca4803008002813d6bfc802c0800c31106f54800a0dad00000e0c30ac00640800d21002f4c802c4c33cc00ba844bb0002401dfc8003c0a35b0008aca6ce400461b1dd00038884480000ad00824005c07bdf400ea080254f03bc60805a1c2de40196444300003c0816da70005288030099738100001880740e1d4000220800a610084848014,
  0x8000430800065071e390062080046963e7ac801e066f28001658971c00307e3edc0006080074f215a008042080107b02148c80e428fecc00840861cc072e080305b0090d080280800013139800803e083422300020c8054080ce6500154c8052080004f058818815e5f6aa4001e0801da50017c0803430cfa800123af5fc000c02f124005003a72c00124a7f68004e087f96900003480ac2db34c000e0e4b08003a080008304ac948012080006508004450246310098080033b1f1200800c0800dc70176a8801c21bfd0002001b5500046080ca0900015c80600804c61000ce4802c08009a90133248384080ad5300a7d4867c080b111001b0c800e8ec43000100801145006390800808001bb06cb80803a080033d017a8480080801d7b004c9c80045e5ce4004408026b30fe18c802a16e5a800120805fc5003034802a68f7a00046122f340024338acc000608002dd0197408072,
  0x4c5f4001c08006550930b4802a080013d0121b0800e080ac5b000cac809499ed84003c6c131400b4080103f008bd48048080082913b8c480c20801b8300e6f880f0080a5770020c88304080007f4238d0802a03df1400140bad0c0070292224000e113b5800465053140002080010f32ee98806c080e97b0002f080100800a758a94b0804e790f5c000601a958013a080682d000c3480ee48e0b8015c08006850028e0804a064bac00a008007e1022c8c8014080d2b300373480466d870800240800fd1009690802c080121d0166888006080552b005d44800c0804ee900fb2c806408023dd019dac81ac05508400c408006d9015f6c81e801b3f400e4080062b161ad4820a08000e3255c80807e0846f630000a480046d5e4c005a0805a2f0066188002034b7c010c025adc00600806b93018bc4800208007d3013498808a0c91ac0040080335b00071480da08827a70000a08004,
  0x8003b90b2f40804607152c01860801475096e28814a080170f01455c81bc1c158c010e0804193004f8080300800e1d2d1c208066080094d00e6ac800c0814e8b00015c8086153df0004202684c001205f878005808018491c9c38806208006cd03ab5c8006543398006a0d5714000e0658b8009c0807577016c60803c0801e1700ad48800a0800ab5061a1c803ca6a694002008001fd080050b00e8cd002e0840c000205000002990278c02a080654d00f40481140c951400dc082cd230006848194084582300014c803a080010708002f904f0b1003c08e008003c08006410d3a40812208012cd0251d48424080058f01cb248096080008908000b5199999001277c22c003814ead4002208003f5012030801a0800a3d001ce48226080010d484b90802c0802285002ea880483805180028080605f01b55880800801a6b001028801808001eb0ce678800606a63c00340802a6b01e38480aa02c600015c09d368d0000088066,
  0x8034690014f0804604a4fc00260800dc9005f98800a92d4bc012e9a9c280034023c40000c0b1348002c086d783000070800a7bdd1c0006038670005408002f908006d3005f59000e08011a5051064809c08007b5005aec8028084148b00009c80c80c6cc0d000004802e0801a2f0082f8808cb126200544080023b011598808408004a300417080126d62b400623640e800300b3bb80028081c49500049880a408c59001a4023ee800e20826dcb0000e4802008006ad0035d4801c080083f62880c804808009a904cf2c801833e6c400428091480012bf00dc00060961f8008c09a9437000020802e31257c0014080012500dffc818602e9f0001e0865317000064800a081c489000780800808435470000d0810807af6000f0080138703298082283f9bb001320817fd1001414805e16c4100012347dfc00060800acf00c660800c080050b954f488044,
  0x80307109b1548014080033785a2b48016034f98002408000e30b9a60801410f2c8001008002d707ec7880740800b930038908036486ab4003c2a4c6c00065000002bfd326c0a00800185321cc0806805b87000180800f5b0078408046285354005a080040f00a980801408003df004888804008003131dd16880208fee28016e08001391375cc81300e0fdc022408004cd04446484420e69700050907330002ec22fec005a080035b004260800e07a32c000c0834d8300074c80400b912400320812961000ad88052068d6c0026156e08001008172750001c8801818ca38000e0800f95006b2c803c080027702c0d480b20b397000540801e6d02029880140800821038b40804e08017ff0d66ac8154080029307a4b480da6a2fe800160805ddd00045c803e084a5310003e086be08011fb056a54808a73ef3000022762bc008e08002832e0e90802008077710063708060,
  0x8220e500011480020800c73001810800a080074f0134348020276b0c00060280700028081ad170010808024080576100fa388006039e040002086420700005881d208002e7552984802c0814477000a6c81c81af32c002e2b47c0007e02c39401ce08000fb01def880f20883ad700001c807c08016f9003dec8236080015d0252a080a60800511080060d006fcd0026080315d00d67880ac08000ef1ef4b080c85ba0e0000a1afe14001808008e90061148012080975d0058f88012100001d08000590d292500c206c01000180565a00036ac1024002e0805abb006be8801801d11800560281ec002e08012fd028fe0806e08002f9031bf4804001aa9c005608009070018e8810802c9a80106a3d964024208003f51d4da880ac08002dd080068300aaa100480801bf7009b70848808005090c8600802e1009740018080003d080007f0f3dbd00420823f0b000210807808002ef02ac00808c5f0ff8000a0804f63004884800c,
  0x800191080031d023871001c593178006845740800281feee80044080026b03c5f08016062a54001208005b316026080482def7000021355fc010c08004cf142b3c80789a0d3400143ace64001601d550001e0800c89003bac8006a951c800500e6d98005e0800da30013bc80860800c6104c48080780800409d13e708070080b567000ff080f01925d00110195a30004e08043bd0027ec8052080f1930001b0810e08035e70661ec804808023a70196d48024080189b00281480840827e4b00071480080805045000e9c80c608000530403788598035c28002602e76c001e3b3420001030450000180802e3900bbb08014080ae9b006c388040080281f06be98808cbce7f0004867bb80007204dbe400280a3091100000c802488a7cc00080e8b7c008acc90200016080090700642c802ab5a3a001340c272800c00882fbd0000688022,
  0x1b12700052080107317f94c80ba080044901e348804e07cdc400060800cc70049b08032080016708001a317869d0006080cdf700104080668bbfc400965d7d18015408000e555bde0801202e89c0018080044f00372c8014089e2070000948028080a4270005f480242d747c0044019f0c01c8080767300020c809c080010115f2d481babb579800b67e0fd4001253af280064080035b78d77080205fef7003aca17768003608014bd03f3b4807808382330002c480861221d0001032a810001a0805c4700050c806408005cb6d7934800e08001e708006070092a9000a0802c57005afc80900b17a4001a46c7500034081af030010688020348b0800b464eac0001c2a0558003208059890047548012080241700658080720802ea3013a5c80f6081538f0033d080e20800a491643f481b80801549028d8c817230fca8006803936800b408609b50000e080280800d55508ef083e0,
  0x803d210017b0805a08155890002fc803c0f66d4001608017d5004cc880d8080004311f23884d0c683a8005857c1c8035c0803ff100c260808260255c005a0a8138000c080040f08faf080ce08088a500023c803402a15c001e0b80b0001808001c17d016080066a92e40008080137b01d2b4801e084ef55000128802808128a10005e8801a08028f7002da480826beb0000260808c8f00aaec800608009d90bbd08801608000e9025b0c80300800a3d03f33c803608000590562b0801e95067c00060805b1900031880140266c0006a97452c00240805281002544815cb96394005c178cac002208005d5236b50830008093010003f080120800dfd075fe4801e0f2fd000260aeeec001816307c0024114494004c080026501da6c808c14252c004c0807a9300030c84f42bfae400a03099240068080063d7f2e448066098cc0000608036cd006a7c80a2,
  0x81cc7b000b288038080024b00d1c8802891f9980014ce64d0007208b624000408002e31327ec808c4250e4003a080214100ab188014080dd87000cd0805e418f4400bc4f3ed4003008007c3007e2c801e6cc280000c2ed9f80028037e480014080276d049c70802e02388c002aa242c000c08139c000083694d000640800757851ad8804a0800119026aec805e9b4978002a08390bf0005dc8062080021d007b8080ca08000a318da1c83c808003ad00551c83b20802735002e988018080d42f001098805c08000fb080010d13d351000c0801e0700a3a880700800373018618802608001331012fc80128847080040080094d0cff1880247ea4a0000c08004d55daed880aa242c2c0006080071f1a40e88034080074550dc00805c0800407a67bb8802858993800e492fc70008c08000670d379880d00840c190000a8803c2aa2000032316784001e01a3200018,
  0x8069bb00c6f0803e080019100c07c801808a9c6f00001c80222c076000060705fc000e08027af004d78807e080493d012a64802a08074390018388046040e0c0008023ecc002a29c31800049f5df000c60801b3100537c84fe07f4b803606d8768002c0463f0008208015652c48c48018220224003e094f41100002080180804223000670803c50b958002a08cf14000464e42c0030080486d002ebc80267c295000403233d0001a0800d7908d6bc802a2649c8000a0800cf103a974800608005db1363c880921f4d7c0030048704000a081c5290009308026081f16f000334804845638c00120800dc9005870800cc9c3e8000c8b42c0003a12f5f400620815c410005788030d3aea800220800293162e0480a2047ee0027c080336b00c55884fe0802ddf08d81c826681eba0003408f6a19000018800e1a380c0082,
  0x38e7e400400a0ab8700000c800e8f30b0001008029110019b08012080271700503480ba08010390a1e3880026a1bfc002a0ff88000160802185000b34802608035c3010078806a080020b00839482524b0750035435818800140800d3d2f7f40804e084812100012480888015dc02e40843beb000124800408003d111757c805c0638fc0040080aa83000dbc8048563c7c00680801115024d7c80060b2520006c08b3a25000038801808030290005d8803a06435c000208007cf00d8208034080063d280d58807ea6e47400862095f00018080011b075e80800406aea80078043ba8000c10797000061d642402a21322e00562080cb03000d148038b8a564004c0811a3b00027c801a36aba0000c081a4590003f8802408014b1013e4080162c6154003c8c70e4004e0800397006a8080d808ab03700003080260840d4b00036480105fb59c00ea,
  0x800305008de08342080139d001bac802e0b748000ae080041b1ef18c800803f7cc0010080571f014a248006080061f033e58803c335d90004a01fc4c00340844df500021c801e0e6c58000c0800c0b03f720802a080055d219264807808041e7002f34800e0801c3d04f0408010080147500fae080140bcb780022d503b4007408a53dd00001c801808023bf0296d4809a080050b006528815e11726c00ee08001bb0154508002084d12b00013c802e0926bb70000308018080004329afc0803c036fa8002a080132d38022c801804a58c0020080007f1a854c8016080686900e388804808014bd100f08804e08000df09201c8030080018d00cc9c80840825bdf000a5c800c08036070114e4807e124ad000441cceb800f00813f870001d88444080007108000950cea41001608013690e049c802408001a30099248024080004f0e5a64806004a9ac000e08012530504f880100874380048d7c538001a63c844000c,
  0x800a6f00345480881e440400200c4aa4006c080268103cff4800409524400420885a2d0001508056087f17b00005c801208004a3004d60801c08026cb08b7b88036080854f00359480420803df30165a880d2080b1f1000834806650c0b80122946cc400121ce260001e91436c00361c971800180800a810028e8801e5cd56c00d20800de5069b78801850aa18002e06513c00420c40c8007408145ed0009b0800c10f198020a18433403ba0e11d001740801b5502843880340821a090003008008064730003a08100010004d4805a082382b000378803c0801bd70010b0802408009ad16579880062800003d0dbbcc01e0803f91006cc0801803a530002c3624080052083f7b10004ec804813005c00c00806673000d4481404fe0f4004208066b5002f80805a08005bf00797c80646e328c00200802069006574816e080008b0897e8806008005cf43422883e4,
  0x7908d800d414ff6000480809f730039b0800a08000e3080066501cdad003008005510104f4801a08010a500f9e8803408009050dd7c0804a12379c003605be40005408208210007e8801c0802a7309042080440921c8007e081c24f000b0c801c05b71c006608002ef004b48809c080074f006ae0800e0802e2503b5dc802203a8c0011005abe0019008002ab19aa0080cc0800dab00121880960415ec056008045ad00085c8012080683b000608801e0846bdf000034800c0ca0e4004008204890009b4802c080189b05a9bc8034081282d002e2c804a082197900065080400800493358a708048230be0000e1a3234009608003050137988012c01634000a02586000380976f0010057a6b0006c080009dac5018803052ec48006208017cb0ad8dc803608359cf0000e8802e0ae92400843ad2d4004a0521b0011808000716b412082c4030be80276087a92f0000248104,
  0x8005c9c3abc08018080006b08001191692f1001e482b2c000c05b86c0056b771900046080103903ab9c806208032cf000940800408006d90106688006080007102fdcc8014080555b0003bc801057732c0006cb2668008442543000c01791900042080161300b7fc870a5ab5a800527f091400800acc6c0052cf3db0002c080176327dad8800a0f663c005003aa240006080768b015db8803608007790134ec809008001f701a08c804c24cd5c00140810df5000224807c0412ec00380809fdf00284c801608001b102e518800808d60f3000068800c0800665703ff0806c0941f800060800a8b00a2c48040153174003c0803bad02e0ec800208e575f000050801c082303b00094880540800d0f44c610806c08001013eb0988048082df8f000108815008fd68b00001883564c72040066081d6990002b08402637f7c0016080cca7001920804808f9db50000308008080032900fa40801c,
  0x80006d08005570280f9001a04a654000c044174008a0415e80042185b9c01200800d794a57248136cdb048014abe81bc01f2080abaf009c9083de06bc4c003008458f500009c80742bf184000408009a307a004801a0978643000010803a1cde5c00020802c0f0026d880b80586f80050020a2800060826a3d0000ac80360800c6d0029b0804256b58c000608e3a0003cca7308003c0805bf1009b508028080055d420ea0802a9dde140006080018d2ec08080980613f0006c3d002800541a93500010080142100111080022e0f5400ac08001c90e712c808c66030402d00806e890002fc816e0871b4b0001c08426080011908001e700e6150048080006735b8ec8012080028102404080161f6c5c004429c7dc00040d0ca40006331b48004a08760eb00014c80040804ed1010cbc8036080994100051080846e9fb800428cf2440012,
  0x800bcf261174803e0822a0900051880220802cef05e92c802c0a95a4004e08004bd0058c080540800e2f0409a880120943e400304c9d84005e042348000e1822dc002a08007eb02de388028166818019e250cbc00d8086df4f0000b480200257b400347beb8c0012085e1bf0002a0808c08006c5005d68806008001a50800269094109001008000ef01087885f608004fd91003c803c0800e9b07bb74802a0800b6f0932908006080353b0013ac801e0801337060ea880480803c0d0021e8800a0c051c00080800cbb00416c8040080011505d3b480300cc114003e080031d006148801208004090d343c803a10b0c0003237910c0004080047f34974c805a0808c3b000c60801208011ab1db01483b40802581006114810408000c10177448034080057702d92480300800a8b004974802032db2400180804a7d002d44800486ae4c003e1ba990000c02fd580012080149f009ac4800c06b59c0082,
  0x2516c00360816255000158800c4242500018080008314a2c0808e080023301efb4802008010a50090bc8016023478005a42981c001e15f588000e08006cd162eec80063f2620001e462424007824c2ec001c08009d9002c7c800608a450005c080021d0b3768824408006c504da3081e208006d9016f04831c080109104b1bc802a656b20000e07c23401320800fa3001ea080300802ea30100c0808408b80810000288022026094006e289f58005808001df0da6288006095bb8100000c80060801115007590801e023304004e080b8cd0048d8806208189bf0010f4805408003c7026f54803c0804a8f002384804c4c962c003e050f80003a080091d01406481262ba040012c0a0338003809026800400802e19001a2882700808acb00037884140256500014080af9f00a08880c686f3bc003c0a0b463000014800a0802b6900f2d080aa0854e530000648034,
  0x5a355c001208083ed0117f880060800b6500155c801e0800313014840803001b8e0001612fa4400264fa428002e0800b1b1ea704800c0859a4d00003c803201cbb0004008140dd0001b0808c085551f0000e880400802ccb00f2e880a205d17400c008c964300002480b608383c30002c880900e915805e8082426f00093881b61837cc0016080629b0003c0803048c1e0000608001bb02d984801a080071f0c03a0800c0801619008888801e08010e7015bec803c0abb8c000c0bb0cc0094c59afc0084081048d00041480360800a131102e0800631145400080800859004a0c8010a4f634001813302c0066866ad8007e125ebc0026755b6000a002f5e0000c028ed8001814a678003808a5b7500002880520800bb9083fac807e4d4438068a080b32d00257482ee080fa3f0055388060080051102b3c8800205bc8400220a77f0000e,
  0x806e1700021c801808013ff0687b4801a24b468003008000b315834880a01ce3a8003c02cc7000cc08027c101456880300888d8000c33c30000b408019cf0b3d4880740802f7d02749080240f3cb80042151abc002208c644500006080560800c5b02b4e485e836cebc026408011a50017b480120849855000038802a0800ed50046fc800608eaf9b000028800401ff500024080005308000e3d24e4900fe072b0c0022080247f07fab8802a080011b0300fc802a080d825007fe080080801d4101b170802833dec0001408001af032078800408002f5005010801808003050257a0804a08006bb0039dc8034093ce4000e095248009a096885d00000c80481be4e40024035994004a710b48001c435810003e07774c00400802593028e5480720800e8701abb083d219431c02e22be348036c08001070ae270806008002815d1290800c04f8480020080e1f70066988006,
  0x8008bf23851880320807e290158cc801c19d9340012081933f000bb8800e0558ec0046081b1c300009080d876c32000de08003fb051f848488060e6c00fa080094f03a32081ec0801813003648813a41ef7c0006ae7d180018081e71b000128804c765900003008012cd3db1e0800c08b0c800260802881001a6c804c208d940050592dbc003499726c003e08045f700c6e0804608fe5c000808000430957a48004086611f0000548018080241705a8c4805c080329901bea480c008ab11f00001c804ca710e4001a037918002218b7b4001808011d7008e5c801208019ab002670804a0807d1b000e8c802e080002b080003b0b34c100a29228840014830bc4001e03c458001608d12c00f808008bf0bc63c80760800655d27ad082660471d405467f8aa801120800cb3085284800e0408b80042080051700478c800a080065bab0060801a08775f300002c8010,
  0x3f8f80010519fd8002a0804253004e0c8002080037700670080160a2e940170b5bc04008283bdd000200801a2d0022f084de0803d73001cd4805408133c300066c80680801ea1000acc82400ba50c007e3a0c00001c023a1800240828715000d808012a1de6400080895b5d0000648058080014b08001fd0e036500a4080a0570049f4801201e370000acc65dc021e0805d170026e0801c0801acf000bb8801208002f500d4ac800208000c1049e80802a2c8ec40052086328007808006cd3a0218804e081039100051c80920830deb000718816c05b200011a080041b659b5c812612c180000e34ba2401aa100006d030f10801606273c001456d394002802a6840090044d8400260813153002c00817a25ebe4000408001b10c2e2c80380f54ec002a080032b00c5c080a8277c70000a0882f2100003c802c5d3f14003637f4180010,
  0x2a1ec00de0816465000168817a08006cd00504c81f408021e50014cc80a20800337043af882a60273ac0006081b77b0004f080a608007c90993cc80201bbf9c002a080032903a55082a408506ab000078800880da48001e08002f91eb1c4804214b7180004080099b0332d080062f2b9c0012080706300e5808044080006b031f88800a0800b99003f84808038981c0022080002b736b6080800801115008f20809a18dadc0032608398001208003d1014ad48010b11a4c00540227c4002408002cf00708c805408003290f8fc483300800b65002de485d208000e501d978800a4fb9cc0018958efc0002028520004008e37cd00006080683de8f0001008001998b7cd0801425be180036b3109400165d55b00194751468000c06dc90000a02088c002c08062db0026a4806422056c0006080397d004a108026080032902a8cc802e0963afb0000188008,
  0x8000970fb1e4806623ac78000803a318001608005990399e48012068e98006c52e6c0007e0800d3f5b097480321e68e00010080082115c840802a051d2c0008080ab7300a06480400c84540078080605f00108c8044d6f72400be402a38006e0bfb9c004608002651926008032080033718a814804608117ef00039081740b84580026080dd0f003704804c6f864c005c08009070024a483a608002a101e9c080ba02af6c026408049df00054c80060801145070a8880028e0db4000a0800293005be08062082f36b0000c4800c080160f006464804e063518003611f7dc0006080028708ea5080460829fe1000114803c01aed4002c080215900299c801008000df196d1c80560803b9b0063088022080035b073824807201a16000b60ab314005e08002e38b43588020080854f0007a8800408135af0012f080502ed4d000643c7fc8002c091a68b0000108046,
  0x8eb3fd00003c802c08005e7002f8c803a0d24500140031750001c031308023aa8e6ac000c0c24e4001a9c4858002e0c408c0102087002700004880ce080978700043c80520801369001d88804a08b343b00004c8040080df7300615c80fe2b5578004801eb78010e498a2402b68ada70003808022ed0016c0804c065bf80050c2b4d8003a081a3f5000bdc802c0801a7d004a14804c08021c101a40c801467e9ac00dc0800b7b00140481501a24c400a412481c013046344c0014b4c46400b46fbcfc001c0475a400a20811e87001fb080327d91d40046080009704bc00806008027c5027540800e080800f00041c8048a2856c0012032210000a08017f30021e4800c08002ab01c98c801809be8c0174083a62b0001a48002080827b000388833601d9bc01aa08000ad047a68815c1ee3f001cebe265c0028,
  0x800d13001458801e18e49c002a0801a2d0075a8802a0800e4b0020c48138037a7c003c59553c011c081ce1900032c81180800fa30f7e0c802a0803e87000d208002081241300022c8012c965a800520800a8b65460c806c080006502fae4803e0807ea7007c00801c0806e77004a88803e0806443003d4c801c080793900459c801208001e70cd35080500801307058190811808002513589e084c80800313daf37080022f2d9c00300800bfb0021a4805a080017b00e788806c053f2001ae022164002c1d4efc000608008ad0350208022098d24012208044db013028804c3906c000c60800f4d12123c808c0809df10007fc80c008140d1000a3c805e0820e0002417ac78002a04c05c0074a85b9400220800d3d024af880b60816933000d5480120804625001e6880a6080d8d700093c81d62ffa10000a080aa35004b8480020806f7d00327880fc08009053203808024337fb800a208020ab02b5ac80dc,
  0xe63f4000808012b30a55b4800c080037147cb3480460876c67000048806016fde8000c08166e10002d08108080018d014100800e0800925120fbc801e9fa92801cc0f7b3001ce08008693da61c810e08000c5052a5880540d8cf001b208000b55ea4dc8312080010d032ea880120806faf01a494800a080434f001410806608082fd00261c80380912591000014801208005930167f0800a2d8d24007408caa400540e31f40006082761d0006a0800a087cdb10000e480067388400054085f0800140801105024070803c0800c07001df8816e08081bb0003ac81ec1ec02c004e036ad8000411d36000900390000066bf0b440066080399500073880500802e6f0007d88010092f8801400a6e8803240813ecb0003a081500801163017cc08052080db67001be4802a08001a314f0e880060803aeb0059ac80247bda6400180800ddb00893480180801d3900c5048008080016f01999c80ee,
  0x80236b1284c0803cdaa2880006080247f0033cc803e02cd40001c0800161096ac8800c08016071cd970800658b4a4001a0804eb5000bf0804ec596240030114f2c001c051744002c08012cd242bac8046bfb8a800420292bc024608006cd12e418802a08169970011ac841a08001751b978081d408017c90013388018034158001a115bd4002a08057d1007be0807006abc0001408008690080c8809c3404e0012008701c9000020801029cb8000447345a80010080015100a8a880020801bd7001f7c802a019b80000c080050300f928803c0806f9d00025080280f2820001a08000e3020c7480300806a370032248016080e23d000d2081f808005e722755080ae03adc4036008008bf011d0c801a080097124236080180801fff001370801e322afc001e080148d0027288012081e94d000974809608007db09701880222333c4008c0802ba9003ae48018080051b0082548040,
  0x806bbd0063f080f608001df46694480246cb8bc008c2601c4001609f3477000018801e0805f9500b03480440ca06c001c0800b57830904803e08022e50146e081cc93b3b800cc081985f0023108528080001346b8a081ee0800b231cb19480460807a0f0005b880020805e69028a148016086e3530000a880440eec00003a14c934002c0812adf002b9c805808006f100d50c80260446c8002408028d907457080040802573035b088066080008b046f8c800211667800a0080139d06cdc880620818d750006f4802a08e540000632dac4004608de1db0000488128080071301bda8800aaaad2c004a03691001000c42f000500a3deab000010806021e350035e080009d080016111c63500084edf54062a08002cf0097f0802a080a97f00c38c800c093169900001c8066d4c668001c35a5400002080029504166c800408178d500051c803c0801e2b0045e4805a08017e1000e58801a080463d048e9c800a,
  0x82335f000358800c0800049145af081d402ff78037608004d5009ad480ae080004f04b420802a0800b7b01f82480140819e910007e4805e0800bcb045d98800608194e30003fc801808dc2bb000024802c0811f2d000e14802a64000000180803b81047b90802e080c707000474802c080007f057e0c806a05bab8019a08001cd02344c803408008e90eb0a4801e0804a8701dbb083aa08007090b200c8048040f54002408298ff000cd480160800fa310aa18800c081b469000600804e0803a4b00074480441c86f4006a08082b10009a880320800b150d7b4c8078080c401000194806a080080f0947a0801403621802a046af6800ac080280305a2a081e0080110b3260a080260805fe3000c3480100f4c1400660b2818000c08005cf00ae90806c8815f80002717d0400280827fe300006c80746debe4003608040a900d450800c080e003000aa880100d84c8007808001a302893880320800a8b0054c480309b2fc4000a,
  0x1beab40002080134f0095f080d60a848c0002068ec0005204b774000608004a906b790802c1b96b8001c08002dd7c1a00801e0806d3900461480c2687140018008035dd0505c0844408006b900da9880e430cf700072c60094002e0800071080023b078f9100360801367013104802a08dfbf50000308024080074f00877880020803a03009ba4806408016f7001a4c8026039e9000220801025012ec480ce0defd0013608060cd0005dc807a102f10005208004092cc1b4802c080004f08000fb04ed0d027a080358d0011a0804256c09400202dee8400e40818c8900268c80cc080877f009c1480d07a862c021cce6544013459e8940022081d393001c08800c08048e500f36080aa063094001008072fd009bdc800ca825ec0024080061f002dcc8038114614008a1354280210080028d05d9588048208af80286995f04000608002512aca808024080015d01abf88008,
  0x5d9438000c2d384000260726ec00220802e9d014d90800c0805e2b0282788068065df800220801fe100176480140f8fa4002402f5f4005a080e9030008608088080675b0003f080e008137d500245086f008438250000b080040803341000a98800213397c00ca0801e0706c8d0801208464e90001a480360da2800044b1105800420801b7f00172c80881151dc00440823e9900016c802a08079af0028e8803c455d1000764423ec0008092aedd000014800a080008b080015129040100200801bd900314080a80806ac9001130801808002e30e32c0803a6ab474000c080151f009a8c801408017f30012dc80280818f6100162c80060800b57009e70803c08009771d2f6880f2b1ea5c022c31df04011a0800265020f5881740810e1700042082be087dbc005a741ab000260f3e2c002e2efae8010421fb80005405a63800c44d52300074c3ca18003a,
  0x800c0701230c802c081adc700098c802a0ff3100094333e28023a08008bd06863481560911a2b0000488036080157f023454800e05b3400010080536301d220803eaa57e400480801fa501cd0c802a0804c7f03cac08030025160000c4385080006041b040072080065b01cac880281a0f28000808005a75b2248803c080015d220400800c0ac4c800120800df3020704801e08008c318f0c8802408e9fd7000040806632eccc00cc04ba1c01020b2305300000880242d9590008208011ab39479480720803d970006d880080241a8005808001f3080064d00d2a900d8c6b058032628c97c0304070344002408000c51a9214801e1839600006357d740018080007105f2d4801e08390a900046880d4126ec00034080022d08003e500bc5900660839ee700006c8038080047f01000480160800c5b08e410801e08005153f92ac80020801393026ab080240800c0b08eeb88048080006108002690290390100,
  0x802e3f0868e0813409a358035468d25001600801acf006690801e26c9640014abc91400224a5e1800360bf8a400080800935004ed4802a0800f0d033f98810608f1375000054800e0802593000a108006080103f0096bc805e6cee98003c080032b03f0908066062afc000808093f700023c801605f11800140c6200000a080016f05bfa4802a1f7cb8007e2a73d40066080009579581080c60fb7b4030208002810800301008e4100de080032b014bcc8040080bdeb000204808609bd84f000008841a5c1f4c003408003130676ec802a08000e90800407024fd9000c0803b210038708050cef6f0000408006170df938801a0ac34c002e1081c8011c30298000760802cff00ae0c801a92902000060802065014a44802e08053b902fd78804e0ff42c0002b4494800720b34140028084a1a90000e4836c080141b1dc5a480020803b53001c5880580801af30613c8822e,
  0x361a5c016c0f4af4022e0702d8001e6b1174000e0800083067300801e795c8c004208000df080037706cd41003468c5c800080357280036082b22500007c8060143c8c000c0800dc700cb9c802e0800e57022cf8800c0800067434a90806e915d0c002208041bf02a81081e8095ac51000020801203b984004608006830040b0805c61e4a80186a355ec02c2b699b8001a122be400424b0af000460368940014080017f08001f703a28d001e080042519028080220ee224005a03ca380024104640003c08038cf01d178800808002cf0051f8819e14ba5c001c045bdc002a0853e4f000030800602667c001e45fb88003c2cc250001a08005d102905c80ee0dc5600164080513502cd2882fe0808843008ea4800e08001251a98408034080991700160880080800b032fa42880060c68d5d00000480400804cf10009cc80840800101209964802a,
  0x798af0024c054ad802f22edf34009c080061f12d11c803208001cd265d688030080e53f00032880100945eef00001880500e7c08000a08078d3002f04806808003d707aa7c80040807ded003ec4803c0801709184fbc80020801a1703ee308010080cfb300555080120802735019f2c8038080277300c884800a7b47b8002c2076d0005208028bb00468c8036080142f00228080b032e7e00120080003509496084c80bff50012c0802d8901265881aa080028d27f9a4803408000a39ae0fc801e080001d2ab70080208b4440000a1bf624000c06963c00742875e400343dbb7c0020a6bdfc0028081639900066c808c08037a9000bbc80403107dc004813626c003e080002f077c30800c080051b250f788058a5fa0800088c19280034080103d009e10802402abb8001e0d827c007e08012d1166770804408008691271a885500800071080011b43c8d9007e10ac1c0050,
  0x801d53000b0883cc0800443033890813208f0199000014800a081394f0025088090081ffff000138803008020a1003b28825a0835ac7000854803a081b253000090803808107950002c080f408000fb1fb8b8802a08003a97fd10c801845cb34002417d4d400060800397ca6200801295f97c00720803b71002838801e98fff40020080040900a79c804208003ad0269f880f0080363500327880e4c5ce9000dc0804087001218818c080201b0058808086081443b000f3480180805d0b006ed4800a0801951000b7081b808007516ce9c08204080143b002518815a08017bf00a7348068082e12300005c80163d579800b408124090032a0804e08064670064a48002080074f01c700803008a896d0000208004020fb800a808b6c8003c08001e706135080180ebf20001e0802ce30563ac80380825159000104806426e1ac002074b0dc001646e84000e642318400060800277011a5883721dfa64002e08005ab050448802c,
  0x80010100f52c8088123b4c0018080359907773c806c08007eb04d4cc800801ae7c00241a9f0c003c080101f06cb8c806008001c1013de4804e0aad400168034af000d808007db122540800608068450017fc82ac080847700317c800a0800727160ed880300417180006080d6a5006aec80903764940044a19e9c04c20a2d12b000010801e172414002222b0900026080006b08d19480040803e330006fc805a08000971054688024080019108004d500d7a101380803e29001dd08012080009d6d11cc8138080085d001cbc800c080067901397480240804eaf00102c80140801db300184c802a08000e50800257064581004e08009d900440c8030080b04100220c808e0800a495ede68800811238800281ce5b800a410000712dddc080fa02421c008c08005b302a7b480d00801cf90ba93c803c0860f2500003c8036d221f0006c080097117a0a880380807633001228801e0804ee90027f480fa080753b008a78802011b0480048,
  0x8068ff007d0c809c080708d0002bc81b60d7158002a08000ef0800581020ddd033c081207900031c805e0800905010d70804e08003b34726ec801203c750001808017e1007e6080060c06b40038084b9e900039480120802135002980800c01e0b8009658a3b4007c0926f40074080ea430015d480c4103ca4022ab7ff80002e0800101040164806c0424ec00ae08022850016b0805623555c001813e26c004c0c5cac009608bed5d00009080780813cb50011a0805c08000e303342881fe525a1c00f4080050b003fe4808a08017c900d5f08014082448100035880060800d3d2daa448084080051501192c8054080f8470003a4802808012b516328480420800ad900d908805c0800bf507c840806c08003f1297cc8808a08038dd05cb3c805e891fd8003c0803a15012360813e08010a50222cc81f8080013702b26c812618889800fc08002b3006db0802c0806c7d0008c880220706440054087c4ad00006c8014,
  0x1a25e800303db6b8000604bc2c00ae0802a73055c40803408939c1000078802008025730012688024080045501cd308046051b4c00604a89bc002c01b3040040080035f0283bc807e10827000660800dfd047cac806c7f33ec002a0a9a88006e0800f5300607c8034086c9402420810ccd001310845408029d5007908805aaa5cd4002a0800b47247d40805057c1a00046080d8230004ec80023ded100024053a080078080481901638880180804459006fc881380817279001498805e0809ba1002d9c800c0803be101622480020800649030d6080a608047170015e480740808e8d001e1c80120851e590000f8809408005db352aa0806607299c00924c0a300022047f4c001a0802aeb088918800408000834d6310804e03ee2c00cc080092b1f66ec80300800655007cbc804408b81c005e080480b0003a8820c08001c1033380805202907c00cc080844f0070ec8104,
  0x9c7e4004e17004800580216a800b608002810264bc81de080014b01ec6080140818f6d001858803c08001333ae98080281aaab0008608501b90001c486c40200040024b287d4003c019bcc001858aa9c0030080013906f444800211018800240810127000a00802a028e14004e08000e308008ef012c51006c04778800160801ab1047d24801808001b100d68c808608008dd0193d080880846d870000c0802c080438d0009c8800c080a4ed00055080e408004fd07b788804608387f10000548084cb4684000c0812f13001d7c800808001a533a5048022080e63f000138800802e8e8001208100f1005654801e08008510043a88120080b281000178800c0813ba300014080a20e4a3c067e08007d3aa1e80807608004fd0735e480a807470c0084080230b02befc801a0814503000248800a080019109cce4802a082802b000960800c33c828003e028dcc000a01b8b800181120080020,
  0x777c800280800751121d88806c080025f07d5508078222ea0001403eb4801f60801ead01874480300802b5500056480de1796d004380fb100008002da0000b2080011502784c805028c67c0004111ccc00740833f7300004c80400a96f5900000c803e0847f0001808000ad03e4a0800a09525c00427a3fb8001408094010013a080540f31e800100803c43065448805408005c900bbb0801e08090430033fc8086080928d000c8880d8080fe8f00063882aa8fd93c00982b736c0024080094f4b3f64806a01d0e801203a32a8019212275402f60af0d8000611e534012c01a27c0016060d38000e080641500b974801813ef440028080092314a7ec801a08000b508000c525bb49003a07d4cc0026bbec98007c502830000603d91400cc089604002c056bdc00040938935000024805a9715c80032,
  0x1ad3a8012205657c003c09991c005218e928000c082f7af0003008080080035b06e80080f6084a1d30003a48142a6bd5000180801ad70016208044075358000c08000ad08000c50590c10006410b5400de10cad8017a08000c70170848226080f12100016882ca0802aeb0017dc80060802c0f05a438802c08092ab0040c0801888ae100004080060d01a358802a08006b90cc474807e0800011119fb8c00e01b5d400540803fdd003a4c8004097f44000208282d90001788082083be330003b4809608114eb00013880a855e3d8002608001d304f7a4801208008bf08267880fa0804fbb0004a4805c0801cf307d12c800c083e81300010c8066080283d00383880ae06d0ac024475de8400e608023030007b880ea080de6d00016c82288c815c002e0805c6f004f3880120800b47004e6c80480c41940008080269f000a048018162fa400c00b83347000004801808014a12dc9bc802e2e3ff80080,
  0x80159b002b1480424dd870002605c28402142d07bc01b208007b5005138806401a070002604e74c002e06b6880060a3ca58001e081b9fd000084802657da20004208001e704065480221e508800ec0800c2f026800806008017b90790c08376080eaeb00012c806e0802329006e788070080062f1d17c8802008abf80088080150b081678806c264f900002080baa1006914801e037eb00118100001108000ef17ca01002a0800de500db84801401f78c00d2080011908001cf0195e100287f6ad000840801ad500442880c60dc56c006002118c008641d8b0015a066e3400a423adc400166be1880068080312d0009f88040a8f8880042922bb401f814ada4051c032604000e97457000180653c0001e7cf294001808154ed000b0c8034080869900020480380802ce301facc8012246fb8004c0800dfd004bc08024,
  0x8007f700402c8006080009d0b9370805c01e328001615ca2c0030b35dac000c080107300bcf480081017a4003a080022d60eeb0803008000b307be10804a01ea2406be08002a50999c081bc14e72800c6251c6400028c3578001604c83c001a0800f2905e948800c135f40002ab062f4004608004491b6420809c0800b230061f880801df3d8010602c0c4004a0558b8003a1ad2c4006250c1700028024180000e0800773024fd480367d5748006402c610004a080130d1b886c80340820a40038046fdc00f009751a500001483c066c664019e0800f4702ae088178080052906d038800e078004000a08015d70097c88030041f58000608007ed00d4dc8018080016701e114801a20a8080018080010793c668802a3d62ac00820402f0002601ee4400700800aa942522c811408012fd01890c8054,
  0x8039bb003030801a07669c003cc7ee6c002288d340000e0803c4f04882c80b80801d7d068db480c80809ea100020c803047c3cc00a00392c40086650f98015408005f30c66f080627d0f0c000c0802b9704411c82041db24402d00800d8b00256c811208000df08001a5015ee900800801ca5002bb880161e0024006c07cc5c00480803dcf00090c802608012df0328b8801003f8e8006663a0ec004a0803e230007888078081695b001e08804c0800359006cc0806802fdb00078080049369d1008004044c88000c083fb4d0001e0803e08007370201a48064080438d0005ac80140800c950557b4802a0804a1d0003a081d2080023900648c81ee08012b50fcfe0853a0530cc00120433780064080017f37cbc080a208000e508007eb01823500200800d8d01d5e4800608001cf33509080220801b9d00746480260800b1b003b208012083a7c00820801e1300ca08800c0800f1703696080420871c9f0000fc8060,
  0x8003730800908034644538006808047cb0151e8800a08ebb8f00002480540a1a43b00000c803c080002f1d0bd4800e080430f0029a880300800b15005bb8801605546400080808923000c94802808001af0383c48048089c6b300005481e808006830125fc831803115c0246086a7d50000e0804201f0f4024cdb77bc000a0e0cd0005a50ebfc0006088fd530000908030039930001e64c95c000608146a1000df8800e0838d05000574801c035ebc00020805beb0003d080a208008ef01e43480282d56dc001e08000e5031b6080900800f6b001b00800cd5cac8002604995400060a7870008a08092b900192480100ca71c000622599000180827abd00006080140807d03000328800408c010004e080045da07f1c82840802b6d000e848436080008308000a709bd61005008036310005c080308f8ae0007003690000f6063c6c008406642c00843cdc2c002a,
  0x80241700491c802a0812f17000410800c08005ab16526881600800cfb02b7e8801808001610218e880b601cbc4001208028210133d8802e0800b8d006924804208000292502d8804e0801499006f2481640804e9500622c804e55d3c800240806209002b1080160d479c00d408001a3037e5c801e08000b308000b503b5c1004e03657403400894b400aa08066970002508028286200000208016af0016b480280c1794009c1b464400440835b250005bc8082961a2801940823939000340815608014e314a04480300805d0500064c80f00642340034080034715506480420808e63000d98803c0b9cd00048d0f260001e05421c00240a1c10100000c805402d39c00aa0803a6700452081b0080006b080033b08e7010294080007f16080880120b808f300000480520800119011d30801a164cd4008208032f903f9a8801808013571872a8803c73c4d0001e042864005a08016eb11fdc080540803fe90505f88014,
  0x3a2ae400ee0800527027108805008004eb00ba8880e20521640050393f44010e6e3018028c0aed80001208057470013a4808641deb0012006e7d000dc161c2800f2342374010208001bb8bbd70805e080baf100671480180c02ac0020080033712dc848004092bec0018080c9b50006fc800c08000c706cd2c80023d9150008204dd9c001401e30400124a6aa000300d3fc000f008050350160a080105997c0001e08005a7306b04805a06de3000ae080483d00045c80d4081557d0005b480e808b572300009c84700800e350074b482aa0813a800203d013800460800a93001d34801e155dc00048083acf30001b08018080032b00498080d20ed6b4003e0b5ea0002a0800287080028d0068cd003008418db00026c80120871e81000088800408003fd018a80804e4e9d8c00120852c0000222ee4400280800fa70013748044,
  0x81dcad000e38807c0800c31200eb0802cd2114800181079c8007e8e2c740004082c61100039c806208016e501b9e08022080018d0136ec81041df8fc001e08004cf00d9e8800408059bd001a1080380806b95004be0806008006475306608130080007f08000a70231c100440802fab0069988138d3460800be081c7b700008480728b5eb800ec01e13000120800a6343d9bc803c034e3400a208047870021d080282bd2e003120800acf003a5c813a02cfc80010080f2bf000d98802608290bf0001ac805208007c9047fb8801209af1400ce080085d9a10d8808ad3ef04007ec5e168006a080014b0398f480f60802d4300b4788062ca92bc00220800463c436208008080004f08001b705087100c00c437000c608250b500053c8136081742f00034881e00314e8004448653000421fcb44004008029e3018d8c800602f040003640a87400b6080003b3c22d88030080055d00ad3880ba,
  0xb602c01564c3a680268086c35f000078803e08001df01238c802e0470a0006809e7bcd0000108042027a34005208114df0016f8800208002a10a924c80341354a40012111108001a01d554002a041c30000408119a5000f48804208003e503393c8248037d6c014a0822df90002e083240801c8b003578803401d9700050420c70004e08329e100065c800a0dc920000e195e0c0070a620cc00363a89d800600800133080029502f1d90008080771d01b278805a0800f4300cfd48078083e66500005c80c40a4afc004208036af0558d8801208043f100107480920804b430015108028080052f009ae080189d9ad0003c080413302548880020801e17002b7c8088081242d00012c81022db2e00308080157d019b708078093d1af0000208046080b8210001ec815c16f71c0114121e9c00d80801a7b016a7c8030a1ec7400260cc7180022080028300afec8056,
  0x4bcd9c000c78f9f40036080099b171fd0807218797c00160800b1b044b808038021250007201b62c033c080394100158c801c080008303080480547095840072080009708003fd01fd7100b08e84f0002408034c9026bd8802263dbcc0018097ceb100000c800c080041905d78c800c08084910014c4805008008150398bc803a0806db1000690800c0800fd1016d5880ba0a1304006e081e83f000ce88280045a08017408327d70003c080aa080075100add4801c08230d100009c800608014b100136880300801fff00ffd88032a9e6f4000c0804451023e84800a08012df000df8800e080759100034480ae0806ee900044080280800a490f74d0803c080035f014628801a7dcbe40412080006793ada081d60819f750003ac801e064f78001808018370014988006080545f01d114801620bad000b6b18e540010080051b06219c801e022a88000c080076dae87f080aa03f5cc0070086932b0000548044,
  0x80dcbd004d3c8436843c48007e080244d00090c80ce05f5900036da2bac0010031c5c000eceb598000c0800259005ff0807006b5b000666ab1ec008c7b4de401c827356c001628035000260801c9901249480700803ae1041a54801414a8ec002e08000c7017b80803c0804789010db8800e02e7a40060147a2400221e6f78007e08002653c80dc80480800dff0192e4809008034ff012d14816419d17402d4736dac022a0d61180016080c8b7002274800e1ef710003018ded00034080461300832881c80800a570080e880c603786c002a08006f102a468813803a938000808083e70002f8805e0800061220c5c8008080eab900047c8060080022d0094948036154d800012080092300ebb480841e6d84001c080591b0069b4800e499600009669949c009a08037df001020832a08018fd08f00480fe76e370001e,
  0x801a35004bf0834208016ed001fd480c2081b6e9000308803c1b2890005201d39400180801871058e9c8042080092b1c94b880840332d000800285500004080a2b3001188804403b3c00066080f2bd0042ac8046082c71f0003a88086080004f080010f47fc45006608000432b1a1081ba080103d0c249c8020080161b0959a48012149d980016080a65100858c8014080067f003acc804001a304000e080594b01e728800c01d590001e248b9c023ed6cbd803fe086b26700008c801e08008230242c080940645a8000e0800ae701ceec80ba08016f70cf08880040800859008a00803e04c0640006080a82b0006b88016178e8400120805cc9000348802a032acc00480805fe700375c8024080077901e21c806203bbe8008808025bd00bd1880780804a5d012e88801e08017cb0022bc803808309c50000dc808a08002f932bd9880520800b8d0a959c80080800cf11c04d4819c08003cb02afe4819e095c81b000030806e,
  0x80005905147882e20803e0500d7e48066026368001808028f70a4908800a034df4001422274c000452e084003694bd98006008001f714ccb8c00c0803c290010e0807a08041f90096748066083e4830002608024080015b080036d016be90324133d900076085f33b00008482780805e85006884801008955db00003c808c080020b02b55c80280800fd901451480260800329007460809a0690fc004219f7e80024080001d08000c50c3ae100aeb5c4c4005a2e40d000860825baf00038c815a08001511929f080380811bd50004a0802e080069d00e31c802a4bc510005008026cb000790801c021b8800362ce55400140803d030017ec801008000bf05c904801e117ee80030080009d03cf48811c043a5004de08016d9000f8480140800a2100b4c4801e08016eb010930802a08078d30003348028080010f01145480120432a8005a0800617030f6c8006044f8800080801a4d069778803c09b0200058,
  0x800d3f004bdc802a1143d0005a02ab3c003a0bbe18006e86a664009a080074b0100c88024080052901ae5080200834069000850803408036b906a21880aa0831b610002fc80c6080052f1e6218820408c6ef900002080f6111884021c0774ec03c60800283027830800406aa28004e0820c8f000084800601a2800018080100f07e930809608038dd00c96c8012080004908000d3483001008a0f699c006001b1ec00061000017599520803208005d144fdf4808e0c2ee0006e08059e900446c80ba1b4370003c0b3b1af00000880180c9e4800700800761125b68800603e544002a080016708001c105e9c9003208004275f683480660800fad00636880226071640072080030508005db00c091003008018c1005cd081ac0216c8023204dd3c00140805aa102acc4801c0800cbb006c54805408001d31c40ac806ea76f9000d0080052f0645f080c6080101f1fc4c480c004815c001208001c9028bc0814c,
  0x8015c501fcd480e405775c000608001610117188080080030138582880ca0808209007164829a0b0c7000500800b47020030803a080028d04bbdc803e08071ad01a680800c2ff9d8001023dd08004808000c73153a8804a0805b190018a4800a06a23000cc1e74e8002c0801e3d197020801e082450b00074c804208029870023e0802208003f1075da48044080011b00e90c801c0865fe300017480240d170c00da0803b2d0034a080060bc452b000004802a08003a9545600818aa47e940036080047f00a680802008358b1000640800c145fa8001ea16164004e080025f026570801609f255900000c80028062600040191760005008000e9091c00803c090a3a5000038802a08001f308005d500dfad013e080074501370883b208c1ed700009c80ae080023b006828800608015bb1d2bfc800e0802d8901b4108064083c85100028880720800577003ccc802001d41c001208002ab048f40c08412dac8001c0800071735480809e,
  0x8024fb04082c805408e362300001c800c08500c90002248010080594d0204cc80208bb73c000c6127e4006a0819c810012c0800808004c10673d0808e0800ae500245480660705180020080215b000a48803aac6ac400ce7bdac8003c38f800000a02d2c4000e08000b5022130801e9d312400340803ec301899c803c230d3c001208005650047d080e6080238f00c67480942035140174081970f0001d48198102e940018080003d08004810845ad001208002f5007230805008305470001f08048080aba7000400801c0b33e80066080d42f00035481a402fff4031a0805315000b8080060804a39002f84801008007617fe414800803d3ac001808010e7052f54803c01e9ac00120d30b80048065ff80006081ddd700020c807e0800137054b20813c3c7e18000c0d767000240800b1b005ad88006ace384035c0818fb90001e4800408024cd00453c80140803dbb00098c8034,
  0x83558d000144802a3053b8001808bcd9d0000a8809602bd94004e082635f000060800208016f70393c4800a0800f4331132880440800d1f44630080121d699c00160a413000600804c010009f0803c080694900088880500800b110ad3f8803408000291da150801808000d301a340802604f96c015c08003d73b3ecc80d2080037700525880222f660400420801feb090510811c08005ab008e78812007e2f804740800577051cd080160800e7d00d6a4802670f8f8002808041650015d88140080ecc30000f8804202f104004021006c00300f344400080c091c000c55ab04000a7829b800366bfc7c01dad4b39800f20800b99019ab4808208004cf0a1b8080300853a7d000060802c080036d013b888064080006d316200802608001c1046a3c800a1ea3200050080035506c7008036d73e24001c69bdfc00e4080847700021c823008052bb01fd74839c42e15c0018,
  0x80010708006f1017511001211a13c00243a9ad4000abe7c70002a08174d3000474803c02c2a40348080a64900218480e408095ad004f14800e096170007008002a1039ab0802c0807f43004958808204772400140803e650050ec800679b38000420800065080006b400205005a08005cb1e2788804eb107dc00fa1963c803bc09105bd00004080ee33801c0008516cc4003a02e3e000201e4a60000c57cf680006080160900cc2c8022080109100e778800c063720001216a3ac001e01b540001a080045d0096d4800409a14c01040805deb0027d48010c1314c003c0800e3530dca4802c1a2de400780802eb10277dc802a08002870cae08808808030e501b918801408025bd000cd0801231b7fc000a081333900013882180800a1f001c788612587b6400de6a4ed8000c1046f0006aa1a2f400240fa164004208043f90013b08012,
  0x84e9c001e0800d01003ab8801227286400ba08421e50000e080046da3e800300809fe5000528800e0291ec006a08000890ea1c8802a080501b020ebc80d80800bc310e4bc80d408021c108553480220a6b78005601b2ec00340821e0b00060c805c0805cc900195480be0802dc50021908026080061139508c8426064678001c559e0000240801f0f01d1d8800689c7e40012091fe0d00001880660a96a9700000c80186084e4015e385610023e0800b5d04a46c809e080cd250003e8805e268fbc00320a3898005a9ff3ac001208009f7005de0804608011e725f5fc8060080051506a32c800c0800e710235148002083ed290000588016080421f002ff480600801db30078b480ea08017a5000b588030118248000c0800b234fcf808006080011b29d81c802c03392c00102982cc000e063320004c1a69b80324044a00024c05716800500800347004e88800c,
  0x3dfc7c00103bc3ac00560802af10623f080120cce2400520800be10012d8802c2d71b0001e1658cc005e08d79a5000018801e22ef54006e080269b014c6080580800a6f3335108120081ee1d000bd0802008002dd0275b081c6860424020c080013308001390fbbad00244d0d44023a019e7001f2085e46f00013480480800841018794808253533800240800167011a30800c0801381011cb88024293df00024079488008008229eb000788803a086117700003c807a08050b7001dc08066503f2c0112081a77d0006f0803c0800a7b00922880363b997c000c0275f4000e05d9e80010029778000608000c506b97c803e0803c97019fd080460804b49004dac802a0800859072db080680800d2d05ab6080c4089ef5900001880420804fff0025bc80440abe6c007e04c6700012036f14078a0800313b717588066262914002403b31c001e0800061063768804a,
  0xa1c5f0000608008dd003064804c0a74540012427d2800480802573000ac8800c08006d31feba0801a080152b0ead0c809c08038e10008a48012ad6750000c01fb9800581f90080044080f30500028080481f74b0002e01cdc40056098798007208fb6400ac05d4bc02002813e4006612862000880771f005000800233013970812055f9300016085469500021c8020052234001c0c716400fe0800b2d09f31080040801a23014fb8807a0801795009f74801e08009059251a8801c032880001844c6d000060848df300027c802a08000e5023cd0801808010793f9240802c08044bf0006c8808ec78b34000808003e5014a1c80100810f61000b9480780816d290020dc8140a293a4028602d5a00036072b9400a408a15b500001c8036080146f00c280855c08013ed0be338806073dc28009008004fd009258801808002d734c668800e,
  0x697dc0442080062300f570809208090430031dc829a042838002208270e900087c80745cc3bc000a08012470a4808800e1e932c001c163eb400bc0815113000d84803a27aa28006680c8d4002a080142f014508801409ca100010080157d007b90800c0802bbd0371b880120800049069444801a1df3000024080954b00084880340802f7502aab0801208022bd000a14800c0805e31019c2c801e01e6a8002008015411ceef8817acdca0c00840805fd50123c4804e080136902e300855cb50f380018080c0290006d8824608000bf9136ec8014065284000c0800557089164801e080016702e99080700e0a9000084d4520001e01fdbc004601f908003c0800151043b6080120801cb50014648020080085d004a44802e22c26000060803dc10537fc806c28a7fc00b4080392504a364808a081c7ef0003c080780801ee3004bf0800e08125030000ec8046028878002c,
  0x6ec44003c071ad4001c080682d00b274809633e14800180801d4b07111880140806b05001a308096080061f7e9afc800a0807ed300027080120f911400120800517080060d0060d900d804261805a608005fb01ac348072091d580012080306702348480420800989294cc0801808052c900039080aa0804627013994801008003054a06f4803608003355f853080ba69642c0086080824f00047081780801d990ba8408038080013d06da30809c080041b1bf418803008020690e115880181a81d8001208011ef00157c812c080011b080022d0172b5037c6a749c00120802cff00861082429a9dd4000a080827b00c258802c0802c230b4f80800c080083f8406b8800421a9e0001408013c30bb118802208acd5900009c804808002e7007284807e08091c1008d18803c0afd7000860800bfb0012dc804c0800101080017502d835003608bbe0500006080440803161012c5880060801ab9022e1480545c24e4003406f9cc00904befdc01f4,
  0x800e9517d8108054080250100ae1880aa2166d4001e0813ad7000628802408000ad0a2850801c080588d00aa5880666367bc000c02589c00600801a0510c614801808002c5046b2480f208008f942f50080cc96018806a0ba1d88013a080159700603480041b735c000c080029508005d100fef5001429a8fc001842c34c00040340d400a208006655a6210801a0801b3b00c97c8046080472f01b3f08012080038f4428e480781144ec003e0800599004e208028055b90003e52d74c00700800e4b0465fc80081722c400120d2dc000180800083080008b91acf1000617069c000a08f610001e0801b7f00e2a4807a1db040001e25ec8c024c08053b900332c86e4080dbc70006d4800407929c001a3ddb58004c0800a63c2d5d0802c0c2758003006ec68001008001cf02179880185c8d28001208087bb0003fc80322000007080003d6953c1001c0800a99003d088002,
  0x800a212580e480303109d40062080116900d5f88006080166d00208c80cc01cd9c000408004cd0043ec800c3aa87400240800d8b17db1c801878f33c00360971a0005a0965f400b4080dc9f001fec801e802ea8005cd3301000c67029dc003408000bf08000e9286f2d01260823fc5000ab0800612267c002613a4680010080062f02dfd88018083776900013880140801e0101348080341222f8003c08000e501d2e080147bc2f800040d4370002c114118004687be5c003c080105100f75c80060805cbd006d08808073d128004c080008901d31081560800577974ab4803608010e70e3fb881d0d4ca980442080353304a8ec83440803f91000584802808045af02b2fc8006399f90000808054b3000340801808a6ab100007080129112ac00340790ec000208000b3016d808028157cb0000e21bd040034080a8b5009d448012088b5d90000a8800c,
  0x85e44001c20b74c00200fcd3c001e080058f05115880f0495e0800160800a1f1736c480980593cc000416230c000e2d08c8002a0807d77008c5480060f2008007697e6e4004a084629b00006880c60817ec3000a3c8094080059f02f7fc81865a5a4803180806c9700043880bc085ce190001a0804802e2700004094cf51000018806cb9865000da080121f00d0fc80d008099530016d4809c3a9fec0006080092f0070088032382bc4002a080af4f00166080340800e5d3e0628800e59b1ec00ac08000970800287163015004e080260f042528801403dd0000ae886d440048c36884001008007096ac50c8036193248001a10dac40048080172301a41c803a0d3b3000480802b3300c54080ce080bb6d000fa48072080b17f000940806624150400780800623004ce4817a082202500007084260801d1b0f6b9c806014e54c02700801d9903aaa4801c,
  0x800d550017bc802808001cd080025f00d4dd005a08004fd00e250807e0800175149e74802c083e25d0002ec806c0838c03000064800a0ec4f000480801fe10024c080ba080469d044ea4802a0800e4b01303880da08181b10000948480080166f060784807c080021d0a27148006080009501914080140e54480016080050301856480600800257080052f01329d027808202bb000104801c631bfc000e08085cd008eb880341fa70000da080007108000b506635d00588eeb9400200801ddb16996c806c0800b1b0de45481a20b484000f6209b8c004a026bc00004a758a8002608004cd00797c801c0801ebb00a29c806808090c50081f4800a08abaf700003080782e782002eebb9e9c003e226ec800300921880030a3b03801240800313315c0083720845ddb0002ac80241c3cd40012080425300333080020800cf70d447c8012084e323000088802204230c00020800125080015d0847410006038fcc00182ed9240024,
  0xc56a80042080b3cb00337c80180e79ac00dc0808a41001614804e08306fd000060807a4dc32c00d2511348006a08005155dadf480a47d29640060080f82d00175c811a0800bcb003788804e4926a400e4325fc4001e452d9800223f9b9400622d7fd000524261a4001e0800029ac76108030080116947be90806e08009fd4b1c8480280803bad0004ec801229bd400042080086900377480127c07e800623c55dc0414190e5c001008000b507c95c800c0800a3d003e7c80060806f17000b88801408086210004408004202c980006080c347000abc8020080041b06bc24801c0801a7d16d28c8018c9eea4018208006df27398081360800cfb5f3b2c81821d0b70000408007790392288054080020908005810070e10014080648500a418804602922c000808010510b5aa48034084e59b000114806645f31800e60ba255300000481d4080114700164c80d8080bef90012c48018,
  0x4969ec000c0800ddb0142bc803e0800a2101480080162034e401200800e5d16b2f480420859449000150848e08001b10800269037ae502521a0cf00016080071f29a93c803e08a5680016080288100141c80060800dbd003750804e443b5c00022260f000040802197014958800e0763b4001e0b65900028080036d08003fd010b61008c01b5380018019b88006c080353300050080340803cdd052e7880200809271003158801207b6a4001c0801ead03f3cc80360819d8f0000908062208e04025803880c002e08037f10048c08066080194900416480a2027c30008a080013725a634800c1364dc001a0800d0303bcf0808e0802b4f009f24804808038e300a3ec802008004a90065b4802e25c6c8001e080118d0f42cc81020801139040b4880de08203810005dc809008004ff02d86483ec080232f003ff480040800c612dcb1c80080addf40048ab8624008a080f637001298800408006170203108014,
  0x8003d13657c0806808162b30028908042080310903550480dc08000ef080020b04730500083c28e400c65b1e1800360800c734045b480060bd6a0001e08dd885000014803a08064c1009450800e26728c008802f13c0006067c380012080024b06a71c8042088c50003c08a147100004880200803dbb000b6880229dcc8c002c16a8ac00e208016090350b880cc08004270b69a0819a08092c500025c884a08005a7008a48800249dbc4002a174a40000a08027a70022d4800e738dd0003c080025f0085a8800a034dac004208086e9000d80800618a34400028224f0001e084cc9f000074800a0f3420000c036e880014080010f08001610170e1005808032f9035a90802602ff6c00520803ebf00ccc080200d360000281f71f0001a080003d080059503a7b50066a5913000a208082b50003c480cc100002590e15c800a0800cb503b7c080421981d4003c080013d260e148018,
  0x6d83c0002c0800b471ca60880600781a80004080480b00b820802006356000be0800a1f002274807208008db05f700806e357b3c00040354fc0056096890004c083a9b100007880327504540022b9cf7000ec08013f900462880a80800511008fc8809641c72c00f408068ef008cac83e00800293005a3480f401ce0c01c40c6c8c0030087e1400484e35a4000a08005172358c0805a080186703177c80363207600038345ad00012253abc002aa24748003608000e908001c103f11d009003953c001608000891068008018081cce7000d50804e187aac0048d304f400060801e2501132880aa01b83c00520805dd7000720801e080091d01fee4801498eb7c07680e1194002e08166af001170804e793104002601a7e80046515e8c001408000e9080033d0123f50028080571301872c80121c7700003e080064105c4f48022,
  0x6f72c005a08043bd0028f8800e08033b900a13c8028080078b1dc79c80ea08004b10973688012080f9710016bc800209d0933000010803008003550b4410808e0256ec001a080103925f5a0800a116334014008007c3011674806447bdac003c0800137018c3c802a80f0e8004e0a301400ea08004ff00892882fa080096b043adc8122080016f08002690317b1034c33e26801380800fd9002b98802a606ccc001ec75e2800080800151080025f010dd9001208005ab0cfcbc802a08005cb1180f0800408099e500646880383df6a8000c080089fb07fe0803c07da3800d02b0db8000e080280d0aea6c805a0363b8002e035a84004a082f90b000818803c0514d0015004b370014a082eb410008d481600801b310012b480420801517003558803c0800337752be084aa18a1ac01c2080014b010e1880140800bc302a8e0800c08000ad0190d8803c08002952637d0800a7ad2c400080bab7930000048016,
  0x800b03004058802408016090051408048080224f0088308124080001f56ed28803c01afd0000e09798e500001c802a08046a9008c008288080045d301670847a22dca40010080b0cb000dd4804e080005302acc080a20800a9732d87c805a08001a30091c8803201e17c0082080e135000960807a08a1b8100007480c0081a5a5000254804e080a4c50048b080462e5e1c001203be20001220dd44001808003b94463c4809c080004f080011504cbfd002a0495c0000803215000e201fdf400e008007bb06f12480780800bb9036e248046080085d01bc308042080105100132c809eb0e7b0004625fc14008a1e31b000b6026bdc00163875b800720852979000054800c083ac4f00021c8014080041900e09c83420804115003d708300080097700cbf08006084eca700004c801003b03400b0080762d015f2c804608206650004388036080071f0c4fd480120800089032d18808429286000323a3ccc0028,
  0x48108401ba4f7d48003808000f10739a88010080a86d00703880061f674c000c08dc2400080802615003764802a10480000a208085b700096480040868a19000024801e7e01980038039ad800281f68a8002c031120008e080215f061ecc8012080011b0800481035b210018080041b006cf08014080016f0430e8806c0800133bf36f0804607a81400c60800565035298814428a8500594080048b0125e8812cc95a900072080123128abbc803808c9ecf00008c801c0808d91000444806e083cd910000988048079bf8002a0802b8d00235480300801b73001aa4803c0800449032884803a0844c33000138802a08008593b6dfc804a0553d000249d4ba8003c080025900a870801208000df08000e573aa950006098d6cd000020801e039194001008406930004ec80021be200000c020b7800125450a4004c080adcb0001d4802406bebc00080806cf5003e9c804e08009850f32c88018,
  0x806b57000384801e76ad18000c080e4190059a080143846080084080080f2b7150804603aa7c006c218a9c00140800f59001c64800c08000df0707848010383484004a0805aa10016e880120805d950009d4800a019ce0008a08009ef031524806e0442f000d6080c09b003654803208034c9004ae080429aa63c007008000c508001750d0cbd014cc754dc04fe080452b0183c880d26afdbc002435bfb4001e080035fad7b00805e0800e2100152480060817b4f0024a8800c036060003263973c00ac6ba4ec006c028adc005a080621d000e888044181e70000608ceeb700005c803c080574700811480820802cad02e0f880187949e800aa092f240052081ec4f001860805418cac8004a11c92c002230672000840821c470009a8804e08029a1005bd48020d0b0440004080ded70008dc801e0b6bc8003608c3719000054857808001f30084748288,
  0x33cb8400540c11d4000a65d5400068080085f01cfd0800c080017b02568880042c5cb00042080dd9b0005c480180801cf90028448024080039717fba4800607b138004e060dd40060082385d000084804208000350a930881f4080016f14ff0084800800623080062f006201001c2e0d88001e0800209018204802a0811923000138800c08000fb09dfe0805a08014a10e1dec804e0800611049410800603153c000613b0d8008c08005a7018320804c71de28004e7e1884003c0456e400b608045530077d880721d410c01360206b8001a08002a508004bd006d9d004e0800cf7001258802408010730050e0800608008212e1224801e020558010208045af00a5f48484080043f0034d482d8080c313000524800ac23c58000601a37c009049e624000602055000544d665800080881080016080279b0ae8048026082fc090000a08022032c4c0012b54a480102,
  0x80170f013588803a08009a9c6faa4803c0801727008064804a0a03cff0000088010080006d056a4880140802275001760804c0801ae31e3828805608709fd00006481722e16e8006c0801d23001260815608010c1008fac83d4041a6402ce03ef7000b004cf70010c08000675c5338801a080c56f000e6c80360801f4b0a0448801c204ae000080332b0001e0a640c00100ca44c0026028e08001c0802cb700eb50800e0f7cfc0096080e61500030880300966980030080136d165aa880542a2c8000cc08001610116f880101d1288003003bb38000c0803bff042c30809240e5fc02a61740e0025008006df0344408014080975b006fb88046080014b0261248062020f3804380235e80052c279b4000c080631d003414803c080023923aeac8002080010d09c820800a0800fd1007a4c8024080005308000b51051bd001208d2f4f000060807e02ad2c000802884c000c,
  0x800e95006f608020081e7e10000a08034080ad05001968807809ccd800ce1ef574039c080540d000a9480840801837045ddc8064124b3c009c0d032c004e046a10001a0800ad9a239a480e20800101077f8880f208064c10004e4809605d5d8004208008c30a945480ae080013303eed880460801d6900107480241da174009040988400483fb5d4002c01c844005a0439a800ea0806caf00d61c802a03a970000a0802ff9002bec80185132dc002408003590fa92c80908d96e4004208000a3080042704b481004408039dd011708808808029c3005b38830608026590007a4830e08014331b6740813c05dd680008080035b00dbe8800a080229f00ca748006026298005408003df008eb080d208008db0463448038080085d007a5c80ea080c005000ec8801622fefc00b6080640300fc10801e09992c000c080364d0008b480120cfb08001205b07c0028080157d26172c806e,
  0x80020908004ff007c81009808108b3001810801c722f58000ea05c7c020408ecb5700004c82ac08640d500004c801676a550001e12209400240800b8d0025bc802608178190023208006080094f018e9c80420803a510075d0801605397c002419fb6c0002080018d0f09888004080092f018f30804e08000bf012ce48012080003d08006c504e1b10014081cdcb0000c88064080095f306060802a027804006008202210012248024054504001408255c030c30c1b4011e08004091d7f188014081626b00082080840809ab7001898803a0810b250007bc808a61b090007e086c5e7000084802c0800edb01720c80e208000d31448e8803808004496b95b880045f0940003030ff6000a81dce50004e0802a6b0076bc805a7d4cc002d2306efc003611bdf0001e081929b0002b480460800c2f1dfd48801a33e26c004037650c003c3d0d94001a0800d2d0024b8803c24a4f00058,
  0x32543c00341474d400120801a3f00db48802410ea80001403c268005205049c002612f42800d6080077901aa3c82300c806c006608003290ac790804c08041f30396488072080018501e51c8038099124002808076c300047480121000007c9d8908066048f6c006e08004eb0279988096080002905f17cc03c05c83c0090323fa400040800751133a64815608077410004b083362065140032313340005203594c002c08021f5000724804008001994311cc80021cbac000240800d850011f8803c0803cc70299008082080179b00486c81564e56d000200a9490004208383f500017c83b408313970002d48006081a7fd0000e88022d62114000e0838795000338801656c45400440803ba500ff94802408026dd08b88c805e08002b32ae70080120806085002cc480de0805ba3001aa0802a084162300045c804408005db1ebc5480b40800bcf4af2948012065e78001c,
  0x85e3010000cc8072080006b0800101b6460100b408002770a03c88002462cf4041a0284e000100804dcf000b40803601b414005408003ad8c9514803608318010000c0802487d87800980803637058688c19c0804b85000510820a0800053059a3c80360e76f0000208000e91a7b9c8036078b6000062d8df4001c08013df1574f4800608195850002708012080483d001d348006080170f20772080200800be1015c2080ea08511ab000274824c34264402e60829aad00085880c24bfddc0006026d28000408098bf003db0806e08027b9030a04801018e094004a0879d9b000100805206273c002602a43003cc0791f8001e08008291d40348058080760f00069c802408004cf00768c80320be660001c0d4748002408003a9015120806606d4ac006c0800db70065ac80ce1a7ee0003a6c2f340116080122b010b80804e65c11c02b608013070eaca8813e0800a7f02153480d4,
  0x19ac00046031a7c01a4261e04025202545802c4080384b050dc0801208000b3329b5c806e08458e1000040801e1ac90c002e193f08002401ad600002b0efcc001e08003e50b68608034080313906fc78806206c38c000609cb6800780806a6700036880461676c4000e141610001657cb34003008005c91616ac80b00683fc000c08bf84300001480f408152f300026480aa080025f0ee33081f25a23e40016464d00058a0806c730007b4803a1ad0d800120801f670035f480020801ab90095b080285aff0000202ea0c0000c0801a8702b708809402b68000200826eaf00034080b22b722c005c0801cf3004ff480460800269339468800e06e6bc00340815edb0003fc8030106914002c7a65b4000601f5100022a59594001e0827fa90003908006462eac007e08000b5278a78805408079250053a0801e,
  0x2f9d8c01c2083064d0000e8801008001afb374c880360800577002f6480240805723000654800803c8140034080399b001c5c803e0800115016fa0806a08027c10061ec8002296c38001e0878f3d00008c80a8080ce930001dc8004052734002a081d200018080003d045cf0800201fa2c004008191e10000cc80c6a3cf200230032440006a08b7ac068044de74001c0802405001af4801e08088510088688012080167502c64c803c08040b7006fe48050088d7eb0000a4800408002590082ec80020565f0001e0800db700f70c801008011c302871c808a08005030759c0801408005fb06dbf8800a08006852240f4806e082df97000278801608044db002094806207f2e80046080031d01f53c802c0818ae1000754800a0248400024063cd8007a0809e51000c94808a1ec41000ba0800f590abd3c801059ce8c005a2a9018005409bd00005a08286c100072c802c0820555000d1c805a,
  0x800dbd003748801c082589d00009080a8bcafc0002c0326c8000408009710044a08018080151f1569f08020127b1000360800d037fc7fc80660f4358004641166c002c3c69d401bc08012df00ea1484320800025089b1880fa4bc57c003e0317c803120800f2501ac8480d253354000280805afb017250800208017630045bc806a0247c8003621b61c0006080293f08baa0800c7936c8001e0e397c000c0800af17e897c80029b95300010088396b0000f080180932a0003c0aedc8003608002a500ba6c800c33642c001430118c005422d80c000408002230ac6a4801e14a7b0001e081f86700063c800c0c13a400023a99a8003408008ef2c69d08018089d6000ae0802f5100609c80381960ac001608001e708006f100dea90012080450500183c80200800fd303212c800a0802531005af080720800989014814815802f2e40678,
  0x802cad00ce4c8024081f16f0000fc807e1000007c421e0802c082b8490000688004080179b00204080380806fbf00f3508084081f625000398803a0806f3d00a314807e08030a30a3338828a083cda50004f484c008030850007bc806c08001fd10bb04802a04d508000c04188000628e3a3c0046080047f023730800e0eba840022080188f08e6b080020af3840030024fec0010037c2c0026080a49b00040080461631dc005608003fd00a768822808055b700e588805e39627c0054080004f0374f4801805ea7c002466a7f40002d5554800187484080028081e0310005e8801a0803c0d006af48040080b4f7002394800ec47e280052080003b3f780c800e3cecf8004008065a50003d8819480dca001ba0baec4013408049e7009284822c0d92840168089557b000084804808026c9020c4c806e08045550016d080160803b030003cc80240809fc100033c800259e7c80018,
  0x25bf400164533a800300800805002868806c08001c105ded0801e0803941002a6c805408000c7080042d04656d001e0800bfb0152d0813e08002654307f4804208004c11197f082de3ee9fc0094d2765c00180800d8d0079d48242082f5970000f88048080ad8100014880e2080164f1403ac803c0806079000a14808c080335f011954803a0800cf7006600813808035b70384f08026082bb710000bc8024082ea400123cffb80028d72a8800266dd92c00280800c73026bec826408006bb01f4ac801a5b81d00118033fc000020a1d4c0096086760f000050825c50c74802f651112c01001000061460ac48002040628001c4f0c5000380800ae7026cc08040080005308006c505c6410014081aa710000e8807c080006b0800761021d214074434a58008e159b0400f81ad69400060adae000b40804dd7002548800a6cb58c006208005990050e080103cc3c0002a0415140084,
  0x805999004758800608fba8300003c804408006a34ce3a48078080dccf00316c800a0bab4000480258f00018080071300558083fc618df8059c05f870004008008cb00c33080300800649017130801a021bd4000c080008308000894863f5002a0804603012d70802e05c67c000c025314004408005f3075cdc80646c11f4002c08694570001c4801008028bd00057c808608019c70086f880300e9f98002a256e2c002a3e728000240800679080069d002f09002a08002b35dca1c805a910970000a080d9d3000bc480600801db30729e4800c19dfac004e080169700be688038080db2300014880900800bb9001d088160083124100007881c202bc8c0002052a5000520a1d3c001a08000ef910d48828828bcb800423686e40240b1bc8c003c9fa4d4004e0802027001eb08016ad5aac001808025ab01286480080ef6bc005808001a5042234801408010850071fc800c,
  0x4334400a4148f7c00e4081641700071c8138080024100676480061094a8000a429b4c0092b5c120003a37aacc005608011a7005f8084f80273d00160997b30004e3b12940018080c31700159c8042080af43000780801e0815bd100021c80680810c87001d44801e08009c7001cd8801006ad8800120527940018030024001ebe168800560800e1703d574800c0801aa7011ecc801608007cf00df08806c082e417000b40800e08002f51ee5fc82c2080416500a320800c054c480008080045d3ed6b88030080215b008a688046d36e0c009c080f6df0024e4809e0813feb00060881362ff9dc00802d887c046c080327500432c8042080083f1fab50802a0801faf0d4f94800c089882b000024804e0800dfd0035e8805001d038000c19463000060b080c00062635e800642a5a900018080006508001c9041d0100920be27400600d4b340022,
  0x8001750800185035141004c080010f080016f0880990074080e377000a40809436fd3803d40800359080065300803101ec24ad4802702cca28003c081d40002e08026810087fc801e0801f6700583880140801a93005c008028080014b0525f0803c08003a108006a1004789009e0801ca3020744801c13fac4004e7f2dc800240ded2000240801ff30730c8800e08aed4007c08042910051e4803e08007eb005618801c41301000500808f23003e908018080102b0a0600808808003730a4d90802a51a20c00c80806b0501db6480b202d018000c6f2bb0002c0801df5001a98804c08082b1001fe080a202b1f402b201f0f803aa059eac00d6080023bb07cd880260846b3500014c8024828a4c00220802cef00cba080260800a7f1514a480540285f40004080531501dc94803e08005d11a91b88004060960005008004cd96ce00800a0808baf00062480680800ab50024bc80720800c95003698801c080003505dc00804e,
  0x80046300cda4815803c79c00780ae5fc00287de35c000e08019b1038d98803409f81000140820bab0001a8803a0807e6b000444801411d1340084080050319000c80246175c400360dd11000240802665002fa88082080095f004f74806c080094300de9c803c34fdc40036085f36f0000a8803e0800209a35734801c080410902a81c80141d7ecc00100802fb30781d4806608000e9080017b07b661001808009f51614f0806004b4b000021c30ac008401b0ec032a0800a6300647085082d1740006c08006cd9490f8801e290004005008182e10001f480222526180018019f6800600954adb00001880080801931003e488034937f200080080156500256080600860767000160801802aef00010208530009009405000080800b89001360801e19fa8c00045dd16400423996a80002031454003c237f4c0070a3fe54009e,
  0xc838bc001e085d78d00024080200800a1fad480080120805c6f0066dc804609ac500018030720004e080003b080006d17e92d00120367200096080067f018384801a08005f315ad00822608df6c006208040bd0016f08010033a50001408005cb047af8802208045e301b0b4808a441c9000660843b19000204801a127ed0022c0800b03003c18815e030364008201b258009e0803611081d0c81a2087e155000078802a3177cc00424360e00020080102501eaa0805a080f8b7000154803080b10c002e408690024c08036e904e73881920997ec001a08000d30a1540801c08019cf1146788038143308013e064edc000a7dab2800060fd77c0054049824002008003b351cf4c806008034a50083cc805408008cb10accc802208047dd0005b880200912f43000028809608269b1000154800c17a7ac009608031f7015038813608021af007e0c802608001f709a100814e,
  0x8000c5080021d0121a50018025a04002408006d302ffac80ba080419302221880660800a3d714aa4802a08001c100a4b8800e083649900013481aa080c3e900371881f208193df00086c801c0bbf4400024ff258000a03bd9c005a0f1260001a082036300028c80400800d2d0025a481a6595ca000f608001f306889481e41598940060157df4002a08002a100bf58801e08003a9055f2c81022081b8003224f694003608010e7004918800402598000500f8ce00010080002f08003fd0858c100720cb5a400420eddf8000e042d6400460807a93019a7080fc08007450d8f18813a080152b0076b481021159c000162dc72c003015be5c003008016bd015414805008030a900107c806622725801b00800805002f78815408000df0163e080441e5b480024745b100010088e0f1000030802c90df18012c39f14000c00804fff0044c081921864f40010,
  0x123a14028a0800f0b1489d880f008008dd003c8880e408000b505ce60803a08007d32d5ba48002146de8004608004070c393c802a08001f3080026900f13900060808a5f008bec80120805111000b888036081c54f0000fc801408159950004048028020fdc0042080020b068190802a080330700120c80a408722c0022080683b0016b0800e08f7cff000034800abaf8a0001a36314c008e19f0500020026590001c08000ad09cd3880e41d1810010a0d9a3c007604db50001e08018df12ee1480de081698d000c48809c0800371024ea082760284c40170080514700089c80402a2184001a86986000340800305007008806e080b005001bbc8030109cf400be0803b2d0018008050080201d011aa080060a348c009a3f012000780816d390001508038080016f022ac08114080062b0a0898813808027350380a881180804bd9001998801408015290040d08006080c20500023c80ba14c7500046,
  0x80341901d084803c5befec000c040934008e0809085005ef880440805e73001090805e82f6bc00562edd5800220800acf0038ac806c080229f02dc84809808036070009f48006080036d004f108016080783500207c80060802ec105ef68803eba78a4003a0800aed0054a8808408000b508000c7019e61004e75c12c000c080fb1b0004748008107254004008018670581f4804864596c004e08006d30f4d10809c080004f0331c8802c01fe2001b408c2eaf000048807a9f0c2c003a0800a67053eb0803608003fba47fb4808a02157000aa983ec4004e1002e00060080011b00ce60822c080017b009a3880ea0801f9901050c80c6080204d15eec88008045088004636cedc001237e7f8005008129dd001ad8800a08029bf000b1c80cc0800c950bc1b4800630f4b0000208001613d6d3c8084047dbc0390080e1430011a4801e0800abd08924881a86d1238002c5c1a400052,
  0x30000054742f880c60264d400226161b800241049d0017c779708003408080e7002a30842831f120007225895c00c4031d04005a080317300ffc08006081a64b00099c806e0967a800460800641002454804e08005b30037b0802a21cc6c008c080157f0012d480180805c1d00aa84807605a558005c080026908004c700a79100100800517013830803232c1ac0022080338300e4d88008080a42700032880be0218ac03080350540324208034010c0a7544001402775400348045ac00420800e4b0226f8800c08008536c1380802a03908400563c818000240801e2b06ef188112080f373000e34800208000d308001fd0140f100780b5d60006408000c12c521880e408007b5c680d080066d01ac0014080655f006674806008004430e9d048016080457f00291080260d3edc0040080088300993c81b857ee3401e00801369007334833c25a5fc009c,
  0x8012fd117a8c803608005930041408038442d50002e08010af005694800608001cf443298801e3318b40014080ff2f0008fc800a929eb00134080116f0015e8823a85ad3400d60684a8002a080044f3154ec80420800241791a30805a11a594004e0b2ec00174134ef800186c3678001893e5c8003e9cf89c0054081095d000f448078127bbc0010080033d9dc344815c080279d00309c80020800907133af8808204aa9c004e0803a13031368803e080032934bc6481560803bff028ac080240223d8001002194800ba08010690012fc80500800e4b325bf4808408052bb000c14813808068c5000e3c8136080123700fc608080080009501ec20802a15d49c0058081fe470000e48002080618016e04c1e4000a08003770129a8805408001251305c08006080fd67001914809608025e10055c880140800c11069fa080640816a77000e88806608331e500027c8078080102b3e7dec80da,
  0x84521b00008c801208057b500d8988048985cd8002a0805623000374804c03c14400682e29c4000a0800bb7001ed8804809b88f1000018804408006cd05fec0800a9d5c6c001410e664000c080097701012480120833b690004788034080006508001330244210116080045d0045f48060080adc01f842f88401ae08011d10090a880120645b4004e081400900013880380a3b58003a4ac0ac003c0800f17105444849e031ad0000e08014d512f08c806a8e32600018080013d0fb790800c082136b000078804e08030a3009384806e03b86000420411440006080085900f050800c0581c8001698d90c000e0806f4d00cbf08022190eb4003e157df00450080c0130079308240080074f004450830a0802f4b08f70c8024080187d0f9924800e0802c0f003d48809c08d2e00022080a7c90002648008a93a6c002a27c178000c0801e9507bfe0808808000c1054e708012,
  0x80254f001a9480802979ec008a080016136b00080ca2f45c40146021760002e080040f00c534801ea8ae78000e32050400be080d973000210803e87dafc01bc089754100002c8108050bfc002ed2bbb000140802c9f0169488054080039777e8808126081131d00019c8120a3cdd40030080074501636c802a08001011304c0802808008e143d910804e08008dd002064800c0800e3b22c2fc8072040578004a0b00b402f8051da4003c0943ecd00000c80662fe950001808d187f0000608050023bc000a6080058108006cd005515002c04664c004008003b98d8bd48038023ccc004601d0a0005408002579498d8803c080009701cf8080423e864401020802c2303f798827e08000df080095f0103c5003c0980a5d00001480483861640012084ab33000190802a189b2c003a0804cfd000bb8802c0800071052390842a084de970000b480f0142ecc00300809af7000e348020,
  0x800025c70a50806007b850000408024cd014598804a08025cd0062b4802408004930072f4800a08004b1006f788056080c2ff0075ac816c080066500243c801a227b600004063ca8001a0bafe1f000004803a0800277008f10802a02c1cc0012072d6800960800eb917f454803006345c000e08080db001670801c08024a101000880740802239034f90803c524c78002e083fac00324df1f80004c1ba5000b02ce6d000184099a002aa0800ce306930c800e06acd00478209280007e08043ed0333b48024212ba40062081c6df00021880220802f57068544800608000250800053186a6900a41b1120000a0d2f540020080f8650017bc8006080014bd5a480803c0812fe9003908804001e3180030080210d0057788014058a00001e019a8400524f836000380802983075170807808006a30035c0809a09eec1500000c80080805b190004e480060413b0002e,
  0x43dda0003604598c0018085b8d1000224801c08000e5089544801208010af26a8e880b61ee11400520823ac500118880ba366d4400200afa8c002a0807735005cf0800c03cba800220bdce4002096bc0c00280800209008124806eb9d0e8000a084653500003c802008b546b00004c80660801c551285d8802208678350001ec81220804eb500b2a0817450dd18047e080a58b006b1c81fe08018e5006cc080ae03e1b4000804cae4001008007db011874804a39836000240800bfb2cac28807cb2b2a00008080299b007990809041a310000a0807a1b001434803208003c70055b8804608036cd00108c800e080038b0d03f08036081977500041c80486b229400b2080bcff000bd0803801a24000280833fad0005d080380f53000010497820002c080963b00059880180802291010c888232ccca2c01e0080dca9002f1c81a637031800a80800b1140e81882c4,
  0x6d0d88000e081d5270012ec8004080025f005fac806c64ee34002c080edc007c080037307104c800eb4af90001c02ef680030069858004a03812c0024080149f308ddc81b00813db3000154812001ae6c0306b92ff003842744c800342fa660003c1a3a780006080050b501f54807a080013303c7b880305307c8003a0800b6501a10c800273ded0000a06aa7c00688c63cc00180801e0101d66c807c080026b07c2e4800813c16c003407e354004e01ea50004e080ff8b000264800c08000c110edd48078080048b00b004802a09ab95100001880bc0803b110053c08004080085d0040088014057b30001e08005290ea11c80180f5bc400b8080012500e58c8060080504701310481801ab074033c0726b4012608001510317d0842808317fb000160800683fdbc00120bf530001c08004c7326fb8800c080311902cfa08020,
  0x80444502b25c801008007e104e4bc80aa08010691fca9880189babf800181f3748000c080009506de20801c034398005ccac3d0016c0608b800e60d13d40096087db7b0000e081320efac40190100000d71a6248036080047f005c70805408015c50228488036086304006e08001a5030c80803a08008270833c4801808009f500479480323e1a78003c080353b000d0080120adb54002813992c00661407c0007408562a30001b8805808006113618a8800608001bb080023b051c6d004a36a56800180811731000f0880480803299001708806c058c90006408061b5007608806e023d0400060455c0057008002e79686608270080064101468080580802fb309f03080fc663df80038ac6d18003a0800059080057706672d401e03d2780002969074000a0800e4b01a22080360766d400740803ad501697c804608000c72ac240800e080045d00403480287b6c9c001e,
  0x8035bf00056480300800443069bdc801a03dd20000a9d84140018b6c1240024080e3c5000abc8042080629f0068108030a348b0002008db485000050801c08002cf0a3fc8801808ef38002a089f5c50000cc806893233c009608e40ef000038808202739c000e080ca80136093084002a08006d9002b3881a008024cb000668813e0933ec000c080003d2642ec802a089171d0000d0809c08005cf063f6880160801b4f03008480f20d7d380198080010d00d2c880043e16f0001208000e3052554801208006b90326b8805408012b50053408062024664007820753c00fa1ba90802ae080009d07d4a480b82eaf34002a69c618003206bc44000614dea8007c081e17b0005d0804408001f7014bd88046089ffe900005480840802db30b2a94803c0800eb10072e480504d11840012080c6eb000458809c100004f3b5c0080e8080018d04245083720803d3700582c8020,
  0x8039a10085e080c008008f90a12208120080aa95000ae08002932ca4001208001010822c8802a5a3304001608004430385988030080059386c0b88002081282d00145c804803c73400a62ec9f8000202ce7c00429ff490004808003cb0a0be08022096c74700002480c2056d5801360818ac02f0080028702fbfc80b410000176f9244803608021f5040fa8815029f068010606e19c0024080636d0002f4802c48c1fc003c028dec00a80800c770d483c804e0860409000038804c0629100014c4095800240801c2d024e00808201d934002608006cd0424d0802413403800300313e8004c080007108000bf03a1d100b40803ee100271880060a8155700000c802402718c00188d0fe400ae25d38800ec080431f02741081c0080a35500207086c20837f210002b4804208169df0006588066080b28b00017c801c4f005c00020b66c0001808024f5011290802e,
  0x2394b8005a2bd5dc00cc08420650000448084080a6bb00a504805e081db25000b588002080019125da1480480854a4b000224802a0801e0717c9f08040aa43f0006808010a300c7c0802808004cd005fd08020091481100001080286eaea000540e1fa8005c080107b00370080cc01aee80726080026505070480c408023bf000b7c815c0800dab36218480544864140008080028312d3c480546ef9e4000418a9bc00023ecc900022080045d065de480240968ac004e08004c707e67880060800529006d1480060819ec50000f0802a0801a8700b93480062f013000060800c078da794802608004810040b88058229bd80018080cc23000948809201d114008a0800de70156e0800c080082100bd38803408000df028c20803201e184004e065860034c2cd4c8036229f75c005e080c4010002b8804208020a101ffa48008021e9c0052080002909a650818606c0fc0012,
  0x1171dc022e0803c430007008060047740001007062000200a8320001c29aa68004808011a100190882420807c310001f48492029590003a0800509049d4c8006080bb4b0005d080540800eb1005868801a5c0dac00547338c4001009d455f00000c8006152ac0004e0800a494b7fa4800c083869b000474801801995c004249144800440800e4b0caf90803611a01400283a2d14000601d568000c080076d010d10803c0800043036948802c1834a0000a080663b000c3c8008080703900023c806608002231087108090080867500a93080220804c070170dc80f00807e9b000b94832a08092cb0007c8842c08011d10120c080f00800ed14dd9608078056c7000020801fa5005fa4800c080f535000d948024084c52900010480302f1f74001808225d900046480060800709003670803c01ed28000c0803b9b001ea0804608014450d45bc800e080220900693880040950d390000308014,
  0xd688980024080a3af000320803408000130e500880080803d3701169880781763a8008442a330006a0814d7900015c8054081c495000174803898845400460b1ac800480808ebd000258804a03fcf4001217b810001c4f8eb8001e2844fc003c447dd4005a080f751002a30803040aeb0001e0800aed0486b480060805df1003f78807208d12c000c09cdec003e08006850049d082b80197c0020a0222a4028209e308000a025d1c0006080b9a70057d8802ad43c1c003008003b9093cb48020080005308f1c4802208001750a6e3080780800f25055ce081ee0818199001744803408000590a8e1c801e080008b1fe5a08036045dec007208005033d8b1080245d8ef800388c1dd800160810811000b4c800215f3b8007c080028102bf50802c08001c9080033d0089d900063338240070080006d08006490240cd004e116df00068083c1210000808012,
  0x801f4915aa5c8084081cd4100062c801208000c59bf300807c08001fd05f86880660800137020b8c80060801c4f0b35b0800e05ef7c000a15ed00001a083cd270000dc800a4cf7e8008c08016130087a082b20a210c001608008ad0174f08024029fe800600800cfb0046f88018080057736c0d8800c08118c70003c0804e01c1f40054096912300000c800608197bf0006f0800c080069d106a5880120804b1f03aac4805602da4800c43ca50000121da3fc002a0a6f68005408013ed003ba0806c045348014a1f868400f6080023b060a088156082af950000b4800e0bb5400004080061f006468803808157e50006c8805408012c1036be08006949c84005a08046450273e080100802f4b004ec080b408021a10241f88036381fcc000e081c9e70002f0802e080bd6b0011648030c1b6240008080154100422c800a080025f04ab5080e60800295080038f0080fd00f0080030100ccec8336080295d03c32884f8,
  0x414700006087bcc00e808002650168fc80380800b2905d934800658fc1800284c6e78001e3b484c000808030bf000544801c092f7c000e0801b37001a48801c0731d00024080762100424880364fd43c000291ac480058091308002a080020b03935480da080006504d840851c08015f700c6e8821606373400c40802287001374805a202ce0000e646fac002e03eb9800480802ed3001968800c08002f9039900801e419f7c001e0874a4900010880182d6bb8002c04e40000240827afd000158809c0d3880003a2b5c9c00201cdac40082468bb800807e13d800ee0800269035e44801e080003d1cbc90802a0803127000a2c807ac8c40800a82984c800580e36e8005a336e7c0018044cf40140080008904678c83060e3fc802be09653c00180822ced00011c804046b0240050,
  0x800b6f01524c8018022cec002a0805fcf00d5c081380837f0035cc315e800060810a8f0003dc8064081085f0000fc81b8780074008850ea7c015227cb2001201d92a00012dab454001008012b909309c806e063640001c082bf1f0003788024021b4000062f16e40120080035f0131f48062080189b0061d080169bd99c002413472400a2237fa8007a08164ad00049480a60791e8001a0810fb5003814802e0838d9d00052880a406a3a00012080ab89005ddc80f001cef401846ff0cc005008005ab0068ec800a04506001d60821ac7000c94821008259cd000dc48010080064d008bbc802c08059f30046fc80340825c630000b481263634f801b208211c70000f4809a3652b0001208195bb0004ec802c36c134000a08000951c1700805a03003c0006b958c0009e0809793000e8c815402c25c000c083e47900003c804a,
  0x180003d076458801e08007f701395c804a36bc680072080103d001fb48042add6b0000a06b3340090080163d0275dc8038875a3400ba08053870010b8839a249e1c01a608004b10139d88004080080f00bdf080e049465000763b417400200800a850550e480960867adb00005880baa20d54000a080064904d8b0800c0800de51b56e8801e080a5cb0005dc80b60598f0001c080cc59001f6880180801a4d0033a8801a081d8010004c48016080c917006168801a084fa2d00005c803408005cb014e748072085c0801b8bc223802100800445021338803a03c6cc006c0801e170065648098080d0e700229c8028080d1ff0021fc808c1b87bc027a080422f00594081be02b0fc000408000a3080024b019b6d00080810c4b0004f4800a08001af02d9a8802a01f3a400740491240022080c6a900013880e008146cf0005d8800407041000380801aab020a2080600503e00030080bb6d000440817e,
  0xb0ca90003e085d59b000064803a08009e3006660802a54d1ac0030080539f004b848038080006549750480061ff4f0001e080010f6947a4801c080138701317c801a0802f4500681880122d3f8c00e20406e00048c08730003e0bfd94013845f2bc028e080c0d300218880040835ab5000240800821d810001c08006fb00cf4880181436e8005026b8c800fc01e1d0029a0800cb3008d04813e080044368f30080840802a8b065518801c08040bd012e40801a3e1acc003a03dae80066d46c4c00123caea8013208004810af494803e3a5bd800461dbcbc006208071510033c8800408027c101bf908048371e200036080046900e4b48006080277303b5c880360ba174002a75820800140801471026c00816c080c48700046880542b6c800072080116f00384c8080d08dc4005e080063d03d6208086019b4c000a08000c1994140800c,
  0x803307005398805218000112dd404802a0803f3d0026d080f608000a301acac8032156da0001e081dbf30001f48016087ad250000a880060801a6b007f5c8104080078d00760480340800517039b34802c0e1b240028c78e940006083468b0004388044d8254000368c603c001ec1db28001c08033eb002760809601eec40078080035f0079a4805cd50a5401602497a400a408167ef00037c837c08017d505ebb480122aa1280038469ef802e008005d5004038807a08b2e0100001c802e080088300277880540800c61289bc080020801b4700164c80d00800b5700138c802618c13000c60801345000e0c8040a0adb400080820bcd000424801e01ec080028057198000c299a3000c06ac950004e1161fc007a0801529018e8080f6080217d00dd5480222289f003c808017e100814080280802303098310810e080136d00977481740800aed6ef964809c0883ec0012,
  0x6ffbb4002e080009508001193de871003634a8bc0036080008302d5e880020997c45000014805a08031f7000fa080340800cf100703880260800ffb001054806c08011ef002eac802e083e46b000108800e041114002ecb2680000618e7b400a2080ada500015085de0c54a9b000004819825e6f40016032e680038080a39f001fb8803408a0e430000c080328cc30c00960801ad50af1508030081c4a10010908034081eb6b00019880080812a0f003fe880be39759c000808024cd001114802e0801b3b003e108012169cec008a0800053046398801e08005db0086c4803c080094d00a80c8020081181f000284803028760c00a208001d37f60a080120640dc000a1000503007ff880360881a27000024802409e55c002a0800b1b0091e08006080283d011c04804808151630001a480980801ae3001d8c80ca022f800018080a5e900387087040801eef07d04880280800c830116888114430cb0000247ef240012,
  0xb677f4009408456650002c481080a1ba4003e08006071cfaf0815008ad92f000050801c08004e115f138801802f568000c081ad05001c50803c0800209019788800e03637400dc08005c92a225c802a080003b080011b0476d100aa080b2bd0010cc80c60803c11000a10822808b420006608f8d6500004c82a60800f2904800880d00d2dc800180800dbd01750880201580680004080a29100ca508032080314500057480167f5c6000661d625c0014080041b009d0c80242a7624002e080085f051168801e0806f8f00ea848090080e76b0057cc8018080075500612c802a0800815011a7880a8423eb8002a080c040018797d3c00246e84f4005a09c288003220026c006a080096b0027608044080074b046a38843edbf5d4010802c35c019c080ceb700056480626a6db000f40800241006e5880120876e6d00003c80180802a5f02b83c801e04b5580014080098535e5b080d2,
  0x800eef4ed1f8801608006470a098c801408126670012f4802424b36c001e0801145011cf0801e13d02400ae0801f9709b188802407caf000840800a7b03a7c88048032978007608001b7080022300a2e500ea08000530800095b747e90030080f107000c4882100335b80050085fe91000028801e026624010811a91c00cc080824300405480ae082ff6b000298808260701400489e3cc40038080035501e3d480160689b80044069be0001c020dd8004a08003cb00625482ce080028300e0888036081abcd001134804410000b52c5f948042930ac000a2080fbb1000154807008272f30001d4804809937210000248038080035f0124e4804e072680002203969c012e060da000c420000077dc9b8c2de03a9fc00040e82e4000646b3a800ce093170b0000148066080463902c1208082080bd61002d0c804405b70c008a08052bb009f8082a408017631741f8800601f6bc0014,
  0x8002a10800599011a81012c01f47801c60800e5d02049c801a213ba8002a0527cc002a61acc00064080032b014b988030071f28001405cc30001c040d58012094042800680800b2902f4088082080028d120594c5ba02bc9000362f638c004c085e87f00006c800c02a33c000c4ede54002608056890009108036082743100025c802e0393780012080097700adf480021115c000ac01f008000228c844009a0803a31053550809c48151800ae08015bb00108c802a0a1748021008000ef0479b8801a08033d300311c800408c10d30000248032080057704b09880248215c00018080acf90087b0801624b36400a40a1f140006081dda10007d080660801e2f00266c8064a8fe0400a83a893c002a1b5cb800320ebe94005a09a0c0000a080201100a65c8026083333500032080be080011b7e37a48210080f4df000ad4803e,
  0x8009a90ffde88012d4ad8400240b072c001c4cb114005c08017e111002c801235e10800240803e810621e080100800097a284c0800e0818b150005e4801608027b30109c8800e0800fe901738c802e077100002c39fb1800227c94640074019eac006401bb7c001a2c6780007208025730015dc8064080de41000804800e1519d8004098641800560800c5f08fccc841a08070ff00074881680800823085ee883a266a0cc000a1e9a500002042fa4003411e3d4000c1e306c003009ba9c006c080004928c1ac8012056cd00090244530000c04429800260821617000c5c8012080271900a2088022996ec4003204ed0000100fdf20005a08009ad0186b4801e0800f47003b1080140b87680016036c6c0066080258d00063080240800371008e08803008016e10614588014080247901de00808e444d140032,
  0x431dfc001ecdb948005a08018c7002f048024083de4006e640450007230575c003408005f301944c80482d9c84011605214800be0f60cc000808650ff00019c80520252d800440803d0d00fc70800c0801949020d2880220328a400681975ac001008184670002ac802c5c8c0c0090922a8c006a08012fd003d38803c01b18001a608181430009748210080048101ec1483f6026ed800280811771000798801a0808df70052f480100800f17061f2c80960800c61033f78806001df880072080156500174c8018080010f01e51c80200801b23000c94801c080000d0800137a7e0d500180853c21000234807e08026ef0449a08018204f300032080a40f00104c80060800c1109d840803608014a1002bc480840302740018026cfc007007362c0014080005908000ad7f8f650562080033b02d8d083f6080041bada1a48008081e22900079480220801ebb00b250800808001a308be80806c,
  0x8026c30040b880540800a1f02f870800a2eac04001a7ebab80046080470f016a7c800608003b3011c108030493bf000a208005fb84c3e48054080708701a7e4801a64da7000e432946800ca3ecde400840800d0f01095c808008000ad04c70c82620d57c80002080acbd00065c824c083401b0000648040080494501aa9c8012166998004809d7a430000188032080097700ed5c800a044a60007408003130dc9d88148080142f0b0178806608020290d54448030080617900252c802c068dec000685eec80060965b4800d20800bfb001f6c8028467cf402e20800959002d60803e080090701717c804c086c67d00003c808c081b2f300035c81de37aec803f60820f6b0002ac802a62b428000812494800700808a850004c88014082535700112080060803a4b006b6c805804218c00500806c59000a0c806628ce680058080095f2f07a88014080ff07000860809c080052900b6488022,
  0x1596fc006e8249080048145118003a134184001a08000d31cc450806a08020b901011c801e066c60003c080009508000fb075a0900020b077400520c8700009c080010169fac8805438e260000e742b8c0070909354014402058c06cc526bb4004e0803067007ba88002130ebc002208008054e2b20800e4789f4000c080026904939c802e0803ab703b790807208061f101bccc8044081ef8b000134802a080eaf5000850808a080a153000d548030052954001c082d0cb000264800e01f2280052080363b0135e48044d2f74c002eb8d280004823feb00050080017bd070f080b408001af00f848817a08b08e100001c85700802501046244825208e2b3100001080402abd30000c557c88000c08009070036c080020801e17099194800a083a07b0001f8800e08023d50032a4804c086d0c001808000e9080014b019c1500240af644002408d7c4100003c800e,
  0x8002f5009d688012080457d01134c8002080058f0ab7d080244804b800300819a4d000fe8801e03949400462809e000a4080ff2b002338813808008cb00eac880d808008c3001a18807201d1f4000608061130002a8804608014e302f6ac808001fc64002e6b1ea000422782ec00140801069030d04804008fc457000024803008017e1005544807e080014b00f138803c08015171c2360807408003f500d768852e0801445095dbc80b82c28840018559c74005408035d5002cf480062f0f88007808001eb110778800208031b100e614802805a564001e059f88000e08241ed0000f4801008000599090fc809608000c10b05e081101a0b40003008001850a4060807c080008908002770236290012081c7cf0000fc801208000a7035160806808001510ab470801c08121c10004f880121889f40048080325d004dac802608000595381a8801c08000e9080050b0154e1002408028510008b8806c080010f080023900f0c10050081345d001120802e,
  0x800ed12ee4ec813e0446a000c2a6b26c005a5347b8000a0811ec9000594803e08019791c206880dc08006fd012ea0800e080141b002c44800443c6bc00385f1c1c00a208000c74f78d8809a080315d050fc48074080442905100480b208234cd0011b8803e080007f9d8154805208011f5003fd880145707c000420806f830004cc80a00819955001c148002080010d046118808e0801b2300269480020807cf7001678831e5d962c01a20b42580072080016100c414801a08045ef001f40803408085e100028880240800f43009090820008028bd000af08298082d81d0004e080184e58b0000c08009eb063768800e08e9ac005817bfa4009208002f905cf9880160800425003ad48044041084002408051890019e4803c2d059c00180804b070085dc808e0808d37000258808c08005cf002f30830a0800ddb05bb9c802416db7400264891e80024080158f0aaba080067577bc011e08001cf08004fd018b290270,
  0x1ce04000d808005c90426d0801203a094002e08044170076b080140804ce703b5e8801c0822111000210802a080222510f14c800608007b5736d10804e16fdc4000e2de2780024595df00052081d84b00021c8062110f38001608041ab0102fc8048b6c6f40020081be11001624805e02679000069a478400323e6ec00088151710006c29abe800420c2b4401200832e6900006c805a08a7200134169798008ab25ab40064d8666c0066080013308001d302c1f1039c02a678032408008c31160d0801a080260f000ebc8012045a18003c038b00000a08005ad23ced4801a157dd800100800d3d00f8b880060800a210292d4800e089a10001808728b1000040801e04204c007e080050902a4a8804e11c57c0148,
]

theorem S0 : RSFrame.seg 52065432000000 52065432996260 0x410400000110500114000114100000414410014410104104000000510414410114504555544514515555555510515455555555555555551455451515545555555555555555514555451555555555555554555451555554555455555555555555555555554555551555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555455555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065431991808 0x0 D0 7540 = true := by decide +kernel

theorem F : RSFrame.finOK 52065432000000 52065433000000 52065432996260 0x410400000110500114000114100000414410014410104104000000510414410114504555544514515555555510515455555555555555551455451515545555555555555555514555451555555555555554555451555554555455555555555555555555554555551555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555455555555555555555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065432 * 1000000 ≤ n → n < 52065433 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065432000000 52065431991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065432 <= b) (hhi : b < 52065433) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065432 52065433 RSData.cov b hb hlo hhi
