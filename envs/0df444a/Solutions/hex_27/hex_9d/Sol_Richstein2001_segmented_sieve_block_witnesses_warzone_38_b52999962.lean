-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_38_b52999962
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:20:27.030947+00:00
-- url     : https://prove2.me/submissions/781dd41c-62e6-4946-a622-e72856fcb5d5

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999962. Every even n in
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
  0x80035b0e5e74801e25b080008a7eac3400160800c31001d408062114acc003c0771dc00220808837000cc0801424c5d80010080005308000f10ffbb9000c032ee000020849c4008202c778007e0801b5506857481260816cdf000f30815c09949800da082ceab0008fc81062449f800d880398801740800029b71b0083aa077fbc00a20800a31068ee8803a8d8afc001a0849f790001c0800a192a2c0014080033b52fcf48024080a44d007ef4805a080037300f668800c080013d4e46d080c410d2f8000e42fa64002a092ce930000388058080321700a6f88008084c5a70000c8801c0802c69012a80805a08018c7006894804225f9080062080b82100220480480ab094006403119400320803b1100b318802e0831ff70005dc800e023990000408020ef007de8800c084633d0000f0805029cb10003413bbe8003c08000110800269103231002641d28c1636,
  0x48fe4002c080269b00b86c8012746e6000b208009233c486c803e08000970fac0080061618940100d6a964002c08016d901bb54806a74a0d80042085ee40078089814001403936400a80810c1f000a6c833a5380c800e402412001460e473401ae0bdca8000232b964001c5eba4400060801511015210803808008a5072100805a0920a400480631cc01b42178540074084773b000304802840db2c00120806d3f001bd8802a2fed7c000608029e9039cd880440b8a5000041597980050097c18001c0801d531a0e50802a2c625c00a8087629700003c802c08080650002a4808a08003a908004690063e10024027f98033466fab004700800b65020050800a0800f9500186c802c08008e9010d8c801608012fd3a432880680807bef0078b8806a27d40400f2d1d650004c50b668000208001070322e4800c,
  0x94c9e70000148022c1668000261679a400fc9bd2cc001c6e2ac400b0080006703d7548174d4cac400360805f270006d081fe08003fb08b2dc81960838f0500025880f8043e880136c69fcc003c0257ac005c0257ec001257f3f800720807105018974805803942c00260800293020078800c08000610ed080804603fcb4001e0804e1d03e32880860801223002894800408002f900543c812208003c70175a0802a08011810a6f7c80f010511c003a333798002a910974004e08d6753000018801e08011a702298c801834ae7400808a4abc00a801ff94024408092e700cd4480060800449003af880da042b74002802445c0050adb82c001e087735f00018882f831bf18006c080015b0496b0809e06c75400640800e7d0084cc805c7801cc000a080003512c000801208064db0019ec8036080336b05b110806608028d9082f2c8024,
  0x39b94000608001670470e88014080013d02be40800a083523d00048c802008002414db8a4800a336af800540800a21060cf080c297e83c00b8080059902e0ec8026080c3d10005508048089e0ad000020806c0805df100d3188054081996300196081c2080043f046574802462c03c001208213000c4993f4800b40800133080044f02cb81001a08005ab09b6548022080d4f900091880360c65f4006608000131c935080265440dc0046d55718000213980400166724f8004808000974d96e880a808002a508002dd008e39001204635c002c0c863c0036031a0000dc08004270063a8856408000430800071213d8100540800e57082278803208004d5382274805808028610005dc82940811a3d00021c800c6285b4005004cfac0034a036d4000808009076b323480240806a910009ac80ba12fa10000a798c24001a080085300caa8803a4058ac0020707d1c001e04f768005a,
  0xdc424000c03c20c000a0d4e20001408003710179d88012043b34000408171b90001bc80060800dcd001680801e080c9370001a4800e093faed000038806c08001a3009cd0802a085ce40012055928011e04f0d4002a08002ab00a1b8800c088609b0000308030a21890002c08654cb0001a88024081f6ab0005f081f26ab8740144083551500007c832208002cfaf9f8081aa041c1c002008196610008b4801202384800a005f1180138091182f000018807e6fd194001a183568001008012bf000ca8800c034950002001c190007608000e50800407020fc5004e0800617003d68806e3f77e40070080578900282c806e080220f056a70c01e251864004808008f50d8014802898f004010a08123df001220802a603a6400b406eaac003008073bd00754480160801f8500a8a880ba080003d080028d0898ed000e080601100063881ec2ce0100388080011b0643e08036,
  0x8003e5007ed8800e0800f950028fc803a0810d9b0017e8805004832800520821c310000fc81fe08002bd007d88806c8ce74000080805e7501def080ea01fae4002a0b8c5800e4080fe95002ec0800a35aec400600800493b41b548084057684043208082df00570080ba08872ab0000b4804e084844b000450803e0805b870006f4804808028df0028f4800c5cb66c0076080390100d6e0800c0801e250612a8800e08003f12774e480342caeac0068022b9400360804ec1000428803c44f530001e02cbfc006a3ea1800030080d433003d20803206caf400885a4794007e080205f043f5083f62e707c000205d340001e6d66cc003608022b704da388010080001d34ea68807a4751cc00a233f4c0001e11dbe40004080052f011754832c08e5d5f00001480340870b470000cc80aa080002b0800035112f49010c01d010001e46bc0c01020277b00002,
  0x8074dd000220801643d244026a1ff92002be081a19700155480260857f730001d8801e0808d41000ddc809008001c1080081500aedd404608003cb03a650806e08007ed04b6bc801009752400660802a9d001ba880260800c732a0b2c80344277dc00080803b53034bdc800a020010000c0423d80050080800f001568800a0c53dc006c0806c190072b480ba08048f7040f98810a0805bb1000ba480ae02cd3802c40802683000ec080b40800281027f58801e0716d4003408001eb0ac9bc80120810111001050802404ca88001408b360000a080790100678c80240800649105444801e0872409000138802408031a9005640802a080aeb90007ec80260802669026b60848c0800b230052b8802808007bb005478809c080003b17ef8080306a9b60001e11c2740066051f18000c100000ba03500804405d4a8003a080708d000ccc801808001190b44bc80423893d0005a1be1fc0056080017501ed108004,
  0x40b8cc001e0800655014290800608053ef012c648004590ab4002408022b70229d4803217ac50003a081fa390003b480660800293030ed080bc03d2580208080085f61597880840800d550021c080c60310d400e00800e1d004ec480580800c83002b5c803698b428001e04b1140080074f4400425aed6800420800be94b93dc803a3fc8a002f40802aeb00e688819acd21cc006002a674000a01fdd000060800a9900981c80020802c230006a080a808011c30039d0800a08069a30064148014c62dac016c53ecd401501ab224012203ec38017a2a5944004002670c004e084ba8b000078802652eb9c0022080036d3bc6b880501474280016bbd6c4000638c52000440636880042081f25b0001e480d60809c5f00703881940802a8300dd00814218f3fc018e0802ddf00ffe0802803ea9000120d893c0026,
  0x80077322983480a8493f94000a029d7800320a53a400d808034ff0013b480468b51080032080075100ca0c82940806193003ab482c80800d13132f54805005aadc02080832ef700012c815c05ddd400840801e01021444800e0489a0004c3f5fe8000e08076df0043c4800606a9a000164aadec00601bcfcc00240802fed00e5d480f8089e34002832e9bc003808015290456ac802442765400282a441c001418d7a400220d1dd8002c53a4a0001059640000680a74d0002e2e0704009c08004c712d40481ac0842e170001ac804e050ca801c6336654008a08003590e57e880144feee00096082cc5700010c801c080094d032424805c08cb083000044800a08034550644d080380801a7d00acc080662cc57c0252080042700d73082bc080232f0258d8802c080015108ff0080360804d5100351480124a29f00072,
  0x8004810096bc81181c2bc400fe0803029018118804c038f70001a9e2cdc001008aac650000b4801e13bd20001808008dd084150802408061c7007a58806e080b3ed0015f4801c050a9c0374081304b00049484ec0803bd70031048028139d94000202e78000a00801feb08e2c08024025008000ec14b24002208081bb0004f88050082b2650002388006059cfc003c201374001e024b38000a0800d032400b4803836c43c00729d1590009a60816c006e181540002e0a30a2f00000c800608005570bc868802a728694003001ea14004e080cd1f0005b881800509e803c6080006107280483180802c77003b4c80780801d69002814808c08fb0dd00001480340801183019344800c0f7c8c00081519e4004e08004a30c0058803008067310067b8802e200304002c08019db001ce4802207e3c000140804fcf030c68802a706dfc003c,
  0x2d0dd401c208004fd00ac088036080021d017f4c8038081c2c000c0acce400960800ae704040880460e007c0122080176300866880164184c40050080016f0c986c80545ef3b402a020ba0c00a20af94001ec057c58008208ec2c002c0802911006ac4800402945400020869283000100801804de700006081aa670003bc802803165c001e0801c3d0281e8804e0800bf5003d5c801a02d26800521be694001e6adda80014a3e760009431bfa8010a080fb47003ba4805a02be7000c45213b8001801cd58007208002cf00c30c803c04d1e4007802a054053c0803d9704f2c4801608290bf000078802a1e7f5c003e09a388003042fa78000a0580440030cc0aec002a1dcdf001400801ee3007130808208015830059ac801a111928005e08085d50021cc80440800cb300fadc8030,
  0x2b49ac002a719c28000e54b674005208004250048a8801804b2e8001a080050903d414801208002e70800373023201008e01ffa4005c024f1c001c08006cd28a6f480780800233162b6480080318dc0018a92bd4001c537ce4005a057738000c0800089053040804408160f1001dd880040800445003e10804aae5ecc0006428f90002208004eb140634808c0855bcb00004c801e03aaf80004080440901203082be080031d01329c83d4174aac02440adea4013e08313c90005e88066054804003603beb00060045a50000e08fc1c300001c8034080346902c9348008080023b14ea54802a0803341004358801e06e21c00360800af1004cc08018812570002a02213c000a054ee80012133c2c0020185bdc003608007b5c6a38880120e8cac0042041210001608966cd0000b4805008029e300161c808a0800de719e4d08052,
  0x6a00f00028080063d0de600807408001eb2d2ed8808221aa4c005c11dab4000406b8bc001835a474009801c8f400c60802dc5021ed880100c61080030b230380012080080500d0d4801801f83c0030024024007e0800071020ad8801489f330000a08001af07eb7c804a08006a10539c8804c080050308da50806609b24400720800161126ae0827e08059ff00401c841201da0000aa080d03d00613480280317dc00121a8bd800060801115002acc801a53f6c8002e0847ef70001a4802c38454400180bf44c00400800e350309b4803e0acd0b50000088028080003b08001af04f6090242b943f4002a08007bb183610801008023530573f0806e10570c000c080044300dcac807606ddd0005a0703140030083ec45000084801a027f68001217552c0048080c43700020c814a0201a0000a0800527005a24853c047b54001c,
  0x800f4d463cc8800c0d038000c03f090000240d7f28003c18114000503291a000480800907159d30802e08070bb00c6cc800c15b1fc0002080980b00123880dc08012df021c6081320800c5f88974c80744296c4001032f424004408045e30064e480600428cc00420bee880084084c4210003a0827c74fee8042421d320002408000f142b2f8805604557400541b8314002e029ec80084022da0000216c78c0006024d100004886578001e63bdcc00b00824ba700035c801c09f7ec00cc08001a301620c800c0a5d2c0044080064911452480a008000fb19884c809e04f9c0000408be53b000018804e080a2c500026480b608006b900a43080ea04ec1c0060020804042ab381e8005408001cf3d1520804a0804e91000afc80a2080308500b3d8805801a1780038081500d000478803c080055d056b708030,
  0x801d2300ae60800e080814300025c801e0804f910258e8800a0cd2540030049efc00ce08001a307bfb88118069d3800e6080163d001c9c828e0881f350000e082fe9c189c007ab2025000041108f8000608006fd05283c80aa03c57800780800827006c988004080013704b7b0801222d1cc0024080004904281c801a84b17000780801543024800801cc917e8000c648ab0005008105bb001030804606053400a4080220900f91c810008019b11344b4816e0800a3d02efe080200ede6000303a0ac000220804ce7000b3480180800e3b036d1480180804561019e54803e02b720009a0a94f40072080244d04afb8809c2ae730003e08018fd000974810cae6d8c0098b7af34006697f3c0001e09b18c00a808001a508002dd00a245007608004090e4438831a42feec000c080158f01fe94807e080d8a100050080e8035c1002000806467004690804c,
  0xa5e3b001c21228f40088089cf4100008480da0522c800a008001b7168f1881e0027e58001a080013908002390a48fd0042080005308000610b35d10040080041b080044f0038d10092153b24026204cb1800d8080004f8ee1f881680804bb500043880080811d250010d8800608122710001ac80583fd6d400e4080b4350001a48134080023302c044803608015b5001820802a05d61c0024080094d545ac4802808000bf022efc800e1e6ff802389073c800c808003f50491c880601301a8005e13b2ac000808005290957a4801608016af05556080080801d4b0013108076027f0c001e080010f857ce8801808006fb00625885580805713000bb880140a4ba0001e08031ff04e19c805e41e33800180800191a8d0988024080ae8f000bd0809206276400121b662801000801ee3030708801408003fd0d1bc0800608009f722fe34802ab8f5e0006008037070336a0803c54b4e8008e03a05c0096,
  0x63c9b401163fe3b000ac08008bddb2b088284080428300281083b2255b3401a6080433900b20080880820221000090802c080006b0a5788800c309680003a08b884d000054803808036cd000d3c801008107cb0005f4807206049800060d5ef4000e10a57000060803b45010264801c8a74dc003c0800a57001bfc802408026ef0239f4806ea9b1d0000c080051700309880d2080078b229dcc8016080009509466880380800e7503729880060777d4001c40ea7400f008003a1005484851c03843c026a080013700f4f88020021cc8002a083136900019480420802291000c70802e08168ad00042c800611dca800182d3d080030067c080014080015d0250f080c00800821014ed0802e0801ead14bd4c8032072010007803d22000480804b850019d0801c08001f30093a8800e0805a13006d7c80180802c0f0013f48006789580007c08000df080011902e789000270c934008a,
  0xda20800d435abb00172723b3400989a61ec000c087c86d000044803a08007e1019bf080b609449bf000034804c080280d020094801e046410003208006bb012fac8022566c58020608001f3007d6c8012028bb80016080031303d08c80380829767000a4c807e080090500ef2080f6173d4c02e63b5428010a080430700b0ec801008986b700002480620802dc700a3d08070080481d00045080a46d30d80024502640005e0800a8b993a14800c0801db7046974804e0800fd1041fd080fc224b38018e0c09140174096081100001480280800e5d014b2c803011e9bc004a0811cdb0008f080120802903001d248022980b38006c052650001e0d8f3c003013716c0090080023908005cb008725002613d438005a0811aaf00069480a6083016100013880680800b6511c738800c080044fd8d360801e080518f001ccc80ee054cd8003c897f900062080151f000f148028,
  0x800ad900f4e0802008001fdc900e0800c080023300aa688034c4b2a0004208055670005dc803e080065314362084a8c1ffb000eca9242800f008092470007a880d0088263d0000d8800e419fa400601d4274000a99bb6800420805f4702102480423be5c0005c33c42802a00bbb080030080a4d10060f88006054df4003609037000280800b89370da08030080042d016440802a08006c51833248044080c137002bfc809408037490037bc80240800d7914bb2480181f34c400de0802479103d5882ac5867d0000e08044ab0030ec80de0815c65000208805a084371700006480de08009f500be8881543aa04000380800a3908dcd0801008520cf000030805abe14fc007808087a900147c8012080f8f9000b588008084b48009608012b9005924809001b034004608004ff2556008018080195b014c108176080d23b0015d48030082af2500017c80de08002811863c88096839bdc00e2,
  0x86336d00003c80301c787400e00805003000d248076026ac00012080455300791480986cb8e40046085e5ef0001e080860800d21169454823801c284012255f4200084080230b01ef58802827d42800ba080019102e20c80500800b6501ba6c82dc54c74c001603a71000ba0276b400080801e7100cafc8018080043f028ccc80240832f3b0007c48070ad7a140054083786700063c8018080371b000414800e0801a2304c000802e0c79a4003e0800a6100318880ea080059311267c83fa080059500732080b01eec00007008000970385e0800c08004c18c07d8800c080066501041080b0bf6d50005808170630012608002080321d07736c801c029514002a033bd0003201c3cc00120615b800ea0806d31001594806c08002e743eb6c80d2023258001c08011ab3837c0801a04a084011e080305905505080a408106eb0002488094080020b031b60805008002691914408010,
  0x628df0001c0800f47013b1880a2080391d0021b481ac38a51401c85d48d4000a08f70570000488020019e8800122d00a4004c0270cc00120800035080004fa9f3690020080393d0021288022080121d0238bc802c0801db301b51480d002f5bc006c08045bb00ac74801808021f501083c8024080009525ec5480240800493045b0480142bd6b400100dcbcc006808087c5000a1c8022059d1800a2080001f072e3480c61e47e80074080adff0003d081f0031fb0005c0805c750024c880a00808dd900643880ba0805b1f016ca4801a08002a508f050805e03315c00b40803533019f7480baa9b198002c08019a30063208108090f70039a028a04001e20592000a808024f70a0ef0803809347b30000208010126f0000060eabdc000208001a3009c50801208003b3008d2c803c1760240078120fd40012082655b000ec08052080135701449c802a0806ff5001a58813e,
  0x951f9700001c847a01c6d8010208008dd40f684801008005bf00f1bc80066289c8005c07fcc0000c0800c950034d8800a08001fd49a07c801801b4ec0020080193300e984800c0bbbf40070080157d01dab4801e08000653e613080801151b0002808009eb03ae60800608aa7e3000024808608004070113d880880f3558002a0dc80c003008018f5000d14804804b744007a08155b9000c40802e5478fc00c008006d90bf07c803e0342e8006c080022335e3f08886216dd400020819501000100801c0366a800749e8a2000422f5a54000a344c5800b40218a000260778cc00280800f1702fa248032dd5f60003a08001b70c597c801408014750e225c800408041ab00276c8072066ac8002c0b2100003a033c0c00021a3e18003a01f3ec002608064a30016d880420bbc84003a2d4410000208091c1003e2c801e,
  0x81704100009c80181e8b5c003e080300d032d70806408032590103388014021980000401a6b8004a351a5401a408015670022ac80660805c3901fbd080460800db701020c80140800eb900777481020802d1f02da88800a080ac63000e3480840800455007b8480f00800c6100542481380862fe1000024803c0800cb93948e4802608e4023000028804808012b9004e08803c0800b4703a4e0801e02c924006a08005f32781f0802a080e61b005334805a08d88800440800d8501c040802e08033fd02e6a4821ca51e0c026a2f8d280138080be210002b880442694a0002a5a680c000644408000c602dd4c0024092e7c00120802d3b06cc38801011755800380802c1700bc788006a9b17c00480860a490000d480be080058100a56080560d365400040812cbf002bbc8020093c04004c080052f00adac80e40825cc70000e4803c083dd7b00006c81820bae30012c0801393013228810e,
  0x3041000426118640006080076d701d2080c4d1deb805f0080024b009b78800405d7b000300872adb000030805cb3a1e8003024d98800480f67a8003608007b521071c80641e64a402940803ebd00090c8078080793f002124800e0800757006740801006f960000e02405c00461362780002025a140018080049301885480040802a83000e64803e080657d00734080a8434030003a08fad8300003c803608001070b5d70808c08016a9000f5881d20800dc9058e6c81da0800827392ee0818202c8e4003603b4b0026a1371ac00b202d43800127651a40032080727100f1f0801808015d7133540804e01d434001e080058f38f1588066023f2400120f1ec80054387f500004080079d00ad58805a0800b8d00ae6c802408008bd22adfc804e19e870007e080ef9500072c806804ca1400fa07c4100170261970027a,
  0x80285d013fac805202a0a8004808dd6b1000018810a021134010608016130205f88014a5eba00070080042700d380832a081520300084c81cea210b0001e0802fdb000cfc805408003df3c6c9c80024e5b88000408001b711dc6080682cb7b0002a039b8400180a4ad40006080037341294080a8032b700054081b487000098801c0908d0002ac005dc000803cfdc0016084fcd30001808026d576f4002a080043f023da0800c92de1802d00808ef7001988810204594c01420800b150068a080544f0c080014080008b2f51b0807802f7e0004c0802947000fd8817c3ed01000d8042220007021b0400138080031322e330809e0b326c000a1e2700000c080060700280880120ca194002a080017511f3d08032168ebc0006080094933d600803415cac8017a08000f1415cbc8012cb1a80001a0808c8900bec4804e,
  0x64d9400263f638000720825b8500016c803609aa55700001080100800407383a30800e0800133080015d04285503702fb164009c35115c00aa168ef802582d5cc800ba22da94007c0800871765f2480424f90980062083027b00005c80361127f8001608017b9002e1480f8080025908491c800acbfcb8003e080082101af5c80f00bd1e400400800371237f0c8048080010108001370598450002ceacb8002804eb58000c46d0d00006203604000808187570000ac811ea3e8b80042123b94006e0b56a807020806673000fa4810e0801d69005e7880180806e75000ea8802a080080502696c8028080fe6300021c8032080181d0019a0802209951d500000c803c08000a701940480240807d390031ec803e1be06000343c87a8000628c9a40050080010f0f292c80961398e0008208680930001a4800e02bdc000223b42ac002a0801e070221288026,
  0x8b4845000028804e0801ddb013684810e0802b5500098083c647c3bc000a0800bc3005160801a0800e75001b44803c08005510139ac815c0801073029bf480deb174c0018608012530995fc805e0800aed02518880063e3eec0036080007f858a80803204436c009c0256fc000a28cad0004808000bf6489c0800c080f8710004f880240803143000960801e08001614811c480020800a99004de0800a99f8c400140811f39000634811802da5c000c0800097204d14801814310c005c081c5a300024480464ddca80098490e38001c0803847003fc0808a08014e704854c800613c6e0004208000f14c8a74804e08000c1080015b07290100184e6f90002408004e10a4058801e7845cc006608053db00bb80800c080024119f248806e08020ff0041d480fa080002f2a26b8805a080166f0041ac802a08032770506d080269ad95c00b208b56001020800ae5020de480680611b4004c0806be101e1bc8054,
  0x806c730012cc803602acf00246080325d019374848208007db30e3e08024080163900182880101308a800540800469018870802c08053ef01a218800c080003d154fa080360b9f6c006432b59c00bc0843b3d0000a4800c08048010038748028565c2c000814c2f4000a0800463015198801214bf2c003c46bb9400b408057d1030a5c80205ad844000c080dbad00040c805a08b7d0f00008880040870601000030803e12e9a4000c08007cd001ebc80d80516ec012c080463300379c80700809557000ce48242081f5d30001d080180809f8f00026080be082a23f0009cc8092080201b124540805201dc7c002c3390d40370045bc4002608045ad0005f88226080006508001e720fb75000608840110000c08002080472f006374800a2e76880014080035b00c580803616b74c0010080af6d004fec802a082036b000de0804e08001a5012c3c801208001670298e080b008011fb01558080105bed200014,
  0x8006fd003344806412315c004e08006ad09f240816a0fac4c008408002f90098b48030096a7c010c080386505c454820c08af289000094804022287c0032080281b014f30800c1ac098001c0801b25016b608018275eb000120802c570021848030080264b0264248032080406700069880241655c00010080071f297a20800c080403f013d28806608001859ff03c803c0a12ed500000c8032080220300436081e0080040f00602083f008002dd01b5c0808a254dc400043c4af400963013c8000802f3d8002e080205f074d548020025bd4003a08dbe41000048800c080002b08001cd14244100020b4dcc00c076cf240012339ad8001c08000c70800161018f610030048f00006652d244000808005110205cc80d60800d792529a880bc08000e30800293052d01000c08057e50003f8804689b7940006080025108003cb00d411002c080359b0020d8808a01e67c000408002ab80e7dc80b4d584e400cc,
  0x80006b03a20080960802da103dd4c809008002814dda5c80560800ec3003778803008474fb00035880c460e160008aa2edcc000608000c7ba8400800e030d1c00242f0f3c0006080756b000290804e080f1a5001d4480300804e350169cc808a535b8000221885140014b2079c001c0b0c3400201c66cc003c0800821001f6c809654e648036c238d60000408003fd00ee38838a08110f5000624800208003cb00d70080280802795000ff0801e04bb04004e0803c71001ff880240e5ef0009602553c00aa051c100028080092b6ef4c0803c0800ce3002d48802c6729d00090080052f00d990805a65b024003a5a6018005ad34a3c004e08000a345b2c8800e080095500739c8012080689f0004d8802a0800eef00af24801c08ae98f00003c803608000712d8be08038080123100d7508018082824300008080760801ea1029b2c8092080078b003550830c8c402801da,
  0x800655289bd8806c5d5f7000484b8d0001b6077b8c00260800a970052e8802a01f8c4056204467002460228e4000e080046322536880420800025080044f1dddb5003c4b59ec000c01daf4000608065a1000598801008104a1000c4880088964280034080296f00f210805608006c546e77c800c0804423000a1c80960803d1900fc2080340800e57073908809c08002c52376c0801e7ac1b4003008003970f366c80060813ecb0003d880080802b3100083880121cf6240012261ac000e8080049d0deb7080365a13d400080ca2940034105e1c00363df1a0001e53bf8c004a08000df11edf0806c296a5800cc278c20003a5ebccc00080396ac000a080fbf3001c98800e0802ff5003884802808006fb39516c802c093734066401ed2c01400ba689d00000480120803b89000dd8806a9d2b4c005c0840b1f00006480160801e010029a08030,
  0x5612f8001e10bb1404660811eed0011d0803008007bb009270800207ae7c000c080a4690007cc801e080264b01cda8801e0809a1b00e62c80520800313027eb8805608180a30000dc809a05c5c8001204d46c002408021af000714805408cfc40030072984001240fd40011a08005278ac38481620811ccf00079880c2090fbd300002c80240cf4c4001e08007510d75c08004080150b00ed4880500285f80054d16c900048025a200058080041b08005bf008eb1000c08020ef038bc8806808004c701523880180808321004bb8802e080778100462c80540a2054012208004072f7c70823a05211401f6081fcd300111081140800cf101c9f8811a08021b3014b4480aa080f5470016c080702540a000680800fa30496f0800408022e1002dd88030717ca8000e1467740082131c8800b0160418007201e2d400c6052d08000c472220001808009a300c8b08004,
  0x800059105ae0801808008150078308090080020b1b47d0809229deb4001809ddd400540804283024b8c800c0fdc54001c0823a83000ad480128fa2a0002a033e940014080025f006754801e08019a30035f880480800b3f001a0882b80801183016cd8826e05b254012e090c7000040800b2d00463880540cfb4000060a61abb00000c800c083d655000654801e080decd004ce0805c100005906345880b408015f705cec0827c6eebe801183151680006080012505586c80140c63cdb000004800a0827af90008d0804403cf980024082cedf000100800a080349d05d15c802c08010a30010b4801028a16c00360804bf10029288060292968002a0801d7d0298748014021f34014e036ff00006274494007a080137b0074f0835a0841aa90001cc80900806f110024dc800408002a137632c80060c40c8004204419c001208005fb01512080064ff6ec010825b12c0056,
  0x80011909d698808c0800107075b208294083329b00011881241afcd00062d5a91c0004079d940008080135d110854803403d07400cc080024b0800709006175005408c67f1000054802a080147102ab28803c051960009608007bb06d3ec81160832aa30000b8808a08085e10001cc801203671000520801021006b1c8014080205f1683ac80d00803afd009f0c8132080007102b500805a7806b400060806e290003c08020080015b026e00805812cc3000623f4cf4004c04b054007262547000140801ce1000db8800a08027b300395480360801c8b00718880484720c8005408049e700993085f008017772683d080062dc52c006c08051a10224ec80580a71fc004e0800a7b018ea08020070ee0006c0804955003128801e1a825c00820d93f8004a07ca1400060801885005ff8814401f3a0013603fe640002080c8f9005b10806a080085100c8dc80080804e85011edc8016,
  0x244b000d80fe1000066100002fb6750482903b9f9c005aa56320001809b0b6f00001080468ce58400608cee540192080189d00a140818e18e47400340df41c03180836cd90003b4805a08385d9000228801a0806317012694800608049e5000608807824a988009608005510fba8c802e08002ef17c460800808064430024d0803608d710d000074800c05416c00060b1800001c08d57610000188020089b75b0000288070c594a80032081d5db000acc811e0806791012c4883660810b5f0003b480369914100002080042db4ca3c806a01c278019e08051e3007bb480fe023ec0009a0851cf10000848044cdf06400a8084d3f30000c480360811357000f9881d40800b992db0e0801cba3af800720a2d44007a0803d210137308024368378002a100001f3e84d4803008006bb004bdc8064080060d0122dc80c0080be2500660c80560803127005ba080100804919003a808024,
  0x800337036a148030080079d011cc48030081da9500008480200801733018a4c800a0801efd09904880140800d0104beb0807c080010701cab8812c8f9d60047a080253d0040ec802608026ad0023e0807e08004b1084b1480060c6f98005a046d84002a08004ff01909080840236480010080034700caf880080800869908db88046087f8c7000054800208005031b9a1880dc0800c31293b5081100698b0001e08d13c000a13e8a000488df99000141263e80006b3e37c00340800a1f93f62480387c943c0240081dd3d000134800a0800b9b010bf086e6095bb4001608000df08007d301bd09005a683fc40002080b599002d808010080c27b0001e0801e084d7a7000294802c5537ec0018487294001035355c002406cad400aeb5f818003808000c702c7688016080c101000b648002d36228008808096e5010e7880ae6f8214001a080e54b00011880de08024f70393748016,
  0x816bcd0011e08060081116d0000e0807c08782db0001088006080337901efe4801e082a5a10000608024080011b395b98806c08005bf00cc00800626c19c001a3e954000de0847cd700019480940831cdf000564813408030df03b21c80880816a510003e4816e301b78000c163350001a0821857000134807c0802e19004be480fc0802f290201e4826a0801d39059f28803c0800edb004e00802677365c000a0800355043da0808c147008001e0802b27000bcc801c40ee04001e08a1c770000a8800e080006d080010703cd1d0012080dff1006748805e080052701a6f4801a247d18000c081e0c5000e5080a2080a27d00b24c80b40803c010021f4845c243fc400d00800cb3003b1c8054080701f00126c80ba08018a70c2550815e0809d010006ac80060800d810013288082061df4015208003a900670080583fe2b00012049104007e080076d018390804491d2e800280326e8001a0826ffb000134805e1473d8001e,
  0x9aa41800bc45e54000241e3b78004608016d9000f9c81ec03f5ac050008264970001cc8064080011967bc5480180804e91001c2c801a08001f32a2a38801e08039bb004484801808018d700699480d804fa9c0030069e0c003c1b986c0064a5d074005469eb2c006c0800d3f297cb480126faf08002a0864f9300003c800e1387480018079468001008000e30741d8829c08009eb585790800a0802f050005c4805c0840d4b0000c48018028804002a18000110d73c08022082445d0000cc80440416d40244065064000611fca000140688b8027660301c011a08fe23300002881fe74244400640c9144000e0800af1017798807238b75c000a08041ef0009c0803623901c00c60828c69000e8880360e1cb4003c0813e8b00251480440803aeb0004f48028085012f00015c8024abd65c009c0801d69023394804410018c0132,
  0x8006790a0014807809ccfc0110080cfcd00041c80e808012d122b2c4804e0801e8f00c6d88020081e0070000f8803a0824f5500018c805a0b2fb0003208031ff07a174806001d8fc00467dfb8000320805083003484802a18cdd8008253bd1c00a41ed204004e0801537001a20809404e2280354020790001408149a500072880060800d8b01f69c801808036f701027c8016163080001e080002b080002f0c3e1d40080723ac004808042c5045c4484ea094070b00003080120800061080009706f41500b608000c5022e40801203f994000a08003050ccdf8803608032cb002154802c4f9a6c00340840def00003c801eb64ea0003208007450040c4809008065e301737480580c8f4c0116080015d080034704844100fa98c754006c08058ab01a1cc802a05172000120b44d4001408009770391cc801808036e9008294801e08007f7934088805a0851f7f00004c8034099eac0050108db400fa,
  0x803215011954801e128e780064080010f19a9108048080023b0800281020b81000c021eb8006c1db530004213c92c001a080df3d000278801808001b1058948800608702c004c39c8940048080057700bf4c825808007b52541fc82a641df4800080374a8002408ed9e300002080420801c3d016594806403e454007201a73000ea304df402820409980002066e3c001e0802a97009b3880240833e93000290801e080025f0185b4805208000832e21b0802c10c6b80004080b66300021080f0080113908a6908032872c2c007e08005b3a873f08018083c65500016080420800cbb0207948036080368f03077080060eb7d400720810f57000d00816c079f38020608000e5080018503fdcd0072080090501c498803c08001010285408030080c197000ca08034073cc800061ce42c00720212e8006051a15800b4080017f1310a080da16116402527c0868003a,
  0x8029a70017a0808c056878001e082ee2f0000ac80ac26199c0404082983f000acc84bc3c875c002e080006103fb8880540800119223f508012080074500dc2c802a12c9a8008c08008bd040960802205e4dc0018080a64900158480080a6874005a057968009408006790027c08032080cd1500137c800a25c87800062cc01c0024080138b00f474802a0801eef001260801a080a651000644801608041650003c080140800f473b5c18801c0800043080080f05a7e100146926a8000a0801f4b00bab48018080189b077bbc801e08005fb3d69388006080082900687c800c08001bb0690b480180800a13006204801e0803023066e88804a080872b0151ac80e86b1f840066470f28017ca4d38002620816d8d000d8c814608003cb489a70800c0e6d98003a1ff26c00327da5c0000a0a89cc003208002b3030238805408001df0459e0838208101c90009248054ad784c0038080c7fd00026c8078,
  0xa89b94001406471400f60804091045cb083fca51688002e08002b30302c4801808006f7014d9c800e08009c7a477f0801202371c0022080013d08001750242890026080958100bc24804e08086390152c080340cfd980024080941300165080180766e0001408158930000b8801e08031b100bdbc80100800f430068948006080315d0033f0803608000b501599c808408a80d30000b481a470829403b6276118029204d2bc005a080036d0da310803209988a500001c802213ea0800c80802abb0005a880e8a8f348001e0de324003c03cb340014090e3cb000044803a1c03f8005008003df003b48800601ea840018080080f001ccc800c1623ec000408033350006848072d9540800620800761005a8c800a1101c00066047484000808186d10002bc803a30fd50000208227e3000b2c801c0806b750031a4807216a3100038126da00034080480b0143e8800c,
  0x80006d0c63e0803a25af7c009608000a301b00081f808063e900291081ce0803b2d018744803808031990423748090080642b0052fc80107e1b84000e04fd1800060968d49000014805a0801df9001388802a099c4400a6080015b03e4d881a00387f8002e2051ac00b6040340003a49bc5400980804a8f0397f4801c7ed254001408008f5520c9c801608005ad03c9f08012080986b005334800e09d3d0002408000c7ba46b8803c236d10026217f19c005403b3c4002c1c737400ca0800599012e5880540a5990013e089af39000054801a207760000608093550025b480640804e9b0213848044080009d01d44c8028102b6400fc0802f4b00ce34802c0818edb00011c802405744c004608003fb01e7b0803608001bb453804802c42131c002809f4a4018228349803e4115e100006080023b02d71c8004083e4cb000264801e77e860004e,
  0x1895fc00360802d3b003130812606ae4400900800c0b04be1480a8086222700006481ae01bcd80350080221b092db880c008037a902ac88801c08266d1000060801e088576f000114808c393fbc00540bc734003a0800ffb117ab080320800191065c0c800a08019b5001338800e0d9694004605fa9000ae61fe6c00503a89ec009a08005cb068be08002080035f00613c80640c39b400fe080184925dff8800a08013870186cc804a0883111000130838a1efa040010080079d2b7f34800e080065309dbe0803408004eb005028804e18bf34000608008f500b970804e080f3770004a4801a08021c1000d40807c2aeb3803683277a8000408000df3193b0803c080158f03f0a88006571704001208001e705b278807877584800c00800449038f888026080013d00c07c8034080032908003d100690d001a0857a27000050804608048b90116ac8018219fb400380800a6300943480180800cf735e3c480ba,
  0x800da306363481080a9a3c04d408139c9000a0c811a0839e230000c880342878e000062cef740042080017b02c6d0804408000717c2f98800a080116900216c801e02a16800080809161001568800a080cf3b005c9480860800a7b0cea2880e208015f7000dd480fe080affd00018880101c4508007a080074b009ea4802e0804f870005b880aa1a816c002801ccbc003cb887a40006080019908001b10cb3d1004402421801ba54ecac001a0800b93016580801e14972c007051195c00b00803ab7000fec808e0286680354080629f0050408030080139f00456083743eb2b8000a08008bd21d2b480380800f4301c4e4808e08027d1001cf880240820efd000f30803e08000c1038824800a0802ea5009d808014080e62100066880c037b6880052121044003608044090003d8806608023a70ac65c8012074b3800320815dff000c5c800c083c8ff0001f4809009779c00241c04e4003c,
  0x3c539401b808005f31b02e480b8080034704aab4802a080009d08002410209b9004408005db1aafb0801e0ecaac000670ecf800180805deb000748803608006fb04858480ee08015c50168f0801e0800611462abc80a8398f04003208004d5003c20801008006cd004a4081042f0bd800780800d0300455880a608179050003fc802c0887e400e24999e000d208038e1000654806e0802d430015e08030080669b001e80802a6499ac0016212400007ecdd9dc002a0800047059010834a0802dc500c86c804e0801c13000c8080586536100020080cb99003110801611787c00620803d85000be080d62a168c006cc67d04006278fc0801020c7a54013cacdcac00240800053047f7c80140803e2f03f19c80121e32f8003c0a3a1f3000010800a54e8bc001e29e380002c0800fd10463a8800c08000a388e170800a03e67c01169d44d00028600a800146,
  0x8100ab002f04801e08000c52144d0804808000f10aaee0802ca793a8004208012c10087f48076416b38007a0801a1700205c80cc0242140024080160700227c820808000c508001850f488504d6080def1000358800c08002f98b86b08030080a6cd001250800a802344004e0801183001860800c080051500307880140801231339560805805d1b000300800cbb02595080a2080082100989481fe086443f0000f080a80465c0000cc9a6f8002c0c091000040824cc1000318800208004692a5954802a081e1370000b080600804c1b000d308022904734000823a71c016808003fb0a661c815c08013c300925c83b808000430536c480300804240006081034f0001388018b2bb5801045aa540000c0800cf72c4a488034080065569ccc08002080064d010064800408003f105e944805c080057776f4bc808e08023f3005d6080740803d73001988800601c47400120801a051c0798802e51f3e4007408027b30a36dc80dc,
  0xa1ef800980806ffd01d8588004080003b7cb93080140822d11000f38802408022f7002300805203a4ac009c125d0c004853ecec002a080008308000ad01d7c100989d1bd0004c08009a320b45880cc080860f001ce083c801c670003434af8800740800ffd01f40080644685e800c20817a590014cc80be091927300001880e4080af1300bbb08012080008903924c8036d0abe000080800eb912c5908012080025f00dfac800a08033cb006b588020b50b380084083d3a900047080c4080b111000618800801ac18017e2a0684001405f384001c080098900519c8002080258108b0888028080050b0099488110082978003c2423500256cbf46c03d42b03cc001e08ec6000188bad50003c204e380010078438000c080325908d300804e0807e470137048036080adcb000eb8802c080232f003ce0800c2871e8003c08002d70073f0802810000131b7740802a,
  0x36061800e608fedc0088041904001a0803857003a88804e0808eaf001e2c8012041618005a902c84001e035098007260dbac00180800fd1017f6c809008035e70059b480823c83d000a2118a4c01f212c19800f0080128f02ee18806001d47804801588080126081001b000324802408000710d95e480020809bb70002b0800c04e508006a083bf8700003c8036080082100edd8806e0832a890007c4805a0808353002578801208273a9000224803a1c7370000803ef60002408011590e3d088012021cd4002a01a020003a055b2400140800c6105a9bc80522737e00024099408000238864c00d0113ab400620801051005cf080642f64d801d608033a1005ca483720800bb90200f880180851bb90001d8802e08000b506bf9481ee080b8f9006a708006466b1c00a2080028102cb60800abfceec0128595f04000a,
  0x81cc330003e4806608000f101957880440800295a80c408006085394700004c80ae080298f01365881320f2bdc01c2083e4650000d080a01333b006e00951b0003c080326b00461880102401f80026080071f01321480041d8be40008080062b00d804803c0813b11000104807cb5bec40012a98ba0001208008cb2ef11c800e080059f0b6660800672ddb4003a08116dd000420801405fff8001601f64401021db4b80020d21298010c080477d0009f080180800101019bc080a808001a323f910801e083dedd0004ec801e05a618003c080007f07d280804a0802cb7081cd48190088c359000084806c825dec007a2149000580844800000880b8d000040803cdf01387880860802333000f5c80060652f0004033de30002008005d193689080580800d1f028920801408077c50009b88022080d74d0062dc800c08a5dc30000548014081e2a10001c48028519414004e,
  0xbb81e0035408001911399c8804e0a143c001e03a02000020801b23002a8c804208082f1001828802a1d621c001208008a50054e0806095f2a00030080229f0a8080806a08028df04df7c81384a15dc00200800e9b00773c80a208020ed000f88801c0805e2b000a80802a0d431c0026dbff20002a0285bc00820800851003bb880380814b85000118801e053c3c0048089712f0000ac80be080023b008c10808a147e7c02f02b4ad400d2080006707f678801c08003fdad6100854e0808365004cfc8024080430f02228c8012080526100164880060801fe70024bc80a00804a41000324807e0208b0001e0807fcd0009b48008dc2fac0030080128f00718480280802b4b00990c804802b1dc00300800287225e3480020803533000ec0802e080080f02864480381a18ec003a078a800024033588000e086eac50000f4806a0801b3103b568803266b95c0022080062b00ab608006,
  0x80139d0027d881921f5da4001408002830069d480a253f75801360802bfd0012b4803608006fb18ae9080d20802051007e9c80020816efd0014c8800c0800d0300935080480800c95113680807649e1a401500d8e1c023a0804bb502d18082e40805e07021e4880180804e85001438800627b264005e080085f0213c08032024d7c003c02bd8c00103131dc00380b527c0006524068005408000b3b9d62080540818e1d000518801604518c00840809ebf0003b4801e080259d00e3e880140b50a0005a1cf1b403040a76940038046fb4028c01fc4400260803865068330804008003a900a0b080b0080eb090031108028080134f00c120801408003b35143e8803408002dd00d050805a08000d3016fec807a74378800d2080061707223c803091660400161419a8004408080e10002f0801e082c18f0004b4803008001e7080044f011595005a08003fb080094f0044210070080041b1b16808030,
  0x8006f70ad6e480d60800805006ff0803808000df1173408034080036d010f688030267558005a0f03cc00500804e67003bd480600800107012d6c805809dcb2700000c80240380dc00182413a4000c2560ec00540893ac300006c803e080002f063b00805aa60144007c01c134000e316628000643d0740024084dd1f00008c80366b4b480022023ea40072080788300fbd0803e174a04018a69444001a6035ffc01c2028ff004f820f900002e0836b99000114800e080203300ad18803408008dd0099608008954b300016073a7c000808049e503671c8012080013d0800259012d9100340377880008080026500e128802a082b20100037c8028080841300e49c805c08005ab08803480040800985001ca4802a44a480003c08147830008e8802008010a3002278803a03843c005a144f60003203e6840040080457f000edc801208016e10038288030,
  0x510ff4001e081352f00023080040800119080021d0598c900182a8e68001e0800b291c1994804a055a48000a08024050008948024080010d01bc848038080004704da4c80460800313d1181080420812667000ce4804a0805f650021b8802e080119b010b6c803c080f8e700099c811a080198100e0d0820a80ed9400303bd1a4000c1874f4008c0804d2f0017bc812a08a49b30000488438080d94f0013f88014080036d007f40800c0718880012085d3c002a07555000760805deb012564806608068690004088024037d70001808057b50088808018085838d000090802c0800b1b88db88801e0803dcf015b0c801e080bb97002980800c080a4c500114880062a385c005429f5c4006a07bde0002c080998500059880280800293022548805611ec0c007c080a22f004494802608008bd081fe8804e0804b310197bc801e0839f00192080010d2e27248118080949f0039fc803201bc08034008002c51b0bb881ee,
  0x80005908000b50330cd0018080b915000144804a2a1a38006a08125c9001a4c800eab0c88003401bb7000202608f00010046a7000540801a03000948802408067190002408050095da000340801835000d9880481e73980188dabc4800a00823c5900031883a204e5dc00600875f9d0000b4806203acd000ae08000d348d6e48024081efcb000b5c801e080040707c4f0802e0803103000aec80806b108c004608000490a648882c4080045d00dd408020080c4cf00940080460a2879900000c80024087f0005e45e1b400020808fb3000d70801c080047f2e2f18801a08005150ae44c807c0a45a9100000c801a06ed0800c6812444004c08012df2a1bb48086099068000c08013df0017b0809008003df0574f083cc080396b0024b880be5ba694002604f390001e080bd3500208c80fc080107b007cc4828808001e7054c1c8034080131930eea4803608cf9dd00001880140f88300042,
  0x7f7afc000c08001af02e82480b60860131000080802e7bd8cc001e080013d2ea3e8805005c6f800e2080d4330001d4804408016d30e87bc80ba0808bbb00c53881aa08003a108b66c8054068b040196db6ea000e408000c1033648812c4b90c00026a8805401f8080062b058e748196082075300016880180801fe1008ad8808097a168000a0800b6f0022bc80509de0c4000a0801b730064208044343f780064080016f03ac508096090b64700003c804e2ddf08005c052b70018402f5c800925ab7f4016e085e9790000c88102348b5c009c0802b970006ec803601a120005e080124700939c8038065b24000406af1400fc3b229c001e0e7f7800141ef250000a08001fd9c5ba480ea0811501000318803c080b07b009c3080845a70f80036092cf9d00000c8018080095910e45c80141e9dc400960803307012d7881502b82780196,
  0x80013904355481140800dd52f33ac811a27c07801b8da75a800d00422e8005a0840e4001e080170f003228804a1ad30400040807efb015fb482340801b9100735c80020800c0700a9d0837008007c300e910801e08000ef02a29480561819d8001e08002a51426348052080010700ea48807a1f5584000a0b2f8000240800257038658803c71214000445ed2a8001897a6d8003c08359110002b08010080dea10001b080322ee68c0006080028d01e100801e086c1d500019480780801a2100de5c803613482800d608007610117cc8314080388f00f51480760800745090fa8803c0590d0006e027fbc0042080045500a1b080582f2da0009e24cb9c016812b3e4021605b828016c0812e410021f0800c08000e58a14e8800e0801fa50022ac8028080102b27618c804e44a810001410cc88001e0856fff0001348028027e1c004e081a0fb0001e0804e,
  0x39c240032080013d080014b096aa1004608003a108003cb00675d004a1423c0001e0800da30049dc8028061764002c08020650056b4802a29d038019004a71801c208001f708001fd00f6cd04ec08002f908003b9006055014408069a300d4c4801482c81c002408001c90309bc803404cb8400200bf50c000a467e380050080040f00f9f880040d2e70006e411584006a071a00001a043274004808062e90002a480120b6d28000a802f8c003208001eb351920801202db5c001e5560c0011808003f5abfff081ce9180fc0356065168011e08001cf04caf4802008024cd0ba58c808a08019a3188dc880f048366800340810c4f00027080840800f4f038ef880080800f0711dce88024080035f0086308046a8714c000e0801d2100290881b6080ba650002e48016080038b05cd3080381ce82000100800d85028440804a0804c5700115c8004103d0400120800043080023b09ab010036,
  0x5567c00480893bc00820db780001e37a16c001e08004d50031c8802a048d74001403b2e4000604a380000a1b4194000e61c5d0000408013f9001b78801402866000340808f5300e358800e7f9bd4000608011a124f59080640800b5d13a628808a080335b0020ac80660800d2145a218804e28b29401ce08002090b71b080260817d0b000b6c800c0809ba100797c808a06d2e8002e0851977000084800810000252f305c801e0802e6f01faf080600801025006c10800408011fb004068809c05a03001263eee24053c08049b50099c4803c0439fc0034083aafb0002048050080022d37440480cc0804ce10008e480f602946800a00a3b48000e0800a13719824803408113ad0003fc80182a4bb400561b3ed8003a02b524005cab598c00160583b0008c396628001008002ab1431a8800e08002e70060ac800a35f0b80012,
  0x2670e000160d05840002081c05d00065080060867e3d000034801808026ef037e94803a04164000c60802e93000f0c801e08001d3bb48c881740800fb3613b9080c60814a2b001e54806e0b50e800180864a1b000068803c0fae80003c080de6d00366880062b0b44000a3eb4b80006060024005608001c9014a5081d805d780003e080062f019dcc81a414b8a403a614ed7000020800359127c1c800a0800f250074b88018026bf801c808001e70a02a8800e08178df00032c804cb3e41c0008d7f34400600f9bbc004e0e16c8004c080061710fe6080480804f49023af08026080029500e65c806a08000a308000b30174f1006e06c904006a08000175af780803e08003cb0800611004c6d000a07551000066f7f74000e047eb8002408013d9003880802402d778006a080321d000ec48066728958027208056ad0014e483ba080004f7f46c081ba9e600401dc,
  0x8021af000d0080c608024bb001acc806408058a9004ac480540829dcb00020480ea894e70018c08000b3080085d018be904463f11cc015a753af8001a080766300224c80523acb00005a097bb4004208735ef000048805a28f95c000e041c7800467fd9040038081ef17000fac80422d8ab800d00802881006cd8805c080025703c6a0800608125ad00277480906d86bc005e0801f510c5718803c080122b2eecc0811c1de558006c0801fe1001270801c05122800600801ad505ac48801a0809f890004c480120803cdd0003e080b80d26f001406fbdb0005207ba440038081bd010002bc808e0800ec307f2c080800802b6f0312408214080e3c9003198804808002510800409009019003208000c50800305020735006c1731f40006084409f000040801042576000263c84dc00b401c2a4006408065b900d794802a3119d001a0084fe2300005081d8bbb3600102080ff0d002814809e,
  0x801d9503858c85b2080024102e68080446acc5800de0531c4001804151c0004038bd4007a08002a1077ab080fa02b50c0066080006107467080c6080040f02349c803c08022f700ab54802a2a32e80008080017f5142088004085c8d9000060801408084af005b78804206944c00185b1444001c08003012318ac80382f45e4001607c650012e50746c000608008050831e88016080080f185c7c8044071c6c002a0802ac5000dc0808e0801da70013bc80aa8137f0012408981d1000018802c5f3810002408141550003b8803a087445300002482e4157984011a04e8a8031c084e4000840806db7000c48803c085cc170000c0804e08000650f94d4802608021730038a88006a1bb1400220810d230038e8805a04c884007a05b9a0002ad884f400100800755063954800c21341400721e93f0000e080035f038884804808053e9029e6480a2,
  0x5345f4007a08001a508001d305c8010004080127911a798804208019c7104e74805a0297c0000e0497fc011208005b30388808024080926b0088f88024027330003c080029308003c7007e19002c080014b010de0804e65d38c00a208aae1b000040803008003010ebc60812005582000940800c110763f8804808020ef002e68807201c6d40042044e8000180884d8100003080180800e2101ec608098186af000c606013c00e820207404aa134040003208180d7000b5c805a080512500072880b808005110033a8801a068884003a0800209047c108030066b7000200f8b3000643e28480032080160f00106c809c0823ac500040c801012a9ec001e0800827098430801a0778e4006c08004eb010384802408004271074d4801844923400ac080017f65796c80140800fad00472c8028080004708000ef943cd501b2080095f003ab8809a095feb700000c8090080032b0269dc805606ff98018a,
  0x7ada8c0066080050900c4b0804e07dc940026314438000408152ff000120804808a476b0000908060080013323217080200801273005630800608006a3029434804203e780015002f8a00082080010f02619c80f8080236b00596c814e1947f0013213599c002a085909b00007880020803b71001bac802ea2bce8000c0583e00026082f6650005d4800cb5f05401a40c0044020a08007bb9b59a081600806ca1000f608042148b9c004e26b680004a2420e4001e08001b708003c700a031005a08068570007248076907b30013e081928300075c80140802335009724804008040250005f4804e080015101df1080a4081a6e7001f5880766a0e2401c83e631c0054260c94000208001b100f5208064b858e80038080b827001298802208000c7016434805008003550128d4801226f56000d813cdf003c090f3500084080187f01817880124ea3b40028,
  0x8355a30004b8800c0d3d9000421f1cec00840883aa7000044800c080183b0a780c80040809ac002a08010910abdb0800e0800b5d0048f48064a883ac00a4080068312006480be08176d70001c880060801e6d00c54c803209fbd9d0000088004023d30001e0801025002b8c804a0496a000f01dcb40018401e8e8021604d8440284893c54015061b4240024080006b0faec4801607359000140e6e5800460800841015a5c8008080c2b300026c801e0662b0000a2f4aa4000808009d9660c9480640807d7500228c812602737801c802bd580032024014002a0c58f0005808002ab0186c0805caf7eb8001602019c00200826c1d0006d4805e182be0000c0d1ad80002080c95f00025c805808022ed00c7ec802a121a400006080013308001e7031fbd004208001af20bbf0807e08071830010a4806e096b45b00002881ec080073700b0808292,
  0x1ba54024417417400240fa794010e08000890304f8829408003b3077d308242aacc5c001030002400560800d1302cb008018221330001e1cf114002208025cf0069308074171a58000a080094d00b2bc806c080041b01527c802408005931e10d4803c086f1090000848006044490000e080201b099c04801611f14800482cb128002469945000a40e66d800120eca04003a08004fd01c0508098080059501fb80800c33e608009401d4c000081ef710005a0bdbe6b000004826253aca8002c028520005808002650354308044080022305d1b881da0801b2500b3d48352219b10000c0800be1027b58801428fc1000fa0800cb900ae3c808a04093800a2cc02c40050132d34003c01f4e400060800515053de08028198b10000e11e64c000608000ad06f0b8805808001990159188024dc8bd00044,
  0x8038d500369c80320e3918003c0802e3f0045108282080abd3006fbc80120800f4f019a78801c040050004a08601630001648058080071300fb04800e01dff0002e05b3740050030fac003a058bc0000c08155b100034880c202262400040801433005a0c801808002410935dc803892cbcc002a058b38002a13d554005812d2fc00a22aab6007f80805341000f30806e253a6c005a0800a3d2824608042180000d60fbb4800c08178c30002e48018073fc40036ad8a080016080038b098cc4804a021ad80018080789500db58807c1a67c0001420201800100802ea501c218800e2c2d1400060800a81046f10800607b8d4002e080009d46d0e8800208006472c305c802817bbe4003e5e28080040023a480060936558001e08043f9001fd4800e080081505ef0080340b74f8008c0800cb91155808198030a3000f6,
  0x507c002820809f4300018c827e08009230023c0802e0800a75021eac801a0801843104e308046035ab40288080082900578480de0398e80018049998003e656ecc007810723c003acd97e80056038f8400360cc73000285adaa0001a080028101613c807e0800c770255d0801e08000bf0bd9ac80548828bc001e080037300421080960d19a40010080add100021c8012509520006e7b089c00960801ff303a71881004bb3b802ba081cbdf000124804ecb3d38000c03eef0003a08010fd003264801456730400040b955c002c08347c00100805e3900db0c806208012b90027508028080008301d64080f00800e713adbe083e60800cf10029a4818a080014b02a60080380802a2f001270804808001bb789d00804608006c500a1c4806c03528c007a4a5978002e080010f013d648002033c98001e08043e10003d4801c08001990411248084,
  0xa72c801e8080025901bd28802803eb98003608024cd001b0c8062082051f0000e8803a282bac00480800611b80a7c805a08062a50011a0805a057534000808716530001cc80a06e4114000e08072d900248081a8039690000e080051520fc0c81cc0801d2100786c80300800935001fa4800e19a20000041519f8002093096800d609fd9db00000c802408030fb001644805c72bd6403280800f4d5ea484800c0801777017c4c8080080988700f85c805808003d15f69ac801a080033d007f4080241f3718004e0803c43000b8c803c09a19c005e0800335006528c204080c0ef00a3e080ce0813caf000de480d8080841100097480fc083e3400760800e8705feb0800c0802159001128800884794800160805eb7002994800c0807807005a9c801201faa000140802047048da8801c08598000260815faf000344802a08000976e7b2080940800b890d04b8803207aad400360306080154,
  0x19f20c006c4a559c002a0801e9500261080021038c4004e52e55000a00801795003d5080120276b4006c08046f900180c803c245d0c002a4f41d8006809cc16f000008801c0a3f80003008001330d0b6080f00800107080015104b3c10032084fe290003d480b2080146b039f788278081f04b0005c8824c0808eeb002cf0801608004e107c43480da0842c1900007080360803637000b6c802a0809e2d000290809c08006a101286880ea080617900d1a4828e01afd8000a055cd4000e17832800460933bad00000c804e046b900072105c3c0060080006b26f6c4800808017c9034b9480340800d3f166944800c08001c9080023b01e0fd001e0800e1d0017a080d2080e42300525c80141cbd240070080b8c700045c803c082c8750000cc80420833e6300070880b60802287010e7480062d2140008213b2c4000c080069d02f4548030080068508034c80b0080611300c37480b21a97000084087a02300004880a8,
  0x800101080010d0305b9001408488650001308012071c3c0064080010707c16480300340d4005001a87c00100800419021ce480ba0807fcf0002d0807a080001772b7c4802a0587980040080c1ff000fa880d409182003660802cb7000604807085a9dc005632229801680800abd00150880225b7c4c00381a28ac0064089a3c034e080310902dae0800e01ca54000610b4280054029470001808003550d3960800a0800751bf9a24804e0800a99002c10800e080015d03e384800654c65800460867540032132928001e08012530037dc80042349e4000627cd3800b408004fd012de080c029bc2000240801cf9014b0880d8050b3801dc08001a3013510810208011830122ec837e0811fcf0027d0802a03a514002e0b0f40000e351ab4015008009e30db75480cc0807baf0003f4802e08000a70800708096080009d08001255133e50002080003b1d49e08082,
  0xd0710009208002653489ec803c37d354000a0ca26000e40800bfb0ae4f880549f93f0028808001b1403da082dc08683f50000d8806e080286705942c80160ba4e0000e0800dc906c2fc80240337cc001e4f618001300800185080096b0092a100ba8dca8c003801f7840004d0b66c004a0896e0000c01ac48004e6ddb5400240ccebc00606be3240012d88540006a251a6c015e080b9830004f081142ce048000408009490e3700804a08000ef018cec800408002ef6e70cc803204d6000046080013d7bbe448060089903d00006c803e9d1a98004602844c003608332ef0005408018080010100e0d0824608477e50000b481a60707f80030080545300444880305e5e68008e08001df10172481580803aa50008a482f20800aa900907880cc09c6900188081190b001be080280805411000510800e02c374002a65e1e00034,
  0x811d31001470826a08020a101c1ac801208004ff007e1880260801f5109eb1c804c08004b100f7a4801e080045d43d508801a40225c0028080143b001374800890016c00163b9868003c23b6800032098ad7d000014810208135fd000388800c08000670cfd00801c08161470000a88006080067f00b4fc8068080061f002adc80160815749000b4081b80800047045a10815408c3337000078815c7d9850004a41672c0006080d43300013080187154e0004c0801b590729d8805c176dd0034cb3c86800e64c74ec004001b38400a2262398002a6e9d24009c08008f9029bd4801408006bb008384807808011a7052da480b40390d400540a143400482a24bc014a7a1a1000120479d4000a080139f0362e8800608014d5007a4c806e0807969004b7080883abea0004208027c104509c8048080068318a494805a4042080254021f50000c0802f450545d88004,
  0x4b578002808a7c8005a08a0abf00003c80bc211e94002405008400580824b3900024c801e080606b002538801e980f6400083e209c00280800133080024b0633e500020806caf000298800c08af847000020807808000670f2510824409b997f00001880a40ca22001d8080032900ad708018065ac00038080189d1d9c50801e080023b1e404c801802bd5c0342356e6002289b25d00004053a180006074b44002a08001a300c408812e0800e2f004edc8004080011b025cd480a40810a6f003694808a08038a705bb5880ae08963e9000044803a1f3ea8000c0801a870f9480801808c310001823a0600048081d82d000090800803f880003408161450001088044063e3000103e8a70000c080005908005e7036589001204e33c008618863800d24391ec032a3fb690011a080812f0016f4807c08051e30287ac8090080903100024c806208000ad080024b03782101a8,
  0x4022b0001209486cf000014809a0939a800da199f0c00a20805aa900040082acdda9680048080281f0137688034080028d0346b0809208000e9080016101d42d0042067238008a0767cc0010080091d008c04804808046c901c3a480360801a510c3f488018042b880084080266f0010e0802c1da54800b2080050b02052c82b808004194579d482d202f170000c0762f8004c769ce00014070178000ab3da5c0060080017b08003df024e7d00260764480070080115f002a488008051328000a731a3c005a01e12000de08000e308002930701dd0012080f485003b4080080801ce10087508030199910001e02eb0400900800095048a7c80acbf2e24016208000b508000d30e68f901be080bdb3000e14824a1c2f7803002813e8004a6a6354006a0801a350127208066087913b0001a480120806cb3000270802c080b495000808800c0802f41004a80808a024bb40012,
  0x80428501d5b482a60806e89005a1080280266400050d45720010008cee00054080116f0022c880140800257027c7080820803a2701e4148026080063d46dc008040071880005408041cb0005e88006b2ddfc000eca3bd000a6040bcc0068ada2a403407859c4006c01e06c0054194f040002540cb0000408048f702995880320872de500007480222f6be00062020a1c003a1b1968002a292df400080800565981fbc805a080122300605080a6080092302958c83f2080134f296a20803c13485800940805347000cc080620804d8d00ea4c803a080047f007398800e08095050012dc8024025cf4001e0d4768004001e5b8000605880c0066038c700018a225e00074080011b277d388076080135718a85480de08022bd0d881081c208017950560f4822808048ef03b8148198080136d0047048008028e64000a087a8390000d8802c,
  0x81097500021880040809b35007b60802c080061f00267880be080327b00546c804e0800053080010120805100780801aa7003fc08020056500000c9d18880060c6879800040801e2514d1e0801e29f55c00aa08006b9002950802e08007db035a848014800cb400161ad960006c0ae678074c02dd30000ca80f980012c33e84005e08b75d1000048801208000891e657c8014019ec40016080009708000a705fd01003008132ad0005a08096080396b000474800e10041800a838e058001008014a1032598805008001eb0ec7b880040c54c0004e08008bf002a6c80a2083ded3000060800c08dfaad000048802608009c706db94802806c5640012032118000e026f6c006408005bf00426c80260800b51023ea8806608a9c400240803d3f0006f4821a09fbd0010a0ffbfc01aadac438004608063c1000294803c0800577005d8480621018600006068fd4003c,
  0x17a4f800960800293032154800c07026c007a0802507014890805e5a02c40042080002508000470cbcd100240231180044089e92700002080780801ad700c59080180800c3103b18080580800dd3003ed0879208003cb00e2ec8098080045559194c800408019330012b4802c14249c004607aaf000b008003d10071b0803c03b28800643e7750001e0800b65017ae480380800f0d00ef74807c71ad4400326fe2b8003c080a931000a1080280800bfb234d20801237a40c001a08002690aef58800401a1c0001a0803df3000a54800c04996c000a08694570001e080aa080906d003764802208305d100076881080373380002084278d0000dc80de082595d0000b880102944c8003e6dbdac01a408005510b00a48630445f040022080007f080022301cd71000e872f0c0028080013708001a500ba3d0044082496b0002bc800c0c3ffed0000048012080029300f1408040080152900d2c0801808013ed000ed08074,
  0x31a88002c08001155eb65080580800dc95f3a0084620801609004224806008000e3d60e0c802c019f6c00060627c800160800c6d00a2fc80240801f0100f17480140b0bc4000c0b0d74004838c07402b0100001d17efbc8036100a88029a0800cb500945c80120b2b3000480800f4f0010e080863e16a400123091300012081f1a700008c80766eb1a000140801aab0008a8808408240ad00019080d00809da50001b080ea08020ff00386481106e2ce4004009af72300000c801e4ccaa0000e080a5a90002848012081095d000820805408008f5001be8807e0802ed30014b4801e08008e100334080e8082ae210001508440080007f08005770275b10016024f0c000608002e7636ee8802c99ac6000302b0c0001f2080a397009bbc80040810c87000f84806e0b12c800ee02d03c00960801f9d0dd4f081020803a0300252c802c0ff814002a01ad80000a68382c0042,
  0x80007103480080504a2220014aa80a34001808146f500016c809c03d004033c221a440010618d2c008c196b0402201810a40192080007f01f95081080800c1109c3c0801202bac400082e82cc00166d3f20005a31433400260800a6306cb6080544b8678001c080031315600080089d1930000a083c2fb00021c805a0800b997f31b8800e080041b0587d480967701200090080016112f04081ec0fa3e8019208002f928762481506bda4c00c008171610011e480120fc380026429f97800341281f0001201ff2c003c08013931e729c800e01ce38008201e7a400260832a2900018880100802077039a98800c0800a811e609080f0080185500d1108020912cd0005801e3c000080804d6500aa90807208102f5004c94801608013f30046e0807e0b4924001208107cb000900807e173544007208000e301bde0800c,
  0x450580034151fe00008d139500066080026bca4a1c8012080396b00092080a004eae00006083339d00068480501c7ddc0004080077901005c80420804e5f0009a88014082f1d3000080803408c7a8003015f0a80086080064701d55480c0c781f400be34e1b0006c0801597009798801e12963c003c08031b105663480ec08e5f93000034809c2821dc0006080074b0cb548801208010f308a53c807e080033b0133188046c5193c01d008001f330b7c4808e1f69e00078080021d1e1ef0800208001510519bc80be16c1d000320800b7b0023848048081a99f000cd4820e080006d08004450961e1031e0932f4007a080026500bb30802a080411500049480be15c420004802ac900026080187f005c3c801008007c308aaec801a087350002e02798400084b53cc0018080668b00043480648199fc00060814a17002b80806008046e500b6408026025f7c003a,
  0x12d334001c11232c0038846cf4000c08080db0059ec801801cf6c008208001cd01edc88006085830300021c8084219c8401220808909002c50800c0800b65009fb8802208001752caaa4809808039010190dc80288743bc001208025d903c8d0806e080e219002f5c80600eea14000408000971ed9d483564b0da00028081a7d1000bd0801222df94000802d0940006080397d000830807e0b8b8c00fcb8657401f00800265015bf4821e0800e5900794080b497ecf800643dcc5000a4081da170000b880640848cef000180804e08007270a9d04801a080524501b0108054080398306fb1880642dd74000200801ad50b0200801845a7f0002e057b7c00f63838f80072a1fed4000e0aa5e800460810bbb003dbc801e150fc000b69028c401364297f805f00862f4b000028803c0801c4506e0f0803c0801b590022888040089f3010000188008,
  0x629fec00703f7884004a4074e800541eb060017408001af01ba58800a230f6400902210040050b19aac002210001250b20e080ec05bd080022098d40b00000c80869c9ae80118143268010eab26dc010a080015d03cf688006482f8c00280800b2d0701c4800808001b100ac548028080321d0072cc815e2082e00016104bec001407b43c001c083bf1700048c822208000b5224c1080063eaeac001ecc80b8000e56d20c006008069e30002fc80600800d4f00422c800a0803455017d1880a2056364022e080101f007a58800e24254c05d0073b34000c44333c0010cd4574000c20ce74002408000a7080044f01b7a5001a08031f70151f08024080219502d5c88018c676a80018059878001e081667b00011c808e84dd7000140be898004e0800577b096fc800a080138b11d5b8801e08010a3003c5480b0,
  0x800aab02b960813e0801ead039eb4800609fe68000c1aba80003a01be1c001e104a900014d90df80018498598001c083f06d0003c080a81244d000180802fdd008040801e080146b00ef64800808002418c6b1c805412d85c002408003710355fc861008155d50002ac81820800a61007d60800c136b68000408025cd08c1c080800604c00034146808009208022e500d69c803a08003fb45d74080d81c3fb0001a08090950020bc802a488f48002a08032a704dbcc800494ebdc002a1000017399d38802c196f00000405e8d8004a233bac007e080006708000b30fe3c900040813a3f0002a0801a248144004608018371621e0800c276258000e080028d00aaa4804e0810e8900121084bc08052b10279f880a8127dd8012c05e31001d80800029080007f90f301001208000e91ad294801e080010707c0e080200a9fa000040802f7d020ef8804247067c002c,
  0x8010c90010bc80507b7f04002a081710d0000c88004dc2570001208109c90040d4807a080b71d00a918800a0ce19c003808636c004e07fec800240874f000b412576805d00297080076080013d0508d480322df118014208002390224f480561b6f28007201b964004804246c0060b4c5bc002a4ca1a000340809a61004a2880e0159c6800040db69000300800925005af08002080b5e70001ac809c080dd7d0022ac8004324264001a029ac8005208006f70e80bc801208004450ae2d080180fa86000840286c800187004e80056080088300370c8046080028d02d8108594065aa8000ca5b67000ce080064100b7d4800c081668500095c802e0804fbb02fbe0808c08078a100f5388054024260004caf33f8000e0823603000e148058080611300477c8180287dfc0054080107900c8948002080392f03bfb08018,
  0xaf917c000e08027190013588046564d2c019a20baa804d47ca9000012080c24b000a34800a081b2db0011b8804208018b901e6e4807a080f2bf0007d080120800cf708716c802e08000590800095492ab1003c08001b7080033b02ab5900cc284f40007e0a5f9c00560d4cd8003408000a70bf7308014080d87300071880ac1287900030080006d2b2e70800c1570f800180824e090006488032083083f0009f4804c08025810a4ba480ce04c45000580800eed5655c0805408027950085f8802008003a1032e7880b80800b65002bc880060abbac006008002a500963c802ca65ee400b818750c04aa080541300390083020216d4004c135d5c00360800a99006ee8800c080082300c0608024080002b17a048802631fcdc00600801231238d6c80540800337080035b004cad004c142824007e080010d4775708008082ede10001c080603f8080010821f65000166282fc0032059060003a,
  0x8030790817208014080061747cd8880880848aa9000078811c080274d00a150801c3f3768001217cf64003e51a0a8003408005511a18708062080052703b4a4801202217800540806c550089208082d0ca340026080b6870003508024080033b5ed1088022080238f00143480aa04c930000608009eb0349b480340980940014031f24002806084c00120e62e000720802d89001a4c80c614e83001d0036050040208004ff68248c80f4023304001a080003b073cd08028080153d00a320804e0f1d1c00140800c11001a84804608001af08006d300d711009075b73000780800815010980801408c978000ab1636c00b402b26c00320816123001f7880340800e9b0040508074080195b00f2a880a208014bd003dc4810008003d105586c80320a7480007808029f30056f0800a0ac14c004808001b700d50c80d409c80c00c013b86c000409d98d900000c809c,
  0xdd13c00d4100009d2c20cc800407e6240008039efc00700802a01005cf4800608001cd5c373080260e23fc0048082d0f700015480360801ce10143188204080c2d500014080281c4df00048080114503e6a0809c080006b08000b302350900aa08002d70052ac8240080037300fbec821a0800133098fa080024e944c0094081c5ad00075c804e0801541006c4880260808af1001b64807808f29c01cc517bb4001a080df9900031080180550600016093e1e500003c80800800d0f05728c81f612df6800020800119bc9d948052080025108006b90093610008080136924f5b0803a0800f2957060c800e643540004c4a5d58002a08053e90019bc8038080109d00142c80a20245e0000a0802185000f3c802c080027707b52c806a080024b080033b03a02101b60800b93a57794824e100036d0376e882685616a8007806922800126f9c5400b6877178002e166c8c002a08004c113d17880ec080ac0900b0008010,
  0x1e1770020a080018504416c80560ad15001360801f910070a4805c04d24c008e060a50013e0800b8d02720481ee35e348019012a0c800300c121800080800dd300b10880d6080074500e8a481340801f01001b04802a080018d4319208006901c6c0036133b38003a0827c40006080cfd1000228800208004254e785c8052087b0790000c082c402b1880030b3dee8001408001a3d2dc30800a3e5d9400020800139027038800c0e188000a6094ca400c218c9b000060ff14c004008000f1080013705ec75001413de3c0010080269f04226481bc0807e2f00078c834e485298000c082bf0d0002d0802c1b7e080004625d1000c80828f430001c0800c0359f8004e8226bc002208149b70004088020094bb80012080121f0087448006336728003c080006b08000950568a10028080013700c630813a08001af014164808424a15c016c,
  0x96f04004201d5900028566040009c080006b3a95a8803649f2cc001406437c026208001fd0311d080500809d9f000cb082200859401000030818808002b34d83c08186a1d9d400a008035650100a4802608191dd00014881ce0801e130213a481560f8da0001e080550d00def480161e1908001208041f30004bc804208005b301887080608946f0001231689c004e377df0000808020e70043c0800a07fc8c005002cf6c001805741c029e0800bcb098820823a17649c00a8080043f007b0c802c01a25400c40dbeac00f00871e8100003c823a08009070072d880c2080787700604c804608063b30013688068079d1800cc064ab000120831ee90004248016179be00008034670001608002a108003370089f5000803965c0078080002f080031d1578a5001c08001a3054ec4803e080155f002210803623aa340006080003b08001e704fda9004e0801633002a748016,
  0x20f2800720801223001d7c80d4b5cb9400e408006bb076e2c801eb3a518002e08031c300a4dc8002b9115801665afb64003e2abd40000c0808131001bb88016063dd400120800977157d5882be848f94027008049df00032480ce089ea0004e46835c001e0a20e8000a300bdc0008034724006c080a0610001c480fa080089b012fd8802c0317c0004601f35c006008071c300429c802c03ea74003aa518d800620935d4005e08018550161b8802a0818b5900246c801a0244a000820bda74010e080009d2956808044080060d004378805e08005d10037748050a3783c02280803259029e0481180b4d4400e4080276d0026f4803808003e503a83482700804d8300e4ec80fa76fcb0001a0748cc000adac5380014080083f41ba60808e08003ad0064148026027c88004c0784e0004e08029a700129c8038,
  0x8104a10004a48056053fa8001c080c6650006f0802a7a6784000e08001f304ce808006080050b0058dc80240997917000014809422bf840038080060d017af480f40b24f400aa080061104cb688066abc76400520800d790011e8801e38a3b4004e08027af000a5080360801ad50a97c483de0800e3b002ec8801408002ef29ce4080d2049604038e080024b047a00809c05ad9800025a56e4000c085f8d3000134800401a90400504ad71c000c06e56400520800259032658809220439400460800449009828807808008bd15ca688002045c7c0028080183b0f2cc480020844f150001708052219edc001418f88c000401a91c00320b16b800fc4db5200058095310003613debc029c08039fb070ae4801e4e6650005208005cb002bbc8048080077308f2a4801a08113cf000208800401eea00026081a4ad000224801c0807861001d4c8012,
  0x60d0c001860a12400100804bbf00f4bc801408792a9000074801c0805bf10010d48020b2836400041be4e4000e02b94801182742d8005099639800ca06ba240096717b58010a080059902623c81ce0af2b8004816a0680076080078d043d048128071a14000c091c3ff000014816273862000f0080002f09928082b008048a1000c60805c2a87e8000608022210077ec80a00b9064008c01d6b40018b9342c003c08085fd00725c8004030aa4000c02178c00120806a07009f48800c090600006608015170011dc800608c552500001880020b0a7c0052080395b06cd80803008000e3080067f019e61006e03091c0028039f6c002a2b7ee0005a1450a4005c051dcc00d810d0ec000a0e88f004d00369b0013e35c62c00c008000b504297c80340803e6303a404809c08012b90e757c8030,
  0x8d8a6900003c800ed2f268000608001cf03064c8154080478900c33c800e08008f901f6788064080010f02301080240803a790016088002043c64001c0537b4000208006530693b880a00f667802a80800713003ad88210086938b0000288180080119b0023f8801008004b1762528800e0cfd6c00062cc8100082080316d0004ec80180803d75013b0c802c4638ec002e3cf22800240800cb52c1b40801808017f5009b70800e0c99c40016080020b00ade8804a083f93d0004ac803a0db3c0000608002dd006d2c802a8ac5a0000811ebb0003408000df02b548819202a9fc037801b3b400b6618958003a08088210023dc803014d09c003237fd50000a08000e90415d4807a0815ee90006b8809408002b300f30080060800ae50a491c802c080cd93000e8c800a08074a7002da8801e0804d5102ce2c827c9b96040044023204002e08046d50006f0807a080017508006df00aab50090,
  0x6387c015e03ffe00024751598002a81a0cc00a805ab2c017a08004630a82c082be08013f9015e3c8034080cfb3000204801a080013d08003b900f929000a0804e850176ac802008099cb00238c8018080205f00b854806a0806ff1000c30802647f5b400220c0540000808000bf0bda10800a05418c00140800d2100c3dc8034080017b0800199032935002a0836379000318801e08070e5001ddc806809367c000c08005b300431c80460800ed11f2c788014054560003a4d27640090080fdb7003a8c802a080179b005b08804e01cecc03e40822b4f000714802408005930107dc803c065de4036e08008bd00f9688006082faf70000d4800c0526ac009a268020017a08f9cbf000024800208061f1012488807e08e4325000014801608000255fd3008014080ca010052b880be082787700045c802a01c4e800500803517000ef8803609928c500001c80544da9dc00125357f00018125900002e,
  0x80480100056c801008483ad0002f4801e1b7b90007a0802f27000e248040142eb4001a48be5800640800115080049d01ef01005a851cf4000e0821cfd00013080940800b9b0cd308807408002570aaea0808e03d2fc00020800071026f00804605c0f40020080159b00d42c802808146650000cc80509d757c009408024fb04733481820801b23000ff88232080009709af74848c0800d1315a0ec804e080e4310003008008080002b11df50800a08007db00477c800c0801237003d5c806e210268005a08023e300671c802a01b3e000240825b0100084880282234b80012536a0c006e0800959002a98800c08010af00d570803a0800dfd0ea69c803e08001670e0740804608004a99e541c80260801dc5001e68803605c11400a608ce50d000030800e022b04002e5b3b480060080238f00319880ae080062b00b9c48344088196d00001c801208006490046d0802a44d3d4005e080215b0017a0801a080063d44ca348028,
  0x8020c3001188804a0800313ce132c804c234e94000608012cd05b950800c2320c8000208d0f8b0000448024b4cd64007808050e300215c807c2a89ac00328403400024080001f0800287194589001c3561c0089c080063d14342880a00801da7000af8800208000df08002cf01961d003c3c1474000a0808cab0111a8801e08358d900066c801a417e1800280c2088000808026590019a88004080017b00d92080305a4b0000509d8820001c0804897003168800e17fbe400be033ff0000cd5c918004e4711a4000c94fcd400ae03502800020800655297124805a0802cff0039d08058080ce2f001500800e0804531001bac803008001b10253b480940c803400564489d001507a6a70028c6cf3a8042e087cf2b0000948024088d2c000a02f0400006081219f0009b480380807d1b00051480720801c4b0cc5e080100809cc10030c0801234f5540068,
  0x131474000c0cbec4007e088b4050000e0800c0815b47000398807c29391000126367140092203e5801bc0827c8300029082aa2f223c00300a2eac00080800029080002b965fb500040b6304003608002f903c6a880b60804d650327bc801208046f9032798801802a7a800120800959016e04800a04c4a0003e3b8eac004e19ff780022080076d011f34820c080114500338c81ba0331f8000c03366000c608006fd015234808a3d1f40005c0800445080075100593900b408007130168a080182526b000040936559000018802008000710c839880542e8680001c1193e8005a023cdc0014740f6c01b608012df026c008282080017b00ef6c80300814321000104800c0801de100088c8034080015d02fa3c80120800ae7001d58800c0293a000080c79d000820800b0319a2d480422b9fc800788df048001808001e7076e78800c418b3000b4,
  0x36ec0c000601ca20010e08013d50366648018d2d8140082086446b000030814417494800de08016cf000d5c837a08054130002a8826e2b6c440002b1ae0800545b4e30002202d6b4002a9a55b8001a0801ec700355c800a05a2d00036080062f25d19c80ae6c8d48000e05872c009c0800fd903efb4804c0807d3300a2848168080c4b7000b34803850ddcc00120800151309f2880720801e6d01a30c802a0825009000260801e113e7c001264b580011a03b1bc01c61aea40011a049ee4000c08043f90005348002039b9000360800b1104a48c805a67ea9000e808007d319c0808012191a6c000eb069c000160f88bc00bc0843e0d00010c800c972cec005e080065318db188128285878001c080005908003d10a68c101c8053f100156080109d0b412c8078080025701ca348008080060d00835c80420690800006,
  0x800a2103dc5080740807e9b0049e8805408002e756a80080ae0802c9307c00c802e396618000e080198100dd44800c0810d1100346c801608001252ea2c8801a080074b00416c805a8bbd00003c08312c5000268804c080a625000f308024080019108001b1027fd90026057de4043808024850026cc80100802659006b4c804a08038210005d88040099e667000018800c084af2f00006080420804e5f0003848036080150506d3b080080417a000a608001bb021fe4805037c00c00405772fc006608001eb4d2158805608cce400520847cab0002b88278081d6f90016b8801802d628003401b3f000020802231000de4800c3bf7ac003c046234001208008c3009d18807689493c00cc08b9e0d000024800e0800aab005498813c08000491785c080d80800989085890837e2734d4001a080092501a4a0802a0ea494007008036e30011dc80440805afb02c044803409174c001811784c002a0800d03005c588086,
  0x8174970007f8800e0800c7313645c802408005290134d4809408097b7000c0c802439fd74000e080044f008ab8829e7b7e6c02cc080c4cf0003c4815c080b0470008bc804e41eba0000408a96450000d880320246ec01d402d524016e0805bf1002870804c080582b0010c880380809b9f0025a880723d5b2c000408018d70c3324802c0800b9b0035cc800a06525000b40800d4f0422588006a5431400063c3f90001201d8d4001208002810127c88014080546b0062208022082e84f00032481700812a010011b480b20805b250017e8804e89976c000602fbb0001e8d29dc000803b7dc0066491a6800960800745322d5c813608027c10732c0833001f86001f4032618001c08007b505ae4080421a44a4001208172f10000a8800c08002a526be0080800809fc10007008028c9f7b0006280a8cc00782a15d40012067678009a0800b8d070d34820a,
  0x8001cd0f36308020080d5310036108018517ea000100800eb1050280802608081c7001a6c82ca1fa660000c01a458000a080153d0027cc805a08002d70072c080602850000002568474005884123c005401d9c40042080064108008410036610030918cc00048080005308000b3070e91000e0805449004694800a3ed9000008080051b004250802e08658c001437ff2400600800d3d00212c803a0328380030082ed1d000438800c08128a50000c080263a4e5400280804c79000d5c817c080004f08001c104ef3504e608000473c75e0800a0893f4001207264800660800e0900953480080bc0bc007608001390800373027ba10050080121f0b1bc0800a08001c90800409010d4d00781ca5d4001808012b9003e048074095dfed000014803603c9c8003c080220f00dc40805a0802ccf0274e4801c01c7ac007e3c8478004808003df0a72388072047544004e0801f010085088084080008910a9408024,
  0x80007f9b41208020080035902bca0829e07614c0098084ba8b0003648052080155f0417f080380800409cc2ae08166080001f0b5bb4805451405c006c5d5f340108583344000608000c1080010d026d19000803f50800040802fb30062a0800634dc040068087489d000044800c091aa4300001c80300800649016a9c807e07621000227db6a4003211fe58003c032a100172056fac0200080a1750003a4833c2716e400d26f7850008e4dc25c00e00800dab1f2d34800c0806e890009c4814a080762d003d18805808008ef0424388090080040900a21880060800185010e2480060de9000006ddbfbc001408030a900076c802a07dfa8000a080074b3ea2f4801208002396fcfc0801414976800b43df9f0002808001cf022ce0806e08000710351ec800403ddf400060805189000c3080303078f000920805cd70002d4809a083d9e7000048864a083a8e300007c800a,
  0x80013d03bcb8802c080712100238081201c234000780465b00114b503b800782239480024082e19f0000d080040800989001bd88018080354100b8f8801e080396b01cfa4803e080341b001100807c39cbe800420b433c007408008ad002684801c037f5c0042080014b00eee081e89767500508080001f08000972dd201000e081c6a300046c801e212e4800640803daf000de0806cb46138002008017d500a6a8801c0802d49046290803c08021730008b8805c0802ecd03d6a0806c0ae70a100000880ac080004308003d7133b310050080164f015fd08046ba7434001808456fd0000cc80b008004cf003e74800a08031ed0008a080080800b511be230801e395c3c0084080118300ce2480100d2b7c00f80812ec50002fc80060802e37009e90802808003a9011e208030028a4003260800025bf6ee4802a080002f08001af0f5d21000448a9f800140cceb0001c0801d210fa158802608400e10000dc801208023c902ec288154,
  0x6fa530006e08f01e700004480283aeaec00e41453d400180802acd03060c80d8029acc002a26ddf800060b80d4000e08002230990e0801c489b58002c08000c50e09308010192d5000f8537380057cc089c800c00213f802524408e4001838d724001c439e3c00180815b89000d2c801208043e1004248803e08177a70010fc8006098260004608010852f4b1c80320805cdd026570807c025c08001a080a423008ee48094080024b009a14805440e6fc001e08007c312cb28800c0892200038080521f00d610801602b224002415201c00488af5ac00980cea940024080035509099480403e3ebc001408107e70005ec823a23e688038a080551b001b648022080006d08002c5047e81000608000a3080017b1417ed00240809deb00327c802408000610a51a48048083ed010000fc803e0af138001c08013ff0029a0805a08004bd007b9c808a,
  0x4e9ff0002008104890009b080580603c00020080002b08005e7059b0100d6080706300a95c803202c03002d0080014b00f890838e08007b5003414802408024410010a480780800049161bec80540217a4006841773c005408006f7be9d9c80f608000f10b7e90806a080017f0fb724801a0898ca700002880d20810525000154803c080065b04bf64804608000710477c0804a21748c000608002e70213e0801c348678002430d920004208000950800191027985009e084b2e30001a0800a30feac00a2070878000e0232b400420804327008138800c0843aff000170804227595400226b28d800a2080035502fcdc806208005ad152680800c0817d73000b08802408040eb007120800a08a5ac000233f2f800300805d41000ed880e40800fa30010a0822608013072811b481a00804c930370cc801e09d7e1700000881de039c0c022430c4c4002a09b9c0000c0804e2b000db8800a0416640012,
  0x154fa800be052adc0126298a4004aa2c8ca400fc08007db0023c481b8085179900004c800a0f4f50002c08155f5000248805408017e1010b70801c0800175023b68802620d8a4002e01ef90000603c92400bc01d7ac003408019fd0051548078055dac0030080061f949464801a24da2000121c1ef4000c041d74004c02a2c40002080042d0047d880421f414c00700437c4002cc976dc0006080005908000d30b8101008474a9e8022c0800a6f00d56080862f212c00fa08003fb29cfa080ce4b4d7401bc078ea403f00800b9b0029cc8034080064100456c80840802a8b000d14801a080015b018628c004080006b0cf600803008006550026a0803e09fd6400042cd48c001817f3c40012080040926c4d8804e3d7d9c00860804d81002f60800c08252f7000158801e080191501853c804c85113c000e404ab800f4,
  0x2fd78019e04983c01a426660400c810dddc002e045ee800360803f4105c49c801a521db80018080013700cdb880ea087e41f0000a48010080312700a6ec8006080010d056298800808253f7000128809c80b1e00012024a4c0042033a880060b331c800420800053412954800a071520005408045e3000468804ec745bc00f8080afab00238c81180812271002c4c855408005e704235c8024484acc0012310138004c08002ab0104708006080335b01fbe4805c0c08cc00060800283028c0080280801777045270804a08006d90108d480dc023a9c01280800de50276bc8016080004308000a30a0c090012080042500732c80380800aa9010274803a18ac20002608001cf0800515008aad002a0802afb000740801616323c0018080acd900051c80327431800048080202d005a508016dbb57400c00823ea3000a44806c4aba3400740823a47001064801e08023090032a88060,
  0xd45bc000bc082d4c3000058803408001df03e3a0800e0800aed01d92c800a0a6d7000ec691a1800160751bc002473f9a400561700f800b229a354000202ec10006ac70a4c000c6980dc001447fe1c0064139824000c08045f703e34c802c2a0dc40036263bb8003c0327a00006162f5c00a208000fb9605f0804604392c06e00d8a0400c00811b1500091c810602c14800c2020bcc00d60803a31012f78804808001d3a0a658801a09a402b000014802a09193ff000010804c0dc7280018080d96d0001c8800c0800a9f0030f0800619bdec00140800eed228d6480180808e8d000f7c80360800971006b008022080169f00204c806e0abaa0002a080109311622480d80c6d540036c24d30004e02f35c0016c53aa800308b825800f04a2218005a080131906876c802a08002931916a0827c,
  0x801ad70fc1e4800408000c5080015124f83500560fd220000a087a7bb000054800e0a0f90000c08016e100384880065f4f74005209415800664c2b6400060a74900002080020908008c3006e25006402f694003809146c0042080e76b003eb080c60814f8f001ef4803c92a32c004605694000da0800fd3005adc81f21006b801bc082f34d0001308384031e880006083fbc300013c8052150c48002c0b9b60003a099d440030047d9c000e864c70000a69cd2c0032031e680094081559300045080320817f5f00209c8046999ea0000c0801d7b01246880800802bf3001fa8800c0800e95005f30800ac31f8c00420324d800a20adb5c002a080033d25cd40801e0abe94006e08000ef080044f01c7690022208f7400ec08137350022048006062c000082080dea1007a1c804808001330251c480a808000c55e700485b20800ed1035b0880fc,
  0x802ba5000a08809e0802e3300106c80b208017bf1e05288036044f7c00560801ca3009010801c0800fd30cc828801e08004a9004d34800c08014e331527c802640394800de15854c001c08041b7000bdc805a130e30002c1a14480076080f86f00012c8026080007f044000823401a63806668cb69400160813d810011a0800208051a100031c800625eb3000e808005d501e240801441f6f8005808000970897d8800c08097cd009c30808008001c90149b0805807b5a0003229458400040803b21000abc8048092e7400120804d41002100802402f2c800c00800029080011b09f58900360801bd7012bac8030719cdc002608000e508003350717a1000c080184d1fbdd8803003342800369eaa64002e0b32e0007808000f1080010f01b7b101f808000b502a000826a0804f6700042c84b201ee9800c408000470800083c56341002008007b5a2b00080420800c9d025d9c803401fb6c006c43dfac0014,
  0xa03f5d000010806c080055d007b988070080254300256881340803f67000f5081ae080024b0688bc804894359c00a83f159c000edcd10801da0278540358103e24009c08000670e739c8012614f880122080025908002e702404d001e08057e5001f58802e02ba7c0026382330001622aa540062289fc00024084208001804187800d805a7280022080038b84843c8008c0916c0016c51bb8002647f7340022080107900cee8801e080207d0020ac80500804bdd00739c80a80801c0907a57c83528b072800780802911017ad88494064ca000060806899000e24800a1950000048080cf0b00117080de080042501911c801a0ed580003c022da8001c0807039000270801e49af1c001408088850004f4802e0800d13155790809c503ef8002a0803cbf0004a4805c36a0b4003a057e580042063384000208b11190000508004,
  0xaaaac8002608051a700576480841620ec062e08bd6d100001881e6692ab4018c0831bc100087c80080803ea1012fbc803008011c300a604804e8cb3280004161c700024080006d0ee218800c08135d70000f0803208001d300eaec80be08020c3001950802c08018670e75088012080b1b3004874800c050d14006a2e2b880026080025f080028102365d000ab43fa8000208c294002a3d2310000c080020b00cb088040374b680024aceed0000e08497b10003ec8006083a351000068801c0801c8d18ac50810a0801a2f1a43ec802a86d968007208740c0294081f99f00055c80e4086471100007480485be2ec005e900438033e0914cc01247a691c001806e454005008014211cb19c801c1bf45c002429b284001e0803e8103fdf880360804ed7001b9c806e0206b00012080935500139c80400800727009e7c80620802c23000ab8802808068710002288014,
  0x30804001e01e168000c31b9f0000c42c1c8004e13b45c002006310c0076237330000c081937b0005e8802c080204d000b20802408ceafd000058800608006d9404f84803409619db00000c81380801e89000da4800e0bedc8000a7bce1c00360818ccd0003d880080861c800160800eb70031a4805a080022dbce428807a0969a4010008012fd0017348174080065500ca2c803e08002f50ee330815a0db20403540541d40150080083f6144fc802c1c54fc00060b65f000600800a611d4830804e02cecc001e08000590800107075749002808008c30096a8800281c14c00723cf3a00018087ffe10000d0801014fc100014080628d001418804c085063500003080366a91dc000604d89800f00801ca51535e8805a15d0bc001403ca9c00360800a1f0177d0800c080136700390880481e7718000c057eb00004080073702dee88048,
  0x801a17002440806c0fd748004605f7cc000e09ee40003444740800080802a6b0012b88028089077b0000d880300800a75001ba8801402e8100160186db000601ec9f000660808cdd000c6c8044080443f00392c80f4410a9c03c00800cb31a1d7481f421f574009c7bb3240042080032b015ad0803608149b700154c80068ebc88005408001a50800259052af100520801849001f2c800e0807b2b0005b0800a08000e31a8bfc803c030f3c015008001fd9822cc80a408013810060bc802408097d3009e5c801803067c000602f0f8000408006d9009870803c06e4a80050081a85d000f088094080002b08000431825510002089447d000044800608002d707d6e0805407dc980028080050b0049388012080041b0b858480b40e33ac00660800dbd007b308176080326300121c80104abdf406c8053a34000a06cde0001e08008330021fc8090b1336c00320803d33003ee0802e,
  0x90102c001e081da610000a88096080540d009f548002869c78002a8008640028cfab54005c08002697c32a480400f9a1400360827b95000060803202ebc4001c4ac34c0018209c7c00440353d402500800259080064d00627d02305d176c001e01c810004c0801feb001428802a08047390020c4803c0801c33000a2c83540803ec9000a5c800808ddcd700002c802e30e2f800140800449dbc430801010cad0000608066c5001734801e2dff78028403c4000006990944004014817c001a6a9dc00012080179b147d4c80040d1814007885da2400980cc3a401982508c404801110bc00c6023b480010080044504528880180802acd018348801e02d9cc0006157e6000aa6c9104003c0bb6540016023f28003c08064210096f08030080c45500075080ae080241702769c802a08000df016b6080b0,
  0x3738c8012c08000470a56b0801622fca4002a080310906f8d080500a9090002e0237b4005012f7ac036c080b6a5000b3c80101750d40224d979bc000601b448001c142050004e080013352b4448090068184001e096b88005008019cf0011d880ea0864c43000124800c7dc3b4001e0e62300046043e5400a8080051103416481400807e0100113c80c067f21400220800dab003ab080380802d9d038860803008154d5003280801607920c0078080ca750024cc80660822aed0005588030083e2f90000788012083f88700035480249eebe400500801b2f0d38bc804601a820007208008cb0193a4802a080035901f9c8800c03a350002a066e1c00180800bb70613bc80240806c2b0006e4805603d6a805d00800223355618800418bb5000380800119080013906d6c10006080057713f3f4805e16d5f800540800ed10030f0805a0807d1b00795c8024,
  0x800f5300375880100801c3d0008e8802a08b741500002480ec174d3400fc0850fc004885fb94001602aac800ce0e467401540272f4008608041f90022b8801e9ad3cc002808016af021954801a0874b750000288012080099b01960c808205b1a0002418bbf8002608238e5000674801e0800853034a90806a080009509d17c826c0802f8301a0d481ea0a4a30000e0800097316b148048080036d4719bc801ca8ac5c000c08016f7003c0c8036189cd800ae0801a870029948354080268f0021e4811408003d10800557006c85009e033440001eac708c00840806c7700157c804808137a1003c2c800c0217e400460331c8001e267e6400120801271000cd880780bf688003e080082700e0bc804234dd9800164f779c007802c5bc008c18550400c60deaa80118080015d02131880cca63a70003001cb30001e08007f702541c8056,
  0x8004cd01c250802a56eb44000c0a79bc00224954e0000208004550873ac804e08016db0037c0805408005ad008168806a080058f0c810c80540523bc003e17582000ee8aa374039608208e50008e8801209b73e500000c859a08008cb0a9bc08024199968001e08108df0009e4800c08002dd1b3dd480320804d0f0170c08018216a70000a0819ba300069c80060804253001b30809e0254b4000a0800a9f0026a0c00e0cbd5c00120801f1b18dee0802a08017f31a5cdc801208003130266d8801c0f3d5000e60a3c54002490c2e4001e08001f3ce05a0800603f14c001609f45d5000018803e3f9d6c0030080023904b5d4803034a864001208003730126088018080982f00bd688010080d217000408808c4cff60004608026d50d475480e0085b79500014c8030455984001ea4d5080340d711c802c4080015b0584d08002080079d003464801208006df0be9888018,
  0x8009f7013980801a08d4417000014800a08193970006188008040d180004080b0b1001020801a08012310020fc81000fb4540012080011b0269e88014080030125d7e080103805800096090a3d700005480020802f0900b1d0807808abcd30000a080dc080059f006d38822a0800dbd006b14813e0801229002ee8820e080152b0020c48002061eb800be037e24004808005e700552c812045b9c4003c080040f00d3a4807a080049d66b000815408006f70176b8807a0800b1100a6b4802408005170064b4803a0337f800200868a800301e27c80060c3db08001008000b50b0b08803291042400160c739800d80800b8d6025c8801433d540004809fa10008e10e63c000c06a0ec0504080037700621c82b8652524007808065e300051c804e08728800b0042cb800061096340024d344ec0004080283d0a5b4c80261ceb3000240801ea1012718800c,
  0xf43ec00b0a0ada4003c646804003406390c006608031db000ea0803208162b3000a248066249fb000b48c2fe80184125a000012080143b00189c802c082f99300004c801213d020047a0800ffb0013ac805e4b2010002a0802d1d077bec806806c334002e080025108004d50119d10006080020b26f37c802a01f470008a0813811001554807a08016bd011d58805808010c10e57b880480807fc3003b5881dc0b7fd00178080085d003c60801a3e966c001601c680002a237aa40012127ab80038d2ef6800240800bb9038f30806a08005db005dfc800204a8d8000c164d20000404a2c800421c214400120800f531ee8b0800266a214002208000c5054b58803261a2ac056a025e5003e808006f134f3e080120d78ec00560835639000530800a06207c00386fd00c00040800c9d00f5f480320b6ea00010,
  0x81916b00056480620801837049a50800c0804f49014438802a08056e701161481a208127a90001e0837204067400020591f80006276eec0070d1ebb400781e816c006e2a248000640805083000be880140ff010004c08017b91c8318805001d318002a118e4c001e0800ef90c2c18808408002c500814080d004cfe0008005bf60012c08001c90119c88084080158f07d14080b2080015b0341c480561298b00028080011b1f48e08036080095904d124801a08539c300004080100811a4d002b20802aa825ec001e08026ad00093080420800059136b3c83bc022954001c0823783000444834407efec0004086e63f000054807a6b2a78002e0801e3d06255c8018286e2400180800cb50eca24804a080013321f5d8800610000352ad6dcc01e080267b004dc0802831965000963a2c0c0014043844007001c7dc0018080042555770c800e026e900022,
  0x56adb0005447abe8001e03a3bc00080b56fc000a080387d016908801e0800a99083184807e08eccb3000030860008000f12b51508240080038f003ed0800243cedc00a0111384006c083ca0300012c801409f500d0000148048c4b9d4001e2915000016080243d000d2c804a9c0440000c4241180090080236b090518800a08a5ffd000024806833824c002288c4a0003287dc6c000a080892700217880d80801345006a08806e83186c0096080008b072d10800c080555b000a7880cc038c00034c08f537100001881740814ef7001680815608021f10009b4821c08008bf0281ac801a1a4a5800100800acf007e7880260800407053414801e9990400016202014005608034ff00af78802a39d664000c0810c6900016480060806b870007d0805e021b7c0080082ae0f00032c80480800a3d0288948082080015103f1208114080006d090df88144080826f0006f0816e,
  0x900efd00001c81720597d8001808001250dce1880500803a2b0008c880100800e6b027a98800e108e9c00720802d4d03bc3880120800167630344800a08515830000f0803cc415080020681b3800840800d4f005950800401ff98005a080064707368c804887102c0020080009d08003d707f215014208000b526a6c0804e212c7c003e08013eb0057c8800608008e910cad4807808032c90036748052030498015ea943ec05f208019ab099678801201bf0c00320ca5200010081e649000840801a080735700041c80220807a930045788002080316104621c80460800083147be880020877040052080007f08001250396f100562a50e4001c062b5c019a08032150013b88004080010d26de108044d2bb58001e0958940004216834000e0a1a09f000008802a080662900b554801c052f74007204e9d80008085253d0001188018024a280004080097100fd5080b40c18a8000c,
  0x861380010710418003818c63800061c54e400220800511110d48807208006f1075294800208ffc0002806cb10004a08001d3080044501fbf500c606d690002408722d7000038804604d8a402be08006fb03b880800c080013714e668806c04b4b0001208000df080025907a49d0006021960003206247c00ea08085db0033f880547e9f8000a01cf140000834f9900076887cf40048080022d017f34808a62e320035463a1280020a5a0a8002403fad000900801393000f7080c6080092b00e09c802a08070c300035080940594480020081c08006c05681001124aad2c000831e91400d8080022d7b850c8262431e9800060bc3c40012c5917800080a54d8003a584eec00185d75cc002a022770006c1e91080038082335f0001e8801e09aebdf00001c82680802b970483548230,
  0x803be3002fac836e99ee60008a08006f100d0fc800c0800c4100410c800a047fa0008a59c1e40054080199700a14c8092081b68500014080820800c9d001374806c0805d55000d44803808011e70b972c803a080014b08001b7023d0100f6082504f000ffc81b80cfdf40024069c34002e0800c11042900800c08023c901684880440808fc90019a0808ebdf7bc007a0d4750003c08060ad025e98803a080009d080052f026ed500a20801763008ee0806c05d018038a537954006e02621800060800d010033ec80780800b150929fc80300805e7301970c80b20801ead04b7f880fe5baa9400182bb724001802f014002a2a09980030080933d0005d880280800a7f022158806e0800551017e0481cc83394c015623aa98000e2892d4001069744c00fe0800f530010608052020364005a0800f1701fe78805a080008308000c18e7a9d003c1454c401fe080159b16a3a083200d1ba0000c,
  0x82563f000f54801208090410001b080260801d890019dc800c145f54000a097183b0000188080394fb8005a01d77c000a0800083334b90800205912c000c0800e9b04051c80188f353c00900800d4f007214800c08018e5119c74801e08006fb008030800608113390001cc8022080013d080015b00d1a1018e1ef1dc01ec080e8db004e9480ea0a6af800660800a7b00d3548040068f040038080d6a5000c9480b8763a3400360801f9105748080200f94c00318080487902d2f082e608071e10007a480540206dc000e080028300c8808076088d91d00003c802a08001b1233c408002083024002e080ca01006ea08002080014b28d63c802a0806a070029f880282ab7a8003008000ad01d058803c084b0590004208012080011930555c80300800f47019d0480b0776b3c007e08002dd45358080a808067ab00c5f08006dd432c005408001b100c124800a53302800f0021978018c037830005a,
  0x800cbb0ab9b4800815b1ec001013a1fc004e080058f067a108030080002b426030806e092fcc001208003c7017fb08022d7700c00129b8db8026c080169f2eb2b08780d641100090083b45b0000b08040080009708003a9099511001e2ec6bc000c08005a700f474803e0808acb006160803408012b50aced880544e6db0000202fc9c00360800419005ce080102f8500000e08044230278d4801e084d9510002c88028b783280018081be5d000738802c0950f00016351b7c00140806371002d44800a0995ef300001880060816b400180234b4003608001a51ffec0806e7afd9400f0082973100005c80160898c8012c08004b1035e80815604e9fc01320801a23023bb081381000013080002b1c7a0100ae241434009008044ab0005f48216080023314b578816ec168b4004a08c301f0000988066080280300163480362ea330000c08065a1000848801c040b600006,
  0xbaa9e40012080022d080040700bf69000a08000c708001390245f5001203027000660bd72c00028dcbc000060c5c89500000480060f81c8004e0819b97002114801c375dd40014080006502d42480849aedc4003005fc6c001831c82c0058086187100006c801e080048b00319880600800bfb023a188126080287500b5148048080127900149480b00800c8909ccd48070081170d0003e4805a41b7580320025348002a6333340132080013d0c8d20844e0ea8c40014080015b036db4808834a4840024080036d00720c808c0d510c001804ba0c000608012290016108004080ba170001c8802a080661d01e03c802c08490fd00005c806c08036bb000b448034082b3d5000084800608000b308000f10761110018080189d004c80800e05e48c001608147bf000f78808a080657d00c45c822a01ebb0000c08004550800649005f39002440b730000a2a0f6c00020800b1503ed38808e10d70c0060,
  0x80713300655885b80299b800480256c8002c0547700072080193304d854800c095fcd700001c8006087a7e3000028801208007c300259c803c066f14001e3fe9f00016085b58f00021c8078080059500d2b480320800989009650801608001fd011cdc8008256cb4003608251e7000d78806003efa800222935bc004208007b5169680800808023b1073fd08036080fbb700052c8016080016f010fc880c20800edb00ef548016170c2800500bd6c800301fd5780016080044f012264805066263c00e40800a4905065c80341f1c4c00200805ae50007548030d82854001608002bd019c20802608045f5045a9c800a9d8f00001408006ad19f3e8803a065bd4006008042cb000fe480600801d630310ec80f2080959f000700868e080013d35721c803208004c701ec80801608003fd243bc4805a08176a7000120803c0800eb9020f88801e03c0e4006208007f700de5880c608145df00127c8018,
  0x80004720934c802c0800c7317b7fc806c0805111001a8480707a81c400067a7d800018080d29d000150801259f274003008043f90014dc8002080f0d9006728803c0805e570004f080280801f0d04ad008006030a2c000c080033717cdfc801e08001a5110ee0805c57e548008a0800c6100797c807208025e10354b0851c080403f0107c880e4081b343000190805a0df00c033cab64b400282e04c400320802195006fd080066ff8d4004ea1f3180058080006d1215d8801e03492c001e08004191020c0800c9ee39800021e8af4003a04dcd000b60587bc00422047c000041856880006700f44002a0ca03800244171b000b0080076d017c30803a0801a350f17dc804e4930e000120ed8ac001e08206350000c0801808005990196b080380800aa9334f6080480806f9d0171b0801e09c507d00001480fa080001f5acc60803608064c90047c48306,
  0x800b65ac5c5480540800593002dcc8020c9b9a4000a589f080030037cc800029f7f54001c0801edd0583ec800c023ba401b008038a70445148260080f0cb0047cc810804c954001c2b1dcc005a0364c800120800c0b52f8b4804e0803a510004f8800e080315d056e54808e0801655001e6081580506b000f40a195801f226b07401160358e8002e0803a2701c8b4803c27c3cc0006080076d050118802c080015b08003df00c5c1001014a5a0006e029aa4000c02812400060807db7005060802a05f7bc002808008bd0408e480a203e748003206a64c002a080139f004300804e080b9a7005cb480240377540016080006b0654f08012081814300123c82a201c7080154080085f01cc20815208077e10006a48198080061f23a3f48084080733d001874804003e28c001e13fe78006e03553c00ee08013193dd3708168089c54d0000c08012,
  0x24f8a000202008a000220591e400bc08183a1000fd4806a06ed90011082feb00070022e30009c0804603000af8810a080521b008f6c833008002f500c9a4814a085374f000050800a080f48500189c80140800b4714dfd4807c042f24002608006ad2bf5d0802808000efc0cfc081100800c0b00d22080100802db3000780802a03e3ac00240800bb911cdfc8084043b8402880811baf0026f4800e08008cb005ad08010101e50005601bb1400122d2b400016080010738aa8c8068080d01f003cd4801608001cf007c38805a3441e40062087bd010000208022080049d06948c80320800115080085100cdb90028221658049408003d100d40080123560a400de080082106422080a8467bd00034080468b03ac0880a4995920027cba1528001c08003970047108020080161510c130806a1f71240020080af4f00331480b4bf3eb4002e789f78000c260ac000ae,
  0xa45a804600b8d280084081e763000090809008052db0280b0800c1f60f8002c18a8e0000a5c2a04001a08013930b4f288028a6420800680807ded00c758801c36fcc000aa04ea04004e0edc1001600829b3d0000908282087212500005480ba9fdb48000202113c000c32c95c00220803b7b0036a880020800ceb25aef4803caff604001612e55000201ab9300046029e5c000608080650073c8811c04aa80004208017a5000c4480181c22fc007209eb5b500000881e618294400105198ac0044cdf72c0088080232f07b33c80ba0ed7b001680956a00020080658d0014208028088647900009080d406cde8001e0cbabc006aa6f33800149a853001060799d400f2617fc0014a080062f129acc812008013810013b4804e08004bd032870803a082d34900039c800604bf300018,
  0x215b8c001a080010708001671bc3b9402a1beb94005208001c92b3b00805a08006df1b794480080801e49005e9c803c0814261000514803008003d100a3cc810e080b9cb001a08801805d0680034adc0700006080006d08000fbbce0bd001408564c001c080017f08002dd038a85000618000172bc5a88014081b619000970804035f730001e08008bf2f318480680800c8928b76c80ee10001150f1158814c085c651000070815c295f1804060822b110000b4818608005a70047408018081b3fb000bd0802603e0a4006a08004eb015570801a0c3345f000004801e080050b00368080361929440024bec00c0022084bb990000d8806008003b347b938809008abb5f000018805a0cdb24003218feb00036081ef29000aac801608efcd700001880fe7329ac026e4466a0003608011ef0815dc801a3405800048188a5000940800b1b41d6d8800e0b668c002208001cf25e348800211213c0064080068505b19480f2,
  0x801ca300510c803603a3080030ba91680014080189b011da080724cc0b40024292e4400d60a8ca80072080025703ccfc81800678840050ce687c01361684c800d489a3b005580805455009a0080480351d00018d2cec0005a0bc2ac005e1fbdb00050080f9710041b0800ad1bf2c000c08d46f300006c80380801ebb0cca9c8016080029501e0488032080010f35bf948016080062f3992b8800620be6c0062081a73b0000f8802e15836400180503c4005013249400b40823e670005cc80c0094201300001480160801ec501a6e8800c03f630002610c364010c08001b7070e54803e0bb4b000583539a0004829c3100030080010d503bb08014187bf80064080009508002690684c100440e68a8007832e43800ae0822c5b0000ac8340037b6c040e18c1500030080095f03c8708026080d09900025c807c,
  0x811c7700359480323f2c2000c402290800241b0b7000623e3554000c1e27740004537aa4001230f558005c080362300547080d60804f2d00096c801e081c0e100010880860b5fac000c080082703595c8054080028104510c80720800bcb001378800a532c14003c08001b158a964800c080096b00195c803208e286100001080420b282c0004080c2a700624c800e0800f59101e28805208068170058d4802c03829c03600f1ad403422062a8006c082cb07000050805a08634400281c4364005a0800ffd003228803608032cf02726480624a49e800a8080010d0d6fd8800a022074005c0800a8b29123c801608002390069c080240466680030080bb6d001a588054080089b00a1d0801e03b3f4001e50e368000c0821e2f0002a08006bba184001202739000060801bbf002b2c8018080032916d5d480665769a8002606b4640064,
  0x814731000a3c802a08064db000bd8800a0801d2100086480120800167080038b013a1100660801ec701914c801406a6c400f60800c8903e890802e08000e302721c810808267670002dc801e08263b90000d880184a722800020822cc90000a4805e0817761000138805a0802b7b0504fc80720801ad70d4340804204c17c00180805e2100045c80561ac2600006092190f00004480a630a63802460fd5b4020421993c038408002cf2069f4802005ea9c001e0d9030000a080121f0d5a5c80080802dc70278fc80840814e09001c0c80120806403000c20801609c2ac011002a34400280353ac000612b95800b0080243d0121b88076080ef95004644803008005930d193480620800293048848809c0824f5f0000b0806a080006502ad8c802008a91f900004480109a2444001a08ace800180803a8705765880600c03f8000408005cb08523080f208000d3080028d078f15029e080034702a99080fe2653c40388,
  0x23c3000120808a79000d9c8088082d33d000a7480180814bc001a042188006c0802d61000b00814854e61000300801faf15bd30802c04e8f8018c01ffa0065e07e27c002ad091700008084224100008080160800ffb003444802c08013074243cc801c08018d112e91c80200275bc009008013bb002f5c802a0803e410598d08052048f9c00241026cc0084080085d6cb6dc8014080038f095c54802208002c5008130801407b5d800109a61b800980801511000cb880a80926bb700002880349c0a80006e080a1a5000e44802e0802e2d001c388162080116f007a04809c08002a10860ac801442eb9c0036080470f00a8588016080025916c854805a4ad1c800320671d400e21003b001e2084899b0000bc847a1ec74800d8080003b07cbe880180803f3b000c28800cb4640000300a15a0000408116770046988006368c640084024edc0014,
  0x8000ad08000b30d3ba90026080421f005e3c8052091938001208010fd0021cc8020021124002a2c73a000beb74b3c01d6080134f361cb8833a0831f3700027c80904d7c8400aa086e7a7000170807e0800ac100b78c8180bd407c004803134c00d20821703000260802208039250005ac80020800f4f562e08802808000f1029bf88030030738009608066290002f480540c2cdc001a084a60000401a328001a08022910287d4804c0800b5709543c804e1e9a50001208531e500003c808c04cedc008e080095f066e28802a0819939000114808608001a3011528802e0bce1400440802c0900613484c01ce0fc014608218e7000f6883340802ba906cd208008080020b009b30800a037284000808000c108000e90169f500ca0859a3b000048800804922800220806f9d006e34800e0800757035578802e08002d717aa748006080161502fd008048053eb0004408034af02d938801208007bb00b1ac802a,
  0x8045530029cc802208041bf0008a0804e05178c0138ac2f54001208068d700615080023bcbb4000a080062b01bd088032080c9790062e480cc0807af90030a480dc12bcdc020a080210d000e10800808008cb06c44081ea1a724c01620805f350015d8800831c798007247726c0006080127106b558800c080091d05e03080a899854002080801c0909c6308008436720000c080178d020c388066521b94000c080240b0034fc806408004930099e4803c08032f9000504801a06577000a808025ab00362080040811f390028f8801202d12c0066080015d03e0e880300801aa71d18e88122091357b000014828e62783804500802ea5001e088046682cbc00060d4f10003c585d0800320948d4001c08005030073d480840809497002304803008010f101b29480080803e650008d48004237294000602c3d0006c043938002a09c39c0068025ed400a6,
  0x8015f700223480101841c4002a08050e3003330801e080015d08001910eaf6d001e09d5fdf000018800c080004308000fb050a61008608001af0a7b248082176a300006aa243400ae05ad68001e30ce04001a0b08a800c635296c03a804033c04a84fa754000c080bf4d000d2c80480800053521c048012080222b001080800605b77c0002378c50000cbcacb8007e083d6010002a480ac0c4284003e0800eb11dccf880961cfdd4000c080184905e73c801c0902f8b00005480800ea52400460976800018123b70001a08161e70016e4801608960d900003080840803df3001b1880180800107150528805c6800002c2e80ec1860804d95000dfc818a2b42e0003c029268018e080116912d04c840e0801feb00b1d080720a7d44002808088ed003ef480061ee010003ec5324c001607a4d800725a5ae40006080031d63a1b880126b03040008,
  0x8a3750009ca20648005a08003f5366ec4801408f4219000014802a0803f4100054880120803379014cbc8012080857b0102a0801608000250635c48036080202d001e1880d2093bcd900000c81580818ba7000c2c81560365d8019c0801e3d0072f080d4021478006a080010108002230507e5008a080002b08001af09000100a2080006b6547bc800e1252600210080ecdd000f80813208006b900ac0c8046080016f080035f00f031000204bbcc000a08095cf003b888036080122b00465c802c03535c00280301d4002057155c00a01a0e8c046405ece4004608000971788908072080469d00050480321d150800041931400026080963100184c806c083956f0006ec80ac0802ccb0013748018861e640182078cd00016080139f0073448032080003b08000df52ac0100c608003cb09d88c805a08104bf000140801c0806c2b0032b88020080215906a2e8801201ef94001013abd4001e0801a89082968801e086181f00009c8014,
  0x9f8bc40006223028000602ede400ee08000890800097095281006e08704400480850fbf00004480541c9b940480081dd9b0001f4818008011a5003524814a08006fb011798802209e97a500000c805ad457a0000608d257b0000248006c56a480020d2d7a8001c08003cb008bb0801808003df46d5e0801e08001c108006b900bf95005a0801bd7046dd0803c0b4c1800185b7058014408004bd076e008084082a1e70006d8807e02367c004e080002f118c20800e024e5c000c080891b00f1fc804c0785640062360a70000c1166d8007c0814ac1001bc0801a080050980ca1480841af72c01500204ec031c72ba240038959a34003c08001d305349480729ea4600196080162501163480180415440032080281b048820807e080028d111c64800404fcbc001402b2c4004668ea88006c08006df5412f0802a080052f070e3c8074d2dbc40022,
  0x809f7700492c812c0b16e40242080370100e04880661f79fc001c0804043002ba4801a05b0c0006004ff000022402bc4004808052c300666c80309ea9fc005c022aec054a0805aa3000a8080e4080060d00d3388006030c24002aae5cb8002008002bd019478801c124da00036053934000e085d7800240dae90002408003b9003c28801808007610935488010022308004a0672ac003608b238004808ce23f000028812008038c5000478801614e59c00b40801319003534803604cbd800960249cc0146080042d197d5083d808002a10884c080ae0afc34024408000b5080010142bd0d002c10d21c004c080014b00bfac8020081fb3d0002bc80040800b3f023c348054092d07b00000c802a08006650396488084080ae710008a0803c09889800020804dc9002764806a080844f004a1080d22fca9c0018082481b00015c804208000f10313f88002,
  0x80ee090002ac802c0804679001484800c08064c9010a2c801608005030a45508050080394d00079080580800089104640801e080385f0044ac80bc01ac8c030c02626c0220081aa6700020480560800347a6ec9880c00805c09017ae8801c191490000e01a17400be08064430003788060080004908003730b0029003c080014b080025f02460100ce0800f4300540481989a210c00780800b1b01da4480300803eff00058c806445a4340050080202d001c8480040941f4004208137110000f0803c01fe78000e705f5c000464e9cc00a20801f01013dd080360803a5101883480420801025125ca08230080c47300014081ea080863f000654823008003c70197e48004080163d2242448012081ed030004e0801a0307540006080461301d3e0800405bd5800740804d2f00e1d08006045574000a08009350098d0802a0fff6c0024080276b00771c800e54a2880010028158000c080006b0a82a080120c2cc40114,
  0x80771d00086880960281bc0094056b740026080030105dbd880d6080406d00225c80f802a0f401020804aef00674886480cf3e8000404d070000c0801567002388801a0800859006194800a0a8750001223e50c00180800fad011604800c080052700a32c803208019b1000b008040080156516cc80806e08517910000a48018080011b00d75c802e084e1b700004880600801b730a63688122b3f48c03766a8b28001e08000fb2cd8dc8026080078d0069e0800a08004b10032c48006060d80003204c31c000a0d3d28001210fa6400260800fb5014848800a04df1c005c147d5400123c49e8002208d58e1000084812208003b9006aa083880411f0005a05d2f400d208021fb075c488002080004906c8cc8016216c48003e08021dd06e314800a08002650e5668803807b86800c61c012c003476256400e6719eb801441c15c0000a,
  0x80074f05c370801e062e5c006c08012710052bc800e080018d013820803c08069f7005768804c080025f0310b080980804ac50005e0806a03d104009c080018508003b902b9a5004a3fbc000064083308f00013880740800e21060e3080d60800b5d0421a480380800151080062f01067d00220800047295ad08002080019100d5d4806c08d4f4100002c806a32cac00006074f7c00260afbfa90000088028080392f008838803e08055b700ac1c806c08242b90002fc80a009cc9c0032080619d018620800c08010690b0c48808a45b7a40202030ab00188098de000640802e3f065c28804208002e3007224817008bc1d700001c839a080279b022b0080660b56a400203bd7fc00880800be905c094800c08000a70827dc802008090c0006082d94d000280805e080204d00224480420801c5501194080080802a2f0461b0800a0801c09034494802a306588003608308f3000a748018080b2ff0069fc803803a54c004c080de97005c1c800e,
  0x1d2194003cc189b4000e99d19800600800b6f02564880280ade08000c3d7910009c5be828009c08000ef027360801a0800905037eec8022b5b768000647e9ec00260800a570040d0800c0812aaf000b688040ace8e8001a081ed3f00015480d2092ea0001608020fb006e4c8006659ec8004203671400320800e3b044b0081da08049e100094480040800a990ed354801a080092f4dfe3080180801f9d0573e08082080399500732c802a080089b16cab8803c080acd90005d0801e08004697827fc80e0081400b00073480280802c81000534802c02464c0034080836f001134801208025810064e080124b0564000e0829b31000b2080640800d2b159fa8801a0810583000e24805a08002f942fc70830c080040708005e7007cd9025c080930b0007e080360804fa5007d9480540800b930023ac802a0800685004b188012080010711930480620ea0100004059568005a084473500020480aa080013300f3408058,
  0x8007130068cc80784d0cb4001e08008710083b080220b8e3c00181b5b74007e0800a6120cfa080180cfcf0001208002690b54648008084b3ad00011c800a085a6c5000048805c08089510108b08072080597b00473c8046ad4c00003808001c10262f0801c04ef18009c2f44e0006008009d901d2e0814408004271f54f88024080035b5ceef080b6057884040608057ef0065e8806c194c40001208000fb19326c801402296c00360800f43013798801203c8840084080044910bcac808a080013d0472e8805408c2b63000020809632aa04001808000d313c06481900d2e94010408011d723a034816e7323400010080033b007da080a21a012400087292b4004608014b705c1c080180876963000150802c080ff65003998809c1e628000400800869087900807e08000c1080011909d1f5000e03687800160afd3405cc080300d002f8c802e080d6bd000ca880120817bcf0000fc800c,
  0x2a7b28003a50133c001a03ea50003cb16268006012405802ac29ba00000a04edec002c0805e3100028c80360bc1680016a584240008070c540016080071f01fbc08026080927d001d5480fa080004308000650a218100840504780410dd5b38006c080388f000580800ad0d5ec006c08000bf02f724801e103038001810000df1ad048801808006d9007cf8800c08004930522608078100004320cb5080020800b2d0777c480581000191116ebc80aa0833427000398801c24f4b0004208000fb04b0e48018080bb4b000144800206d2b801b001e698026a52114c000a0850d490002d0800e08045c700ea4480040800c6d1d55cc803c13bbdc00422fa270001e18f1d4004e08008bd2a958880324758d4001001f974004208021b5003810809c08001fd0cc85880320813b1d001ff484d23dbbd0012808001d300e1a0800416e228006e,
  0x80106900298c805a080009508000ef1e4cc1004008000c5103a40810e088843b000084807815a68c0038080019904d23c801c08001a5d8e55cc07a080056508008210029f9005e4483bc002a01b648002a080047f021a14807402e51c001695dc600134081097900096880c408002cf01611080180cbd000038455350001808027d10072e08006020d04000408036e9017ed480de0800097080011903ec11002cb26f180028080006102f89880505463080042080bcd50097f480167d9b9800120800095080016103f69d00020801d690020f0802e08023dd112eb48038a6de9c0018085f5670000d48004031f1400300b39ac01340801d23094b1c844e086fc3d000078802a0800de700ba3c806008010c00720800449006ab0800c155118005a0971c401f2080c1e7000de0810e08073bd012aec800259e6c00040080046302f34080b608002a500f5b4802a080160900890080300806b57009ce0803603338c007e,
  0x27224c0024080094d02663c806404575c009c02f0f400180800e9b025344800c086458300003c803e0821f190001a88058080112d00b56880847f6050026a067df405340b9ebc0204080004908000b30bb6bd003c01c95c001e0802cb70020b8800e06b63c0034194d0c004e05adf8002008072950046a880180cd8b80054080040f0075e08024080188f000ba8800c028b40000c0847e800340b79c00014a348a8003ca1ace000120bafdc0042082d48500095880060800eb100106480280804a57029d84804a4209380084057f8000544e7b9800060800e173515ec800c085fa6d00025480160a033800420802d89003ffc8018080015108001c109015d002408013d9044034815252797800ac027150024e0800a7b219fbc845a08006b9009e4080120806cb300042c80505afc3400060a5fd0002808031d50004e080204348600036,
  0x13f3ac00163b2e000054cbe7b800cc711cc0015e08016d300128c8024dc816c0012a41e78000c24fc8000dc1814e80044a36340003c0afa4800280c3df800fc03be8000060803341003e1c804e08058730005b880e60fd94c0018c6eb94008e7d004000502f77a004660800fb30a143c8014619a54000a080d98b005a788030089d307000048802408000ef0ea6308062081e007000c2c81aa080045501a1e8800403bc7002f006d85000300800f0d029290801c0800071080010d0d56d9001808003df0800515007ab90006daca3c00b4080a24d004434800c15fe1c00440909d4002a080004f4b4540802a08028f7042854800460c834009c03d1c4011c0824b8d000094802e080089f0043988054407610003e0800ec300fdac8070080021d00da7c801208850730000f0810e080002f12422480120800371007a7080060800b1b00c3548008,
  0x910ccc01a4080422301227482640403e4012454dcd400120800af300393080320800829016db480a806ce0c006008b3aeb0000ac80b208005fb002c2880da080013919b02c805a0c2510001808051d301a1208064084216d000048805a0801a69035a3c801418394c0018081ea5700043c800cc5761400222800003b4e81080cc08005cf02b578802a08043f100dd04806c374634017408008cb491a9c80200b7e2400e208002cf0c7e0080b056602007a4043aa800300820ed30012c8801604752c0048080684d0021e4800815f5cc002217c148003006d878002608009253e263c802a023038002a08005813b3ac4803c0c0eded000004800a04e378008a0801541008db48020082a2710000d4801807c77400520800dbd7eefa080080800347024470801e08000efb8c1fc80187fa8e4000a08006d9030690801e08052db00e8a4803053988c00260dba28001e,
  0x8004e12bd7b8826e01d994012806d27c00540bfbac001c086fdc000c0befbc009009bd3c004a08000a308004eb035ea1000a167c1c0024180000d85d4848002db2180001201b46c00220800f6b0d246880200b2e66d00000880040803a150012f08060080047f041bb0806c080143b0a55588038080048100dd9880dc424a100122,
]

theorem S0 : RSFrame.seg 52999962000000 52999962997472 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500411145500100451404454100450400011055440555550410410100004454010140110514011414514000415454415501014554541055555414555455554555550554415555455155555454515555550555555555554511555555555555555555555555555555555555555555555555555555555455555515555555555555555555555555555555555551555555555551555555515555555555555555555555555515515555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555515555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999961991808 0x0 D0 7615 = true := by decide +kernel

theorem F : RSFrame.finOK 52999962000000 52999963000000 52999962997472 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500411145500100451404454100450400011055440555550410410100004454010140110514011414514000415454415501014554541055555414555455554555550554415555455155555454515555550555555555554511555555555555555555555555555555555555555555555555555555555455555515555555555555555555555555555555555551555555555551555555515555555555555555555555555515515555555555555555455555555555555555555555555555555555551555555555555555555555555555555555555555515555555555555555555555455555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999962 * 1000000 ≤ n → n < 52999963 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999962000000 52999961991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999962 <= b) (hhi : b < 52999963) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999962 52999963 RSData.cov b hb hlo hhi
