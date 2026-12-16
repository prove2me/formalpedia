-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999929
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:18.000566+00:00
-- url     : https://prove2.me/submissions/ccc083b4-0bae-4df5-9256-4e71a6c82833

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999929. Every even n in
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
  0x4642800ae086e1b50001bc804408003b3089a1c80720818253001750801c0800241039d38808408007e17e6c30804e086890f00002481d408028d50082148468080044524a40480420370f8009e3a57cc00060800c8901de90802211fe5c001ec9d11000140810c4b0003c8802e1a1eac00183607bc002008000bf01431480120548480028080051116a71880e68ccee40024080615700604c802207851000200801c130baad08022b82ec4007a0801f7501fbf880540803cf100af308078080fceb003c2080240802c5901376880c008207550003b8804206a91c005a925be0005e07ed5c00120807f430021c080da3bbe140022059e08007894de0800320aa944000a08005b300d4a0806c0800f952050f880020839ccd0000ac806a08091bb0015f08020080b893001270804601f89c00ae08004cd0800551003739004a0800943014ca48006080ef27000338806008002bd2690089618,
  0x8137e70003fc826608013f33852e0804c81d4b8005c08001b7011770801c08be501000078814008a2ccd000028807c0a04a00018082356f001230802c0801ef70026688028084dbc70001388002080e8e1003104804c8a3d74003208012bf016058809a048ccc0068080ace70090dc805e51cd98009c0813e8f0032d080de6139ec000203fb30002a03f794001822f7bc005a0ad27ad0000088054060a7000780800bcb00670080de0805c330031b48094080023b34a8ec818808078a1002f74828e082fc930004d0837e08013810375ec800608025d9001b38806408000b31181a080960207fc000c7c7694006603837000060364bc002a0552300020080266500d970803a0800407007044800209b4680076086c98b00003c801408187ed0001f4800c0801a9301ac6c80100801b4f00b304800c1806b400480ca32c006608180950003d8806208d2c3700007480120807fc9000d7081fc,
  0x8db7c03840800377076b848110038354001808030c705219c80240462740040329b2c001e0801b6b0e3d48807a062354002a080005304e3a0807008000651ff200802603e09c0010080ace1001b3c80140800269053294800c01aeb4001c6f53dc006e0806faf01b1408054424ee8000a08133d900033c8078b1b3dc004248bc10021c0808dd9002e38816228494c001a08096d1001160852c24b568005c080b3e30012d0803030c2f0000601f04c006008059b30002b48006068d08001e08013910029a4800a08006cd6b2a88802c2ffa50007803c700002224699c004a08009a308b1f8806c08000250b58b080340800e87030ac88092592da400dc080cfb500039c802a08020c31250e8803e0800a1305dc94802a0800b9b01730880ba072484002a0800455009320810c539c8800b40801da70010e08018087f2110000308050080008b08002d701c5d101d2,
  0x800233015cb4809c080de29004fbc803858be9c0030028a2400281404cc005c1cbd8400588d68ac01384ff3ec0092080025700a19080480644c0015408005db0aa538805643d9d403d80de62c004e0800347098260804008006fd0049e081f208001cf0e48c4800c3000003547adc802608017632a7888803a08d41400d208002330a9740801833f930000608048a1000c6c800c5b88f400e408011690f6c0c806c080223900d62c809c0ca0a4006e08000d31617e8802e57d884000c1e60fc006c08002ab0098948044031534002421d484004c102444002c080349d019ff4801007245c0008080023900653c804caa927400320263800018102b90003408003590047b880500805db9019348827a076af4009c648ffc021c080fe9f002454809e3d1258002a811bf4001808facd90000348030332d1400a0,
  0x3991800440803aa90051b080180801ac900214080a008010a3040680801408037490019188012071854001288b5b0000c08013ff02c588803608045f7001214803c2d263c000aa9ef0000247a41080030a19628004a08001e705b46c807e0e1d58033008003a900423880e208130990003fc80680802ec3001984802808008db0054e4804a0855aa70000b080825197a40018080183700141c80b69df550007c02b158005647186c00a009464b300000c81080d2d14015812656c003a4e4ff8000e09c49c000a03f948001a0800ddb01372c807608103bb005388807e0800a930156b48230080463d01bbb48178080087100daac80f03f7c44003208000b5080017b018ad9003c08789490000a080301f6480001608008f522392c80320223d000e40809a8b00ecd8800a08003590064a4800e12122800580800065363eb880aa04afec00481d650400a0,
  0x11ff7c0344355d0c00100858c3100003c800c0812515001b3c801429bc94000608018a710abd8802e08043570044dc80ba08024cd002f58801808197750004c8805008011d10019b8805a32528c004203da90001e852424000a08004074480e08008c40330009a02901c0014082951b0000ac83a8080050903e3d48066bf62880028080051b00a57880846b28c001d611eb740198080042d018704815405d2dc007206c6a8001808001c1075798804aa8dc3c004e080f38b0001188012dd428c000c081131d0000dc803c0803eb900baf4802208042230027008012080994700036c80740802fdb000ae4805208001913419d0807a0800b514c630c80521192f80036084c7d10000cc80063c204000ea086c3401560fdd4003b002a4a00004472a280050080c5090009f88088119c880272088fcc01dea25d18000e08102230003f4803a,
  0x8046a90007bc8026208360005e024834002a1dfbb0001410edd801a40800aa90246a080ae083c62b00004c813c08000d308000e30391bd01da1b32b80018080230b001a28801a8c3cbc000a080063d021ae080740b04267000008800a01ca9400440b315c002408039ef00259c800c0800eb700e36c800a21eb980032080e6110002bc801c0800239009dd4803608005a72d08a08056080052f2b976c80828ea6d000c008001e7039d5081b0080206301d130801ac5de3c0034082388d00012c83d408b4cd100001480665cc3c000a20800c310432f4802407402c003008005810e01d4800a0806b41000540804a16eb8c00dcb127240002080e61b002cf080580800ef9138540803e08b06c9000034803608006557b7978805e04fc8c00840803517001df480060805449000618803210d254004008000fb08002810842ad001a08017bf0264d080e843836003260828dab0000ac80be0801279159108810e,
  0x902ae500001c816e080013d40f4208040080010d080017f0469e10030072b40004202d5c4005408013d50029dc801e1fd2080006072d7400200801ec500ccec8034371a0c0026201bd800040802af1003990800e0800923008abc8066149d08005808035c300391884da08002bd07cc2c800e07ead8001015ed48003208020b90904fc800c35dfc4000608009c700ee40802a0800d8b078b2c80a8080022d080035501970d002208000e93fd4e88012080115f00335480f82575840064062004012608000a7080022302bcb1021e0825040028080019901389c8036019e4800fe1c09dc00fa0ce7d8002608016e5000b54800c080136d016cdc80f6024c58007e0894a5900005c807c0801381002acc8006080038f40cde8802408001a5011df0c06244869c001002d72c0006c72cc0003ea68e44003a08131150002d0813a080340f00070482fe069d2000441afdb80016,
  0x8011ef073de4804808030df001c34807808000c501fdec807c3b83a4004e0800101021df88056970d8c0024241fc4008a08012791b8020803c1abb38002808015c52998f8808a08436330003fc80b608040210039b880168ffd0c000e6058d000ca7c626c0002080128f1464e880a8080015ddd1418800403e0a000424783bc021225181800ccb862a001da2f6b7c029e0201f0000e0800bb765b3948016cc3df8009c0b51d00036025a7c001208011a10a87e080660801003003d74804214ca3000140819579001838800408007ed019860803c080317305d8e8805608001a365faa480a869770c00460816165001f2080909288c0001a0801c2d01003c80ca08002e703e7d880ea081101500018c804449fb3400e808008f500ee44808a440808009c0800049916800801a04079c01980b3ee4006005960c0082080033b01e3a882ae,
  0x80e851002eac803c496b7c01860800923003448818c08002d708004270170c1007608001a50f4ee4800650f14800380802ed300467880940813fff002eb0810e02948400fc0809991007b0c815624f4b001d628cda4001c144f24003c0800305011cc480180800c11007dac8026335528003a087134d00003c800e0800a99004f58803003dbe80094033180000ca8b2c80006080628300032480de485760002608031db001264802a7fa30000404c48800038912170000c080085d001bb881186f5118001220a33c00261024180010a74f4800060800aed0121ec80860eeae001a2085b9cf00026480c005645400360801c4501a49080840b9b6800fe036214008a0ff24800ee12fe1c005c0808641001114819c02472c033c080006b08001c10324cd001a0807735007820800a080715900219c8078080123106c99c800e080c86b0019c08042,
  0x80601100129080262eea3c001c0800b0301b09c803e1a6f30007808031f7010ea0800a08000490b23a4802c097594009a0802209009e4080b00800f6b374b60801e063b74005a08001df29bd9081482f0d6000f0039c00006202650c00040c9ce400320801d1b007cf081180802b31010da08038022b50001c0800e570b75b8806803885801f62b3cec00f6080121f024f90823a0801bd90a1acc804e08000f11fb9c080208b9c00003adc0b9c005c080076d11f7c4800c3a584400105cdbac00c0861834006808024df002e34804e09eca1f00001080160801279012e7c80562bb128000c08000e50800257035bc100fc9c077800600d4dc802b6089bd1900008480780801619000c8480781dd62400087f9e5c00669d2220003c0804b65012478802e07e2340008080721900037480a0b9a0240042084a7fb0000a8800e055cc40060,
  0x36aa7801800801e07003cf880a00800515243fa880c2080150501271c80160271f8003c0d8120000e08070a500104c801008053870228548042080004f109320801260405c00200807ef700058c8022afe4f807b613f7c4003208000e508002e30121a900060246ec0100080051b00a6a4800833f2ec00420804291013ca8805808006fb0027a880500800e09001598801c080050b76a7008008089b147000070802a08002770085fc800a080026900bfb8803e08396df00045480100801ab9000d44802408001371b5bbc809c08000a308000d31762a5000e7a3990002e1da81c003e080f9b90001588024084fe290003b0804c0af30800381c35b8005808001f308a97884f23540cc008a08000e308002830547810240172e0001140806f7d000228815c08000ef080013d3a2ba1003804057000100800649044f10804a6724b400660803f5f052f3080182b8700001808000c5080049d01d051000c0a007800120800dab0021148022,
  0xb52df400402a159c00ec12f304023e0c94b0035c08002cf0237888180156488000408039a1001a7080200312500022080134f002214801a0801db7001d18804c2a71a000c0080078b7394a0801a080a27900055c80100802fdb00822c801a085a5d500011880284e5c2800bc04a1b0002a080017b00d69c805240e0d80056080060d128b0480aeb5463000ca0976117000024802408001330800137024c8500860b4008019608004cd0107ac82460801697008970807808011f50cffc08006080156b00b5ec810e022cc8000c0800e274ec000801408000610f7558805802b03800204a2a680066395cfc000c049de40042029180004608001c1046bcc806e08106510001b880ee08101810001448386207bf0002a106e34003a080c8f9001428800e080047f00842c80880eab64000e07aaa0001208009d9002464803008018df0011bc80a80807d8f0001fc8042,
  0x80011908005cf011da9006e080092b0075648016080138b053250801408158ed001838806408048f70012c08032080078d00445c810808001071c699c80be0d0350017608049b504565c81a808473f500006c800651ca6801f8080006d03c67880c8bd3c68023202c43c001407a5c400c4076ee4005403590400260800a3d003080801208004070184fc801810e674002e09a6500062080de410002248046080080f0064808050080eea30003e0800c1fbe18001cb6a9f00006024114007e0de28801342805e002d008006d31e058080cc0800e71001ef88148080076d0278588050198f980004046b300012080b11d002dfc800c080008308005db03dd7d0044080139d003ddc802e103d70000c0684480018051948008a08010fd0a722c80021000025b386f0801806640000822058e4000ecc6ce0003408122e70008b8805a05c1e4012008006112fe1dc8080,
  0x80fdb70002ac802a77b8c00086036d4c007c0800b23b4d9148006180000b184ef0801e080076d0ebe548026080f01f000b08803408003fdd1d9c080bc01b90800a008000670320b88002042ea401d4755bc400961375d0003ad4c1b4031409d05400f40801ddb001104803c09d6ef300000c806608040b10003a8800607ba5c0072b57f28007208000ad074e2c80f0080188f0025ec807abaff40000c0800cc7009428803a08000bf08001f304536d003c6dc284005a08024170145c88026084559300007c802408005cf02c354801808247a90001b480705af834002608000c13336b8807e08014cb0035a480420806fb500075880640802c87000a508050084d7fd0002308034080eb31005bc8811a01b99c0038096ed03000014807804b62c0342042bf00006060bbc00be5c875802a01258c8000208059890002d4802808002d7080037701302d002608533b10001288058096bb80030,
  0x801085004c80807e460af400020801b3100578080644dd438001802d048003206292400283dc29c0018080108700564c80480294b4002a08041b7054e40800c3ea4c8010a08042f1000fdc808e0801f8500112880e401f5900102bf8fbc037408005b30080148030080085f00788c8004080af27003f6c80e61005d0032e08014e7063f5480060464e8003208043a50035cc8030080387d04cd5c8024082bffd000124803408630cd0001a48036283038005a080a85500027c8068053374000a046e90001408002dd07f808801608007c9013704809619b450003c096078000e08102f5000c34805ea1322000981e767001e00804ed701b4908130080169f011f70846a395d5c00960802501000bb0801c025cc800b00801da50030588046038fdc002a08004d500c198803e305144000c12a7fc00181eff44009a08098f900eee08006,
  0x80259d0014948042080033500bca08002083cfb300008c802862064c00302b152c000c04cc5c008a080001d0a218081b208dca1500001c817a08001cd02d98881020e27bc0016080164f30d2488036a79eec001a025d78010208002f9080078b004bc5006a08006b900318080560b3b640028065784004808001cd08003a90136ed009e08007e12ed4e88082024b1c018e15db9800220800287762024801404d68c001608000ad163e008030080149f0154e080380e09b0001601a70c008008030d7000b9c805e08105670042788078081ee53001728803c080071f01b660809c08023ef0050e881380801dd70007f88014602e30007879ebe0037e0804e95001e748060080044f00df0c82aa9b2bf0007e08004d50424a4804a06c88000120a6d2401b60965c7d0000108010b9a9f0001e0803f8b00aee480260808df5000b38804204ae3c00166fa6f800029690dc000a,
  0x82b37300007880c608826c30000548018080245f009294801208000d30416b8802c0ce6c0002862b050007408096650009888156080236b00752c80ee08009250151808156080027728587c8078080040708d03c8026030f980090081c0fd000148801c0d914001389f90f001d4080357d0024a8823a3fe334000808003a107376c80462613a8003c0802fcf05ffa0802c08001af020f188072060664006404babc000e20b8800016a7c3f4001808006f1c2877c805c41baa4002a173cd800d8085bd59000058800a2e3e24005024079c003c085cfcf0000ec825212e2780120080020b008368853a080157d04ed6c812c45706c000a70c338000c0800049993ea0804808000c1d27410801e0807d03002acc806c02ccf40002021268001c10c980003c080033d016e18805a080103d17997c803e024ad8006a0803635000eac800211e900008e,
  0x800871002c78849001bb280246c8e9a400080b1694002e0800095071e2080a20ab05400149e50ac0054082f5a5000a54801012834c0032080169f0101f880040849e83000180801226d29400442cd6ac001e080007160de988034080464304a19080262a4c0c002a6a4fb0003438a588008a08011a507e1a48044058a8400b80f65c4001e06b9a00080083e9d70002e0807e2855e40016080035500c558800c784e6000c00801e17007860801a0803a3106c14c82160801c33001b408082080163d0435248608098d4c00280850bcf0000848002467968005218129c005a080132d147600800608112210001148050080121d02bd84802802fd6c005a0800c5f8ffc10800e0803c85008054803c08006a31bcf8c8064081257d0000e4801e080413f0017b8803008010b1011508806c51ee80000c0c4608002c0800cb3008f90802470ece80028,
  0xc4b7400ae087b0ef0001a0832a55de0c0012077d5800760801085000eac8084103fec000c080028302b1f4800810327c001c2ba1cc00140806781007eec8004080158f00174c80f002a5f4000c028374001e08001b702079080c808062530049a080580565500038c21a400004080285b00073880560800883001d4480ac0802681006fcc800c1c57ec004e3eaa8000d40810b5b0002d8854c0496c003c0545b40000a02a12c000c0800edb02745c80262067f800100575e8008a12c054004808030a900e91c8014c050240010137e8c000c99c54c003e080063d008f18801e1ae9b400106757140048080403f05ca0c8024149c1c001e0813d05000a38805c58a4800018044e700010080c3170002d0802c08027350053d8808808063f50015188002080085d0b0744819c08683090000248024618b7c0086,
  0x80092b4573148038154d240058080969d0001d4803808051890021c4817e080010703e8c880fe0809409010de480c60804e91013a00802a43372400d00272ac01700eedcc05042a91b4000a0809c2f0056d0800e0800d69060ba4805208136db003570805c0801693001da8804c08000b30b4300802c080888001208011471d699c801c05577c000c46943400540800067034c44808a082d2a700010880c8080588d0142b880c008252950005988028021be8002601a74c00700620dc00089653ec002e0866bc30001808018080467903e430801a0801d5d0522dc808408037f100367480360807faf0027e88036080cb170042d480520803f6503fd68802a0b0544006006542400240803df300b5448024080094f00783c800e01e458004c141540001e080161902088c803001e84c0066cf5418000c0800f6b0024c0812c0923c5300001881ca13865c02b008182c9001df4817c,
  0x6e13c000600806ebf004c8080089015d00006043e5c00188efc9400d285f4f0000c08014710093988082080055d002d9c8054031fa400020800c9101911880a808001cd0238d88016114e6401b2080687100030881c84d4ce800dc057c6001400d3220000c0800c6d0375988058c138d80030080023b0202c8805408020a10bd4508014031bf80066b2d21c00120803701003ce88076b9f85c001e08056ad01f95080120800f2528b06c803229427802c2057d7400feb4df2802140801ac90540608054084f6bd00037882b808d65130000788032035d2c0012040340000a08004eb1764b480c80807d4d006b148042080045d006da88006079b1c000c08ad34700001c802e080095501e9a88042089a3bb000054801808002091ad294801e09109ed000018801e1b2fdc00200259f4007808048b9030994801c0805c750128ac8014080ff85000f2c8064,
  0x435740552055798029a034d8c001c08007c900c744803c080052f00c45c80360805c0f00bda880840800125080023905d1e10044253b8800d825007800420bb78400045be174001e2782e000200869e270000a0801e02074c00160805d050213788006080321704757480020349b8000a08466f300003c804a080aee5000340802e0801a11002b5c803210360000700800a8100702080c608d4f8300003c8020047b7c00b208511000623e674c000a080377502f3b880ba0808d0d0066fc81e6080017b16ce48800e05cc4406d00bee3c005c080048b00fcbc805a0802cb7030f70800a08022e10183e4801808003b3011c34805419fc5c000e215918004201e52c0016c3b92800080800083032df880221cf2fc0012080062300d9808008083d10b0000b080180800c5f0262c080a808052150266b0801e91111c001608971db000018801e080669b020ebc8006,
  0x800823002b20805c0803a15000508804c0800bfb0064b081e008f910000211ee14001e27d3f0002a0800fef09e1bc803002948c008202e9c8006208084ef003b148078199a5c004808016f900aa3c8018080d4e1001bd4800a047970003001aeb000aa080f5510006dc812c0812889001abc8064080031301fcec80c628005001b008000ad017df085d0111cf0003602b11c00560800e270088188064080029305f19080180839667000060800e080028100eabc800c0800425005b5480360800167015f808022081c8f50002c4800e083e9870003a0804e125ee400fc041f2c000cd69a7400040c9d14000208004c70b6198805e116cc40036caa640000e3e884c0066523f58000a0597fc0014066f7c004002601c0032277e980006080013d04783480a801f2bc0066021fd0003c080041901a03880b808c8680086,
  0x8befdc007804d284001808016d90fdd44803a087f5dd00016880780806ddb0006188084164bb000060a07c40084746c4c003e0801e4f04e8c08058080001f0800035da2231008a0800d853e1ec4809806cbec0066867500043608058730003fc8158036994001222634000a803ab10006c0443c8000a080015b0225cc8024080083309e8d4805a0850e2500010880ba080003b080009d12215540840806fd700af2c80380de49c00840802479055ab480b4080257300530c80161b2d0001400c8480003a0801a210014648002071f3800424afd4c00be1532e80054080003d03bd60808c0769b800306a1af8001c0804429003d50801e101f0400540802e01007704804208007db00295881265b6adc03bc08057b50135bc8040d51494001208018eb11e860806c1b52680002a8ce9c006c081091b000e148024080041b0058dc80720801253000d008070,
  0x800c61008410801008000430a54b0840a046cac02da08031b1000738807208015bb01481480320363e0004606675c003808052c900aa6c800405631c00180800f95217524802ad91418005a09ed2bb00000c802601cdd8002a1b283c002808005c902193c802608007cd0184d880301dfb28002a0801ec701d1348010080069d002cf4804a084364b000440803021dd60004008728a10000608056080d5c70002e4808a087c5d100002080220803fcd003edc8026080050908b1f0836a09fb7c0030082cba3000234805c0807bfd00034c80247be0440012080044f007c588082100001d08000471788b5023a0803d1b025740831208027b3006ef480601c488c00a20803bcb0065288024091fc57000030802a08000350ab93c800208070790008f8801e73b254001c0801d5d020364803208001a50b2ca0807208082f90004cc801e08005b3c45080803c091628004c08004c1003cf0803e362ef4004e0801391081e98813e,
  0x802519010a408008672b3000060cc9bc00d6080364d000828800e6dbb0c000a0807c3100040880120828a1d0003fc805a08040310031b0809e0800fa30040cc80a208017230ef29081980847015000040820a40135c04680482bc008808061c7000fe480da08005950213c8801c03066000300436800014bc8648000608043ed040a14801c03e93400060997f8002a08066b9000654802602fe780004059fa0002a080694700042c804e08018fd0c70508024080327501f7288048061d28006608002c50110c4817c3d3bac002a07078000221320240024084a9e100006c800e0801de10007e880420802e0303e45c805408e3f40040094610b00000c803008006bbc8a03c806c0801613001a1c8002080009d04367080220802231004d4c80060802a2f0677a0802c0c04480010665aa800b4022740006e0801f39036754806608005c905fdf880ee08005cb16e3248176,
  0x45418001208013d9003824802e2bf39800c80237e8058e08003a9005d5c80a21a02d800160800c9d5bed2c801408003b954df64801e0800eef00f5a88058d2517800620f139c003a0786f000a2b84ebc01880f992c001208104ad001ce88040249e28000609278400300abb3400484e9774001208108eb001f9880782ae6e8001e080d1d7001bb4801a08012df40f8e8805a03f6bc00c40801fa5034fbc805407b09c001e0815bff000f488014613e50002e080015d00cd148072080036d0800859004711010e024684029aa2864000801addc0006008136b1000380800a01dfdc002c08001d3080044301bdcd000c40fed4003a03c858001e0800fb5013e9c816a05cf08031063ce58001a0801565008f5c803408006d90235a4801a68475800a00800425105318802c6d4530001008025e10170d0800e08035bf006c64803a,
  0x8000e5404d0c801e42a3980044080022301b35080127df56c001e8cd5500028080022d00d38080f602c4cc00d8215124025a08004cf40c43080460804ea10005c48008087562300017c801281c610006607b3a40036080396b004dd8801c04950000260801e3d0636dc80581b65dc01aa01cd700102080007f3c203480260236e0014e08128dd0001bc80cc080555b02228480361b12c0007401c25800420399340054053b94001e7a85700028082be190000608126080051b06b34c837a11e7e0001236ad4400228f3898006c08003c700786080b03498400006b8e17c0036080064102b0d8801e01ac4400460801af30b4c00801a18cb5c004208098810010b880300809e8100134880be036da4001e085c2f9000030800694fbe4001a08b662900005080ac08266230000d880d80802af100079880060800b8902c9948032,
  0x8065530114908014047158000c0fad50003c020978004c080082786f280803641d06c002025f87c005a08001070237a0801c080c8db000228800c080b4e50001b0805008002bd0082d080640800419009318807813c4e800aa0850a8f00003480220804327009c6080726e9d540012107e0800c60a89b40180080016f013c7480a20800a8509caf8806e11c0e40004031c5c00e67cbf58019c080472f04632082280801a03006e10821e0814cfb0000c48006354e68002209ea5a100000c801208000970800335022261000219ad7c000621bdd000ae080087100c62c8028080017b020ab4801a1d8df0001e23b50400540800c951512448046080128f01ddc08038116c50003cb40fc8001e08004a301061c802a1000d8002e081210f0006b482d00810a6f000684801a08018a70977f88018080253d063e18803c0ef57000ea08022850011cc80e8b385b4006c,
  0x8001e70369d880440b86a000a8080ece900247080a21ae3fc008208007cd0040388108067ba8002c0815401000220800c080181d002648802a0806ff100040c801e0806efb013ef8802a0801b6b106664802eda9148007a05098400240804b0d00034c8066421a80003409873a900001882600818b29000b68801237a174004208031d500e410809a08272fb0001148024097956d00000c803808002ab73666c82a6080864d0147b8806002eef8001256bfc4000a08001fd94068080425531dc00140c955c000c08007b501e85c80dc11cc7c019e5483580018080002f08000891b6e8900020813ddb00062c803a08858dd0000608068080025f0182f0800a080091d2aa7dc8008180000b080002516b28d00b202e0080038229d980004020130000c03b538002a0803991037f2c80d8080817d0003e480500809faf002f24800c080113902d6f4851662ddf0015c080d7db0003e8800a091b04b00003c805a,
  0x86c263000084801ad27bb80046081627d0004148026081e92f0005e08076082505500012c80ae08a9cb5000018805408005990d8750803c0806109012be8803c0804625044dc080ea0802cad0bb6bc801a0d3ef80138080056500e998803a080944b0039b4815812ed4400a0066c6c000208049b5040520802208005f30898748006081f5dd00009080060800773002d3c801eb42328000c087d69b000030807e4a0ae400a25f9f10002ac1a9c4000c08560990001bc800e080036d46a49880241db060001008000e378000080080342d0000a080280700f894800c0831b8f0004ec80720803167015c60801e080ba0700825c806e1e79280040080161b002478805a1181ac003607b168000ccb7ab0004e0800aa907f884805a080111500aec083e60801b4f016684803a08003b904db80802c01cca8001c0800167080022d0361510012098f64026405418c00da0807a11000cb0806412b6880090,
  0x713f540046082017900016880540630f0027c084366f0004388014ae7e50001c09892b700001880c20804a6b00b60c8010042d440032047cf000220802287002a0c803872de64000c08003f506f004800a0800029755a308014031808001c4600b0000e080172300115c805a080219706ba2080be080f9fd000204804808000ef08001250192b501f80805fd5000f248264677c1c001e08001b103b6a08054080c173000918802c02aca0005a01fc3c0006024da000ea0800755a109848004073b6c002a0800c2f00a71080ec063128000a08427e100003c805408068ed01c74c8032080089b005a988054055f30007e06b344005808974ad0000e48104048d84010208003ad2c2ec8802a1f1a4c008443edac00c60801a23001bb080ee091089d00003c80d42b9e6400e401a93c028e0807105001c2880b20800b4704a6f4807a12d7f0000405be18001e,
  0x828def0007188022080eabb00156c801403deac0066126e2000900800407071ec08024080002f0ad098804008000950894d880082df4b800b405bc00005204bf24003c08034f1000aec809008f94c01560853680032080062f01f1bc806622e208000c4b3d7000122cabcc006c0802eeb03666480a0081b593000dd4820617e98801ea08026ef034584815801a83c01c008c15400020802fdd00658080a00887e0f0000c0803e04b6c40006080116f364f48805a0800259080031303b8950066080061f09c488811852912800060830ffb00051c8006097110003271ebbc001c08007571b7c14805c0800ed5012c74807e08000610a2b20804608003fd0291e48062080d489004e508010080064d042a508042080010d0800301018f9d01b64edec0039c080ab890023b8816808002230743e8801a0801517001a0c8034080025f00a08c8018080ab0b000a5c801a080010f01637880540800b89003cd08006,
  0x6f9fd800600d8a08003208023f90043f482e2080b8f7000a1080fc0801e4d001a088004080181d03de308006499104002c85421c0004084cb0500009c800c08001c900cbc4806c080007f08005cb02391d0024080097111fd0c805a080058100b958805c5d26e0000a08003710ad64c803c086f4c00e01c0144007e0800a8107dac880be21edb401941135fc014a0806ceb0008e080060363940022080059f02ac9080180810777004f20807e08000b3016344808a0800a9700b49080840219d8001a0800653007364801c08006f1036684803c2f29bc006e0858aa50000688048c054b8000c08003050663e0804208001af08003f102d0c5031c08023f3013fbc8042080033b097860806e473ac40028080811d0010a480122273d000ce39b48c001c25a9dc002a99c468006013e13803900942df300001880fc085ccd50000308026100bac001208000bf449120813e0801c090011548006,
  0x8005519f5374804c4cc5fc0002080010701d90080100b42a0002a252b640134084536100004c80ba080c3250039b08094046f38000c080254b0369f080ba0db09c00500801a3f001bbc803a08004c70fb7a881ce74a7d4008008398990000bc814e0610500030080050b009e7080500862b850000508018080038b066c80800422ab08005013e78800820800851130e248038d0fd5c0060080094f8fb57481b00800c95092d348288080d2e300193c802a0802eb10005e0805208017271fbc3c807811b3ec001208066610132d880200815647001f8880c408072070014a080200804e950007a080ca98f7cc000ec4b5f0003c0800097024548800a224f7c00540808ac100b73c8080080a10f0006a48054080ed650023cc8022066e1000d208000c5170f64803c0810645003abc801803086403020d3000001208008591ef6f4809a153528008c080ff650004d0801c080016f3209588060,
  0x801505184210800c01fef800183fdd98002234a1b400204f3d5400e2058b6001341f5de800ae030a3c0150542ecc000a3718c8002a08012b93453b48002091f90028208002f5013064801008010bb00774c801e0800bcf0040b0801e2ea4b4004a02f92001e40802e6f0006a88032160ec4002a100000d23bea0803a052df4000c0800833001dc48002b7ad3000ac08075e5002e088018080028105a9a881c20805ae5000a74812e10268800dc08014b706a1d0808c80cfc800900800d3f035678801032c6e80030276828001808000471e06a880a8080249b0ab3d880481917d802d808006d3006c9881420801d1b003864806e080f2ed0008f880840801e3d000fb08090a7bb70001608071e101b42c80084530dc0004080013d04adcc8012046de8008c081873700019080ac08001d30337f8812e080808f007d2481cc01cfec0104,
  0x8007ed0d7c3c80fa1fb2e8002a0804229047cac8110080065501da048160080457f00057c80b0a1b2c4003604d758000a34f284000e0804207002488801820a6b8002a0804067004e7c81840801d7b056394812e0809caf003fe080820802a83003e7c804e0822f070000c0803c5b32d8000c080384b010a70803611d984006660b32800723afcec00b4080016704283481d02542640024039694001008002b304f77c810e087d549000078815620591400c808004b1008f9c803a08a61c3000078800c2991c0005a080048101f8cc80a208165130000a8805608019330012d480fa0800025080003d38dee900183c9e28002c25f5a0000608208a300065c807e08011a509ac1880d201a75c005292dd50018608046d3009a8c808c026a4c00960800b2d002f00802a0802291005edc8018091463b00004c80960808acd001910802a22caa40028080044500a8fc800e08008a5035c908030,
  0x800ceb1ebf3c8004080a06100255c800c080244d001014805404089c0006080085dd9e618800808001af01df4880120800fa73562cc801c080883d0016d480540805a9d006ef480d20922f2700003080e62587cc019608108c7001e1880180900b59000018803008032e90036d8802a020c34000c0825f6d0009b480a4080594d0007ac806008020330009dc8010081a0a1000564805a08004490203a0802a068964001a082f59f0002c8802403a5d0004e887474015439bf4c000c0803841003c0c8038080089b02420c830608012b90df49884b62851cc00a8080214f00b09c8004080136d00105c800208001eb01823080760a179c000c05b41c004e9d9ad0002a6b6274003208010bb007588800a307224003808004810105f4802208163d90001b0804e0800d6960b94c8080080689f000514805208004c7012f30801e08067df0002dc8024223c140006053d00001a08014e30048bc80280801c730564b48008,
  0xa933240006039b680010044958002c56b8800022081bd51001344804a081774f000998807808007270078e880246121100040a039b00348080189d01fb6080fc0800ceb005a4882e208001a50240fc809802d2a4005a0802f0b002ec08024bcad1800220b4d4400680802173005fd4800c067f34002a0801b5900342880e40800049512b10801c1174680050023a8800040d1eb00014080049d0f4be8801c20d4b0002631fb3400460810a4b00040884bc080013d00b9a080680800257216a3080240ef6c800160802c170069e48032026c68011eb1af2c00481fdc7c0020080096b30fe1482760800d8500160081020825aa700026c800a08370490000788078086358003624a1dc00560811c170006e0805e08018a70099b4802c080326b000dc4802a08000c101b0f880f4506850004ac2f0a40156054f10044208000b308003e501890d0008,
  0x12bd50006408009eb3c80b88030080028304cf38802008001cd98f6a88006083bb6d0001f48028080085300c594800e07f4f0002408007d33579388066080353b01362481e0081265300394c8238080014b00c684821e08120a900011083c05aee3000b20814c810004ec8014081fae900010480045aac14002c3d261c0078080219700160c80280800b2902535c801a08616d30000d0800a88a3dc00240800377004ac480320aac3000043308b8003601afac001a080170f0032188090084b5390001e8801605544c0032147e6800820861b400547d250c000e0819ab10000d0808208001fd0d8bf483fe157d900496025fec00e076855c0028080031302af548042d5fe10003c1207f80014080224f0007f08018060a00002209247f900002480140805e070003ec805802c9ac000c06474c001e08015c103cf3080842ac46800120800cc700dfa480b0,
  0x1a16c0012080047f02bb008054238698001208000a7021bc4800cb7f4140048080017556466c80a4080279b01ec8c8066080637700773880180803b59001178802e080083f04d6ac801e183210004e98cc340018245c64000608015b5045408801a0800a3101d78c80580804be500cf0c809628cba800264e03f4000a08005a7210f488012080092f668b8c800e5db8d8006608000a308000df0c19fd00040806a3d01cc5c80500802303018cac800a01f1a0000c0801541058db88102164544054808002a101230480520800b93123e70807808277c30004e0803e025c0c005e0800d8501dc88800c0801f91005190800e0d7bb400b801ae74004ada2810002e0800581155a6c800c09f27c00020803577011d68807e07f2a4001607d190004a081ad310004f480a003435c003008004a30f12b4802608036d1075c1080304030700016080020b02934c800e07f168003c,
  0x808fef0001a4801e18a470000c0844f710000a88042080826100087c80c00d7e74003c855ffc002a072d98005a080650b0004bc804232b7d0004a31a95403dc09cf5400480861a890000e4800894028c00340804031002ebc8042080399b0005b8829408010c10279f0803859ad60003a085998700009c80442a484c002a4849d000420835e6f0002cc804699ec4000060800a8502fb1480385f3d7c006409b85c0002080f67f000d18800a09f84c006208553090000a080340807d39001ea880020800305024b3c80222302500036086968f00006c802608003cb7348a8808a124124002a0807e91009790846264045c02a60800f7f1174c0817408002e365e388805808b84bd0000788002c813f400667c5ea8000608100330047cc8004072324009008002dd005f34801e08021c100307880242569e00006028bcc0012088cad30000908066,
  0x821130002a08041bf00087c807881834c010a0806ffd00989880fa021c54001804821c00420800419177630802433f8e800860bdfe47000004822c080013308afb4825e05e1280044080024b03c860800c0805cbd004088805408007b50d1660800a081d81f00081c80742a3b2c005a080055702ce708036080062355e3a48072080240509c46080a0080020900ff60805c14bce800540801933086780800602bb4c000c7890140070080000d2095bc8008080727100145c80e208072cb01039881b214515c00ac072b1c005608274870001408016080079d11cfdc80069e3958002a1a679c009e0800ce300f2c880180809023004078802a08330c0402080041b01121080780803a5b034d0081980800709009bb080f01383d0004216e6ac0004080033d2e6dac8006082650d0001c880240802e97006f908020081eff7000250801608082f1000f84800e080098f00b528807c080748d006e708012,
  0x8371e90000688034080074500b6d08036081ce0100069c8042080015108001bb016f81003e080002957b9b480121d3c60001201dcfc003608043cf03bd108030080079fcca5b080be4206e4003002a2dc0072a97f100398047000014a6f7eac00123b64380004081fba700024080440801d41001348808802e668005608002770260e4809c2e2a0c003428b87c005a0835ea900085880500858e97000038800c08203d10000b0809a080024b00e46c8048608c040012a51998002a97a7fc009608006a3668d48800e080127300346480a0098c040164699e5c00f401a01c00da0805713004a688480459d4800600820497000578800a0804faf003a5c80729bb290000eb0680c00409fdb540050023d4c0066721af8002e080058101aff4803e089944f0000b080105ac2d000320803ca700199c8234344f6c001c032e74001e,
  0x9ad30000c084159d000038800a029814000608e97f1000018802008055510187b8800c0d63c000ca08012b900ce1c801201d928006601ec9c001e080022dacfb00804e08010af022a348042084ba5d000060801808097d90009908042086f83f00011481da177a9802b8080099b2c67788176100003b191ca480f6080018d08001eb0494f1002a21e42c002a080286101581880a008011390c2fb8803808112130023f8801633a91400a808000ad068f04803ec2a6a000305db680004c08025e1001968800634e144002a0808365010ea880120507e40018080017f04607480620801003161150804e080015102d62c80ca080015b029dc0806c08005e7002f58803e0279a4001c08806cb00012c803e39c7e8002409d7b4d000010805208001d300e7cc84860c47400168080079d0293d08002088658700006480280829f5d000474804452a64400dc08005172a9a44810e4b48c001be0f0cd40036,
  0x8004b12c4bd080120801b830132cc803e024cd00096bfe54c0012710480002208005e70322d480680802bcd0005a481aa08091d900510883520803bf50003e4807e057be8002a4b282c0044080199700b194800c0800d2100a8f4806c03541c000409311c500000c801a104b90001209b1ec00180800ffb00269c8012083608000a080172701361480368c35f8001e0222fc001e080010701350080860801a69022b7c80a2b60170002842dce0023008000a7026c00801e08181ab00107c803a080038f00ba3080140800b9b025e388010179a18001a02a5e400720800e3b0f593080903d0730001608458470000b4802a06a4d000329706640052351fa8000e0d4c8c0088080166f180954802c112654007c0805363001fd4801e4d847000780800a6101122080480804a570019b0815806292000d80807e79004870816208009a9010d1481ce,
  0x8003ad426f0c804a037198000c023410001e29a37400a008024d70030fc804a0803367067f6085fa088893d0000f480d202eb98007808003d7106c488082080006b066f2480381b0904005208024af000a80801e0809cd9007f748008025724003a080095f2fdfc0802c31cc18003401c800001e290d54000697510800300741180006550cec001e0800f25005850801e71331c006003e5bc0050b86b2c0046138558001408005b30d35408070080079f0559e0800803f0700012080139f0efc6c80100800ae523298c807e080128f01e69080e404def80188082be5f0000c881fc080006d02ba40800201c1240064080428903087c802c65c6d400220803571000eb8800c080003d9ba3c0801e08004cd006054807208020770ec6a0818623f7b40288080017f06cb1c806c0800e2f2c838c80688f167c006c080c91900016c800608044db015e488004,
  0x800277200bd4819a08003010061d080e803786001ec0815d370003788036adf334021e0800373004e20812402ce080254080078d0053f0802a0800b5100dda48030093794001608000b502d690804a08033c1006e54802e84e9a0001263f1bc001842504c000c0248940078a764fc00440800e950b587c80340801c5500696c801401f364006408004ff0482ac800646ea38004a0804b3100be7c802e080013d080033d029389023408002ef02f700852e080003b08006110484a5000c08117400120a67e800a40823971000220801c0abd6800200b580800960801fa501105480120294880078901b28001e0b73bc004c03aa6400a20db33000de08070a50030b48006332808002a08109b7001cd4802606f5080006d5582400360800b2d008bf0801e081d0710004cc81420801115002490805046d8900030080375d000c50800c08004bd048a58805e,
  0x3490e00002039c1c00600807ba10008ec80220493c8001a08002e3080049d0126dd006a081d581000510800610c9bc00620862c000480800e5700f910800a0800aab08b8e48048080148d0029dc803c08003ad00e54480d8080cd490006b480203c080c002a0801613075110802408051df002ba88006b50fdc00405520b400060800a1f134910803608152a10000fc80ba0803775002cd082a2049cf4004037c7ac002a08037f3000c78810e12515400240802be70005dc8008a21b0403b80808fe100c594811c09a42c000404242c00383b87fc00040800b3f0c207c800e183c40001c0afed8002c08006f7002c5080a0083af6900009080241ac4a8000e5b10ec007e080033508003c701f131001c49ba98003c08004cf4e7c208002020044006408000170a14b48014080102b007814801808063eb0204d480a802b5a400a2080010d067888801c34545000c6,
  0x8074e100141482aa080222b031f8080120801837002e2c80da0801c550044188190072048023c081996300037080c63c865c0016194718002608faac5000044802e364d700038a9eac00022080bf87004224801a080457d000ed8804e01ebfc00420800a670b1568805e081b67700045c80740f38b40004afec9c007a0838c410001188004d9f2000024c0ad28005a08032cb0964ec8030080403f03d53c804204faa00024023118001804e28800421812e400986bc9bc01b0080022d0190f480c408005930040ec8062081e1bb00044880460802273057fb4804a1364680016026f1c0026655a300016bde58c0006080091d0273a880b6020bdc000a03de180020080035f1b045880ba08005c901f004807608036d1004968800c03e1c0001808020ef0042f08074080394d000a7885d608105e3000134837e080aba700068080040820d71000be8806c,
  0x8001e72e056c802a0228780050a9e9c8001c0800125014580801a4499d400164ff560002a0b75f40012667218009e08002e700d2c4802e23739000b070819000361d1bec00120801f91025ae08084081d011000d2880060801079000e9c8036080092b004720803a038994004e080029522f47080bc08063f50068f88142080069d11fcc485de5f6278010e1d08dc0016085ecff0001508092080226700157c800a0812943000e888012080130d00156c80184b105c002a0800335006ff08078463a40004e0801bc512a1dc8014080099b0502f4805a08000e502d3c8802e0c945c00420801c2d01c0c8800808005cb0029f8801c08041e7053ca0801208005d500473480023574d800b808003470230e8803604cd64001e1d0be0004208544330000fc801a06fba8000408008a538952080381fd650003a0800199080052901032d00d4080016700e4d4801207bf5001ce,
  0xa13108022257470c03fc0800287159ba4802808026ad000924802a09f5c4100001880240802b55003f6081e0080072712d6e0820c0c82e8001008000ef02c238801a0801c3302ce9c80101aeadc001802562c000e3b5d3800606a9eb8004c5824b0000e2940f400100800481423114808c138f94000484bb8c00ae1413a8001e0800269007eb4806808149a500295c80242f5eec011a17471003b80801ad501e0c08230080095905a220800c080357d001ac8809408035e702e020808a0ad5d400f201a6d800f0080159b0062f8800c08032c903bb10800a080433300498c80140800443017f6c806414b0d40060080019101ad9c80120b161800320815e45000b0c805e0829a0700031880b008000a301b178802a080010f507ddc800a080002b1ca8e0805002864000160202140048080064103cffc80900800a1f00282c807a080020b05d430869408cec03000018804e,
  0x800623006380801e08001cf08004eb0148b50016080637f000dc88006378d2c001408003b307984c8072080001f080011b28e80100460a36d40044044aec00a2080092300230880fa1a1e1c01523aaef00058080010125e720801408001251d91388034056070003e1b59ec007208002a50133108022a7276400d41cdbf40006080035b0ca64885fa08012370117c4803a0805c770172b0801408003cb02327880287fc848002008015d7026188805e57d74c001a43500800040ca920006e05741c00280800b11004b24801205ac90000c0800bdd07ced880540800209247bf0800c080595700e8f880a480699000640bf208000e0800493080051700536d000c09b33170000148018080057700abbc804603b2c80026098494013608001c145f18080423d4364006e100006b18fda0803c080405d0004a880700380b8000c03bcd0003008000ef08001f713fdd10014c5fe180090,
  0x8004270094e0818c078618027601a5a400300829c4500015c809027543c0074080004f08245c800616268800181f9108003c0a8c80005a0c2384002208060ad00bc8880b00807b170009288010080009d02b5a882480501c800460d5f6c000208001f70077d8803a0800dab6c7c2c801a0a214000542e54e800480976a800b478bea000d005790000420802d4900066c803879d5c4016c03570c02a808025cd00a93480b421a784018a6eede8004208334cf0002ac8012080022d080025107efc1003c0bee78006c0804c2d000690800201b7fc00ba679d48011e84cb34008608015c11b51d0803437d3b8007a0f2174001e0800d79027a28801c0800013080021d124da100660f7fa4004e08058c1011238800204ac3c00fc080011502bf64807e080353b02cd80817e456ad4004408109c9002c9c825027e7fc006e,
  0x80090500261c800e083266f0003e080660464140022025890003c20fb08000e4c58a4006608ef257000010804208b2681000014800c046e34006c15f20c00280808ba9002cc480e611f4e0002a3c6ae40010aedc14010a0801b25026f1880d215526c03522933100018080159b005a6080020800061080014b54f395001e08075e50019a080de151d6c001c081b7d900120c800e026db0001c08011f5000f1880e4080146f001d10801e0b610c00440800c9100ea7c83540fe09c003a65f67000380813069000100803632e864001602f9b8001425c24000046dc1b800900800c9d02f7a880ae058224008008000a305cfbc809608007ebca2a1082d407a358000e625c94000408000a7018234802a25ec9000180811da7004a408048080002508000354f6051400e080fcfb0001b4806421dc1400541b3c5400021032e00040,
  0x810ca3001404829408001fd01e1bc8012080103f2d9ba08032bea924001208002dd037838800c080010105a500805408034bb04a758801c6196e0018c080084116b018834e0390cc0090080242906402c807a10000677ef158802a01e544000c63cdfc002e055b90002607159c000408005c90517a4800208000bf1bf4888028a0e828001831ae0800ce080430f006cdc806cad0d34006c20a4f4001e0f63b000280349e0001e085a3fb0001a4802008135610037fc8052057fc0006e2cbda400960805a3b00fc2881c0080204d02806886fcb520c000080826dc100007080060806a4b001b2c803c18324400420800241080030100d1d90094080008b2e980080a401bd88000a080420500192c800c0e8fa4001a080037723d188803c08002f50ba4a0809a08126710009fc801a089e9e10000288016081898b000f84805608028d50048a080ea805024004c0801591003684803c,
  0x810c870001e88088041e08002c0803c4f037150800a08057470023c48036025e3000845e168800180800265009e28801e086b8e5000144802009af48500001480ca255d08003c088dd0700003080740800f1707242880fa08029e900672c801e0800d4f002e38804a327bcc003c47578c002a31b248005863bc28005c0800f4f14273080040800e87192408801e0807c3700230480420df69800620f6fd400ee0806c97000348801e08001b77a450482d201e188010e080035f0cd894840e01f9f000280803437002760801eca86cc001e48ac38001e08286a5000a8c801202d0d8001e08015250018fc801401ca3c002a0f0cd000162968ec009e0768b8012a05cafc00f60808b93008a78801208169330001bc800208000972c210080582ee5d0003e0805c0b00f094801e08129310001d880a60803b8101f20c802c08013873708f4800a0800061035fa0817a,
  0x23fd20002a08006f1004f6c801ebfcab000ac080217d00190880c608017e9062b1480301fa874003e0804603032450802a08076b70006d48042084279f0000c8801608021dd0095f4805a08043b50003d8801a080fc65000124804808003fd09865c8168068d9400726d9220068e08051710037ec80120800773a2d3208008841510001e080057705599480160800f59001f68800e08005c90ca5ac808208078d300049880120801a7b0c831c8006084615300004880200800cfb00287880ac28a1000026080009708000ad2aabd50018080464300097c80dc0211bc0030c9126c0060056244005a1874e8005c0805cd10062c080123dbefc003c0fd2bc01321870c000be0800abd0085bc80088e469c002a158720001877a170005e0a2d740032147d7000340800b931d0bf88054080001f077700803e0800511022a9c80d0088a5170000cc80360836e5f000228836e0801b730014b481f2,
  0x80026b00a1c4802a08012b30013b0801e028cbc00cc76868401227155380132080c37100853486fc4229ec00180807b350005ec80060801669087580802408001c12411c8800408000610815d0800c069618004408030bf0220f080221c89cc00500801d1b0019c4802408008ad00721c800432f46c000805c684003a08033ad009708801a15c8bc00b208000490c87c0801413c808001601aae4005a081cb43000198800655ca1c0090080010d080026903a3ed00180a29d5700000c80660801eef003570800c07a83800600805c6f000a68804a080012519868c8196080de8300286881e608001cd00f594864e08c3ec30000308018134a60001a080083316403c8018080fa25000cf480160800a1300165080686558800016061b84004402376400660800095080009d62a2010040080085dad2680800e027ba400040801529001fd48026063bf0005408371e70000688010068e980014,
  0x8003b302363c815c7ab9f40232080298706751881760a4ecc009a89da6800da0819de10002e4802a057a40006c0625e8003608025e105d3648010080fb470001a4800c0800fe90069e4801a080005307ff708010220b300054080443b001638800631dd9c001e0800049072c0080084531100028080038b01b9608060080327b000ea081a4096ee803f208011a701ef04801001a4fc009e0575c8000a02b0bc001a0801949006ad080601a16b0004e08018550e90cc801ca0a60400184916ac001a0801a2f00480880cc01ac80006a0800d5526ad2c80800cda9c004008006d906b13c80141b8c3c006c08004cf00d4448066080094f05f1208042c0f41c007803f9c4003402ea0400f0027eac00140977101000014806c0395cc0046095d64f000018803c0800089098460804272dd7c0032080101f00a448801c0800241aabf80807e,
  0x9006e1000030851c08003d105bdb882880801cf3007f088098135ae800486a3078001840d758004008019a3000a98808a1209e400fc05df9c000202cdc8004e16f73c003a0805e730074b8803c095e20000c2cc9b80056594f44000c2c545c00183130ac0004080787700069c805c08136070006a4801e165b9800360801b9d041fa4809c080127d02236c801c043bcc01b0080163d001fa4802c0e29e4052613732800020bbe415000004804620ab2800144fff4000040816d7b0011b880500807dcb0007188072080078d3192bc804ccf864c003208018d704fe88802a0804855000c44807c1facdc00140800dcd205eac80a608054eb01a0b8801431fe7000ea080095500398c804008000c508005db038935005c030bec003a043ef0005a4cbdec003c08008cb73938c802408220df000174809223340801184d2a8800c2,
  0x82c8b500076480f408006ad0204fc8146081f579000e7880b206d374001206d38000080803ff101657080280848a9d00042080245ff1a80008080033d07b78880120800e35003d7c80f0080010700f1f4805e0812037000108821204f70c001c108144005608011a502cf00806666808c005808001df008b8c80200801db701a6bc812403246c00300802773016bfc8224080028d025da481240800281020634833c08fceb10000248090080028360ff6c80260929c8002a080092f019bc48042062d500046124434002c080d6af00023c80061b30e0008e0801c2701629c803c080220f109a64803637182000ce08000f1496e3480f0080040f00ef74818a4500f0000ece990c0006764b58003c2924b00024080128f0060b88036125744006c94ef4c001c08131ed000ce4804a08b8f27000068804008036bb01b4f880540810c4f002eb0803e26ad24001c04fa7c0066,
  0x140504002a08001f30ac2508060080049d514ff08036707cb40028180000d3292d4809608005cb0459788056080079d0073b4803a0801fe703bec8800c081a6c9000ff08090086fa37000030807208003cb1ec48c8032ae068800780b154e500000880163e709c00bc024dfc008201ef300050080361100a310802a080067922298c82a608002dd0638908004080232f0099d8806608049e7000bdc803207830800100cb598001ea60b6c00260800d1324a55080660801b0501ea64809a0804067053af0810207323c024208006ad971cd8823a08025ab000e7480a20800bf501d59080100802419117030805007525000600801079028a90805889e320007a081907b001cc480280800f2900f87c800e08000e308002f9089501002e08071590014948012080044901d5808042203a5402400ce574000e4785e00006081686d0001b4802e08307f700034880443e05f000700cd9b001940734980276,
  0x800d81021b80802208000c103e9dc824602e3500050080023b0514308012082ce45000614805a15cb6801cc0807fc3001aa0802a690cfc0030158994008c02464c003c08056e700ade480062ac13000242ce2880006080024b080026b00c04500049f67a400560808003000b688052023f0400a826c7e40036752c8800f808000fb080015d0ba9f90066080098502c74480e20280c802240b88a00130080085f8ad140803c03c1980096080416501dc1c845e080031d06e960803c080ada5005398808a08051c100430c800ab7c0c0002a0807e2b0023648014083d4450002448018083a1d70005bc801c08016b5000e94802aab9a3800780cd3f8007e0800de500300c80de081f7d5000ba0800208066cd00045480a010ec0c0008089f67100002c80de08000e504469080287162800008080d3c9005db0805a080549d0045dc80520814cc9000c7881fa40928c044e1a3fe80032,
  0x80017f0320dc80328cbb08002a05ffbc00060800fef001c7880280800161029118806e0816f7f000194801608010fd0d34a0800808004fd00a43080345b45c80072080146b0018fc804e11aac800ba080092304074c8066081b8db000708802a08021f10310a4805086d20c00ba0b00c0002205d1a40066084ad1f00015080aa16b6a404fe080b7d100b320800622330c02ac08045770010648016080a561005670801408010a3016e08802e73dcdc001e0804dcf000e108002080041b3c703c80102ffbbc00a405f2cc001203908000281592d000140801a7d00656880340801b7f000ae0802408000c5107088803c0800293007560802a08001c902835c80502a5d14012a355b780018080079f62788880c64cb7740072080a4d5000858800e08b776700005c805e080011504d9a080b4c5248801f206677402c00601dc00a0aa45dc0044080612d000d048006,
  0x801a3f0164e0804624426c001829e2cc00260803bd7008d5880120801ddb006644806608062530033888048109148004208ba221000014802808015410d00d4806e37a25800940800f952ea4c0801a08019a905dc2c8168b1ba940012087ae8002a0806a070159c4801e01c2b8000408025bd0303008090080089f07e2a080420803167013a1c832608004d5249250820e0801d990de1d4811c084608b00037c8024727b1c001208002bd078490807c562f3800320805c6f0043dc800a08000b5032e2080320801c27055f6c800608004eb0a71d080dc0b21b8000208000f1058f848004080c1bd00153c80c202f1f80004280000365c3a080e4082113700007880300abf480060c223c80054080002b2c74b08060080087100231080da080285d0005d481240811f51000264835c084624100007c80f40800eed24bf7c81c4026f84001608024df0088808062021df4002808000b5031c2c8062081cafb0000988016,
  0x824db70000a4808a091aff1000028801c0ed87000028ff9e400522a35b800665021640006083d2850000f080c8c161000094094c980006080b435000144803c08000a707ca0480441c8e54007808024290011fc807608006656614d0829490148802c6080014b080026504072d00f408038a705102480a4208f4c009008006530195d4808a353d38006413f2900012a4e2e40018033c5400740b43a40054045e74001608008592a5400801409248800360808837002f5480648b4d0c025208002ab00de00802014e7c0001808001750128b080240800fd30016d88094080061f0142e080020a735c008208001012632088030080094f03a4e880301db1b8007a023444021a084d3290000f0828e0251f400c86bf96c003c0800f47006a64800408002a5005ae4805419560c002052840400360824e330008b0803c30d598000c,
  0x80010f088e0080b4100002b3fe238800801a30800280800b5104d5c8804253c79c0014179a7c00cc5283f4006a085dd2b000120800812623000060811eed000a848078080541100365c805208076850002d0828845f9600192080025900dd0483fc044c64004a08061b500085080420800c8300805c802a0db818008823bdb801c808004c10087d8803608004eb02d45c800e08027170805908006080074500c124801e03e9d800040800035161be080024745ec001c0233dc00200246ac001208151130031c0802806edf00008073fa0000c14ef18000a0801727003a2c805a0800eb1008580818208029d700dbac802a0801b23082b68801c0806e890033f0800e080a1c5001e7c805a03c760008aab019400ca0800b65135e88800876b53804921f412c005408004ff0030a4806a0802a83005118803e083f1f7000074800a475188001e41d5c40050,
  0x4bc130002e08002f982f26c802608233fb000148800407158000241e712800f60813339000114806cc6117c000613ac58010401f8e000ae9325b401d408017a50e1a64801c038064004a08007090042b08184035fe800900800a63008f88801a07a77400120818b00036080028d01e2a4801c08024dd0052bc800c1d1abc0060652344000208002a108002ef03bbf1001c08005cf0434e880200800b5d00584880b40807e7d000b9080343cf678007e01bc6c002a08024c5032898804a022274000a3c2bb000600800f53019230801e080100300387c80020561b000645dceb800aa063cdc041a08008e91a8f0080f605c64403180804d59009c7c800408009590920c4801208001a5254688806601f014000e08006530059308028195180000c080003d08000531164a9002a081c30d000594800c084949b0001bc806006336c0002038fd8001c,
  0x80006b080009d2d2e690140080e37d007198803a08074a70010bc801e08041f3010cf880c8081437d0012c8801809e305f000008800c08002e30086c0805e037e3c0078081afe700011480b608007378fd15880340800455069fc0800204574c0036081e90004c0841d730003a8800608be84001e08000bf0289b08018080006b0800133052a410102083c739000204863e970540001c09120b1000048801e0ccf54001a08001a300e638820464cf3000360802ce901fb2c802e08212e90000788036080ffa7004c8c80240b052c000e08f30b900005880be1959cc0018080fb750000fc80680800e8f02fdd48078081584100032c802e105cf0001e036a2c000607d508009c180510001407f9b80034080564b000420801a080ebb1001714800a08180730003d8802c184a00000c0820a55000128802e0ced2400c608110c5001800800e08093f700020c808208004e16bda20843408013f9011228800a0cba9c001a,
  0x97a5a500000c808c080164f044e84801898aacc00b20801e2b01dad8800221c97c0066554ea8006008001eb00d5e8801c03f120005652827400e20801c7305181080c808070750006e081f80a6fc59000010812008027d100197080460804b6d005a54805a080092b3aff5080500801837012eb08124085788004402dd00004e080084107261480f4080beb1000d44827e0800827003080800648f07c00104dcea40068080015d01fd3c803408008834e28d480860a8310001c086b6030001f8801e332244004e0816000084099bb83000018801208016f703e4cc806628627800ce48bfec015001d954040c2628fc009e0813db300012880040801f0d167610801a073c4c002408031c700aa24800a0806ac100066080185256900048b5a5e0003c08008e144d6a8805c7d37d0006ab13b4c00540628440008080166f001cfc827a08006490f99908114,
  0x12d964005a08032f300749080940802ea500fbe880f602bbb4003608000df01ad90805c0800943007418803ca41460001e08003e50518748018080088300a46c8006080010d34172880400800517008d4880300801ca5024648805608031c3002c5c8088080024bad8104808603fc800070080068304f56080c0080260f006d2080120946740014172f640124080011b8075ac82060800fbb0192808064293808000e0b71cc00d0080d1590043ec806208009ef002cd8800a039594005409542a100000c801808051cb01b144803208003df005e48803c023d100078131380000c0800167080035f027cb9003008005dbd4873880b8cc47880486080004306e06480900803b03000954801427389c00042a2ba400020642f80012023c9c003664e758007016a2680158164f9800540800ed5013210802a03b33c00220498d8000c0805563014640806c06fac8014a,
  0x800a21682fe080180800251018930800e05b91c00d60801d3f018888804e0b55cc006c04d24402a03a19ac00da0800329009f40804c0952a8b00001882348097c0016808002c5005bb08038129700003008959f5000020803008068b1002440807c080230b033af8801a0825e4300008c8012772930000c08008e9001bf880342592f00066048b640042080075704b5a08068997b500018297be0002a08001390585ac807c09ce0400d81d739c01769e8648001e083337d000734801804b6dc006a029988004401ba90002aa65f1c0022080049d005478832643462c02e20811d31000658805208001c94e10a480ec0790cc0004080178d211dc4801299c66000080800137080044f00d071000c7bd438000629bb4c007c75d6d4001e08022b700af988008085a1df000028804e08042610005548046ba4f80003608003b984fa5c8008,
  0x800a8b02149880e056e418001c0869d690000f080140801a1700a4d88016030ec4000808196d50000dc8436023940003208092c30014ec800408014e3003dbc80663190f800ce01ab94010e038db0042602d3c4000a084d38d000150800c0800e7507b4c8801e3f189c00360899bb3000090801401bbf80022090a5b5000024800208039eb00b9c0801214dfa40096c8ee10001e081087d00326c80422e1b10000a080003b08006df0466bd004a080045524e01880ac080025f012f3080440800fb301d9f8801607440c006001a07c005c2ff5f4001008074b700024c80420802501056b20804208032cf02a9cc805408003e505109c80360800ed100d488801808010fd227898801e080737f0014c480120831a9b000078803608001df17d5ac805a08021c10019f88024080018d08004bd01149100680c5980018ac8163c001401a3d40006082d19d000068800408000b514aab0800608003ad080041900ab6d0042,
  0x8f6bfb0000388012453db400fa0830c77000780809e0a89ec00c417937c01d60eebd0041e59d11400061864080062b31694001633cd0800180800049620b9880200806c310016a88022023cdc01520800ac1244a80811808047fb002010809e0b7e4400180809c9d00031c803608091f10027688022080775d007764801e080070937ea9880bc08209b7000280801871c390001c08502f7000288801a08002b300bec480066bceb8002408005db85fcf0801e06a2ac00460822133000078804e8ee7a4000c0c9c840314082959900009481a808042b50004d480f601c770034e08023bf009ce4800611f9b80014260a2000400800fa704d0a0809213c7d40030080093500c944800606eb30001823e760000c080029303edc8809408029f30013e0802c244da800065c83540054058b64005a0804229002860800a0800827024e4c8042,
  0x802e3f00e0dc8084080040990fdbc80e4080031308c04c803e080011b03e4e080540a87180028020d4800740804b25001180813608003f5ad91fc81a60201c802400201580090039a8800d227abc40046080026b065718809c0237c000140807f8d00317880700800c95115ff8800e35d77c0022082f8310001388014080bac1000350800c08012af1e93f8805802ab5800480307c80032080058f08008150033f5006427cd7400ea08477a9000198800e0af4a400a20536d8003c0800049117100801ccf16980024131580023a0c6894030608001fd27cc0081ec08060530008e8827e08000b508000f1035a7d005a06da480004ac5c3000080800d1306f0e0803008014750176008006669014002402899c00160802d0700eb8080026434840018039af400be0803f7d00423080028887cc003a080022d407418805403ba30006e0816ac001e,
  0x4b0438003208c2e3700001480340807d3f00702c801208281ab000078803052312801c8079e18001408adb490000d0829e0834b7700005482ea0aab400304541f08010a35e4bc000c080022304a63c801e080092b0034d08012080554f0047fc800a080c4cf007218806802aa28001008009f712dc0880060362340008085a227000284801c080b1e500120c802c264a34003a49fb48006008164ed000108800e0f43c4005806311400840560c40008080009559fefc8082a69aa002b408065a5004c88813c080004f27000080ba0800a8b0071dc804408027770006dc80ac0800ce500455483740812a4f0017a481f6050f28001e08050e30022ec8026154f3000660804297005f3c800c03ff94002e0820f930005d0806090aef00014080203305f0d880b2c379d40008080019900b504803a080246b00b340807282e5f40008256a5c0078093d1650000148058,
  0x80082924d0b08048080007f1968c08014080069d0021b88016023d3c0042080245f019668819e08003011b85bc81520821491001348806a0807b350023c480660894180002080146b01060c81fc08039eb000a148048095184d00000c8362080cdf70038788048083358f000488801608001e701ddb480260863ec9000050803a117fcc00d4a2a2c4000c4cd7ec000c02b01c0042ce48c0003a082e19b000594800c04f95c008c501464000408056e70044c480440c88f4001e0a43665000010802808004270b8680801202ced400a40800337044e9c864826a78401740cde6e10000048022080086900208880200802e5b084b4880e808022db057c1880ce084ea310000348046080008306e22080320802b6907a7ac8010080013708001a5015a45002c085e10b0002b48054021194001608c010004e08002bd0060e480123264f00048080063d663ae080080800be9230b9080584f49a000425e6a340042,
  0xb1ce60030408000670db738826604ac74015408019a30095dc800208002e7008020800a0801021073adc800e094e639000010801058f4d0003e062dec002aba1fc00012d3d7bc004608170150028b08062a13d94006431a13c001208069d301b1e0800c205788003e2202ac003001af54002808004bd03744c8014080247d001144801c0a3f8c006803572c004c08013570044dc802a08000b3025080816808000ef08000f13930f10260446bd0020a03e40404680cc4240010085ad0d00018c8006080048105da2080020801a7b007ad4804ca032fc001a08244d5000d1080cc08016d3000c988024057e50000a08ea9fd00006c800e0800713013f00800a0800a753a78ec802408c84400180801b5502166c807208002f90083108006080326b00a8b480242cafcc0026083d97b0004d0801e080022dba0f1c802e080480b000a98800e08002b30439b48016080ea2f0035d08060,
  0x800335035fc8801801a3480078add818005a08008dd8e7b6c80120a75300036086a4c90001fc8054080360700446c807018d83c00a8080ab4d003edc800e21d5b0006a0807dd500c7148002080004f14fd98802a0eb37c00768fc118019a0801f49001a2c817e53fa1800600b1e88010a080201102606c803008017330013dc808a0847daf000280800a08d4ecf00003c80440b0d040006080204700f718800408040450184b0819a080037308005fb00703d00340800e2f389f6480de3d3668007a08485ab000134807c1abe84013a86baa8024408018f517d03081d60805f3500e4f4803a290130000c08004b128b858802a2136cc00e612d6e80010857c58001408006df046e1080640800a9f0025f8809609a95c0044080269b0027448034080202906aeb4800e0800ddb117770807253fa1c00461ec780002072d94000280ad7f0006c01f2a8011c,
  0x649fc0034088fc51000054806e0804c670018e080400811d8300012080982f981000720addc4004002e29c001a081949f0001e8805807bac800e4080bd610001e080540801d410368b88008080018d00d1c8800a080b4b50033e480020803d7b0072d080d00800259080035b0303f1001215fcfc015610476000247542d8000c08013c319c80080120a8940b00000c80240ffb94002c5ca43c0064080daf500039c801e4fc4b8000c08015c5000d20803c0800059028de8805c0a6e66f000010804cc1cf68007e5ede740042057fa8003006214800062d033c0012080644900f7388008073118001c08006fb186600809008000e50379e080d2080bcd500039c807eb86d40009c08002930cb5f8801a080008308004e1032015076c24b88c002608463030001308016080067f09ea0c80480801367033dbc80240800e59049b3c801e279270001e036f0c005a0800abd01a280808c,
  0x8dfd33000018805408006490054f08206080d8fb0008848066086590b000038809c08122710004c0800408002c5104dd880140800e87515650801008019ed19d5b080060802fdd025bcc8042080004708000c10d9da101043c908800700868b63000048801248bb74002608493af0000b880ac080e4b5006f9080184c5300009208007e100490c80d608001cd06e6d08036080061101aebc80a408a2e6b00001c805a022e68019605828400c0332994004411a0ec002a080016755e4c0803033d120040c07bb58000e02372c005a08180550000b8802e08054110023948026081cc970017b0805855c260007a0835e1b0000948066080105100c56080400800e170019e0806602f454000c08022f70008c4800602217000540615780002080709100045480ee080154100451880260800b9b00321480b80a704c00bc01c1bc04bc0e54ec0120080782b00248c802e047760009c0802735013ea88062,
  0x80009708003550a0dd1000608433c00a853f814000e02b838006c080b20100172080cc0802fed027ab880d8276f2800c008002e7132b188052ced30c00bc888d840070333d5c01140b511c0002080098f002d10800608198bf000304827ca825fc025c03dca400020207b0000a080789700e664804a080545f002158800419a4c0000669c45c00f00802b550c32c4810808001194a40248014080151f0018f480d80803ee70062a480421e1888000c080139d04d4b08094055488000c080081504cd7080d2080615b00222c8026081cb9b0000a0807c061ed800e608d971d00004c8018081afc50011ec813008818e3000024804219ddd8003c082c8c90000908020080c28f0007308012159b3c00160800089688bc081a40802abb065bf883380800aa9001e38806c0801d990ec2f0824606cc34004212b92000160817dfb00095480063597780066cc0b640012,
  0x34a310003201f98400047c2f0c0042080016103f5a080140800b2d6583d8807c080002513320080020363bc000a082b79300007880aa08000fb015c5c808e25b1f800323deb6c00480802b970005a4808a0cb7d0019608075f50005c4839e5f8ac80102b9429c00ca0804a5d021db081bc080db3100022880ae035ed400141d005c000608007e1001c5880040800065117120802a056664001205e248010462032000580a9dd0002026aef0006c7915a800160a9ee4001208003cb250e188050035318013e080ca0700046480060807bb30002e08004081ac6900040880360802acd0193ec80c610e1e003ea02898c01a01c921c0022080266f0056e880062bc0bc000e081c4890003a0800a080137b003abc804208025ab0178c8805a50ff1c001a0816d770000e0801c0804b5900049880b60800f3110b2b4803c08001a3017c6c800a,
  0x800c8920e6f881e8080bdb30010a880460802c930adcc4822a192f9803ae080143b0020d480061f20700016b74ca4000203284000220ce66400560814a1d0012b0801c08008830e4858803c08000c10aa160801254270c0080095544f00003480400836fef000354802408000f10e49548036065778006c0813d81001b30800e0802cb302181480580800095285984803c058ecc004e080011b08001332c3851002c08005770e2a98801201befc005802c04c003c234aec000e54b2f0001208233c30000f4800a0801bf7001998802a085677900005480c20802add09ee40810008002a121c9c0825e08067cd000384804e1c972803bc06583000960800f5b34d33c80f0081d86f000bfc809a025d70000c0516a800020800b8902eeec801e0a355800520f9e94001a0d7780000a038964002c283e64002208195ef00009080360ca70400020820c11000fe08028,
  0x8019b511320080241c2608001651d86c008c0800fa301b83c8012470b70004857e5400040080189d00984080260801885000af4804e081f825000488806408007cd00429080300900900020081b181001450804e080187f01b2148342684a3000de6154fc0040081e44500035480420829f33000090806e08125a100046c80100d33ec010403005c031e080166d2db6b081b0a76c50003a080015b0ba5ac80360803b030053d08012080118d4c8b64800c081191b000e1c806c0417e400021c7018003a090e3400021a1400000c0800a7f001bc88028219f18007208003fb0160148036107148000608149f30012cc8072081d7f1000828802408004696e2470801e085a2650001148042081059d000db08116080083301337c80960342b8002807fde8000608088430042b480060800ae501521080440823fb10002d880820355bc000c08006d9011fac802c0869c230000ac8106,
  0x8021130033e080a8085ee2b000290816808006fd01960080040802029002e08800c08030d10778e080120ca7f4005c0802b3d02dd9482220b50400090080118d3deda0810c080092f002ec8806e0810dcb00022c80a0213dd402f00801a8901495c80125e2a4800101b56880068080118112eab880c40801051045ff0800208226b10006a4804003fd74000e963df00070080009508000e52253310018080c6dd0002408006080335b000564801208003fd047850801a2123240088de17dc002008008bf49497480f608013570d59e0816c080026500619882ae049724000608001390b50608054081f145000fe88010080062b8e0d5880780800bfb0484f8809c01e4b003d822d040004e0800f25001b3c809223830000040800a49001b78801408001370740f08046080141b008f7c8026080193100138880400839e930005888032dc39040010080035901307480020825f6d000c10801e5b1b64002eb09418002c,
  0x80079f08409c800e0800449006050800c0800397009e9880d00803b7100364880ba084741d00048c82700800b8900c114801408023a7000e2c800c0989cc00581b37ec00b6675ea800ca9f1914013847b05c000e2e9448000662446c00120805f270285e8806c02bde000040804d8d00da2880ae08005771fc914804824fb1c00442b8d3c00600806ccb005bc4808a08000a30802d080e40800c2f385928815c080856d013e10802e0800dd30277ec83120800f0b433b908014081e911000208803c08e2ff1000050801c863598005441aed004fe30deb4003e0800097227fa8801c0800049849ae0802ad427640048523f74000e08001371b45a080108cbb00000e236d64013243d38000180804c1b001e10805a388454002408022a30c9044802e0801d3504c7e8802c032fe000cc0a92e800160f576c00980bba95b000004806a081cc5b0012d8805c,
  0x800dbd051bf8803c0fedd0000a0853c1500003c803c0846c4f00003c8012080094d06396080b475fca803660668f4000e02c7d0001208022630152d480540ca664009408b3d4004e182b8000840801a7b000b58808c08043c7015020801e081258d0012ec852e01fdc800180800ef90018e8806a803a9c003e2f7d58000a11dec4000217b670002a080163d0baefc800a0801655000f188012c1b2ac003008006a1002454803c082c4d30001a4802c080dabd006dfc827408004fd30a35c80200800f25149e7c8078080790100165481800802e5b00061c801008018c70009cc80546f2c04001a08007cd006ca0805e08001b70a9be4800e08001cd180778802e08004075ecefc802a3ddda800cc0801619089f40810a09432df000014822608389ef0001e081761e71a400102b5ad4001e0874891000078802607f36c002808004cf9326c4803208000fb08001a501827900528fd39c0054,
  0x47cb240070b0187c012e44111001860800ab50027dc8324080394d000934807012ef940266158d50000a136be4001e0d2600003c080538f00427880380802225004498816808068ed01b0f880480801607004c58800c0808c810005e0801001d880002a3597e400121a605800080a84b430000088004acb090006e0809b1d00a96c800a08a000002a093074d00002480720802773007068803e0801d6302272c81301f60d4008008064db00221c801e0800a39078f7080a0080015b08001c9017eb100e408000b50800139105799037408006fb01ad40806408018c11ce04880f809197801184177f8003e12469c003c080992900187c80040800dc707c56c800208004a3008ea880040832bc30002708018080293f001aa080240800e6b0511c882c60804b590129c4809650a2e0000a080156703cfcc804a164128000c08002b3da49e0808401e748002e0826ccb0001bc803c0804e2b0100ec803e,
  0x800283009d1080100803cdf004ef0801813b3600092080022301d3d4804007edbc002a080614b0055c880e603776c0102080003d0913b880100804e4f00bd4880320801e890014448006080008339a91880220c9b340030087bbed0000e480845c5c44001808d50df000084801a406ad8003c080044503694080100f1860003cbb2ee8000814265800220aeda4006012768c001a5c69e00028841dd0001a08005d540714480401a883c00ea03c0d80108500a18005a0804d5100051c845820431c001c5c43e4006006b334022a0804e8b0009c8803408001cd080035b03e2e10014046df8000605cb84002802169c001410d90c004008021f501434c804a08025d905692080343f70c8005c99338000420807aa500a57c8010019f74001a0800e27025cd8806605eb04003a0800d3f11bcc8806c254b500002,
  0x19d8140002286798005216f2840188376c6c02b6051858000608000b30faa7c80780801a7d0461948008194bc4000c08006650ba73c804c080028708005270065f500361d61c000380801ebb030d908066080a05b0022dc80120800a315420e0802208606bf0000cc801a0e0038003661b3ac00c408001f705d4bc80202cbc7c000c0800305007984833cb18f7403b20803821003cc0807209ff96700000c801a2b4978002e3ad544015008028db00713480b6358840001223413c00fa3965e8001208b9e210000248020afc904001608c4f97000048803893ff38000a0d47b4001401ce2c0036053000000a080069d01134c800608008cb00bca0808608005cf017194803403d7f4002c0805f770044b4804ca02924000e083cd130003e0801042bf40004201a0f400121c49e8002408000c108000f10c327104be08009d91adff482b2,
  0x913e1b0000108012080068504b8cc80060228a0002e0805b8700d4ac80240edfe4004808190d30000e4816e22ec3000020c1174003610000e5135020803a0815bfb000264851002129400de081595b000c3080aed0284c00240985bc0072080074b002bf8801eba6c54005608353710000a0808a153c4c00249c191c00300bb58c007e080029502ca0880162414040008c7068400160809505000b408002076db400a8315ed400840804031007f04802e080148d034d5880020bc534002a09cad0006608044510030c48042082ae8f0000a080220802d6103ccb483384101ec0126278f6000de0980ec900001c821a08b15ff00003081ce0805093000fe4803008098290098f4804e08008ad07ed388014080243d0165d08030d40770000a0807a27000444803e0857b270001408016095514001e01cc98015c080024baa442080682585300022,
  0x8005cf16e61481e6110bf0004e080031309fb84808401d6cc00e435d1f4001c080a11b0013ec808a05daf800022800b40046080005908001190605b90008250c58000a0f14ac0014a1c2f400180802d1d000ae4820e08004ff004770802a083e0f500003c80fc3e13fc0026b1e0680028024b58000c08135e9003a5080240805b25005ef880cc0801a6900093080380ab64000220800277074dcc80bc08002d708002f5038dc500b808d639d000054803c0804aef0198b4839c2fdbac00e0091024011a400e1000240816b17000118801e566c740016080014b66dbc080480801ecb0025b08030079d7000080481c0003c08009a90024b880120801e2511ea5c8004080e62900309c80f803b54c01540452f400cc0842b9f00050480627ea11800a60800dff00237c806e08000591fa300801e08005c904069c80160800d870073c88050086f385000028803408360d90005708020,
  0x8020b90f34ec8012265518001a6c1c4c0136081102d000108806e405c7401bc087be1d00016c81fe4bc33800b2080024b008124803c0804511007c7480180811d31004be4802c072c5c001603d9c800840800ed500810080300807195011ee08050532a000012080a2b30002fc80720ee568006408001a318177080de080341908d06c83b6080f7690000f880060804cf301afcc80160800b6504e5d0802a2d635400120879ad70000a8801e080060d0b71a48012080cfa900043880443dc6d0005e6e3334001a853880003c04272800a60800dfd07e2f48488098dd4004c08001c9032fdc806c08001c10800377010045001806ca8c00083ecc2c000ca7f0fc000a0c6d50000808008830f26c0805e207c9c006099f4bc0012080057701272080680ed3b000121da2cc00360ae340001008000650800281117ba1004a0803cd100271480c67239800222,
  0x8033eb0064108066aea34c0024202dbc00647fea2c009e0836b390000888262044ba4003208004a301f370802208001c100984c8098080267b0b1fec80820d336800124661f4027ec75538039a03f0e400084795b4000408158c50000fc800eaa759000425c5eac001e070ed000280807dbd000ae080120802a6d01cc5c80140822e79000e14800a08003f50096c0808c8e4dc800520426cc00381a2bc40058080075500225c80181c701c004208004252774108032407bac0010080327b006abc8036081bd9d001440800e08013690bab7483a8081bfef00166481ae2aa728005604189400044ee244003653f988000210fa24004c0aad0c008408082090001bc80960812605004428805608001f7073e048100080438b0054b480920800191d56c6881480801df9002cb880027b4774000c1946cc006ab18cb80006,
  0xc36b4004402353c00541b143c002408004d5107d048034058d940024063c3c001e08009ef002628812e08018d10009ec801c080021d08d3fc80180858b5f0000e4800c0804aed02bddc809e9c6920001637704c002c08000d31579f4802a080040902915880d00c3b8800920807c69000f04804008d6915000024800208005990bd380801e0fb144001608029690108a8806c99264000300804ded027120800c08016c3022c688012027d8c004a08018b30d0c9080ee02fb5c00e6080098f006ab8800441a7e002c6085433700019480822c7c90013ac5b2ac000a1c7a18000e8098c4002a076498007e084ac470002e4801608010c94433d082b8080011b02a2408158185f300084403f180058c5f5c8002a0801f6700d8b480320801ec10508a08064080285b06055880060809c7f002b5c80140803cbf0463fc80220834753000060802608003350287fc80d2,
  0x8019fd070614800e1744e8002e9682d4002c081d3cf00121c805218cea000300471c0000e08006cd0579d48096080788300c928803c23de00003a2f7a74001e08001a33a26908020153310001c98dd98005c0800503079520804c080013300eb088024086b3d50000c0800608032b3000924801412db94009a0800eb96048d88024080009d08000ad3e7c910018261ae0004e080718300044480f00800f470067448498080393d000894828e07a8680014080208900a8508046200cf40002080f241005c6080128aa77400300572240004080060d06060c8024019f1400140801a3f048cec80120800359008b408010080163d03d6e0806202c83c002a10554800460800d81008694804406a79c01ba080016176ad0081580aba10004808089ef0071c0803a020fdc001a033aa8002e0800445504114801e0800c77091c80804a080068311b1e4821008022e50018a484d8,
  0x800f470050008054080121f001fd880dc083e85d0001208024080006506f88881acbf1200029808c6d000781361a0001a415ef4004608011e700216080020801d350164cc801e521b60004608006790289ec8066ad1c48006c08002592ef7708036080136701260c8030080af4f00249c803c08000d308002d70a58f5001413d384002408003471631b480280c744c001e08005d55f09d080ea03aca40002080043f3af5c88030080011b016fe8800607460c00460817861000a2080a20ba48c00960805a67004830802c08001e7008c9880c408003ad00dc50805c08003290059a880760fa08c002004bff4004c42a404002c0800c3128d77c80340802273000edc80300d0b0c007a8effc0004c0801d95049548823c080006708001a5082d91010c0804a0300151880b608122890004f483c6080102b009aa080f60879889000074804008016cf001ecc80421a1150002c699c28001604bb0400cc,
  0x8001af01e2b8804a46e72400180808bff00526483f4080b80f004af4802c08008ad00bfec807c08004c7065de4801a0ddbe8012c080159702cbd0820e0800d3d007284801e830a78003288262c0042154af00034080099b0022f8807408013ed0144808078053dd00004207d68003008005d101d8f880720845ac0024080946d000654800c085f25b0000cc80380800d850f926c800c1474cc000a0214f8002c02cc300004080085f76b0a8800208051f7014e4c801608002f9148e7880f807802801ba08094e10001bc8014096764008e093ac7d00003080724067f401080804d8300d53c80e408000590e75f48002039bf0002a0800c6123b58c806002220401b0081516d00016c826a0800ffd4d3258801208005d10052fc804c080286100062480067f6d4000680796900004059208012c37563000380802e850447e08076222f3c007e08000df08001c9013099005c,
  0x804b6d0004e88186080214f00d2c4811420423c001604e6d80036029c940042081f4ef0001688008a604680060de0808004007c848000c08103e5001950803005ffd000960b793c001e300438000e080062f040ef48052080715d001bd88006081535500030c801e0800097067b60806e03208c000a4eedf0000c089e7a3000018804e01b24c00269394d00196369f240042080008b080011b047b8103b016fd60027c0800fb50058488160080092500292880203be01800940800c5f140d0080060805aef00a6448002080b8070009b080400be890003c047058003c080387d0055808018b6079000420800e350037d4806225fd480024080740002a246e54000c0805b0f01c334807e061d480034080006d0654f080e4415b48006e0cd114006a080075101a7d8800e08b1a450000ac806a5b7448004e0804ad502b374802a,
  0x4c15800a80801357008928800203550c00580203c4008614b6b80070a3a658000e12d36400b80802e5700539480620801ddb005488800a0801369000f3c802a0801db70232e0800c08e89ed000018803caa331000563ab48401da0727d000046ff1680014080b819009d4080040208680002266d7c00360843ced00018881d2080134300522c841408113170003e481280809041005e64808827e73c00e49cff0c000226f1100052082d9a900024c811a08b4d49000018802c0809b950092608016080164500378c800c08007bb03129c8012080020b06c7c8802008001b1022ce880240800241080051b0133f1005402e1180012080ff8b0018ec8046080080f0055c88002ac2ba4000a080017f011640801a080aa1500101c8052085fedb000258803e176e6c001c642684000808005e70b35f4802a08011150eeb108072087c43b000034818c96f67c021c58b25402fa,
  0x80d9f1001b90803c0775980030080006708001010871690026da0aa4003c080067901432c800a0801d6916b4e080069865a4005601d998006409ace000180803fd30006308006091e61500003c80360806d99003948808c0800b2900286080fa080017b6b6c7c80d82a1a3401e00800bcb006144802c065d7c00220805585000a20842e0828157000614801e08002e72bd46880220497c4000c0813559000114801a0803109000578800c087f7e300002080480800883255fb082040800abd0061a88028047dd800c617a3e400867adca0001c0a6d8800320808065004f4c801c08033790345b4803601f9200002b097340006031c900022080015b0271d4807208028c1036d6881440806d25012ba080500801537073c40832208002bd1943648254434824004808001a30a0844808e080016703bc288012080033b6b25fc8062065cc0000a34c9d4000e080050900bad080ae48043c0016,
  0x80024b0189a0807c09e478000e2e162c00100800853147c84801e0800a6f11e8f08036103cbc0012080018502ca6080260804ccd00e6d4802e047ad8003c080243d07db8081b8080022d080026b009411004008001fd08005930111f10020080300d0043d08004080019107e678803213dc6c037808001e708002770532250010082a4970002ac8006081d0ff000d68802405a78000324b5474005808003d15ea8ec803e05c530003c325e380076080033b102fb480980802dc5022fc48046080067f01fb3080b6083b00f00012480640a6a340030030ffc00125b3bd80018819af800060b4cb4010402a70c0070348f3c012e0eddd800b40800f67001f70837801f7c0005808000c50fe0d0800c15001800300802fe7001de880140d6df0000408ca4800420a5f60100000c807a0824a5b0007d0822e08003c70094548018d018f4002a100002f09b81080d8158f6000e8,
  0x212e64004603528000302e446000320e0ccc00840f943c00122b0d90006408023030ca2d8801e080003b30bcf4803e0908f8f0000108028080061700d440811a080a00100036c80a493d00c010608000e30e062880660811435000354802008019ed01669c800a0828ad10004c8800e6b8d8c00640808c53004b0c802c3c273400061e9950023204e08401d072623c01c208002e3005d38809c335950000a082d2bd0006cc80360800d69119f1080ce080cb6500107c8102af07f0001637f3d4005c08000c5080033d0149d5004602538000440803a79001c48802a10759c00420fb56000521c7e7400180429cc001a08055d9004b2881ba0807d4500057c800c0800a93001cbc80780841c4d00020480422869c80098270f28010c08000611a955081680801381001e008134200f980208022ea800564961ec00128bddb8000c,
  0x807853005c5c80a80813865000244804008028210040148012080f175004d88804808530510002288038080070900da48805a0a2c740016080321701c848808c08001850247608052080e2af00060c80360827be70003f0809c080e4550033a8807e080028d08e22480900804eaf003414811609161002f408001df07338881bc08001990186b0800c0810b25004a6880d01741c8003c23e8c0001e221f7c001208061c90005a08096ae6b0400720895525000030802c519e48004008000c708002e302bc390030082dd27000078803614613c001e08001679e49f080420800067098ea4802002bf3c004208016f700ab58800a037674001e0800c311790e880023091ac003c08002591e4de4802208002f9039a9880800801bc5056a38801c9b4ba00026087936d0000748034082856d000564815608008830b7d808012080a4ed0014dc85c609cf96d000010801005373000ae0259bc001e08054d1006dc880200804c610229e88066,
  0x675998005808603e3000198801e037344007408077b9010f8480820800fbb064d10801a167a040010080095f007b0c80260392500016143e44000c080f9370003cc800c08020a1004c74803c136fbc0026080421f00adb0803a0806d2b00029482f60800511003a9082760800347ae51f4810602f5f8008c080019108001cd00b3610018082041100065081b40c613800440801b23001f00807e030524003c01f934005808013d902211c802408044f901440c803c08560cf00009c801808003b35ae94c804e793fb000ea0804f810042fc804ea9c92000240800c6109073880fe08028750062a480780802f7d001f6480b40800115080035b0149a503f008043bd027e0c80720801ad7003b80802208004bd00e64c800e020ea0001c0801df50d84c880860808215003464801011862c0098082c3db00013480a0083311500020480b40800f1702049c80323e6d80001e7a66140010080d5590035dc800e028bc8001e,
  0x800061080075704029101e00804b0d000a50823a08059f5013b3c8002080095f023998803a0806929003da480200be00400340a2f3cd00000c800e08005034238c080040f88c80038d98ba8002e08004690047dc802608144670004a0804c0a8828000e08004095ca49c805201c4280014242420007e08219fb00053c806c080089b015d6c80105914d4000e226ab0006a036ce4005a4557d80042080008908000b5073f8d001419fb040594232444009608013810014688034c022e00020063760002a0801afb003b8c803608021af0b9560801008000530800065060481001a080d0bd004e348004838104003808256f90000648084080e52100010c801c0520440018aa3964003011b374000208007eb41ae0080422fb03400dc0800e350017ac803e0a60a800ba0c44419000004806408001a30451448068080684500217c80347008fc018e080203300e248801208166a3001e648036,
  0x800281198a0481ae02f9e8000e0800049080031d03358502323017b8026a0800e870451a480380800edb01c52c80100859ea500003c8014080917b0003ac803c0424dc00181cf18c004e0800dd30626f8801608004a90058448030082572300054c8038af2d6c0022080031d015168801e08000a708001a30ad10d001a08063b301190880220848b710000cc80140802cef000854803008007550060f480b40803623003b9c8442c8c85000865d7cc40018080003d50722c80a208007510034d0816c08018df0456488182081b5f90003ac8190080adf500099c801e3f54a800140bec30001608001df080032b0150fd007408052ab035d44800a082fad10000a8801e04977c001e080009702db70801a21167c001ca1b3bc00503df03c00240800a6f001934804670e6f0011491e22801b2025b94037208004c1006fe0805e057e34000608000ef0314e88018a3dad8004408791ff0001a0803a08024af080124801e,
  0xd6374010a05a7a000a0082becd000060800e1134f4000ac0273000680800c9500806080121cde3c00c00800d0f1eaf9c80340a5704500000c804208000e901b990802015e8d000ba07f72c002a08a17bf000028816608039b301a4fc818801b4f4008a1b0758005a3bcc240064080a63d00294c803608211c1001410805a10a19c00240ded740018080051500d6448186058a8802d001e6a800020800871002aec80960b47ef900000880ee052c44000c1eb4e4001a24874000660809e3b001eac800a080d88f008220809c386cb8000208000c50800679014bcd005813005c00140800e2f00c3c480e2560da8001802926802185ae828001008003f5006a688080080047f0151b8808807b1680038080015b00cc88800a080002b080006530f5350012601d70000201bbfc00120806e930013b8800c080dd57000190808a06ead4009c,
  0x63c2f000460801f0f00edb4808004130c002a2c92d0006408023f30077e88096080062f38d6248024660f54001e092ef63000018807403b8f0007803b320023a21ef24005808013490d065c80e60807d4d000dd080883d9560000c08092cb000708802a4345d400664487880006080009d085f5c803208000e9012cc880589fd908000608000ad46db448198071b44001e208d10001a0804dc9004fcc8048713e64046c0800a3902da44805ad173c000420800e0936ad7c80387bd24c004608009f700444080181343700014479698000c080003508000c50515910030080009d08001df0278f100160806f1f011bd48020084432100004480160890b800061d9dcc001405af14002208005097b64e080780801fa500399080b00800ce3059650802a06f85c002a138a1800fa087f9b7000024805607acd80064080a3e100258081ee1d49ac00b8,
  0x9e65e000440808f7100057880840c6b90003c080013d0189b880f00a1198000c7a85e00022080440b026e8c803c08000971cda3c800c08015650ce52c802a08019490c1d288048080b201002a18804e080020b05352c800608000831b0480801892a8d0004e0801b83000f3c822463c53c04e6b0246001c879e2f0002a080007f2ebae4801e051680004601b06c00120800053271ad0800608066eb007824801e08000d3080015d03fdc90056659d5c008209efe8003c08004eb610620802a080136900113480060800599006c00800208018b9025bd4801c7f4574005008046c900055c809a080028108bb30800c031b48003208003fd08761c8334083bf0f000054801aa52eb8001c081b5e10004e0802c08019ed017f788076080080f00cbac803044add400480800191223a9481da08001cf0099a882a2080014b21fc74805a08da5c900004080043d1dd80002080dded00719c8006a782f8000c,
  0x6139dc006a04a4d8001e0800f0b00224480ae0800d87152e50815256dc7c026a174098000c108b00000a094e6c00540247a4001208009c711e9e0807a0345d4002e592ef000301cd550018632439c028a03551000460800d8b01407c804808036cd06c534805a0800aab887e808008092c3ef000010807008000e5319c508012247344005608007f71a63c0802205bd7c003c080018501b8ac80420800c07006a80806c44b78800080801ca30014c8802a08000a708001330f28f5002a06d750001202ccd4001cc3a2e4000e1b4d780028223f68000e057784010608002950c030083e6a5776c03d0080390104a73c801aa0f960001808001b10c4ff0800a08002ab0599dc8008080165500196c803008e3fcf00001480960801613013d80804002f100001a11b26400460800043cb19c080840801391047aa8801208008e9c4962c811a,
  0x108d98001a0800dc7023dd4808e080036d01b9788008080405d045ad8804605f2bc0072910c98003c080121f020310801e08025cd00197480440801e4d00635c8088d8009c003808001c900fddc805a08154800300800c11004378803a08004a3052f44801e0800097080017f07c8a9005487228000260805b2b004c0c805a14788000a22b7e1c0118080013d177dbc806208411910001a88246021a64003001a08402fa0811cdb000158832408042430013a0800a07895400063e010000a8088d51700009080480802e570017a0801208000c529e86c801e08005270036c0803c0811197000e588008032488001c080394d030600800c05188800320943c47000014808408278590000ec800c3fba44001e15ddc800c497e5a000180a17f0003c080008b01af58803c0800c73209280802408024dd001d88801e080044302c04c803c053e44006623572800260218540138,
  0x17dc34001601d7a800140abf80006c27891800660450040024028bec001607ac880020080856f00a808804203d6c40124083668900012c8018080009d7b7674801a10000170d8748802a08076b7002794806c08254e9000dac8012030da80180043f7804ba097874b00000c8012116d90000808001330173008060080023968fb4080285ef0500030081d72b0001b0809c03fbb8003812e948005a080013908001b700c555000a0800c6d003420800e0cbca1900000480a2b58740000c0801763002f68809408000ad09c18081d60ae59c00725100d0001c35728800c60a7d3c01b80800859095dbc801c03030c00060b28480026a05e44001608000f108008e9011a01000e08035c306907480240804b0b0005cc8204080529300169480d00800e4b0c48e482d00f55ec00b60801319026cc880640ae7e0001e22cd4c0020086791f0000948016,
  0xbaea0003e7c069c004c0ea1ec000e0805873000ef0801209286f5000014804e080025f0526308036086b6c90000ec809c0800dff0011d4800436e97c02120935e000640800cc7001218809608024a100bd5481e29e6b1803760ef2a4001828b03c00740809b1700044c8046b092f8003008059db006e888002090c2c002a0315e000520800eed0043a48072080259d005fb8816a072254000a169ef00002080351702ce7c80280944dc00de8ee2a00032080038b005d7c801c0800c5f00192c8008080e8a500062c80301c8a9c00ea082d00005a219a84001208007d3041ed8808e087a6cb000024819808013af3e5cec81bc40506c02520807de90008408032080026b01057480040804e670040a4808c08d4d8900001c802e01caa0007a080674501372c801e08024f5007b70801208009d9003f9480fc0af03c009a0808dad009de080a8081402f002130809e,
  0x8509800480a195800300806f7d000ca880a408006ad004a0081fe0803f8b00088c80588900c4009c02c45401760800c9d3a6db08010085a5ab0000308042093eac006008004274d9874805c0e1b5c00640808af50007a4800c080545f005094801808013910130d48014276d7c000a08005a70027a880362e218c00260800ad9001a90801c0800101080031309b7790048080089b0331f881ec3b3b5002ea09028c004208001b708002d70228c9000608006b905f03c801c089db8b000024810a24344001860806f9d0003ec803a081b1450000c080380be010009008000e901985080065e5d640016080006b0800241106789002c5dd46000120376e400161977f0000672a4ac002608014a1011c08801054bef8003c01f7a0002c08001cd3d5868807090bb68028a02425c030a061680007e0804613008c94808a03d0b0003e0800d130219c480107d6874005a,
  0xfe094001e080013d00c39080d808001f700ce40809e0818c65000464800a080052900bc1080840800115080040f013c69005c0800d2d00739080dc08001070800305012739002a080194901b35481161dfb48004c0371a000cc06a99801a008002951110b8800608021f5044f2c80183a3334018c08008e90309ac825808143fb002894809c08018f51fd90c80b20dcff8003e080028104342c80300800f5900455c805e01f7d00096080178d001f5c80600800b47051aec805a08021590007b0802008018370014f0802208004fd008e2c804e51ea30002a05edf40152075bc80222085ccf300023c80a20c8c30000a05e344007208011a100937880783cd30800080802c69000cc88070080018d080020b030be90036080b56f00bdb480240cecc401020801d530019808050080133737b3e080f00803fdd044900818608000ef00f43c804808fbd3b000044800a771b1000d20801df900ee1480120800dff0832f8801a08030bf0032a4808e,
  0xd9b8c0040094254000828fc6c007c08004c102c60480060800c73010608800808002871d759880228bcfd4003cc3554400b40598d4000c0cf8ac0090080032b9e4534805620429000107b8e5000f88a1fa0003c080207d00d118802a207bb4000a08000c5032dc0834a08027d100085482220837fdf00006880040802f41003120808a1a0cac00da08092470055a8807e8b300c00e2196ab8007a126dc4001c0801951001284804806f4ec000c60063c002608000bf2f77e880160811c9b00039c80445d38d40012080011b00fbe0803c08005ab007fa8803001a64800fa0c7fa4007aa907e00346472d640398059c6c003c0813faf00329c80060826243000b20800aafeaa40032048db801a41bc3a0002842189000120801c1300126c801e08003c70092108026049624006604d5880016,
  0x8186cb000290801c08000d31e09d8800c080539f017220802006bce000a008008db073260804a2a13940028080972b00177c805c11b37c00520803e650043e0806c08000fb18292880720b24040218cd909c01ea0800449008160808a080025901e414828a0801aa70086c880c408072ef003a50817a0803533003b048066057870000e2751ac000c036de400700804df90009fc8080080016100c10c80729617f800ba01cf0c000a080fe4d0000f08012080401b05865c801416432c003608051f700044880420804b31000bd4800a080298707d9a0805c0806a91002788801208229cd00016c802a2099500034080166900cfd880060243e40024080021d1c2c0c807201bdb0022a0800241049874827c0804b6d00056c8324055354001c60c804000204da4000060b6164001008118b500024c803c091d940068056d14001042a134002c10ae54003c,
  0x3fd58004c06ccf000123800003b6904cc020080050301b1ac803a0800b15006df8803608199450000fc83081abed403ea1b6638001c08001c95297108020080022d01cb1080180800355547ee0800a06492c00aa081b16700186880040805c5100027080188e32c0000c08001f300b628800e0898540040080a427009144809266f03800101f168800062cd864001e08038e305b680804a074794000a08003f5394368802408081bb000690801408057c5001978801c080503f03baf0803c0802681007ba88002081b70d000adc80284ee3dc00ea0292b001c80800407120c008296105764004608016190591a8806c080003d074e50800c21c858003808004090098d8800408000110de1e0803c026658002408013eb0e142080380800ae501f870828e080296900c05c818a080280300108080140803857002a28804205b2f4000a08002390180c0804a0b5c64000a08043eb01f8788014,
  0x8009fd06fdb080121ba5fc00c00814e9d000a8c803c080a6990032dc8054080b63300a464804211ed880086080016f325c7c8018081079900334c804808012974278a4800a0805e07000708800c1a6eb00048080ba7f0004208012374994004408001cd87fe9c80ac14b9a400300b0d240200d96d84006a366b28005408041bf0159c08020a3d60000240800eb1130da8807008006f1138ca885240ac810013c0808f8d000768801a13991c001e0966b80034081b4ff00054080308d86a0005408095cf0002e880060819345000384800e0802a890b32308004378f1800d493a760001ed322b4004008007370694448056593be80058180000b862488812e758bcc00460801f9901e5a0802c080831b0001d8803627616c009008516b300005c8030092736f000014805ac3e6c800285039580044083c3a10001f082be870bcc0106080074b001ea88020,
  0x800097054690801808f8779000060803e08596b3000064803a20e9b0002401c3f8004e080038f296cdc80060800257010ec0809208012710038bc800a0838f330000a8803c08000bf020790801a082141f0003ac804e050e40000a02fdfc0060080357b000a74806208045530059988222023a5c014e64eb8803260803a4b00650c800a080173300a908802408001150191a0803601c80c003c080013313bb94800e08005c9db9c208178b84730002008008cb002b7080a0080142f005af080500864c79000050808409cbc8003a0800287012f8480980244cc00480421fc009c08000d33f2e4c803408000c5028d9480201f2bb40028087f3db00005480300809c65000cb4802408db29b000054800c380000362e97c8078080009506afa4806276645002d008119050006b08522bc9264000a0801c2704b7388008082b3eb000118801cd610d000540800b570cb8f8801405c560004e08115b1004114800a,
  0x9c11580026139f9400a65115600084034008000c08006bbb0d1808014080023900cbf880060807861000cac801608002dd0385e0804ab262ac001e0800b65056e3080100dde50003e0898ed90000348006080221b005098800608674ab00004c82860e4390005c0800287804fb885b008003776e290880488b59480096080d53700209480a80800ef900a2fc801a0825159000218803cbd4b40001e08087170005d480249bcbac001808004cd7a2f548006109f00003c189638001c024510000c080d4e3000348800268bcc4002a0ba260004e0800097077da4801008164930006b48002080065506a5e08070080227300594080f808060df0016d080043bfce800a4096d00010608009ef0175d4813e4edb4802002acf88016058e708005c081c32b000100815008003716e4560801808000590daad0830c08004250b28c880300a7fa5d000008800c0806b0f0002608028,
  0xcf7668009208011a53d996480e808027d10242ac800c1eb22c01381c4a0c007e0a131000481f63e000fc50b3c8005408b980005c0868d9b000028809a0800cc700b364835a227be00026087d2e500017c8018c87a7c001808000650bcefc8036397648002a09210400ba08040a300050080520848451000144818c0800ffb00126c8024080224b0c3d448092037e8800220800ae515f0fc800e412da8000c4042a0005a082fb7300076c803408013af000e9480024402c00006080206900b2ac80840800ceb1ccacc821c080112d011bcc800c5aba74000a50a798005408018070103e0801a0800bc300246480c4080031d019d34822e0802c8100298882b8080254b002ef8804a28ef4400ae081f5d30004b88034245ac0009c07fc38004a08004b102771c8108167f8c00dc080d0690001148020080166f00ed94800a237be800480800f292905f88048,
  0x7f3fc01320805e9f0029e0801e07a83c015429e62c039205dbc80004080035b064170802a08023dd004254802a3d2d9802ea0802875000bec80720802e0d004630804e05dbec008e15c0a80006071004003e082515d0007d08018139c40000401e7680006080cac300051c80da0801db70039e8806a03666c00600806caf0076ec8042080025f0088e0804e143f7c00906f099c001205f280002c169f48001808038d5002d38808408035b7017e30800a08003fb080095500468d0002088e880012080517901d8e4803c0d95bc01207d25ac05e801ec9400161dbe00001e8fa5f4008a0669900008b8ac6000161a8344002a08008cb003c60800208029750b2a6c807e0281e001da93659c002e163b90002a0b1264002a08171df00028880681e7bf800342f5530000e02201c0076,
  0x250bc00140800935008d2c8052051228003c080321d004da080240801d95002568800609fa6e300000c80ec1fd0ec004608029e9023a78806e080392900ff8c806608003f12e6a008070495c600038080217300433080b4d82228002227c69c0012085e1710002a0809e01d25400640ec964007a084c13300006880e80803c9700eaa8808c3c7100004220c95c0288083632f0004e482ee48c730000a0800053152514809c080011b06d44c80260833421000098804c080073720d06080420803d3700059480ba0814f1500016880780805c7d0027d8802c08316630000e08046080010d080040900e365000e08002f908003350315e9000a07b21c00482bcf14002c04640c000a08007c30110e880a808fcbef0000188042080cf9b00108c803801f2440004080038f02889c80560cf07000301668d000645643a800de082805700084c80060800cb52758808030080247f013c2080660800a9900e5748068,
  0x76f0d4004a0800095021aa0819e085205100002c809c24f3dc043e08094c3000410801608c8665000054802ac41c700018237480005c080669b000488810c080395b00615081220856f0500002c80245c0b9400062bb2180040080011b08004eb01a989000608012df02a9cc80180800f174b2f04805408008ad2d1f8c8020080128f016d8c810c0801df50f1ac4810a0f8a88003a6e847c003c09a8b1300000c805032101c00520801ad71c8eb88128800098004608013810e658c80300803cdd0006fc803608006fb0ce97080620801105004b648054080b52d0001e480e2080015b112ec0803610dba4001e26b8d8004408003fd003f5080e214438402ae0812b3b0000d0805408016eb0021f8804c0800a7b053130801a045bb4028e08037ab02ae608028080095f004d1080a408407e7000088824a88dcac00180800d6900d1ac80846a9dac006c08000e908001a5241495001a08473cf00007080181c2d40008e,
  0x85e36900009c800208007e10cf5f8803022c868000608031670022b48006080f01f0019f08048da288000526fe36406980340840106082603b0007e080ae08030cb0006b4803c10170c002408009710020c480082b2214001c8326ec000808072ef0005fc800a080035f1dcf288050080240505d448801e08003a9019264800c0803e1d02a9048022bdf12000080800737002bd0805808001b15146e0800e0801c2d00356c80547ab76c002a71f4f800a2080159b009df4802e216b8802a0080c8ef004b78820608359ed000364806408000e302d33c80a20800c0b36b910803c080004f1ed3688062a7692c004c15ad7c000601a6d0005c15f9b800b440def000280801b25010d40800208007db190e7c8270433a2c000c081565b0001548064936bc4000c0848abb00020480a2080b5bb0004e080180d5870000608029d5093a148006527bc800020801a2f20628480d0,
  0x70fc98000c08013270082208044083ff7700003880ee1737fc000c04677c01a403e66400740802c1701d824803c375364000c095af2b00001480301a02b40090080296501849c802e081d9510002b88192080025906c62480180801bc5000b1c817c184eec034e08007c9022a608136080125f2ba91c80440805ced001ba480be30b7f0003c09bb980074080007f06b770803608004690893e48028082742700009c80240805c0b000504805a4cfa2800740800aab0ad570800c7abfb8002406c9b000040801c8d00082880421185fc0002080010700f500806c0705c800c0347d58002a080485500191c80ca08011c50126c0805404114800548284b0001a1b7604006408030e503453c80664e973800b403ffc000300801d350550e0802405bd58000e26fccc012408006fb15ef648048080078bb5431c80de081a43d000798801a0475040094,
  0x4f6c4000a08171770012f0809c080eed500019880c0080101f00313880360800a63682d1c804a0497f800280961380002081071500033480b2080a5c50004208060258ba0013408005b31a6c0881f034fb18026c090bc0000c4fefe8000c08072770121908012615904004008003d70186248012053bf800320800a97003f148028309174002008001b7019a0c809047402c019008c205700008480ec080114500288480420800241080031d01ede900783cd3b800220821b9f00014480620800265061840802e0800425080042700c085004a0800025080530804608000590537cc800608555350001c8806608025b101020c8018080eef1002964800e90602001a866b670012802c4800108826b700340721b30017c4f9ca8006012eff80034083fc070002108060b0fd3000020277cc0048080010108001391d1935000a080c64f000858802008001d323646880100800ed118a8a88048,
  0xb1fdec00420829759000078808003d7c80060328b08004eae24340006038020000c1dd7d8000408001eb0800209007c81004e07394400242985e4007815b574013a080c63500090881ae049d34052808c44e9000024820608065e300028080040800dcd0067c8805402a6300054327ca8001221f5ac00200804cf3001984800c0805cf90042748004080045da4313c800e0becb80034080a42100042080420805eb7000294801402df14000a295fe0004a0387a4008a08b222500005880160800be19cf0fc80326315b8000a080011502e68c802c0804bbb005ef4806608034bb0016d08066082b35d000554803c0807a2300091486f0083891d00011c806608003f559bf00801c0800161067f38804204a544005419a5bc00367d0970001e0812ed70009cc8032958ff0024c389078000a0800bcb394e3c800e0b1d893000008801008001cd00eda88002,
  0x21434001c08095e300b19c80a20801a3f0a9620807e82a2bc000c5ea5a401b6080006b08000a34bd3e104f808000ad50d510806e080017b0ad21c806608002cf00ce4880541a6ae0000a08130d90001bc8014080009d08000df04e4f50082a342e0005a09d35c00567759400018a564900066080003d9c8ca480300f37c4002409b5c401da646178004c07455000420800b1b0ccc54805a0800b5700caf8805a0800d0f03e544801208007f70036c080207800002a0c828c02250bbb400ae08000c73681608014080030101d4b88024080739f0067f0807808382c9000100801c0837b730005b880da080457d0027c4809a061aa003da0806427004984809a77095803503d6778000c08454a50000408060045380001c08000a301bb88801e08002831b3a2c80560bf1e000222098140014080026501d7dc805e029cb8001a0818c490013dc8070093766b00003c80800802ed30928e4804c,
  0x803275003e9480a2080066573f44080f2080051b00739c80420800119209c48805407ea700082082cf590000fc804a6322d8001626aad40030080d12d0013d4834208024af0006d8802008254f5000c9881200800943004e2883360647740196a4b05000260802047006f44804008001c1080028d0126e500622711e0009a0804f4902c49c804a08004450078f8806408016750010b0804a0801bd9000a7c80243f238c005208000470b3010802a201c0c00020880fab000038803a0d215c009ed99f18007c089debb00003080420800a2100bcac80500803299009614806449d9640032080032b12a480848008009ef005180831e01d2f4005ad4f350001c0832cf9000048806008004b109feb8807e082d9190001a4800e0801a93059080801c08000d349b1388038080078b1c72d8804c0219c0000e080151f044a1480280853a410001d4807e08aacf90000d88006bec74c006849a03c00e44be74c000c,
  0x2d608004c0c69600018071cd0000c047a7800624439fc001c08349790001a4807a081c91900047880581501f800300837df5000558813a08009fd03c4ac80480800a8b00cd84808806a644001408031a9046a3c842c28766c03d8050734005a033aa0001608002bd01757480120800167080082100bbb1001a08004a307e6ec806611779000184e6620001c024c78000c0802653005bb080060800e3b556e3c803c46134c003603c0600056031d6c002808005bf00371480620c63a0007c080193302362880783429d800380843cbb000058801608075d900648c80720913e730000188090030e88001806ffa801ca59e9e402b208001a3080062b00df7102ca04891c007e080122b00e1a0805e036dd400127773000014322f4800240b5990002808006cd0108c0800c9a60c8000201f6ac006a08009d90eb6508066,
  0x9fdfd100000c80600819c450002648054052c140056080199909b6c880105d568800120801a2f035bd4800208003d711c740801e08006230e6e2480b80abb34001a080403f000460802a2b4e9400600800bdd0020cc80f6080038b005560800608006f704ce1480040acca0500000c800805c50c006c080061f0f3b74807c0806209004044821008015170a617c80ba8c12b804e808024a100065880220a761c001808005030d116c8042025230005408012cd02bff8809c080aa83000150801808007b5cbfa00805608005cf7b4f3c809060c10c00a80800f532dce2c8004b53cec003808021590404d4800ca90864001ecf572800520bf8bc00860803bb90012b8801e32a02c0018049cc402620468d800bc08000ad08001f30634c103cc0a4ea80100080024108007cf0082f90032b2ce3400224d1d800006b50314002a0801c55010c2080320801e171122f48004080072705b704809e,
  0x37dac001e08088ed00555080500800d1323ed30804882b6e000fa1ea7dc00a803a49400f2080062b00a448803408005e7020f70800e3c6a4c0090c5ebdc00760800335005e3880307cfc08002a080166d16416c8014065eb40034a2f8c4058a08019930009108180096792d00001080060810c1f0001f4801c86eefc008c0813adb000304811a262f00003a09b20e300000c8042d2e83800c2157a9c002201bfc000300800713051720800c080010d080031308e4e9002608549a1000064806c5d74d4003c028f6c00243219340018189844008e0803a5106dc68801e080022d0800373008b750054082fb55000054809208002570684708004081f7800960804207003aa4807e0800295005fa083d408003ad0098f8807c5654400468080187700225080da0981b250000148030080128f07f69c802a08003a9004bc88030354c280016a7b2b400021a8478002e,
  0x806c83000f30801a0809b950019c4800a03763800b44abce0001480ec780012675d6c002a080029510ed0080f008026f5045320819e04353401aa9bb610001e0800115018374808806ccb400120703e00072082e87f00006c8096085db7d00003080f8080b005002da080160810a830007d48026067e5800120b34140006081a3bd0007b880469869c400806f5b6400a80ea5ec000a08266800200804c2d0079d8802e080017f08007ed00ffcd0018080089f0027b4804208000c7080013302239900200226280004080109d00e61087401759d002ac0831cc300006880180812c8f003c6880160b77140002080a4cb001b888024dd6110006a73899c0042080003b04378880841d0550000608001b700ecac800e02a938001002f358001e0800d2d138f0c800c080008b08004810284c500120805083010470800c08004cf0f58988020081ded3000098802804de08004e,
  0x8067850003bc819e3d085004140833cef0000b88016080138b22263c8006080004f0be230805c0813363000a48805201d3dc00b408024dd07299c800608001c100a140806208058f90013b4804606c270002a5a864c010e08003d1377580800c0256f8000c0845fa900033080260850d1300002c80160b10d800180800e95033618801a0825bdf00021480100800e5d32fd0c803ccebd6400443a5f04002a080050b00820080221c96ec00380867b7300006480403179c4009c080031d0373d483aa125ec0007e02dbbc0028080096b029fdc8018080dee300059480183efebc00f0080069d0036e482ea08001610ba3a0804609ed44d00000c8042a60c5000060599340050080040f0061e4800c080028743b0dc805208052ff001b188050081a951000aa8800a0c8c7c001a080003d83ba80800c1b7568000c02b3d0003c080036d00fd1880580804a39000a9881e80486980184,
  0xb0de78019008005990059e8817008a4c15000028812ca5203000942c9ce801920835ac70004ec8026099aa8000a6b232c00320800cb9063f80800608349e10007ac8088080094d003f8480a4a3571c00540f4624002e1c91b8006208000a748a7d4804608030cb050ce8808c01e07000660803b71010754805a03bef0009a08b178500002480840800e1d14e68c802a0821e4d0007208044080059f01d2b88004080175d001d70804210000590ce8ec809e02a790007c0669a8055a080017b0514c480be08006bb01a958802a08082250036b4804208266770000f0802a080010f60a494801a08010b1002a988042080ca73003694818408006b9ca27bc80f8344eb4001201b568001008022730010f8804a0805149003acc806a08009250b1a2080b008031db02f440801c02e4b8000e08018430dbe8c80a60a2f60003602e494001e0800fa300f01880660898cf500002480320f0e98010e,
  0x865e0d000060820c0801b9107c618806a376b5400921d96b00598b30fa0000808004fd0036b08012afe07c004c080042dd1970c80d808a811b0000b48012021540004a9c5c54005808001c108001c900fb0500260802fe7002570802a08006d30021d4803a08006f101f818800e0800463021604803a08005090323e8806808008bd00c458807c0804dc9001ad0805041e21000ba9a2064001e155bc0002225617c002c08024f5002c84806608001c95f568880a608018490312cc8026080481900e0c08036080201101198480e8081307f000f9c80b006c124032408068bd000f1c8436019ef0000808018c108f7a0800c08385b10000988006c4a38c0052b6d078005a0801607002454804a2c7d90005e08096a9001794802a0648c000120809ba700b5d4800e080006b0800407034901001c14962800180807e470006a8800644e5e400b6080214f0110e080fa08016a90228cc802a080179f00de1880f8,
  0x8001fd007968800e080177b0105bc80421353f80084083e8790001a081e00804ce7000ce0813246b55c02940805f09000a7c80a23191b0000a40e8f4003008004d5223d1c8042080058f4a3298808c0a7fc000061c082c001c080021d092424801e992940001402d71800163ea2c400140808b210003ac8070080730301416c8038042bb400100801d09024a5c803808002ef084b84809a0800011080008913cb910006080067f08006df00288d0036080014b017a1880367d9afc00500803b1b0007dc802803c71403f60842047000270802031c0700582080685d000cac804e08157a9000e50802e08037f3033894802a0800083080009d140be1000e0800779004184803003a8d4000a03759000984718e000060800bb7054ca4800a074b80001808021e901a5b0808a080055d018e1c8008d596ac00160336000030080007f08001f302ac61000219107400e40302140090080061106d76c800a,
  0x852bef00006480d208003f1004678807609913a700000c80c208002512269b88010080069d5ec998800c0801ef70d7550806e01e35c001cce41ec003633b7f00066080028d2cc7b480d81c26cc0032080d081000230821a0f875400d8085017f00006c804e2ceb90019a08010c909182c84840800b89002754802a08001bb06f54080180809deb0003f0801401ed58004e8391440042425d68001801d18800280846ae7000468801e08008db12909c800834b50c002aa1814801381633d800060837397000064801608219f10012008008080008b080013d1139b100a808433df000220801e0be7140022080412100072080080808923000f508028095c40002008004cf0258808058021cf00078080006d08001eb07f26100620801fe10146b48018080bcd10019548012080144d01bf58803a08251e900009c802402d36c003c080127d0e02bc800e05ced8008201ae5c014a080203300fae081ec,
  0x359700198148b6000084fdc50007c080a9a300c4f880787daa38007e604bfc00de08000830211b0800e5bd14c001e10274800a8028808000c08230cf0001d0803c442288004e01cec4000c02e01c00222115000024080f7bd001a28801a09058cf000014804e080494503a198800c4f1410003608cd99d00001c803608020890008a8801e0827b6f000134812608029230088108076028d34035c080125f00b7d4828c0802e0d000a448032db9190008208479e70001d480481586f4001234fbd8002008199270006c8803c08006c50042a08072082c5eb000c1480de080129704d6c08028a72290015208022e1000bbc801e080017b01ded080ba549e2c000408379910006e480022f0530001211bd8c000c05d6ec0016099ca80006080064900615c80380bd3fb100000480420807807000578805810c4b8000c080032b1bde608032,
  0x8000e5080015b024bed007c88698c016e0800c91355e18803808024850022d880c60802da904975480060803fad005110800608051d301aa7c808a95b2100048080184d07f300808408006ad161d38804c08105a1002160811a89798402a2345688000a080064700b10c803608004258f7318800c08008db5a8d9080320c376c009604934000120800c11044c0c80220a93380038075d58004c080071f08a69080386c71e0008e075804027e0801ca5009e9881ea086c3430001a4809e0c0278002a2082bc000a380310004a0800d850400e4803045e18c000a247998003e027464001e08004ff00c010809008164ad000170800a2ae604001e0805e31029460803208084830002fc807208012b90084b8805a2c7e0c0060080774b007c7c8046151db8001e080020b080028d01fd3500180801f49000a2c809208411b5000088807c081e671000210815c11a468006c080260f0c96c083d8,
  0x176fc0005808000e5011a30804a0804ed700c974801c08004a900906c801e0802a6d00ed4880420800b2903fef4802a080084100807080860373b40022080059f055da0814608001990118348238080034711b46480de08001b7080020b01ff09000608000610a8624805408015170063b480422d3ed00036314bbc0572080010108006a3020ba10016080044f0c1e6c804a0c7760001008005fb77f4c0803204c52c000a083a33d00061880320800b47007ea4804e0801a930067588004082b6f30006c08032081fc4f000bfc801e0802669027b2080120801efd0014b4801c1a06f40018410f94008c080247901de6c83f00800ed50443cc8012ab26a8001e0808261000964804c1688dc001e460788000608006fb00d50c808420e95c005a47cbe000321fc10c001e2bdc8000300803bb700442080548b956800a652e48c010e081bb810000f08078080607900c4e080200800b29005ce08010080050b017640801a,
  0x1ccc740008a6199c000c08020b9009df4802e080008b08006cd02b3e1024867a1d000ba08008e901a644801c02733c00241c46dc0032080e90f002e48807c0800eb9007740801e0d7a6c001e829ff8006e0804c550004cc804208003b9a1d6988010084d5f7000168804402e0c000d2080bf7b003fc480280805dc701bb7c8036080794b0089a0809608297a30009b4815c0853ff500003c802a6ca848000c08001df29aa508008b96600001049ae200056092e9a500001c802e081fd8f00016880cc08005d101a34083080d39f000180807b3500310080880801933000c30806808001f300e860829a10c99401fe080326b0009b080fc08016bd010678802e08001df00d3ec803208026c903b3d8800c08002410109a080221c98e4000608022e103edf0806222adec0006068e0000580833bd70002708060022a70001404d2e8002208016193170dc800205e36000100ce4000020,
  0x800301016e40801c033ee80038112e28002e080b7470026ac804a080586d000e7880be0800d87003a4480060802cad005fa0802c0800dd3095e78809c08000a708001d316913100280800e710b0040808a32f364005001c0dc005e080121f0070b0843e080174101c0bc8078a9053c000608a5afd0000d8800812407800600800f43155cc880820810e1d000774802a0800025080023b078871000811eba0000676f63c0012080010706ac308024bc1c3800180802d1d00933880120a82b400fa0808f590001e0833c0842b77000108800208000d36c320c803c080105100ba04801e08021410681508012080ed6500023c8052080008901e258800e08001af90d214800a080913d000768808003830800160801343007b24804e08000b30f6d50800c2bd4a8001e0814c1100024c806e08103db0007c082f41fee3801b00801ecb03ed88802a9f500c002e080049d0037c88108080244307c788805a08005fbc22a4c808008200c3000c348070,
  0xc85c94001875f674001e08012792297e0801808016550459b080540800d2d0012b880b2080bd190008ac82e4080a8050002e481ae08004b10120c080480802a1d02c0708098054e00003c2d2908001c080bb4f004e30801a080446500acfc80520802ae30309a8802a0811fe3002eec805a3479d0003e087579300014c801008002e31b7fec8090080017b00e34c800608005a70074b88066050bd4001e294a2000320f61f4004214469800060800c953e4f3480b80804ce7005e2c800e3089e0002a05a25400426b361802a0085e34300012883f00800f07008908800a08007cf0023dc800e080e545006418804e084039f00040c801008d09c00186c639c000c836c6400120803db50099908048d7f0400018080077910e6f0801e0800be191ffbc801e4a9628006e0801c1900df0481d8080041b08005d100594d00120387a8009056c8380002080e1bf00626c80224fc0800020,
  0x2623d400c2084d0cf00005880420802f4b0256fc800a08020b9050be0806608019b10010d48012028b9000020800fd92ddc9c801c6aab4400020802b690058d0808e0803f7900045c80080bcca4001608090e900c3a880b40223b0004a080283d00688c801608006850462308002998fb4001c86478c00260267980028083466f00079880f608016e101595481040801e17000c7c813c04859400ea8353680008082af4d00005880a2514b5c003a081680d000210801204fbb4009e08053230004d080e2243e1c0108020d54029608011ef0e9b1081480add60001855a850000c080144d00e0e880140835d790001f080d808014d5001f4080360800551a0bf9480106ac944000e01fb68006a0804d6b02009480081d1a94000c08092570021ac8136080f4a30000f0813e61a04c00560802b6f00c7e8801e17552c001008b1ad300003c8044080011900e4dc800c,
  0x193c60001c0d7c280030080018d06fa68803009c0a8000e0c99d4004e0804bdd000410800a08001cf237f6c80020805aef01050880b231cfa4001208001c10152d0801a08012d1002c14801e326d200028080002b064290806202ef84006c94008401a4080061f020594852c01e7740044081808b0000a4801c080078b0ef9ac80721a46f0001a082a8c003a140e98007206245401e80944647000014802808020330008ac804821b43c001e0802af100a248801a3b8b1400b80801e2b12e3c4801408016090646fc80160800101027180800e0802a2502dcf4800a0810643001350802c064718006a080033501beac80560863ffd000038801834baa801e008018d1007118835207abbc01100801a8700157c80c0555f4c002e0823f590003a880ce0802653002b648004080044f023cac80206d8b0c005e02a5b80198114af8004408002e3009790800a,
  0x8004e10106ec800c080521b01640480de01bf60003c08007795c2c0880740fb0800040080004f0bd000807a04f8ac003c08000e508003d701e12500603396a4004601abf8003c083998f0000f0800c1758780026309404031e15d87003ae0818e4b000fdc80040803daf0063e480360800a397f24e0800c0800989001d888014080022d00f460807003ec40001405dc58008208004cd01752c80020e3c30003a080358f05c61c803084b3f400cc0800b57031e9c80260675c800280680e800022418a4008202e800004a080cd3d00037c80220801231070f68804801edf800240800c9102643080aa0804561001acc800c08002bd02ddc48052080139d049140804a08002950080bc80100804d65008e5c803c0830ae700054c813208007ed00447083b4080062b0e3598811a05481c00862b18d8006408523bd0002408068037070001e08006d30797bc807e08193db000bf8812c,
  0x1bf640016080481d00ee3880aa0846ce5000094802e0801ad70039a88012081516d002d24804a03bdb00060080204d000d3080060810f73002edc819e080085f00b858817e03f69c026c08004270800815003ebd02583dff540094080078d006dd4800e19a72000b40800ad900288880349fa770000e0801345000d4c802473a2040046080047fc0f2a08090a245000018140d30013818b160006808000e96d8f1080100450900030080548f035a90804808058a3003d80801402b65800a80802345000bf8800c0800e1d0027708022080195b0116f48018080060d00dfec802402c19c00903fb0f4002401da3c00aa08028d5003b188262d00d9402b408001a50356ec80de02c3900028062dc0002403679800c008055670318a88050026bd8001e08000fb62ab24804808004fd934b6480840801147000fc480c6080f75100081880640ad8b0007808028310066c08006,
  0x8036f7006bd480649c003c004e08c7013000030803e01d92c00ae0800a810264288072668fec0024a0c6dc0036080011b080025f00ce01008834f7700054080a1350001f885a008042b502dee8830ed1c12c0042110378003c08002b30839f0804e108fac00b408163f90019248028080079f1d1cb480060802e7f0006f0800808008e1006580801c08005db5425688020020cf8003408119390007e08072611c94000e0800829001fa08010032580000c08013ed0059888012085c815000114803c08001fd00840c800e08083d7000470808e17b32c01aa96ce40002a3c4ee4006208005d507d8e8804e0811fdd00037480646968ac01ec08b002f00003c83ae1c587001a02898b000180800b893593e0801e4a7e840034080bd3500032480c80800287023e54805e0800a6303a650803e0822237000794806603986800060ebc34002e3481800090080031340fb60800e,
  0x80017f0ac7c085b0571b600018080312d0005108074080001f0d11c8800a080136700378c804e09d90e90000188068c4f358003a08006fd1d6514802a08003cb080042d010801007e0805975003bac80020801c8108110080180837dbd000610800a09a314700000c801208005f30050e8806212befc000a04c2c000d20801e49000a14803c08003010056048068,
]

theorem S0 : RSFrame.seg 52999929000000 52999929998180 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500051050541155050415450011514115455441451441111555555514451555551500515455455451555514551545551555551155515515545555555455555555515555455551555555555555555551555555555555515555455555455555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999928991808 0x0 D0 7614 = true := by decide +kernel

theorem F : RSFrame.finOK 52999929000000 52999930000000 52999929998180 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004014000104110400014004004100004010404014010000000404100500504014014014100400000400014400104500051050541155050415450011514115455441451441111555555514451555551500515455455451555514551545551555551155515515545555555455555555515555455551555555555555555551555555555555515555455555455555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555551555555555455555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999929 * 1000000 ≤ n → n < 52999930 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999929000000 52999928991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999929 <= b) (hhi : b < 52999930) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999929 52999930 RSData.cov b hb hlo hhi
