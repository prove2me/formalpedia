-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_37_b52999935
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T18:17:52.274488+00:00
-- url     : https://prove2.me/submissions/a0c322d6-01d7-4952-a1b1-3bfa06e0ef5e

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52999935. Every even n in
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
  0x80ac4f001a708012c8ed1c0032076688000c01dd70006c080008b4b5c088040024438008c08a139900008080040800b2905aa6880a248411c00020800641005a7080280805171014ca080020815c1f0000d4809a0e1e58003c530790002a094324f00003c809067566c00540836481000054803c080253d00d6d4801808020ab0999fc8020080017b080020b00a50500a001d76c00180ca1f401087cc22403900a26fd900000c82b80276b400b60db05000e2100002f94d9f4802a080064d00fbb8803208018d7000f148084c33574000a78ebf8000c0810c9f000300806e3781fc004e0b1bc8000c060a1000ba08019a3000d348066786bb0001cac50a800480b4b8800020841ac50004b48090080349d014efc801808aa1e900001c806c0d9954001239a358004c0816333000180804e08002c50333fc806208011a7001ea0802a08024a1003314962a,
  0x800251006bd88010055b4800180800551007d888084080097100ca80801e14751c01082491ec007816548c007808003ad019704802402952c005a0829137000078806680e4c40012190ed8006e0806dc10052e4802a01d63800301ac138001c080017b080024b09eb21000c1425a8004841116800989bb648013e0800bf53a71dc80063528400010194ee00012359784005a0801763035e9880b00c8a58004001bbb80008080028d012bd880040814395000510808607a0a400820800089048840809899ddb000900277f0015c5377480534080a3490012b0805808005c908e020805a0801d090008f48048082092900039c800e08000f10938c0801018792000540bdbe80066080460300d9bc80bc080b17f00253c804c08dfea700006c80140826645000bd480402cd8ac000c0bd6b4000c38000036062ac802a0800185009c308030,
  0x4ebc5c000604175800042ce38000e408044fb002088814c0629e0002432ba6800180b517800cc061f90020808000bf1122008018988530004840d3400030400320002408403970000a880140800b1b8e9f108042080f0350001e4800a08022b7002bc8832a0a327ff00000c833e08001c90800455018839002e0802921009dbc8002080becf001858808404eee0000408a5c1d0000488020301498007008001f300943880f2087ebdb000124823a08000bf01fee0801808d670003408491800a2058e54005c080501b000c5c80580801ba7006a5c80382bc36c0016083f7ab0003c080cc0802867015f4880300805b0f0092288014033b60001c4b44e800801c60a80004080baa10004208014080481d000568807809e37801e608f65403c60800b8d00583080280802c090ca3e080069f6294002a035040004e0800359080048100fce5001808002ef005304800e,
  0x80553d00617480c8080aeb900048480160803103001c988068055fa80022081b66d0005c4800e2ab9c8003a08001f3080039702090500200836ae100013c801208001e708003ad016e4100289ffe700014021188001ea4e714002a080a49b006ad880e42b74b000a2ad012c00c603106000360803c4f00095c8088080be07009aec804a08009070461f080640f0d6800da027fa400be07129800140847b5b0002508060080e6f300289080160800ec3544d7c810815e13c002644fff8027408000596426c0835c03ce38003406eb20000c163ea800720812d61003f3c803c0800dab48f20480560815f970001008058b2d610009c080251300cee8802403b130009e0803d73031f0c807e08057d30025b8802a080366d00314c80180e9af4001c07c7dc0002080028708005f300ec7900f408003d7082e30805c083bc8900011881c60802a5506021c802422caf4002017ca5c0048,
  0x803d2d03b850806c0b7f48001e02db0400081d092c0010c1dbd4003c01eccc017a0800a57021d80801a0800a6701f7e4800a0803847000468805c080004918128080280820f690000f0800e08043b5000cac803c649d3c001c0804a39000d2c800805026c001c7ee7fc000e08ea000010080006110122080320800b2301727c8072bb09e800640321f001b80803fad0612a08024080013308004cd0149a901180819fb100202880c008008f90046c8817c19e5b0007c080ca070001c8820c080ff85001ba080660800abd100e8c8018080312100730c80880800a99011f94802a08021b30daa008312080808f001c8c800c0800ab5028104800e53c5b8001c08005f32013f0802408032a706f40881323ab624007808001df08002d700c3fd000e2d51c8000c08043a5000aa080cc0837351000088803030fcf800ac4dbad0005008071db0030b0804c0801ad501d80880021ce1b4003a08005b3004560804e,
  0x9cde8009077c43800b20809d5b001c5c80aa2dfe60010c3d48f804e8200000b33b1f8801c0801fe10286808008081db070014f08046080726700ffb480180bc13c0030b8fbcc00300b700c0002080b8f90026f0803cc16018006a08017e9000cb48182080385f001160802804fb90001408183bb000218800a0801139001f148026155728007e262b3400e2080f35b0047e88018080019918103881380858aa5000078801e080266f0007bc80980aeae4004e0809bb100c9e08030080755f003500802225242c00325515e80052080025f03bf64800e0801c09001be8800a02e2b4009c03b88c00440801e8900da8c8150023624000c05c3140072080269b004c7880640802f4b001ce0844602547402c8080083345809480180800b8905ba3480380a5e24005808ae5d70000548090080335f02e674807a08028ed000ee0800402383800509b67680004,
  0x80296f00463080068ac67c001608000670800277037ae9006c08217c10003c08090684360002402c80801e808000d3080020902105900b8976c080186089ebc01c8179cdc004204b7c8001a080013710cd2c8012cede6000180803ad500deb080280800d0100756080323a22d4005208b3c8f000018802628c43c008a093238007c032ac000063c549c001e08003fbd60128805c08006bbcfd240802a0800d8b74f3b48324104dbc00361b477800de0801e3d00c304801808002e30244248016080092b5fcee0804e08025ab001d948374080033b03cfbc80d808020e7000b9c80349b805c0140088474b00008c8004958a640018080010d16cc5c80361210e0002a0806a6901167c802408000df5b5f54800e08016ed0d2958800a080146f0041048024a8b4fc00a26e89c8008015d088000a08022630abfcc801882dcc4006e10f8e8006408000c108001fd035e210194,
  0x14e5fc0080020e7c0412c8df60001aa512c40060dc24ac0018080050301748c80106cd8e400320800107174dd8802e59a114000e08033eb0016008058024ff000480839b090000c0801a083928900008c809003560c00a80804ee900b92481240ecf940132a7fc10027616245c000c080015dd95894803c0a508a300000c8020080156b000f2c800678ec18002208066610134dc806835bc24001608001b700bce881400901b0d000028839a057d5c00560817b990001e88088754a8800360e0e2c00200800c9d0b0f2c802ab3b2e8001e7e0b7400660cacd00022080214f0051e480380810445004c3480540802419061e4c8072075c5000c008048cd01051081c808011830db1a08198082ef970000d0801623a6cc00020859c0002e04ae8c0018080c27b000174804e080044504021880300800fa10e7ac8806e1d953c0006,
  0x1961b4001e0803701007780802408004d55aff5880ea08005b303a024800608eee8002a64567c004808029d50090ac804e093724500002880be0f78b4004409418c008808eb6c0092080d8bf0006e08012080184d0222ec802e08001af47e3e08150237a80031a0811641000164803a463d28001202808c00c808006830109b4800c328454007e080451301b6b0801808009d906f9e0811a0977cf100002c8082080008b0817f8804484226000880800e9512081082e8072fc00104080aa1700120880120286f4003604fce8002208497d500006c800e155c7800340803cb5007b6080380801945003250800a0804219001d4c808c08006d3010cfc802a080c101004a50810c080032904003880320804b3b010f7c8274080067f1e1bcc8180080eaad0006fc804e08148fd0011d0800204a21c00348c54f4000e3f7a18007e5684a40024338c54003a081ba3d0002108036,
  0x8088910004148006085c03b0000f0802019255000700887d190000308050129e50000608010871fef14801608a797500001880149ff850004608003f5003a74809c304a34024608005f307cb00835c1c289800660814f3900057480121f682800580800a574b394880020e234c000c02069c0088895104007e1da78000ba08000ad01f0a4802608001df02c84080f4564fd800062fe5240174572c7c00145b3664000c08008f90053cc80240316c40048da6c2c002808004a9080055d00a3d5005c0460ac003c10f24400940800239032dfc80080800b2d722fbc804c0802e93000d2c804a0800d8d0a69e880dc07581000fc374da8000e0800dfd016c0c804208089b9004d0880223d44e406781e66e4000c12345c001a032728001003bec8000e02c0440004cd287c004e0803ea101786880020800eb9009274803c,
  0x8a50cb0000a8801a21eedc00120801cf903a6c0803a080323504284c80a8080177b000c9c801a031528052221be5400363d3328008a19855c02340f6ddc00184d74f400640808b1300849c801e080040900d158803c4e67b0002a09bba4007208010b107a4788044376370004808001c103bd20800a0802ba901511480180c64740032080067f005c788052169824004402619400040801d99080f048062599980003c04a5880040080c775002dd880320804a5d000aac806a087aef70000f0820a080045d0081fc81aa247de80272080169f0044a48136080aa800c208041ef03c124806a0800abd0177c08038081216d000370803c08025190449f881f22719fc008440e82c00160826ba90000c08042085d62b000054800e08016750c24e0801e08008690094cc802808000bf080011501d97d00140806221002924822c0801a3f002d6c80a408003df147fa4808a08006a3136168805e,
  0x800bcb05d2bc81f07aaec4004810dde400086e3f14001e080092b091400802a080048b639a0c803408002e74b6e94843804a64c001a8046a00072085ba2d00013c808a0815593000f2880e4027fa001425719bc00c808fa5c001c0802a1d0048fc800e169118011e0772ec007e0801669003e40807201aa8400020800c11003598801e080299b00c88c80043e31b4003208d2bb10000708010080f2570000f0809e1727a400b408476c005208000e50182b880023ac0cc01901b54fc003c211c5c00260800f17004e20825210199c042a83e57800e632bd24002808003fb2cc2d4804808002230dcfbc800608086e90060f080140aa2797000008803408015b5004ce08054080116f0e1dc88090080cb80006c8b35c0012197e0800263e58dc001e766ba0005e78d35c0080023414004801f094005e,
  0x8004cf0f4ee4808a0801eef061e9082780800bb703518082742a6f4802300d2b680018081a19b000ea8805e5de4b4001808fba4001204fb780026080103d0019c4807e0802441008a5080ae03a67c007008485090000b4802c08000e508001192ad1e5003a0800cb900d4b8800c0cf9f0001214744400300801b050fb25c8008d61d7c006467a424000c080336b02844c804e15be800002022024009a08024d904ac58804a08061c7001364804c29cff4003c080415900270c801a0805a850005f08040081c1170016b08042080060d02349c8062128fc8010609801c0044080ba250031cc81440800c0702d74c831608001a5014ee081500802a650020408048080004f067a70802626499400360868f7100003880660806ceb00d364806c0817afd00016c81420803f590081f08042080ede500029480540800607002dcc80060ab88800aa0770ec00300374fc0018080a9130065bc803c,
  0x937934002808006d3a135ec8084081a4f10001ec800808008db04d24c80300808bd90003bc80c40808f710002dc805401ebc4000caffc44000c080a759004b6c8002080035b00562080180804bbb0186b08006082b1690004848004bac15c001e0805bc900132080061cc98c00060800e5d005118800808045d9000c8880100801b41001008800608002ab26172c8014093ddc001e08004d5072e48801683781c000c0800295205434807e080110b0241f880e40800a931b58208018088d87b000090801e08000a3080062b022ecd006c080016f01262480665eb090001e5f55540042082d3490006f080020802033004f4c801c08c6ca3000054800c0807ba900102c802a08001610900a88030080214905c328801806a848002c0bfe40000c0811ce9000c0880041789e000620830bb300040480c001e6d4005e0802275044fa08024083311b000048802c080b795000800801608000ef015054813e1e7ba800b608000d3136b7c8034,
  0x543f00012080293f0693848002020bd800b27b1b3c000c0800a2100acec817008013df06c94481420800d2d00a068816808000df0800191101b39006e927004003a26e00800b40804d65014be0804e080e5210060b4800c27978c00260805c4d0023e080541012e8005208003a9029d548086796078000a080a3e7007d1c80020709900016080d1b100444c800c080102503732c801e080155f00d5308068b74a2000282dd770002c9986c802461408dc0366080a5a300062081440802a2f0c540880640806e8100021080500800293046310800c025dc8011a0801acf01e4dc805a093fe010000108024080021d031348800c369a7000640805df100034880b40800095084c608072088b9e50000fc805a05a0d80042084148b00003c8054097d6400243ba36c001838a7bc00540800dcd0011f4800c01bd1400d208023830128408176080642700032c801c2cf64c03c8,
  0xdc60400040800463068f1c80120290e80012080202d047e8c800e081c279001dc8803a08cae400140801091006e2c8028195d2c0038080292104466c800a0803c5b000cd88032083bfed00040c8004080a4f30019d4803ed40d400088080064d00cf30808c081ffff0003e8801287117400420801a2f0037308012080332f04b0c4803c2d39ac003a7a3fa0001e080002509d1ac812208009a9004a6080960886ae50000dc827005612c00a611a82800b67e5e340058080002952f83c806c0433d40336c5b7280174082c0270000c0804408009eb152408800c080020b217a60804208992bf00002c804c0800283102c248008086971300014c801c69fce40012080089b00fd68806e09d35d300001c801e081d4af00008080101351e00044089b891000068800c0476c0000a08127bd00017482360c97c002341205d8001c08691eb000120803208003350f2a7c80420806a37004eb88004,
  0x80b633007338804e04ae5c00863d2b900078080023b3be000801808053ef000a70806408112910003d8801e362514000608006530413408012130ecc006e1475c000ca08055510216cc8090a1ca6c0096069ba0007a0980e402dc0be2d400dc32d93c006cd0f0d4017a79b69001e00802681012ff0802c080cf19001e888030080004904fda8801e08005cb003034801c0800089040df48002155cc00046080013d01bfe4801e0800859006018806207a90c002e4d6478006e08003a1017bcc8046080220f0008d0800e080637f000344805267647000260815b3300031c8016029ce8004e43686c0014d74df400840495ac01f80691b403061cfc3000480800cf18d8ce085d41cd448003e08008e901cdec801008009777b3aa4803608006b900dd7080060804efb00099c8012a5c9000006080006708001390e4a15003008001af01104c8008,
  0x8241570000f0805408001c17e2298808c0aced000760804ac30006b480140800e5701f48480280801e1305979c821e080025f00b69080640de318006808016550080c8800605488c007e08005290072b0803c08001e708004cf0188a901a2087887d00002481be0dcef8001208086990001dc802a0801471003aa0805a0808d37000be48022080fc59000948803c08008f900ec7080726c909c00140c234e1000004801608014cb000af8807202ec2c0138080025107040481e008000c7056d9c803e8859e8002a0800f070944cc8082080083f003ab08032ddc45c0006573fa000220acca401160800fa3030b3080a008c8263000030805015c5b0004616a9c403bc0831ead00020c8022100003b080009704c189003e036a1c004e341f90001208021850a567c8090083cfb300025c8042a629f800042a0960006cce6cb800084a91880018080059545c4d8801c0800823710af0800808001379641008034,
  0x8001cf00dd6c8046096390002c080443b005a58801c080346300ec40805a081773500297c8054080040f016b54803021ff54001e08006f100217882ea08a884020208000c701e450802608029a700067c80e402551400064ea9f00004116b68001e0b6a0c005a13f96800244602f000240808a6d00070880a20d6c74006e08000ad080040f02b9d90024080081514cea081060800b9307f9a480c80809cf100175c806606a1c8000a08080210054cc8012080006502db40805a0802abb002814808a08000470974e8c01a08043e10018f4822e08033c1006a48824008523850000b8827c082bc57000c50800a080a28b0002f480141226e401008ae4cc003090084c000c16c524002a51bdd8001e080acf7000aa48024080398300cb4c8002080011908003b30263e1001c082ad1f000468805a148eb400d80800d2d77505c820c089507d00002c804807f18400162ddd70001e081abcf00024c8012,
  0x80576100287881da3a970c0076080081500fd38801408000894126a08046080904100afbc800209df100064080dcc70054a880b4025c20004a833da4009008033ad00af7c805a576f38006402b6500084380000353f98881da04d1cc030203a69000520800a3d0efc0480120801a2306c97880060800989a08e048008934804001208034010458a880040604e0003608011ab0496bc800c17ea9400480801d7d0042b4807805226c00320803ae5000968801e059bf4006c08000d30f2a1c8036080035f056398805a251704031c0800d550025bc800208023d5000d28803402976000620802d6500a574801e0802f29000ee0807e0811c3f0022ac8018115b8c0012102430000c312238001608009351a0db480ae6b685000ec080062b00503880f0080043f0034888132b5c9e40228082b8dd000be480282239ec00060999d9f00001880ba5b281c002c,
  0x80026506306080306da040005408035e70077b880380aab28000c111250009a080077305d42c8092080064d025be88064080025f01563081580800fd101d3c080f63f5e1c000c080028d52c3f4802a08001f301db488018145d78003408012b3001d10800208007790562948016080010f054de0800e080026b02f9b4804c0805f3b006ef4803c080151700603c819e080243d003df8811c0800ab5020980846608057c500eebc800e01eec800340800509146850803608ac9ab0000548014c59adc003410b2c4002008e36c007eaa6cf8000a03414c0024a4fe740042c5203801680801ce1005a788096080002f085df4806e081a6e7001f4080841b6608002868b3380044080099b1e262080640223f8000208095bd0023a4802a1ea24000120c0b54000c10fdfc009c0d2064010608003cb0960c0819a0801b9100356c801c08717ad00003c80a244f1300134,
  0x8007ed1ca054804c08186290001d480140800cfb001ec48004ccf0e4000603985800360802275000aec800608212150001b080180846967000060803e01c13c0022080079d8b67a0800e080f805001bf48076080032b0460c880fc227520009c09c094b0000188038351988003c081e7690010008010080015d08001bb03ab6100180802c81003090801e9595bc001233db900024081985f00256880480800905006978817c030e80013e080076d002ac4805208005ab066c608206081881b00013c808e080008908002cf04585901da0800dc906744c827008000f1b72f3480320803497016dc0800612f79400221975b000566b8b8c001e040138002801c5780030b0d8280030083abcb000168805a067c14002c0809733007f7c8024ca709c001c080006b0800115035575007e08005d10800871002b51000e081dd370007fc801e0800071094a6880540a57f0004e3f136c013608004e108009f7003229019a8bb8d403ca,
  0x2329a400369e2890001a09a20400dc4b5e74012c16ad3c014c08013430bef9c800602a95800068caf7400040800199018714807e08017bf0222788018098e93b000018805a08022730030b4812208004b1003e9081800803983001c1081720f180c03e61336c000360c3c2c000408074b9001dac800c084cc9f00003c8050080079d0228bc8036080195b000d28800408001370278a0808c0800c61015b988028080d21f0018a8800208021350871cc800a08002c50ca26080120a1de4002c43e10c002e0813735001098803201a8b40010080033b17dbdc801808b0467000024809048813c0024b1df5c00786b931c00360429300002080361101f55c8076600960007484dd38001e080c7190003448040080050b01662c80120f3048007a0bc820100000480240801c190ac1e488101f7e64004e080013d01ac208034047148004208005b305e6d4802c,
  0x256c0003a080b28b00078c80ae0390f000bc05e3a8002a0803f0d000e6c80a008004272a1cd48168a3f17c001a08001fd23a7a080f60805a0d02799480e4080538700055480ac08001cf01169485960382a8002847b3f8000e080094f008be480823226f800180800e5703547880560802507000ff4800419f224004453d1e400940802029005484802a080134500447080322530dc00700800c9d1c8a44801208d538500007880180805d17002b38804e08046df0016a4803c080004315558c8024080121d059b74802c0d43fc00340ab027f00000c8032522c580132080eae50008d4825014db7c003208005f312be1080480923d61000040803639302c0004080637d00f6b4825408003dfd3e18483c608000ef010d18809c04b320003a0800b1501083c803c05898c0024080c42d003d5c805016cb340004080815900c5dc800608010c9003858801202e59c003207d650003a,
  0x1e0210011608002b303bac4803009cf4c0010080026508002f501608d001a08005d1005a50804621107400300ee59c000e082b6850000f8802436cc40009a0807b01000c0c8078080d033004a1c80f25298b800e24461b4005c1592d400100807d530002f4800608ce43d000030801a2703bc001c08001fd1ecc548014080154102590c80a00800b118044d480660800dc90b04f0812e081f7e1000e8c858c080433700bfdc80149dbbbc00100e556c000208200f50007d08070080002b143af0800203b9ec005a0801a2d1b38a8802403caf000401294b0002408e2d3f000078806e0800751092824800a080024101a0b883746bf4d0000a08004eb0e0f0480080eec84002a5e5688000608003fb08af348004087a6ab0001748038080125300adfc80040800aab3f9b7c8006080285d0005a0803c08080db000618806c1540b0005a0838baf00036c80a208007eb00601880020804b43001ebc808a,
  0xc60363000004800a0800a1f0074d0801408186790025b880a21b9e8c0004081520300051c801808000fb13643480a40800ceb649d9c8064053514001e0801d5301db208038032030000c7bc8480016083932f0003e4803e08186830000b0810e1af744002e02a558078c0802bbd0961208012080010f6f3b64802672199000340cbb3800500800067080048106c0990058082a665000798800c080417b02b7a0800e080e7fb00032c80100eefd400360289080006120624003e080368b0011908006080055100ade480280839f590003b4801e0800425017ce88086166d8c007608004eb0574e080b60800b571c921c801e0807a9b00419880e8080019102ea28800e0806b950165c4800c0804513000794804008011c5005fc480080477f40100080266502d6fc80fe0800f591090b8801209a90d5000014803001a35c00de080535d000c08801e01c1ec023a088401f00002880641dd03001b00506d000f0,
  0x80038f01e07c825008025bd000cfc8018080067902205c84a60800d5506abc88046024da400b6080035b080050b0087a10034022a58003e0b9da7b0000048012020518001628272c001290d6f80006080165500110480680397dc01963585c00002080029500961480a2027928001208003f5003a34801209be3b7000010802a08003d1017c3c801c18e76c0060081d66f001b9c80420800e270041a080b408000f1080025f0d6f390030080156b0be00880020802e2501c124805408718df00004c809615ea40001c08005e7222318802a047e2c00560c9a18001e081e5cb0009c480ac081e94014c1a29b4025208230650002c883d60800283140d8480720eb7b8001a0800527006cd480220809faf0009f080080804451005a20801c13c06800d401a140000c080144d00aa688022080c5db00725480140806f6500056c80640806221001ddc8006080060d4c27f8805a1e1c1400600807b190042548008,
  0x1c1a4002e03438004a00801079004fc08084082484b0001b8800a0801aad045d44802a08017a501e990802a08006fb003eac807e0b4780003e11101400ba081cfe500029080660800b653d88bc800a08032cb009330804a080092b00982480044c45ec005a0800377014e20802a047bbc0014298a9c00340801bd70dfe8480b6084f6970000d08030097b500256080d6030001a4806e092fa910000288058d6d0e8064a08000f1012cf4800a0812be90008d080360807f5b000684801e08000e90800139034549001408006c58bbd00802aa15ebc00b2066d38001408014b10285208034aba398000801f26800128b702c005e994cc800564d13f4002206cac800141cb1d00004a4a108007e080020b49d4fc8038080050300aa1480040801bef16c7ac801e080265300067881b8080045d0fe5e880f60802c2f001c8480040800fd147e28480241bb37c005405a1d400f8,
  0x83f82900012c80180808dad00285c810e080205f019e008038019e1001860800ed50226dc831e0a4e2bb0000088246080526d01d43480301e0844000a383a48007e0800a13030f9c80060800107044340800e3dada40030080215f00072480be080025f00715880780800565117cd8801e0af9bc000c0642fc0012080047f03876080080800a21001a90801c02b428003c08024050908a082180805789000a30810208002e700515c801608021c1087e408006080006d0273e48048080001d131694801a026230009ac5c2d401f20801d690092b8823c0800cc700a060800a0ae6fc002408000d308002b30198cd005408007cd00557480b408001f301251c804e0800049630c1880b46dcef0000e0829dcd000314803a080024b016fe0807819afd00062082616700088480961169800066080c6a1000c2c80120831133000910805e080f137001c7481dc49c15400963e1c500048080ef710003e0801e0800cfb0278fc8024,
  0x631a4c00720800713004080807808008ef02d51080302f0c10003608000a702a98480181535ac001e0803ee1000978802c71ea0000700800c31003c60804261de7400140d5afc003a08000b51ca400804808092d501095080780bb080009808000ad02b450810217f2b4030c08000ad080010f0a43bd021408018e5033e7c80960800059d832a08048089698b0000908062085954004c020f6400140be954003c08051f702585c8072030670006457ae4800de08033f101e06c801e0808785003d50807e43dab400da080269f02b300806a10f14c003008005cb0030248062021db800221b146400305095a400306999fc00b6080107b01958880101bbd78000e0801f7b00448c8174080094d001ae4807e0800c2f010d388030025df8022c058440001a323f8400300802303007d2c800c080321d00125c802803258c001e084738001e,
  0x86b3650000248122083aea1000070802a08000650800097d2d7cd00e20800059080006b03e7d9002c0800737022520835808003cb179670802608005b300838480640800d87157ca4803e1fd56000640800c0b0062e880da08015c1002e64816c21dc4403540800269018b7c8006025d280050d151c8000c0800119080028309dea10016dcf9a4007208001df13431080020d85a4002a5358f8001e08002598c12cc808a020918002a7f3afc003a090ba0003012c9c00066080671f00189c8030080092f02badc805c0a990c00760804a6b02dc9080180801723216fc0807e08007371a6244806e3736180006080027740a20c80be080413b006ba082de10dce4006608061c90286188118083058100007880fe9351bc02ac08184df001e0480ea0825abf000080802e080027714856c8032486dc000342000005bc9b98808a08001c101a154803e04080800280800ce30046c880500812d2d0006b8800c08016d302f8c0802e,
  0x54704003a08ce7550000308128080085d002840805e080434f00957c803e088d0010000c880045b4e80001a08bf51f000014809a0b02c8001e080050b29162480744def7c0030019f7c0016080091d0d8f18802668fbc4000a08006d312d398801a08009a90580dc80724a60900070408210002c09bee800c4080d7a1002850803608138ef00011481200521c4010e08000c708007eb017e99026008000a70800337017ea9000c080b2bd0003b08006082f16d0007ac810008044f9000f6c83020800a7f0168808012080b11100b35c805a08ed74f00005880300804c21018bc880280800bf515da8880361504d400060800ae73fa980801820703001c20804e5f000414800808006d3004174804e0806bdb001360800a0806b2d0025bc800208041f902790880100ab858003e08429c00460800ad9015360805008003f506d9c080d2023bcc00520258a80048986dd800624793bc00060800a970016b88022,
  0x8e910000c0822ce7000b18805e91f61400323cdda8006a0d8aa400a80800fb300680480ce027c88067008005a700c108820682f58c005e08b4e3b000030801a0d51c400460800e6b09c450801e0805bf1007fbc808a080002911cd00802c31c6e800280638b8000c163d40000802239000420804627000944803c0649640016080016f010338800208206650015ec800c08000e927fafc80123aa978004c08008230095d0800e0b85889000004805a085a40900016081780817e8b0003f0802a7bdc5c000ebc740000901f77e000100801b05022bc080260440a400dc2c663401a65c3c5000041d9ec80032075e24000c08b473100001480c68afb2000040ebd58025408017ff003dd083ea03e6fc00460876e8b0000f080142ede48001608023ad002874804802daa400120b09e8001e1c93d40044,
  0x801de10128ac8060060cb400503591dc001e033878001c08001c10f4890804804e5a000720802e2500165c8006080426100045080061efce4002c023e3c006c0807faf00163480420ddab0004008bd700002080010d08003a10310e5001c0808d0d00eafc809e08084950002f8811833d03800860374cc00280800751004284808a0854a030000a8800208a5ab500007c8018130064001003c7a402420802e1903c200862890a1d0003c9f1158005c02af800040080801d000c0080087b9d3000100804e190185d0801a08141070002b4801c4da2f400320800bcf004900800a2b218c00122fff58002608077b900b984808206fbb8006808026270066e8806424f1e0004808001af02e290803808002a500f820802a08005bf030914803427ad4c004408001c100e5b4802a080013d00ecd8802e06c96c00120acf380038235d080054,
  0x80035b045d74800620be7800560800c410040048042082a13f0002088016080625300075c802a080139f01d0b8800648239400f8080551b00449c801e0b99c00096080614b00737c802e4306f800e422203000500807d590051d0805a082fb8100034c801c0800d8b01cc8c8078080235300c33c8036080005902cdd880801835d800b20806b57000b04807208638a50002408152080351d04eddc847e03666000500803e090557008006080e87500238480486c1574000a0402900032071d7c002207828800500cf3b8007eb5b094006408003fd027e348036541db800060c82bc000c0a8bad300000c8008062fd400720802b7b015ac0809c08032b301358881bc080025100fbf08094042eb800060800611004224803e080127d000fa080660811827000a1c801c080017f009f9c803608001eb00975080183b34c0010801dd90018e08021d70065a484da08021c70126e0802e,
  0x50ab0007c0800bfb00646883da1212ec00181f852c0066080044f17fbd880520de66c00500806727000284807686a9480054035c10000808000ef0800107033e610064b37438003808158b1002de88036080081500262c80ee0801003005be0815e2f272c005a08002232631d0806c0842a67000158800a09de5c100000c801e0802027000dc8802a0800095080009d6add6d00e604bb18004e08152f30011d4801e37d7b0000c0800065080038b0a9df9002218f7ec001208015430024308042486ccc02486a03e4039a117708000e080004f6c919c80040807525000e7c808408284b7000174816408013d500696480a2093e81b00001080840299f800825713ec004208089cf00c6c0801e080281b0107ac8008080844f002414802a08000539686608058088c500036080087101b6b4803008001b1008a0c8104080006102d49c801c23f634045208001150509c08306080831b00a4cc800608020ab13e538803a,
  0x804e850014a0802c080085f42f3b8804208176f3001aa4801c08043f1000e7c837406c104028c17d0fc018205ed0800480801c3d002d58809c08004491bc2008042080caed009194802e01fc2000da071f14003c16601c00cc210c34001009d443300000c800c32e70400020800281caa860803a2cc3c4005a6d33c8004a7b45ec0040296d84001e0800067026118801a081539b0000ac80a00803ec300222c80d2065190029a080003505df0c81520805d1300576880061255dc003a8b1cb8006e08021af010abc80300b5f7c00340806a930193ec811a0807673002a6083060805d670027e4803e080115f001388804e0815fa7000ea4802a26a9f8006c198ef0002a0806d61000ba48004080067f0085748006080addb0007f880020805d31000674800c0800d5500136c800608000c76a01808040304e00001a08046b100042480660804819004d00803002d0a00018,
  0x34509400e408021350075f484e4080058f00a17c8086bcb7780004080201d00b07080327f45ac000cd2346c00483d95c400a6145ea800ec08022f700dd60815002530000300805f110026e0804c5b0698000602eb6c00360800b93001830800808002238c5b8080100801e3d16d16080480803e7700483080c208006d30026ec803a0805a2900049880480801837013db880082e3aa800460804b310209c480bc0389b4004608002771859e8804408001c100ae208060081ff0d0014608010080004f0675c08030083175f000060817408029ab007968824c080008908001751e1da1059608000e90422ec805e01c8a8003c080001708000a32520010020a7dc40002208001010bde94802c97234c001e0800fa7023108804e08002d708004b101133d000a672ca80026082f44100083c80040801d710f0f84802008098b100385c802e05d4f8004408092410020c08036080039708003e5008aed001e6ade5800100801fb5091f98800c,
  0x8006790aae148080081d92300008c805a08007730f9010802a080025129f6cc80162aa6b0003808003ad041e608022029ab401b8080001f1cb4dc807e02d910003008001f7080071f0078110018080006d08000df7fb821003a08020b90375b4801e029e5000c00802e5b0671d080986c0e00004e71dc9400580e43cc000208251dd000590804cc78bb800e60820801000d4c802a08000e5033b0880be033edc0002080b3110002388030080327703752881420802abb0008f4811604e77800a86abea80096127234010608001d30d1e20810471c078006608008e10d4c84829408113bd0004ac8088817efc003e7d4bc800400800a7502b6088072065dcc011a0807e2f002940808a021e64003c08001c12b14b4801808000c11264ec807408000ef18106c80160fb4f000869d3624002807ae5c00a4088190500001c803c8891bc000c0800527094f0c81901e22ec0014,
  0x3cbeb4004819ce34002402035c002a05af2800661a8fdc003a2ddea8003e0fcab4000a1ae9f801a40800d810178b08020a00750001c084d6806600800f7f01fea8807e032fdc004405c0cc00f632744800423f613c0028080024b00648c80320e975000360801069014054802408001df080051701705d008a08022ed0e6228800608005d523064480360800083023e70808202a2940056215da0001c36d908001208000c702c22c808c0385f400229f2d78004404fae000d001fe000020080d1c30011c080120802b4f03109c80120794a800880800b4701fc68815c08000f101b870833c080fd67000168803e0aa51c001e080a98b002d8080a80800edb0036b08030081421f00043080600802ea5017b70804c4c55b8001208000a3080011503bb2d0002d6e7f000120802d430017e4803c04f51c005a324e00005e,
  0x5cb490001008043e7000810803008006410d28d08474080008b03967880200800c2f003608802e08000c508002090698ad002c18236c000a08001f3213a80802608015b50024ac804e0803c5300f1188030080413b004f28802e088a20900008480560800287182090800a035a0c006e080d21100014080c60807dbf001a5c80180809c9d00029c801c043ecc002623b70000040800977002b08800808003b957686880180800f3100eea88022080037302a5c4808c084b44f00023c814e0c354001ce074b2c034e0801b6500e088800217312c000c080d7450001c4802e08002699858f0801408000a35147f8800c1b85900046080015b049d4c814c0803119021b8c806008144950009c48028071214003c080003b82107c8068087c3af00013c8076a58898010205d264009605098800264c799c0024080b61b0001e480188455b4001e08278a50000988028080048b01d7d88002080285d0a6d24804e080667d007ca8802a,
  0x800aa900e990802406d8f800120818d6d0014e48006080013712cd8880064e226c005226e6c800147652e0001008013451530c08006091c5c0026080098f00f818803c1960d000e808038050478e0805402b6c80042080457d01e54c809c080071394adcc822a32a328000a080003d080015b03d9ed001a638260004e0acde400480800e3b0266248034082a65b0000e480b602fba001140f00c800d63cafd40032080049d0325b881aa08001a303729482080e6fdc006e080038f1773e880e40805cbd007d2080060e5c9c0004037e5400069fef4000381292b00052081982b00039c803e0c56f000407060b000021b583c000a08001b100a578806608000d303c8c480b609367a5000020818a24189c02a00800dc92315f48026302fc0001e02c104002a81af1000340efb3800660803d9d007f8c808030fe0c0006,
  0xd01e080014080793f00116080ca0802cb3007194815c08001c9080055d00cda50002b67e90002408070e500110880362fb144000404f2e400500261ac04de080f8c900013880381de13800121e24bc001049a1e400080b4f5c00780800dd53cb77c804205ba8002283e549000be080089f004d1c800c6908f4004e0800985052800802008026cb000740802a0801faf001c64804e09e169100001080100804900006080571f0262ec801402063c012018302c0048080a8e500032c800a091cae900004880260b44f4004267949800280ed9a8008408000c7018e7080360800137051b4c803008000bf22bf848020176af400d60810645000108806e081270700091c80700b681401b698cf70003603678c003208018d7003dc081c008000f101e3c083cc1babd801a44e3ba0001e08003fd0d1cdc801a08121b1000c108036080025701c8d4802a,
  0x8022310236e082ac208388033a0802195025b0c8188940324009476b6b400027870880042ddf7bc00360d5c98000a06c6b40084637134001a03e69800dc0376e000f2080024b011f8c80120468e800220809a61001584801e08eb30d000018802408037df0004b0805408016cf01daa880b427990002e20806c29003b6480620807e7d0142a8801e094c14f000014806c08016150b977c8054081352f0002a4801008350990002f480740c5af400360809efb00062880400800ffd0710b88020165658004c08002ef02e3b08078919b000072080b14d000894815c0800b570019ec808008006790ebf3c8004080c1e700023480500801efd0039c4801e0808b57004480804c080fb3f00043880260804c150006ec80ea0800151016ec8813e0801b7300337c81b00cb3e402ce2ce2f000180803167026be08006080285100846c8012080492b00cab0800c08076b700967880145db8300034,
  0x800b9b002f388172080ff0700011484b0080006b080010d173fdd00fc7f64ac001e21b9d0001a08004c11302a48004501d44006c0802441002ba4801208012d10432d880360802e790b649c8032080227f009dd8800a1b018c000608821ab000078809028ff9800740814c0005a0c484c003c026f0c009a08002413ebaa08036084d833000054801e0802eb701ed38800e024ea4002407f73c001802e6cc006c15c3f400a21e8f380006978ebc0024924fec00580800e5d05b52480d403085c030008011c307fa5c8114193744026e06dc680216049404000e080232f004f908006032a7c00420800b2d05bb808052204f6c00320acce800307fc768004611d1a4001808008e98fcd5480c60802c0900657080242b4298001e0d06d4000208055f3001b5880040c5f40007808014bd1afdf08032080071f002a348006,
  0x5f734c002a055418008208356710002ac80380801f1b000ba4803a0f75f0002c08292f90007e8806c080055d303e00800c092423b00003880120804955008df4801e080ae610025a88016080059f01211480660800fd105f9708080080279b0835f08006080229100118c8132080aeb90001a08088255d500020031a90002e0cdf5c002a072060008a0802c5907278c808608001eb01070083365f28d403609ad974001008034d303798c80120801231007b908042030c9c00362915a000de0805d5502c81480140aa94400421339180036b7ad9c0010090f9c0030080906d00159c80604c9b24001a081a7f100011880b40800d21150a908028af1d600054652b18001e0800f5b08b8248068ac0a2c00340800709011544800c5a8b2c003008000650d203c80621d2768006408053b9000480800e04bbbc00dc077bbc004808a7ba500002480da,
  0x801ca30008e8801819cdb8000e069be4000c05a9c4000a0a4b50009e08041f900067480220822f9d00027080120c08dc0026080015b45980080600800a3900304080be080c24b000684805a0802d07019290804e08007cd15ec7c80080800c8900e7a480360800a6303155880e2d4655c0138ba12cc044cad2d7401d81275540074259cfc001c69f954000617a2d0006808bfa2b000080800a08005510038948038080727700185c80060803eb900091080ca080d82500450c808c0dfc6c0006be800800240800a310032b080401bc750007a2b800400365fe4f0000432a7c800960804cf1000e3480380816fc70003bc81000bd36c001e080187707b390806c561c18000e080bf7100186480c61fa3b000340820533000a988024080018546950083c6080045d006084815c77a15c021c050274001a08011592d6dd080340800059058548803e,
  0x80376101d6ac8042080089b1231f8800220441c000c181f24004c08041cb002cc480025ce1e00012080a7d10006a4800a245dd80018d1e21800ea0a200c002411979c00c2085503900009880060803e0f000584806c080933b00419c801c0801b2f1739dc806e08004070199608046081fcdb00030c8126080264b000eb880c604d22c06d2080c58000e03ee4c001639c2d0000e3a1aa40018037cfc00b214bc20002617413c004009f66a500000c8008064dd4005a080098900bf9080400882831000150805608000c108003cb0146cd00360800281006e08802e47151c0014d92e84007608002c501d118802c08005c94ad950801e9799cc0006024178014e080521901911c82c626a040002e01bfb4003c08002511d961c80480806ceb0071ac805c080023b00f1848328080413502315482000803e8101325c8060286c1c000c0803ebd015a04800a,
  0x8014990029188058080006d080029304efd90006028d940032080a4e1000358801202f144003408036e9016d1c808c08024f7001d5480102344d40080045b84019608004e1037158801a3451fc008a0239c000e219884c003005895c003e83c62002023d9f2c01ce08002c506090081fe08001e708005cb00c865013a08003730b23d0801c045cd80050290048000c080356f00496080400895c9300006080060bd0b40008432944000a0333900050080f7b1004fd080460fad1c00740bcb42b000004803c0801feb00df9c802a0801a230813d0800c08ed680042080060d84ba8c8082080026b00d41083e01cb0b0000c33fcf8005802e1580032083dff10002e4800c68dfec0048081d699000cf4801008003f100c9cc80a808001eb033d2c81f40b9da3b000004827c890f0c005816ad0c002408020a1000e1c800610000491095a8803c02f250005a,
  0x8030ef0043e0802409ee6800620800f4f3df5bc800c0800a9f001b5c806a08097eb000bb880480803517003738800c08001e7138780805a5b2924004408e93c00ca080240b00117080543dbd08000604629c00740847161000064804020c73c002408db94001808007d30079bc801e0800e59007ce0801e080215f00087c81a0080001f080015bd41305028003611401380849811000054801401beec00c006687400dc2a9aec01080800905006bac807e080078b00cca880900800e3b32b9388050038ca8000408002cf00ad40806e0800c2f02eeec803c0800dfd0073948060080035908004d5004d55005a08002a519dc68804010bca800480725e800b008016db015928809606d6b400be042720019a080007f0800665022f9d021408176ad0000e4803e13f598004208002e3064bf48028093533700003c803e273ce8001c0808fd5000780805a0800511010c5c809e083596f00011080060802669000e0c80f6,
  0x80088304ced480060824269000908804038f9b800f20c458c0028080028301a844802c0805d3d00137c807e21922001141501a80238080ffef000198800c080292300a5f08078080077300d980800e1524ec0058082b897000204802a0b8620013eb1078c01e802f06c00a2080075500a27081f6081a2bd00023480320805551000b80809008552a70000e08114104fa800060335540058a6b924004a0c5f38003a0803af30499bc801e4faf880012080f1210023f480982d56a4005e692e380030080042d007db880600800515008268803809c142b00000880825768340030080017f0d90d48080097edc00180c7f32f00000485a6080048b00359880b408020ed06c4d082ac080051b2e1bd880041a34300042080beb10046748012080067f0048d88006081b5650004bc80840801d9500cd8c803203c230000408139f1001b7880260801159094e8c801608001f3025a708018,
  0x8107c30016fc8106172ed800a233b48400080801d090fe434801e0aa1b8003408510e9000060802a5fbc14001e08030a30911d0804a0800c310a578480340810aa50001a4807a0800b65789e6080fc0298a80574121380000cd1d108001a081833b000dc4800c08000470800053850ad50070172d7c0014086b4c01b618981800043998a00030080721700b1c0800c08004932d6528801a080135d01d72c801808048f70085dc802e08015051c8c48800c0800acfa20ed0802a0800043080041908b1ad000608004fd0053708054bb31e8008c0418d0005a0800335120bcc809408126ef00053480e469cabc014a0800b6f001ab8808c080059500a460809607c1b40030d6cd8c01f01c0f14017c36e4640208080022d22fe6c81288ccddc0034592fec005a0e4300001402fab8001008005ab00bc588006026db4008c0802063056f3c8006080148d002968802a,
  0x82d43900023481ce38d330003e10111c003008fc3c001217d6b00006692f3c004e084400f000508806c08002c50091f0804e1b7bbc0118027d74007a11f3f0006c080050b0044a8816c3f3de0013e19044c00e004f304003c0806c9100ff4480760800115043c80802a0807bd300027c804208001f3049ea8808008026150442e88082080d141000234805c0802795003ebc80b80842f2f000054802601eef000c6080275300d8f4800c08114350000d480420a6b28300000880700800419005c58802a122454000c080032b0149dc801a0b6468002a0801ad709d87c806008003f101b3a482f809cf22900000c82d20800b032878a080401dfee0001215f834006264f61800163a5abc003e0801459004af0800a424d04000e0d8fa000c40a53180060080700f00232880440fbff001b408c1397000048805002cb1800280201a8004a,
  0x80015d0411908036026c7c001a08051e30007d0803a09753c009c0648e40024024414005c081985f00013c81360dd62800c83a415803e408084e3000940806608013c3001bbc80040805afb00123c80c24a7de8004c080b11d000810803c0805a9500b328805608078ad016594801c736134000e0a64fb3000008803ac18edc001808228bb00039c801808000470bcde48002020f80008a080033701286c80107dea1c003208005cb0f0ec88022080021d0fc5dc80060802a550347e8801a094efb1000014801e0754b8000a01ea8c006e5ff8480040080038b238a28811c08083dd005680802208004270095ac801208031a90801d8800c18e10000da3173240166080044300a08082ca080501b017e5c813e08036b9004470800e08005150154cc806011687c0076be9de80042c8b6d400f0080392501398c80065140c8002c2b736000580809caf009e108042,
  0x5f85d80012080017501eb7c803608002dd1399c8804401f3a0004617c3c400845a4e54000608021af01158080780780f001700a3869300001080d20c40ac029a0819d87000698802802d6a800260800ae5001a74810208003fd003868800c080166f003a6080b445329801c0080094308e87880a808012c101d3e880decbf6c40008080010d080032b0270f5000c0803e2902e00480300804903000b8c8004080122b08fc7c807e08016690056a0804a08006f1025054801c02f09400720803a3100cb108024080050b0109c88066080820700800481aa6662e800f003cd08032008da5a30000388066ad94a4002a08001bb00dd78802a08183b30000a4800608000df01b9688004080b2a90007e0804a08001eb080037300ca4d000a0800241012be8803802cf780004080047f0069c08096050fc4001414e58c00821b42d800d40801ecb001540811a56757401840c2c7c00267ae3480034,
  0x80011b04920086020ca1bc00540fdb7c000a50f3400012080025903ddc4802644adf0000a08049df000d44802c020bdc00482e69ac00600801511113834804008002770a61c4803608243d7000138801e0800151080032900d1dd0060080050b00309c8068023f84002a0800cfb0012e880281c7e380050080129701c86880ca0fe21400b00800a7b25de94805418df0400dc08002d702ae9482eac91250002e0d30140530ac7fcc00060801951001be88042080122900587c801c504d5c00560806209008bc0800a26db64000c080020b2e449c800207c070003a080b8af003624801e021de000500804c33000dc0809412bb6800140801c27009fd0802408032ad0059188040080153d007428806e0800241010214802208045c702e098801e01ccec008a3c6d38000e08fdb0500002c800a03b0580038698228001c083f4570002a0800e177b5c0046,
  0x15922c026e5b27500104080649f0084f8822e08000fb018c1c800a0806d250004c8800c7dc940001215c924001e415b60002c951bf80052045504004e08070a501bb288012080b0b10001a48014080739f00cb84805e080321d0006c080440800925146cc88058080006b04549881ca06d184002e01c4e8029408002bd006ab08012080021d0135fc8014217a6c003a08122270000f0804e0276240074210be400cc089455f00004483ae01b008009004c0d800244a5ab00052080dd17003bac80060a7460004a0802af1000694802408e4e7500001c8048081832f00051480961684d800a208445e5000034806a243b7000ea08003b984801c80a2254aa8003008000df08002e3035fb9003808011390015e880183841480028033138000808000b301ba5881120294540060023424000c080007103e19c809e08008e900d840806602c75c003a,
  0x76c820001686dec4001a11e4c0000c03a4a8003608045130175f48018b9cc1400040804b1300efdc8042059700003e0816ebf000104800a02f49000c613a52c00a4080539500185c800a0f32580044080e879005500805a08001b1b40ba480540814b7b0003dc81de3ea94804a40801933007da0828e2ee9cc0132032460001e08e0e0300003c80140802a970037b480120500f8001e08058f9008b1c800c08007f70509ec8054019f0400460801d4108ca30807e1fa5a400365393b8001a080d559001c8480544d5154003c08000c5080011917e3fd001c082a5ab0000e480c802c29c001208012fd00a11880e8080178d10d9288030081a9450018d880503cf3e8007617313c001413518402041e60c400960c0a1001960801f99025bfc800e06aeb80006080145900887c80280ce43c004e0801f67141b10802c1637980006,
  0x11490c018e1f2ee0004e080022d1026748054080202900a90c823e082dff100036080560e039c00040801d23025cd4801e12abf000200803347003c50821c0802417005f7883d217e1b4004009a043100000c80a208152bf0006f0801e231f24004e08c508006657a20c003008003e500f2ac805010c72c0012761308005a0804ffd000dfc803c67172c000408048ef00066c803c76fb8400140315f40030af2f1400a6080020900970880482aeb080036096784300002480062f7d8000120801183000e0480e00801345001204801608052db0003f0800605ec2c006807ae9c004e080017b01a8a8800a1ab62c003208017c903538080480803103000b3080220801b590189b480c008006bb08007450032dd078210000b3a1472880e24a4aa400cc01cfa40020080022d5c8a54805e080d3930072308038080006706ea20802e080044f006b1c802608008db009f08800c,
  0x148954001c08008bf07962c80509d879c0042053e48003c08013f304636080405fd96000020801d350055c480d80839f13000244835a2375d8002808039cd036048800608000e91022348030080179b0063b4801e08005d100f6c0863e080017b035ee4800c0807f6100985c80520805723000468806006c5e8001e06228c001ea3ef300026080089b001aec8042074a80002e01eb04000e0804511003e18801e10000430749448010080014b0800185083f7d0084080164f02bbb48020202edc00240802e9d0005b4803a3270d8000e08007ed7a183c8042180638000a08238e500095480740803dcf00082c80a60800c0b28e9c0806876849001c883ad6000820806b95000294803ed2c5e0002a253a240004081ea5700063c80480801e3d00657c804e037c980006080030503702c801e085da550000308014080cc19001408802e080148d14d8f4803c0800871363d8c808001a3a4004c,
  0xb6b40064608000c5b983a4804408c9840048080b8cd0020bc80a23845d8000a080179f002c7c801463fa940010089c205000054802c1c765c002808003fd008f64804408ebac011808009fd0545c4811c0c44b35000004801c0d7d5400260802351001ae0800c0564e800160801d5d00cce4802608451db00007080340857fd70003188030a235e8002a080062bb1407480440800a7b3883cc803c0bdffb7000004802808004a90a8bf4800c08026b304575c804218be3800902c9a1800500802cb307c528800a1557cc00320713b0013e080c5090042ec807603487801882c2118055c05c82001322c6b2c000e08003470093e08004080cf79000408806e0a1d5c0042173938001e086b2450000c4800408008150107c4801a05e58000100e55600044036bf8004608038e1001cbc8078bc4e64003e0800133b267e080340477180002,
  0x25d10008c13f018004208041b7001edc80640803d2100927c802c377a040004298ee400180807087000444803e080020b02bf608058080040700f2708074080003d08003b90f1059000a080e6bd000b648072083408b000270802a0819c5b000174801e0800095080026503fa8100540c4c0800548e5ed000260830aaf00067c81380a8284004817fd64004009b70c00840800125080074b00f6cd0012906198002401fbf0003c08002d7518b988068080425302150880be0809c7f00f33c81440806d2b00093c819a0800fb5007f10836408007bb00e718801809275f1000048802408075e50013b0803611a30c000e0802f8302b9788024a0b2e000460837bf10000e4801208049b5014df0809208000e3111e2480164a286000aa080275f000b2c8046070080003c08008210d72f8801808004d501324880aa08fc38b00001c8006312dd800a2080139f18091c813225d3b0000c0800dcd45e228805e1457f4015e,
  0x80063d004a448072080026900d478800c08005cf0043d0800c4eb9c80076066e7c01b201b638007c0800071080013304059100900816e9b0002108032080039708cccc80b408004190100dc801c08000c508003fd0236f5005a08001af0222188104025b70000408027730047e880321912b400126c9a400060520900005203d64400c82abb24006605200000b4080006b08001bb04d84900160800b9b0014f4802610c960004e0802a6d01e5148028080cbd500029480d4d4497c00e40800095080046303049500460800c9d29cef8802621902c0070182e14000e0801517001f10802208001cd09fa2c801408005ab01d3a48006081dc6b0000b8809c1435c0000a08008c35af7bc8062151108002808449750000a880060a95e4004e0800065442ef080f005ae7000f608026ad01bb1c80d4024b6c04e6080137b0ef530801808000971ff10080b8365a90007e1b75fc002c72da2c0016,
  0x8016a90108e480080801591002804803408015371233e4815e08003e5018260819e03f7c402980aef54003c2c2c44005a08005cf00a308802408014bd0a74c0808408001cf012b88800e027154002411330c0004080023b40731c8044080207d0aeea480160c1f08000808005ab0096b8801e0804a3900d594804659bec000a208101bd000894803c08010733b8a6484b608068450008e8800e085b81700014c801c50778c006e7fa04800fc62f2d00108ab93a00136083a795000054802008002b30a283c803a3b07c000507a95a000342399e80084af2ab0000c624618004a08005cb0800989002715009a08187ab000450802009e01fd00001080221f96bc008c0800fa7003ddc80de02aff8003c080052f277b80804e08002396bad7c808208018b906a560828e083db9b0001748366a24a88006c3e77e0000e081db57000934800409768c001404483c0024,
  0x5fe6800080801c4b003bc880160840cc0014070654000608004b100a70880a8c31538002e08abd09000084806e08001bb021fd08082080078d0029348030c16b2400320861181000298811a084d8310003a480d0080575f00036c80808ea6fc004e0802441053c48809c01e5c0010c3e19d8006c080041b07d19082580c31e000b634660c00520827b950007b080060803df302619c801e498b58006808025f70091b880dc08002777089c080600802dc500168080e03b66c0001c0800d850106688008046ca80012080ed11000124802a037f000162ce4d7c00ea19ee0802463b52f400d608004b10067b0801846980000246139c800d20844bbb0002dc8026080425b01cb2880fa13691402d808007cd002c9c808a0800fad009af0805a0c89e59000004807899904c001e08001cf03da5080040809ba7009c48801e7e459c00021c3498000a,
  0x77b3400049383f4000e0805bb102576880b44bb1e000481f5e30004208031c700ed44802a08020ab01fb688012086d6cf0000dc8046086da8005c0866211000070803a0802b6d05c01c801808013d9004a1c80860801b910202a0800c04ef98009a23646c009c0800161022074822e080040700aec08038080089b002590807e08000df02ed24805419ff7c018025182400480800d85291b0c800404a88c003c08050030394bc80a408018df092fbc8054439d2c001608000ad1b870080183b6250000c0800301017a4880080800925028108802408fc2000540800eef077288805a088e3a30000ec82620bd6c001640a1a280024092810000408007e1002dd8800e03da9c004008007cd00627c802a0420480030b214d800140a47100070aa3130004e08001f30545048294327ffc009208447d9000098808e080035b00ad34823c080d4890009948016,
  0x8001f70b3440800608002f919f0fc80424a41100018030080004c44f0e80032046384016c05c1cc02ba0aa27800060827cf700034c801e16b8f0000a08000e901ed2c80aa078ec800360824ed5000754801e0800b2900c4a0801e583d0c005a5844b00046a4399400300822e85000fb480360800ffb00367880120800eef00324c805a08031b1009540809e08002ab01093c837c26d2dc0002080021d07317880d612e07c0018081995500057c8006c8d42000180ab5d0005601c0e4009008011e706572c801c0800df306113480084078cc000c10a9b400780801e490751fc80460800097080015b0270d9004e46c37403064ffc20006c518e98004a03572c00303ac8040030089b3400b807a76c02ac0803c65002c7c828e379110008408001eb163548802c081473d0000b08018abc580002808005ad08006a3003db10002,
  0x8008830143a0806659d354006c0204e400c808029e30074b4803006564400ca08017bf23308880440a5730001c019f0800ae08453b3000114802008043e700041c807c0800be1001adc805c0800fad06b74c801608006d90d1700801408001d308006cd00c579001c08040f9024360800205bd3c000a080306701f6c880f20800cc77b08d4820208053ab0004208150080008307200080720802719004f44802c0c2df4005208058a30004e0822408112ed0008f882740800f470273308044a29ed8001ed5a9b4000c43f42c000a0800c83003c00802608009c70031e480460240780072c7e15c0002081001b0007c08022a3b414000e50c0e0000c066e3800e275d1f4000c0390fc01b60a758000260a59ac002a60d2e000482524f0007808005bf003da0801c03a81802a8080d91b000118807607ce2400d207ad4800ba17b3d4004a,
  0x3d37400020803fe9030e0081680d2170012c08016971f12a884ba080019108002090d9b2500f00801cf9009a5c802408003b351360c80600346740072080809501111880780806629007d588066084cd6300012c80020800ffd00b3c8801208020a1002ddc803a0803139007a408078109cb000146872f80006084dd7100011c8024103c0400fa08050b70023a080322de2f4002808014b700684c80fc04614c018898f72c0010c97fd400143e16740084080038b0f7a74808a080062f564dc08300080a65100044080220a566c001a098e780028316a88035608033d300af1c8102068218001208713400460bd9180024069d50007e16dd0c00189b7bdc004a2fe8d0009a11511c003e08053f30027e0803a08002a500af5c80482b413c0068455b6c00160800ab5024ea080360820ac700057c80549f161400060800bc30026408030,
  0x9c614002801c86c00360800397004668800808002ab0a51b8801c0801d1b0275a0803802d890005a3b9104002e0804be5003de080a2024894018c083a7810002f4802a02a3f000180806df7000300801e08022db0028d4802c08068030058b4800c0800aa900260c80a8080269b007cfc804808003ad007d3c8084080dd1500095c80dc191c0401f4832b4401ea04b558001208005570cdc4480320804e4f0005f0804008011a108af3080960800223ac05fc805608008bd9209c8800408643000381c23200012dcfe04006402118c00665eeb880144dd16600056d6d4f40028099cb400721b97800014721f8800ae046e4400c40b346c0008080610f001dd4804e07b598000c68abb0003001a810003a600894002a24c138011c0e971000400731d0002a1003740008b0c6a40034,
  0x800f5b0a85b880d8298cf800328ebfa4002a0802ae3047770800c6bc158002e08003970800593008cc5008408000b508001190194c500da08036b9042800800c317a680012086c0c000ccaf09400180810ad70030f4802208a6f0100004880ea0801669032124826a080451100069080c6049b0c00ba16ed50003c0859761000048801401c9f0004004f3b0000608a691300002480261bf59800241e87d0015611b5d4001e0802a010267c8802a08063c500300480340802419094fbc808c393a7c019e1ba178012c0800e1d012b80804008003c716f5008006a9a8a400020800265022c90803a08085090017f48066856470002c01b84800780801541003b488324172c60020e04c4f4001e085ed8001a0808baf0054c480640301ec003c5b316400120dca10007a080db9100283c800a03766800188e5318001a1a999c0030,
  0x819cc3001854801a080575f01b6d0800c080016108001c10566f900122e248400100800955780ffc807817469c008c08068450014fc807208018eb00122885e608002652047ec800628c9b0001808425c3000540802008003735cf080804608002cf0a9ac48030081878d002694800603c7c80056080634f0075448018087afc007cb23e2401d0080605300032c801c241314001208083b9007cf8800c08005ad1caca0800e07d8f4002408000a3150cac817e08003f5cee7408020080013da66900804609b9c7900000c805a02bec00006b2f854000802b87400840942847000014803608007511ca870836475a7e801e80800ed1361f28800c083e1e50000808016855654001a080030500a460800a080300d029f7c802c02bc54010e108728009a08cc395000024800601f1e8004e081ab9d00048c802608001cf0480d0804608005810060cc808c029dec007c08015910024e482fc661f7c0022,
  0x800c41308488807001fba8002008d328001e02c12c000608005bf0a2970800a26238c0006634cb00068080015b08001cf014ec1003408004250f29b88068635398002202a99c012e2073580004080009d1148a0801208095ad0041f480300289ec00500801faf002d8c80a808005274ffc3c80ba44bec8012c0664a0008a0839fc009608002f511e6a0802e0c71940618080edfb000d8c80020800239020d5080520708cc001208006df64a2f8800c0802b5507c23080300800977035250801205c43c000e0802309003a3080280800d4f002e80800c080106902a9a880965deb7400068cdb10002cd057d8005e02cf34002a08038b700070880aa0801c55000974808404ce1c00520800859008b08800ec29e24000a080215b002268801e081911100059480360800511017eb08044022df800460800a39026b748332080914f0004b880700819dab0007f8802a,
  0x34c7c0010080079f00972c807a7bd7d8001e0a6064005808016450096b480860800527028ac0804c4dc178005a08018eb09ef34801210c7d00020084a30005208000b5070b548032020368004204b674000c0a6dec0030080005904ad04801608534d30001e082783374900154080977f0006a880422251d4055a0ca370000608022bd002b64804e117848003a08001910620ac803608030ef002f8880360856d4000205b018001c080007103cea0805c0805aa90011f880300800125080041b00fb49000a0800cfb075924802c081270d0006bc801001aa24008408007db01c0d480260810aa50001e8804008000617b9e5880923ed1c400820856ac10000c0800e1b196401d20800313059e80801a03cae4002e081ec470000f080205fb61001c029bcb005e8080157f00882080a20808fef000ccc801208005ab005da88044045f10001e08005db1f570c804e,
  0x88f491000080803008013ff0096a0805a080b71300035c80120800a7500e96880280801ba7000af880600800827005958801208002dd009b3480420804dd7000630803c0803ffd03e4d88038286a3800820fb4cc002c080a4c300d27c80c408008533fbbbc818e08055d900326882ee61df2c0372080094f02e91880820800eb7009da4804e07d688005a0252cc00120447f00030080a0fd001710801413c85800acde25b0008a08021b513deec803c2cf7e40002080061f03ca00800c0800f0d052e3880340800ac100b28080180800bcf002790800206895c003a2e0ed8002008004a9007198806c06f7400022267abc0032087a7d7000038801c080005302ec20800c08004690a5828801a080015b018eb480b808002bd4053848084b4480c00860970f000b8080084100222080f0080006b03bac08206094a96100001481e488d9dc00380832183000064830a0804bbb00169880c2080271900a024800c,
  0x801145002bbc80020800e57001db08030080cd150008f080700801517240bd08008038140007c0809c67000a3880020800313080050b00845d000a293490001e080021d02a504803c052f5c0060080027702277c80500813f61000a648046080064d05b77080f208001cf7b7d14832808002bd315a7480263f5650003c0809275001688807211f2fc00600817c5700016c809c0809b4500397c800a080bd1900709880aa08002510c96f480d6081b8bf0002e88048080153d025c38808a29bd7c000e4adf6801840800133012de0802a080075100246c803808c343f00001c802808002690d15bc80020269f80076bf036400b008000490dff04838208005f300c4f8801e04887c00420d9ab80014030b500028135fc000cc2ba298016a13ba940054080465d02f91480340802135000ce4809e154f88000a080a21300513c801a080099b007240805e08000bf0137648050080193102384c805e01ebe80014,
  0x8078a100445080640800fa7001548801239e75400120801cc900aaa080021c33040024a138dc003c080035b01b33480060362f0004c080358f00700880a808014cb128238812e080003d08001194025a54504080503f01184c808a084b78100007080280800d2b0020a0806008007270634e080aa08012af0034f4804c391ca402240802275000af480060800161080055d0106a1001e080125300c4fc800a08002b3008670801401f82800040805b25003120800c089daf500004880420f9e340012072ea0009608182ed0016a4801411ca2c000a08569150001c8801a08001fd3411dc80b2053be0008c23a188008264a01c00ce0f6a880016b8572c001e0236400032080020906e29480341161cc00480872bc500014484640dcc3c003c080002f08000ef3460f500160800025127ed8c1e008003cbcbf59881f2145a1c0002040ab0009673e9ac005e08080ab000288805006b168009a,
  0x802965006b00801008000e90848a08054207ac80036094b0c0018080006508001b15039dd00da0809887003188803c086ce87000050803c0b9de8000a08003fb0279fc80300800f670744e48024080274d00570c8104080bfdd001bc480ea0800233006f2083540563d800ac08d42af000060800c08002cfcce56880120811d4d00018c800808194f500058c8028080c03b000dd4800e080055700ca1880640816ef5001320804e080041b006f0c80d80d37c4004a057e0000281e6b10000c026628001e26ecd4003808008210155cc803a0800d8500ec2880020803e0f009e5c8192098470000c0800bc3422dc8803008087710020c8805a0ac28c00060800aa90273e88034181b90004aa02d240208080f25f00042c82f6080249b0014e0821c08002d7a5e4c8821a2850b400080fab8c000a080085d005a30802408027190391f88030080077912c88880060806fa300b0ac801a08107d1003f38802201f6d4001a,
  0x808893000438817a079e540036080014b00da8880060392ac00740806f65010a7481500f44fc03400809d97000954821c08020c30009cc802008010692b8ee480060800755040330807633f0e40048080044f23ebb4800208009251952f0800c4b77c80054226130009c16e0f80096081f2df00037c80301d347400160b03a000780802ee70014108006080405d000f3c8008080285d0149d480188da98401a401b7dc0012080a6e70001b88252de0d6c0040080032902780480540800f47220a64800ca54194001a0847cf3000320800471515800ba08001f3296f1c800e03eba80004081dcb100150080069323ac022a1d59a003300800bcf1b0dc0816808007c3024b908004080031d1b48a88018081d059000f18806c0802e9d015ea0803001b60000aa19d464001808003a900832481fe0815155000680801c08020b9032b68808a2276340002131c300018,
  0x80538300b178800e080587b0007ac8042b6a98800840800f6b1734a080300807ce5001240806608000fb0328fc802a0f10a00046081f8c7000ffc8024080f58300260481380805deb000b7c81380628440044220f4c000cde25dc000628f9c0002a55b11c0030053ccc004608002ef025980801a0286fc00583440ac01140b4aec0056085198004e081a50f00027480120802c57026318825cc7ec3002180aee20005e23b43400241556940008195c64000c12b524004e0814e610000b882641e1810015c084ed2b00026880d81d9a68004e3932cc000a43fcf80038297218003c0da3b0001008008bd1b59708018082e8cd0009c080cc08ec39f000018800676b6e40072080df87001c3880061ddfb4002a1ba87800903b06b8003c0810d1100054080440800d012b197880165302a40042,
  0x800955be56848084080356502f27482300f38cc01201063e400460800751558f3080060e44d40006b0e3980030080850d0038e8804a1f6eac006a089e50000208000f11cbc7c811a0807303002978805a080026b01874c8024080098f46bf1c8016b696d00030048cf0007208023f30df284800808009431b4c84803a080031322de08800c08001df047c70800c1f2bb8006edb5f540016c6f09000380800a852146c080760805ffb000cfc802c081568300097c801c08024f50cf954801e0800a3d001d88800c0800f4f0c621081380801633013680822211079c003c08054a901181482fa04a37002220804973002f3480020800e8f00b8d880c0080832d006ae8800a23d4a4001a080d2f10046c0804209b449900001c8012cf3f08004c0a0080002008076850008c08048a5be90009c4f4428000a0816c63001e8480c2119f60003a08000a7080032904bfb5000208027ef03b5488010,
  0x3653400560802bf90021d0801e08013d9040b34800a1ccb00001a17c08c00be0800c89025710808c16adc8003c08000610aba40803a0803335057f24805c0803feb01ed3480660801d21009a2880a00807f13000b88809e03f23c01421d854806c808000890777f8802a08363790007e4806c1f217c000c2f623c001c17e53c00500805381000d7c80040800949002cf4805006ff340010293964006808013df0544e4804208ff00002801ec9000020810f51000c94803a0803b1b000eb880020800151066364804602a648000c036270000c080006d0800083069f19005a08045a300084c801808003d7080047f00507d000c08000c5080013709180d002a328758001ac9472c0090085ad9900029c80284eb52c008a01c6b000da08035c300392c801608009590213908030268dd0001a09ae4400a0080243d0046bc80121c7658030e05aaac012c55799c0040,
  0x8786c100003c80085e2df40066080001d0800095763181000403dea8001808004fd017028800609ba6c00927ebdc80004080481d035eb08044080018d2d8ab88012080260b00b8c4807c0207fc00a83bda8c01161751b001a8083629900006080380b4f50028e080023901b91c80641d361c02ba3961b8006c066800004e0800251007d84808808007cf147a748014080041b009c44802216aec800320ebd740040d18e24001208006ad0050a0803008005d100d6808048080020b8df27080200825d350000d0802409c4d800ae1c256c001e08008ad00337080108dfc90004a080363b025504801e08005a7004220801601cf440024026dcc006207d858009acbac0c051c08003fd00864c803c07aae4000803f4ac00181418e4000a082e1230002708050081b3ef0008b0803c08319a500060880104fd538000608002e3080038f00e3350018,
  0x800053211844807021569401f4b24bf4027c62babc00100801d3502316c801a0853e6d000050800c0802d1f0032d8803a08051110004748200366cac000602eee80052b958fc001208000a710a070800608031c302d2c4803655e5e8001803046800140803991001300801c0801fd30678188032082509700008c809608006df0365d8800495a93000500804b1f000a3080220234e400600807e5500858c80180212340002080071f0244788072532444015a5355c004e0486600004a0801aad04c1cc801208000a3168668803414b7a000320b3594003008001bb08002c501bced001c080044f08913c8002080087104d12080360ce3440072080262901af308042044fb400f40800e7d007a0480200805e2d00aa8c801208005ab00bb40803c2874380028080016737e55880b4080266900093080420800821001e54807e0801a4d014550802c420878001e081a5330001348010,
  0x8003fd10abb0806213f39400ae0800d3f0094d08042080010701825482a6d49da0028e14b7b4028808094c30003348028080015b08001d30d6efd001229bd4000140811861000598802208084f70003cc801e080a0bd000f48803808001252692b88018027e68002e0800185013cbc811056bdb4004001fdac005a08005770053b8810e0803215001f448012080075118e6b880420806a6701d2bc800e0864961000248802808028130eae588066080d15700050480180864e4000615e010000e03bbf400c4340434022a086cb63000038814209a524011a08031430091e0807808015d71c6d108422035e94001e0800f170064f0801639d2b40020067744002443b05c0028083c4a300003c800202e708000c0813dbf003dd0801025977000300d9a700038045b60003a081cdad00027c803e080051501295080a6081a23d00210c801839378c015e08030c7012bf880ba,
  0x83f337000060817438f9580012868614009e0d856800529ad75400260800c95042c9880180bd7d800180c566800283a4f88002415b5b00162088bc4b00006c814a3acb48020c083fb0f00004082462fdcec009002788400663dd7b8003601c49c0060082512100008c80460220b000ae889fec007802fed400123129600044080caed000de8804e0399dc006a7dc53800500801b9d009488812a01cd640042da37f00006197fac0012080007f45e880801401d24800124acdc4052c12851400aa080025708abc88054067ae000a60800e3500c3e4803c27d974001e183ea0001808f93b5000030800c0bba5800b4082249b00087080302298f0005a080230300abe48042080015d00b7d8804a08000e323255c801e8bb328003c071f3000340800277019578800c,
  0x8001070165548012080009d08000e30501610062491a4c0106044a9003f26dca2400480b5eac00f4088e54000e1018e8004e9205040034081244500039c80421033b000060d9ac400420800251008e80800e0803f6700491c80649d584c00740803275000c4480643efea4003c08004c184c894805a08006b96f5040803c08001995e40e880d2080c941004b3c80c002bca40032092ce45000040806c84c308001230621400240800eb700c0c4806026a2140684025c04002a08053ff01afe0803a3732240020022f4c010208024d700173880280800265080029300c58900485702880026085b06700004c8010088c6ff000054812c3f0f9c010a08003fb006590801606f4bc000c024ffc001408049e502d214807c080340f0009cc80ba08003e52e429880320804483006104800a08022b703a1a080180802ea3003990803e12ea1c00be027678000c,
  0x8001b7080034700fbe5005e6ea360000213971400221ce108000e464e4c013008002ab03c5ac8276080030518027080260800f430083a480663cb668000c34bbc0009a08008ef5a3234800e0800841002770801e0800ceb021c34811a72668000c6080675100029c803024efb4004608000fb01141880f0080067f307a288002067dbc002e232668001408008e104e6208024083c6610005a880240800c61004d30804e38f7c4003408029ab0176c481520805b67003538820808003a9029f8880326f96ac008e09cd38004e0801675003bf4809208025430f1f28809a07aa0c00020800b5d0028a0803a0386dc001808008dd002424800809abc21000014803c080003508000c109f1b5003c051e14001e0801c99048800804e09799c004c0ae24c01460802c3506374080e408008716f29d8815008003b308003b900c4a9002e0910a9500003c8036c3459001040aa698003a080008b08001e70488050048,
  0x813e0100031c80240b3b9400b20825f1f0007508002020b7c00100803e090004ec800c08000bf039294801a08071cb0185c0802e08007ed009fcc806208051c1002920802e24b64c00560f5ba80036408f2c00a208002091015a8816c1ce6f000aa0806fd3007bec86700800fbb071c3480ba08003350338e880681bc9280066031bbc00060801da50d7b40805208008f9038d3c80300814f8f00297c805a08000670333d88012081228f00033c802a08115cf0000f080080831a390002008018077050001208002950100f4801e08001b701919080a20c5196700000480b4056a94002a0b7e90001c05dc48002608240bf0002bc800a081014b000d98806608002a100579c800208000650822c8800408000616c9f00801405edd800100800b51002808809611dfe4031a9e1e68014208000c704bd5c827635464800360800edb00951c800e080619100266080180808a19000a10801008014a1010410801a,
  0x4f521001500800ffb0578d08002080098f072fec80a001a16c001e080004708000fb12d771000c408ca800061466ac0006080052f061380802408014b100caf8801808013d90022c8802c1a72b000ac08037f703112884880bee3802ec08001bb01377081a00801f9d012770801201bdfc00160800337005d60805608074fb00d5ac802808003c705e86c800ca17e4c00660800c2f1938008030280000371fce08002096f73b00001c80c608109f700011080280807ced000540803808009f7001d5080048aa4b80026080040f01a6bc8048057ed4001002cf1c000e4e541000ca0802065047c4c80060801525007e9080d208002390f2bd4800c08085fd006bf4803c3bf694003807337c03ee0800175009db08254080beb70084f8819001c63801a6580094007613533000440803a13016ac8800a1861bc001a0cc2c00040080397d003e4080060800e950531fc8018080101f238a948014,
  0x20bb000540807aa100c438802a0a8e1c00622f0330007c086e2e50001988006048edc006e023470009c080036d209fc880240550f0005a079bbc00160a2f90003e0bd15402e2069d9000ac38cb98024c0845a0006c02dbb8002c10000ad25b6708018d2634000464391040054b99d3c008c01cff40064081c9010010bc807e0801051042b10804851252000780955b00068293b60001251a4440070080441700e5d480ea080017b02de28817408000e3038d608002265904005a2b8308004807b42800900807f610001d8809c080a9b100608082f401e7a802dc0824643000160800a0727bc0012351df800260802911022ec4807e080d3430003a08024519028004008004c10148c8800e0801a35003e3c803608007bbd8f650808208022870bfdfc800208006df09a828801008001cf01afb8800c,
  0x801f7b00e4a8800c081aef100015080620468a4002e08005ab00927080148c6de80042080b0ed00ab948006059498008206f2340264cb3c04010a0b564800100a26180018080093501be588024105000002405b248000e04e51400400c58bc04ec080042d05ebe48104080079dabc8148084af128400840400b4001c08049ab0007bc800807144c00160800d4f13ee58807a12a9b400060801297008e78802a082d5290001cc800447628c008c05e8040028098e440032080020b1ddbf0804c0804e95010248802cb7c4a00012c6c734001638df300006808a7c006cb6675400240800bf5001b3c8072080178d00ef4080740801085002188849c7c8f6000380b8510002274360400080800e9500112481de2288a002780801d75005470802e0803fad0228548002044890003c0309080004,
  0x8015cd23c64c802a08000890aad48810802c778000ecd9a8400160800049045060803626328c0030080321d002c048038132a84007e0261e8023a080d3c900655c84ec3be5bc022e080443f0011c080160764640012057390000ca32858000e43b80c003408013451d7cfc80620310f00016188ea400022a98e00016081761d001ddc80067a62c8000c0afb30003221e984000c20655400580802d9d02e494806008ce3db00006c80aa8ba3b0004c0cea480392080074f0788b4801e08041090083d880520800c2f13a5ec8072080078d0039f0810401d27801c0205038029c0801c2d000eb0804803b20000106a25a0002010000133855e08018258310002e08018c70416f4800e2b4768002408089090118f0800a031524004a0bb3d80042082642300008c803c01ed0c003a041da80018,
  0x80050b01768080d204dc5c003ade265800da08184a90003ac83b40806e77015fd4807e080102100107080d60800d850b1444801e05e3980038080a6c1000598805a14abd4000a080235304dd90807e080195120063480540800301242c04801a038c98003c6dd120001601bf5400144561dc00a80802f75001c3482321282f800ce082d2bd00016c80184b0f4c000a0802225001758806c1955a00008080d283003fb08016342b640002080099b0931608034080d2e30003d880ea080bd410007d4849e0740b800081fb088002a090d36500001480a07d97cc00260916dd9000038841e26f634005008c572300001c800c08099fb009724800408005154a9e5c800203a048005a0406b4008208008e10083408014080055706dad8801647eb6c003012ad7c00260800713458d40801808000a31d6fb0807614f7e400320800283293740801e906604001c,
  0x800e4b3ba58c801608007570124e080502f9500009a164184000c08005510271148044080020b04e37480100bf124001408018ad00117480220805d190011a080387df5d0000406fbe80048252c18002a01dd84002a85767000380d408000e8080475d018690801499041800280804339000d3880a208011a7001344805089dc34004e0802ccf007e3881d40802d3b01829082880842e3b0001008286080128f12804c82660c86c8002e088e31b0000548030080001d1165bc8006287d60005608032d1006724800412b52c000201ad8800540801c810049008096157864004008035d500096c80560f05a800040800bf5014e20803608022b70fd6a4802a08000670e09a080180804fbb002e50802a0893dc000208074150074788010080c4550050b8805a080022300b0c4805008009e31d218c8052080001f080006dcbf341003060642000060800f4d03930c80140800af100632c8096,
  0x55e30003608010e7001974800203f9a0003c45eab8002808002930366a8810804f488001a080442300270480c608016f90c9f98801c08004eb00555080440800833039ec8802408009eb843f40807808006a303193080a608000714c96a480680800d3d01ec2c872408054f7001044801a0868f95000058803408036110011d080129e87c400503effa4008208275630001c8801e023694000e01e310001e091312f00001c801c08012fd003ffc803c08006d30e5074801e08489df000438803008076690002b8802c08004bd0a4950806048d030003c417d88008e08044ab02169c8044080d3fd002d74801e092eb8002803e9e8001e06951c00060801a8900a4a08014095408007e0808047004d6c80cc01dc9c034801caec00ae02bb9800103e90e80018088b5eb0000a880ae0804087000e34804210fb7800663ac17c00fc08453d700009c83440c7d9c0018,
  0xb6d5dc0068520ed4001c22e63c0006185400000e0616940006108a28008408024a1010bd0804005e53000ce080d23500033481900800a3904608c80d403224c0060bbe85400220e0d480042080103901da848074083de710000bc808238a618003805df98003c080f7bb000f50801e080030500cf1c80040892f7100009c801866423c005c0818f950007e481980dab340172080041b018930802ab277e4007808042f1031f7480c8080024b039db4835408001374beee481d808e6140024080004708002f90d16dd0030080089f218ebc80660800595221190801408004070b91b8801c432cf0000e1c3d1400d202e8700028084cc0000c08318190008b8807e08002ef08006070080ad000808000e92c254480660800425531dd0801e08011ef0113b4801c087163f00008480b60b43700016080082939414c80020803703001fc08010057c6000180474300090,
  0x80101f0db1788072083c08900059c802ed01e980018080220f000eb8800e080165509bf248010080048b0101c4805a0809d01000ee88024295a4000260807b3b00036480960732b800040270c0009c05701800b40801231079e60803c25fab8000c08010af034cb080a2081eff70000848066080629f001f80802c0800959003f2882ca038d5c015c0804fd900517c8028080044300558c802a080122900c528801a01d9240042419980001c0c57a800300264a8001208012bf00b49c806008003b90990cc80064624680120080007f525768804a087b49f00004c800c5466d400d20802da90497688220080085d004f6881e6045a5c00305cfc34002a080033701459880500a66e73000008800608005a700599c804607c0b0004e08504e30001bc8032084950006008001a51a8610801e0806989006ba48108080061110db94803647912801688660f8024c039df000be,
  0x801d6900087080180800ed50021608030080026500d38080381c127000100800425343e9080360802dd300153c801808003a9012edc800ca4b4dc00720800a97d6d7a8808c052240004296011c00640a4ade100000c80301000287029afc801a080cf6d00026080100806157000840801a08200f9000154809011c4bc00fa089e9802c408cc74b000090800808010f30060e080345571d8008008009f5005708808a0dbebc00040400a400ba080211300af98801ea2b1cc00e0080aca9002d04830a7f2ee8003233c124004608000350599e8802a3c9cb4001a100015d0e7320802a2bdeb40004080006d0eca0c802c4121bc002408063c1007e34809a08151190015f0803841a7c000100800aab27d6208248080223902bc30828808000837b478080f0ae05e0002a0811cf5001894802e44dbd0000c080534702f8f880420806c650010bc800209b9b0009a08037490011c4801a,
  0x813b3d002eb0804a08228ef000f0480100518dc001e080049d012a80803208027c50011d4804853adf4001e08005d5002d50802a0804627015e7480fc0807e6b0089cc80761221780020027ef80312a9c004003608042430003b880a0080152508af78804206426c0008080aa5d000afc802a761560002a080160f0019fc80300800a13002774803a0800a8b3a2d08802a080055d01ae1480180801afb03485480380800c4100f58c80d208004a3065720800c0800fb5009908805a5959cc00163d3cc800b0087187300002880d2080038bc1a50c8052080fd0d0009c08098038fb000ee074a8400260800c73622528803a080019904f62c80a40801c4b001e44802e0803631000bd0801811532000480e7750007808002f50800557005b2102ea08006230079cc80180882440078080abd70004b480760393c0005c4cfaf8040204351c002208001b125344080060289ec006e0816cf30001188064,
  0x8000c7080020b01d85500fa08004250394c882245c2ba0049201e334002a026438003c0805db9000d908052097fe0700000c800e0813129000f708004080015b0c19c8801a08043cf00890c802a08012971f27a08076080040f00fa4480a408104a1003a24800a080235103efe880a20800abd02dfcc80600809e2d0024cc80360818c23000138801e97068c008a08000f11f099880121a08ec004408001b1887e3480d2025388003608038c900a15c800c0dffe4004c0807ea700111c803e0801bd90031f08024080233504bda88046080419300152480840808e7500837c801e09d4b80068080015d21e2a8808a07244c002816b83401ce080184d0010088024080006b1890c0802008001bb080035904558100a80801ead018bf0808401d1580346080001f08001192f862d005008007c994035480043c08040018080050300a464800208000a3080033b06d241004029a84002100806d27000ea0803c080276d000f488002cc55f4000608012370020a88094,
  0x1b8bbc0060080a97f00b9dc803c080133703753c80c2081e0c50010a0800408014990808388048080017b0306d8800c0800d3f01b150812e3ff604029a0800329006c208034089420b00001880a2346c2c03f20800043080006d04fa31001279e5a4003408174290011c480060801cb70008e880440819b970000d081740802dc5000988800a08015170014dc801808026cb0034748012456ba0000808009e30c3eb0802a08001f3580ef480120805fcf009b78803476f5f000200265900094080916700097882307779e8004608021c700d914801e08080650002a0805abf74ec00d80800db727fe1c81aa080044543750882582a5c58003808231470011a8809608cb47700001480820801bd7007d288096080337f003b4c801e0926d0000e082cc5700013480360800067057178800c080c27700037080120ae09400542700f4004c6dd8440138080062f006c84802a4b22f8003265e624000c095c8a100002c80a8,
  0x11183c000a164010019428305804f204631c00ea08202d500121080660810b9b00015480480802b130061648010c145a4002a080027708004430120c1003617ba7c001a524360001637f7dc000cbd10ec001808079d90013d4802a01bfa8001201a85c01dc081bd3100096480e4a3bf1c005a082e4b100088080160801bd900ac148060080003504644c80140804b0d004394806401ca3400ae08031210317888036027d5c000c06c96c00b60800269006238802e080539901026c8054031a9400ce0800f6b01629884f80800e7101a798804608002bd0800313009985001201b34800aa057de40108b04a0c01920825f81000350801060ecd00002089e3a500002c802808085cd001a9480441ae064017e0876099000048800808638ef000028800a0cdf8c00260800fad644918802806e0b800060801345000f848006080004708002c51ea141006e08003f1026f848004,
  0x25fd780522193f7c019608004bd60367881222087e4000c629bf4001e0802485002630800616b2ec006a81c57000240803ec50151f880260d68a400100800ae546221c804e02e2000006080044f00d71c801e8b402800840800e8705a0f0801808235b1000180805012e920005a60ae4c00182642a4007084c81c009e0804549046ca08052080051b06318c808008047830044b480e203c5e8017a5a32ac01400801a11005d748492037c6000241825e8009aa6b6240042080016f3104a0807a080338300206c80460800d03002b20804808002a50778508044060298007801b148000438c1f0001402e23800040800e5d0199e08066080023378b43c8156080004708000b31002a900c808001d3c426c880760801d5300495c80020a6208003c0800293018910800a4cff7400bca66364000a07521000360ac4940050,
  0x852a2d000264803ec1ac5000840499e802b80800287012398824a080004f0311f4800608007cd70618880ea1408440014082c9470002cc804008007f704bdbc801a0800eed35fc4880460802bcd00f84c800808000a7157d5c801668dde00014020f98000602047c001e08000ef08001b104e9d1003c0802cff00d2c88028080044f0056b8809603e9f400cc08b2eef000084801a0805567000cd0803a08ad34b00002482700800199017c4c84d01324c4008808000290b9a3c81ec0805abb0005c4810e083a33d000318801a01be2400060804c21001498800a083a0c001840feb4000603ded80024032fa0009808075770002b08012b1e73400124f7278002a0801855236b6c800c081040b001744800c08015bb0374148030089b81300003480600853f7d0002ec80102975f4007408000a70a1824803c25d5b40064086ed40026080794b019bd08016261e3400320804f070015e080b4,
  0xd9c35400a60323e8007a0808af10026e4805a0804f6702ca5084ea053fac00ae080118d01fbc0833e0d30b400120fe5a000ee080066502e734800c080038b00438c8030080010108003a105c90500307e8ba40020080d591000c94803a08007db0042a880388974a8001008008a5044fe8806c080050b003330800255963c000a089953500007880662f50d4002a0801aff00e8c880380801633010978800c0261700058081ba0f001860800808009eb019c108004165c480024280680001e08ac9c300009c800cd80d74007a79cf18003410b93000080ee240004207634c0022286e480060049f68001e0433a40020080ff4d002134804608002871fec3080020804d27002a2c80ca08031db070e78800e080073700be9c80cc1efc2c00640832c8100071480fc07b15c00360ef7a800a408e0d1100007081ea780b34003e0a2e20009a,
  0x2f13e4009002172c00980a88bc000409b29b300000c80420800185082728805603307c003c09533790000148034080a2890002f4801277a2b8000ea8c16c00240818f6b00010480220445b000261aaecc008a06ce3000720567ec0072c2fd980034080364d06ae00804401d5b800ba0ab1c4009011954c000cb2c9c40016082d30b000120802606a14400300841e3f000184800c0804229020cec803408021f1000edc80c05cf78403ce08011a100bfc8808208012b9119c1c804208234b900063081760800a611fac8c80cc080fa5b00108482e608004bd007380803008043e70250e0800c08007bb005298801a0800fe957e02c802a08004ff00ae80800c0801e010110c880aedc9c24002808001a30fe73c802a080033d049cc8800208001f300b0b4800c2a53ec001017f28c000c0802f81000cb4804e0851cb9000168802c080f65b000620801cd80c180002,
  0x81430002e1a9cc40038a4c23c001208008231684a081140a722800360800c77244a6c80464f9c80000283e1840028080028d00bea4801a08001f70b5bf880160802b6d00620483800b87cdf000004804040fb9c0002036ed800420a12f35000014801c08026c300ed24800c046d340018080038f0138fc80140804ce100046c809c0805c2f001e1480280d9404002c09123af00001c800a0864c9f00022880c609b484016408054c500c05c82d6080036d08007cd005469001e0612d400880805a1700362480182c73e4016408c112f00001480960a0f2800280816d39000d98807827328800cc23e7a000620802b7b001814802408002f916147c805a0802fdd012aa0802e0800517002e14804e45b23800120800067080017b2d15cd000c08026d50e9094801a08042e30003c8802a0800f0d02f65c80dc045f2400442de53400ca91e6f00180080a29100831080cc08014e70111d8841a,
  0x80281b09bb78802e080b66f00066c810808138b300101480420806ae7000e58802c08076b5000490800c0ebca800301b593801080801051008ca8825e03dd8c000608005091db7e0802e0812ac1002c4c804a020e7000a608044bd02a60c800e080289f000928802e08004e1004bb4808a080df85007cc8809608007cf06978c801a3072280300756148020a021454001008004b1d8d4ac80084fe38c006408002f502154c803c297834002a08000170be6e0801e0812fc100021c80780800f0b003264802a08019b1008a60801a08494c005a4165580042081933f001774801c250e3c0006080460900489080360801faf03a74c8002198080000a55e69c008c5da94c011e080d1170056b8811602e484005208020290018d8800c0800925002370803c0803cc703c768813208002ddbc9d0c80020d3bd0009a08000c1080014b16d485001a0803b39003ef8801c0803bb7011af08354080127d03c7f8823c,
  0xb568000a80801a210076508036081e87d0012e480020800f6b000f40801c08024d70c8298805a0805363005a24801e6c3fa8004ebca084002a31e0a8003e085851300005c80608ee784004e3344f000a008009f5003a5080c02cfd30000c03115800080973d800ac01f4d000b69f23bc0144080065b0b099c80540888e3d000094812008036ad0024f4804613ce78000c08000d30f873080242cda98002c080529302791080100862b85000270805608003b9003e0c801c080357703129c8042080150b0022c8834808021490011b882c0038318000a080574d00ca748042080003d080008303e7c1001e3cad04002a0800af1a3b8d0803226546c00823b8e18004e080cb2900117c815009cf9e700000c803608096a90011a08032083d771000164802e8ad92000560ab8ec0016113748003e04a404001ec04e70006442e688003002f4d80038,
  0x7038e800160fe5d4005c08a179100001c80460800f4303700880140c04a00028080e5a5000570800685dd24006607fae8001401cdf0014a117db4002e08000b308000e33acc2100020a51040034082bb910000cc8050079dcc00a208024bb06d430804c0810cd300205880cc08090df0004e0806213a78c00a208005ad0213c88208080597b002d1880180800dd307ad18855e04cadc0030080002b08001013dbabd002651c1f001268c3204008a0800a75002990800a088914002a0c238800120802e3300e754804408009350a964c80043084fc007a080006b021800801c07099800300803661055de8802c01afb0003c01f70800ba1204e4002223dae00014080013d085a18807208002b308a95c8066216448004eba2134005208406f700016880bc3d6e500216d6d93c030001a39c02ca8de710006a0800ec30dc6a4801e,
  0x82f1f50003d4806408d583300003c802608334df000430802e080044f040bfc802cb97a54008808000ad198f2481860cc12001d0082850d000380829808000650f8c70807e23fafc003808078ad000374801808031430005448024080268108c41480400805dc70002dc800e080078d0074f080a60803eb9000d4480a408f98c002e0800f470812a08176080067930e57c80701d730c0012b6d63000380801f970033808024071a3800068220bc006419c134004e6df158000e028634003008092bf000ba4803a08039230030a8801a9368ec001808001af012ff480960907b0d000058800408016c314a6c08006310a7c0024083a3c0108080060d0066fc801a9e9428009608decc5000074804e0800b9902f320809c080089b003928861001c1880066080079d1696a4808a080a76b0008e8810408013bb0074e0821a080048b2720dc80360808a85007e00801408004d566ee8880240d5170000c,
  0x80008b08002690c18d901b8080016134d63881a4080ac39005980844e36045c003ca1133c00200800b6fa1e844802a022a0800400800edb0032e8800608032cb0032ac802c19622c00ac08032cf0013ec808603fd70003a080089f26697c818608008bf061a708020050db0005e0801a7b001d948020081f7ad00008c801e76c7a8002808008151ed9f880a8080023b0800469010c69000c0fea60003e6baa84003008005c90a661c8004080094900e6048012080384702b21880500809793000b98802a07af8c004608006c50ba558805a37551c042208002cf093b60832a0800b7b1f69dc80e40c5954000a08000a708000c1029c7100440d4cf8000602638c003c08bebc00362a215800340804be90020d0804808092c300084080603a5300002a0803995000b7c806c08002a1006a1480780800095080025f01d30500a41b19540136034290001a08021fb00ced4805208010f304fa888080080c577003608802a,
  0x2acbc4000c046b6c00ae12f540002a01d13c003e0bd730026202c16c0014080254304390c80fc080471700630481260967c00286557f040032028c9000f65f639c007c5c99f40068112334016e080374f000a40807e080004706c3a480400805f6502205c801208001f7a3626080380a6853700001080460802f2700a2b4800c083628700029480c00828c6100027c800c0800425224b1480180807759015bdc8018ab3654004801f9ec00624518400006289a5c01920802a6d00e8d081fe08005cb62a37c821a080298f0208e0800c285708000c0800cb3009c30808a239d6c0020080095900f8e480be664e600008277450005208684ad000114808a0630d8011a0802f290005ac800208730f3000020807e24110c002a209cb000168d8c3400cc0808eaf00372c80500805ba30028fc80180280c4003c0c8d7f500000480a6,
  0x1a4ac004e16c9c0000a08057070142bc800e10faf00012712eac00ba036c28005408000b512c79080fc08018071c2688805a0551b4001039a4f4000c7f53fc00c007b6cc00d808001c1ac94dc8018080c1cd002124801e080004f113970802408022870028c8800e080096b024d04807602190000b00806e03000a60800a097bd6b00000c803608004d501afa0803808013df001870800a032394001408062dd0075348078080153d00269c820a089526700005083acc70998006c0800d3f006b4080c20803cdf0014e4800caf415c00240b8b6400ee026880004204d6dc004e0803983023a60806c7e04c80020080268f0c9a78803c087d10008805f940001e083a08500008480860800dcd07be488156279a7c00360969b410000208034180a38000c0800e7d0098a0800686d6e4002a301380000e0820ad300160c804c080013d18a7f4800c,
  0x8007cd0174008038083729700029082b878d2a0007c01c1b80054080655f0196808054389dd800240800347008a90803e080224b0929b4805808018c701173c802c08018550ef15c80469ab480006c080004708002e70c65e900660800f2905e9bc806c08096a70003fc800e0534b800100800d8b1afb0880ae080022329eb84804a08017b30014f880480806085000398807208013bb11aa548058080013700d5b48116080024b0075f880463b61cc003685e93000a80800c8326b2c082420811b6f00015480162958f0001a080032b08003f50056b500785e26ec001e0801dd7127f30804615387c02480944a402aa080018d08003fb00c54100440803edb012aa8802a9ebce400646d4784003ca5b6dc003c08268eb0001bc805a0800167080040902647900327f57840004872ebc00060800ce5001200800e057a040064080119b3df86c80189e2ee400060801cb70211e08098be96f0008e0800119017724835c,
  0x104d7c004e17d8d800842d896000760800d1309d92c80320894961000050805e085e27d0000548006080004908001190bbc3900a2081008d00039c806005f754000e0c135800ac819c9001be3d3d4400120409f000280803cd1001f20811c17e838010e0803bcb00077c844a49d8d80018080067f3058d8802207b0b40014090214005431ae7c002e0f5ce8014418fff000121f6b8400360823a2f0000c0802608000f11c1714805808087b3000ce4801e080238f04abc880360800337007af48008082d77500007480100803637001b3c8068086ed3d00004c806a02b5a8015e0801229002fcc803408017330014dc803c0222540012034db8001808015bb034608806008f0995000018801a080480b000f74801008000ef080026b0488dd00bc0d124c0042080214f001bc8806c7e6470005a1bf49401600a1c4c01b2081693f00135880d80560f800f4,
  0x80029300b92880660d8e9400e408001c9040074812e08000c10c46b883540800ec30010d08210117d7000060807b7100d514801e080580f0030c88046084b179000054800c0800259011724807806839400120964c9f00003080ba08005ab00303c805008051970323ec801c08007578d527480a20801855031da0810852ecf0004a0ea214001204d1e800340801da7002f70801a033854008e08002d744aa2080680804f490003d080223ffa8c006e5dd150012408015490b1cd880c802cd58018408003c7027f30813208007610044f4812801b4f4002208004bd7d00e8822a082118700013480341a214c0026080079f0a733080060f629c006408001c9009dd481be0800035080004304d4410232083f66b000054801ea130a00050037a80003a6825cc006e1260b0002a0cbddc0012d1bbb8000c0802335000ee0803a08009ef0017ac807806b01c00200801ad700311c803c,
  0x1bf50001008016690015f0807408091f100039880547affe00082a15fec00c2034498034808a1a801b4462ae0006c080149f0032e88002080037300fecc809426eb540008080028100e1dc805a02d208000c46e640000c0804f3f006ea880b80766f800021765240034cd68cc006e05d0d00088083fa0011024e8c00208080013d1a9910806c080b477007038803c02aba0004210000531e86f4800e0803b7b002840804c08046030470888068080329f00080881aa5a8d8c00f028195400a005c16c00300800fa700e6f4806003a8e4013208001df1d6b208062080069d006a3481240802a25000bc4800eb2c888001008009351437d88006306f240014080f20f00049c803a196a10006e041be40048831fbc0102080149908e60080060804be90077a48064080222505a41480180d2f9c000e510560001c,
  0x8002331f9e20805e0800af306888c80b60800d8b298258803606fb5c00220800ed563f88880660800bf523e9ec812036efc403623ddcf8000403ce70008c01eba8005208278b10004448044080dc3f00028c80fc01a00c00b8080130d1b611481e208007e103638080120801e07022474805a0e81c8002a0800bcb001fcc8036022b68001023a61800020802417000e2c80340802bbd0b30348126080001714223080500800c830028308034080044904b16880b40802773002ee08002d7ea3c00160822591000150803c05d018000804aa5800282fc95800380d0478001008383890006a88024080030504614080147c77e801242a5c70017008025f70a0eb081d86564c001f20847740018083ab25000054805a080187d17d228803808007c3005758803408001f328e2a08012080127131511480781176b4006208029d5001e68801e0800ae71409b48018028f240006,
  0x83b40100003c80780800025080015d2261f500b61add10005808003c73d4fa08134129c08070808019ed04d168801608001fd09f024810e080ad5d0001e0803203f3040018036d84001008022750022ec801808000e3080033d014a55001a08009490c302880120801ecb002204800a0e52f0005a080036d20e2cc802a0800b519b6388806c0891d9b000030800e27d03c00162bbeb80012080da0900015c803c08350b700005480b60805411006820800608005d552871c804e40cc7800100833be70004f880b40800095044fd0803608095b1000dbc80020800751191680808a080ebed002ffc80a20834af90001b884f60800cb500d14c80cc0804297006abc818c9bdda400960827f9d0001e080080802a6b000950804212058c00220801bc50203b88018025c0800620800b9b00323c80040809a7500171c800855f9dc002e03ff6000a408094c30024f8800c08021fb0034c0801208a1bb1000094804e080a243000a00801e0947d970000148012,
  0x800355312c54803c094fad900000c80140800329008dec8012080008b029fe0803c08008c36e246881260800049080017f0499850018080189b000f2c8034435bac00260800c950015e88136b3f12400960800c410a2360821602bf7400060800337985c08800609a5fc000872c3340024080035f00eef480c408020e707860c8090592254005408100030017dc835408059f500b18480d80800175080018d04365d002682775000100809283000390800e08012af0012f48022080580d013e3080080812ca3000140801808002dd99293080e208003a900f0b4807aa0ad08000608002651844848054042e5c000c080c8ed004e04807e08004b1003a7080e436d3b8027c0967100112080061100420c805c080017f00d804801e0578780028080264b0aeee8803e1e7a24002809a0c810000248006080004708000b5073e31000e080249b05741c8016a4d258000808000830727d880a8080c8db0022d88058503388001e56d51c0048,
  0x85d4e800e20affd4005c093c0e1000014801208006478cbf88802e02a444001e080801500bd3080323bfdec001c0806b05000dec803e08049450036f8802808886c90000a880d26bf1b400060221280014080020904abf080160813ba300041480a208000a701998080ba4e825c02a0080020901ac648110037964001e0873031000170801003f930000e01a1ec007206d450003c080044f005a088040080014b050448800c080a475000240808a044e74006608001cd00bfa080420800f4718b1cc80500803307001c848052081624f000288815e08048190004dc81200801bc507f10c807c0808c8f0008f481dc0800e4b00481c84560cbfc0008216eaa400180800ab508adbc802c0803517003c748018080146b00316480161822c8001208000df014d24805a0802bfd022980800c080792b000c788042028adc002684081800347783500008080036d0170e0801008001a3010b00804e,
  0x801999001ca4814008581950002fc824408084f10001ec8086171c20000a0809b630002dc801a0806d31005a68805e4c061400300689ac004ec7fb6000360801c810066848020080015b0cb60c80f00cc75bd000004801808001151de70c800a1d3430007a08099c7000c1c80ac309b6401aa080146b0145b0801a2e4534002e080038f127aa0805008000b5c3820084620804a81023704803a258348000e3a5a4c003a08002410d240880386353d800280e67d800a2069744002c0810345000674822e2d1880001c4a63e8003ec3b8dc01aa0738f800220800e8f02241c804265d3f000a208000e306e2bc804a29f818001c324a200012040b3c001233679800060800053064b2480680802b13035f3c81bc6cb4940064080005908002dd04e12d007401e5ec0034080008b08003050277a5006c0342b4002a0800049053340807808242b70000f082b4,
  0x7bd890005a080413300249c807e080018502aa208032080153d001ec480c6080102139aed080480a7660001012b100004a081178b00018480280811a1f0003e4801a70023800d00806e7b001308802a080014b06d344802608022b70026a880100802e6f003b58803002c148004299978c005a02e230005c14be28001c0806305003f0080e0080044f6319c081cc080120d0456a88080050de8009608018b9001b1c82560809aff005430805c0802897000c088004080137b00c330802ca421c8002e2470140024080008b080015d056005001e080668b00c4688012080047f33ab3c8032199d900042120be400060dd54000d00e44e000065f223c039e080011b84e79880220803df30006b4801e08dc8b300001880265222ec001c0802a6503251480120308d00054057b8800080817995000118802290e70c0090b33f7c0032103370007831dec00046,
  0x8006c50022648090080002f080045509cac500ba02fc480220131d78003808360d90000f8800435370000540800287007db8801aa329bc00340dc5b4002add96e800260801c2d00616c80a23d2d78006a080a3e50006b480142dd30c0036080011b08002cf0288b1000c5b2418004c784ec001ca08028f7041b8482e00801ad7000c3c80128ee5580062080365903c76c8004081a2af001d7c806c067fec01aab9f0d0025a03041c004e08000834db6008010080041926b860804a3cf9a4000cd20ab40078080e203000d34803608121250013588006085a6110001548046a4b8c0004405bdc8003408008830276f08090080085d2b9d7080900803edb0012f0814008110c9001e1080e8080028396b04080020800b990aa3b4803a08001bb00a0c8804a08030710a381c8006c78d2800220314dc0146150838051c08001cf08002f9029e61001008002efce6e8080122043840006,
  0x800fad2f446880140801981005fb08048080002b080011b082281001e080028d00611c801808008a5026564801c08003ad00dca480381cffe40048080188500445c80120800a7f28a2e8800aa869540092040a8000421dc1440004080d27f001d948018080224b05b1048020080bd5f0098bc80a80b81d401cc021984010402b9240006081eadb0000e8801c556c50000c039d68001a0800e9b00b3ec81c6083d5610004f8827e0216bc00a008031b1013ee48038b7164c00167e95a000120870fb50001d4807a080006b0800293150659006607be8c004e08067030051e0801c033378001408000c503524080100800d13012720803c02d888004208000670a54ec800e0731c8004008002bd00d008802008024050011a8801e08122f9000334806c0814a1300103c805e08011590073f8800801fb0800760800d8500716481ee0282e002aa0800a7557f5ac809008031d5002ebc80600800abd01968c8050,
  0xa6082c02020e5ef0002a08196490001a4802c0dc8bc000a213ed00038080062fb9abe08046080f1ed0021fc8062050b30003c08c26cb0000888042be951c004e01ab280084d2af30000408017ff0dee88801e0bae9400f608023d50c0240800801f0d0000a0800cf70951548066081def300009083800226f0008408087170003f88592081ccd50001ec802008023a7033b6c801c0806ee90030e48006080025f080044f00ac2100420800db7011274802c080f99d000a0c80060800c111074f8800a080164523c36480081535b400520800ec3510bd0803c085c65f000078806c08004cf00486080aa1606640006088d67d000040805a1f3954003a08005ab0094f880260800c5f007724805e080060d4e6ed08012080514901ce9c8006bdfd2000b008754c1000100809008004bd00bde081244e02280294140550003c02f05800fc2d6c00015c080006560c7c882840880eff0000408004,
  0x94ea900078083ed1f0000e0806c5188480006080132d000cf4801e08015051c72008024080a223006308804c08004a3176a60800e22f15c007c0801f4b0da85c802c081315d0003ec81747e298400f608205330000a080a808134ff00067080a6080bb1f00027c802425bf84003e61ad80005a01d0cc00660808923000e00805e08016ed0c1974802a08005c90bf6d080865cdfbc00300b09bc00581000013080002fb034fd018834b1fc0244080434f000c3c803e080d76b000bc0801e15d414000408001cf00d464800632e17000380c620000a0082d8330003c080720234e40474080074b00d7f4803808019331cd28480a20a69c00028319230009c3bad68000208001a504165480660808e6300051880a80800dd300444880487d6a58003a080004f080007f5c475d00683f4994002408287b30002bc800a0800053080015106a4290050404d6800780bb5f800280811401000258813a,
  0x803f3d001170801a08002f5601e7c8054080052900f524800408000df080028102706d0128b8508c01440ce72c0088038de4057e18d1480186029a04003608377510001d0800408017a50560e8805a0aa75400360800bdd1ace9880200801609007b28801c08000f10131d080480801aab025b60802c08206470004588046c34df4003e0800ac10dd6808004080010f0455b8802608011c3038764802a2b85f8000407cef00048084f3270003c0807a094934001607866000ce094dcc008e0804d2f0103688024da1ea0002c35a78800600800a310169a8801e1208d400043881340002088e46b000040801c0800199046d288168032388065a08014752b5294805a0219f000180800c9d004f2080120801391018024801201f8a8002a080097703186c803c0800bcb0042548026d48240005a080cb590037cc800c0505dc005a021d4000040805f5d0020288014,
  0x3188d8007002e9c8006cbf2ef0019a08019fd0126448502080253100787880088267f800160800071d012a4803c0436d4000e08007bb0106e880d802172800160806929000aec8020aba31c00280800fb3003ef4806028c22400c60462f0003e0de3dc00160801e4f006438805c1347d000040802921005178801e045c0c003c07901400c803ae8c005208532a30001e0804808001c946f59080620309440018081f471000b3c8040c75abc00862dc6b0000a1af814024e08000b301b6a0828692bca4021e0d95080136821cac000c080397d010a1c801e080043f007ed8805c01dde00058150e70002a73cb24001408092c500199c80363920a8000a0800161014db48014080aa71005e84802e08007570051f0804a293324003408001eb011ae48020de27d40010047cf4001a02f8600028,
  0x805aef014fe08090080107b0dbb8080040801c7302e6c88066080033717aa2c8038080034702dc44803c08650ad0000dc80160921d800060823e090002c48018029094006c08174a1000384801408002690382fc80c610da700028080006d08001fd064081002a08019a9078ec4803c080011b016044804a4794a00082ab4854015208079b100092886fa0801367001674801e08001f302d7988014324620000a34b81c00020856b010000c8801e08000b50191a4800a080116902a738803c41d8400018080006d2f1f30801208042230003e4802a02c7d80050031658001816c0e800240800409003c808024080402501dd0880280801aff1ccfc880260808f69003964807c61059c0024accdac00660818abb001770803c081f943000168802a01b8c4007825a604009e218f1801064dd60c0002080c9eb00146880600804ac3002cd880460831bc10001a4809e080016701250080de1ca0d4004e,
  0x80039700ecf4801436a3e40030080136d0172348066082146f000a28800a0802eb102b32c807a0800407080050b00da01005208003b301e0fc814608006df02acb0823227948c00aa08046cf0009b880604eb428001609a95c0072184fc80180082384f0002e8801a080b4e3000fd4804e10f07800f609b9a400160805c4d00ae60801ea7252400440809e530005748028080a15300023480320a5c2800882146c8003c08089ef01302080181e9cf0000e08003770381a4803458f884000e0801d41008170805e081e71b00032480b019da2c001e0fa0d80042ab0634028608001a3080038f03fc79004a08007cf5c1f9480d808002e335f67482be40338800120b912c000a08000830332708138082e5fb0000c081881e5770025e08001fd8eae7c802a08026b30006a0801608666c7000054801e03e118003675ff84002c096a5400101b0d44000618ef280014,
  0xdfc980038542b7801480800c25860c58803c08039af03db0084d60803b2d037154800a080010d080048b031ec100180800827026970801a0550dc000a08006f7009d08806810bbd800100800a2133cb88803e0eb4b4005a8ab33803d208cf9d9000064803c0805e8b0031c480300807a2301a77c8016080001d080031d09d801000e08126d7002fcc807c080095f75ee44808c38cfcc009006fc44000a3d33e0000808b3b5b00005080ea0233cc0004d72d0400200837ce5000104808e022ab8004e086736900003c800c08055f3006774805a08002ef49f3b080146dba18002803cd38008a027ccc010808127df0004a48486b750280024080060d209100803c083ee670001088006080883700e634801e946d4000240ef358000e0842703000194809604a93000a84c0120001c1e04380026080092b0488ec80787c04cc000a083848b00004882a008008531fd088801e,
  0x16ded400320804d95000b80805801b5d0001839c720004a08001a3bea324805a08053ab013a1880660f5dd400ee0803e6303ccf080cc080013d0201d8801405fbd000060852e4700004c800c059f9c001e08047e1000370803a0803f0d011c7c800e08008c36c100080300e632000040675d800240801159004fb080360dfbcc002c08ee5c000c0802635018a9c801201ec10002a080988300a0b4800a082e337000078803c6450f0003e080cb0500023c81a40804a89005efc82ec9222b4000808031b102840c8066614b5802800845791000168802c0805cdd00142083460b86bc00440399a400160800101bfb1a08026080012500d5d480049e8fec001e0803b4501c1708018080f5c90019208024080161b0080b880140819ab70000d080464bfc9c00c60819edf0007c88048357eb800380800d4f16a69880180c30580064080004f0800137132d21002c08027e30047788028,
  0x177bdc00b0080313909cc8c800686e8b8001c0c3720005a0a88bad00000c80060a8ae0009008000e95fcac0804205ce7402fc6d372c016e0805d6d00b3188288af6508002a053cbc00104bb61c006e08003f50364e8800408024fb0af3808062080085fdad4e4805a080064d79f9488066080016f3adca4804e080149f01f060800a080052778eba4801208011f5167bc880a208584450002ac804e080bf0b0070088014080042d0e182080be0803e2f001b6c802a02fbb0005050d29000461e129c00420800d8b003420800e0801b73000cac808a08d7e2d000050803a080047f5c74bc801e0800175270c00800e08004bd117cd48058080008302e91480180801d951536248038080010102b7148052082350002401c8d8003c080f877000270803808025cf0af040871808000e90800115483871003e07df5400061750b80042c71efc0028084504001e1cc128000603087c0084,
  0x80548f0254508010087315d000090808a54804c00260e24f000c608001b1080031d02cee5004891f654002808005bf0288fc81700801087009a8480480800d870135748036093718003a65d51c0032154fd000120cff1c00580847af50003e481da080755f00b898803e08c4ac01f001bd8c00500800313229b4c812425224c02d808000650f3b7480400802d9d00093c800e080a53b0001e8802a08084910001cc802202f8e00008133010004c08004270076688014080e77f00017080ac089780500007880f2088465500005c8120080082103253c80527e3ff0003c0804d27005ad880980833dd5000098804ea0055c005a080115f19fb38822808018490081f88030080017f00e318801e0800071080008b33d30d00a00800f95006e04804e08003a1004650808a0804c0f009cfc81082f65bc00060800047677ac08020508e80003408022b700c1f880fc0a5a200086a9c2f4000a080142f01da00801e,
  0x8748b1000064803a1d35c8003808009a3003658801019fb180062092804004608018f50166f883846c1350002c08018c71a3c98804c0800097027c00805a1ebb1400240809ac30001ec810a42c6b0001e08252af00008c801c080ae9b002514803c0387b4005612e75800760f02dc003c0800647004d4c80ba0810c03000180810e08015050070d4803208018d702ba008036de2834004208041cb0157d0808430cb6800de0be5a830000048070047724005608000b5173a408028080061106b6708032b9a604000a7112b8004a019fac001e03947800465e3dc400240800223457554815e08019fd017458806c080160728fe4082ee4b4bac0262080145900dfe0809601f9a401dc082cc8f000b0c8006147df00022032e5c0012080027708002bd0135a9001e53cbbc00080803c01032744801e08001af19ce408064084661b0002588036082e37b000054800e,
  0x8000610f3f0c8066ce4dc8001e0801fbb0b259c82fa058878001a080644300251c80b80801d3900090c80ba080550d011b2083607dcbe0003202744c008208033670010c8814409230ad000030802cbf897801180800a673c244880068bb62400329764980004080009509831080323739ac000608003b301a480804242442c006c0877c4b000074804808011630030dc80060800b3f001568807c34227000123460bc001a0842f2f000058802a56fa7c00720805ed9008e00807c0803d7b00136880141b05e000ba080210d01704483700800fad06f3cc818208235c70011f8801205fddc000a080048ba1bb90800601cd4c004e0269e8005a0249fc0014082e9b50008ec816802a2bc0060262dbc00280803b9f0051e480840800ce3001fa480120803c1f05cf4080a2080201d00e75481100800c61001d3c80de05d3a0002806e3d0012001f8f00062,
  0x8010f10b817c80480298ec004e0800283167ca0801aa3ae3c0022080394d03bf2880360801b83000c5480240298a4005c080008b08005cf03a96d000a0800139095808800e20dfa4009ab4997800183c56e8000808000290c71788022099ec4003c08000a34aa06c800661ac10002601e4840034080013702e7ac80320836373000848801c0803847043c80803e0800d0302842480522f98e000962525f4002a0801369012ae0803c0800503cc8da880860800e2110ac2c804c0a3b54013e08005e71538b882960e980c00244a20cc00340341c4002009a3c400e208001912f18b8809e08042f1005eac80e81a1e0402d20802f7d080c9881c208009f500595c802a0800823099820801807b23000340800c73499008800808442ab0000388010080048100847880124587e4003c080c731000cb480060807eb90164d0800e31addc0060080020b00c1b4801e5ccf480052,
  0x8042dd008cb48082080010f08001671fe8e9002c085cce1000170819e080022d008834828c01a8ec0020080ef95001e2c806a080260b001cc8800e12f064002e0800745004a7080664da9540020054d24000a2c1f3000080cda00005e080050b0380ac809e08240a10003b881780800c0701f578816a3c32b4017e081a97b0000a880c8025da8001604a1cc0030c2b6d4003226cd28001091b9d800380800af31693288072080065502c0e48088080f6eb0054cc801e0800a6103fb28801a08016e12c8c4c80405cea640018080db73003dbc8060081760300063c80a8080059f00e6048002334e5000046921a800061c9674004a10b578023a08004c7005314845043eefc01d40802ea5006194811a080019100b8b8801601fb0c004a08026ef00ef488016080892300515480141971ac002808004635db04c802a08018c100a2c0805a083a52300008480120833e4d000078804e,
  0x3882c00303533c40048390f0c000648a860013836105002a60801ead01761c80cc0e46fc0020080121f0e7f7480220801c2d0153a8804a080019108001b1012c75004213c3d00042c4ba640022080013703f4c881d0a7c368008a08010fd00fd8482d02f867c00a008000e5080043f040efd00020299b0007e9342ec00040869c4003c82119c00600805a5b00027c803e16604800040800e71005a90806c0801a2d00e1d88020757e58001c08003d100c7808092b10e74000c03956c002805f6f402a88b5efc010c11aedc00320813c39000698801608006fd26d14480900808225001854806e0801a2f04df00802e1f87a400440807489012adc80fc050e9c00760800cbb1fda4881c8031158010808009a301d7a88056080a1c500799c811e080038f613f50802c312458005807db38004408002dd058de0805223610c0008,
  0x800eed4872188012028ac400780801db7000cfc810a0819f39000b008280061200001e61b66c002c01b7f4000a04bc180006b79c6c0092080019902c858804608083b100a794805402a114003823a8d4000c1d4814001e080044500a1b0803a07847402b42d334c01f29168b0006c59add800d60800acf08b7948006080064d00fa2080380802231000ad0801c0885a2d0000d8800608105830015248060080662900420c8050347d04002801b90c004e3e1c6000783fdc5003260c3c64007c080020900bae480560800755069e00800a08013d9003f3c802c0964dc00600bc04ff00000480f60800161149138800ab528340006080006508001c1493c990014080316d0091a08066080d1e300056c817a6eafa000b80800fb5006ab0830208003fd02bcf4805428691c00523fb6a0004419fe28000c08007bb269080801c08092c500ce588036,
  0x8028970022c080040809d27000588803e08009fd0dc87c814a02f4f80024087b5e10000a0803603accc006a08001f708003e501f861002c08088ed000ba8806401ed800170729da00034080a9c1000498804a081b71300142c811e080023350d9d880240295e000300800dd3371c40820c0801247000c2881ec0805cc30002f08222080134903451c801808003d1080041900cb5500b208001c903502880061cb15c00420804b1f002898807e09ccfc004ad07dc800100805c0b002508804808001072500688006d6485c000ccf9cfc000e3d77680076299e14001a947a3800ea0e6fcc0276080b567001a48806c080017b01c75081b00807597003130824c03185800161e56dc003c08007e118dc1480420801a110030f0807e276f9c0030046434000808033d3003d04801c0800e17005f94801e081c621001110801ac7ccb4002e08000b308000c744b1a1001e080139f001e3c8018ae94ec0006,
  0x104760003c400ff8001a0809a75000dac800a2c51a0000e0807b3700164c805a080535d00a1508040d725f00050154e70001602711400980800ffb014bb4808edbaea8018e3f9af401060803dab043bf0801a080187d131ce48004028074024031232402ca01e2400044080010f08005c9027a190006514d44008e0ba63000982ceb200030080ab4d00050080486d1c9000281300e000202e26a0006c08020c30f82d8800a0802fc301b96c8008054fec00360804043050ea88030a82bd800460800bc318ea9c8012080017b01f608805008ffd99000028803006b88800522eeb04006e080089b02ea1880760809bb70005ac81dc080014b057304813e1d1598001e0803e290050fc80820800c5f00bb6880de080e41900015c81c8080013901b774808acba5b8007408364510001c080e208005d5080064d002bd5008c07a4f4000a23b1d00008,
  0x8001910377408050047560004c080413f0003a8802408012b32678408008084775f0002f0803a0b769c012008020c5002eec80c208011d1000f68819802aff8005a135efc0052a1ffd00056210a1c01e6cc9c08025ea4b65400520240a8003e02bd8c011e082b29d0005a0800e1982fc008808e8b3d00003c80440800397255f64802a080235102bfe88004037350005a128f1c0018c1656c005608045770061c080ee080187f0a269c80388a98cc000a0808f830002a080420825def000204803c08001b100fbac808c08000c108001b702398500540654d4002e50c208005a025d4c006224e47001000800ddb3f459081f408484930004588034294f00008408059570139c881b6023b2c015e6b5a30010c080107b29cb08803202f66c007c0802f0b01b08480200237c4002203742800540776d001be080fd7b001eac806a,
  0x60e04009608002571c41a880380800bfb00215881180807fc901315881fe0d71e4060c0b6a24001a080cac30016f0800c080017b088bf880480807e2b003398807808010a50040288058b7a54800082354f8003c341d20002e0816ac3001704800808009850309d4801e080366d0073b8803c0801999195800804c39ba780002182374001e080017509008880341650c0001210bef400120f7458003e0800aa900c01c803c8ee3ec00640537b400a8080048105d3b48032c67b880004080006b05010080740a9c8d30000088270b407e801e0080a3b70001e88034080009d0256b0802c080242900b7f8804605cc1c0020080c22f0003348246080588d00de2081ec74bdd8007c03ee50003208012cd273eb48004080ff4d000bac80560816ebf000b08800408080e10011708096082ffbf0000cc80380800cbb0f5ddc805a4da3e000a0080406d000660807e051f6c0012,
  0x81e5350003e48104653adc002208001a503d5008020080011b08001612c1dc100fa46871400fc0800419496b5484403ba34400220800c2f0511b0806206c35c002e065eb000a23cc60c000e08839e9000070809a0805abb01a79c800608009f500def0804a083b5cd0006bc8004088e0870000fc80120801fff000e10800208004cf09ec54803c0800b65003f94801e08041ab008d5880600807f4b007fb880660806989000c94800c0801a93008024805a08978ad00008080940808af5001ab88002590c44003408002c500543c802c0802d43000ff480540802cb700216480c442d71c002008029650385f484a80804f190038ac82c608000950220e8807e1000011b82794802a08006d30c6fe88082080049d06237c800819006c00fa664b90006614c88c000c0808d5b00224480662f43c00038080113900b270800c08000e30326f880104e9f18003208398270000a4807e042178001801a4b800160814c65001be4806c,
  0x80876b0027dc800c03ea44001c0802149000954801e090db9d0000488014107bd0004009327000080801f01002080803608c8489000094801e01a8e8006c02000002880edfd0022687a17c002037a4ac0088080a5f700171c803e080975d000668800c08013bb03b2c08064080217301c608803c08018b300d080807a080580300176c803c0800a85d2aa2c80180801f0f0d705c8052080001d080002f0ea9c10062080224f0107ec800608038530101908058098340018208015d70426ac80f06c3d0400cc080797300186480460801777035da8807408017a5011a1080460804ea103891c8042080068345c9c080069c39fc007a08af4000b235774400481e0c3c00c80802ccf01162c81ce0800119080036d06c261015c01bd480132080006d04051c8034084a5f700003c803e03ac60001208000fb299dd480460800d8b00375080143418b8001608063d900eab4802a11fec8010a08b5d3f00001480f4,
  0x802a1300dc44801a080006708002cf084041005282bc84002a0805b1f000cd8800c08012313b6130804a080060d0037ac804608042c502ed70805a09a07cb00000c802013c14401481a64840056080016712056080b408001cd03465884d875793800f6048f6c015201fa3800240818e59000770802204da54002405b08c007e0801945002aa88014082b07300064080a00808b5d00528080122f0fdc00780800bdd00d1f480ae177330002602024c00120801a030345208052083797b0001a480200802c87004f1c80102f0e140086080016f019130804c37ab98007808003e508bd2880202e2fe8010608008cbd3e54c802a46e9d80068081a2730002c8805e0800ac10016ec800205f06800302d37a800887fd388005a046614011c080051b017cfc802e0800eef00e5e082d22e480c003a081a099000288803603204c005018d2640030019eec006c,
  0x8007730368a0827805e7900036491eb4004c080b6ed001af4800c080214f002a3c8074080480b00376c800c086eac005a0e6e6000349e13d8001a0834187000074800c080a43b0017fc8070c70e3c0012047ec8010e08002870cb30481928a2fe800b008025e10636f880340800065023be08026080109105b3e48036080166d11d5a880340800be10024c0806808009ad006830800a6a13ac0042bbdb08003204abe40004080811d00314480060817e37000ea081a001bee00142023d5403f8081213f001f34804608005cf02352080680441700010080b93b007a10801e08003f513e684800c0b250c000e080bc000b418e91802209102d800020800067080007108526500580f903c004a08014bd000c70800a08539e100006c80120666480032080d0ab0002bc807008032b7000ad4802604c1f8003a69a6bc001e0483a8004810000118fc028802a,
  0x8322690000a0804002ffa00060081db090005a080320806c7300161c809001fed400600800fd3008c8c844e04d640018e3b17e40034104c04011a080130d01da7880540813931001260802c0aa3d8005808017d50063d88008080166f032308805a0801ae30e40c4800a025b00000c0805b970003488018080472f0028388024080080f051bd0803e0802be7094114804c081e455000b34809c08c8035000084810a083059f0000508030080ac7f000250802a08000d304750480ea080044f0358a8825809c84fd00000880ae08002ef009adc8004080fc9b00078c802ab590e0003c1b31380060080050b0f44e88032205b5c000a0800b8915dbf080ae08006850025ec802c0802f27002d2c801e0cfb8000420805989002fb480a608002bd00f870804e0201cc022a08009ef079ac0808e0800a75027f848038125d7c0030082e34300010c807041535c000e15a3a8006a17037c00c6080aabf0003a8830c,
  0x3855e80010080005308002b3034009002c0804609007310803c080024b191048819008016cf00fc7880080813283002528838a07c7bc00460803a5104e888804a080149901e704801680cfe800389299d8001e08011a100850c801205d998002e0804c610004a4801808003b906b67c800e094db000521d0f040006134520001808006ad00f7b08074080130701349880040800241112a4080b408038710029e8803008001a300dd888024080011b08002dd01d67100e6d2cc5c008808000e308001e701ae2d01a011ea5400900801087060b54840c887fac00fe08003050728e0801208016450010b480ee0803b9f012a208030080696b000300801a080008308000a73f22f5000a03a4b8002453ccd00048849ba000623ddd44001608032e9000b708006080033b0109d4803c21983400200ccc2c00660454a00010080215b037bc08020b653000040080025900738080f0080023b0071a080c808058ff00743080d8,
  0x800089032e688066080004303f804806c0a27bc01640801af300263c8130081641b00048c807a080b75500174882ee08017f3000f6480220c53580030080078d003cd8803e0801ff3006d6c8006080fd5100028081080801979003cd0810e56b414029e350d78000e1aee7c00525581380030080247f0ec1d88042024ccc000e0802b4f002d0880fa080123704d0c48098225ca400160806421007e788026186dac00169e41b00012327b3400e00800f4300147481d2080507100043881d0080634100a108800a0811ccb0031bc807834572c006c08020e70c23f480e4081608700030c8012080098f004c20802a080351d00189c80500803b530101448096080477100b18080360800a9906983c8006080043f006748803484186000ba9b5d94007e080019901c35080a419c3d800826a8a44001e08e638000208109f700071c81a208002a108008dd0076e1000e19ba94008a076d900054,
  0x27633c006839120400c65c721800120801a2301153c8070049b240002984c5000b40800199d803f8804c2d51f0000c081b565001d8880261a437c01e004d1dc023acb1a58004054fd38000663b70c005c05a2bc012c080058103f49480220800b5700ad8880180806caf000228806808076c30002c880100827721000288803c08079cf0003008018080743f00f45080060218c4000e080121f0069f880b408260c900044080245f3a58034255bdcc002809858c0030086174d00021c803603f1f800060802a01009eac804e01e6f0019408003b3378508801608142bb000ef480420299280062c5ea440106081033900070881ee080ac3900069480360800aa90b7dc0806608674d70001f48052080007f7274d0801a080746b00ca3c800a5b0de80054031e6000c60815a2100012c80660805b790003a8801e080062f0e637c8002083c7b10001d88040,
  0x8000ad099318800c0800b299cb13080300ab27000a448d1a800720c4cf77000004809c0843d7b000044809c062bc400120800529009e90827c7fb24802700804e370004e88010080aced005f5880540800eb735b7d0802003c37000ac080580300484880b4085b05d000090806006f990002401e0d800427913dc002a14b65000420803983008d9c800e715e500246049bdc00067035c80028402018005401abe00030080a1a5000240806e08007e101054480760857a5b000258801e0804dcf03663c80021148a800420800209019b1c80643054b40002080052713c298809008005030039e88220084776d0004c88020034cd80046b0034c00a84fc05c02220db708001a4e352c000c08006838611e48028037c2c005a02062800320af0c40052080056502c9d080ba0807f6d000474815e0218e00054627a180202,
  0x235e40100029a54006608001c91bdc20801aa90f3c001008007450058ec809e05e8b0000606715400480802dc501327c80580809cd7009c24804257e3400036a138140054084feef0002ac8012,
]

theorem S0 : RSFrame.seg 52999935000000 52999935997370 0x410400000110500114000114100000414410014410104104000000110004010045144000515054011404511411441445451551445550511554411515155451455551555455555514450455554555554515515510514555555555555555544455554515555555555555455555155551554555555555555555555555551451555554555555555455555551555555555455555555555555555555455555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555455555555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52999934991808 0x0 D0 7657 = true := by decide +kernel

theorem F : RSFrame.finOK 52999935000000 52999936000000 52999935997370 0x410400000110500114000114100000414410014410104104000000110004010045144000515054011404511411441445451551445550511554411515155451455551555455555514450455554555554515515510514555555555555555544455554515555555555555455555155551554555555555555555555555551451555554555555555455555551555555555455555555555555555555455555555555555551555555555555555551555555555555555555555555555555555555555555555555555555555455555555555555515554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52999935 * 1000000 ≤ n → n < 52999936 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52999935000000 52999934991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52999935 <= b) (hhi : b < 52999936) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52999935 52999936 RSData.cov b hb hlo hhi
