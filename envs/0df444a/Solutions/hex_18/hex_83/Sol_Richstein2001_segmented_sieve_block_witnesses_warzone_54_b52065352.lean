-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065352
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:24.869785+00:00
-- url     : https://prove2.me/submissions/a6b3cdb0-8140-4d35-a10a-5b1f7fcfa245

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065352. Every even n in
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
  0x363efc00dc080226300fc2480480800e7d0181bc806c080659301c5cc80480800959021324801a08126670039f8812c08040870017208352080169f026214801808002bd04c26c801a0809635005a2882aabffc94001a0d2f7000280800125033a80807408922a30000e88040080017bbc1318814608005cf031334800a0802cdb011448801885e978002a080018d080044500c2c500200d955c000601d4080022080006b99158480022d146000180802a89012f10801071e950004a0807e670157cc8040082fe4900006c81820a817550000088310421218047001d168000401dbb00026080097120ef0480300801885008c6c8016209bf80018468a68001a080043f0079f4800a08003df0100e0801e4e6e3400022707a0004c085fa3b0001c880920a4b2400120800da30203808088080ec0b00045080380800dab006a008058033690004407bcc8001c1bae30002008007512f50d0962c,
  0x10d06c01244a47d40026990500003a08003a1ca0044819a12a7c801cc080009d0a26c080840803d2d007488805c08001f3182c00801c0d5fa8001e09efdc000c08008714f6d948218080457d02b46c806c0802dc7002354802833bdfc00fe2e352000880803d3f00075081c426888800460800017845f1c809e0db440001808019b5001570802e0a2a05d00000c800202e4500066088486f00002c800ad9dfd00014088162500006880100800ddb0311888048249ca80012729e6400240801da7031e54801e3b9190015808052450004a080ac0800a9f005208818e0804b0d0009a481d2081e4eb000378809e08bbbc002a080010d08004a9013b39030001b6680102080153700a30c80160800eb100d0c8800601fd7c003632ee300002080462700e80c800a0805a0d00fb5880064a54ac000e2ee0100076080266500108c80326f2ec0000c0236d800c6,
  0x155518002a096b36100001c80280800c5b015c5480780b43b400240804d8d03cedc8018084de1900006c8096080061f17e4d080b0080382101187080c0a111700040080730d0048f080920801c270ab3ec801c08001b10b7c0c80240c16bc001e080017b00d8f080128e5ffc00060800293008b8080b4080222b029b68809004b9a80096085b59d000054801e01b1b00042081045d004b9c80660549c001580807dad00589080ea733fb4007c055eb4000603b7d8000201a2ac001208008ad01057080b808001e73edf6080301a34c0001e01e6540090080025f43b18c803608073df008e68820c08ebf1300002081900801459004440804408016450d43788016080409100b4e48026048440012a0805bc9002fc481b8bbf4d4000c0803d9d03037c80be06f018003608008f95f952c801213d298000805afc8004802a1780028af38a8001408001513581c08096,
  0x8002ab1f6538801c08000497b04808026080006105311c801608010a5021d68803608081530002ac83d20e55a802a80824c8006a08006fb2c03dc808c080158f000c348054023dec00060821be1000088802414a940004c0800d2d0afb18808a71c1b4003608002c59f1638800608007cd03312c80380800a390833a480be545fd00068080a1ed0006a0807c081442500046880060889fb9000084800e0834b71000340825e1d9fbc000a04c4700042023d24000e08004a92f0cf080180f4d2001922abf5403a208000d30c92d8809c08000df012e8081cebf2a24003409e469f00000c803608037f300fd50802c13fc4800acd57620001804e270002a0800d0f0026348002039de8000a0adae40006109308003c0a7dc0001402f5d800660817357000244800a08021af0034088036b7d4040030080c0290008f4808c0801ec50130e481fe080089f5dd3e88198,
  0x80001d080006775de61006e125da40004615fb4001a080893900f1b880180841a8004008007e1053298800c031740000c08082c700814880600818d3d002358801a0843c2b00023c80826f3d5000062e2e1c0026216ab8000a0800653003fcc80240803b5f00228c805408e3d59000024800669a128005a081302b000114801a08017b30024e0803a4ec06c00142662e4002e108d68007e08003130d69d480360802345002e8080920eeebc007038685c0026664a9002ca08003f10621a483100262a4004208010b100a5a8803c080109d2e0f8080a49560680034080006116daf0801801cda00042088c28100003c80120800259133d5880205101a800f4022950005a08031b101335c80060800e350ee2f080020370ac002a085166b0000b880060800a81015f2c8016080031d0244808092086ebb700002c800a08008ef010098806e08016cf0033c4802a01c1d801b0,
  0x7ad0c003276cec800100269b8002a03c0b400de1ba998009e080021d019b7c803603190000728829d400ca095358014a0e928c0002080d3970004f08006077a34006a0800251503730800e0802b7b05f86c800c0ba2fc001c04637400603cee2c00124fa94006fc03de78004e3f99b40006080766301302080b07015c0002208018d723a1148060080075503b2a4801e6c5e80000257bc54004e0800aab04af60801e0534bc005a08018e521241080220800371bcd4d480060800b295ab5e080680807f130088308004080013311f65880200800167517e08800c0803275001970803c0800805060758805a1f082c004808001a5031d3c8030080023b00fc0482d0090c7d100002c80120838827000050850a0801f9d089f6c807869d264004608005b305a000803c0801e010145c88044080010d01ff00802201ddb400080872cb900008c8046,
  0x800067245d18806e08366350003f48006080025900b09080661c10a40012334780006608001af8a1424802e29836800680801b59022618800a01bc5400b40801e25028d648032080157d00143882d0116a3800de0816e5b000ecc800a08010f10e90b880143155f00108a01500002e08001c100bebc807eb42508005409b100004e0827f3500024c800602f718002a0526d4004e100001f94b31881a672084400ee08023c50042c081c4d3592801ba08001010d0224802013067c004c049584003c1555a4000e67481800e240a31c002a0801ef70057c0800808046b101fa908022081f58f0001748038158704006c9a28e4007008005ad04365c804a55a330001808022b703d58080700800b03528960800c08014b702c748803e09dbc4001022d79c02520801a7d00556881eead1bcc00fc583b9400720800e3b001c10812a,
  0x772a90003a081c92d00075c807a116f980052080153700a9d4800c080468100a2cc8026083e281000580802e101fc40042080625301f62080320800db7029f7480b266f228001e0490bc00142eb25400520804b0b02a45080da2d515c02b00800d3f0012fc803c081065100030c8044cf5e940064168d74037a036200001e082aea700010c8066081284d00237880161352dc007403dcdc008808007cd043be48056082bf01000938802a01c414003a0800c0b073aa080540804859014a18809608000efbb212c805a0820e9700067880242a1c50001808002cf0179a0808c081857d0024588096080052f2142dc805e07a2e0037e0816a1b00015c800208017410242e08010050640006e0a4dbc0022c84d20000e0802221086a14808e080042528cf0880080805117019d388052082a61f000a8c80320816efd001450801c1c2fa8006e081370500070c81ec080116300768481c6,
  0x80df4b0004f880420802a970042248060082f02d00042c80303d832400620800ffb08aa70841e08039b30092c4822a080521b00062082c80800347080043f016cb100080808f53000740800c1e49e8000a08007374a7cfc808a50c100001a03f16400721a4cb8000c0230f00090085690004202024c003408790af000144803e298958002e080009d07d1cc80120800e5d108b588014080a8fd0052a080480804b43016d50805208056f300081c8002080178d0f67d88004734ee0001a0abea4004082764c003ccf86640018081040b0008f48056047648009c080a511009e608030a12cc0023808000ad08003370aa3710096080323500d1c485720815fd3001240809c08007cdd33718801284ea34004c0823cab00006c80360def60015e0800377110e248010080051508c4fc80260ceb1800123558f400041b2cac002608004d5070840806c080007135c758802802b2780014,
  0x21835c001e9bfe5800060801c13005c8480181321f4000c687df400104b2184000e142fd80004080042d121f208086080044fa170c481021292b0006c8c7808000a08006a106e664801408046d503c1248042080031d00aec880100801db30a4628802608028c1004c3480465a2b80000e02c03c002e08715550000d88056030f4c010c0800cbb001cbc81c40819289000c2c853a080043f01bc28803a080025f0066e480c2024b50002203db9c00063c4e000024080009d0559388002042ac4004e0df6880004080028108db70803c0800607006d9880540803637002370802a030174003608006fd007050809208bd6ef000014802808005bfd5d98c801e080002f08000970c73810044080652100e9388016463b2400903f4f140036080a135001140800c080164f03c34881700800061080015131c0490052199ca40014180434000c316e1c003a080062f0f69f0800c,
  0x37d8c000c080be79002a4480040814da3000c248014a3b34c006008030a901e3ac800a08000b308001670b7c01001808005f31b2c7080140802f29024278803a05061c00020800af3007db081140494f80012368ee403360812c25000668801c0800eed1b3840801801f0500008213e00000c8349e800ee035cdc00441a366c05e208001750faac0802408005cf08007b50034a9004808003d70800665007979001c754b300018028380003c0803f0b04f8d880240800a75cd9740807a080306706ec3c802e080065b078030802a0807ba90004ec801208c821b000048800e0ff304001e980de000a8121ab0000a06d7f400200826cdd00014c802e4e79e0002440f908004408006070b45308010080008308007bb027e11000604ff2c003c0808ab3002e44806e70f25000f6080128f03631c811208001852ef14083a80800f6b001ef0837e0800551080081500402d00120820047000150803c0c71b80032,
  0x800685008768802e65dabc001a080101f004eb880940803feb0004508038020f60005a28bf5c0018024b5c009455ac94004474368400644bec94002a0803ebf0004b080080802b55001960803c58fee8005e080037708006d900804d0048080170f000b348018591ffc0072080033d0800445016ae9008a049b24002aa2c1e004ee65140c01b6086f4f100006880643b6e5000a85355c0018e02ce3c0028033ef40056080009d01bf688010080004309238880f01886e80002162a54001caa8e6c002a0b90b80056072814000c09750a30000148022080066503ae90801408033ad023f98808202177400381677a4004e09090ab000038804608002bd012a44813a0802ff50042f881ba30e64c006c07fdac027c452fc403981490d40070903684005a6e3070001e838b3c000c1705bc00b0,
  0x8003050800503004dc90042032b3c00ea08000e301762084aa083bfff00055c80120805fd50025588096080c919007c24803426a9cc0006067e7800544175a00024080166f0c0f18801e0229bc003c4f7e74000c080098f213aa4800e0800c1100149080dc03f6a80032028234015cb3d37401ce08091d90003408004a28f58000c080146b0f2ee0808a09554df00000c800c05607c006e01f108000c0802b3f003a00800a08004a301ac948024bc6a0c00ce4373c8000408000c56ba000801808028210016b0800608001a30263dc80240232ec004ea4f5e000320722fc006015038c00180800a8b0db28c8052c554e8009c080048b05325080cc08008532a39188050562fb800460803e0500aa34818c03152400980399c4008a080041b138710821c08002a50106a8823a0800c9d02a9f481442ada74001cb0ef2c002ad75dd00044,
  0xcea3c003876c3540036d8daf8003c081b551000770801c08007bb0f3048800e080064916fc7c80060835657000410801808030d705f0e080e23f48b4000e0811cb9000400807c08000b302fa488036032ebc001212a9f8002c0801ebb000d60801c0800b1100d1e880303b0ad8008462328002580800199080025700dbf100420800acf01ee34841a185a7801ec22f7400030080078b004da080360800e8702232c8050080868700430c8012080467b000410801e069dfc0012080028300899080ea3035e4003403d68c006e01ac18006c080f3770005608006080009d08000f102e3850024080023300b63c8018080b8d500236c80ac1dccac001833ab8400382beddc009a08f4fc700003080440816b3b0010a880103cb628000e08018d703c8a4800608000e9c024a08010026640003c07300800240a1400017a081cdcb00027c8086080244311c000812a08007cf003f8480da,
  0x800ac1005b7c810808326470001c4802e080349d000c308012058e84003c0801f97000ccc80360800607096468802a080024101e41480aa08000e97aa4c0801008051d3022920806208261d70000f480f0a354c4014e0826585000120804e080060d004e84817a847590033e09257a100001c8018270d640058080016f08004cf01e0b5002004e194003a08005111a9dc080a4041188016608214b500009c8122082a703000248806627bffc0010a06914000208010251b29d880460800293027d8c802a080fa13001848803c8c30a00056177b540034216d14001208042050045d8818605c45400f801bb1400360800061098c00800c08002ef008758809c79ba3005ee092164002407e46c0058080f79f00054c80484164840096080112d0056a0800e08039dd053c9c804c08010392250fc8042303888004404fae0000403859800622ec6240034082e2d30000fc80b4,
  0xbb41600006080004908001752262e5000208156a70000d0801002a690005408008710338e880383a3268001813ff180034082b6af000180806c08259d90004f8804e8352fc00e6080d15d0017c080fc0803ebd05a08883de9b603c019808043bd000c948034080715100060c805c08008e90025cc801e902200001c7eaa58002a06a584000808a374000a04e210001208012790459fc80ae20aed00054080006d854598801a080cca3002384801c08059d1011de4807e0801a2104af40803e082bba700080c801c081cb9b00026480060801ad5032700806c2d3a080030080041bd63a58801808018eb00eb988042039594004e0807e05003d38801403173001d80349e0008a0808baf00179482f00853e9d00008c80b80b1624015c080041900ce64818c08025b1077184802a07c308000e08037f7002e3c800608006171d69b0802ab06a3400780800aa900249480420503d80066,
  0x7018f8000618ecf4002a0808c1d0012488002080bbcf002504811e05ec380032082d9c0082080457f0115e0816805a99002ac04534803440800089080015b0526310022083de0700027c804208017f3297c48814a1ac45400a208149e100267080147f52380090080008b0800097022319001870e728000408002832a7770803008000d35a44708050080eb85001630801215c35c00047d69040020080046302f534802808002dd50313c8008145d3c004c0932deb00002480020d04a80012080062b0d18fc805a080033700af9080060ba707b000004805e0800a9700db48803e080006b033cd480e802e65c00a208004d50ce7d88014162c50027c080014b1a30d881f2080bae30056e482140818553000744802a08004071f912880562288e4000c08030df0012ac80ee522018006e080025709692c801e0800ab501cdc08060084d33b00008080c601a3840016081df75000558807e7121040036,
  0x8016190cb3f480fe08003e57eb6f085da7cb06c000cb5d544005a0802fdb02f37080900800035175530800e9ff3ec000c080204d000fac801e082439d0009a0802e0552e4001ea8c8e8006214c14c00601eed04004004ad0c001a16723000820347040038080007f08000ad022b1500280831d6900030c809e08000b30404f0807c081bb80050205d180042199094005a0807907000400807243d47c003c0800dfd00f58480760800281402b5880620800e090034f480f4080006b0bad1480480800b2d063954826a080245f000c188006046e8400202a286c001208a452d000068800c5c6b6000fa1aa57c017608a560b000040843601dd840032993670000651dd8c001e08006df0052e880ca078294003e087f8ef0000e8803008032f9024ab880520802047005c64800c267dec0036080b1f50036f0801a5140e400241ec3dc0016,
  0x800043049ed88062a1575c0036176848001008001a3023b68806211562400fa082ca370000908014080085943e86881ce080259d066b84817e091ef000b6304eec007c080035f02e4ac833ebf3950008e080006705d0848054080c90500051c800808005090857e4801c080083f00b694805a0bef5000320936f850000148012081d7f70006f8808e08034c9082c44805a0227b8002024b1c800525978ac0012a62f300026080250700413c800c0893ce500010c802408001df2abcbc809a01be1000780802cad00336083a20901a40002029f38004c08040b70007808030080341902b320809c1f84380038124148001208012af000eb4801630739800a487d1e000f40801fff0029e8820c095f691000020800608300e50005e4800a080c853000fc0806051c000000805563000240a00e8001e03239c00e20800c73228138804405dc20003a,
  0x336a5000380800c9100608080f00802dd30275e080f424dd280006081cb23000d448056080005908000ad0c9e010070080399b014220800606c41400b40800e4b0c212480900801b2302580c802a02bfc800bc04cb4002d00802831039f2082fa399484000a0800d1f1462f8804a0214f400ca03bf1001040805eaf002ff880ea2c609c00060867979000028802204533c001a11d230008a08042050007c4801e08068bd009440800404f188000c08009850e652080300801d87004a40801e080d3a5000204802408013ed05603480320f6538023e0ad5a40486080048100861080020801ba71615dc81240800a4926c2a48008053eac005a08047990004c0801609f2b1700000c801808006071e753c8002081535500226080400800377227460805608021f10010cc8228080349d03818c80520801f850581408036080002b08003d70640ed00381bd814002e080013969ddb88002244cdc003496813c0012,
  0x8001370361ec80541e18b4001a080024166676080060363bc0022081d081000db08018080006b0800277026be100a208000a70484a4805a363918000c088c55d000030800208008adce3a2c807e080006104d35081b026761001f00cb370007e0803cf7060b64802408029f300bf7c84380800869003e1c80320748d8007c052d40001e080b58700194480500802ea3001de480041c07c40018dacd6c000202ad18002e07a274002c08046df005a5c80b20800455020e50802a08000ef080011548825d001246459800320619ac000c1f38a4001808cffc007c023d6c017414ae7c02fc01dd7c0018080b11f001bdc802e0556c8001408034d300d5e0800c08e32800780800b8d0041c8805e08017cb108d14817c06aea4024a080051700fff081340bc858000a080078d14a35480025db6f0000c0334b8002a08000710b8d8c806a080c8ef004fb08030,
  0x4e00fc000201fe580012080031d018d1c824c25eae40204123ecc033a080136904e48080da8bd09c000a085a5d5000138800c08009c700e6a08014081e0cb0000c8801e0b3bdc0064170034004a23f860002808003d728b4b08036082a57500024c805a053e50005a0801c3300e37c801e07188000420b9afc000e023ea00022080098f0025a4801e5e6b60001404dcf80082080027748b634801a0772000064aa48b800900805a850273488024132330004a023ee4004e0e34e0003a19be4c002003758c001e08001df01b8f0804612dd4c0044064ff40870c1d8fc000408005775abc7c802a32ce20001e8eb57c001e0801933002e98800e0800e2f004b94800a0800565080074f002fb9002c080135d1ddd60804e024c5c00ac251cc4003c01a10c005a0800199065940805c080b639008d888046,
  0x77583c00324c769001682c28a00072569edc000c0802f75000e9c8046080138702212880aa0801e8f00080c81720800b650d5de082760808ba30006cc801208006bb07ee70800208005272516ec803a08042530009788042080462500063c806e0804d5100306880900ee46800540802f11020bf080280800dff004c20807a08b9cc021005caf400604cccf4001608000651d3ee0808a5a0b94007a08507fb0002f880be280000368c234808c080dc270003d4812c080020b08003b902ffbd00d208004450aae88813808001df020f4882d0080015b17e618801291a4ec000408067cd00fad4801808013df0c29dc803606fb100026129544005e01ec18003c08004a300849080180800095056e80801e44def4006608008f501b198803c080029300a50080188c5bf0004408005bf06027881d2090b7c001e0800c7700181880860fa8ec003a080058f0047b8804a0850d1700007c8040c2e074000c,
  0x80768b00f77880240800611c5db908046102804002c0440b400c4080062b002814801e146a1800303a41a80092080152b002284827608c67f9000088816c0801613002c40800c08001250b2368801408005cf017980803439abd8002402e23000180802c230035a08030029f40002a080c70d00108c807404b16c01c813fa6c01440837a890002fc819e0213b000340802c9309e7d8801808002d7030f788002080115f01bdb4800a080015123a00080d4addff80118080003b0800185092e3900aa0801d3900502c807008001f7080024b021dbd0012022770000602520c005c3d19cc00f00af0b401d4077174009a3163b000c602745c010202ff400042080f0400c6080064105b650803e080247d001dcc807609e456b00001880b008000ef0800191016d3900d8080429d000e1880be08073c9000414817c088d3c700004480c408190510000b480363624900008080007108006530211410016,
  0x8006fb2321b8808c080bb970007108046819f2400780a155a900000c80080800713007abc8028080298700657c801822adb400060801a510d49b8822e08021490b148c804a064fe800a017ff58004e08000ad0156e48260080009701a0848090c39ebc01ba08bf84f0000188044080018502929080526927b4003019e2940164080c41f0013e480040801f9d000a74800808112a5000e9c804602b98000260727240004541a7c001408004c715dfdc80121311e000400813e9b0017a0807408003550ff20880a20802f0b07711c8412080664d0090308036098784002a01d97000980801d7b0009a0804608021a1004dc483080adb9400160dd478002c080009d040000801e080011bbba50c804008001a5337b848002080a3e70008c08046080001f14efec802c2c832401c801bb0c003c080060d00b84c800a08000ad6b97c0803c05449800180823c6f00121880380800d8d1151488018,
  0x8c10b50000748054081e30d0003ec800c080545f00166c803008036e300fcac804251f4a8017808000fbba9bb88332072ecc0226194e080048080010703b538803254f59c0036cab628005e0810e070000fc800e0b9950000695cda40024981c74008802637c004e08001fd025b9080de02450400ea02bec0004e08045490004d4802026b334000608070510002a8800a08044f904ddb4803208016ed09baa0800c0d1758004e0801e2514cbac802a0800ce500492880be08006cd009c3c8008080021d1478b480d615e52000f8cba79002bc08000c708001f30a7389017c080033708004cf00a4c10012027d6c002208604330000d8802c0e770000222da644002a0802fab0933d8803001e588001a5bc244004c0803067088a9480120562f8004408066d1000370806c08000ad08000e50dee490372080051b6a6cc480540802653017194804c087dc4d00003c80440802f510928848022,
  0x1ca1340018453ac400040802903000cfc80602bbe4c006e58eba800a208242ab0007e4803a0800199034e00848208001fd04e374801c080c34f0030fc802a0800d81018270802a30d08c00087e7504001c2e217400480800bfb01e69c805a050d90000802878000720c37fc0054088888b0000d480100802a8b0b67e480140801b9d003044802e08008210654f0803c1028b8004e17e284007e08002f91a40c080c80800407a6ceb080ea7b45ec00cc923cbc04a40288ac013e098780002208015c512764480327fefe8003a0801c3d003084804e081a915001038809c0800ec30cabf0801e0852afb0000548072194e5000240800047063dc8804e0801b55001ca4800608014e3002b8080061faa9c001e080127d0084188026080da770001dc803008271750000dc8046080015b881d008096080074f00b70c80e41477bc015617b1a0003c9cf888000e,
  0x6fcf0002c080fabd000f38801c080008301f680800e0800e750015bc801208551290000408076080015b07290c8014080f5b7000104800c0803a3100073480120800b470082f08016776bbc001208000b5080052903ab61003e08035e70178fc800a025dd000a2080c06d005b8c800e16beb0002a080e22d0002bc801808088eb00a09480180803c2900084480065f1bf000300801e4d00e530808808011ef008880802c15d1f8006c0801c730025d0807205fc74033a08013d5127ed88062080065ba8fd34800cd290c4011808009e302c5ec820002d91c00a80845c9100006480a84c355c00c408011d1006c5480320802eeb00062080a0080661d00fde0804202bd0400360826b630003f0801808000df08000e9143d01001808059db00d95080500800047080026508a73100be047fac0014404a04002861109400020800e09767698804604a30400120800517016ba880ba080005905bac48020080020b080063d007c25002a080083300268082fa,
  0x870681000058813c0805c75008040808a0800185024b7c801208000bf05629880080800e270047f8800c302320001e0800a81301d4480180b3c840022080881b000450808c08013910039c88042080143300283480f4080057706006c84fa08001a300a4088102080151100283c803a02f6400056084a1bb000134804c385734000e0802b6900772080404be8e0007e7c494c0006d09b4800120aaa240050080041b080060700419d012608006f7032e18808a080121f17915c8096526958000a15023400800261ac0004083f0b900054c800c4d6a6c001a08016d9005d20802808041e7001590803e08018770016ac801c0806be10088a4801e08004a92df5a0808a080009515b04c80380800c890acd9c80280a4e74001809b938500000c802a080003b2359388050958378001808004812f3cd8803a0800fef019ddc801e01fff800e408005fb03da4082160803bd1012f9c822e0801a11001368829a080529d032f34823a,
  0x8000c70800443032051004e0800aa900a31c806608006fdd203e880be080125300111c801e0e99d00048080058f01a16080980800d1f049fd080d8bded4001260800d0f508474826808000e907e2ac80aa082cecd00005083f6080a5a3008a4480220818b93000ae080980a0370000a0801da700a4c4800e0808dd300124080400800ae7001440800ea1f17c0006080469d0033588010080023b08e9c8800603708c002a08004193ef3b880420f96e4004a080001d095800c03008019a9005e608070184ec000440815bfb0000c8804019f698003014d3d80056121d3c00400807c690027548062080144501d3a8801c26799000fc0370c8015e0800f7f002b0c828c2b245c01500804e9500a85480aaa70a100010080009d08fa90801a10df74004e0802e37018c80801e080bc3b00368c800c08082cf01084c80040843cf300039c80a8080094d00d59c8038278c14008802a9fc00060800af10cbd188008,
  0x35d1c0058088f2c002a0891ec100003080420831b6b000594829028195c020e0805ba30002d082c004567000180886a73000100803c08048070014d880229795fc00446e5c1c0012039ec8000c0803b7b000c8080280806df7006f90800c234cd8007e0c51cc002c080125f006a3480765b5b580014068a10003608005e73b795c80e2082ec4b00078080b408296dd000078801e0830b8700012c80fc080130d0cab24801e080312d0048d8803c01a370002408005d1002fb8800c7b633000300800edb0024f08032080a9c1006b2c80060800a1f10d500804608000a3080015b18279d001a2696c000ac028d2800844cabe003f23580fc00f00da66c00f40800b2301fe5480a40dd26c010008011a71dbe8481b20671f800121adb8c00120800b65628dc0801001c1a000120204e4000c080f94f001f5c804e4db4b80006080023b12858c80b6,
  0x49454005808e438f00006c80200800c3100e71c805408010f10a28d48010095ab0700000c806e080321d0522e880ee0bf514003c3d2b9400ce08004250080d8804c056640001808265000560c462401f804dadc053e08060df0006188032c0d3fc009a0800b47006960800e01cff40006021de80058027af800060c94bc0020c4ba9400120436180004217650007e749ae4002a0c7740002c0240e800240800b9300cee0800a43289400022e6108005a0821137000b84806628a4680006081476500332c80700826de9000084805c080618b0009bc804c088fa4000c080085950ee9c802a02556000445e8368014208008db0042b480a403e78c00ca080004f07339881800a6c68001208021d700098480380800e4b004ab4802a044c5000120800133027904807803646c00b8279d5c008c,
  0x80201d013e0c81260e6310002602df0403dc080926b0022ec80080801dc5018b8480540af1b4003401fb9c005a035c8800181e586800f6184dc400f0081cce50003cc811608167050007f0802a080064108008590031e5003c0246a4005408894f100001c80520c8f28003208002b3080047f00544d00dc0833877000744809808026ef077ad4804808000b51a5cdc801c0800869001ee480020800aa90c8da08018254e300042938614007809064c00100b25fc001208004ff010a58803801ac3800820800a57208c1480380800277018a4c86ea080007f08000891dd58100ae23ab44007c0800f5b0020f4800608001cf0aa9a08018080083f033b7080240838b190003a880080547a80046084196300044480660804b43023940801438cb28008819cf0801220a20f5d000014802a04be500078085fcab00008080640806b23001a5880202c63a80064080258d019890804e0800a7b00435c805c,
  0x800cb9066bb88012a271dc003c080022d7c55c4803c08000b50625d4804420549c00400846240048086ca090000cc802c03a85c0036080217d0016e8806601d41400101352f400a2024858000c08000e50197708008080e9030014e08016027084002408001370120fc80ea084c339000318801e76dba40788080035517d2a480300db1dc000a0807019001ab8801e01ae8c0054080011500df8c8092080602f013b5080be080a81d00524480c65bdd4800140801795017ce08010080001d08000c71e6481006208005a7008ddc807e0659c000521a2944002c01a614000a0804f3f017850803210d5cc000acafa880014080059554e270801808415010003a080540800b15001ad8803c080016100c2c080580800f25001b308002132494002418fe9c0006342cc801aa08001cd08007f70080d5000a080187d0383108026c769f40018090147d00002c80161d04180006,
  0x16cbd40024080047f02bb34802208004430542288030080041b6ced78808c0800515005000800a0aba2c00140802051009574800c5c79a4001e080101f1f6bd080c4080015b080061f014e690068080804b00ff3880340800bb90057f0800666c09c003c08505e700003c8008080549d00034c801808121b7002f24800608004fd0063e0800a0800eb7036bac80c008010f1008afc8002d15e5800420531dc05d628bf98000c4cca00006c049a680076080031d01683c8012368898004a0800fb3001d6c80a02a29c4005a0bb4d000067e888c000cd7ba7c002a0805f47005ec8801e0802965006f6c800625b5100020080011508004e101f4f100040292f8000e0a0144003408000fb2230bc801401a41400301ae75c00f0080003b8641ac859a080008902e95882588fb7f8011e20ad44002405e9ec003821de64000a0496b0005008026c90688308034,
  0x2ac0d40004080103f048aa480180800b8d02ff7c805007af1400583bc61c002625e19000180803eff005900822e604564026a286790003cb6c708001060316800600800a3d0019c88012081603d000a2c80061e7ba8015c6a8f900048080009508004c101a70100b0911c2000ea0806f610022948004080010706a40480f0080023b0091748036019cc800c603276c00c8331f1c002203823800680813c910033988010045a98000831e658001c0800223d5f2a0802614ef34000a08001fd012180805420551802060800a63005a6484142244dc0012080287509d280831c0808891003df880183015a8006609ee740062489188002e080c767001254800e080733d002e108028080243d0b1cc080300c53a0002625a23c00180898b450000ac80160800db70fad58800817e3e80010081c9d900028880c008003c70089588002,
  0x2d8a70020a083f10f00004480880800f253633fc8018080f26900252c80021a9d6800280800823002208803c08060cd0034b080c808044530005c080ee086a1810000e483e60bcf480046612a74003c080078b04a8bc800c072b9400120801ad7039918807a0804b6d00acdc800c0801ae30094248010131c94000e08017bf011ab0801008004252e3830802c91a5e8001c08002c5055020804808002bd4557f08158083805d0001a0816c080005306b7a880740899bb70000208072251b94001c4ee63401f8080336b0037ec81aa328200002c080161b0575d8808a08301ed0000bc80240810c4f00025c80a0081ed15000204801e0801df90b9bb0801a035a4c00060801c2718b0f080120c4e4c003408008ad0035ac801e742db8003202312c001c02598c001a080f2ff005d588082080096b7e843c800e048568002a0803c7100f35c803008023dd004c4c80660804459002198842c02ae00007e,
  0x3b84340050080392900cd6c8028084b49f0000548062080055156fcc080704800003080001d4b3ba100c8080139f2968d080707ce030004e08015bb0508bc80aa063f80015c03c2f8014e02c454017a080085f0020e880500a32c4f00000880fa08081590003e480020f2e60007608003f5037fec80026aac5000362aa0f4000408a51c0008d8e30c0012080149f037318808408000291adb0080580800f5908c61080420803ec5016a7c836033f83400562657e000280800061123b70808a0ab6cc002602d550004808000e90801e081ce046fac001008000e37e41f4801207e6c0003208014b7001844800608b2b002ee08000c10f1ea4801205c5f0001008537cb000210802a08329c50000b4802a01b2b8005a097b5d100000c801e08169fd000828800c0801b590180008014080015d0226a8804003fd0800200800481080079d0042b90034246ed0001437af38024c,
  0x7bfc30015608097390008948018595dc4007808004c1064e84806804d54c01540e12dc027608006ad023340842e080a1b700089c801608006c5076b18801401edd0001e20ae6c002877f514004408003013a9144801201a97800960802c3900c9a4804008127d30005c480249627240012d5c6c0000c08001f30fe80880aa0d0444003c0801fb5000c44806c01c9b4004208000590800161066c81003c08000d308003a1025689003c0801df50023b080600be690001c09bb2b5000018806001a08800240810b5f00087082520804b3100273c846e08008c344ff1081d00800d0100887080066446bc000608eb3800900858b0d0000888040080568001408009490e2210800c12c2c800246af8b0002208009c7001a1c812c080067f00249c80aa1574c000062df244001e080431f0058e8800c0210a0001c05cb98002a083edc10004bc806c01c32c0084,
  0x9037bf00001c8060080062b02ec4c804c29177402f008716890001dc80d20800e1d0094188064225a200060080052f0278a0801e080132d1ae05c80906abcfc004e0800f67002aa8802c08017ff0135d0803608045d9000b0c804601ac88006610316400140560cc0034080872b00023484d6066e90001203040400460800053088e608020431de0002a274a8c00340806ca10081cc8018082282f00032480060800ad9420c1880084f3ca8006408001d3009ed080ba0800ef9482e4480060800335b18130802c08042cb00177880106cbd78007408016af198bb0804e029ddc00ba089b0ab0000208024096b18001c04b12000240802e930007c880140806a370048108054713488007e08005510305548042021ef8003c0800f0b00edd0801ca16f8800840800b9901383080080801633003ec0802e0800599094f2c8054081452100039c801e6daa00006e08070ff00293c809a,
  0x80033501216882f6080d565005f8c804804ec74000608011fb008600805408018e50e7d4880e816e85802d808000fb140c9880101d48e8001448a4300028080013904d640801e081131d00132c800c08002f5061f44800e0802ff9019490803c0800f7f018de880040800773033e10809c08167cb002dd880440804045001910801e08125f500012482440439140132283cf8003208e0ac009a08096c1002eb08024080229d067d58800208005776c2d348022080ee0f00024080380329b0001201b30400162eba80003e083837100010c80160271380030a6dd7802b402c87004243b6928001e0801079181fa48030cdf5fc001403881c001e0c6488003408018a7025320802c0819c8000408000351ad000809c03a6c8000c01a8b000320628cc002a030448002a08558eb0000bc800a080013707e99080121004c400620800f4d01db288012,
  0x524d0000c18e2c800a202cae4002008a201d00007c80240800ec30ea4fc807608005930a5cc08162080ad5f00051c834e0802ddf01ab20816e0800b9b009c848102044d000192080ac9d001bcc801808009770e6f7c800e081d0030001f0800608044bd006934800609b968005e19095c009012d6a4011a080062f00cf18800e0c198b100000480f00800035080010707a7ad000c0800fe9004a9c804808010733d8b248006270d28002a051f2c005a08f9ed1000050803c088d1ff0000288036138dfc00060f1f40003c081d6f9001bf880180b8a0800240800265151030802a0805435002a8c80105dddac00540948fc0080393e24001e0800469079ec8819e08011e70f3ed4831c08000a308000d3134e45005408002ef08005090065c50032082a94d0006f880465a88ec00540800329c318cc80961e3708000c080469d009d80802c08003131c0e28800a02a174004a08001c183cd80801811e1f00064,
  0x25fde400786eb0e401cc0ecd6c002408000ad018a748062080071f004cd0802208023f9000ffc8014088aec002a080bac1003c10801e0800f0b0026b480880b17ec018808000bf08001eb01d74d038ac04660020a08006831253a480340801c451c10ac80500800d0f01cc54804e08001339274a8804662820c001208252950004088006198b7c001208004c10ce988807a82eadc000a5a5f4000140e96c800122622f40034080b5af00108c80f01568ac00060ae06000e02bf4e000040296b800185c7b58006e08010a50be23486d237dfd80004080078b59b3e0808008026ef06932081200800af3001960800a080025701095c80060800683010440801e0801faf05844c80424cb30000500803a31000be0805e0805219001e0c801408003f109ff5c80124cfd0800880e0a1800740d57600024086dc9100002880580800755ceebd8808c080051100475080a0,
  0x801b6b1653b080766b934c008008044db024074800c0801b55001ff4805e0818f59000cf08036b34dd400f008037d5000aec802454c924002c24c76c00d20873ba10000208034b0f478005cd7da4000ac080155f005d188018122088002a57939c00f8025024008e53c02800188cdaf8000e089ea8f00001c81d208003b902911880ce08116f50019b4801e08012b9091730801608000df08006830178ed01920261c00120264480000cb27aa800aa080013901031c800601fdd800b40e25e0001c0800b3f015408805008000896b9d28800a0818c7d001dac807a226dc00034021288036c716280005a407de4000208ddd800360bf9b59000004804e033d40001208fcb4001825847c007e08003df003a70808e080016704c04481acafeed400760630f000f00807a5700093080060806c83001bb4804a0c9b9000f6,
  0xf3a5000420801db301188c802c0cd10c0090080115901df6c805e20101800200801a1100fc98802408007ed95d1708118080008b01b120815e080083f0441ec82440802fe70147e481220803e2900101880fc080160721ab2080780990b6b000010800608edbc000408035c3001344804e0800ad9001a4080440821049000718811a080071f142c24800408008c303468c80b40bbb9c00320805c6f001070808208027b30147cc80f0080a2910002c481a03528d4003a08008e1014f58807a6c6c2c00e80435fc00320814cdd00013082fa082100d000074803a080020b309bb880600800aab014f8880540805d3100102080240800a7f2eed6880320802527000764800a0802f510527a0803c159288000c7260f0008c108a88005a08001b101186480840c28ac00a60b145000aa080c28f00082c800a08027b9002478802a61a6ac0090546d2c001e08000ad01bd0880147255d0007608198670004a480aa,
  0x14abdc00e0080741500cfc48406080448f000738800203619400820ac7a00062483c040030023974008e1fc6e0009e080703300116c8018b6429c0018080045500d4d4801608002bd00e178806c09300000de0ba054000c0800ffb4a3f7c8012080085f0b78b880e0080090500375880d608f8dd700002480ce0802ae300070081a2aa901c00140801c55027b6c8024080094d00cc648016043da000e004b92000180dcf90006a08077ad00702c804208017270022388086a58824055e0802cb70018508088547500003608003f514c3ac803cd6758c003e08231470000a08028080101f00b310800c08028c10005b8800808ff46700002880160803f790022bc800250cf9800426bf0bc00b80800b4700845480240301ec00c60800b890042f08236080050989b67c80184337ec000c080011b0740a48070080700f000594801e16bea000240ce1480024,
  0x800125080028303f2510018080063d2fa700800407f12800060800b6f00465c8024080d97900030c801e0598f800300800089029f88805a0a153fb00000c800e100047f01116880960814b4b0008cc800a067b78009e038324000a08016eb00a578802008163c9002528802408009c700c6a0800a084656d0001448038082f9ff0005d48024108f4c019c080097103bc1c807a4bddf8006002b40805f208004fd00824480140802149003b148006080003d04f730806a080ddc500057c803008a6c970000848008c0f65c005a8930c8008405a2f00042080006504b764800a080543b0002e8807e08011c51d14a48030066bf400740804a3900191c800601f418004c549390001408085a50057f8803a080023b0b5f8c8032798f500034167f88005407d940022a054dfc000a0800eed0f32b880320833ab700075480048750c4002a958848006c0212400002084115b0000a48004,
  0x8009fd0033648016020ce800540e46900018080038b08005cb004e010062d5e8640012031f58004609e4fc002008001f7009cf480220996ae100001880240800ddb0120c080540664080014080194504cf70803025109000580800773001fe0802a08039950093cc800c0cb01c003c0800427696f2480180802e370072848048036bdc00120800751007518807e08010a5008274815c2d27e400301af5a40318080089f0b40cc824614b45800b003315800e80f32e80014080401b0281f080160af32c0018080033b499d94800e08052e50016b8800a0812b1100123c800c08001cd0f090c80080800cb516997c80760807ead000870800e080121d09e38c801ea856c8003c08003a100a88080cc3e5388005a01abf400ac0d7d840140413f0c021a08008bf760f0881a00665c8029808a86a300001880ce080332f04d14c80c401c05c00080800481d44dcc802a,
  0x87f3580082080dd6f0001ec80184d4114000604c0c8001803cd08000c08046df01c620800eb568f4001008018d900afa4807e3c0bb800488e4628006e18cafc0124080064900231c83f604fba8002096dd18044408000e308001a30a4e4100100822225000120800608208c9000b948054083d0c100006c80841cc35c002a08001a5120270806208011630011e4804608000b5201fc0801407d398000c080136d09d480801008001bb07d7608050080a7d70020c080220807a0f015fb48024080026502b884802008010f100c9048036080b0cf000d58803c0800313053d10803a080bc6f00240c8014080df85003f448006081406f00038880960802da900628c8072083a37f00006880820857d5100009c80e6151178072c08004a900b4b0807c0802b6f00103880920ba47c0010070d1c001a0806217020e40800a0803be30029048014080090504450c80160800b47012be8802a0872c970000fc803608f8627000048804a,
  0xc6ab34021c1dd08c0286080748900cb7080960800ffd06afa480120843a1d0002a08180080033b08003d1004b6101f20800115427a3480200f946c0024d38fbc0016080089f02023880f2080048b1097148010096d8c001e02533800200800fad03ba88800c1f5a700042080623b00095c80d8080775d00903480d052df04002401eb4c0002080ffa9002f30807c08af7a700001880068181fc000e08f414500001080e20802629015c0c800208030710020d88012035ad40022082d9050006c0808c093448061e0801675263b6c81e0360ed400160800dc9010200801a39c764001008000df026a9c802c08055a902c62c801e084a3570000888010080239506b9888018080018d0f175880147edfa0003405f7a800a402ce100024020cd8000a42c87c0008080020b080031d00e6a500040800ce380d03c801417cf74005808000d3468534803c0814b7b0004ec8026080aa710005e0803c,
  0x76f48026a0800ac101df8c805e0ce448002a08fb2c00360800617149c28801e100009523bb2480e0080064100d75c80e4a5c454007603145800ce0bccfc01720800a9901279881207211e800c00a5228006e8592ac00b808003550063b48024779fc4001412d72c005e1e9ae0003259647c001802fadc002a0800ce51d51d8802e025314009e053ea0006608053ef00166c8118054ccc000c08001eb114444829608000b30189a080040801517004b1880500802e3f0ae41880660627dc003c09150bd00001483d8c009c4003c080260f0060ac8010080d015000f3c80d22c50380012080043f4e9e1c80060822bbf000138801208007133945e480140800c1101f2bc802e0805a9d00beb080ec0823f350010d88004080074b0800949001e914104124618002a0426bc003c170da400184fe9ac002e0802275010ef080965fc5bc0068,
  0x8052430075e8827c0800c5f00661084060804f0900fef480360805873001b4880020bf824000408104ad000504801408011f50013ac80420800a61016940800abec8b4006c03c4a4004806462c00ae01aa4800060800161b3d2c4800208002f504f6b88030080079f00345880780dd8d8000ccb73d00076080c34900533480140237bc0046a245900084080164f00d1b88020422008010208592c90000f4801e08040f70189f880ee4f1a3c01f4582d34010c097b84013a09fbba50000088334043c50012e080575f0004ac800a2bb9600054072ac8000e478e9400160800595019710802408017770019c880960800c91011f1c806c0399e4003208005298502808046080497300464480320800c9d39a070803c080560f00044881180818a3100109880021b731c005e080134900fb58800ed97054004c0e24c400147d4d24002e1df5b0008c,
  0x85ca43000048803ccf018006f0086ff47000120805a55a0c400142ef394002e08000710851888002265eac006c08017f308465c80765728e00006dc329c000e04b0f8001635fcdc005a080fbb700025880c813a1c8001c0802897003db0800202ef54000c35c4140006080263b00ca48805408176a70001008024081e5b1000ea880960800b7b05038c80060675800058090e7d3000030801a080a6f7000b9c81180815ba10004bc815008002510b6d848056036ce001f80810f070000d0825808003d700da80808a928004026a080008b04daf88022549f3c00141db8f4006a08c0fe50000788066d2a50c000608014450010808054080036d010668801a547b3400365e4a58003c5f4640006c08037750024b88012080026536aa1480ca0804d9b009510803c080598000c08008519e15a0801208207670000b4800c09c231f00000c80d2080035b16584080ec,
  0x81156f000904801c506d24002601cdf8006a0869f6d000084802415435c0026080028d398bf0807e18140c0076150168000c08007cd0d8f30800e01aabc0046075c78002c0820bbd000f1080702f84d0009008016af00a470803e0801445000dfc80c00c89140006080582d004e28804c08002570103508114241f0800a4080a5a700020084ae08df93900002480141727d4007e082c143000980800a08004255f16cc80720c775802f0082a22d000388807806311800467e981c0026589e20001c080002f0b7f48800cb89e90001a040c94005a0813f19000c88805201b9540062080007f0b45c0800c0800ad900cf08804e8db824001680f160000c52255800123d33bc0036086b5150001f880c6080017b02904c801a5674e800343c82500002080467f01b9ac806408000530800115044f7d40a8121e0c003c08094450004748102,
  0x80179b000cb0801203f7f400240bba84d0000048072080006708000ad0ed821006408006ad2dabd880240801b9101e8d080180800c11462a208026023294006663fd88021a081bee70000b4819e0858b41000048813e1b603c00020807e9d00fb08801008019ed009fd880088da198002e0811b630000e48006d4bd4000d427afb8003a02bfd4001806d9440006080041b1034e88032d39bf4027034c21c00360809a4f0013b880cc19c0a000c008009ad00f020800a0800e1d003ccc80720802eb704cf98800c5fefb0001e128f7c003e0800481007528806c08c50002ee08be14700008c81ec080219500111480b20800c950129a880305d11e8002a080058100fec48018080ecdd0010bc8042046c80006c080091d0056888066080147500acbc80cc0813a2d001c2c803804f90c00cab0d3c0000603381c000c083042d0004ec80840a1a6c005a08d90250000608032,
  0x80026b080094d0065f5000c08011c3117d8c80c8b1e494004c08006f700ac8c800c01a4b4003e08062e90182b0800a085104300009c802643e1300058080094f01b9c0805c083ce59000118816013fd28008c09c7567000010818608005ab24306483b4061ef4014a111e08004e026ccc000c10f784000a08000a308001cd0180610008080457701c5b08004083250300004880800807e050041788058968808005c08065f3003ca08034113808002a08001df080038b0079bd00064d5b48006c0c2f4000382a559000420d3fcc0136080085d0ed1208066323cc40026037078008e1182cc0012080116300331880540800fe90d152081ca0800f6b006eec811418b204001008069f7004494803c08762dd000024802c08004096de02c836a088e23b00012080d8080035f26f1308056060bcc00360b52f4900000880520809c9d00936c80027568f000940a075800144abfa00018,
  0x81aa11001f8c800e08004b100892080c622a6b4003002d64c004002d984003c103c14007812836402b808cdcc0356490c700030080024b1a54f0805a16696c001e080139f00d8e0801c0810f37003af8802a0801a510014dc801805c5d4006008006bb04c64480c60801ddb0548b8800c080006108000659132010050080018d08004cd00c26100400811255000120816408d60800180801c13022ce8803c081dcc3000430800608036370354bc8036092a1c500003880d2080018501181c80ee08015d701462880380806d4f0068c8817e08004bd48f24c80c083ed9403360209a00014020f7800040de510007408010f30852b880d808013f302edd880a808003050112b88004026a00002614d994002808013bb17037c8012080610f001d40803808096a900239082400800d2d1290d080400800d0f0067b0801870abe00056080191500ded4805a028c40005a08018f500847c806c0861fe500005c8148,
  0x80184303b1c0801e042d5c023a080295d00831081f4084b283000098805a03fa7c000c0207ec004001c6a400180800013523644803e1558100040081552900015081520fbec4004608066cd000d8080022b3f4c001e24d6400022080034701220480540a1424009e0adcc800b408085b700023080b8799bc00158d46e7000ba08e37c700001c80d6da667000844e9198001203d764007453c804004e4490c001c008000e301eb40818e6a7fec000a080ece9005d308020080769f000410804e75c33400a60926409000018804e08000e91aa03c80260800151108b00803014902000c409358800900800ef90b5668803e26ae6c00540e2bec004208000df33be908028080001f0ff00080ae0801de100879c81220801391003760807208001f3009a5481da080993b006f988012080e9ef00382c8078070f94000a0802d3b0063608012,
  0x8f65c00361c03e800520948cc00182301b400183fa3d4006e090a280060067e98001c0800d012c91c080320f068c00a20803aeb04f95880c608077ef00cbbc80a608002b302e44080fe7affec006008c0e2f00001c832a08006f701ff108016080152504473c802023bdb40012970ea0009a08000650800095ac3d1d0006081387f0001e0800852f9f0007c0801f7b01ae38844c63274000e40805ddd0003e880340804555000c90801402ec280028847ff800060938f4002024d54c000a816258004a46994c00042f79e4001e2ad020002a0b4564014005c56c02bc0800df30564b480ae080032b1575a8801a1a8e34001c08024bb01f314801e6c6f30003c0802ec1001ea8803208000f12b7a1c802a080062f6c3220803c409a4800361f490c00182685dc002880847c0006672db00018,
  0x77ba10001803ff60001a0b8bbc00120801c33011d0880a8177a2800760a623df00000c805c08056230162ec803a087e089000120801808000b5015510801e03108c000c0800b5705460c80080384740006c91340002a02e14400720809d61003c98801808377d10000f88016080008b04b3848062025118006008079ff0027f884501eea98002220a9e4002408020a10073d480604fc134001208003cb073db8810a080438b00aa44800a080019108001b70554d100ba0801a7b008eec80440f7fcc00480ac0c4004608021e901612880ea10b30c00680800185196d5c803002bc3c00042cfe2c00140bf90c002e0800e9b001ba88018513c780044081d4cb001c1081321c508c0130082991b0008c4804808622bb000054801a0800b936b2f88802808007b50048a88012080489703ddf482f0080663b00058c82020800bf537b3908164080c2d500755880288d8628004a,
  0x4e587c0018080033d02e6cc80be08020c509af08801808005a7013e1880060807e6b0001ec800e080763d00e1408060044e00002e0800ef901c9bc80142a0a94000403909c00260801bc513bfe88028146a48002a0805f7b00d3148164080079f08654c83780806737000484825e320b700012082d62f0003ec803a0862b5500016880a2080db7300045c804208021350c2af0805cacfbe8001c08000ad0216c0800603b814001e081ea63000408805408002c507239080a216065c0002125858001c080011b08002a50b68510018a1322000800807bd3007660802a08025f700901c8010080033d006414801808005f3386a24805a0800eed4f7e98809e08132e900122c802808013df00c5c4803278bd58002408001990934108034ab84480078081f499000ca8805a3ac08c053cb3d29c029808012b9026e5c801e02676000a85ff25000120abaa40032080015b3b22e88040080083f1a2c08803c,
  0x80153729a25481aeaeae18001e09468cf00002480240800a7fc273fc806208000fb077a4080100800347080055100fea100740806b410002788024080033d00749080be1fe6540008080bd4f00158c8028080955d000894801e0806317004a2880361d6c6400020882a6f000038801c0803d1b0011108012684264023a080010105bab880140800083027fb08036133ebc000a162f30003c234f1800500800a570a7fc8805a086abc004041b01400a428903400c4083e17900057c80063c01c8004253ab4c008a022cb0000209d364057008000a70ecec4806a0906f37000048809202447c007208064210003b0804c08046cf0004f880320800abd0de16480be08035b70050b8803c0800101021000801e085dc8f00006c8012618de000068c61540056125f18002423f5a0001c08030a90896b8800e04573c0060080fccd003ae4806608117050008c081620804285000764809c,
  0x80089f003af48018129e8c0004080268300636c800c081333d00081c802c8bf75c000a01d7c0001ea7910c003e0b24a8002208562c00120253e0001413f4d800428401dc0042080009d13e1d0801e1d134c003a080457d0006c0807a02d364018608001393df340824008004cf0141408004237e28003211198c004e080080f6d5b1882d002b7a8034e0800cb30023848016080238f0997508048080062f002640808c08013690209788010080006b08000c70abd09001e0800d010577bc8018880d1c003c0c2004001e0801e01001a888008024388000404a5500024022f380014080023304baa0800a639f0c002a08717a300013880600a5a080042083749f000354801408007ed0a770480fa115ab8014608af01300008c808a0807a69000328800428a3100078080006b0489008024084df8002a01c1c400320802335000a00804e,
  0x672bc00960950980034059100001e0800c110a6194800c08002930459e4806608015b52f5ce0802c02562800540800a3d00b7e08082080654b00699c800844375c001e089c43d0000508034080158301f2a8804808031b10097988006080037306e7e48020280bc400e80877135000024850403d41c01800801e7117cf7c8008080474d0026d4800c0801229006e2c801e0800b3f002450800a05547c009e080006d080008902a1c100180809e870021108010080112d004bf0801e0800cfb01ea8c801408006b900634c8058021894000e204140001c023c58003e08001850800239019bc5000c191e7c00120808281000610805a0803635006cbc804c619c74005c1ab864008e01eab0036c03d0c8003208052a5015bec80480e8b5c00720adc80001808004434640508060080366b008590805408131630001d880281c16e80342082902300006c80d20c93f00060027690001a,
  0x803f5900267880a20803d19006eb4801c44673c005008072c700086c8006080178d001280800a0fa4640086094858b0000208070021480007808000c504ab50812608033a3012a1480bc0801c8b010ae480100800239377bec800605b560006808376c30000b0800a0805bf30036e4800e8744e0001c073fc8006808018550030b881ea0c3c0c05d03467040056091648005e0801f0d0119dc80020835fa5000088803c0815b570002c080782955d00082080f6eb001494801e080b629000330800e0a6eec002e0800049172f08805008258650005a880061340d4001608004e125b9c080da0816f610002bc801e02f17000120801543000cac80168a04800020080dd89000a408046add51c0002055150000a04080c0024080006d08001a306c2650078067854005a028d7003980801e6d003e80808408005fb007ee881d40800abd03fc50829e08062d500d854803208008cb0842b0804e,
  0xa67d6c0002080004955ff0080180800425076130800608002a500620c8046700b480096086624d00003c800e9f88d0001e08008cb0045048042022c90001c0800d130261788024dad75000261569c4003c080037300dd5c806a2d6dc80162080007108000c10ba4d500b0096f22500002c81260801475024fe88034080042d0057c0815008002bd072ba0809e0803775000784815402c07c02d6080bdef004b90810a0f4ccc001c0801aa70070ec803e080b345003a4880340801c8d0012608026097d9ef000014802a08012bf0980c08006045e9c002e14b99800061b876c003e0800da304c91080240800b1501fda88004080524302dc008026082308100053c80365660480196085c94700003c801e081c0c30005a0821c0800463005b68804e0842da3000444807492676401140800dd3013ed484180807e9d00093c80060fd740001e2d432c00ae2305f800e008a0571000088803c080089f0105d08024,
  0x88add4003608015370013a8808e03f4ec026c0d8514001c0ae3540014424ef40046080017f02266880bc08035e702e72080b48766080004021f90001a08001bb17e724802a0833dd5000598800c08a9b00022097a841000024800e080fd510042b08052b2740c00720800e7d00b8f88180080821f0159a882360804ee9023684804808336050004c48082080be25007c3881e208045ad00041c8010635b2c006803feb400a0080010d04c2cc8212080251900c550803c080079f019448800608a1cc007e080123702eff0801808003cb1243608040080002f0542a0801a08011ab0018f4809001ae4c001608502a5000060800608032a700a104801e08004cf0b4e8883600f0b880014d23310011899fa800086333134006444c904005c1eaa8c0030063d3c0078086ffc0066ab1b9800dc0834adb0001e082ee692d3c010408114df000b2c801c,
  0x8110b10023b881da024c5400f20875e3900016080104932c000b40866127000078810808002dd00bd7880a435240000240804d950014f8804208000610b3204808208160a90000f080080800a6325d020801e04e4640018218bac001c048594003218657800760a3f8c000202feb800468f6b8c005a02848800200852f80102080346300114481ce34215802d608707e90000c48010040a6400367c06b0000e080c5090001348028080be930003b4801e1b51a8002a0762540114135984026442cb0400080800bcf0061e480460801a350416b88002b1850400100276cc0050082acdf0001dc80d608137530012788236624adc00d60800d3d0fef40803e0e002c000623aa78001c08003353cf90080d408012790f9088800a081649b001af4804a08001f3024f1080641893a8001a08000530800175258b55002a0868d970000e0807e,
  0x80718300045c801e355c38001a0800d5500d55c808a50adf0001e097036500002c80460822a870001c8802abc145c001808257d500006c801208033ad0110408080769940003a02c094003e08021f5008a70807808001673a9760803c080397900525881d4034b40001608447130000b4805a23cb20004e080016700af2c82fa080009501a6d0841a0801a17195ec4800c080006b0254dc8002080110b004f00809606dcc400780801d750065bc80040272c4001e0802abb0580e0800608007ed01a8d480ce1780b8001e021b24005e080006b08000ad0918010012081ec9b0001ec80080972211000014806608055c9003100803caeca4800600800af3002ab88010114d6800da080009702f414801e0802e9d003058801c0dbd8000e008001cd015c40801808087cb005cb0804608019990027cc803c7a2be4001a218a880190122e68023401da90005692f69c007208001d300e5408064,
  0x4cd7c048802d814012a08010e700d458802c08022e10500c080060810d35001f04805e058c08000e16ff64000c04de0400360800241025348808828291802be1046dc002a08008590169988026080020b080035b008e350012038ab8000a0803a13005ab480180c9b640050080ba7f001f34807e0829da30006688004080285b0a13a080244f3ff8001e0f6c84000e08004eb02438080360810b950001dc801e080006b08002330a58f900720817233000bd48016080092f0041b880740864d8f0000a0801244d6dc000a1f1808002008aa4890000c8802202310c003608209800ce08015490051c4807e08004070143208054080094906293885740802d490456f081165dc8cc0132080121d010d0080542424680004081969700027080128cd534006e0f59b0000c1f8398002409dcf0000a1a81ac000e4f66c0006a080a5cb00429c800c08020fb12ea6c8090,
  0x8002e311a3c080c653acfc0260080598900088480943bba4c001408052c9001d3c8034953f1c00549f1fa400540327cc0122066428001608008f900aa64802608221e90000b080100800709003270802608dcc4002a080013309f710801c08001a3199c9880bca738c00022080fb750013d4805608000290bb2b080120c8a4c01c6080018d026be0826c0809b630003b8801e056684006002e65400341f809c00680801885190e1c80280800acf453e4c809c080089b4149fc8152033c3801f608000352e02848096100000b080005347af910020083401b0002b0800a06450c00320811bfd002168808403a510000408004c70031f88002080df3700017c804e08009c7003e38802a11d604004e01df980130535f68027202f504009a215400007401f16800166b4dec001e1ba53000480801d350070e080025bebe40060084547b0002bc8070,
  0x80ce15001e7c801e0803cb5003f3880184897b8001806ab68003c0800b2d5484a080240881d8000608052430007848010080283d002d3c80020b7bc8003c080033713c370802a08063eb00e14c80104a0b1400e408141f50038ac802a08002cf0100e0800851d91000060806d610002d480180b95340016080201d0c2358802c5e00f000f6080059366416c8298100003b730fec8266080153d00176880481276b8003c08031b10821e080180801a35000e90802e08009d9002db4803e084025500008880642c8ef00188080b6470028408198080015101a41080f64702f400640806dc000c0807dbd0003fc800e0ed338000a028cd4000808000e908001cd092025003a0312900036082a631000c248060080010f047cac803001a48400a40804f6700cd8480460e44b000560fee4c020a080051106a8b0820abfe2a40010098ce750000248006080220301c650806207ae340016,
  0x8ffdc7000018806008002830362b880088924d8002e05c76c00440a4234002e080d265000288802a090d78500003c808c2b47c4006c088d21d00001c80b4043204001e08003d10316908048040d80000a080f7b100074480140a0fdc000a46acd000620806d3f00bbcc807c0800955016c44815e082616700051881fc1485c0001e080015108001cf0c8e7500bc8704e401d24e0cd801ca05a73c014a084626d00004080a682dcf4001a0803217001340809ad30584005a0803541008aa8802a08221ef000294802a0ea030003808015c10c86c080840803b03000d48802a080222114c20480a60802ff5001db8802020dc0800128249140028d2c9b40036d2da88007a080151734f5ac806a08007eb0e9d90837e08008e1120a4482f408002ef004e0c800808003fb10918c8138301e5c0070080001f080007f23499d01140804115000bdc803c02486400ae08080e1000d50803e,
  0x8018f5103c008028080143b001830801a08013eb294a1c801008006072306dc804e02cac00002a5ec14018a08000b30b2218803c08032f90191108014064238000604390c000a1fb768006e2f3134002e080110b06a3b0802097c3d00016081aec90007d480127219e0008a2a1c8c007a86f97803e8080033d020bc8807ecc1fec00d405224c03240808a8500064c8012093268003a24b1fc013807764c003c08001670162cc8006080125f000d50801e4123bc00360803c85014dd88002080116304b134800608002810800529015f69000405e6b000380801d990015e0805a01bc74004e4c25b0000a1746cc000208006c501dc188048180000d166378800a04634400421cae5000fc081297f000168806c035dc001469d546c02b60800251026ec881fa21bf14018a029dc0000c087f56d00007880480ecf580048,
  0x803ec9001c20808a0800e3b003b64806e08051e30025108078080015b103400802a68897c00520445680030080151f2161c88012080103f016d34800c389154003008011a515b91c80180800139557664805079a9e400d880982400180800bfb60e39c801210000295d3518800a08010251e0e4c817a17c4900072089dfa900005480382fbc2400100c879c004214fd480062084af590000a4804c081b38900054c8026080003d0a0f90819c080db67005fb882ba0764d40034543b64000e08002ef0800371022d61000c08002a1047e2880160800c2f00354c805a0a17d8001e0fcd7400f008125a100033c80c6034bc0008a0800dbd012c9c823c080d4a5000604820208373870000908014082892d0005a8804e2683cc001e8ce8b00028a27020004208000c70996e480320810c800540811abb0005b08030bdd49000287f45e00030080026504314080e608049e1001d5483ba,
  0x80191502451c8164072ed400220802db304ad90801a08001f708003b90088cd005408004d500a114807e038248004007ed08000808021f1045cf8803a08121d9001be48026071648001e0218d400280d1f7c005608024410062f080a008006fd002250807e08008f50905c4814a0800d852f3a00833e080972b00aeec82c808017410012b4801a0800161050fc080ae7e0a34001e0801723003b68800c0494b001300800377008f1080d80600000014b96b4800281246f800c8064568002e0fea2400020314c8002e0800e35001a4c806831ec4c000c04708400100801393004fec803608044f90259c88014bdc760006a034cec002008018fd02438c80d009ebec003208009d9002468805e081771100009c80300845a07000114808c02f21c00ee0801a870057a880540801ad7001a70807831e1200026080078b008114804208061ff000d10847a34b754011e,
  0x8004c700960080501644a0001e0803a630330f481360825bcb00016880da03b74c03e22379c0009e080a9a30037b4806608002230218c8800c080146f0125e08022080425b04d034807e0800949066ae0805a0810dcb0009cc803208000a70f53a88058081be2d000dc88066080a58b00b1fc805608006a1c5d32080120800ac10e4724802e081c14d0017a0805a04980c0006080e46d0001e0800c0707b800020885355000044808a0800cfb03ce3080580fca80005003b1a000160800463004a9480c008003130c9fb480742399d4000c01f9e4006a0800293c9246081a003ea2004ec080187d0046588030074d28001208017631550a4800a080026b0af5f0803008019c7008670801e0858dff0000cc8020080033b0448f48048082f6d7000644802809ed6c005a09d74000a20800577058bb480720802fd10004c880360801549049fa48012080002b085818803c080854b01473080500800fbb001810808208001c11c8e648018,
  0xb97a80012290cdc002c0ba18e1000004800a0812d510010c880240801ec10b4e4080840bbff800120802d610007748066080295d001c98800e08016d90d6a6c8012080144d003f28801208008f93d868c80342f706c00bc01e0640106ad593800a208002cf0a0bb480d2a4d2d00006a4a114002c0800d81013cdc8018274d5c002aacbfe807d418c1000024080098f0e64388018035198001034d1180044080913300f1a080040803e1100067880121d4534000e2b1168005808041ef029cb880060800a7b00587480208f096c00f0290824003a08635630000a88038080232f000ea880100811791000258800c36a9e000840609180006080548f007fbc803c01d22c007a08001eb02326080120c41e40046080eb61000a50803608005091e60e4803808000c5080016705f1f50096d93b68001258f93c004604beb800e008019cf0c9f9881fc,
  0x3a68800ac080029312e9d0804803d920002c02f168007808018eb016f8880a208067bd00b914800c1cf33c0016080025f0a46108014083c869000178805a088d3950000ec8004193dc4001a11346800f0080006d07ffb8827c08006a37c696081ae09b60403de08289d5000078800c066bd0000808003979a3120800a08002e300d05c800c08113170003cc80020814515001f10809628d95c0094bec8840002403318001c080089f09f5a080b072d6400010169e60002c1cb898000608099c7005054801e08510dd00008080d0080013708002ab0139e10038080028d01a650802a0804d510011e480040de5dc00fe080dd23001ad88036543704004c08011e7071d3c810408021490017148168085a8b90002a48462080401b0033b8816c03ea60009e0803e1d00181480108b3d4c002a2c439000c62800bc0020080010f017764800a6ffdb0002a080896300aa1c8012,
  0x461a8001c08002410531c080980801247101fb080360800fb506fe2480480938b9900001480cc4d8504037608001bb4d2290802a050f1c0066cf2910001808000e901b3c080023c0d0c002a4b8eb8002a0801a2d000f4c80580800ce3009f54804208008230046208002080116f1dd094800c0800b570021c4801208002930cac6080780808cad00023080ae1132fc00ea083b31100040082d40b4af80116080132d1e7f6c80a808ab5c0004080028300969c804808029a7025104804a01abf0000408019ed025de88030052b4800c808008f5424a788058b5039800020a733c0048082257700032c815aa6104001aa0949b45000024813208053410009d8800208981a900004c800c17d88c00460800199024960801a0801a4d01a554800c080085302987c80120631f00072080043f021c4c800408008dd6716348480080309500056480260b0f3800d6080335b060b34805a0219d80008,
  0x9384fc0072080177b02964080121c5b4c001208005d50f2b0880060801e6d000bdc8006080006d035ca080f20801af3001904806c97f964000408083cb0052ec80600803ba50004ec80029c2678001e080154114c63c800a0801d69002fe88030080045500697880180802bbd04a6b880360bb80c000608001b101d2808060080003d0648c0804808002571195b0807a04d1bc0082267378000628986c00de65679000020ed4fc002e0801afb01fb3080120be47c043a09099ed0000288102237014002e089a23d000018806e080024b4056ec806a042f18003c0800449015db08108080116312a6e082160814add000bac802008007097a35dc802808002b301d0c4800e0802333000b38801807e5780054080042d059630806c080017f012ea8801607ef9c000808000c12d6a7c8016c2b47000b40801ef700d5d880bc0809991001630801e03b61400644ab4c4001e080b1d3001ef0802c,
  0x21af28005a0801f850f6f94809a08136bd001080805a56b76404fa08518f5000058801c1762e0001e6c4134004408011d100100c80cc0801d35021fa4803a0bc070001808000e9add7e0809e03d0340046080066502f2c8800c0822df90000c08258085170004e08000350d9b24800808006c50063c4800c08002a107bd6c80240803e0500464c805e0bdbb8003e6f76b400d808036af005a8c80fc1496cc003a0803b39034350803c0801fbb008c28802a0441cc000608000bf02f17880480800925298e48801401afe000340833a73000048801a082e783000194806a50d21000142df238002408007e101aa4080302649a0011408001b70130b88522065efc0046080568f0126188036086c75d00015c809c27336c00fc02a3b4009e04c850002808006a1216840801e081e4a3000084804a080d21100017080342a42780044080064713630080120801bc5061d14801c,
  0xb1d590001a080138b000f6480160466b000481271a0003808040f7014d708438080046340f100816804c9f0006408052eb0329888066080af75009b4c803c0800f072008ec80080802e3900071c801c0801183076e24800608002330d93b0801408003fb5d6ba880222b3d040048080f7d30007bc805c08040610025f4803a0715980002262a84001641236800ba080006d08002690a887d000c0804bbb018f5480140801f6700574c802808099e5000414800c0ab6b40080094760100002c80520800fd90761e8804a08037010017cc837201c8400078920ef00076080059900b91c8018614b5c00500802a250d96f48120097acc002202f070005a082cb4f0000e480240800503003c3c8030021fcc001e731b3800540800337032e50813e08000a7036f9c80620801931001070802e08009a30118d4800877bf4c002a080018d0b64d08010023cd0001e088739100003c806c5e1b44001a,
  0x96f997000024801212480000962b389c01940aba1c023a023458003602206c000c08016250010cc801602c0b80024082d0590009c080f008001f706e220801408002f900c29880525d4bfc001806f654000608001390c84d880c608003d7003a14800c0802a4f0048e4801208004d5c1119080240800acf006138800606318c0032080013d08001a5020919007008004b100622880061f346401b006f414000c030114001e080028708005030126a90014081667b0001f0802e01f53c00020801393231e50803008000d3019850808430ea08001c080011904f11084be081f18d0000a48006135508000c0802c7700f230807208091f30002cc813c0800d8b16f92c8012ce8530003805a080001208063b300028480280800d3d123da4800c11ca5400e608002f513b99882ca323eb40072082e691000130802808000e5080016f01fce1000807cab0001603a164000c65712c001e,
  0x800167017070808c100002b565fb8802a029b7c000c051524002208003e51da9188054080158f002040801e0800737095874802003a5dc00b408018d700a81c80060846909000050800c08052c3000628800a08001a30fa0d480121b378000fc49dda8001e07d37c010e0800425234ff08014081e36d0001588010080259f0269e8803608ed1c70000248042080010d0269288056ca19fc00420238e800ae080013d206d4c8288080029301d3fc8070cbd54c01b20af1a8019e1727cc00c0036ddc002e080009d141900811c08447010001488132346ffc003a01fb9000b408002cf207918801e08009076209c4801e08758890000308018a4ad2000660806dcf00770480389709640030083a15700004480ac0801ff3082e9c8036080c437005e808036080d6d9000804803e08001150376b88084080c07f00241080480801849002600804c0801693232c3880324486e400400800aed0020f48030,
  0x8b533100001880aa33f77c0064081c2400b00800373005e9c800a066648002a06c594003e08001eb080062300ad69004e047bb4001c0878ee900003c802c0a1bcc003a080b8f900130880aa176aa404540801ec1002634804401e0a4002e0800dd5002e3880240800269009060806c0800be900b3e880680a6df970000088052081a371001a94805a082c7b9000120826c274348001e087ea5500002c802e5644b0000804b56000be04e03c011008001cd0377448012065020004608022250a1364806608003fb01f9c88008326918000c0804423002260807202b93c00041c15bc000e080139f000cb8802408e029d00001080480801a3f11030080220802d65009c24802414760c00729954f0023408000ad01aad8849208004fd00390c81a608005d1060dd8800cbd9320002a08040910076f480224bc4380068080247d0007e880580f1608006e080201d000b2c80be,
  0x802fdb01a2c8802454d980001432a30800180802fab03ec0880a6401cdc00c83428d4007c3a383c00380bc8e09000004800408e03ab00006c80ce0813e97002a4080241a62d80028080064101f158804e049194000c1c21a4000208020270397f0803aa170fc000e0802795006820801001dc40004a2536b4006c080546b0013f4820a080015d035140837e03908c00220664800012080009508001b120cb15003c0813811001824800c41a35400560801b05000c2080de021ee4014a4984f000be18e3f4007a0341e0005860b0d00048539fa000b40804e95021078800c0803ebd0064e080422d6edc0020850acc00940801c8d002ea480c6080b2010065588060208d5800320807e050016b4804002610c002408176e300060c80c81d23dc009a0802e2d001968803c842700000249f3040028081ddd300120c8072,
  0x12d2540026087188003c1a8990003a01cc14002a08e4ce300001880840808759004c80809c080010d0b7d688008080982f004168800c08006b902f8a0802844697001ec2626c802040bfd90005c08002a10293d8803408032cb007a10803808001910a7f20802a0801e2f00215c810608000c7534900802616943c0012080149f007cf0800a8dbcdc0084024c840134080062309bf2480ae44e8d001e6081579700016c807293b300000c0807bfd001ca880540800779003640800608006790161e4800a7be6a000120800ab53093fc802408000b503d4c4802a114720001214da2c007e01b84000bc0802acd000c2885f830c8e80048082cc800424f71240018898b3c001a4bca6000060800257021fbc804c0800dff1264d480120c2ec800841d1c30003c070a58002c165ec00030055520002e7055dc001e,
  0x801181031314818c1d4da40044080083f03b71c8018080008b03aba4801e080c3ad00a1b0804e080038b314d2c801eacbcc800786b32a800220800e1d009e048044084b7404683edb5400460800101023640802a080267b023f04801a069068007008b8a8002015b0c8000a08125b900033c80ba054390009204a42c00100800283006dec806e08000ad08001990228d1003c08005990ccf38804e080247905d464814a2a3d58000a08020ed0afc5c80d2080191b000e70803c08000c508000d308b1890006063ffc00724188780066080235300387c802c08162b300250480060fcf08003a04c4ac0032ae2de002d408f8e91000018809e0803cf103a4bc82a608181d50024b080480800c5f1135a080900808c8f00614080f02e77e0002ed02e4c0014a12994004608000a708000d301e2d10018080085d66a920804e08056230230048066087a67700004880240800be105a2d0801e08008ef0022ec8090,
  0x3683c005e080079d004b908188080018d08002e30331010114a081d80162081003f001f0c815a08002a108005d1010fe1008c08024d7001658802a038b3c014a08cc4e100002080780f02900064080052702e90880120800b1b00902480180523ec009c2a284400180f61d4001230c8880008200788002a4b57dc00be04a7d800de080008b20057480a4080612d023d74803c03e0ec007c080170f1240a4801e080009d080035f03e11901d6031dcc00c4080079f00eeec800c58668c00a203c888002630ed1400220b9178000e2594cc012431ee9402be198ee8014a080035901b414803808002a5185264802a023d20003635f74c001c080d8cd00258c803c0b8c740012080004908000c705b8610086019f4c003c0808f8300074c806c08046df00151c801008006ad999924808c6329fc000c02c0ec001894e554005e01a08801e6,
  0x6eb19c039c0593cc00420812f770016c080220802acd06bf6480140801ec100073480ca050dc0003008492970000608002025f6c0016137850001a080094d1204548022409cf8005c0804291047480804e0800a6301b424805208006ad1673408024ac8d9800b408028670cc3308020a4ed30006a08045530090b4802008006f1032e24801805c6a4009a08003b9020088801808000c11efaf8802403cf6000c0080036d035520820608001f3d5255481ec0319ac029e6c96c0000c140aa80014cf3880002808096e50001b08048081e5b700012080cca2d9c8000202c204006608001670e20d8801c080c6cb003c0080480800b2d0044d0805a0800449007c448024080158f003564800c083f03d00003c800e3751c0004208017b302cf24805808013ff034974808c22f78400160856555000258800c0800277040e9080560e8b1c0054321e4400660801733009d908162,
  0x80158f0066d0801c080011513fcc88048065b08008a14abac002a1800005080004fbca181001808012af310110800e0801da7003dc480060800d55679da881b40800167010a40809605a21c001e08007eb017688801e0800f470137f4804808a49230000cc803e05605001f8080014b08001750a676104aa58d2c4001608337d5000060805a080016708001b114d15d0096080247900e040809c08006532b27f8800c080398b000ab0805a49868400140803ebd00c7dc801c056bbc000e08005cf00df40804202a4cc000c7e4c4c004cce66dc000607dd00007408005275230288028174eb8002a0800047046ee4c00609d3b0f00001880680809e270009f8802a300f1c000a080033d1007d0805608000b302d8fc805a08001cf080041b015c71001c03d5a80036170bbc000c390b4c0108234f840054080541901e9e4803e093e4ff000020800a081832500035480ba080057733c5e88050120cc8054a0714240014,
  0x10000131c78c080c608010af10693c8108080a207000bec81ae655998019a94dfd404e417b44c0014080138b00ca5480220830229000060800c080177b0c4158804e04887c00020800dff02433880160800355045d5c8020080481301c814800408002e70d3c8c80c808006cd5d6c14804822ae34000a080003b164400c02c0801efd000f08800a080016108006a100e4b50018080193101cf8c816402284c003a02e038009822cbc800ba02bf0c00162a2d4800209d653800220803401000eac80c0022d9400c8084be2d0000dc808e2c770800e6080130700447486820800aed0513788048080300d00976880a4080031d2c2000801221d6c40030aad6c400220801e0b0bcfb88030080085d0174788030080daf5001428805c08b376b0000408076066b34002c0805f5701ac2c806c02afdc007e13fa980052024b1c001208003a1014e208048080335b002fd0803e080038f0800653004bd50012,
  0x80f49900011c83bec67230002cd71c88001e080081510cec480ee0802f29016d4083682727b000042e1e98000e08075d1000d0480600830bf500004c804c082b7b70000e4807e02c9e8005c08030b90149c0801c835ba8000c358e9000a208026b300438c809c08024170ac1348050080062b6849bc808a0800d85001340827c058348005802464800060561fc005077ac5c00f60800d1f02e10080180802a13003730801808003f51713e0806a080089f068a3c803e13e110005808000ad28bde0805c080026508004e100b109004008001b1080022d01339905540803b210130c0800a080dc510031a4802a080bafd001f68801808845800080a905a300000880820830af9000054806008003d10112d48020080411500d5ac805208004d500d0b0800c080096b007218801a09a1b4005a080051b2aedb080481bf160001e082002700109480600800cb3557d5c8036083743f000068801c9ecdc000b410000171c28e8808c,
  0x8263ff00093c82c008000e304a65c82dc0802aeb00931c81bc088d7d50000ec8076080510b014658806e080066500a2dc80100813d9b00035480c0065bbc0054080233300087c80720436e000020813a57002a94802a079718001e0823a650000ec800c08000e5080029502f30d007c0544ec000608011470638708026088c40d00004c80346641c4001e080002508000ad3a48810018080c9af0001b08014478418004008001a30209e881fe0529bc020a1150c800060801597000b048062238fd800a60800eb9000f5483260800067245ef0801601e084002a0807087002f70803264c94c006a0800bc3011d78805008005bf0177c8801e1066ac003c07b3a4002809ea0c007208064c701e5708008019ae0001008003e52a654080142dab0800460346ec00aa70ff2800ca080006702970c804808002bd774a4480aa01b34000b2080013900db24802a493ae80056083d9750002148018,
  0x800175088440800c6f01f8003e044234004c0800a6100471c80ea44cc4002ae052c54011e080582b0006d8807e080004307146c8210025ac401bc08018fd2461ec8006031158002c038fb000160285fc00aa2269f0008a022d840016080045508006410082b100145a7528004e25d0a4000c08068170024d480540802fd1009ecc802401987c003608031b10011d8801608091bb0013ec80367d17e0009e08062d50072a48012150a40042c084dd61000038803408002c502ee0080d4521f0801ea02046c01aa046830000601a04c00680ec14c000a080025f00b1c08020a1680000641f3038000e08011f500d0f4804608005d1881790806202ddf4000c080c49100048480360e82980004080006708ff4080b608068bd001dcc800a080002b080017b0a65c100380800e350b79d080520802ea500c6e4801208001f300bce880320823a8f0000dc8130,
  0x8097370018d080226d0aac00246646ec001a04871000fc8ac4e8001606a9a40008088c17100002c80160800aed019a7082c0080074b0029f08106344a540062186bc000289dcd10002008000c5c2407080180800377450700841a2f893400a00478a400c608000b30800133051c01001a03348400480800a490b1a94800a081d42b0016f8800e0801b550018648058080035b3831848002085d6890000988018080065b019ec88034080503f039e40808c092202100002880280800a6fa1f568806608003b90206c4801e0d4d3000244edff8008c080042d008350800408006d302cbf8807e02076c06da08098f9001c5880a80816ab90005c8813e081e8350000c48066080127300e420803a08007c93b801480321c3fa8000c3a65100030081e5350000b0801008003591aca90800e08003f501328c8052034cb0002c0801115002668801c044e20007843c89000800800397019af08058,
  0x810573000b5880b62eff54000408b1f8900009c80da083d3d9000040800608212770010fc801602dac8005a155bbc00020800595cd69d0801e2a7b44000c1a7454003a08014d50dd1d8803802dad8002a080284900094c8096080962f0060b88058080102b024f4880180e42580002040f7c00400808af500051c8078080b4770009848020080112d08143480b29ea360006615e15400180676bc006e080023b0903e880100a57f80002080ba2500699480120831800054030cf8001c04de2000240a8dc800e0022238007603771c00a80f399c0194037f1c000c24927401320800683826888802a04051c01c008083350004ec828208002bd0097208080080010f0173e080580804879000f90814c0800be1005ac88036081fe49000074804c080033b26c6f480ae188538000e08025f70048dc80b80802b6d0152c480120698e8002c,
  0x850a47000194803a08001eb00a8308012024dec001e08001cd017250801e08002a103c5dc8012084330003e0800de500139c80ac08016cf18945c804e08002cf05be00800c0842ff7000108806608016d3170b14802c08003a126647481d808000b306741c800208267110000d0800a1838f400320dc558000a0216e400427c800000360806c5f01b23480300800c7303e5bc814c087de4300005c801e0356e0006c0dd3d8067e08042c50009a48034080c99700573c801e062fb800320cc0340004080010d012894802a08000290605b88008080217d0016288048360538001608a2893000024808c19a51c005208101ab003ea08018080124110d4f080feaf6ea4007e180000d7b44c8805e0800f1700273c8002080c2050025d880fa0a9f8c0014080364d004cb480100d1d6c006603e91000a20800049080038b08eca500d80800c2f003ad4802a0806f61000798851623abdc00e443c1ac0006,
  0x43943c012441a60c001a2b84d00054080591b012218802a90234400dc160a4c028a09f5c8001807440800821f284c007e64567800420263f4017069bd140106496128012608012cd04b72c804408005f301c7e480a8976a6c004808066d100d13c808a08001cf030b60809017eac000d008002a102dc6080140404f80028080101f026c58803208030e5000d64806a0800c8306c510802008000a30da9308012080183b007984803608001cd099aa0806a0801b310013bc80424d0d48006e0800283028684807c94a00400a2b9f370001402f1e80040822f48006808121d90001a8809008011f5005818801e081f07f000b7480f02bfd74002e01c26000a40804e9b000c6881f209856c01bc0842421000344800a027dc80060092ce8007208000a71174ec8030036b94004408001eb021a3482ee080849100050080ae,
  0x800407805a58801a22b80c009408021b50b76fc806608004cf04a790807808028bb0369c082dc02740800de08000e3080036d03ff250294080024b011e74814408008dd00a41c80480808e730042cc800208016e1001d78801c08078dd0053708078080042701cb60821008005d1006fc080023c9f740016535cb000203eda3000100935d0002c027c5800060800a7f003d54805462a1cc0036060e18000cd1e660001208fe3bf00005c806664d390001c080044301135880140800925319330802e08001df04b0e480061321f8003e08001a5ad19f480300800e9b368ef480e40804c93002bdc807021c7bc01c2100013d01bc60812214206c00be0baea003720802b6f07e17480500803ae1002074808a080004f27b6688018297c0800580800d0f5fffe8802a080059f02706c800e402718002e07160400140801d5d0c205c8096080022d028088804c3d9b900002081b0770001348030,
  0xaf0cc001205a32004e60ba48403f03d3e1c001208012b30e65f0800c08008cb069ad8802e08014e3008ea4802a1a10a800548ea160001a35b09c0018073fac00421ba2380028080100300cdc8800c080051503a1d0801a080010d7e2a8c802e08004e1870fc0808c609e08004e3605d400160800ce300a6208038a0a5f000041d3298002493c06000300800e7d020f40805008010850014e0802a02365400040800e57085824801208038cf001ce08060451da0005a080919900054c80420800c5f262068854208003d7003c8c8282192020008463c21800128beba40012080138707c010809012c650004c90c4c8004a029c2c001e0803f79000cc8807c075630005008d470000a0884a790000248018080071302daa480da0f3c28000a080259700972c804e08000a701ff38803627bacc003c16a6dc0066,
  0xd7e69c002228e8e8002c0804d05005530823801d2e002a015e8e00404126a88005a03136c00120800a8545bbc0803c087643b0000e8800a05313c005408007ed32e824802a08047fb013a5880360dec0c001a1f3b38000a08014d501d88c804a6f14b0001648150c000c726a44001a1ae918009608018d10044a4804243fec8000608045f5004f9c804e135620004c7080a8002c0829e9f000070800c080b91b0003e880520801fff0163bc80b61de6e800f4559e6005ba080122b002d7c808a0816abd0000f88010088c9db000048800c346f20002a02028c0002192658003c08005bf4a2e708036081f0e70003648060080d1bd000d9c80d60800fa12867588018080bb2700055880ec0800de50a5d108072082e8cb000494803c08008c308009e30019ad003c044e24000a8f557800a205aeac004e080002f08000974d8c990024c0afe0000e,
  0x84b0a1000070807201ff34010c0803c010189fc80a299f8700078080187d0199e080300801d21082140808cc30488001205510c000403387c0050bdf41c00520803ed702b6f8804a06a5440022080064d01d9a080660808f1500b37c801e0848965000228800e1a503c00041d96f4008a06702000a40800d8b0167688012465b6c00300831b790001f486300b77e4001e0801c1915e2d8801008001d317f868800c0b9100006608005f300e4e4802401dde400441bc55c004c085bb5b00023480080829ebb00014c80d80224e40036080009d21e720800a08b17c001215c048002008025ab05e7d8800a08010af0343bc801e1d8c68001a080a58b006724808427f574001608021f102457080a8080003b08000a79f3121009e0802875004364805208026ad05b2c08066080349d0014f4802a080066500972080b40907e4300001880aa08009ef080ec4803008005090e5c0c800c,
  0x85beb500016c800a08008710052988018953b68006008006df1caa188024019ce000e008666370001a080103a5d80004a0802773044cfc802408016250480f480b81745c40018080031d00b6ac804e1b3708002a9035f400242ad8b400b6080011908004e100c9e100528cd6e40440c4ddbc0018a705c4002802895c002c04bf4c000c4ba8ac000470689c0060080028108002f501a3c500b6089f4801ae08012d10040d4800c029cdc00240bd6b4006c0d172400de080277f04f3088066080125f021b7c804e08001eb0d4b20806c019818005c08005c9008e3080340bab280026049f0c0030080e09f005804800c080794b0014b4801808029c3016ffc803608142bb000218803406d1a000bc080013901ef3880820271d400c86606dc00540821fa100028480de0800755009bb0848c08008ef006e08800a092de3d00000c8054303b340146,
  0x80a3510049fc801c6af44c000c081d07b0001a480180bd1ec006c082eb310000cc80420259b0007801dac0002c0b6278007805628800ac080042d649260803c0800aab0bf95881345b214000100807897000a20802a29043c000c0800e9500381c80386c2ef4007e5118e800c60800be102a49480420662f8001608001d3848eec806e043030003408022730e10d88042ce559c00060802be7013fc880cc08003291451a080200801d8900d66080c6198344025008000b3030a5c824608003370b6e38803002992801ac0802f2702cc308066049034001c0fff24005a090ebab00004880680800257080069d00e1b9001208780950000dc80160bc238001e081e0890012cc8012083bf530002588020080160f02d9b880840803059004d508042080008b08000ad27a31d00ac093ffff00002480b00801db718127c8306129c98002e0804111001f44800c166a34000e0a1d72d0000088036,
  0x8017bf026c7c80060800125028d108062028a5c000a080016f00b20880380198c8006a276bac013408010b1001d44815480bfd40056045428001e91912c002408045d90006bc8040080e7d7000dec803c042b040018080febd0019a4815e08236710001108016080b3110009848050080132700279482bc0804ab103fe4c827e3489d0002a0803599043e94803a0801b83001578800c17a4b000ce080003b28f65480541a8ea400761a4ae0005c080fd9f0045c8801216972c001c08000e912c3fc80842c4dd4001408831b300002c8024052b0400460800dcd0553c8818807d75801a80800199009e28801808057d300118880a408f5ec100001080420804771008f8c806002eaec005808068d1004b6c801e0807a9f001140803008000df0432608062081b55700078480b808008410215dc815c08022e110f2fc803e05a6c800841518d0005a08080db000224842c2f5f7c006c,
  0x805ea5002a6080bc02bdc803ac080047f006210804819ec000054080636d003d088162b02134044427717c000608001d34038008008a10e90000a08005776b41d4805008002a500e044801e081e15d001300800c0826f650003e880180ecc38002408020ff001c70801c08274d50000a8803802ba78000604e0d40052075c48010a6e03ec00340800313029874801e08005f33dcb608044ae758800341dca9001b20800449023b948082202de800c2080e7c5000ddc806405b9bc00606883ec03260867037000050807808002b3461a40801c080904f000888800226cbf4002a080284901cc708024020ab8000a08016eb0238748060092184000608003b309ea48808010c588004608001a501a9f4801408000c7016d84837c080022d0177b481340802fcf006484814208024af01f950802c0800bf5003a18800408001cf08003f501f471000ecc1634012c09c8a40010,
  0x8002ef08005bf008a9502ca080013d3dd84081cc2c49780194b48000007e30699400060800f59126e08805e0db62400020804c4b0014c88046080005308000bf1a034d00440800581024bb4802e08a2b410000188024030480003020b9e000241f4a48001208184450000fc80061eee38006019d808001e6a4d6c001a056158001e080011b1e116c807c3626dc00300802ccb008454832c0802443000964840e033f1000589009c0020608366d30004dc800a082eea1000360802008000c101996080120198ec002807cd040006d53de0005a0802c090015b4802408000a30170ac808c1e71d4002a0808c9f000548800a070c140008060d4c00224d0eb0000608001330506f4804e08211250013688024080184d0095a0802c36f3c8006a04e45c00080800427109d74803a0743100008066c20000c0d563800e821e208000c,
  0x80025708c4c0809204a7f4001c0801b7f067f74800e01bb38002a0800757ad635c80be01b88800420ef6dc00b40c3ce4002c0800745093f34800417655c002c4dc29c007074c8140060c9c17400aa0800bcf0b69e080c01773e0023a080bf5f0050fc836c034aec00220bd9f0001e082ecbd0000fc8020081a3b1000ae480b408032090586b4801cc005340060163764007e0800b517a65f880060d1c040030080b3f90004bc8006041d0000061335e40012044010001a01a74c002803738c00860810a1100044080b8056d90008a080416b042144803eb7a640002e08f93400363a2048006e08003b300492480120800737107cc880040612f0001408086c5002ab880640806317025380804e080427d001e0c8024080035b0b5a34809c08021fb09425480ba2d26700020080015101331082be98044c00f0,
  0x45468001e0551dc0024080052934fd4c802a486ed0004e0802659003c2480500805cdd00437c8018093fdbf00002c80820ccea0005608005f300a46c800cb263e401b0271c3c01780801723003144804a080011500fd88820434a33003884996e00060743460000208006f7006194802808007550612248018080026b1a05ec80f8164c44002e080187f0ac050801802cfa000300801993026ac08032080fe5f001bbc80180448e40028080832d000624804e0800d2b003540800cae9288002cb94ef000240808a23000728801c08000fb00ee5081340800269345968807822c3d80052080011508001f704f92d01b8080150b00fa4c81c011e3740018030bf4001e0803901018d6880c815d20800580672a8003811c90800180801ac90041f88034080534700081080da08009c7088ab483280807d7500bb4480140800d010012ac8012287f6000045d7458000c,
  0x93ac80012080004705385c804e0837ce5000618800202cc3c001e0936c8003a228a440008036a7c0054080079f005b34815a08515f30001c880840c2f10003213db8400361426a000600803ebf02242080700d1340006e0b6e1c02080800223280c2c81e80858a400dc08001cf0289ec80720fca68001e07e594003008093dd000204803e08038b7003c7081183bb260006e0809a7f003824804e080014b2dfb088078a63cd803120807dbd00032c80065021c800060a5adc00163ef9d0006008040b1018bd08060a819b0001e0800557043614805a080079d043320801808000c105e3b0800e0813c9100019c802e080036d03fc1880c0085b3bd000078806207c75c02c208006550990308180038790045808001a515f7c080048a6648001206242400061156680002083cfa3000104803c080010f00e024803c08001cd02c4ac8016,
  0x800029283a70804e1a3d240002080020b0800347008571001e08004d50337fc8004080185500179480e4097c16500000c823001af24001cd2a794003c080560b00a5b480f008004ff0704f4806c0805d4f028e8483ea01e168000c08000d3080015d06fc31000803764000120418b402081dc4fc003e080028d007d50801e156d64001e081ee93001928803a08000bf11d3cc8042038760005a085fb7500006c801a080c12b002c3880120808413000cdc8016080079f2249588026031d24000a298de8006008020b1056b9880080633c8010c08010912f86e080801b4d20001eaff16c004808011ef1345fc819e080121d02ce28827a0c0a5c03c20809f53003020806608003d10156d4800c0802da1003e8c810008031db000bf480180805fa100345c8044080000d20ee4c80ca08c7c3f00003080260684c400580800cc7001644802a08001c90800347019561002a57faec0014080a9c10001b4801c106a7c002a,
  0x12d1b40070085614002c2f9c14002205f388007a080b9a1002d7481f013f6140284059ecc003c080bfa1001bdc801c0800e09007b54804e930b70004e0233040024c1bef4001e080088327d4d0801403e4e800122bf844004208020fb035f80805a080598900547c803c143314001804dfec004e723e6800300c111800220801a7d16da848114080812f003234804808039410007bc801e02ed10000c080ff2f00076880205c9e4800180e8b88003c080543b0015d083347b53880218cedbf802c410001b700be7081ce1a347400061a1b9800463e74d4001e02f76000140803c43014cf8800c621ee00010080024b0dcb00803e080e83300303480365adaa800100333d800140806b4100a0f0806c3fb97800345cf49000180800f6b051d2080aa53ec34000a72e8980024,
  0xe2c28006c080006b0e7310800c1e32f8000c08001c100e140800ac73b9c00060801c130014a0803e0ee9fc001c080005308fa0c804e670050001e0800871024c548042080004706951080421cabec00120806a930016c880240800ffd05fd60803801adb0003608000b30ca6c4801c8f46540050be642c00a6080008908000b50275a1007208001eb1816bc8552806928006205eef400b4092204700001c802e0800727780ab0802c33d408000c08c1333000020800a080071330b51480680800241176d8c815a11d2b80144025b000002080899500475480342db46c003c029ebc004e2dbb80002602cc240082080007f08000951da391002008001af0a28508030091b94f000010802a0c1ad400181a1b4400360436a000360801fbb133f34800c0800e9b00997480120805f7b017c08801608000b308002c505559d005a166c980086138d6c0112314568046a,
  0x8cdff300001c807215f92000820802a55000954807e7559a000180800d870049508026024a7c00480808a35000364803a1000049046aa08048082f743000090806008021af005490800233011c003a08008f900a3c880240a6710002c088c1a7000088802a0acf6c00e808113b70039b480e4080008308000adca0bfd0432081d00300010881a00800923012d18807008003fbd9cea8801a08005ab003524800607079800420807105016a6c80220801a210010808014d2d92800220accf0b00000c801e3e79d80024080062fae97b080a80978c00014694708009c0af9a0000c0a8d18000c10ae9000120836adb000604802a0919fc9000038809c080094f007900801610cee4003c080068300ac44804a2edd880324080ac6300878085e204f78c004e08155d700116080108fcd0000360514d4005a0803139000660801e03c6e40008087eec005808021f504d964800e,
  0x81d63300050880282354e8006208013190037b480ee09934802400803a0300202880380b3948007240c4e4001ec94018002216d1e4002c08012af30a8dc802e080136d022b9080548e50d80008087302100002880640806aa30110d08002080228702f95c800c0810b9b00034c802443e194000c0da9a400848dcfc400060800c1102d320804004da60000e08037ab03833c8064080399b000c8480d4080009d04b17c81920801ead000ad080340802beb04ccc880428e8654015e0800191010a6885ac0800ae5076e50804808133c30000e0800a49dd3c00243b4f840008081aef30003bc801064af340036bc6e680084080051500d020809608000d30ba84c80148d91cc000c8011c40016af3fc8004e080d433000684802a0245e800781c5c18001206b754001a08131ed0004f080c4080297502239880729aaae4002a038e500026,
  0x2c65b4007208012000180800a6f001f70803c0801ca51446688090041e480006056164023e1a02b0009208001b70bc20c81360839aff000240800e0805afd00103c803c0850f59000074802415ac5400160805eb70153d8801201fc7400020800dab1759d080180b56600054049d08002a9b82dc0028080076d01e30c803c0850bc100003c815c0802b6d004e6c8054063ef400b60800d7900547084fe0a0e7c00420a0430005e08001a508002f9044d250272067210005e1986cc00440813fcd0024a48052080618b008b0880440802351007940801e022aec004668a3a80072080727100039c8026080078d007b88803020dc58000408437710000608018368f10000e229bac00ac08002f500768c80ba080a4e10073c8833e08015c5007d3c80120801f0f002a888022080801d0006fc80240802a65000dbc82b80865ef30000fc8036080683b000240801404d6180018,
  0x28c3400360800b6f0460d0800c0807133004f88801c08002410a1ca0802a03a2b40062035a88005e0800e9b0017c480440800101c15df481ae08030bf0037c880480c112801d6065864004c70752c00d4086795100017c805e9670b0000e08399dd000134805208000a705ea1080300801039002eb0807a080547100094c8180065aec037653b0b00030082ad570001b0802c0a8487f000008801c08007db01cd40800824f35000240a93e1f000008804c080a529000c3080300b52f0001a081b5510001c48082022ae8004e080144d0493bc803808020ab049abc800408346870004d4801a08209a700137080400800b1b0019b0827c08000e30199c880f2084d2810002e4800a08000e903f4808044b31958001008393290001388078c3bb98000e080175d0058dc80042930f40044080244d01043c8112b660b8025e080064900945c822a0810895001438800a080011b01f8548018038d0c0020,
  0x8039dd00717080663f55a400621569e0001208141c001810b2b4001c020184003c0803ee705c01c8044b62ae4001809d76c0052020880015040ede0002c0804549000d8880ba080f0670019dc80a208168890000b0805a087da0b000184800c08d523900001c8012129c200028079e90009609393c002a0801709001ad08078080568d003960803608011fb3b9ba4803808191b90000ec8276081e3d700036882d6088e06f0001048016058c8000320836a03000394804c09edb7f00000c8090bb6ac400140803e570057f48034080152500426c80960804e91000678800608015372c559c80bc0804561003cc4811e36c2b80044080016f064ca081de0836ca70000b48080034214009a11dab000620800137035ee480ee081a305000270800c0800755175f98806630ad4c0044049d2c00780803e29036ac4800408002510316a4823a1607e8022a0802903000ed48024,
  0x8000bf1c1d2080180805d41001330806602bf7c001008001e708006bb00a6a5005a080b0690002d0846a0818721000dac8264088369300002c82d005194c004e01a5b800541297f0000408000b373df28801e4e6a440018080da5d000bac80620800ceb143c78804825931800282eb2580002ade384000a085854100006080060800823005dfc803c08020ff000d5c800ca93824002a125730006258cf94007e082f0b9000490806a02795400bc3adf84010c08005936d8f6c808637414001fe08dd7cb00005c8030a9334c00520fffc000060800dbd004704808a6e5ce0021208087a901275480167c0470001808007f7189ba0800808004636e56d0801208007570119a4801e143cf0000a080315d02d12c80140823eeb00053c8028080049d00bf0480180803f59000534803c0bc07c005608000ad0fa87080b80802911075ae080a80800a75001c50803c084aa4d0000d88594,
  0x4ec24c00960df7d001140d0428003c0802e0d0364b080381770e00030086fd45000040802801fe900042034d34005408ae4c00241a02bc00c22a6038001c030fc000200cec00000c052c78002808035a10042a88044080059f006c1080ba550d74002808038d7007ee48050068fd4000c23f1f4005894f31400362b873801dc0800029061b4085e6140d9c0018080010125dae480260804297007fa8800c08003010a80e080c408026270069a8800e1c499c002e2c172000b60c81a4002a03d520000a05e50c005621dbe00016080078d0800869001fa5000e0802af10097e8806408000679388b080360511ec003e080071f00e5d8803c08199cf0018b0803604814c00220984c0002004da80000a01fa04002008019990009bc80520992745000018807e080136d003f0c804e082271100009080c8,
  0x28dd44000c8b4bf4005e0801c33006708802c02bf4000ba6b591c00040800125cda37c80a20800713014b80805008043690006208060082661b0000a0803a08006650a36d4801a08015050d6c78852808019a30024c880c401a22000020800dbd00296c80100762e4002a080002905c238803e0a3ae400600800685003bcc80fc0804b3b00634c80469375d80012081a6b300024c803608011690013c881560801ae3001ca4801a08009d9020a08800c08001254584a0801006f0c00024219e28003801f3880198b6e9a80040080143b0012a88066080098f012c9c8008088fc5d000034806c08001df1125c480760a20780074081036d0002b080900806901000770808808012530079208008089f90b0000b0802a0800223144cc483fc0800805a1347480be0385380072095675700000c80a24813e000300a4040000677abac000608000bf058818801208018b3008cc4801a81b470003a,
  0x801afb003e80804608000fb010af48014087b47300017c8046081d2010003c08050080003b165ee0811808102f500069080200800c9d28a4d080100803ba50010508036080de3d0002ac802408032cb054c9c80020800151193ef8801c18996000740805ae5000538800602482400340495e4002408009ef94188c802a36f94800180800af100d06880303fcfa8001e080179f0018fc8008080026b00df0c81620e1058021c0805117003af0852e081e0070003ac80ca1cc0200030080068500b400802a08005f300e784803008028bd000654802a080e4170040088024080277f000c90800c080001f08001c90f223900181ce3a800900c7728001e0470ac00546c4974001432c6bc00100803e7700b49c8024c2df9c0024080006b04b92480020244b8003c087d939000170801c07aaa800180801115005bf8802408021f50bb6208002080071f059a2c802e98e200000e3a789c00340822ed70008c48008,
  0x8000e5018158800a137334003c081159d0028a481923ee57801c8080004908001190351d900020809cbb00025c80880803eb90026c4802c0803605000f3480660812d6100170080064f4584001808357bf0002b4800608042230021988162031f5400903cacfc00c008007d3001c348238080003d03e93480320803029001280804c02d408004e05fde400060311400006080074f0721a4801809d583d00000c80147d4adc0036b99cb000c6080762d000cbc80840802821007c3c825e4488a001ce0800167894f7c80709ffc3c01142bb51c007a080d2fd0002a8805e7e8a3c000e080335b02063080480dc5a000160803bff02c25c80060ae978002a08190f3000474803603cb88002601b58400d008033b90096b4803c08005db00506483140807993001b7c819e029f6002b231364c00340800a6f0176dc8014080982f00d114808a0801a2d0031b880580801da502aaf88014,
  0x8021b304c494801e0398100018080040f0800515007c8100320856aa3000034803a080df5b001c9880680839d5b00005880120411c4003403d65c000608000c73d3ec0804e0849dab00018c80683d87c4013c0800bcf01194c842812881c001608017b3022c20800e0804f2d0002cc8034081b30d000e4c8008c10d0c0064081690f0015e48104080473900263c804208980c90000988004080059f1a4cf08092080047f00f01c807e08035d502459080a80c1580006a080771d0003cc80260c26200052080058100f66c801203aa5801100853de90001a8804008003ad00a308800c0556e000aa31f2a4005408085d300680c80360399c800660800a1f00a21c806c040dec00660787a800fa080244100099c8282080013d1642b0814a080a8b50006b48006080115f0033f0804a01a3cc000660d9d0002a080017f0297d4808a4712680048080fda900020880fa02be6c006c1bda1c004a,
  0x12168c001e080008b08000c1bad6c9000c0800443516720801e08005d100377480122c4fc000020805f630019848088081d9e10001d48056080048b2d2200806a08011ef0a242c805c0377ec000a086a6c3000060807e08013450019d4801809396f700000c804e080061713c24881ce05dbf401042b536403fa03cf00001808003d10cf630800e080280d0032e480342cdd140020080c4eb00096480529215880032055fcc0024081ed9700085c801601ccb000120816a2d000bf4804e0e5e90003e09cb833000014804e3dc58800c4080229102c310814633cdcc003608cafe5000038802e96981c001408082b10001cc8016080018d4cde38805601b734007008001f727ccfc809e08035c302a5c081260826d1100011c8166080118104693884f858e528008a080001f08002f91a6c4d000c1b7f8c00200800a490064fc808a081272500050880063e2c0c002402359400720800a67002200800a,
  0x598138001004dc88016808003a100b298801e1eaadc00440809e81009cdc80527be4900048aa6ee0002a080004708004a304890d007437468c00180caed7d00000480420800527005690803608070a500262480581756d400260bcf980034080074543e2a080440811e9300291882a011e3480034080007f041df080c2197e9400c408033d301ff5c813a3fffd0024638110c00169c7068001477f050001e0823b7300016c8010270c0c003808015c528810c801202fe6001ae080376101473c805023667400100f79740002080a7650002808040080013728bf00803208094e70019f4804c080009d3238a48012061f20000e08049e500307480d006165c0078081e72d0000b481d60800551086308824c449e1003a808004cf769a208012080259d002fd4801007c7dc001404fcc40070080107906ad4c804a471640009c03e738000a,
  0x48e8c00d858aa2c005a03bff00040080025f006390803608008330b8cec8042368880003e08646070000dc809a080100f0a49d080320801381001954801e0800d21038a10805aaf5c64001801c25c000408002dd08007cf00761500123913e0002a0585b40048ca3c5c00860800119080046300d0d100040800ce50a210883de1e8cf4002a2a1938048e080eadf00042480a840d8ac002e08070ab002610801210b54c00420803dc100814880020803ba50330a4806c0da744003c0c57609000004803c4dba54002a051658002a0800209080b94801c080127d1a1e7c800802c93c0004080100301659c800201c120004c080296f051b588008080a3db00ddd880660335a400542aa45c004e08001f7089ba8801608989e90000e4803208002953bb798806a6e814c00e4088b2bb0000248122080071f09e0188202080fc6d00020480f60800cb3004bd88254280520012c,
  0x243814002e0800ed54ce8d080740803cb5007a08805e080191b000e1c809e03ee10028c0292c8012608086a70010ec8020080cb0300440c800481f9e4001a0800b290032f080760665c400065f008800320482cc008803069c005008922990000dc803401cb54000208016a9010808804608038ff0040a480e63cb380004008013eb15a8008128220210013208004eb0a2ddc814402dc74001c080006d0359ac802408003770048b4802c0800d81001d0c80ba080a8800520c876c00500805d6d00085c80900800d1323119c83ba080b3cb000da0800a904a7c000c5f2ecc005a08001750800265015cc1000c028e48003c607ad0000c0800481035dd88032080a40f00c3ec804c054bdc006c0800101011754800c18c7d400023100e8001041c568006808005d1002a28801636693c019a97c19802440240f0002c080110501c1c880d2,
  0x801ad70009688028091c1c1000018801208004250059c4802a08083ff00e8e0832a080a223001a948030080007f023dfc805c0ce42c005a5f8540007ed98a7c00ca0800a6310cc50800e177a84009c01f004047808741cd000024803c08a28d5000054801408024dd00089c80782dbcb4000416cd64000e040778001e0800223080026b039e3d00600804f7b000a0c8010080178d138e1c800e579280009a169ac40020080576d001bdc80400801297007f14801456baa400160800ab500e808800208038e303d624801206d6f0003408009a3366df883fe555b6c0022056e68000e080a4e1003be48012080e197000398801cc62b50001a08000951a23e48022081d43d000198801406911000b801eae0001e08008dd008d3c804208034910137a08158080ce990008f082e016c770002c08011c500c298800c0800e571111c0804627942c0042095d3000180800a4908ee00804a,
  0x1f10401b24f9fa801663197dc009008010850020dc82841a4dcc00400a6c2c00960808a1900bb98803e08005d50026e480041a1cfc00540800dc90066fc8026077ec00030080074b078760802204316400200802ac503481c80060800175040510801c086e3800683767d800280e6568000603789c0018080010f04a67c80080851b9f00017c803608fc4e1000040801c080085d02d19880ec2289b0000c429a78003a080177b062b8c805c080166d00475482d01d6f140328080e68d00048c8020080d21100107c800a08035ef00061880846222600032364864011e08001f3509700808c264488005e0800cb315b61c802009b1140010080716300191480900827b030000848026084b1ed00022080060924b3700002c800603fcb8009c08f265d0000508016080006102654480e4080e80f0052bc80140e3c24001eda61c8003608387f10002d48012,
  0x8069650040f480348573ac003212c19000ae080051b19135c809427f7ec00f8a4b8ac03e2478338009c08000954b9ba0803c08103db00052880201269b800120800c9d00418c8012080025f00ac6080725d0d94003c1cb274001c08012730be5b48062080061f029738807c0800593005f7080140800665088c88800a11132400621f2890001208000f10de9c48004080277f05c784806c4db9bc014c146ccc02bc080293f0ba5dc80967856100282080013938127c8056080044301a720801e080366d06de5c804e2c8888002a0e0a7400b408071db005794801c01e0840048080089b007f44804a080026908003df00fdd100b41484d8001277656c003438a4d4009c08487ed00012c802a08095b90001b080de3f62c4000ec950d8001003670801760c54bc005210df88002c08000c1070090802e080009508000b302ac9d00f0080015b029964824c,
  0xbf0e88018c4101b002220d18cc01aa081badb000c58801608039dd01286480060ae840003221bfbc0034338844003ea536f800ac0802441092fa08030ae9e40007a7499bc008a080f0e9000db8815655147400040c309c005a024e10000e08004cd00aad480640821cfd000c24808a081fd0300016880440ed7d002980800cb563e820801204d814006808003fd0ae85c800602b66000343c1878000c084811f0000608036080076135b5848018065334000c080062b854c948042021d68000208562df00004480d27ec1c0011808047990071d0833c03487800ae080658f0019bc8032c6d4680018a64818005208005810040748036080075501a2f880260805053005ac4804208052810051c8809035460800c4080006b076260805008000fb080015d0399810018020090017e087e55100009c828e080044f003a08800e6b20540060,
  0x1b32c4005a0e136000d80800101312330805a0810bbf0001448038030eb4003a0f11b801ec72c30001e003324000f60802a6d0087b481b208003b30382d081661f311c005008001d301a29c80420831355000400804c0800f4300be3880a435e9600010080010701aa008056609c1c0018423e44003608007db0028a8806635e6fc0012080374f001cd88088091788003208002e73a243c8030103a84003a080055d02c88080844041a8005608013f901c27c81c2080189d001a0880b8080094904d9e881a402973001f42ed3d8003008012310151a8801c085590001abf58a4004008002650263dc80240805d050044c480420af23000a403d44800d60801e4900a9a480660812ea50000f0817a0800e211d80148002084ce490003e8808a0800277039e5c800a080005308001b102b3b1001880b080005a5c47bc008c0805551001fb480b2080033d004a1080d4,
  0x80a41d00b0c8802e0800ae500b6c4803e0800119083e0080280806e290002d0803e1c439c001608a87f3000018800822eb78003c0ab880016008000950800269051fc101f20800da35c43e4801a40ee18002e8d9a44000608001c905c1c08014080010d03e9188084d8e29000e212057c021e080023300cad08112084fc03000354801208000952cc178801a18bda4007e08009c72b6ac8801c671b20000613b27c0014179d74001e080080f0dad7081860f8dbc00240edb2c009a0800c890024a8807a0529cc00460801999005f2880120803b5900108c804808000a308000b5024fcd00260800805003aa880600803121000ff885a6080014b01e0648070060d5c00500800943123a0c80a808000e99fe50c8096024c20000a0800223019b54801219b738000e085957500004480060800f4d00d780803408020e7018b28800e08041ef03430c802e08049e7002ee08020080078d0108e0800a08001df02fa24803c,
  0xa6c1800420823c57000094815469e9f40042080032b017b38849a0806a6900660481420805a9d0050a0802a03defc01709941fc004836c95c000c02d8a4002e0807aed000528801208011ab00213c803e027218005402d86000361499140028085512900006c805a3560d0003e01eadc005a08015d7001400804e08155830000ac800a080006d08000bf081a51006608007ed0095c4808447d654000811d014001e06e4b000e8080058f08be60800c2564e8005a034efc002415336c0026080051b072a0080480802b3f000cd0801e080289f0008fc809608009a3001b58837c0800f070010b0805c08044650032a8821a06bcac02d2082752f000080800646daac0012080042d08007c9004f310046445164000608004eb01b5888024080017504209080200802b55010f70808e080094d67edd4801204dbb000060802773002b44801815e9340024080c7cf0009cc804a,
  0x1f42d4005a1ea7280024467fd0003e01c7cc00301697fc000c080a76f00b6b4803a08009050034088018080ca39001308805a0878f40044080146b00486480100333b400b60800c5b028eb08082080045500dd04802c08011f501405480300800dd302942c80160800b2d00ea18818c0801693000a5080ea160ee404a4119ba40024136be40038080038b7028fc801c08022bd01131c800208fcc0001208000bf0285bc803a0809d9f00d818800ecb5ea4004608002c5007b00801a0df96c00720bc948016e08017d501a7d4809a08010870011b88128080028700e4e88012080085f2089b480041923cc000234fb58003005ff38002408003e508004e10066b1002a251d2c00162fdab00008080a79300532080120e33440064084194500006c8096a6cb48005408043a5003ba08008bb96d0002a080883d0058e4801e080025f3ed5c0806608006b903029c8036,
  0xa2998013008026cb02002881382b4778035c0805a7f000c7080d2080138b012e7480fa080d2fb0003788260080064d03c268802e056514005a080146f01d5f880140802ec305362080400800f470467a0802a08016a90016148012aa32f8005c25817000a608044a100164480120802e5b000840803e081c13500080c801c080157d15ee1480320805e450093e8802a05c04400400800c898b1fac8080080492b028da48060121afc00e2080043f3d3d70804a0803b8900189480ac307d340096080313901b288804a080007f0390d482a6080049d0de3f88208080867500415882d20cb5239000004807c67db5c00060458a0006c08007cf0024d880060e56ec0014080021d03b954800a08211c7000d80800c0801b470c460880020c136c0016080080579ab988038080007f021b38805a08018d102c6b482d409687c700000c8080080178d0018f480420800fd9052748804c0800fd100279080500d7210002e08be55900003c8054,
  0x33f8000660801da514c5dc802208003fb1a6c70802a064c44002c080006508000f10eadcd0064080281f000a44804e080206515ae6080322026ac019809f004b00001481c608001b70bdb40839209f8fc00e808043eb000a14821c1c64ac008a080202914ee00801a42808c0004080035f00624c801e08a1f35000018800e08652e10001848030083f4c700053c801e3a9c10003cbc4ff8000c0805c0f000f4080485316b0004e1b3f5c0010080be750041f4802a0800d4f0041a080180800c9d1471508102092b2c005081169c0012137b5801d80802cb300ab788602080059f0143fc814a0800251080033d01a361008a0800059080010fadd1fd001008006df4af814808a08008bf02bba8801e0801b8300129c80020e10b8002e08091f9008a84800e0802cef000560802426b2b8001c052ce0000c08011f501f06880b60800517005554805803dbe40036093cc00032101584004e08020ff0045408024,
  0xbc76000747dca08002808001910093a8800207fd740028080150504782c804840da3c01049c713c011e0800c6d007f80802c19793800767eec4c005608076550007f0806408004d53016988266062b3c00fadb976801d408006f700d02080c20b3bcc00720801085000d8880720354dc000a080004f04ad00803c0807019002b38800808030fb0011a8803c14e6000040080062b00918081280832a770000508004b577a801860800eef01b414818cae108c0014080e9690004c480460811bd50035708012080098f19b684810a0801a89004e8882100a9c2e50000088118080351d04bc4880560800fa7046574808213b018000208023f9005974803608023c90b23e880dc08206950001b080b00807e61005f5080180800c9117d320806015b8a0012408001bb0e311880ba05bc44012208d9e000100805219005e80802c0899a7b000088802480f720002e05535c0002,
  0x80024b0069808034080008b08000ad0a7c89004e03764400d208007ed01f9f88164027430005408004bd01a28884b408001fd02f70080080801b55000af0801e08cb04003a5ccf4000b687f10400a208025270117d080b408010a5005c688106080013301488c801201cd2800140800049099b90800a05ab64001e046380006225187c005410b89c000a0804bf700ae00802c0813ceb0000b88028081104d000af8800208066290170d480580822c5b000414807a08002e3049d9080a20875e2f00005c8012080003b080027709c8390016080004904b81c806c0801a0300189c802a359f700038080c491000380818c3f3a7800ea4a8d2c001008001912e2a2c803c080085301f7f482de248bc00240673e4000460860817000054803c2c442c00423389e8000c305a60007837b5d0007403fc5800400800709055d2880060801b37000e3480780a5d68700000c80ce06d1300028,
  0xb983ec005c08000a791cc9c80222ac8a0009008110c3000600821c8b0ba803da080357d000854800a842a0000540733c8000c08001191c9bc0807a0801127001834801cc33624001e0802b5500eda88008079508002a0819061000a3c801608089b30001f8803e0801afb00244c8004080025f00b13c801e906288003e0d730c00840804e5300499480584d09f4000e080cf4d0003b88004053a300014dad128010e08053450071a48108080538102d48484fe080146b254fe082e807cd900198080930b00a4e0802aa193a4003c0bc63430000048010089a59d00003c801402614c00284a65140078aabeb40030051924001e05a8d0000c08009f70408a8800c32e140002608060f5007d8c80120969500046080004f375624801e0800f4f0467288018080058101db08804808009a9007428803608003fd0083c480480800e5d01dd6c80123b94780014,
  0x39579c01880800d8d02a19c814808007c9854bd4818e081c3cf000218802808028f707ccf8801808006df01b678800667acf400540800ce5042864800c5d9bf4001e080e04500228080080800133014830802e080034701b75c80020a1d1000c0019f10011e3dfadc01a4c4e684001a08038e3001898803608014a10044cc806608c1e0007208388af0002a4806a253c08001e560d2400181e126c011c082b3c300099480180eb5bc00107e4b2400020800a310208f080b4b73518027a12d4c401fa083248500032080700802ce300eac08140080134501fb40800650bfdc00420800dcd6c22908022028b840020cdc1fc002808003df3c1eb4800cb7e304004408004b1349c348018080187f028c4c800a5f6aa8002c36032000cc1d4248012a08efbc0176022418001e08008e90024dc809693da20000405b038001e,
  0x808609000510805407acb8004406a360004e08004c152a5f48082021780000c081a131001428800c2063700080080476f025030806408007790c7f388054a3c3e0000e080048b018af4808208009890320408024d5d4e80078082434f0001c880540800071080025105502100c8081aebd0000b080700cce70011c08000490b7538800a0800be902be0c8026081675d0002788196080f74300086480840800d8700765c827608575b10000788342039d2c008a080130d00e3a080141860e800067c459c00460800083080008b026be1007208202c70009cc80261c6970001ed3c0ac00540800dfd1d61ec804e7a19b00010382b3000145c82e8002a13982c00340e47a4002a047688005008074dd001dc8809c080036dd20280825c9bc7a8001e084f8400081c92640012080023924b4688018114fc8003c0419900100085e30002c0819237000148824a,
  0x80c8e7002b7480c60ac440005acf48240008a7d49400660806ddb001a908028184f2000200f7fa0001c0800a6f9baf788044080015d084160800a0431f40020080105158d0a480540813b8f0002d48018d3b25400040325ec004208002d793d7e880660e93f40002080918500d808804e2ce6c400700800f0b0014ac80c848a30c0294080373f006e7480be080002b2a5b3880a808044a5001068819a08034f103670480281508c400120800665019a7080420802bfd0006b481580801e7100ff1c80246903140022249f9000488c7c60001e08000c1057abc803002f40c000e0a56ca9000008802e08001bb0a1724801847b20c005c10600400b23f5d0000da052c2401021f2248009622c804047a0806155020f188030080de8300015880120803d43015c5c80340800b6f00e6f48030cfcdbc002a47677800420800a610197ac805a,
  0x808c3b0005cc80ba22d78005142ce30800f6080831b00d9748014081f09300098c8012434620001c270b28004a0803a79008adc8012c54c10004c08004c10042d8801408c35000720805e0700067481cc0ddf94001a08079b100f04080160888fcd00003c800808001bb00980c80f6085cacd0001a8806002d1b8000a01b2c400de04e948000218d1440042080037104cb8080123d003c006408004e104ff8c815e039bd804ce027c74006048d1d40028080337900087c80182fff7c000c0c4a0400186daa0c00060801d8700a48880a81a4b58005c080002f0c382081540800713284bc8801e08007db2b7c94802a08003f500724880140818413000ac080480aa6f0007e146a7c001c080028d470664802c08052e500064c80ba03da300034080015b05c41880181540380038080079d002828801c080004f2b83f085f04ef4700022,
  0x9a15a8001808e70800640b178000a208015f700141c82d8080007108001eb09361500e899809400a408004c7009a64801608002e705cf58804e08e6edf0000248002080759d00057880663a0f6400e20801025026e98810464bf10005408003b9090248811801c6c8000615855c005a469248008c06e020001e087b2cf00016c8052064c800032ac4f540018137c8c01360808b91006d8080562761cc014a08016af00dac082bc0800ac13ebdb880142995a00004080017b0578e88038080102106e2a880d2da221c0138080006b0800209132ae5008e13ac58000808040db046ee8802a080074f06203c833a0315600008be22500010237cf000360f4c8c00187fce540044dbdb5c000c29ac2c001cd01ed4009019820400180824305000d2c80180800397009da48006081dcad000b70809802c9c0004013c1400026,
  0x4c03800500802fdd02c488810603d3440032080058110cbb88094093fb6d000030820005a29000302ca910035808054550017a082180804a5d0119b0800608002c50e20f4800a080610f0004b0807a080015d080018d0224a500340868ec002408004fd09054c8026087f0c9000020807c4e6618004408018c700b4a0803614a9ac0010080f5830007bc802017923400be0c1f38000649dafc000248b638000a0808f8d000834801208049690187b08002081428b000334804008006551dc214841608048e5006860800a080503500030c803602cd600030a6fc80004e04bb04000c4d553c001208145f3000258802a08003fb9fa5e480b40803d7905a24c80c60803991032be080329b26fc003a0cfd68009c092f100008080033700464080060597340018080052700365c800c04bdcc0012095458004e080033502a97c82a69138a0000a07fe0c00aa,
  0x800fe9003d14826c0803821000ddc8028080030100c30c804e080025f08003cb022de900da0800043aa3da4806c0812ec900059c801801bff4001215ad3800b20800c2f027c84816a038f90003a17598c0048b203a40020a3b4c4001e0803ec30407f080160800e3522ab7480120801de1008f4080020808981004fac804e2b34e000d20883107000134801e080030108007570082c1002a0813e1f0016fc802e033bd0000c08001f73276a8807a025f240102080068306b180810608030d70166ec81e6086a0d500007882dc49f710001a0806ee900055c8004d0a454004408a9e1f00006480166afb00026a08000e901476c802c01a3e400180ecddc004208321b50002608024080021d080040f0167d9000408193e7000cf080bc080a22f00bc38803008005db0c6ae88066032044002e3c9bd000ba05034c008c075b5400b2080038b3c22e080e604f10c00d05bc0d40018080017f5db124804e,
  0x80720700be2080320803d7300188c80a608007b507f7108018b70240009e0268dc01de0858c1f0000788026051d1c0060a90834000602a490008480fe18002a050b4c003008008e10043648046080b3770007c8805007a7b8002402e580001607d67c0054100008b0208bc80140d9cfc006aa230f000c008fd87f000030809601be3400f202cea001fc08011e7011c28802011a7a8007c08028d500141080b40800b3f00a4b88374093860000a080013908001a3086b5d006618ad40006c08000a3080040703f529003e06211c001e0803259011c30809010c150001e08024d70026a480240800f0b00f64c804c030da4021c10edd4007808000b508000df076a35005012ea1c004e08023450021d080e2080033500aca4806c0800257aea9a48246080044500a2d8801447d640000a2571cc008c0807c1b001c0480300808fc004e08077ad00561880d6,
  0x2dd60007e35f474001e1dacf800f4502680007a0803a2b01cb74849608000830e87a080c813b83001783274e000a20806d4f00672c8014080187d00146c803c04e874002411c654000c080045d0036ec808ad2ada80046080088302c7fc803897186c002e080025704e570808c02f3c8002a0805b7901051480060ac5973000008802a61646c00523c63c0008016c24001240802113017238804208003b300f90c80960813e650003788174080166f00db60825a081a1e30008cc81660800059732c6080a20a3277b00000c80140e123c00120823e2b000190804608025cf004a4c80120801fe7129ae0801a08b7b770000348018080079d090184800c137be4003c491204003a0800101021d98800c23f820009e01f844005402b11400ba09eacbb00000880648b248000f007fce000fe081656500066481d226460001ee1de7540142,
  0x1e7b4008208002cf052f388062317f2c000a1488900002080538f000a7c806a10eaf8001403d7900010081a4dd00009081500802ec3004fb0809808009f7006e2083180800e87007ff0801c7f5d38006c0800a1f0439e0806c08258f10001c881286c7fa8007c0800e2700b880801a08002592ca47c802e080014b00c210805408001254cd748802c0801a890e50d0804c7d2db8007808002690800607007549008604644401686d8fd400c441435400b002ab840018080dfab00036480040837fa30000e4801e06b910015e1550440192080c473000370801c24b928006608013ed014514804407fccc00ea0803af30019d080307e23900040080ea19000150801e1255a4009cad13e400020a427a90000088094080002908000670aff5100140f962800040a32c00042080002f0db81c804e0bd2a00038080008b08000a30537b1000a0800ffb001f14801e08052ff00042080e0,
  0x9ce955000008805e0424d400027163a8002a08c7e1d00007c8060080078b05d0448028036abc00320808963004f7080ea0801763132154819037311c004e080002b1e0f0080480dcad0002415c198000c0287d00012080161b002fc480381f4f9c000408000b503885c80ae422f28001e06f804006c092985d00003c8480080010f0dcd9480744d03e4001e081e34f0001a0800c3f3fb8004e0807f150016cc80040b3d84003c0800c0b0026f4803003daf4001e08001990096f080b4080051700b38880aa080004f08000c105c51d0012058db00036080b131000e84802e080037100be9880320800c8337883c8006d745a80042080017b1772bc802801a5a4004a0800209009170820e080413502801481200806fd3004eb4803208030d7095c3081080857c7d000040847e08056150008dc800c1fb5ac00080800b290231c4801608018d70a5f30801a11e964001e08002931f0900802a,
  0x9172bf000014810c080006703141c80200c5c24001208037df0006d080340800c310106f8806c0609300020081460300041080820551f4014c08732c50001b482e00800d01002484810a0801223021b2080a01f7ee000241b325800da087f4b900007c8072049400001608001f700bea4807e08040eb0237a881880800761006b68801c08002e7026250800c08040f7000c4881284d22c80010080050b005d188080269e280064acf740001a059054000a0801c13031428800e69f0f4000602afb0000c08043690004d88070212a480008b7b768001274f17c005e0d420801980800013080023374515901260f888c00f0080772100770484a60817585000a4080122037ac000a0802fb30248e88074080009d08000b3022ca1002a080025f9f815c812008026c90122d4806065ee8c005a,
]

theorem S0 : RSFrame.seg 52065352000000 52065352997834 0x410400000110500114000114100000414410014410104104000000110004010004145040504415450415510515515445555555545555450514450515555555551551554454554554514545555550155551555511415554551455555555514451555515455111551555555415550555514554554155545554415455544551554555155555554515515555555515455555554515545515515555515555551555455554555515555455555514555455554555555554555154515551545511554455551555555555551555555554555554555515555451555555515555555555551515555554551551545555515555515551511454555555555455554555555554555555554555551555454555455555555455555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555515555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065351991808 0x0 D0 7590 = true := by decide +kernel

theorem F : RSFrame.finOK 52065352000000 52065353000000 52065352997834 0x410400000110500114000114100000414410014410104104000000110004010004145040504415450415510515515445555555545555450514450515555555551551554454554554514545555550155551555511415554551455555555514451555515455111551555555415550555514554554155545554415455544551554555155555554515515555555515455555554515545515515555515555551555455554555515555455555514555455554555555554555154515551545511554455551555555555551555555554555554555515555451555555515555555555551515555554551551545555515555515551511454555555555455554555555554555555554555551555454555455555555455555555555555555555555555555555555555555555555555555555555555555555515555555555555555555555555555555455555555555555555555555555555555455555555555555555555555555515555555555555555555555555515555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065352 * 1000000 ≤ n → n < 52065353 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065352000000 52065351991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065352 <= b) (hhi : b < 52065353) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065352 52065353 RSData.cov b hb hlo hhi
