-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065211
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:39:23.288582+00:00
-- url     : https://prove2.me/submissions/dd71907e-2110-47b0-8e0d-3dc26b55f63f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065211. Every even n in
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
  0x80d94f00024c8324a18f1400140800fad00815c802a0808411003b08800408002dd004f80803205444c00820b0a78008c080032912a6008006080010101252480280806c65001bb4801e0800d8100dd88807e08037f700056480140cb3a40066074698008a2b1eac005208003371641c0801408042dd01d258804208c1c0100001c80061d4b08008208d7a4f00006c80b00802773015eb480960f06b8002235159400b00800f95020d8c8052080080f2d7950807801f1400096080102100cbf4853a0805dfd0014a080ea1cf56c010e0801d950009f0806c08009ef3920e880980844783000218805a0d9eac00180802eeb0010dc8016824358000c0292800048080bf0b002610800e080892d0006748054080ddab003314802a0800b1530bf78806c080041b1f6900800a0877bb500009c801a0488a80016207984005c080049300ab448006077a9800c4091ec000c608000c5080028304cecd159e,
  0x241c60001808004490898908018081e39b000200802a077434000a2f05f800180800167035a188056080186706a3248046066f30003c08000b57b2f288080080035f00a8c8807c080fc37000240809c9a1f5800500800b990054c8801008019990661c8800e08077b300137c80480802c8104db8480520968b21000018814caf4de0006047342000640323e801b8080153d0045388022080eb630028ec826c01c49c02e208000ad08000c1111009002413aa40004608000bf080074b0149950066081500100043880a8dab3c8002a08004430cbd5480c00839c4000608059ff0099a8803e1adc7c0040b300dc003008a4a3b00009c80300848f5f0000b4802608009f724eb308024080010f02786880b428dc8000060801949007c4c80161212780014080059303626080301106c0005e0269f4005a06237000e644f21c00b80801d6302c78480e02f045c0238080039708003b901a8ed024c,
  0x345a8004448d090007062697000ea045d2c0062080033b00e318801e0801f9d00676c801e08001cd014f20800a08002090121a4803e643130002e08001370986348036099497d000018802c08204d900053080462d138c02ca02f9d000c0080078d0688b0813e4097f4020a038640021603dbcc002a080025733cfc080440c5548000c069460001c08284b70005e8801a4b5d1c004009cc540020b34a0c00306e16dc00100376bc00500692140012593bd0000a0803d33002d9c800208029e90162e8804e08069010069a4802ab97338005408003fb080091d004781003c0860655000188803c0802921001a30800605f224021608016cf0085b88640080248500e0e8801a193d8c000a080042501ef30802408000c5028ed88054080050b08b6e0801a040d44001e1d8f3000ee0816d33001b0c8014114df4006408002ab00f7ec8002,
  0x1e6990004e0800d81007d7c8074456e3c00189c92cc00b40802fab0005d4804808072c700f68c80126f47c00042da28c4001e081d80f000380801e08009eb552194801607ff08003c08000c508004ff0268e1019a0adb4c00780803565001d9c82dc080064708009f7002645000c109a6c001e08533710000b0800a39e67c0006081dba300087080aa42109400540a82a402e2033d90002a721354001e0804d8d0004008076080f24100017480500801bd70a1e9480600cb794000a080040f06ace08096058074001819b1a400300345e4001e080dea7001d88802c0801247013b10800a0835e7900006c805a0d762800065a495c00260807ced009430802808021e908256081920800043488a3c8102a042f801802e9f98018e2c9b2400700821ae500072c831e256980003e0819259000194800608028d50018c8801e864de4002a080e639002af88028,
  0x351cc003e01dab800100802ce30011588030080006d080013d15e86900861411dc008a08014e3000d48802883eed8006608000ad08000e907710d00300800e8f3927cc804808990e9000054801208002dd00769880840803d0300a0e0821e157e34022c0807dfb00281480020800d010497f8801c080082700da7080540800b47038aa880241c78200044074c3800408877d800f0080286105ecc881340e6e10008408000e908000fb01a6c9009c60637000c00804adb005b90804039a83000ce08005170131b4800c08093c7004db4802e0803e65016140801e306b34014003d0ac0088080006508003ad03540d001208081c7003d50800808002a1027c4080340801163008f58801a6184340024023d7c035803b934002608008ad070220800a08002dd1ccc8c801808000d30677ac807e08016251616a08402080aefd000aa4802608000970c33b080100808af100a8908056137ec40004080bf3300027c80780803497000534807e,
  0x80059f0104b4830608001df27a610801e080015156b75c80040821f530000cc80183a08b400140800047058c9c800a0800067080025f0b106100020294ac001233a71800a60806283006dbc80cc02e0bc001408004fd0aedf4800a03532800060800a81385854802a08000f1038bf880181fa238003c0804903028770803008001cd01ad90803c080684501405880080813b8b001e2880781ffb58019c04e30000140804df9004b6880a808074b7000668830a080061706918c80780804aed010ecc80ae08615dd000048801208001b7032c1c808408047b10116f480500c5534003a3a52280126129b7c020c7782040064080194900b4fc80140800f43002c5c804202d4f0002e56d72c0002025e700016080006108002e304d0c50054080ab11000984801a195d580010080d9f700034880f8c11ea8003c08016a9005da0802205163c01dc15c0ec00601bbb04013e050e5800fa,
  0x802fc309ab10813008022e5002b50804807f44000260cb6cc003646c3b80034020d60003832587000580800017080001fc5700100c014118000cc0807ead0001f8802c130c10000a0807f1300504c8002080d45f001298802a0bc4f4003401b624002608000f10a81f0800a08552a100006c80ba0416e802f48a6c0001a00818d3100014081c005e8c001260dae5c001e0804d2f01b4f8803e0fa37c006a062958000e51952c002403b024003009820c00360802627002348801c38b80000f015bb20001408000b501d3a8801e08029ed00080c802808005fb00d0d4803e080914f008a1080b238700c002014275c0048686bfc0010792ffc00783525b4002c97334c004e08013f9002908803c03b2c000fa08032f301e9fc8012acbc7803c80b8e680280080c0470005e88006080bb3d00066c8038,
  0x812f01000208800a0800a57012f0c80180804735003c84800808039bf003244809408003d1007134801e032640006e9cbbac00ee1ed4b800382fcca800580804f8703a218801a6766e400240800cbb001afc806a0800a1f00b748808c2ea18001980801609014cb081389b866000a00806d99005fa080f8095b700016080dbeb00038480c208001cf03620080640806bbf013ae88012080187d000c54801e080006b05f538808a11ad8c001e080f48b001c9880c62607cc00de03174000c808004c101027080400804cf101a250805a0802bfd017d2480b40801aab13e4d48026080133719faf88034b0cb20001a080771b000d0c802a44f068006a08007376db69c80321116a001d802247000fe0390ec003608046a90004588090026cf800883a9308002008010690222b8805a0a544c001c080118300ec1c8084083e6ff00003c805a08137fb0028508080af35100420,
  0x1193f4002a92f31000360a208400b40204b400241d3db40078080c72d0001a480c80b2e94013602410801ca4b24ec02ee084c52f00005880f008000a308002571b13d9001615f50400620d5f2800160800599174864809852ef74005ab8b6e8000a0804a5d0147cc80664702f8005608ef6c00160318c0004808099cb0002708054080dff1001968802408353e70000c0802408022a3011e6880681ce088004c0815bd100177080aac7306c0028080a4ff0076d48198080106900540c801e02598000200710c00034454a28006c08001bb01950081b008000fb3d8de0802608055c9001e64805e17d5580024142cb000e40872a3900004882c6090734004802d6f400180bfefe7000004809a08017f51b54d8845808174ef000de88016431c7c001408303410003ec8060087c7c002446923400180800d6919cce4802a,
  0x8050c800da02254c00700800f4309e27482ee025b7801a4080046900336082a0080022d00a9e08006081f75d00164480260804d5101fcd880161993bc000208002f900f0f8803a0a89e400020987c03000020802a080a7150005e4800608089cf000a0080640800eb90037c880e0344b48004c08018e50c1b6080080728b000420800c5b04404480102eba44001239bad8003256c7f4003c08003d7a7d4cc80060801da5004d20802e08131b300092480cc080186700225c8030cac674003e08101a50058308150080371b04141082a01b89f0022e0e342c02e208012d1044350801e0311ec0022080264b106b90804e02315400480800cb50021248006080648d0031988006c368ac000608000a704e48080a41b5d08002e08112210034bc80080800fb3004f6c80240800cb3001f3480060800593011eb8803a033204000c06ec1c00c20ac8e80006080010d019d5c801c,
  0x5a3bb4004c174f0c002408547bb00003c801e0805ced00ade8800c164cd0008a1d0c7c0012162168007e0815e99000a2c8030d19b5c007ebe8360004a02572c001c3e1ffc00141aa3ec001e084070f000370805403bc780096080009d08008f901b91d00761279500078080062fa3b6c080300800d3d030a20803c565e78000e0804c61016c34804ca32924000e084e91f0000888088080110500c7388036080092b14802c805a022a280044080177700ac60801c080010f01c18880d20f69b402420802c93039100819c01e43801c404dfc0006039088001960802eb7000aa4803083e8b4001e08024b5024eb88020082c7490000688022080010d011e5c80e09353fc00160aace8004a05c4ac013041a3b4000809c4b4001e02b4f800900e45f8000408006c5020a60801e085f8c00f20800dcd0448408034,
  0x60b080052094af4700000c801a0c34f0006008001990807d08042080c347000f1480a0020f1c00f00801b2300be8c8032096668000c045cd000100945439000030800603207c00140800ef900ca24802408031d500157c80460805f5d0029b88032146eb4003a6d4550007220700c036819bdb4029e12e04001b2082724000c080109d0053d4800a08001b700ab90808602578c00a0086afed00009c800808003d70ab5d480120800af101cb10803408008ef0225a8803008d763f000078805c080018d869230804e0b273c002808167f900021c80201e0254002e08005b30077588024080013d08005810214e100141c43d8009608001617eaea4801c082c42300036c80269cb288015404b5a0004a01f7bc004e01d2d000280800313004b608030019c80004411e768027a0364bc03800805c0f008e5482ac0bda125000004801e0802bfd0b83f08006,
  0x1c68c004208001750145208086c8409400120c6a70000c0adfd8004cac2a80000e080a1fb00020c804208008530d06a0807e08000d30236e4800a273f90005608007c3009efc80301ac59c00240800059080011902d14d003a6285a8009208267310005a480c40a15bc04340800e4b298aec80302f1794005a080056500742080720ba304000c082d3eb000434802804e7bc008c05e88c001e9854c0001c08011e72c59f880b00806db7001d488322d83c540002c60760000c08107e70029c8804608003c7033354801489e564004608f808000e45139c000c0805fbd00035c801608010691c0b18802a0803d730239348036080037702e5d880069d6404001a080fe2f000118800c0800277db97d080100800b1506819080360800fe901d73c803008002f902871c82e808001850726cc84be1a877800ea02471c0028032ff40024080398b0008648002,
  0x80009504e844805a0ea968002e604c1400660801faf0102c080300873297000060802a080acf700567c800e081d12b000110803c080671300dc188028029b3800561f26740016172890000c3990a800560f6f2c00702d060c000c08251d1000084807e28000056ebfc880b6082affb00023c83c608013451282a0843808012c118d550800633d60c0126301b58000401eab00042080110b007be480180819939000aec804e096000000e02a1240054081b6a100097c80160818f9b0000f080543129a800260e4b5c002808018f507980c802a0da508001208006410049bc804808002cf009b7c802408133c30013ec80300829a0700009c802c08011d700271c8028667e3c003e0f2df800c425e090061a0801ca3001a8c801e03d300001608001e70dd4cc8050a7c51c00a05762ac001808000e974d5dc806633a7e801e0080083f002328802a,
  0x8001df3f5944801808019db067cc48030326744001609dd4d900001880d80800017107778817008006d3005138810008002c5043cf8802408004c1020d00805a0475a40044080227300089c800c080b00500085c80660c3ca0001c70e978014012798800220d8c2405ea08116f30000d0801e35b684001801d41c0016080006d05d0a880322f255c001c0c912c003008001cfcb31e4800808005031c29d48022241b78002a08024dd01793480060363a800480800b8d0353e8803208003d108a26c80162eac5800500811cbd00149881b60801ec70016dc80100808d37007a4c800c25a6ac005a080051700d110800e0802b1302635c804608009a3001fc8802402c4c0000e67dac4001c03a4dc001e0801ae3001a70801e0ddc94002408016e500186c80980c004403a00c4a64001ac3c4a801f00808eb1006018825813bf7800501337d800de,
  0xbe2e7c0170080a693000cac816e145fd0015c3272680088bafc180042080280700c12c801a080003b0800503041c3100ea0f646c003003317c00420801b410397b8801612762c0086080254b0072a0803a08044c9010c2c800c0801aa7006bf4808c08001f711dca4803a038b680008080015b06ac48800a038004000e080ca69009508806a0801159001554803604be58018eab293c002808018e515cc9c80020276e80010bce6980110080487903bbd88010080144d11062880ba08124ab001dac8018080103d00318c854c080007f01eabc8024028f8c004a869420005a115fcc001c08023d51129748032025250003a0809ba7001824801e080006d21fde0801e080408704ba8c8098bfa8a400100800dd3010fd480502bc9940078280b94000a08012b90abed08002080029361399c804003099c0038aed63400720800a39119ae8803c09ab6910000208006,
  0x1d6180046080135d004dc480d4569df403e401a5f4000a6a588800260539840010a7bb8400b00805a850172b480d602c4f001b2087e57b00004481500256e400bad7e44800300808321006038805262d84c002c08003f5007f04802808054fd000aa4803003765c0006080b37d0016208066245cac000c42d674003e6243400064080229f000a98801e0feba4004245d2d80048092688005c0801337004b70843c5915e8012e05189c019c03491400148510cc006a2873e8000c083eb850000f080200802a55001ff0801c0803b71026c28800e019a440018080664d00e17480be087f0e7000030828417a0f8001e3f2e04001c299d84000e080015d6ae638800a080027714d1d48008175eac0094c6000c000c08e14c00020800551004550803a12ec7c006008e8fff0000248048,
  0x800ad9002f1880a83e1db800301bbff8002408023b112dbe08022080046389ff048066080011b065130800e080e19700255480400a77cc003e080b32d0031d880c00800805d1af0880d01a7e5800180f18780038803608003443725000bc080f7090002f88118311c5801ec08083d5001110800c08869800080806fa301b47880840360a0003c0803ffd0020c8801e08045c700cab4801c08183b9000b4c80600800c2f00f684802001a20c001859812c00d6d3fc08050669944c001cc7f554003004ae5c00200803aeb01c604808a0b8f6000700800d4f004d40801409c9e8002a0802f450032d48102033640001263115400ac037824005c54512c001e08000891281b08004080003b08001511277e9400205835400d6080aed1000648803808008ef0058e8800a08003730cddac804408006f7b3698c8016080016f01ed208072507d440062,
  0x80082300fe7c801e0800bfb0e7fc08012080087129d72c804e753300005a15b2a4000c08024b5000c6c801e0fa938000208306310000a480300fc56c00cc080119b000cac8280081131d000114804e0f86a00012080009516aae48030047b8c006847a51400e40802b8d009e5c800a0800d8765883080da08107d1001c7c80182f1ba400d27bd08803c00a226800f00f344800820800a9304f41c800215cbc0000a08337870000548030164364007e08001cf4311308066080038f01a43c806c080195100800480323b6978002a080094d0026d48012080dd530003b0807e0805e07015e9c80100800277248ed4805404eaec0054091b24003e082368d0004888078080e6bd0052a8800a0623040134432ab400701a04b400a2080354102323885343a8990009004113000560765a400940807151000f0c80140529dc000a330b4001f4,
  0x87d070002a0ff644006a0816a41000a68804a08006d30b7e14801e080939700dc88801208dd821000014805a08024a10109a0803608062d500fdc48004620c940048c0248400800800ce5063b4480b81141140030034b0c001210000ad1765c8802c0a5d30002a03b5fc005e080015b09798081920800bf50380f48002080944b002438807606d4ac005a080b71300070880fc03f24000020800133010ab480120352a8002818811800960802d3b0b2a94804e08023c9012480802a59dbc4008c6b0414008808004bd00cc6c802008018e5006d9c800a080008b34adf08050080083f01d470812625609400ae0800d3f009e688282d3ce1c00468c0118003e0802d4300ac3480e417337400ac08310c006208011c501d308832213ff8c004808123370001bc80c208000e509c26080160842da300029480840804f49001104801a2e8b3800040800035361770805a,
  0x8005b3013bb48044080149f00842c805a08011fb00758880048a7560001e080a10b00036c80260aef3800360a3054006a0bf6580018080019902e6388044080025f054520808e04647c02ae1ee2b8022e082f9cf0004e480a208002d700a7f88052080023b00867c8002080069d00cce0801c38869800920424e4002a080376100f550802254b0f400440c02355000004821c56338c000a0805fe70007c8800808001f3007508800a0800d4f01a34c800e0499b8000a080c277004d7c80b0080158300580c8036080023b066658801c039fc00066080b11d00033c801a0800107061e4080363e4634001e08000fb020d38804c08002690a9b008066026dfc00ba08003d706e940800c080f56b0039a8822e0801a5100177c8432080018d08003f10102d900a813c518000e080a0010006d4804c348ce4002c04a53c001c2237f4008c080146b028f0c800609421000544f14e8006c,
  0x639bf80028342c78000e080fd55000254809c084ff930000ec80d808001195772a4814e0841ba300037881460a1aed100001480d679ff800104213448013e0803ebf001394818c08003fd00c7f4800c082fdd30001cc803ab62698002c0800355528700800a10d94c001a080535d0183688222080174100b1f4805853bcd4004811c9f4004a0803c650099a080220eddd400242d11c4001e610de8000691194c00180b71d4003c057f840068080320904ff64828008017cb0011ac80c01ef5c400b00808cdd00152c8022080350903c1b0803808008cb06a54080580800c6d0072908018080008b08000e90412e1004e0840fc700003c805a08025730145508050164d100238c16f80001835fcd0001a080f5210013cc802e0800751007ec08014573b9800040d16d0004a0800a7b001b2c804206f548004808000e30e6a28801e0803a5b0060f4805e2d88500006,
  0x804b070021e08064b11b78002a04248c03ce08007e100ace88058383d48003e95c62400b208010510289c880aa19226c000c080629f00043c807c35b9ec00ce081ba8003c0815e0b002d20800a0801efd0eb2b4803c08001c108002bd061aad00380800bdd0941248004084c90300024c805a49c8180132206a0c018e08050710081c88034080014b2e4a00800815d7b00004080364d001e48801a080267b0436dc810614971800540800a97001b008092080139102d79482c80800e7500822c812e09b76a900001081c0254670008c080047f44ce58804e555f8c001808104cb001cc4800a68f98800260800c7300d5a480340801fd3001cec8018081304b0000cc808408011270030848014b1efcc012a186390015608002f527296480ea6a9290004e080035b27e88c803c01d4e40014426a7c005a0ca220000608020fb0080e4803469ac44003c081b5650003848086,
  0x2b7b4001e027fb0000120800e1700176c801608000b531a790800208b17db00002c80460322e0003c0800a21071da880840467a00078080015b080015d192ed100500806c67000d108004080283f002358802408031a9000540809008009710053a0802461a478001a08742ff000154824c081cc790009dc801808284e10002ec808810ec9c0036353a60002601b8b400640809517000c6c802c1a04d4000408016b5001ecc80480705e4004a08035dd00f8a881986c543801540800061430fb080663b60f4003c08004a91885d4801802c88c0066080076d0bc6108020ad947000b20734c4009050ca0c00120806dc10002b880081290080208086538006208302ad000674808e01c368001e04e78c006c080087127567c8002310d30003a7cd0ac02fc04ba54002a08001e70077f0804c08005d109b4d880440d3d30002a08052130216ec804e,
  0xc916c0036776db00004080534500328880188cb8180024080c10004808000716dcfe08012609aa4002008004a900977c80220d486800626cc464006a08008bd01bba0800c1a7a98008a085458100006c82ca5698e0035aa06a7c00480799bc00e40816cbb0007bc80121203f000320d50dc000c080348b0235dc801e08011c3006fb880180c920800760802a8b002f64803e0800c5b4010e0802408001c9080022300be7900586d57c8003e114f2c001c081efdf000084802c08002ab01da8c811aca5ef800280800949001f088080080032b036ec88076058f5c00080c739c003c14d104001808006a1008c6c80a03af97400c60b4ac801f408002bd047540801c080363b020988802c0801faf00bcf0803a10ece40048080655300951c814c08035ef0187dc804e0cc2f802c20263ac00b64d26780036826f64016e,
  0x12cd6c000608043e10016d8808a47d7640042566d8000040982461000018807a1e7694016c080413f033d5c810e080002908002b31ffe31050073381000ba0804087055e04804209da080012087ae5d000034800c080022d441d948016080bd950002108002085009f0001dc803c080649f000a0c801c027a2c000ca2570c00180869c370000e48038081022300025c80303e4a9c0010080c21100045c8018080203300282c80500890d4001c0808837000e4c806804d20400d207b2f8000a020d5400260c31e800ba0801421021ed480a00b69dc00181d2f8c00960800d010024a880020800a85b269cc817208010e746a85081be0d4ef40336027398013e080868700553c81020840e850004788004080176326a000806634dfc40006437808000c2179500044144718003088d96801863592ac005e08005fb0143a0800875e9f0005a,
  0x33750c00780a29cc00868f0ad0001c0516d8002a080071f0079ec800609ab780014083ec1d0001908016248fac006e2127680142d6056c03ba023fd0008408039ef00043880440e37800018116ff0004c08017091f0278800e081a357000194803408056ad01cbb48006082ed80008dbfa5800100800115102c18801a0706ac008401a4ec006c13e674000a0807735000870800e24aebc002e08276df000078801ebcf4e4000e081ffcf001100801e05986400060800cb5006ba880f001e4880586080660700aaf4809c5af30c00c008004550ba95480560800b030c2908805a08010f1100e7480161092a8002a04fd64003008037f30080ac80b40c2cf4002a08001a3050f588002080060703350c802e26ad68001401adb000720848e11000074804e08004cd03d61080a208063c501472c8004b751cc0050,
  0xb1dbc003c0f50ac00720800b1b03984080d8083aadb00009080022d0c94003401de4400321a68c000fc02eca80042080006d0208b4800a08004ffd817108026080928d00c6a4804808000a70965b48148742a040194080a60d0011fc8426038e900072081d5210000d48022409ff8003820e80800d20be5ae7000004800418b0ac007e2baa90001808018ad00a3e080ce080152b000e6c802202da80005c1c1e18000408000252472c08014084cebb00015880100806ac9009708801a24edac0012080163d0066e0809a0eca0c007e027f9000380fb7800040024c000018063990009c080008b0800449040a5900720812f9b0006e480e60ffff8001617b89c00a80320f4018c082c5d90006fc8338086bf450001b4800c02275c005a0800595044258802433ca70001c02b1b8003e0804283043e04801608016150091b08012,
  0x1492ec0072130a400020160900026a8a8b9c022e0800d810b45f080529f8964017a080008908000e94b8869025a058ff40034080e03500372c80ae159540007a075cec0076059220000608025b10011dc800e08027c10775b880222ff55c0008879a4c000a0800c5b246210800c0237780078080388f00067880080800185090998800c0802ecd000f2080524bd53c004a68843800040ad76000080890323000050800a1721040012081b8650003a8807ab636cc024c854d1c0010dbbe440012081662b0001988008081c369000578803c0c88c000a812df7000e20896623000024809208003970e15788022080c23f0019bc801807091400721801b001c4108098005e08002f906e1e48002bea488036a0802c7700243c80f66d3a58000e2b2db40060042554001c08008bf002dfc801a3c0ce00022,
  0x36d66400843d2494000c64f8f40064080019977dcb480200800eb9002794805858c254009e8e8190001c20e0c8000e055a6c0030080043f077bdc80e885863c016a0c5ee8009c1f72a0006c345c5800280800a67005fb8800208000d3080015d0203b500840800869015b8c80060800b990036a0836cd16c78018c082bd1b0009b0800423c35800120801169076ca4801e05572800201e98980006adfc8c00161877d000123225e40054117dec00600800e75004fec8032060fe000d20802ddf0212b4809644809000ee08122f9000a5c80c20800c6d00aa30817a08001b12484d4812697003000a6bc84dc002c0da55400280804b0700066c804e08026b3040da080243ea2280042080499700741c800808187af001184808a3838d0001808055c9009dc0809408784b100004880600807603000fa8803e08069c10062d4801c,
  0x802db50008e8804a26bf3c003a08001b1bd471080444a9458008e080015115fbdc80080804f85002314802802754c006c08011a1001e848060206b5c012808169fd002e7c806c08001b10618c4801e5c1650002408b1cc500009880f608003b301df9c80180803ae1005e7c8064080019101c89c8194078c3403e80801c810139bc80241cc2b40054080024b00f9cc8084292f5c00860841c51000128803a4381ec01520d2af000280806a7b003a20805a08001cd02cb8c805030668c002a039d88004c0d9860000c02dac800020304ac0046080079d151ab880500f39b800c02323d8002213bcb4001e080021d010308805c14a0a000820806c5b002454816a1b59a800420c4953100000481540800b9b12969c80960800f0d00ff9082700885e0b000090803c08ed167000018803e0398bc002e01f68001e01172400090080017507f7a0800e,
  0x8001f7d9353c80686f092c019808a0f402ee0811bdf002d808052058e0c00060805c050008708050539cb0012c0819cb1000a288126080060d0026ec81667eb7c00006030a8c00ba892bc000549a8e58000203064c003a08000e92d3060801a0929e40006463160004e080227500a8dc80ac0800445005ba4801e180ab0004808004fd41c460811007d600021602b7bc030c058844010e0800dc700ac6080c4080132d038e3880560d61b4001e07751000280800b8d012a2080e40cf10800383d0b88000a08005815704ec803808127fd00026c802808006a33a2f3c8050095f9c001c080741501c68c801e080007f096840801a2dcc2c0006036880000c080008b0678288058035958006e06e6cc007c080354100545480540863ead00024c80c005508c02f0080078d8c57cc8226202230000208211ed000d4c806a,
  0x8016f70a9ddc80500806bff0005e4840208004bd0033a0809c08000b308005a7024db9001e0cc84190000048006080147500c760805a080059f00c27480280859bc006e08003fb01630080ca0b2dac001e080041b02b1d080301a8dd0003c0ccc1800480c73c8000c080479900fb70803c080708d019e78801a2f5184005e0801fe1005c888018082fa5b000a988006355dac014a0800e2705ec388006052fbc00500808eeb00026c803a08055b70054a88002080068500229c805e01e978001204cb9c009815cca401b6046b88016e08278d7000904819e08105670001c084e0080016108002090b81010004abfdf800180a6ea8001a023054001c08004a305c04c80621ac458005a08480a70002448018080157d0018f4803a08552d30000c0800c080067f2a17888036081215700381c800c025ddc007808004c1005dfc801201d0d0001407ecb8009008034810006988070066c480006,
  0x4ae224003613df40002c278348003c0eb9d0003017ae30003c080188f06c638803a080c3e9000f54801818f6e4003008014bd04a4fc807803017400d40800e5d00280c810c083fa9100003c800e29198802ca57937c003404e08400aa1626c8000c01af600070100000d1f2180801a08811c1000104804809c687f00001c80520e7228003c160aa00036066e3400d45905c404aa0800377036a488018080041b03cba8801002c1d800300486d8003e03667c002e095010001808079af015d8080360800125080013901317d0048080094d08d50480c801f48c004636193801560800b2d002f3480b601fd90020e080042777301c800e051878000a081be650000cc80442bb794000a0800e21009c788026081276d000424800a080177b09a8a880021204dc0052080b52d0020a0804a080290505a914819c0800c8302fc4c8048,
  0x8003730800377014d21004808008516d517080305ff2d0000a080009d01cc1480da0800397b60d58801808006c51f398880640803fe90009f08008080083301a0e08016080565f0010bc802a080006b08001cd13ad61003c080010f939d6880c209bf6c000c064a8c003608017f500332080060801c810024f4809a080026b006f60847a0213cc042801cfb40054080d95700796c800c08201b300008c8022080bb27000c188078080428500088880300800373005bc88032168ee4002a080025712a910805803e6a00044027308000c08001911f49c080060cc0dc001835a98c00469abc48003c02d18000063a84a40054219414000c080ad45000c9c801e743658003208338770005e48006081393f0002a88004128d00004a0aa66c05323580c8018c0803599000810804a08001c10105148010080149f15d73481760806df7009bb08142081e8bd0000b4805404ddfc00320802c0901c3c0800a,
  0xdb9d90004e08010f323b1d4804c0809539009294803247b6b8007e08007e1006c5c80907afdd400120dc6e8001c0800013080028d9de901005408004cd021c18802c382400000c08001a53494c8803a080cdd30006b4801851459c000625261800547ee4f0001a08064f100232c80700803c2900245480f87e60dc0066080003508000e32fbac100ee20070c0074019d24044a128078020408c91ab000020800606a72c0028080007f08001fd1081ed001a08005a719e0b08046037d34002aabf8d00056080011908001f702be15008208028d5025a40804808043f90179d0803602e2cc003008045bb00a7f4804807026c003c0801bef016d04803608000675b0cb08020470f90000a08011ef000ec480a8085a30b00005481b208006bb8d6a7884cc5147d000142a2d0800b80800815023d78801a08728e30001cc8004080015b99552c8018080008302e0bc800c082bae90001a4806c08030230004bc803e,
  0xd18cc004008000bf08001bb01a455009c875c0400260a00def000010802808001f300d80080300c846000200d8020004e080d4950076ac800a0800443006090801e0805d4001405125c002808002e3aadf0c80360803ae5005d30804208050ef0131dc805c1188bc002808002e705951480740b3f3c02984e897c02ee12b31000060813d330007ec805408026c302679c80840800e3b00b9ac80b408004a3041f04802601aba000760802bbd005fdc802608002b30055888084020620004e08097b7000b44807e080ae05003ad8801202e15401ae0803bd7049f3880260801c190053848004080da5d003abc80740800641008aac80961207a000460b17ec0030080243d00066c8014080e17f00023c804c0800925003aa480600c5ea4000e0239a8002850cb0800ae0800565012f54802020e16c03e8080dd53006504821c08001df3582848002080060d0041208060220c600048,
  0xd05eec000408128d50002dc80324034200010080092f00c180801a0801a3f0a07448048bc9f54002e0801a690139e080500803509013840802425559800fa0e073c000e8f75180060932fa80198117338008e6caf14009e0368e0003403d63800260f2914006608064270053e080a837a530036c0849b0700003880d29c77a4004603118800180b8a58002a53196c007407a77402340800a1303bbf48028080009504b5ac80180825a0f0004a4801e08009a900c4388006081b0dd00041480060466e000320800c1122efd4800a0802d4908f0e8803204220c009a080170903153080541da5b8010e61ce3c00480ed7740012b8e0a8005a08001f30121a4800e09dcf33000008800c080622101ef1080b87479c00048080016703aa70812208000713eef5482aa0f832802b4029b1002d60803e770454fc8018,
  0x88944018c79bd1400a4080254f002d9481d408003d71d38f4809c081e4db0009bc80700809d9f0001a480ae09e1cfd00001880180a9338003c0604b000868704cc007e080328d049988801e625c24004202918800a6055e9c002a08000fb080033b017cb900260657340324080316d0007b4809c08003fd01b724800408003970161f4800608004fd04fd58806c296430002405e4b8006c056f70000208023f309a3f4804002ae64005c28f424002a080004f06d7c0803a08066b901127480508c8fac00ee049b3000f008009250fd8f0802008008ef00307080360eddf400362b5d58004c14fc400096080122300ab6c81140676ec021c0800283080029505553d02d008014212369dc80320800d8d02c51080cc56ba78002e0947dc000225404800460de32400080801b3108f624806caf2f7c005e08005c90cb448800c082ee250003908032,
  0xa717bc002a08001df00cb888086075f040004083bff30000fc801433ce54006c080044f012a34801e085e87d00002880b208004cf00d44c808408010bb028a64800c161e14004406465400160800a61002af0803805f48001a861a9d000aa0802c2300066480f60c31300586192a7400380804eb30261d4804c03ef64002c0d831c007c26373c006c086ab6500003c80020815133000310808a025c2400040800757057d2c80960e1a68000801f618000c080a2950010c0805e090ca990000548006719c2800240800139080017500be51004a680194004e08002e303230080482da450010c08080ab000af8804e0814ed500218480322bf9a80036080090700273480040e3b8c005c0834d4d00008c801e08000c50800283078af1012a080050b0072fc80c80800a577b3b8c816c4e302400020807f870003b08010080021d0a61d0800c08005ad0186d8805c080028d0805408046,
  0x645b4004a0837a89000268800608058c102f7c4802a879608000c693a0007380d8bf0001c0dc1b8001808037f7002fe8801e3feff4001208000df082158800811000800280801ab1101f58806e0800e7500ba0480f0081f3bb000c1c8016080036dc649808074290db800240801529002770804c0804031001e78805a01dc7c002a056490001e080253100885c80020a5604b00001080180800133080014b0455c100040817689002718800c05d12000aa05762c0088080235105132480262e055000160800269120264806208025f909ab80805208005d504455c80540852240030066ccc0030092784005460bed4001e285450016e0800a39006d74846e037428011c08b09dd0000208004d92cd8004808032c903d2d880240801ae315fcc08102080358100057c801a080025f05e05880b408006a30072e08012019aa4007e11f60000480bbd500052,
  0x802bf907f3d4801e0801f4b02a8888050085c2db0001588196080013947280c8072080071f02efc8816a47176c0096080013d01a498810008002390ac1e881f40fe65002ac10a8a8003aa6c7340024080085d00f1d4803e0800af3002120802201fb3c000808008290396c480524a98080006080059f007ecc800e0800dc901eac080c601f27c006a0806073012ea08014037588002808004c75af91880840807aed0050a08080080049d04de6080dc081de130001f88042082dad300009c805604b398008408003fdcf4d90806a02d7ec02fca59eb4018c20baec016003663c007208001b1080051701b31900360ca554001a02bad80058080491901534880f205957c002408090b900af3c8064080032941e68c800c080040f04a6f480443fe42c00160800cfb0030a881560804a570012248018318fcc003e83db00007261edf400060808b21000410803c08444590000c88046,
  0x80048105661880720e0a64009608027e3000e4880f00800b3f05ffa8824a083a3030000cc80b6080008901f01880222c0eec00082027d400302e5824000c08079af0101cc8196080007f08001af02d091030e2546bc00ae08005ad336a188102080619d0002ec801e14d8480048036278001008000974e6fd8801e099354000c0802f27028c74801208001df087a50805008020690455b08040027bd000300800373009e10800c0aa808003c08010b100132080140803fcd00bf78800a108b9400300a641db00000c801a0a28275000010803404ff3801ac02005001ec080063d0050c8835405b85002c206a79400364ca820000c08007d300ad88801808004a90403c8803208005bf47186c807e02ac2800768aecf4003008032ed008a0c803208ad9b100002880580805441002448800c348000000e0803d190044cc801e41ef7800580e50f80012309b340048,
  0xf7990000a080028308002cf01a52d003e5263600010082dba70001808018111bd002d808000299a3c60c19208001c100868c801c0443f4000e08083e70014f8801003a63800020800737238d6c800c1c5c5c001008006c500a8fc80441ceeb400c408014990144b48044ccd2bc002e08269d1000498808408000b5d0a61082d008000f13725d08318080004308a300809208133bd0034b48010b1eb5c00181eccb4001e861c90005c02d3980012d3e9bc008802ae4c02ae792728002a920d9400b201c890008008004a300ee90800a022794000e898220001e080644900a66c800c251d14002e023550005c03ff3800a80813d93000cf8807608084f100c93c835408008a500a79480cc02dd74000806740c003a0332e800360987e400ae080f0c50034508048081a9530005a0800808011d7002270807e080134900115c80ae,
  0x8001336dfc448002037bf8003005918800122e5bbc000a0301b000080802c350005608016080f8650006cc803e080ca550009b8800a0350dc00300802113006e648110080032905cb7c808e0800095078b58801a10aaf4001c080037301353c800207ab48001e080427d0282bc8036080dccf003790811e039e7c018e080037103489884f0086767b0000488060080069d00f8b88050036148006608070a5012d54802860354c00020800097019da8802a080b8b700016c806008d9f6d000014802808003710d2654803e08002390fa29880dc1bf36000e6080c3670003a4804e0a1a68002808008c3020b98802a08045a3005b44802a246d80001e261b4c000e07a1c8003c0815c9500029080048ad128000608599150001bc80560306d00028146b2000d894fe30003e0bae5fb000004817e056958027226b3e400ca080019100b10081860306b40062,
  0x8002a11979448030360db400161d17c80030029988003c6892800050083cead00022080a09dea2000f0080007f068ac080440971ccd000028800c080629f0003e0802e0800a7f0a5a44801a0d23d0007e080009d08001d31159cd0016207d38027e51322c00042f190c0030082604500008480120801051057c6080180872d9d0001b080180800fd900b5808036080876b0001ec811033739c03b41a61bc008401c57c001c0584dc003c1a472c0038c6439c0054085ecd9000094800a0d36c8001a0800fa723ae8c808e0807de90004388002080f74f002c14804c08012b50024e4800c080055d024f5480721344c00024cf79980096082f12b000474800e3a513000049659b8017c0c51b001d80801993007080817a0807e550009fc82407622f403ec01d3fc007008005cf21d02c802a0801a4d01140080240800071028998802c0980965000020800a,
  0x150fb80072c01ab40024080037701f57c810c08001d3080089f009f550258080050900621c801a0802a6d000a9080360c508c008203a920000e080329f033664801208005e7626560806c4d44e800220ed144007804f19401c409dacc01c872ee940102080296900189880063f74cc00cc080930b0003c480220803a4b015a50812001b5d000260800b6f00223c802e026628008008018ad0019188006080128f010d148010080be0900039c801e080013d014100801e45c69c0030081014b0004bc802610542800d008077ad000eb881820247cc022e080013d4a92d8801642858c0042080001f092a188084080093500252080060803983002e74806602afa8002c080d21f004270801e0cb4f4046e081e97300015880460802a730051fc8018162b04008c06255400106b4d8c0042080b32d0002a0800604a6640050080796700b98c8090056a640078,
  0x801a0500479c801c625d7c00c00800e0900ad94808c1dd19c005821fffc00020800137a71640802e0b6cf4007892ea1c0002080184300d7f0807808005291f1a8080c0080f5d100080080120b15bc00120871c39000158800a05796c000230ce60007c02c41800300c9918003808006cd002b78800c0800c5b328840803a08000a3149244803e4350d000840803a79000778800c08001b1009e908028251be0004a08473f500003481f6080092b77c220837e04074c031e0864b4d0000a8802608f0d4003a03b658002c0800f0705ea3080600262d00064080044949e318800267ad2c000c082c9db000134801001c92c0032080276b00564880ae09c7e4001005a51c0048091014003e0801549011420801e0800167080019100a935003a350070000c08019fd0880c88080332908001608001cf8748cc800829cad400220815f3d00031880b0,
  0x811225002cb8806c3bd210000eb0ac9400242a182c001208a25ed000068801639939c002a85fe7800800858c3100011880d2080892300215c80125eeb8000100800623043920805a054fb400120809815001638801a08003710266cc80f462ab7c003e40d51001da38efc400724e672800e24ab2cc0048080d2bf004a4c8198084deb70000e4800e0802e39025ce8800a081167d000f6c80f20819d590004c080ee73a88c03360248b800ba063aec00301e33fc018021eb140002081b0e30002208018080040f00ecb0802a0800067080029512468500282613e4002c0800335025d2c801e03cea8001e05249c00ae0801a87002fe080100a4e800008080521b00b390800c085799b0001d8806002799800d20801ad71e850c856e022b78002a4506e4001208000290800281425d61006808024bb002b10801e08d13b100004c809408017f500273c8014,
  0x8011150041a4804c12a85400081db7a4002e08006bbc08f88801e061464001208007f70f2898802a0807e71000804801815699c0078d3922402ea0800bcb1ba570815c1a0e8802a6783fac00de08004ff020a508028080023b1b3180801e08099470037bc8012085020002a080121d006abc80141699fc001608117f7000a088012080177b00e52c804208012471f5a508078080471700ba60803e5ed9a4005224abc0004e08000fb080010f0454d500080804643000a54805e08003970171188032081d61d0011848048080015108002d7061ccd00245bd90c00280800f4706a11c807208059e30043c8805a202734001408047dd02720c80be0781b001e80818c001c0080663b0003c080180a5d5005cc08001e76f66f88006080771d0014a4803a02d288000208051890042c4804608014b107e43880ba0800709006b1c800c08004d544559c8008066094001c0801f3903c324802c08016c3005534800a,
  0x800ed101d3948018080139d15fe1c803208041f90098c88036080292103a81c80c005a17c003002146400f4a0472401521077a000125a6a9c002e0aa6a00054080092f0d91b88098137f680070024b28004e02798401f20dda78062c0800191010f708006b2761400060378e8000a08014e701c5fc80080800de700af0c800a084031900018080541efa980042136cec000e09ce380010092778000cb8dd000044080310304e89880060808aa300746c801806388c0084236e64006c05e7e4005e02352000320b2dfc000a03c408006c0692d0017014ea90009a022cd4006e027be0015609f874009c113e9c0316080002b080013d1c0a71002a0816bcb0001bc81280800053037e5c809c080a5770003dc8120080112d003ddc80ac1061c40026080011b01ea30801e1d2994000c,
  0x8011e7020ba8802e08000c5080024101b8dd00300296f400fe08076f1001420804808039fb005a1080be081807300015c810e08002f516f75880180852c9f000108802c08032f9000bb0800608378a10006dc80360800bcf00626884c602a45c006e0cdb7000229e865c00ae0804adb01af7080385593c000460800b1500498c800c08006791362e480500806a8d0008d480300800ffb001804801808002812e49d4805a0361e8002a6e1c4c001ed4da58003c080952700197080040800407019e18800202632c0016c84f7801a40800455006c30801253030400fc063b0402a011abdc003804be9c00b8083020300006c817c1db9ac02b61340d00200169f900012be345c0010080028300f0e4805a5edb6800080801d7b006188800c08004b1011e10801c080006b024078800808554b90002a880160803c5300975c806e01d6e0003c0800829091dd8808808a37170000188066,
  0x8000bf0ad3b88048080541300112883bc0823c570006d08006646864003608004cf003608800c08013d50019a08040080049d00a3e08030083bd8900030080780809113004d1081d408000b3080048102992902000a02b800700800abd006f4880080807e7d013f28808424f670002408257090007a8805a29359c0004209994004a08001a34bacb8802a0d0bc40028565a0400440afa74002e08023dd002610803808001f3055960801208023f9000e6c800c06ff7c0070404acc004e080099b003f48803e08028c1000b9c802a0800c89001a38801c0367200048022f50001a080062b004e5c805808004550307bc81100810ec0070071904008008006cd145a148568138cb400600801b41000b0480bc05a5fc00ba17051000d603501c003208da25100002080163685bc00309fd52400b0080040901dbcc80100858be30001a4803e080d51f0001488052080240b04f284806e,
  0x800283022c8083d408006a1289ac881ae080013d00c264800638000038554d0c09608003590a0e9c80020807f4b00b0c0800a05de4c00300800a6f00bf7c8018097583500002480545a4644000e0800a39013388807808098050028b8800a08002510065c4806008028510431f4804209cff000c60802ea300b6dc800809ed2c001646bfd800140800821016d20804e080a7d10002bc800c1f498c001202519800a82ab938000c080022d6eb9a0803c079748001cd073100048080006b080016107e72101c407bdd802a6086285100006480b205fa48001e8f904c0038037fe40010048d8c00c002838c00d403116c014e3f6b88002a0a92540032080033b00f320801208003590074bc8018daaf4c0024080011b039c1c80a02dcc0c009608092c500aba880986ced28004835dc58007008031f702abb8803c0802969002b8081202d234000e4,
  0x1c5b1800580252a800205a38780024080048b0c83c080549652180028080b6b3000138801208001a367a5a480660800593067de8805a2cda2c001a08001bb07bbb08052d9dc4c006033d4c4000e3461f0003a080030534cfec8002d4f7b8001e080092506ce8c806408003fb003894806e5e67680082b189040084080476f00c654808c0829677000c8c832e080002b3fc19883f60805b6700cdd4802608435a90000a08096c75c2c0004080006d1996d4803808006b90191a4809a029e38002408000430459c08002cbe22c00120802b4b000758801808001e700a9788036b3d1640006282bb0000a08001eb19656c804e0dac40002608007e10033a4801e1e2be80040080016116561880140a9ed0001c080159b0021d8803e06545c0010080c349001464808c080a021001004814a08006790c341080e4024cf800720801f4b0145cc80ba08030bf0259f08178,
  0x1e7ac0076180000585fb4880306faf38001a080085d001dbc801e08003370a1008801c081522d0016e0800608001fd007d1c801e0ed798005c08028df04cae0800c0801b05000e18805a093164003a08001190800683014461003208073030099d4808208005fb0721c8849a0815ef900089c809a08017e9009b70811608071950184fc81ea0800925002a3080f808013af1420608016138d8c0002985330000ac80f1c002a0811c030038888014295fa0001e449d5c00bac4847000482df1a000482cbc70007c0fbf280002080a2d100e524801808166af00046c8022127da0001808005d5003e10802408009e37e56b880380801709064f48800a08007db002b14809008b428700008480de08b12db00007880b6080799100020c801c0800abd007cec83b40802a8301c3d4833e0803853038480803663c85c00645e71b400ec06f0dc000c080040f0105f4802a08011a7007c78801e0d40a4002a,
  0x83c2110005148004d3907400321b55280010120a98003608007bb82464c800e08c2d91000070808e28887c00a411482c028808005dbbbf8ec82a40360b4001401d5b4002a080096b00291881ce0312dc00a256f3680046080016700c54c800e08001c100a5b0816245ddbc004e142670002801a040001e12eae4005029048c000c08ac1c0052080a1ab00022880060838f8d0002948026021a10007c0287880066080010d08001c91bad35008c08b46d700001c807c08081430004a480ae080257300066080480800e6b39ea30804e08034010776ac80620cb4d0005e080023b0c072c803c06419400d20803a63000b28830c021540044c0418b8000608062650075448072d0475800121a2c7c00661b6ba80012041b4c001c0800f25017f34803c0801b550015548012084c2dd000330801a46d1bc001c0800419037be480c8,
  0x802cad055d0480081f56d40034082258b0006b4807e60a60800360801163225abc8006080035903eee080e6080005904c9dc802208001c1059730801e0ad70c000608001af00a398800c83e830006608636df0000fc803c085660f00008480427bee6800267f7fd4007808000b501ae6c80840800f290671748012080664701a78080600803979000440803c080092b080098f001aa9001e180a0c016634194001500802ce9000c60855ea11f9c000c0801e2f007a348008045eec00661fda70001221ca2400662afa0000240d5f98003a08593650000fc8090080146f1903a4800201ab60018602dde4004e562618003cd98800001602f0ac0056080019101c8b8800c0817549000d30801249cdfc000c08031f700121c8012083784700037080400847873000330804208000c101782c813e080229d02295080200a5b90000c19008800520800c9d0200648038,
  0x80052f021680801808004a9026b708024947368003408002830187e0802634dc74000c08003350405c481180800595010eb4806268b2c8004603b15400380800151080018d00c5a5006c0edff400640802dd3001f148470088c92f00001c801e08046df0006b0821685cfcc0120205d3c00040976b0700000c803c414264002608039cd01d2a8801008006fd3642188006080049d0035c480720becc80006085be4001a08fc7eb000028808208ab27700003c800c0539dc002608240d9000460807608273af00053481c40807075005564805e0916d71000030801a080220900b89c8016080020903c270801208008ad001fa4800201f1780034080149f0da8808050081ea570001a0815aae07a4000e08113bd0001f080061a00a40082035700020613c33c03f4080253103f26480080800e7d00f0bc807c5ad65c000c40aa8400a47fdc240024080214f02618c80121a97280016,
  0x5700fc00120815da90000f0803008169f10001b080d20801b2f01ecb4801e02ab10001408016090b19e880100800065029328803608151bd00015c803208028d90353c880101fe5880042482f4c032a08071ad000d2083eca86d78000a080057700c66c80600848f6d00003c80440805e75000db4804608027c10044a0817c08271090000f88040304d88000208000e5080025f00f74d001008002b35b0e3c801808017bf0fd02c800e442c48004c080187f006d20801a0bf89c00d20801e950b23188046080065503e5bc80da16bf38001008008e906b8f88008080576102c9f8809433f6300002080c829000e5c8066080d48d002360808208003d701223484380802ac5002e74840401b52400de0eeb5800103dd088000251d174006a1821f00018025a40003c3537180006080dc9d001a4c803c0801f97000abc804a082b6db000070801c538e78000e080ba25007bec804c081a2f30000b48062,
  0x804c0700050c8046129318005a080467903d884805a4e5d00000c1d7f78001a0a0e20100001481020806c65018d9080d8081600f000100802408006cd7c7d888028080038b015a688018080017500b68880360801bd7001854802a08011a74c62d8806808006bb003538808a0af24c000a080ace7004680866808000f10b5c30801c5bafb800300800059080022d05ebd9009601eb3400065bc6e000860801d3902921c80341569cc001e040bf0004808000ef08001f7042c61003e080024b1b02bc800407734c00f20718b8003009fde6d000008804008418f90000a88014080358d001c3080c40801f1b001818802024b648003a23c60400364c80a800241ad3c000020800355010004800a0214080008132c680042080028d0eb124803cc53f2c00460800139067050800608027c508ec74800c08000c1080014b046c5d007408000fb0cfc94805a0cca7000040800b9b001ae8801e100b84003c,
  0x259e0001e034314003e69ff08007803b138000a035cf40032153dc0002a0802395000a24805e08001250131d0801e08000d308000fb01155d001e10a418005c0800097228d0081d411d05801300808aa30005e8814c312160000a086b5cf0001d480504592a400281168ec001e08004cf080089f003ae100185f1c900002d29ac4003408015c500d0bc809e03a2c800fa0804d2f012e1c82d83537bc004c59f25c004e08001c104797080bc08023270006b88022047cf4003c56562c004201b198005008046390104788036081e94d0000bc804608021af00c2a080260a986401aa080183b158c8080c0082383f00050082260811737001b6c800c080090571df84801a0800eb931ee78801e401b84004009003c002a01a05800900802ea50914b8802c96fc2000a60a5dee100000c80e0080020b163b74808a3163c000520801ba700ed848014,
  0x476ec00487af7c40012080413b02e318809a080392500c654804e022e48015208105430007c48142080177729595082d808005bf029e408336080081518914c801801d5cc0046037ea8000607065c001e080009505c490801404ca6800040e7ba0005417a0d8002408015d7023430801a03122c000c08028bb0031548046234a9800a8080014b080024b014b690012251814000c08003d1260dcc804e042b7000240fd93800186460c8000c08000c508000d30c7ce1002a08007b5010df4800c22749c00262f05b8005a03c784002e08f738b000048804a08000b505942c80a00800925a36e54804408001e70f420480f469ff54026a080276d07aac0803e08043cf00054486300801df5076a4480060801e71051898806c080348b0563008010092b20001e08164e700197480327ef4c0000455d2f8000c2165a00042162ccc00081291b40016,
  0x80058f02b07480ce0800e4b2073d080185baa8000824a28e400aa25d7e8003a0800dd5052344805c03b1c4008208002e3015048801a9ac66c000c068174000a0800e6b00112880320a957c00242598dc006404410c000e0317a8005808000a705dc78804415cdf000b808320ad000120803202ed6c004c0804be9004a1c800e084d44d0000e8801c08198910000f0805014e010003004e6d0005a0934cdb00002c818016b9f40574080f781000594801408998ad0000ec80160800f4f01cb608002080025f04c20480580800a993d93d4804eb5d130001e0804eb5005274800c08003df336abc800208001f3080062b00a1c9001c08013df00924081220873d400de080a3ff0002c0802a0810ed90002fc8004081dc5f0002f480720800d1316e00080800800a93012700804e45f244000618f9f8002208006f100bed4807e080011900f3d880960800ffd168f84804a08002870d2178801e,
  0x800755899f38803c08014bd0310f083e808000890281a082f007a300000a4969d4003608002650cac80800e080039708003f100b3450084080977f006d2480401a1f840036921b10000e0800503006f34801e08038b70302a8801c08059bd0196e0801e080018d0a529480a80886b330001148176080009501c07880ba080266f001cdc80180800851256f04802a01a5d00010270ab000c808001390cb5c08022b3c604000e0802f410039a080820f0b3402121db0b8050208008bd315eac8036022ae8000808032b30007b88012028dfc0046080035b04f3f8805c0807fed001210803a1b8b2c002019c04c000a08000670232c88002985c1c007c08005c90540cc80aa0809739000ea8802e08003f1053394801e0ccde0006e0808cad000734806a1f275000080ed1a00096235c04000a080007f228720800208006f168aa24809a40cff80018080010f059d78803c4c8e40083a,
  0x80d1ff007d1480280804b3b01613480fc42a65c001415706c002e6d32f0000c100000b35b2188048327108002608046b100ee0c802a08009252ced9880b20df7dc013e5f8038000e0803fbf000f94807008032cb00b394807405549c002865834402240806d2b00029c80824bf58801500804339000ee8813a0808f150016b480180808663005164801e080015164aea880102c49d8002008005fb0048f8800c0a0ab8f0000108028044c4000f8080647500091081860800653004a9c83040801e2b00ab0c80200820d470002d48054080041900b44c80283f579c005a08027950d9a70800c12b53800a40800eb76e0b1080faa99e24003c0800ce3248d0c802402c13c014c0801835000a6c80780801a6900277c811a0801231003c80810c026508006c87fe10002c080134301f80880041e6210002008036ad01d8d0804009110b900003080606e1810001814da80002c,
  0x80febd001770809808014cb0026808084080103f00f0f8803002aa78007873b778002e08002c5035b1481820802f4b003698802208069b50053dc80382e89c400ae0806f61014f9880400800e3b0cbfb881c808dd68002c080107b00169080a6239f04002a404d9002a208015370117a481e608011c300c9e0801e08096a900116c8034080095fa574ac802a32581800360801bd9002a24800c83598c00a20800e211b252080320802a5508747c802e02eda0002a083fca100003c80200939dab00003480242f14cc00280801a2100095480ae080089b001cc8804213fdc4000e96c39800fc19d00000ea70136c00644119fc01fa08526e7000310842c101258010208172330008fc80d608000ad0201d8800608024cd001284800c080009d1e30e48024080980500057c802a9553f800542c04000078bca3f0000e08553c1000034805208000c5d4445080144663d80096,
  0x1ac7c001208001eb0386d08032082712100071c802a08007cf0028e8802e0810dd10001ec802c0d8424007608377e7000078804a02b5a400586037440066080017500d42880060853a9700030c801808053e902d534806e062bf00030031b7000940806c19005e38805008018370022d88058036be8002aa4b794001203fa80000c029b080002081d41f001b04802e395a1800240807dbf00024080d208000b501b6cc8054080cf4d0024e480a208004270555f081cecf6f3c04ec04af64001a18d5b80048080015b07aeb880a003496800f208026c301f3ac801608014590770e880722bd12400245bbf3c00600802875012ffc800802e36400240810d890001248018086a2e90000a48034037b54003206f568000c096f195000010801e347f6c002401bd0c0018084411900011c80240801d4b01c814800c08089d1012afc801e080016f0343008028,
  0x1454d0000208000f108d3c48048080831b000a34805a0800b658c5a0880a60800c0b004c4480025ccf38001c080064d016fe08056080040f113fcc801031149c00121e01b000140826f870006388006bb8c8c00428d8f380022b504ac0036080008901a4d88204125880004a09694400ea080006b08004430376d902fe08355df000144810807ce3c00200805123035a448018030884006a11e9f800181f000800020802d7100125c80960499580048c697e8002831afe80048080a7c9008e6880741dab50003a072144003c08018ad00351c800e10bcc8000a08003fd4f0c5c800845860c0052151ec0000208011830011d4805a080018d022cd8801c0889335000030808a080031d0745a4814c023914065a0614f0003c29748800282152680036582da4000c0802a9d02d62481500800a3100189c80360206580012,
  0x340d7c00840804adb00275480cc084f217000054807a08002bd080040f005bb90112080049d1b91ec803208ebe00006080a1ab001f7c80720a34b00028082acf5000ae0801408009d9001d08804201defc000a08000e902dd20804a0930b0100002c80280800de502ef5c80140800cb3001f8480220630900018080062f005ca0800208003fb0c5a5c8036080038f04de308052365b8c008431d0ac016a080468100aa308286080552b02934c804a2a2ef0002e089720b0000b4804eb6b608002c026000008a0801f4b00224c80b81e249c01042747d40036082dbe70004588024c30bc00042080042702d10480400850f5d00015c835c0868d9d0001e48012080565f0117a0804c15eec800140804f190008e080465755a400140c4582f0000048046363a20000e080178d000bbc803a06d6500044080061f083078804cc192f0029454c4f8020c192b9000100572700090,
  0x8089810073e48042324830005a100aa400760802047052890802c080152908718883540e0530025208449930000ac802aa7e798001c08007790462008002089841900010480160805bc9008df0808c0800e4b47dbf8804609437b300000c800808002b305ad34801663fdb00006083440f00027c8018ba3e64001208016d3016cb080320801d41019ab4802208000e3084b5881e608dd74016208210b90000d880300803d8501195880aa04c67c0028080057706315c8002080002f06127080063a2dfc00220800199129600818c0804e9b001f688566080253100488c800608002571682f0802a24b06c000c0801db3031dec80120800337006680800a034fbc000808156f100115c804607eff0007a0a4894003426dc24001e08000670ba7c880260819b170002bc80120801c0901e508800608002d708004bd0061b500240931dbf000014801808079c90057d4800a084da9b00003080780800c615b0bc0812808345f70005f081ba,
  0x80aabf008e64801c8a0a5c006808ac1f50000948078080044385b90480be054c78002c04ab7000240a40a80064767b20002408004c11b0dc8801808e8f97000018802c179330004608001850092c4803e0803a51013ad883066e42bc00460871b0000e082772500016c801805d844005808044450304bc800ebf78d8004c12b880003c0804b310007f8808c0800e5d08b01080160a928401ca0800685002990808a08133730001c4802e08001750474c080360800095080013d0302c5005012fe54004090c3e400e60432c80006080643901cff4802e1000017678300802408014e32d5c5881da5098ec0086080004704e1e8807c080085300270080b408078fb002b688026414efc001c08061c7000534801e02a9d800508b66e800ca031ac4018602f5f8011008005bf011ab8807608e00ff00003c80b608002c52928a08030080020910c0c08028080051500c3f0800e,
  0x81317b00108c803c08002952f5434800806bac4000c080206300478480360617c0002e0800c25022cd480120240c000020c9def3000004806008000a7067ffc8048026a7400240800c950035b48004573774008408001f300a944801208006bb27fed0805a2b2804001ad2465800422b399400b20800b890337e0805002458000b20fb61c01a608006df022f3082be083513500029c80b2081e9ef00075080245c3e980042096da400f6747f48003c08092cb005640800c08ee4a70000188026080025fc444c48012088a56900005880c40fb2b000860803923034a5c8054a751bc026405a5ec004e0804b3b022078801ccec5200134831398001e16454c000a0ee8780072080116f017cf48042bfa24000a4080024b0282688046041ebc038c064e74007c0800b47012144807e080016f482e2080b6080067f00821c802801b6b40014,
  0x2ef90800380804b85002e58807c081e241000390809815c160005208010fd0222b4801e08000fb101400813e6f2dcc002039953c002a0801a87015a10804613af040030082c43700009c804e0a7f5800025e306400de025e280180a283f801260813aad000464802e08002830d500080b002e2a0052298e1240004c274ec001aacd4a0001e0818b4d00018480de184b880016081195300054c804e5e4ca0008608017b906841480100805deb0131dc803208038e100a7308040071130006c0366d8003004a9e8003608012b903c4d480140b1f2c000406f36c006e0800191015920801e06c54400640b95bc000208010af00ad988034080016f019830803c0526c8000c0e65e0001e051d2c007e38fa18006e02b91c042404527c0522766200004e080004303f8ac80022bbc20000a,
  0x23a6c0134238204010208004c7c5c67880de080026b01384c8160382d4c0132080089ba1d2b880140800089236680803a02520c001a1e62c800240ad930006c08035dd002d988004080011b0a62f080060861c3900009c80480d6a4c002a02bec000b002f1a0021408002e304c60881a605623c002a03a418004608005f304ff5c80ba0800f7f516cd8828a084a79700033480460800061080012508ed2901040809a55000410802a02c84c00067894f0005e127fa400ce5e8848005e0800b3f7ad59481041635ac002e70b91800200800059040df8800c7c8d40005204d0dc005a080135705e728802c0808f69000250805e080218501e894809201a410002a08002dd011e5481ea08231470000788260237728009a08028310c15248038538474005401a81c002e080061f2cd42081f4081afe9000cb880540a0b7000060801feb0011cc8046,
  0x66454000415588c001a080092f005ff0804692b0bc002c02fc2c00d207df3800f60d82fc00a0080008b080009d2ae7850044095256d00003480160800a990023288008080b573000358802e050f04001208000591c1fb8801a0800cf1010d448022080aa6b00204080567fde6c001608099ad00034882a20800269005edc80040802d7100447c801406d52c003c04b644000a08003370073088086254b0c038a0800e7d0170a880340229200062024704005a080092b04bd58803410000133b1000815e1184ec00220803b03033f00802608145ed000ddc802e080046300b688802a2931b400ae080f47f005ad880381c81580108034dd8001808026350723e880d6041934005c08082c70070cc804e24f09801c80801ee3000fb8802e023904003007689c002a08004a3032958803608001a500c87c809c0800097080018d1292f500262dd6b8017202c79c0048,
  0x5f49c002a080c51b0001c8805608013ff063d4c80f40803cc700caec842021bc1c001a9eba000010884be000625f6584006aa680a8001a08009ef706ffc80180802f8300c19480240800af10027ec805e046fe0006808005cb136390800a15e9dc0032460718002403d5500010080006508000fb02607100320803a31000a3c80407cedbc00260818000060086463d00004080840801f7500200880ae0243d40268509b14009e7a3530000c0817a010002a88004080125301e9f080540808ce90002e8800203820c0046080076d0106088018080011b0205c880426839f4005c0800761001eac80a6a37c40002a01a16c002008011a700124c801c0341ac008c0801df500f334804635e17001bc0800eef0023b881c2080db400244ef78c000e2f02d0009c15a83800220801697048a14804a080e84f000260806a03d7c40290,
  0x80018d00f52083be080074b051aa480e4996b1c0036091f645000030803e0fa51c00220800dfd4ea83080320b42140004082a0bf000054809e080033700548880360f05fc002453229400044b6d2c003001b50400140852c9300002c801608070e5006e588006080025708005db006b95005c0801d690026cc8030210bec007808085a30002e4800c178b4c007e0804a390006d080b808127210000c082b80800067080006b03b071012e34fabc001e0800287013bc8805496e69000f008000c5025b50824021061001440885ed70000988042080002b0b31148034083d80d0001d48014729a9400340800f9527cbdc80240cef04009877efc4009c2a7b1c000aca540800020800517342e5c807635cf880054081972f00117080020c408400821598280038081c50b0000c880341285b001020825bdf0003fc81d4080014b03f74480d80800a57001ee480240bba1c0078,
  0x81a273000108801403c65000600800cf1008570801e0a1be4001c081dca5000d8c803210a398002e0350dc0026dac1b000ac08027c1000b28801e0811e1b00033c80260800b8d99919080f60898fbf0000bc828e80cff8050a080c49d002ad4800c1c99b400280801807000984807408006d306bc248094081626b000abc801e08004c10095a0806608982f700003c802c01bdcc00041a433c001e0800f590058088006084f9a9000114801a08043cf00633880340801349000f90802a080050907850480060801433062250802632834c00a60809cf1001d28800608077e100021c80023665a8004c58d3d000240235f8001247dd2c003008005ad021444804408085fd000bb4806608ff4eb00005080a0080899b0022b081700801cc901d11080222f957400328b2ea8002808b338700001880249234f0005c080046300494880120804dc9001bf480ca08006075e650080a8080044900b5508428,
  0x80007f23449880080803299000ff8807e08cc5c00d6080018d080020900c7e104dc0800d850172a880ba0800f5301ea2481aa09874bd00002080100800043080010d4aa601008408fb299000048804408d950001e080063d003c148082082eb310000f080540800bf5012528800e080020b02e92480040802fab09585c807e08001010800283052669000e081fe850001dc802a0815ad9000a4880a84832d8001c08022e1022dd0800208005e748c98c80940802cad002b5c8018080035b056b8c80245c9cac00b4080014b080042d0168b5006608233d50012a8803208031610006d4806608026150129b8819608126ef00083481921c549803a40842aa50000d0800a0af914004a239018000a0800ad9001e848068953b04015a0e0c10001808758a70000608014032e18000c08956c9000020801e0801b91000cec80c4028c440036038610000e080062f09ec5c801032f61c00320800d87002570811e0ada0c0002080c641002b1080880801a7d01da008024,
  0x80128f29b740800858ca5000b4425518002208018fd06ccfc803608018d9002a1880781e82380038080188f1ebde88076073d4c00440800bb96b1cdc80180801f9100410c8072829bd000660800ae73333448040c812f4002c0814c6f001804800608016f9017500801c20aee8006e08034d30719cc802408002836e780c8040080341900081c807a0804bd9000a1081c00812dd500015082f00803c8901b4d0809616627400422661a0000c01e1e8002a083907700016c80185a1e04001e103b5800be02ce8c00ae01dc100006081dcc30016d4808608004270f7dd88030072b7800ee20901c007e059820014a0556d4001e08002ab080037700a171000e08003d1011c0c800a08000c5789a20800e28a704002a09db65d000010800408e33800fc081b9470006908014026318002204454400560800e8f0014c8800a080078d00be8c806208b57350000408034,
  0x94e480012080083f2bbccc804a080083300bf0080420801387000ba480522b43580030019fc8005a0801607007fbc80a208021c1001c80803c08003b902d678801a08017cb01e034802202f0700014083f8710000b8803a141f54001e0800cbb179f5880c6b7578400c20805213004be8804c0990f004b00b43f000960419940002033680004801ac30003a0801cb7030cb4801401b7c400180800251007a74806c0818ba10000bc80280826f8f00024c8012084967b000258806808074a7000aa880d801e1b8003a080061f332d6c81bc01cbb400a80800a7f001be4811c0808509007514801c05b0ec0008318ea40028082443900012c808015134c0022026bc800140d036000300853f9b00028080180d97f000780800a570018a083f6448abc011e09160800300608e8002601fb44008457521c0058080151f0116ac820a,
  0x800f310064ec800802a454001808019510153d48058039d2c007a3e097800223df16407344e2a34006a04d0b80006081a1a9000c5481040844fc30000d4801c0a3471500000c809608005176d28d080061ff29c001e0800c73827a78801eb3484c0074080919d001424802e08001f316c308801e0800647430bfc8084078bdc004408000f103c4c4801e033a40004009d8c000440800cfb595b98801008012df01ad78801a01ee8c003c080009508000b59df39d005e08001b105a3f080863ace340030136dfc00900801633002a8c80f0080788300020c804643c4b800181cf668002a080005308019c802a1dd060004e081ccc0032080f0d3000460813eb4302c01560cb7280486080c0370084d4806489c52c004a87e81000dc08000b39aa6e8800c061980002408005ab002b98800c080078dcd2360802627f9ac002a080144510b8808064,
  0xc1870000a0800935019fbc819208008510090d880500801f0d0008988084080077301033080520801d7d00105c80ba080003b080011b38137900140c409000300801fbb002f5080240800aab043e0880baa4ef34018452f71c03020e1f38013c0801369029eb08012080010762ff1c804e2e7610000e0801505092fbc805aba8a20001e08000612d1f84801208003ad00470082ce1ce24c000c08082b50054cc801a0800f29029df8804008013870c6168800208001b70fb71480ba01c160001e08016970058ac8004a004dc005406a254006e08040eb001df880b8121f68006608013d51f4634801a03b30802d0080bc230048f883640801ac9008580800e121544002480b48c00640344dc001a0801e0b00ab20801c08029ed00cfd8804e0810a8300029480120802051001a58801a04399c001c08022a300602480d40869545000224801c0276840038158a040034080d54000c,
  0x8a5fbb000034803401a78400e404f0d400ce0815fd3000b50819e02670403d80899fc002808085a5000b94819a027f40008402aa28002401c25000fa08290ad000e4c80323102b80022080122b0024848006080bfa1000ac8801e02f634002008062db00c8bc802a08412c3000568800a38b764001e0801fa5000738805a08001157fa46c8024081c20b000b7c8002240208004e08018eb001e6480b864aae400060800cfb074a90807222998c002408003a92f50bc807211a900001208053450006fc806208000e3080037102582900360801d87002fd4805a1ece0801ae080153d345cfc80ae120540005c080045500d958805e0800a3900497484a408003b3221fac80ba0888d35000090804801ab8000128f3dcc006626c910004a05b0ac0018508e8c00480b8dbc000a02d0780032059d440054080a937003d3c802411989c0012,
  0x8000290617c480200800d3f0d9804801639b6400056157f0c003c0800eb90260fc804827600400065eca8003c01f070000dc08019310033d880540802e39039ea085600806037004660800608092a1003104801e3f4ce8002e08016af0094d4801e0802c87002d008014080496300138880480846711000158800c0801fd30143f0803008130cf003a10800a0883f5d000024800c076e9c0072080006508006170315c10006080015100dfec8026081fe790008f880465f9b2c003e08f92000221fa2a4002a47fa18000c04791000480808b21008be0802c0804e1703539880a60801ab112f0cc83061beb500042362424005608000890800329020441000c082dd800660804e0b00098c801008001df080025902970d000c72327c001233900000860800a8b06f44c801803e7d40016021b88004406c19000705e7c7000080241600022a66f8c009e0830ce50000a08012,
  0x80601100108c80180800d87116e8c8060080023b1df9c480020c7d30004608001012288648014084795100006480520800407050ef8802608001cf00e02480be3f86d000fc08018eb020cb8807a767a44001208fd52b0000208088a5e91000240803ebf003558802422d580020c08044ab0017c880400800949049698800608192110005f480260803b8102d9708058080038b0c2a6080121164fc000205ef880004577ad0001a08e11d9000014807808057af0045ec8004080067f004224803608001510806b880480800ac12f0aa880020812deb00025c803a0800b8d049e30801208548230000cc8042080022305aeb882b8080025705368881da0800fb50c8d54823402c1e40032080684d007ca8802a02b55c002204e5a000320800185028cf4806001d18c0018080127d003f048042261f38000408022b700ea00806e358a3c007c0800e5938685c803c080016f2276dc8032677db00036080891b00c40c801c,
  0x822e3b00137480080800463004bac80f60bdcb0006c0802185011b28805a0800593003db4809608076c30017188006080554f0017b48006080d495001840800608000e30403e4805208002b344f130820412337801560758dc014a7329180098144b98001206c854000407584c006e6160f00012290804005a0804d330021c88006080015d01b4248114080070911021c802e066af8003e10493c004c2bda3c00a20d91700008090726300004082b603bc1c000808031db095ccc80520801a2f003060800808014cb07f0d080700ab3900056080fb3f0005cc80340df9bc000e080010701be80805808057c50023708080026110001c0803d1f000408807208006550b711480566511a80342022db400300323d4001c14b9d400840809f610021fc800808007eb011d7c82ca2e474002462bdddc0082028a10000608275170004748030,
  0x803a27000eec8040ada42c0036750cc0003c08014b1334458800608014cb0f3f54803808013af11f74c8094c05034005008096cb000f1c82b608295b7000a3881640801505001690848429e5d8000e080014b851dd4c046080d4c5001e60809c983298009208058d30018c4803c080366d06fb6c803608001b1902560805e08646c007a0800355008a7080160800065da7fcc80201294ac0022a1550000028879e400700802cef030bdc802a08002692fcfe8800608000e908001f704cf2d0030080144d00458480a2043008000e04bb140054080510700a36c80360800a211987e88042080468b0005bc803c0554cc0034080356f00e484803e074228011808003f519b078822207616402fa080017b01b8a0807202bcbc03301559dc004e080024b320ac080020a3dcc000c08111eb000274806608002a5020e88800a083f965000114800e04bd18003408001190477c080360332c40024,
  0x801e4d0c1ea4802e0801faf055c088008080035907b0c880364356140076777ae0000226536c00520800a3d00388880420800af3001a7c800c06b67c00060303f0008cb47fe8003408008e900447081b806e960011808156470031b080140804c210012e8803c084e8cf0002308070080179b076dd0804208063c5004df4804a080351700096880ee08000a708000c7112165001403a28c00520852e2300003080443ec76800348502c0003e2f77c4001808000b3080030503b7ad0004080b80f00afbc802a126138005008016cf003058817808009051fc9f8820c1ed630015a09773400fe1118600268083bbe70000f0806e08045a300e984818a0800eb70445e0806008009c70113a08012080076d02882480540800ac100cda48006068d18001e0676d400200800259080035901ab9500128bf418002a0825753000244803058741c000c2c2f54003a08034a5002a4880140801085191380802a,
  0x11552400b081e53400be080067900601881b80692f80198080003b0800043100e8900280800305026118800c0820c930009608084081a6090002288032080263b0057a48016703878001401d4a000400804d6b00a26080681a9b10007636cdec01d668be880064080191b013650804a01c54c019808042830003a4811408000c704012c807c0801159000f248140173774003001c124000c080029302864c800608001d30309888016080007f0a21d4802a062e38000608000970800355060ccd00b6703ff001060800257018d2c80a2080438d0027c080780990900096080016f05c82c815e05d488014e803514005c95e2dc039c9c580c00180c85dfb000004809608035d5001480801002a2a00050089508700004080400800c83046ec08018047f100012091255300003c801408003ad10769c801208009ad0cd220801e0818b3f00025c800c084f7030002bc804832ac64000c,
  0x801b23029de8802a98e084002e0804555000ca880140800bcf00b270806c082cd830008c88064081870024808016a9001c6080c4080085d66eaa884a0a07ed8000c0800185011b0080180801db30024d08072080010f011cb4802e930ab0001427749800062428e4000408005ab42905480cc01fc440030285654008a02e3f8005c11acb000360802f0903f154803a0a0530001e080028d006f3c803c0800e750126cc801edaa9c0003008022a30067208002021d84001c0a91640048040c1400f2080217d003770812a08012b9007d1c805a046c68023a08016d900d43481c408022ed0015748010082bad70000b48032727c4800041c27e00042080086903b13c800808021e5002e9c80400800f0d2e874480740801fe10008b48006082e37f0004b8805a02d97c0126b6daa80250024e2800540813153003270801408037f10005f8801208007db05cbf48160,
  0x80b713005f14801e082dd730001b8800a0800427009b64802a08002f90eb8908008080051b09ad80800a0817e37001dc4800c080067f06e61c805a080e7c5000120809213c60c00ac0808a6d007d6482061d17d80018084f6df00009880420b21e400400801a3f002424803e122948014a080098f0cca548028080007f0217ec80566a4ac800403736f8001808000df055d28803c3c1fb0023c08000b308001f71d12a9034808000c10379d880040800e950013e080120801d5d001884806623fb5000080800d8701cc60805201aa6c001a0803f7d0188a88028080027700c918804808d22800c008002a50ff4c88030080849100da28807e080127900465c800c080010704d36480d20803d9700483080202ab1700010142b90007408245e10001e880580800a7b994db880b40801da7011370801e080007f0c972c801e0834817000048804808045af003be8801e0803b5f047934802408000e501395c800e08048cd0008f8801e08218c5000b9c8012,
  0xd84cf000222de00400381be62c00240f5ecc000a0800d01013b6080a4080019902d3888066080067f09985480cc09878c000a0800d4f0011a0802604283c0034061164010a0802a2500066882142dd230047608001d30889e4807680d4f8000608000710593c48078147564002c3d3db400601801f400040800b1100438c80020888f800e2080026b57330c80081e07dc001e0800a8500a778806608eef4000a2710c800200571880084227480006a08000d3208dac8068081f0b500050c803c40f994007e0802e39000cf8800416a0a000440f20c8001e08149b7000454813c080091d01929c819208001fd045600865c088138003c2800700046080047f10f6ecc00c2800005ad003480020aaeacb000008801e08010f30046248012080007103b8588016093129300000c8008021c8c00361c852000b8080045d00bc10803e,
  0x802ea502475c801829eb3c003c088a3c500011480120802bf9025fe080740804eb5000ab8800a080152b09b5bc80060801a8902539880627ac824008208a39b100003081ce25319404a00af9f40010024444001a2b0ca00046371f04000e0803dc9004868804c08020690410a080d20805a11011c4c80e6080413b014c308030109210000a080ada10015fc801a0860b0b0001a8801cade470001402dcc8000c080a7d10003b0812a080cae50002ac80922f3a08006008003f102283880400803401001b48800c08004c7009600809608002d7024b1c803208336310007d0802808000d305bc2080306bc94001c808000b5b7de9084201b3a5001924e27b400060813a810000c0803e0806f610018ec805ab0ce300012080037702f17c80480800dc700d4e4800a0802b27058bd8801e080422f017afc80507ad08c000401c134000e3426f800063ae05c01080800955023534801e,
  0x80083f0795c08194080a9eb009478803a22824c00184ce714002c07aaa4005a3a7218001e080a69900967480722d4288017a04c414003028ea3c006a0d22a0004a0800a2182a04481360807b2b000660801802d150020a0802da100066c801406d73c00be0834f57000138807e089140900003c822e27fde000de08006832b54bc804408beba100001c800c85c744008e029778007a0800305109f0c80d20298d00010080085319f410803008015110552f081100801b0503cb90801808003b301930080600827fbb000140800a080033530ca1480027c3768002825f278009245b81c00ca08011832003a0801e080035502c66480680801e3d00908c80dc08a9b8300008484640810567002944800608036350029f8803c08230b10010f08012080bf5f000a94807809110c008a0800161011a08802808018851eb568800808401770004e880163fb664004e08321c50000c0802a,
  0x8002cf019a508058051d800048080028d08f4308030081fb310002708342080004f0a820481e60800a6f006e40803c11e848002a52d244001e08004d5027b28805c0803e6300d580803408006a1235098808c03f40000060801ec1004a24803cae24140082080927d007a588170080052f08709880600800445061d18800602842400a8080158f00699480d208064f9001e0881b4219cf0012c0dadd80032080c3e90001848004074724005a08006fb1558f8802499573000300805fbd0081308008083b5570006408136081937b000c6c8228c5cd8403a2958ec00014c7b6f800600800be1001768801e082388d0007f480720821745000458802a021574002202ade0003205069c0024080470500247480400806f7900c8c4803c0801c4f00180c80e60807e55000590805408066b900ab2880b408000fb011aa080ba06590c00366662c00052130c4400127d0da8009c,
  0x456fe4004e29e518000c0802e3f0015308008080020b06e180802a377254001c08144670004bc8020080a8fd00025482523e66f000e808007eb05424080180800cc7001350801208113cf0002dc8012080000d28d2c8800c08003f50d92f081020801d35000a14801406115c003a08013d50022508056c97694004c0800d1303159c8180080135700defc81b2083b31500008880520805ffb003084803e080005319b0f880780b1e25d000008806608022bd0183f480540801537015dac80b807d66400080800e57132cac800a08921610000f0802608247ab0003048406074f28003808013272c43f8803a081d65d00023480447affbc00d2080f8e7000a788022080335b00417c800803b89c001c080050b09dddc805a050b6800b627a5bc00c608004cf045650811208009eb3c017480120843b35000288800808000a7080031d0323990004080204d0018f0804408105f10018988118080375d01d20880d408abaa500007080220800e4b001a64803e,
  0x213b9800700c7e48001e2760b4005a0801df9079e7880020874e4001058f38c00600801a0318fb9480780801f9d01e4bc8006080266f019fc8800208003a1548a5c800a08017e10009908002b75e04000408028c10015b4802a080065301a4f0806c08033ad0013c8800c08000353849608054185208004e1e5e5c004e080e9ef003fc08044959d8800047ae5f00006080010f00e70c80cca73acc00ce6e539000220803a1f021ccc809e08004c10f36108028020ee0000208f02c003c0dac24002e06bfe801bc080112d001ad0800203635c00ee09313e9000030823077d4100150072a300004080f4db005f88804e08031ed000654803cc971c401100803b9f00345480880801fb503a6bc812eb1b9a8002a79c4ec004e080da3f0009388016062664000608024f50c9060807a080015d11687c805e080004704ce308074a8b9480022,
  0xe46a40214080b46b0003fc8110080009d06be4c829a0802fa5000670802e08000ad04dd6c802408012b51b6084801425fe7c005e080352d059028801408004a90177808006084b52f00006480164d2ae8000c1d23500078080041b1edec0800608091f900146480a2080044f080062f004d11003008009ebbdb190802001dd5000120812be3000424808eb36610005003a81005b20576d4000a14fb6800540802cef0107d0805609d918f000014817e08000df1f92488006068c9400063ed7b000080d948000100810b7d0007e0801e082576900051c802408004cd03c864800608003550c6cf08048080013d0138c080aa2c6fcc02b201da6800100800d79001218800e024c740006080059500574080060800821001c6480120801f0d0011f0808e09b03400120854415000090805c029d9800540767b004da080872f00080c801e08013ed00208080708e7460003c08005b30043388038,
  0xabd44003829c4c40024083d90d0000a480900811ff90005a480700805273003b4c804808001b70800269016f15000c096ca9f00000c800823d454008a0377a800041ab5600030080011508001190235810098080023b00e050802e0800175212d84811601cf78037008043cf02635880200836adb00011885b21e4c64007e29cf0800040806db7000cc0800e080187700829c8024081a7d7000e8c8018478e94000a0803347005718803c0802681021360803e08017332b8d34804008001cd0454a48048085de6f00003c803c100006704293c80201cc9ac003414da140054080631d000ffc8048087f56d00003c800c03074400122355000066080163d092a84801408006b93aede48066207440009008c9593000020802408001990118d8805e080882100357c800e1d810000060801fff0a63b480362d2d58001c0804d33016cb080aa5aa424002808002f501ded4801e0458d0005a08009a30610bc8008,
  0x94361b00001c801010055400020c0ef800160a2007f00000c8078046d940134856da400163cc5b800060803c01000ce480120806cc700ed7880060b2e24006e08001330191308006080377f00a1a480c0027044005808002ab00918c820a2d2f40038a430ca400540801e2f00ebd48032082250d0000e0801e0429ec001605218800266f391c00063bc560000c0470180004080019908002c5014ac1007e08002090800265008ebd015208013ff000d6080180816bcd0012b0804e031114000c2088ec00a8819494005404e11c0006080022d15fbf880180803ae1001288800aac47e40032baf1900010080c3070002d0800e0d525c0006080002b088798800a08003fb004344806e9815480030361aa8002a04ed040174082bd4031c0a3a7c002413edd403560804c15000c70807205536c008808027b90e454c8018,
  0x6a9908003cc622e0005a08008dd006294800808001370ebdfc8090080889300110c800a080159100b328804a0802f7d000904801e080010703794881722712fc000208001df1699f0803c080060705f708800c400d60003a080112d002a6c80320803c17000b1880120800f25005eac80480800cb5006824803a089e84b000060803869f2f003d8080351d01b64080040801cb7043a28807a027ae4003a0800af1002e50810e080179f00291c810e0c90780020395638003a0948a5f00000c80060800c313832c88048087ee0b0001688026080881f004acc800c4baf3c00180800bdd36e1948042080457d00bd10801c090e28003c08001f700d68080b01086e0015a024324017c60f02c00a80cf6a40034b91c84002a08003e575d99880c6d21be4000c08b23eb00006c815229f4a0005801d2b0008c0802fed002548827628f394009c873ff4005e0d9b7801be,
  0x48558006208028bd00056c800c1357f400360803d9d00167080820ba42c005659f24000180800d21003170809c020918028209d18c033603f1580006793ed40028033fcc001808005f300561c81ee080152b0deb00804c31492800180a3218003c08003590ab0c08020a72d80005ebba06400265c585800d2080025f059d2c804206da300016084207300012c80260800fa30019a8805208006f10c2b8c806811c41c00a60808ba3000ca8801e0bf004000c080114700735c8026080026900d318801c08003a9026640802008000e504060080de0800e75001e7c8070137db403f2040580001c08002cf1d8578811a0811f89003834819e0803eb9008e68807201c224000808bb86500001480120810dc50001c080820800dc70038948002516f58006c082789b0007a08010187d4001500800ae7489ae0805408004190056e88026826444000a,
  0x173af800400806d93002b38802a0803c890042fc803608cd0d900001880420800329006804804201b99000c0080e4c7001530801a22864c005a0b4ced300000882140813e8f000780848c0a7f2802ac0813b6d000ed0802c0320f8000c08021c7031520809008000df037580805a080823f00316c8040081d327000ad4801408005ab029dd480127d320000220801d9f000c3c800801d8dc0010029574000e0804e05016630803c114bc800424e27f400486e6b6c003608075f5001c18813c29310000120802e0d000edc800e057740000a080013905a5c4803cd8ba84003e08024050abf58809c08004cd01978081c00809acf00270082c6579ddc049c080173309684c800c0b2fd4002c541bd40040292e84009808023270666d4801c0834fab00006c8024073e6c0014080074b003e2480641fc194003608928b10000c080243d0d28001e050c640042,
  0x378b0015408a798f0000a880ba6e7a5c012820458c053201b840001aa6e9c4001878c71c005a023c3800760c7d04006e3f4d6000240804b490104688040080d141001188801409d47d5000010800602bbdc002e08063f502698880180801b31006288801e0804ce70003b48068072a0c005209fc0210000188056086c1430001cc810c080874701290c801a235f30001c0803db5004fc880300811881001248802a20a74401100bf1c39000004803608004c100a59880221cd2a40012117150003008000f102505080960eae64002c048b6c0300042b6c029408cce9b00008c83ae08174290008a8801c08000251b30f08014080013d00db38800a0800b1b0035ac8018b70a14000e075e9800280803d330070388042082b939000c9c803202069000100800dfd002c10802660148c00100ba33c006e2470180012080091d01073c8006,
  0xc73524002408000b308006bb015e1d00720849997000060803808002f517b45081b60c933090000048034547df40008080b4670011a480a808004b193793480581410240066ac3500000e15224c000a0fce70003c0800a99007ae8802c08017231348008106437574015e0800449036c68847208002f90157ec80240800d8703ce34803808085a5003ee4802a01eaa80028080371b0074e8802a1ae5cc002c080103d20639c80349c7df4003c0800b5123ad5c813e08000c5022c508020080164f1f973080220804ffd02361c80440867f3f0000ec808404ea64000a0800043667b1880c803cf38001221c0f4002a080017b037e4080900eb3a000540800c95222b38801ca071c0001e08004cd047874803208021350271a08066019bc400a20816c630000b080600e82b0003c0800067072e98800c0347c001b0080041903ba208010080005908dcc08036080007120f76c8006080a855000e88805c,
  0x802d800220805b4b000684800208007b500f7c0806408001b70746b88032080258101ae9c807e0802b3d009808803408007f7022770803e080078b02d78481e00add4400ba08002417992808064080045d0075a88108caeaf8002c0801aad001eb080d2c6229c0048080184d01237c800a0807b770047b88440080462500459880161c1a2400180800a1f00474c801e682650006e5270fc001c08044f9047f3480420220c8000c6df740001808000130db450800604d454002608003fb005858800a24f7ec01440800b23033204803007eaa400261a19b00088080006b0872a0800e0efb9c002208002f9139e00800c0812bd50017b8802408008590295e0800235d92c00660804045014570801c08071f5008c58805005a47800280802c870049c8801e46b6b4004e0800377029e5080440a7fd8006408001b108002cf037f8101ee0b490401743cc22c009453baf40024,
  0x6b86b0003040e570005c080dc0d003088801221f4940058db6bac011007588c00220800bf50e0ca080360eb92c003889e2ec00880802ff5062afc802c26696c00fa080011b080062f01789900304ba818003208252cb0001b480420d0460006a0800f471beb8c802c3448cc03101ba584004808001f708002570534b500080801fb501b464808e080094316d29880500800e8f09f238802e1d865c002608004e101043080100804e9b020d90812c0802acd01f3c8815c08059b3002fa0801a081d3b9000284803401acac000208002bd0050c08024195278008401d290000c0aad26b000008806c0800509150b8080400800043080062304d701002c793598004804fd08008408010fd147b90804c2a12a801b00800c832035c8806c99b040026c080fd310003b88072058b1c001c02b854012e080062b77f39081aed72074008a08017a503c78080b60801a350b66ec8006,
  0x7251c000e55ed60005205337c00bc01ce3400f602300800a60803c5304635c8134080202906685c80c0080076d2428048028080033b00f4ec8026082c8c700009880249221c0001c0809af7000f1880120803be10203dc800c0800653011b14801e0e9fd0004808128d5000300801a08241390008d4801637ec60001e0860f40044c9ac0c0030080b8070016cc806a0805b2b0034c88092137194000a0f4dd000a80802467001ce08014065738010608021590b02d4813808005030050f4827c0805d05000d8c820c0801b9d13ea048042087878002e080018d080038f012ccd000619488000260800b230d547c802e08011d7002ef880149b07b00004059a7800500803497000ae880880800a810085c8801e0801a6b0d1bbc801208001c9172ab882780801d5d006aa88024080016f04e7a080b808001070800185054091000e6973cc002e053898000e05ac04002a01d1c800ac,
  0x80769f002e00801e0802c87018d8480780802dd30028c48010080005908000e3044cdd000e205388008a032d8c004e7a294800a002d618004e080ed07002004805a4e0ca8003608371b90002c481380800463101d848006080012500cf3081c4247858003a21d20c03900805c4b00a50c8044080229d00b8c480ac0800281032844803215a1b001aa080364f00068c800c1ddddc001e02e1a800b219c9bc00381eab14000408006bb2c88cc806e08001070248f0802a08005a700517c80580809b170002ac80eca5932c00bab45aa0000a0800de50050dc801e0800fbb100b30800c080044f0cc9d8806e080539502e57481ec080ecf50003f4801c97644c003c0b5674003c0801bc501a9ac80e64d55b00456080cca70003bc804c0535a4002a08001eb00e808805a0801aad001cd480500802db3067304800408fd840078084b64004e080181300495080200d4750000a,
  0x800fa100fffc82ae08010930bb7d8830c080074f060c7080b20e3a54000e08008bd021790801206f7ac0082cf27180014086740000a040c2c00660e076000b0180000d1f9480805e080f96d00341480200800529011d1c801e086989f0000688030b5cbf8000a1f63740014a4c3840078080666100d334803ad5022800cc080008b302c70804e080b07d000354808c54d6cc000a5dc4f80038080d8550052e8802e0486cc00bc3be07c0114080079d01174480c404e4140230081ee530018a4810802cd1403ea09817000d001e510005408006c5b10858801e09b5ec00120801b83000ac880480807d4d0002b8801a0859177000164807c0807e470002f4801a0d0a080004088ce99000030801a0814a290001dc8066080cae5001a908052225f84000c08165650000fc805a08000650ca920801a0802ee705fc448028085c9ff00012c800c0802849006bf48002,
  0xa391ec024608002a1239d10852e0a92a40012048b50001086cb50001a080130d000c94801e0800b5d004c40800a02fd3c007266b5f8003808025bd10f978805e0800be1479a9c8008b7c7dc01021837d8004e73379c00b41cd98400340837a8900021c8008088124d000044800c08015670028dc800a080040f1a18a08048b13ed00024080326f031d88807201c344003c07f95c009e0800c950048d0809408010a5001ae883a2083111700069c81da3cc93000a808002c5091c8081ac08005fb027de8800408043af0035a0802008020630048208006080119b00cddc80300871eab00005c805e01e108007e080247f002ba48006583c5000960b46fc002c080585501f03480160f780000086b6230000c08003d7008cc88048044c98000c39d0d000b20800aa90134c4809667326000d4080ae7100021880100800095364818802c2d7b8000be,
  0x809b1d000310800408449800080800db7005fc880940513f000a237bc8404a40800dbd01643480ae226278000208004b1009424800408029ed013584803e080064d5c7c408036046b440036107f18001e0800427046754806617bba0011208fa3c007e1020c0003e02ad24005208022e100ed608054080052f136c98802c0800be102636080e8080029500c57080ec080072700219880160807f5b002b8c801a02c7f8000c08009a905668082200801df90615c0801e54cdbc0080080ee0f000254802a08001330e359080240284d8005810000714ad348800e056cbc007e08000e97ff1e0801802baf000ac08070ff012fd882de080076d00ac24800a08157c3000a0880b608001cf018de4801e08015371238608040125fa0014a08000a70800355018edd005408a04870000248050023cd400420ae340002208b199b00002480fc080045d011184804e0e90b8000c0800083029a90807a,
  0x7627680026024fac006ad1eb78001e08007b500b7cc802a08000bf08001f7038bf9000208072170035ec80280800d0f0b463c8078080166f0026dc802408036bb0019ec800c3dcd040054080041b1de29c801e080006508005bf039c01004208001071275b4800808492970000ac801608001cd7650c080488e1d30011a0f0ffc002408001cf00ec04803008019c70038ac802a080006b021480800c0808e790050b881140ab840002008000b31bc1008034065d4800f008003d70310c882e40af970009645997c000c0863f2f00002c8030080254b002fb480240800f6b00173c800a6bbb90009c0a23d800740800a9300f230805a612704001604d190000ccfc34800420817dc10001a4804a0800281041fc0800608271f3000794804e0808413004b6880220803551006abc80960802f7500b2c881880800617011fd882f8080010d080055101f03900060802c930022ec803c080a1c300119480bc15d4540006b691a00018,
  0x8035c300e454800c08000c505229c800829252c016caff524004208001d3080a008002081684300053c800a080023b00ba18806e094e42d000014802a080013708b928802a0803daf000554800acab3f00024d9ba98000c080075700255080445f0c080082080093500468c80120801cf9020dc0805c097d9ef000028810e080f8630017fc81da085d32900003880420802519024f0480589f9fb400742e348c02d003f31401e008018d9011c44802e0ca26000360800c6100234c8018173a840006a09fc8001a611b9c00280805c750008348084159dec005a08b413900001880ba090f2f500002480360823b7b0001f8807e0800b1108d90c8018082bd930000848048177b1c001e3404a0003c0800a310b0e988008080098918f0c8818ccb288000d29bfb9400660800925016850804002e2f0001e080503f004374801220c850003008004e1033db0802a037f4400a2,
  0x80189d0e0a90800e0800a7b016e6480343ff2640012080623b00f55880680d32b800d00237a800c00868ca700013880201cf378001c080a86d001260805a91e12c0006273f60002c0802bfd059a58804659f8140060084ed990003e480060800065030690812c16ec780006080517100837c803608140d10007e0802c04e508008e13ba14003e181010003c0800eed0013e881cc0fb76003c808134ff000230812c08005d104e18880e485f79000a20800059080018d1ba3b540460800095080013d0916e1000c0800199008e38801a080676f000f34801e08002ab00a97880420808bdb00275c802808002e308003d10059f50072080dccf004e60805a5379fc0018c05d540038080025f01bcd4803408001010112ec80c00ac634700000c80a808002a5b4146481040800dbd00592480360bc960045008aa2b100008081d208003df0127a481b6080122b001290801408013450277e8804808001994fb008805a0800a1f0a165c8040,
  0x19e34800500a7c4ab000008806a0800d1f17439c8050066a3c00be0801ab10262088018073908007808001b7258588800e08011d1001c1c81ea08001390a7388802a08007519ff84c804208000250aa55080f008856a30000f080782b764005000d3cc0013608002bd01395c801865b16400300802e330014948026970388001c0800425058bc0801a0815647000584801e66e39000ae080021d00e3b4801e52a578004c0802773001020800e08007c3009e24800609d4e1500000880061422ec00e40329b401a80800a57013d3480980800cfb001a9c80b20800653022d4080847b57a8001e022464006808016930663048024019fc40060256d540028080170f18bba48044080944500ca04800a082b019000228801e679734002a04bbb800aa0800f59418304808a5c804002d608002cf08003e500997d01f8080121d0129348228080138b0264bc803c08002ab006784802a080015101a63880ac,
  0x804bdf00308080a20809409000554801c0b03ac00302831c40068080022d046aa48010080030108003350058d5001e04cba8000e082ffc50001fc806a080020916d3e8806c197cd0000e080285b01e50c805808001bb3f4c74802a080033d1197308102080179500378c80360260a00006020db4001e0821941000f78804464e410005a20b7ec0010400bfc006835a4b4007e08453d10002f0806a0803ad5003c3c8036081a0f30017d081b20a6fe40582137ae8000c6f08b0001208073bd00fa94819208005db14cdc8804608087f700a17c801808027c5017ab480060807af500b220806e08014e70049ac800a08005652000d080322f8dfc003408147bf00132c8042062220005a08332ab000234802c0cb71c001c080089f00290480483bd024002608000f101748080a008070790003c0806e3331b40012d4a5c00004db5ef8007a023b9c0040081c4b30008dc801e,
  0x8013692a33ac800a100004345a998803001ea0800202b9d78003c0802c1702cd8080546d8098003c085b9c1000160802808002770089108042080121d037a64800c55dd3c00c60800a5701ace8803202cfec012007b3440052085f87b0001e0818608012af000d5c8398080e07b000e9c807c0b6ff4012004ff8c0288080007f08000c515093d00120819111000318801a5ce2f4004e0800b890f7ad8805a08011a7016ab480060800dbd003d58809608000e30954c48004080d837000dbc800608dcd8003615078c00504084e4001e07d020006008a24390000208084b48f480004082f9d500009080440803a5b03f8d880340801d350b1060801404be18000608002f54743ac81200809517004294826801c29c01641bf6d400c608005cb33365880700804b59008688800e0800a5721d7b4800a0800c73042b8880625411bc000a08096d30008a0825a08010a300444480368db3800180,
  0x47c938006a0801d21002ba48038c10b04012c08002773205348288080f2ed000a94817e080048100d5f080560805f330153c4813608032170461b880c20807f3100089c802808008f5002afc80269c9908001c3c672000080812aff000130805e080017508001eb02e495001e2b6c98005c0801b370508a0801c060738007893e538003e052174006a08002570125e8802608005d10292c48034080042502943c80c80800313751d54801c0800199158acc845c0817b6700027c82b80823123000744800e22d8b8004608003e500498c803802b174005a0802cb7000cf880121b6fec007208030ef0039b0804e16284400160466f8001a0804e2b02c9cc800a08004070952208020080035f0158608072080653900335c80880f43bc009808000c13f13cc8012081497b0001b8801604ccbc00f00800bfb2732648002080044f6e7ed8802408016bd016e408012244f04011a080b49d0004d8800a080101f004f748014,
  0x803e1d0208d080d8888fa000702f4cc00036080281f00bb5c8036054558000c0269d0000e33a80400067e26d8001c08004cd08006df005df1003c647118005a08016f70280a4802a4ab05000129be014004208af3730000188012092657b00000c801a0800277035050816208200c300023c806c080015d156ecc8096667f8800040ce3a0001e086e440018080028d005bd4805a080629b000900800c08009a90019c880540802e6f002dc0801a080001dd7512c80760df260000618299400cc080727100e9dc814c082b4750000dc8070080083300a044800801f1bc001e0230c8001608032770039cc804e08003290134708012bc85e40036082d787000060804832f670006808003c714fb0080340804f2d01fe78803c01c3e0017a03cda401fa01faa8001c08001c10b7f008012260994005408dd14000e072988006008001670c69c88030,
  0x2b68400300802afb0997dc80040802eb706438c80f808013df0090ac802e0800581047490806e081e92f0003f4803602e3a8000629e01c0018080055d061204802e0800fd90075f0805c35c1680054607b50004c08012b501d8f8806c1550a0003e080835d0001cc802a08006d912887080a25b2af401e46ffb7c030e080417700962880347be34000ec4a069800a008062ff00064881760b2004001e139a80001e080029501b40c80160b0268001a0809af700292c80180809557000eb4804c0800d7980a5ac8126080091d0071d0800e080077901409c807c0800ab50c18fc80200800a9300683c80ee080016f013320801e08000c520166c8012080f599003fc080440802dd3013288804251eb3c00300740b4000cc8ea8c000a040d8800261143ac00be0e172000a808254bf000870807a08062c00840c8967f000004832a08003e5265cc0828e080952100760480ea,
  0x8437a000f407162803d4080468d0030b0800408054410011e880020800eb1015cbc801c080e8db000894805ccdf7cc0036080760f0004a88022036c84002408182a5000da4800c08001cf059a24807808007d305175c8002b6fa10002828dd00001e0809fe5000e6480020595c001cc2e3908013202a7ec0156084bbab0000488012080bd8f00524480260801b73003b188018081b6d1000a88801008008efbbb8888014083d0970005908040080001f753f90809808003f160e38080060815e45000c44810606043804b6081affb0003e480b60800ab5881b70807808007b50040608018746e30002e0800061144f9c8032080377500659080184a398001000804165000780806c080e995000c78810808017b3022c088030080063d10a29880b4085b9570000f0804408edaeb00003880a0080016f08002a108d949000c1b6ed0000e03ab14001e08009a3c33ad880180800b232368e8803403750000080812300036,
  0x3fd6b8006a11d1bc01700819e2f00016c83480800f53048cbc809c0d5284006a08001b703ac9880060801e0b000d5c802a0850dc700010880025cabcc001008000f11ed41c803215adb0001c9fb6580018083390d000048802a081ac330006fc807e080122b00f7f8803008044db0200b880f20805f7b00206c8082080080f0422708032080815f000ba481c2080b08700039881920818055001bec801c0803c1f0008ac80480806ff101167c803808085d30018bc8052080006104c60883a408cc0000d8108e50001033a65000300a9cb000bc0c5af80052080668900414c8038080017b0283e4800a0800d81002d90804806d560000e08cffc001208043e1003ee080ee7a5cec000c277d340074080230b004414804c08099470002dc803c415a1c006869172c02dc3a9e04003c0800f0701e85c811a080085f0500c080281d42700060361e90007808005cb024e4080b0,
  0x800ddb0d534881f80800083080041b01bb89000e02af7c002e08125c9000450800e08022030d911480de130a780064080349d0076b0804abe1fbc001e080048b1420408024080013d01b17880400f2ef8002a019bcc002022f6cc00ca08009d90d14f080ce080079f0d906c8016080025f00bc58801408115630005e082ce08012d104c46480d20216600030080018d2795408002080041b012ebc8036077cf0004608010390012e4806e08002830b3e18801833a28800401b23e804ac080f6ad000fe0800435e848008a08005cb002814803e0869c6d0000e880420866d9900016c800a08107150005d0801408017270fd56880360801b230d787c805a08020510013b880ee08003290f33cc803e08001c9007c70802e083484002ab27460001210e39c00244256c400383c9a4c002a7d6750001e33329c015a08003f502acc080c84dde5000dc091e18006e08065930005a4805a,
  0x8020ab00a9d880d004336800420806f8300296480302f9c64000208001c908003cb017b41001c0800c9500a428801adaf19400780804601001f3c81500802e2d0005e48012a2e4e000280911d00026080006b08000e3144255001c0806a4b01f6ec80720b34d801320800f290250a4802002a134023e681c48008c0807091011870817808003472100c083c0021840006c080075750dd988002080046901b56c8018027d54002e089f21100007880500800119080025902b8b9001c6cdb0000140800649014428802e0800445008b14801408028310da19481321a83d00012a97bac002204fd2800080801b9100084880180800a810178e8805e08000c5080020b074e2d003c084056d000054801a08bd127000020803c08211bd000928824a080382101e0b4811a080004708000a7085261003208010af03a8148066080010f028010801808007f70073c0802403b6d80006080183b00097480a8027e14009c0f1b1400c608302b30001888160,
  0xaa55440058080d8bf00015c801208013f300106880364335fc007e081ab810000f0814432080800ea0f4c1400024758b000400804d8d001230800606840c0030083e7d90002dc802a080660101851080500800049080022d1fcbb10030080b8f9003530802a08001eb02ffbc808a104bd8002a0800191009efc834008030fd007c8c841c4ea7cc001e08014d502ab608028080a4b9008fd080240802e25000e88802a49bf0c002008084e3000b9c8012083f367000070801e8c94bc0094080040f0ae7a4800e091e061000010809c08135e50033b8806460b8500026080696b008a74812608195ef0001588064080299b015510800608001a50e96dc807a0801421003250802a08002ab03b26c8042583a7800101feb8800800806f9b001148801006c64801920800fa156636480aa28366002a00413e001fe080044500a39480de29267800640d00e000b408001910268c8800608009ad0046148032,
  0x80006505033480360801c19054f00804206ed84001458631c001811e7540024262dd400180e6df40046082eff1000060800e034a540016230118004a080b6b3009f648018769a9c00d84cc1440100292854014c0b581405020b887800743b09200208080085d0359d080300800125075150805403043800201fb578001007dc580008350bb800604938f80022080015d31971c802406e91c008020106400283d560c00240800abd035f948078259c14009208026b30239e0800a08002cf01f9a4803808000f102ce0c801226957800425fc44c000a08082c70109e0816e3ce7cc003e301b9800a6080155f0023ac8086031f3006600987d00078080612d000340803a08de4c0062080789500b8d8802a080118301d9ec803a0800407326f4080360800ce335823c8012081c67f0005d08002,
  0x179ed400021b1c400148082f0690001b0808a082c64d00030c819807c9740042875808002ca04e10000a08009771182fc8002080183500ed58807c08001e7022e0080bc08b86802648aae40002e1935fc0032212f00003a08b1ac005a0800a67002448804a08fa9400dc0388d400da6795f8005a02600c01800d571c017a0e6bd00006074b540010080f2f90009fc8012082c26f000360803008013070250808008776530002a0a0f2c3000014804608018e500267080668f2b3c006c08017d51395fc801e080004708004810ff2d101380800b4703504085960a429c00a25c4850006408006a1002d48806c08019a9005df080120800047080015d704cad00183092ac000e0800061b9b240802a053da40016083cb8f0000c08102080094f00a104803c0830c7700083480961e7f08002608247c100041c801608038b700276080544806a80006,
  0x21294003c080070906455480320b32300046080152900122480b0080d973000494802e0cd36800242cb8c0002a0775bc005601a3c0001614247c00500824ec900067c805e0803b710019f8810eae9bdc0090080041b8b389c807208013df0636d880321ae96400120243b0000a125dcc0012080028d03214880aebb93bc003208003fb007c788012082393b0000dc80183a0edc001824830c005a0832d4f00076080360800a670bb72c84c259105001a270620c01dc1b815c007632b098005a28293c0042080a9c1000390800e0801c330026ec800a081110b000360800c08004272c4378800e0800259310ec480100807bf1007b24803848351400e402ea9c002a08002c5032b408012086e7a9000034802e0800aa90381c0801a1a02ac00160803c710184e080060398f4001e08004fd00f7688048bce8780008bca758009a,
  0x533d00004a22520c005411eec4001e0801fd30029988016080ca0900018c8012080139d3607988048090152700004880420907a400b41afe8c000c0879cc00b60801039000e68801208d3f0700001c80ca250680009008006790256e08092110c44016c0912a0500002480d20800dd30032408050085da7900016080460a7f34000622606800140895ab90000208022082021b0001ec810808002d79855fc847401b39c0156784ba8001e08004bd009e7c801a1187f8000c080030501b13080120c272c001c0800d8503e1e4803e0849dab0002a8801602dffc00a8080116f0029048036080396b01227080bc0bdb18001608067cd0072b4801a08009710070588018089d68001cbe3e90008c0801445003d2880b40c1eb0004c33c1980158080095f00311880846a4920019817b09002460debb402c201f86000bc0801a110e5e08805e,
  0x800e4b00280080221ded3400380559c40022028f6802f6378fa4002808005fb0a200c818c08001a302b26c8360080181d02724c80f00802c6900114c805608186790005688042082f92d0007cc80120920c0006a0622bc00140bbfcc004208002330529c0802e082c58700012c80260802543001418800a4eb8a400320801a6b1fc760800401bb5800200800af100861880ea5d734c004243c7800036080055100f61c807008007130cd71c8098080b72900847c800a08000c11ea2f0800816b3e000460b447400862c430800aecc45f4025e01d0f0031e01c99c01ec2c0ec4001e0813a6b0000e0800a13005c003cc8f90400600800b470d299c8008141efc007001e924001201f080002a080501b01872c803c233dcc008404eb34000608020ab001620800cc628980090084d98009e0802db30014fc8016,
  0x1c864000a0805fa10003a880b4064a7000f248277c018408006b9004bcc805a05739000680b7ec00174082d7c70002c8801c08018351d89208032029bf40028038dfc00660d57e0004abc0c2c000c0800be100da0c809a0801a7b0096c0829c080088302a4288070855198001e080ce7b0002ac801e0b4810008608009710280248004080b683000234847a911c5800028aca3c00120800277023980802a0800565026f0c803436390c002609676110000288030086e4fd000068802208005d5014c04805608000c10299988246084fbb5000104801c1ed2fc000ead8268005808082df004f38801248c69c00d20800ef908b890802c8539480078080949f002e888016080010f05453480800800eef01204480060800853002050802e035ed4008008075f5005324805a08127b7001e4080060443b400600800199080065300f2b5002e0a0de8006c080004f080008b1173c10020,
  0x807225007ba8806628791c00120802d89001368801e4e9b640012585a98000c0816b49000e708026082a3fd00062c807608195df001f3880ec6bbb200030080531d0002c08012114dc4001685ce90005a080dae7006c24803c9a1784006e080077908d358803a080ad050056f4806608048550020b8807808014750999d8821c072c0000b008001b124f8e0800a7a0c1c007a08004e10401c880120800c5b02392c830405aec4021c080271900378c80260bd89800f00829ba90009f8804213d8cc000608001c100c6e880521b79a4005c0802659001aec801208005154e88e8802e08009c720c0f4806e08002f9004ac0802a08065ad01e3d4805443c9640018080295d0017bc800a1aad8000ce080016108005e700e9250088080050b004efc8044080074505a28c8036080003b08003a907ea61000c080489700102880460800a39008f4c80501563d4013c0304bc000c080127d0043d4807e0870f930000308032,
  0x85f0b30000a4802e03f318007808000a301795880120802d4900252c807208005c901a7908008080009d0800139085701003a98850c005612a120012c08015250069088030abfbd8002a0800bb702b8c4800408b464005a233e98002a06f2ac003e5eb968000aaad03c0014082b03f0003dc8030084ce2500006480d60813409003300826c0804bf10016b880ee0a809c00982d88c4001808019c7001244800a0801a350244088090173268000c08010f30272a0806814e070006008005173cc79080a608023b100506481103bbe5c02c40801c2b0031c48012022e38008808017d5042fa880aa1f100c004e080ce8f0003388078083aa0b0000b8801c08118fd0000f080361271ac005410a04c000c0801d5d006414805017e10c0022080083300e7c080126ec40c00b60826c8f0008f08262051a440042cef92800c808007cd447758815c0800e750018e08004,
  0xaf7dcc002a0800b8d005298801408013810013a08018080215f00139080065bb15401261aac68006a080d3930003e480e016e79c0126081d0770001e8845c040b40000cc3c4b8003a0801cc9000d8c803c09d3dfd00000c800c0d98b4001e31963800140801c1307b340804e0345a400960805e2100068880fa01d0f400b60800a5700f1b881e00801d0902b9a8803408013d50129f0802a080024b01bf3c801810464c004810c05c000c04beac0020080259f016e4c80460801a21000c788090080043f003828806009302dd00001880f803ed6800060841a5300004c8046086dc9900003080182ba6a0009e949c24000c080a65d0062b480463ae180000257bb6c00e208047990066a8806e0808f3f00175c8418080d88f0001bc802c2635e40006d66388006608020c30233d48028083f5530000b4843a08008a5002e58800a08017cb00150c80080204f40018,
  0x800a970a5a60800c0b3848002408000e5044480804e091d12b00001c80041eb31c0030081b59f000294805c0800b6500764c81185f8c4400c608dfc1f0000788008080269b01382880420802441002294800a04f860011c01bf6802b686454c035008008cb00733c800c02e844000a04c6b000141699e8006a09e387100000c800638536800080800be90051088024080483d0132b080481b490001180800071129f3080500bb490003a08007ed3ec88c80140800e3508b9b480520800b990325508050181690000a0803c430003fc80688befdc0082080020b0117a8804408055270003e08184080016115ac98811a0811f5900011485dc08026ef002d0c807e0796b0005a0817c6b00015c80aa0239f800061b0dfc006003ceec00700800191033b4c803808016af01073c800a08017e9000d0880200802dc7000a288018084b6a300027880460801a7d0267fc80140bc734001c,
  0xa9db800320800d2100283480648f1fe4000c0816a0b00021c801408005092602dc8012080017f01017880600822ab70002c8807809e0329000008800a0800bc3001a648042baafe0003c080106950a078804408116dd0000e08018080032b080048b012f110012082254300060480464f77c00044023fa8007e080e183000344806a9a918800f80211a800b4082acbb000070802e166e9c000633dc68003e0800065080023904634d000c080205f008f2c82860800a49c670c883ae0de2f40348758a840038080491f00500c8006080e0f90001a0800608003b9008c3c801c0947af700000c801e0800a93003060803821dcd0011412c1b8001c0f885000320b404c001e08074a700511080160a7ae40026080a723008798800c0ac8a0001c3fab48000c0800335080038b00807100800800373214af08084bfdcb800360bdea31000004801034199400cc084709b000054804a08032b30254f08018,
  0x5d6900032080078d55154c8190091cd4009829aa6400180bb3c7b000004801e0803f65003a30800c387bd800840810523000790808808fb8000e0032a4000060803847040e1c80dc080028d08002d700c50500420806631018c78801208018770fd2cc80562ea31800163356940020080050b1fe91480340801acf00363c80142966bc005a0a5d28004008000f10218e881fa5a42bc01c608018f501069881e20800c251c532c81ae08000a701f60880c201e1c4006a080045d00d980808644023400421fc9d000402a9ab0000614e7f40026033268008808008dd05c5c8808c01c9f0004e080332f00d694800a0800133080028701df41007a08082b1005c24801c08270c10000cc802608040db00c008804808030cb002e28804c180000da723e0803e04e7dc014208000970b57a082945eafe8003803e318003c080504501c99080be0801e0b003e6481c208002f9006cf0830c,
  0x80a4d10086fc800a08317830006c080440dacd800960807883000d94802e01ef300018080a55b00090080140b226800484f9af800061cd9b400045ea0f40018080061f0f39fc801408002bd08b06c816e08017e90d1900817a132e2c05700d0abc002208003d78e666880140ceb4000280280b0002a080030108004bd005fdd001267858800180800c2505b548801a1d7cbc000c119194001e08001c90132408022029ba400e4019d0400ba0a50c000140800709040aa880163260f400a808019510be2b48006c49dd0004e03d61400120800233080025f0098d1004408046d30027588010080e70d000228805610c19c0028080142f007b84803608000c705c0408060080011b33e280802a08060530045e480120fa3980014080cf6d000fa0803a0800d814b9b94806072b1fc00e408036ad003d5c8138080183728935c835676b698004608004931a45ac8036,
  0x1b42540074080035f0134b480b8936774000608001af215460844c08072c7003c68800a05b3d400920800c9d037e1080300449f00016080010f193a34818858664c0058bb65fc000e08005a706be78803a0e01e4001e08015b5015dc880301978c800200ee288002e08010c9483c2480f208042cb003778805e07a0040126080c5090018f08050619b10005401b18800125abfcc009608003050328e8806c086d27d0001a0810e08006f1005774805a0815dd9000710817808004d5010920806008006df172320803c0800be902d258801e45879c018e69ab5000040808e75010b18801e081882700153c8048080145905a84c80925544e80180080b1070045e883580414d8002c10963000063be354001617b008005a080b0470048b48128403c6c00281ef4d4000c08008710337d4805460747c001808009f70de414801801cf440188,
  0xa0ebbf00000c8512b1095800883747d80002080057700a3ac802208000df0135008012080013d080065b00f5c5002aac0d88005408002b3006120811a08133bd0007bc800808004cd0f437c804841945c007221f718001c109350004408001c118e638814202778c005c24c0440046020460000e0844f5d000404805a0800f5b001df080040db888002a08702b3000084826662ef88001e6ddc0c000a0801c190e7e58802008025f7004df8800408005bf451cb080242a7038008456ea400146085ed8300022c81f80833fa10008ec81480804d1b003264800e08058a3001e8880180828dff0001a8819e08005db023d7c80302ef00400280802e5701c5fc802a080013301d658802a0828bfd00018c80180803d2d000a74800c9bdc3c00680802b3300e23480dc0808d4100069c804e0801aab002028806008010790032b8802a2a4194003e234548002aa36994001c05b7f40024,
  0x4712801000811179001278811c09ac1000600acaf000fa08002691727f48182083f1670000c881a80801639082248806808068030012b880f4080398300ec708020081635b00143080b40800287072db880b8080b53f0046f8800e0f0a24000a08020ed00b448801e08001f701317c8044080075105790480220800c310504008014080028d3ff78880180805b49000d288004548be0004801d250009e0802beb00394c80d008000e9014d0c803008355c0176081a903000908831e080033b02c59c816025212c00b61df08001848b3ed8003801e338012c082f8bd0000d0802408013672456c880280805cc900046880540804bdf007fb08002879f74005804a1e400503dd354004695f7f00060080009708000ad0b4db100ec094b88001c0802b9701e6c0804a446b340058a3fc8c001e080654b0021c0804408455d50004a880607c17c80072080cf790003a4800c08004490035848040,
  0xdfd04008002e2ec01320838bf700045880a008011d135ab58821213405403beabb4a8000801bd28001ea411540094080010f0482f48014096e6b500002c8052ada318002a216b3400c801d6fc008a08001010bfdb080463adc34000ca22cac000c080028703f33c801e0821ad50000a880260800815001cf4801c0800443108204803e17498801b008004bd00360880e208008cb00d32c823cba67fc000a08005db0039d880246f8a00000e080136d06524c81d45c509401c2080127d043af880fa8a2dfc002601e6980040080051717d138805a02b29c000c083431f000234801e020010006008009254aa8d080488aaaa000502b910000162226240086080bfd50001a8807019de080018022e780012b101ec00489dc914009e08001cf0c3998802e962e1401100803ee100896c8012079da800f0,
  0x81f8ef0008d081580e6ce000c0a5c760048a106734001a08001370800151015819007201f7ec003a08005cb377580801408793800b22b854c00060701b8003c0800bfb02a0f08012080277300068480262d2300003a08005db49ad0c805008029c3000a9c809a0229380030080006b1d65c880a801e1380060080040f080057700b4a900bc08014b10ed0508006026e240060080023302a55c810c080e2190060b4807a080033b174568803031430800600800b51053c0880ac080010700e880817a080030500ab3c82fa080035b020f588324a7f010004e0803f8b001104801e0802ba5004248801404e1d0000c080004703c998801e080d7bd0006bc800a0840897000408805001cee800100800d130144d8804408053ef008aa0803c08307c700008880a608009eb022b84801e0800347004da080083063b00070089cb5900003080680283a000904e97400024080d8bf000b98809c288f40006a,
  0xb78d080018082badd0004b8802a8f7b6c0244c1641c002c081161700038c805e2626f8001a08018df268d8c800c126a2400660e3bf0001008030cb01ab50803c0800655006198800c0800d8d16bc00808008936cb0001008018026710001e2a995c001008604130000e4800c08837400180802e9d00194481080953dc048208016a9201f288006095b4c000a572418007e06579c00120895891000018809c0803001005d6081e00800283006a20824008001a56f6d20805685279400cc080006b313384801239d718006c08020a1004a60800408e098f000048802c1d6cc00016084f00f0001a480140f4c0400340808c7b000e64804e0803d1f02a1988026081471900353c800a0800419009d9880200822fb1000208803629dc14001e080013d0122608054080275f00186880040851d09000090823008004ff00347080840544a80012425f8c000a08000ef08001c11e675100c0,
  0x804db100436081c6080cc610002dc80120800427ac6c5080540802b8d0028f8801e0800a21913d648032055448003008064c7000f98801203c6a400363b1b980118080051b00c6d880a8080036d00439880261ba5bc001e89599001620860b400180831735000764806a0808f71000798804e167c4c000c3ac164008a080165501ff2081ca080015b4c0d2482200225e4001e08001cd150b108008080ef6b000380800c0c198800280801223001f9882a80807efb000388803a11c07c0024080007f08000c7031dad0006081da9d0003008036b23c8c000e08002e7144b68801ed1b82c003c080521b03431c80467414c8028a0810a2d00037480241c53dc000a0803b1b037f38802a34119c00120800cc71584f08078080055100c960806008d6ddb000060800e0801999018cd4800a080218500b610802c0842cd10002d880060816b0d00014c80240b027c00ba08012b902c8d0839a12e994001a,
  0x11cd6c00da4c5a70007c080cb290002b880300803a13000ca880320808747009c2c80360800d8d1ecde8801008037c90262c8801e5ed97c009e080015100b350807e08016970032e4803a0e4c6000240d31e8005a0800dc903e3ac8032064400002e3eb56c0018080028100ec1c801407364c0082080049d4224488188080044f025378818a08139c90004a4808608012c1000bc880ae082a3c70004fc81c20801d890044a880f608001150237c4811e0855bfd00003081be6811cc000a0800029080025107ff81006265798c0022c313c8002a082501b00093c802406c62400620800095029d2880420ac7b4002408000536b7e0c8052080052f00586880420804a5701017c803c8be5040188034e2c00649a3f44020605a308000c7adeb000520800f291798748044082134d00076c801c0800f4f2b7cdc802c080013300e0fc802e0496c800320c534400220937ca500003084e8,
  0x8004b1aa8278800220e3e400dc14d5c4003e08017f50a0a9080244e266800280800283006798803208016cf00f6048036749048006c0222b00118be746000082f5df001900806d310006908012216414000208017410acf5880160802c390090b480620802cef050de88138026ab80010080181d002ce8803c89f250003c0801849112ae880d4080013d069410846808000c52d66e08024080016f011ed88030082426f00117880ca45fe7c0012162e400006080094d03fd14808601a5e800ca08010c9001cec804469721c007e0804f0900ddf0807e081adf500022c800a0288000008080221b045350808232e92c00240800fd11ecb7c802a0a1e5000120800d2d0ec934802a9da9b80072044dfc003007479c001259b23000aa3b4c14031885f06c0366080031303d660801c0801c4b008778809e957ed4001601ba80001e,
  0x83ebab00003c80265ff54800060809b1d0005e4803c0bf8def00000480dc082b987000abc81fe080275500192081fa094543500001480dc08000d308002b30a8cb5002c05adc4006062f764006614dcd0000a0800b2930fec48044080c7310002bc800a0814a1700186080200802e6f000620803a0813d8300012c803c057594008a0254a0000e1bef8c00460491b800980800b5d0047c880b8086defd0001c880ec094900019e080047f3ec1ac81807f7dec00100815605001c44800208010730163a080340801597011e088032080909b0029fc803421ed84002608002ef08003970061a1008208004451baf14801a0800313193cd8836c02fdb001a81b114000180774900030080043f023eb08030095fe3b000030801808000c1080085f016861003c08ec98000851740800c6032e6c014208069e500025880fc142bf0017a034d6400140806da500044c80583c1bcc005603bb580088,
  0xefac401bc06b35401e60acdf0004808244f300016081cc080037700d39880140e5120000a068ff4006e0802f7502e430804c080189d0290888060082277b0001f881980802b4b01d238809608006fb01995c80083e40a40090083a1230006648024080016f21fb748028080011b080016101bb350002080ed55001af0804ca703e8000208008f5067dcc8022095a9000800802da9000b5080be0c67ec008c0e37ac00ac0800bf502c69480d8080040700378c80e007f7d400ea02ba6000e8178ef001946288580144080019943ece080ca08013f30173f4812e08101590054708136085e2010001448012080025f00f1e0804e08007cf01e7ec80380801f0d001714805e5239c8001e43c884002008000b50d019c804e1caf80000a04d43c00c218b308010c0800329014550812008005cb078030816e1b2b74008608077f3011818804808000ad05d5988004080075512549080f6,
  0x90d0b100001c80221139a000180800425b40f3080080800a9f7c92a0801c998aa8002c08001a30ee0d0807808009770909a080280819583002310800672537c004a08001df379070801e080b04b009454801208001390216b0802208049df03402c81be0801279024e508406080051104ead48026cdc3a8000a13eb7c001e080020b03fbe880560cce140010045ccc00780800047076c8c808c02ac4c0016080016f16d80881d6080120d001f3c80060800859171070802a080150b00490c8016082141f001290802a081d933000114803208060cd003878800a080a53b002dcc808c24560c002808002e700a3bc80440800dd50025b481aa5531e0013205b4a400642902bc0006080063d04e4f880020804e9b001bf480160800623009d988050080218500fa5880880800d2b00a668804a0bb5c930000048046131538002c028090010608000e5102e94801e080028d347f88800c0806c5f0009308012081fdad00030c808c,
  0x8cfa401c0080009d241cec8134642c2c0192bbc49800180c1828001c08178000962458bc00ce0806e33000e0880b40e5af000ba08007b5049004800608002591faf9080700800581815610806642b28c0006085b331000078801802b488016ebddb840072080201b01eaf88072080063d725f7c812e08bb09d00002881cc08003fb63add080f81cb3e00082094c5c02f008005e7b3c8c4804ecb10a000360ed14c0006244888004008052150005588008080311900eb7880183685d8001208004930045d480942a0c240020090c5ef000034802a080010f2b1e28805e080198102316c809c0c1b8400180ded5c000e081ea9d0001588010080058f00295880600833391000138803c2562300060080003540fbf080d2080ebab0001a483cc0800a85094dac802a081c117001560807808001f75af51083921d4b0c00a608006c506138080360800af3008f648038,
  0x80109308a10c8042085cc4b0001d0802e08010f30d653c807208002b3008190805c083aa8f0000c8814203f564003881f76c000408034970006e480420815749003168801e0487a40060080df7300042c80120c6258003e080b2b70066f4814a080008b03d358802e0802ce900f834875208010a54bce98801208bd6010000348012080014b4a92008096031f24003c0800b2d003a34803c46d05c001c02d234000e77e5b000100803455032d30800c7915f8000c1b54c0000c0ded38004e07c1ac02c6080002b080033d0d2701007e16fc7c006601f388001e080016700b8c480040c9b640012651e7000600800b11001dd0803e1583e4022055ab44006008077410004ec811c166dfc004c08012b902376c80489ee434001408040db007e748006081b36b00010080220802f4b00050480080803c5b010cfc803c0386e400c04063e400ac08000535ca9248134,
  0x800b29005f1c80ea08001c900e700801409f6580012080022d0e9df4803a08400310000c0804a08003370057ac803c08410b100013c80780797ec008e080489b001548801e128304005a0808e010055688030908628001a3b4af4000a020f10005408008dd008328806208bc96b0000148004080086900453c801e0801867004b608140080040700436080a808006cd40c930812c08014210039988210080205107181881c2080980b0004c4822e09cc29d0000088088080269f0122588012050c6400a20ab3c0001208009a301a79c8044170084008e080016100a9f88030239718001205cfac00329a0c3000520810a4b0006cc80660804f7b00036080301692c0004e080fcc500600c80660800e95005118802a0806f3d00ce4c802a0e07f0004a08097c3008f2c801e8b4aa00036,
]

theorem S0 : RSFrame.seg 52065211000000 52065211997806 0x410400000110500114000114100000414410014410104104000000110014410104104514544545145515555051555515514555104545141155555544515545155155145155555155455154555555505545144555545555554544555555505455554555555515555155555555555555555555555115515545555515555555555555555555555554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555555555555555555554555555545555555555555555555555555555155555555555555555555555555555515555555555555555555555555555555555555555555555555554555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555515555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065210991808 0x0 D0 7638 = true := by decide +kernel

theorem F : RSFrame.finOK 52065211000000 52065212000000 52065211997806 0x410400000110500114000114100000414410014410104104000000110014410104104514544545145515555051555515514555104545141155555544515545155155145155555155455154555555505545144555545555554544555555505455554555555515555155555555555555555555555115515545555515555555555555555555555554555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555555555155555555555555555555555555555555555555555555555555555555554555555545555555555555555555555555555155555555555555555555555555555515555555555555555555555555555555555555555555555555554555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555155555555555555555555555555555555555555555555555555555555555555555515555555555555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065211 * 1000000 ≤ n → n < 52065212 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065211000000 52065210991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065211 <= b) (hhi : b < 52065212) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065211 52065212 RSData.cov b hb hlo hhi
