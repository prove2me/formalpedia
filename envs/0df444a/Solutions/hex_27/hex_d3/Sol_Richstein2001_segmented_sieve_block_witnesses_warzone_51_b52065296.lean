-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_51_b52065296
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:51:11.238002+00:00
-- url     : https://prove2.me/submissions/7c228f65-885e-4fbd-89ee-8f923ecfd277

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065296. Every even n in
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
  0x80f043003ffc808084553c003c0843c63000094804008290cf0008dc802a0bf418004ac717340016080071305bc98800c0808df500db008030080040f0221a0802a224a6c006c08019ed0017ac80440801b470015dc801e786fd0002a0803a7900588480120801609000b78800c525b20001e411e14004008010910f9c24804a0802ab9005b708154080220f003d98830808017e9003398813cc0576000140808ca700a6b8801e02533c003c99ebac005e080358d000af8805608215630002bc81fed535e0003410001e710b4f8800c08001d3080036d00afe1004a080bf0b00084480a01d427c009208003050926d880120d274c00b4088a8c004208063410084c8800c0800abd008d408048080d8e900103080108da6b000320c560c10000048004085491d0002f480303226d400304b33e400240d1634000808035d500509c801e080110b007eb08058080556f001860802a1d316c162a,
  0x814bb10001e4831c0800065036a748012082b661000108800287f2bc005e08001cf08004bd007c99008a053d0c04fe08080db0018d88014080283f000910800a2b7a3c000c7ca0dc0026b42198001208003470142cc80060a159b90000088024080284900c1c08016081d23f00050480320802ecd002b10806608f3dcd00002c80120810f610001c0800c0801d99007718802408012c115b9e0804608001b7052314800c3d95840050080044f0394ac8010ce18c4000c0813919000b7c800c32952c00146b951c00061c9498002a0dfdcc002a0802e0d0404f0805a0804c6100809c80249b14f4003c084ba1500021480540809793004edc803a032be0000e024c9400040801ca3002844807a080139f01425881ec029030001c08170650001688048080002f080016f05d2e90096080036d00ee44801a080161b12792880600806d9900125880900804ffd00288880f602e47400586c300c058473fcfc0010,
  0x84e251000098802e0cb4e4001e0801345006ae0803602fa0c0012088a70004e080002f08001611c68e500187cfa34006c080401b0116f4801a94e458000a0800bf58bf3a4800c39ba84006608001c908001f70bfac1000c080b467001ae880ba6105e402060bf2b8002a35c4c4008408047fb000544802427625400220808759000cc0803203d04c001001f044003e0804e530017c0802a080026b60545c812057ff4401720801d090026e88012076e0c008c080006502927c8036080296f0010a0802a527af40072050c38008e0b4b0401b208027950083a8822008b0f80048080036d0800685004d5900500814dcb000118801c080087111a84080020800fb50013c4800a12b088002c094d5000220d9d1c007e5cb8f00062047adc001c0800409034f44803008017950d353c801e6e8248004a2326c400241b214c001e0862b9d0000e0816e,
  0x8002930262ac80060808f23003298800408084f1000270803c0801159273348800c02292000b40804b0d00e9e88026080094374911480e8080f0350016448102080003b2d1e1880f605cc3401da06ac080360019f68022e63a1dc00080802ddf00b474804273995800240801c27091a00801e0800fa7116a5c8012062aa0002a085f4f70000648018c8b2a40046080249b000810803c080011b05257880080800f5b011038802ec1778400027d8b8800120800ffb0da73480067d9e2800040800a7f001bf080380d03000078080065b004850806ada86bc000e06b4a0026a080811d0040048024080703900fbe480341b411c003c08000831458fc80540a6aac0014033d6c0024081a3f500008c8090080252702d2ec800ab862180054080035f03b25080de893244019a080292300334084aa084796500022c800410b7a40002408ee0001608001670bdce4803e,
  0x80013da4605080762a9ef4002c08013810131ec80060800c5b0aee8080780941f000060808be10016c48028082b2470004a4801a08000ef080011b024e01004e25813c000a1a44500054362718004208005db014a84800e2d3ba8001c08004552f4630803203ebac00305dcb14002a08007c90b1328800c08000a70800137035361003a08281150003fc80081f195c004608000b51ac19080660802f29006aa481a4080081525b3cc8050080c3070006a4801c083137f000894808c088ca0100002c802a0800ad90022d880a00800b1b10c27880440db8b0008415d17804a4080109d031220827008956b7000040800c0800b47033d18801c080057720151080a2648bdc00140b3144001cc0ea0c001e607ef0000602b8fc000601f698009c364d4000140d7de8001c121620003608009f7823914806208002ab0090b081300317d0001a08001610274fc80661557100006,
  0x281e400340d451403a20e041801703a65b8000a080823100027c8044b9477c009408101ab0002c48066080d2590018d8800e0858e6100002c801829bf54000c080201b008494803408001bb00806480300930c0f00003c805a080348b003048802608000a7064fcc80180849dfb0000348024086093d0001b4804208000bf07c7f080ba080535d0003ac80700800b6f002c64811608002bd0068b08064080191b07cf38800c0803db50044108096097fdb900000c828a5557900372073f7c0112081063100091880200802e33012b38800c0801505003950802a0669d4001c080000d195804802601ea78001608261cd0002348060aa95a4006e08001331d2910809614d9ec007e032e48001c080020947d750800602dc3c000c345d8c002a5137f80030126ee8000808366dd0003b880b4387e6000160823657000474803c8cc18407aa08839801a40353a00008,
  0x80040900cf30800206bdd400ac032b4400ae151f680020080033d02708880ae0802507056c3c805e081f80d000de0802c08c0a070000988160080299b014b38823408003fb00e76080489ba6900044c816e8001e080d7db00571480060515c0004e3eb3b400120830553000500800402b03800547a1030003c080025106c168835c08288c1000560807e0db4b4000a23ceb00008080046300d60080120cc0ec008e08005d108005fb0036c100080800f530b1c10823e08012310f1e6c804402c35c008808000710a7b148296170a70002208fafb700002480aa080bcd10007e880781b2108002208009f593d134801e0aabf8000608065ff0154748008080e257000134801e42d2d0001c08004a33bbc0880260648c40064066b94000c041c94000ca08cfc0062bac11000460803b5f01a69480d40862687000034800c1a1f5c00060812f8f0009888462,
  0x174ddc00180808e73001a9c800408004cf01cfa4801408008cb001d1480ba0804243010a7880b20400d400f80800cfb003494813608021e500499880e0080037700500880100b9a7800080804133039308805487c7d0008e049e9c00743b8abc001c081069f00093c802a0802fc30005a0803e0800655019fc482ce24475800120803c8502025c80244454ac000e0800a49016880800c08004cf4c6cd8802a817ce404260801d1b01070880460843d350001d4801e08c400007e10c50c00e427b664015008004a90040d480440472b4008a1a4500003608009350168ac80ea08006a1c9d540800c0800107080011b07a1e90040281598001e08184f9002124803008000ad08004690205ed0014080069d0f3eec801c01f194002a0844a650004c8808008000d30c0d78830c0800755062840805e0804f7503500480060802c2f052008803c03a98000a20802ce3008544802008007e101276c801202c0180094,
  0x8197e100041c80be59c8980006bbc2cc004804fb840008c7243c001c08000472dc5ac807208052270008d0806e2bc364000a08079010009c0808c0801f0d18aca8801c04a9700008219ce0005265895c000c080017508002ab02706d00f0c9036c002a0800b154d37f080180800119080040f02d0c1003c0807ba1000228823c08009ad09c8b081fc080018d3d1f8880184da678000c0800301004ef08008080007f09bb00803c080039733c2a880ee08031db0005dc80960801021271c80818e08083e90034248010951f0c001e07f218000808343d50000b8800a08017411b3a2c806e0aa0a5b00000880b2a5b25c0072031a400008080312d003fd082140721980012233004001a0802033000b3080700800b6f510270804a080059900ebc4808a08008a535ff08803026883801f60808d79000894812005b734024608079ab012b70804e08005b32ff4cc802a08001b1017220802608032cb00e09c803c,
  0x800053057c84800208136db00343080160a16ac005a080468100039080086a298000a0080013302f1c0819407fb2801cc506280002655109c001e082ca670003b8824c08002c502116080120c2f6c00220d23a803c28f9854000610c4a800400801ecb0008588068574d9800ac080000d11cc40801e08001010106bc802a1afd3000420863bdb000054803c091d3d3000024811a08001c93c0000c28808055fd000810800e12c1c4006420049c001a06f0580034bfcbb0001208018d900546c802001ae64006608003b917e4c0800c114548004208104bf00251c801e080ab4d00192880700804ac5033cd880060e085c00c00327e40002166e28004208000bf013994802a0804eaf0015e0833cbc85f801140800647a77f808082090234002c0806157007844800a080570b028710800c080028d02cad88338033038009612720400b4,
  0x80115f003bfc80300294ec007e080562f000d40804608324d10002648050039604007808000c1090e448018082c3a500005c800a155820001e0800d81045bf4801208002090142808048440c70001a4905bc006a0816cdf0003a8805608040db033d9c80280802afb0023dc801434682c004e0cca48006408004091180e0805408005950059e880208a2998001809a7a8000c2723b000043babe8035a1172dc00081d405c001259a2c00046080c253000174802a08004a90032a08002079a74001612e1f0007408056ad000488801c05cbb000860811e1500178c805a0fac9002d60831a9b0000f481d2080025709c600801a5a63c4004640ac40005a06d43400261e11c000360811f8d00022c8016080035b076f68809c0800db7677cd081b86c7f0002342dd02800100290b80054372c9000aa080036d04aa448004,
  0xe8924005a75d9b8000c0808153002ec0801809c5085000010800408029e9000558802a770ff4005608002bd0f5b1881fe0800d79001964800a0800095029388800c289620012e08010250017e4800480d78c060e0198e00034080844f00052880540804d9b000db080088722400082d6758c001271cd48000cc5fe80005022c42000580809d97000e10805c255ed8002e0806b95005e2c800c777fcc002a2430900012019c44005c0421ac001cdb234c001203d7b80060024a98007e964434002a0800c9501f7b8804e081f6ed0003fc800e081359b00175080280805245015a20801a0841e7b0001048016132000003c01e1080002080975100124c801e080dfb5000608806a082b67f00021c802a0800397023d6080923a964c00540804fb7000f94811a1ae360008208035810144b482e20800a99002dd8804e08011ef014d0c8590,
  0x80440900ae3c80c808009a302890481720b055003c6080017f014ab4813e0801271022ae88066081834100030c80141b592c00040226d40024080098500362480620805f2701dc0080d80f7550000a08001eb00bb748026090d467000010800c08004630bdc58804c0801f670470408054080076d00a038805423877000de4a211c00269e0438004c0801feb0015f0806e080128f0148048018081d9dd000c748022080002508000e90bdc01000816be30001299eaac000608016690068c0804e0da4ac0042cdd6200018030470002a133844011e08006d30565e080200800373014020804e0800c890cdfb4803001ab0402e6021b880278080961f0038f8803a4aaeac001208001611d007080ae026b440042080018d24057083120800aa902f4fc802c036094002410d404001808051a1020a2c804c08002dd8b3af48012026f40010a1e752c005408010c90018a4803c,
  0x80064d005f28800c0fc5a00038098b0390000108006773cbc0096092ee8003a02553c007a080c0d3000f70827c13283800340801ad7019590800c19f038001a08401c001c0806ffd0018fc803883452c00060802e39009970803a0806b39005f4c80c2080060d005f68805808007ed01d178805a030a5c0002080009d030b3080100803631064cb080241e0918001e08008410581dc814014fe64020e08193fd0004b08248025f4001c008024dd00ad4080b6080fd310004b4804c080cde5002a6c8018080c917000abc8038379dbc007012cffc00380801d8702aadc807208000e903d288816606336c0012219a68001802f658002a15861c006008000710205bc80500f0014000408de65b0000248080080373f001c64810208000352d1fb8810c08063170023d0801a08004a301c97c808a0222f8001099c2b80024080006d7ff8c0801a08002c50617ec8004,
  0x2a1ed8003008d64f9000018801408003d77f6280800c0207c8003c0226d000069d3424008a071f90000c0800065058b88800c08011f5002060801008000f1022080805c750d28008208007eb00fe4c8002272bc000be0419340020080012503124c80100f0924007208001cf983100808008000bf017600801601b4bc00b404557c006e098fdff00001080b2082146f00015c804e22bc30013a742e1402b21bc8d8015a08004ff00300c800c11586c0044080167500463c801608007134ba78880300800679b5939880dabadd8c00640a1a73f00000c805c02e52c00a80800c113afeac8084033cd4001e08367eb0002308004244b78000808000c5372b38809403e67000e4080051500613880200800e350518d880220aa812b00000c80da084f0d500007080120800e6b001fcc801e34fb7005e009cc90008634abf4000c0dd66c000a,
  0x2f378003c08001afcff0808048023dd0000c08009231461c880786a4558006c0811791003130800603cbb400480800ac10bc80480480809b45000184802e08003f52890088018080033b0536e88038b4447800c00801073018d58812a01c2e400d4249f640016081799f0000c08006046d940018080e0b9002ba480d40801709001f4c827605aef00204080468d000e38807008000b508000c5068389001219d0ac002a08b390300003080260800449006f0480fa054510002019f6d0000c0f91d800e458a65000420804c4b01253c804c0a740f100000c801204e210002608030c70027c4805e04ace8003c08011ef00321080360b01fc01140808c6f0014048260081cd150001c480b2950bc8003608016250094a4806059e9bc00080810c4b0025ac80184132e401000804417000864806e08021e90040f08096080085d11b88c800412a46401fa47b40802e0,
  0x672f0001208000e305729480543c4fd400240803b71001014802c188c8c0094093bac0078268f2c0026bba200005a0801237000f1c8174080004708001bb06232d02ac0800593006afc802208007eb0022f880240807c1900138080f0022f200074086838d000028818619ba7c012608010a5004c60801c0807c6701111880089b9e48000a0802cff008d54800c08322ab000504801a08008151750888132080d82300016c809a08018e5010e60805a08675dd000084804204bdc8006e08098830057d48046080a291000a808036023ae4000c0e165400140a12737000014801e08008a5001e2880360802a970070f48010048ef405ca0805ffb00283880b40800f530042f0813e0e7b1c00300803509003024802433deb400082b65f4001e026ae0005208003050800373014ae500320809527002188805402e730003c505f88000c0803a13000460800c08043c7005c48804c01bb10005c,
  0x19e3ac001c04bedc004401c6c400e8411624006c080051532b644809608139130002d0800e080239503f244803c0800d3d078634800419d7e400240836bb10000cc800e0a8410002a08001c1118294802204a418003202470400ba0800af11d9a20807208066b5007334803a081b5510000d8802a0819f4f000d44801408028bb015e0c81fe0809a1300dcd083a608000bfc4be3480de08001a33579d8804a081b2d500176c800a08005bf00a4a080080a068f300001080a802378000b43dec0801240808f710075f080660801e710da31c807e0cc6780018080116f04bc48801e1a793c007206811800140806737009f7080100801c99005010804402c1b8004c169230002407c368001a0803a5102c4ac806c35d2ec002808051f5000ef4821e08008330043d081d470d3a8028ec49b44000a093940b000018804801cff8002c08f773b0000108028b700600048,
  0x1b89a400460ffaf800d84ca508011c04130000ae04e8bc005a01da5000100802c3900b910808c45c8a800340804b07000ff0801803bd60004408002a503d6b88010080363b001668808607778c007011553c00909ffb1c0014084530500007c8010636e34001243c500014c0806109022e5881720202bc02aed259d802d45d7980001a0807ba1000244800c8501fc003008006f721c3ac802808000df0742d4806c08250d9000abc807e0803401004cb08012083e2c000606588000320802309026e04800a080085d00e8c880a208000b5019e9c800e0801639002e88804e7e655c00520801115001878802c5647f0007c47ab880014b91c10008816b720000c081551b00052880020800abd088034801e1b9ea8001e080055709c2bc843e08593950000d080a0080041b0073b083f2080020b08002dd041b9500220803c5300aba88002,
  0x88895b00007880bc09464004b6019c7c026a1a5580000658976c0010026e74001808010210595bc8048080045505427c80140896cd90000dc80b801cfbc001208003fb097968803e08e43b500002c805e085570f000120800e09373c002e07477800540a2d80002408008059e4d98800e0800509003ddc804e06338000160801c0918f7bc805a390360004810005db0700508054080078b034f68802a08009ef00b694805c0803b11003314817832370c00ae0800aa92cf31080f0083e6dd000270818203f94c01000818be300018c8042080002f04ef48826608051a7004fdc80060800ffd007fd08030080025100c7d080900805f47002290805a08002570bb6b4806c080127d010e14801c0801bd9001d0480360812ed70002a08012083bee500003c806e08017230960a08040080017b0b21a0806c10dfb801400461c800e80358c801fa080115f001324822602dd98004808000e9048768801a,
  0x839d000083ba4c0003608440d700014c805a0805e1b00eaa0806a0800e5706e85c802a080047f012768802408011470067508020080055d01987080583d56c000ae726b4c00061784b8005a08000c732a7748050ce315c0034080007f10101c809608002ab1e31b080a8082357b0001208122021514007c0800607071634806c0619a400c608002e7a92c00809c267468006c08009fd65d9f0803001f59000ea08002837caebc801e08047dd019980805004e760006c0801e890012888030a91398005213b6fc002a0c219000080504a00028049d70000808001a501d7408070080085101cda0801e6dffbc00980801993000a54801e1291b8004c0801d7b003a20803e0318ec008e081b937000a0881940809ded0020e080900804b65005cc0801c0800a670037c88020081ecb3000238805a0f0db4003a08001010171608048080195b0035d080200d65d0004c,
  0x2bb3c00620800e213c1a3880281329a8002a0b0034004e080f6dd001b48803853cc68005204133400bc17b294004c0d0254009c08001b700aadc801e08005038f52008014020af80012083058100054480281f695c005a0800e1d00117080e00b231000ac381108007208064db0006b480b008002871241cc83d03fa05c01ac130f8400060542500088080004924c840808008005fb12b5c0804208018c724ae7480a80807c6900e74c80a8080997d002ddc80845abe84001e08005c9044b588052047de400080440b4002e08007570401b88018027618000202debc010c14a5c4016e08001d32131e0802a347d6c001808006530d31c48072080043f003fa881880c488800b20aae5c02720806863009be083d2080043f004954806c080224f001acc805406eaac001808129b50000d480100482940006080f8770001e08048,
  0x1b88a800e82ff8680114085383d0001e0839208003a108f5b48018086e3bf00004c8018080c365000484800a4c6ba800201076f80004080013d28bc00805628dd34004002028c000608af03d000018803203bef4003608000c7080025f04b23900f008008f901b928809a0805c7700033c8026080011b01e4d8804008000e55adab883bc0800059101da08076b8377c002a0800313d205a0808a0fd71c007808000e52e40c4808601a530004c6b8e780002082482700008c801e080041b080049d00a7f9004008003df043d5881584dd21801b008112eb0001b880cc2d8090000a08002950128948036080f72d000f308002086c0f1000104801602592000560bd9f0d0000048046082695f0004c88024080135d0025208074080684d007738800c0239200006081a25b000e14802859e1f400600800a1379c82481400c469a1000004802e0800283c914b880327ad8fc06340800e9b016dac80560df630000a,
  0x8bffa100005c802408e69c002e08276f10004388014c1caf0001c728118007a08017b300571c80be080467b0009d8801e089602500003c805046b7840064bc622c004408001fdb4e3ec801008004cf3f4b24801208011ef441d68804208059b3000ad48036bf5bd80012077934004a2bed90000a1384bc00245bffa4001408000530fa7e480181faccc00100802e8501bfe4806e05a500000408b428003606dbcc03a202fa780324080033b100b008006250254000c06309c000e080087100d6c080240803469014bb8801e0800acf006fa480be08000470981c0805a6615fc019a0817b80034737d300008080050901a4a08034ca9f08002008bd38000a08012fd005c6480320800a7b003440802e0805029000b7c806608000e901039880cebb0d5c0034080177b002094800e0807577010588801e08005270ace1c80a6080001f08000591ab531014c,
  0x8001998c4344815c01fec401f00c390c00180830d61000054802c0800059037894802419bd7c00a2058fe8005e08021950006e481aa0800d0f07735880a808be8b500004880de081831f00030c819202fb38004201bd740002d3a3b0001c08007271312c88014307510001e0f6d3c015608006798bb898801e04b0640018039424003078b1140016080896300027080a40804c1b0049188036974abc00de080013d011cc0819e11b4ec007e5d5b28004e08000bf04dffc80a208009a30b0ee8802808002393c439880181f1d4800600801367009408801808000a30e3ad8800c0803b1100366080d402120803f00801a4d0439b8831e031b44002802d98400540802c870008648008085adc70000dc80041b234c00120803481034c98805ab25ec4005a9fa2c0003c080157d106728803202f6a40094080074f01683c805a0d08180026,
  0x291d80001a0800a671379a4809c032b94001e042508001c06c0600062274f84002a5126980094083066b0001e080bc086a633000068816c01be10018e0843b1f0001cc80ea040be0001808013f30076f0802e08002091512cc801a0800029080009712b1a1000a09a1dc0036317a6000120800029092a9c8042082cd9d000108805a022a1c009808017770653ec8004a47a440404b3adac01382e72e4005e083e78f000048803e0901dc000a08002a1023118801e080c7e10002948036080035f00516080420f0d5c003e0803f4100b060801008072f5009cc0812e19634c01420800083080013d73986100f008083d5001500802a163aac0006aea560007a080199904643c8012226348004e083d825000284800a17c68800381b0838003c47213000068e4edc004e0a26f8014e09b1f4b00000c81b804f8dc003a08155f30011588032,
  0x80044300a17c80180831a390000cc8018080346d0031a480f00800eb73b958c8002080688700066880460ec0f4006c080276b0118ec8014080057700452c802840e3b4003c05289c002408005b30ca59c8036738f00002a080015d03681c800810000df0a151c802408ef41300001c802208013930024f081be14c264007e07b54801c00800e17006ca88018080266f001458800612b73c000619827000602a0990001206be4400f201b4b8010c3c5d90041408019810b24b880a8080065b03a09880260d849c00160da7000050ab5c2000040800e4b0aca888042080009508003130cbf350026023b880018080fef5001f88801c081396f003de080440801655120ec88006083d8fd00045480420867157000028807c7d5a70002c080102100144880184cceb8003a06165c0044b2c13c00464329000066080268f01118480c834f4cc03f4cd9e24001e,
  0x3f71c400240801b050024fc8042080f79f002040802408022a3003d688032080443f00035c803408004931eb19c80ec03169c001e08005cf08008210032f900180b9bd8002401d1e0005448a588000a080121d0e5764800c080353b000b3480780800dbd07ed148122080183b008ff88198080238300d50880ee08000bf040fec867a2ae728003429de700036bd462c001a080002f080003b0a68110016080015d34788c801e08c8e45000018803203386c000c08003d1003cd480100801931016d6480128e6f68003c8242b0008c0801625012da880040800b5d71d0f08050084b64d000070800a328f44002424b61c000208064c9020cb080400c4f5000360801c2b1d3244802a081813d000870803e0cd667100000481360448380084052c20002c22f4d802ac1994b00174082d91d00005883c609f5f91000014805201b76800320806d5d001cdc801e20af6800103968580066,
  0x9e11cc003a0fb29800120521c4003608011471bb898808c0a15c0001e0802c8107e3448030080017b00c27480040f8f7c008a1f930800420fda64014601e9c8014e080038b00744c8194080f0a3001e04804c08018710101ac8060080006b0eaf5480e02afbe400ae08025f90028c0827c080258d002c0880400c790800121a412c00300809ba100027c8056280798002408000d32bd450805201c38c006c080013d18c57c8098091ba8f00003480640800dd50075b4806c0c5184004a0a15d001321c4684033c578aac000408003ad4616f480126cf5e8000e08070e5002f24809a080093500b088803c080003b118c208006082aa9d0001bc80245e10dc001e07107000500bd1f000640800199622de88350080051b01b4e8802405f54000040800d1f00d6c88032030be400a20805a7f006310800408f36e3000018807408030df049de080ca,
  0x800b9901530c8054080273500b9f4801a0800985022bb081d8080227f0b586080c20800f4f12cd6c807e21fca00318080981500469080e2373f2c0036080235303360080480870b77000150800e4ba7cc008431237400122255a8000a01b474000c0800f310639fc804401a4ec0088056724004e2a5ce8002a03074400300801241036d8c8060034fd4003208004b1025a50808e0800125040d9480a408024f7017d4481360801c7301c3208008081d70100011080ee088374010405071c038408003f523d82c81ec3f589c00300f8f0c000a08010c9044b38800c080038f0108c0800c08138a70004c88038080edc50001b8801c021900001e080039700e1e4808c32ab3c016e2692d000281000065671580800e0834bd700064c802412142c002408014b1012e6c803408802790001748006cb65e000247be028004e3150e4000c0637ec0044,
  0x8011d7007d3c800c08001cd11f5dc803a3409e0005a01caac0050080521900d19c802808004090184d48054700914006008006cd002ae4801e0c85c8000c080768b001c808006080085900fb1c80140818b400406156b400324d09a8000c37a1b000060a9ed4002a080dc0d002090812a13554c0066062df0000808003e512764080e809f270006008550a3000030816e024d4400d808012d10183e480020803f0d04552080a8031c9000166709a4004225bc600032080266900496c80b4080015b0186f4818602d598021608040eb00040481202b9f94001c085e9c004a318f10002e0804b850004d480182d282c006c08005ab00a01480f0080028dbca35480080802947005b9c800a02adf8000e080a993001814801e084bbdd000130804804f0c00006827e7c0016080134502be48805008006550037a881f208036bb000cbc810c,
  0x8013430022ec80c614f1a8004808000975acfa88002080d08100239c8616080179b001248801208000f1029d84802a041730001208000fb01c86c804805eefc002002fd2c002a4c40480054080016f08001e701858100840da4f8003c08000f1289100805212639c000627c750002408007274f8c188096080009d08d24c805a04e58800126f6a8c007a01cc300082081b671000bac800e0819fd50006b0802e08004a301a94c80e608016db0036c8850422b040029a5951bc001208008c305dab88016be14cc000e03b8a0004ca28d1800060800083772644800cafed740006080015d02dd38805a0802b6900219c802a080019102f0d0805408de880054498f000024234f48005a45ce1c00920804ea10006e08070080006708000e50be201000208dd5e7000044805e0802ba90123c0802c02e8c8002808005b300496880a80803c5b01dad8802a08001b70e10cc8044,
  0x28988003008013d50044a8804c08311cf0000c08320080246b05e28080c4095da80050080206501c868801e080035909b62c804608000a708002770986710134064fa803480d5338000a01f85400840800bb94806848020ad8ae4004c0a3e38b00000c8024082142d000bc480261cf6700028080c8030006c08008080902500019080540810080024048940006c0826f810002c8805e75a3ec006e56387000ee0be71c01740803161001f8c80f608003550721e0808408014332f56988108542f58018c08072d70002d080a48550680112080060700299480560805a9500162881a22452ec00740830ebd0001dc80422b0dc8002e180000b4145c480020adfee900000880240812d2d000100806607b14c0036545798000608863f500006481443fb3a4002207ef3000660801f4b00218480081471e4000a35be00003e06b1d4002208007570192c08006,
  0x1e3a74006c080003b03ef0480120802921056658807802aeb8007241d774001e0801b6b0722e8801808081a7002ef880320809221003be480060309c800d05e2a98008408000f108001152521b1003c09b51190000188012080671301dc34801208000430982b0805a0801181006144802601f9700082034c14005423d27c0020642e0c004e0880d550000b8801ca0b270006c0800053112c38802c0807993011b40801665262c013a08a3a29000020816c22dbf807c208c321b000054803c0801c2d16242c803e07a8f000120800c410076e4800a019ae8003e417bfc000c081ccdb000364801e9be5f8002801d688000605e6a4001803ca5c000214262800221649ac002c4f5b24000c30eec40042059600003c1471e80064020940000203d9cc004201e548001008002a100a6c8804491ddb0006c,
  0x372d40148019e9c0036080074b1059308074027da80054080314b000700800a08005c91d2b3c801208104e7001458801224e2bc000802003c006a08167d70000c08032080127914159c8100af2954003001e87c00241fb174004225e9f0000e061e5c00ea0800ffd01a44081ec09ef48010e085dcc02f208000df350a7880181bc7380296080004f031ccc80d2080142108dd888004080214f0019e0801e080100f16c37480140809283003b14801208003a184984880100801a510010c8801ec9feac00180a6a340012d1887800440809e2d0014e080cc0263380028080004908000fb12c40940327db4ec0016080059f00580880da0802fc30005e4800a08024fb00e760805c08002e3006988801c08124b1001fb0803054bcd00096080283d052a1c800e0802a01007ec8804e0f0d6c0678265acc0078080164f003eec802417a4f4001e080037308007ed0052790082,
  0x80855100361880b4035640000e083c4730000ac802808082150064a4801a0800bf51fb02080102a240000d208008dd04692c805410187400183df05c0080126bb400f0037b2c008a0800815238d50817804ec600006080819d00182480024e4e10005ab7877c001c0c81cc001e0800133080034705449900fe03cb9c02ca72be2800040800ac100171080440639e80018080005908002d7112f4901a408014e70019d0816808002e70e1100800401cff800060802065018cfc808a08000a308001390e1c7900481b214800380b15f800b212bd3c0054081224d000aec80a8b6682c010439704c0012062f5000042ffe38002a080ec290001bc805a0819c370000c080303d06200032081a98f00013c8118080146b00171c815e0800c77274c1081903ba930002a02d9e400b0616dcc008e1f9260001a08001a5064c04808e0bb71001e2,
  0x80d6e1003dcc803608055fd033d40801c08007c300790881284fd8a8002e08011d70076a4808008019810073ac8016080049d012f30801a398ce400040808dd9001044801e08009a9001b188008080107b005cc88006085774004c9369cc004e03bd48000c080f241003030803208000a31c184c802ec83bb0001404f718007c08017c90d8e7080140322d805e209e5340028080571300029484280800557006ea4801e080363b016ef8801c0800017080032b15ae31005a01ce3c00060b6e500002082eab90003ac8022080094d005bc880120808951010d648006080010166dd88800c08002810153608026080089f004cac804c241dc400300866ac001a080025998d3f8805e0800e9b010c2c801208053f3001248802608002230108dc80040a4ac8d00000c803008211b10000b4808684af280004081de21000a80806608157a9001374801408010c90194ec800a080017f0dc578800c08008270579608050523ac0004c,
  0x86fb2700003c804815b424001a0800c5f00331080280802395010500803ca024980038082c23f000658802e0800335804fe4803695c490001a493c840022aac74800060807901002094803e080cc8b005ed0800c0804b1f022118801c085800002a080035f08003f50112d500f00803d7b01515c80e602fc00024c0801511168dd8835e702fe400182e0a9400360800347151fb0812802974000460801d35001a94801a08146b700010080040811461003558803804b448000a0802903002484806e3b62d8009a086fc4700002480060c81a800500803ee1020a68801e0805e2d011464800404d6f4000c080013309ff24806e081b2ed001180801e08538a300024480040b946c000e080120d0061a080340800bc30047b880aa08016d306da74805208002570060c08050080275f0063a0802a08026ef01409c801e080008b0800133068351003c0807b4f00815883ee08006d30105cc84400e2c7c001608003290269d08032,
  0x860a00312080029306d9ec832a08032b3000c7880ba08008f5099c5480240807ded00e6648002028d68002a080022d01103c802807cb2400441e72ac001258b12800180c5948007ece64040004091ca4001a08015251063f08022081d25d0011dc80063e8aa0002c25df98006008001a3c6dd38802a0805db900131c80067cfaa800480803d0d003818804805edd8000c058550004c2e6878002a025f14002a080055734aeb0802602e2f4004204c460002ad48fdc0034080483d00438c809208001b724028080420813711000bb48036049510007e090eb57000044804e02a488006a865e5405ea080058f0869f083c608009f500bee4803408062d500567c8002452ff8003a6d1dfc0008080109100208480060801d71166f28800a09678c008a063de0003c630258001208098e300828c803208008f50044208046,
  0x5d6808000a2faabc0008ad15bc0022080429703bca0800609a23c003e4c32b800121b080c00040929f9100000c801a080007f08001851a0009000a080cc0d002f7c807e0801f4b035e38807247586c002a080028d006270803c0801e95051888804409ba9df000010802a080135d0209a48054080153d01ef44839c0802867000cec85141d3f7c00de0522d8002cb12900000a081514f000c84800608006cd00bd60800e0800c41011cfc803a06a9b000426f89c4001e08006a30800757003e11002016cb50005408e9280046cb0acc00080800283017cbc8012080151f0068d880160800e0900ba24806603d0500044bc30d8000a02f124001418c0ec001208004cd01e0c88004269a000006080008b026214800c080358d00a46480aa0382b800e80808c9f004ea88014208c7000b4085cc89000038801008014e700f258800209306400be1fc2180294,
  0x7f1fc00d2080fc65000cf8802a0804879002e1c80640803029000a74860c0800137080025102259d007a0800c11027080800a025944001a0800337014fa8800a3b105400ec08000bf0316cc801e080438b01d8f0802801c2c000060801ba700308480541ec984002c0804a4100e1c480400801d89002514816a092523d000020802e08a989b00003c808a02e05000420f6f3c000851ed94001e025fa0001c08000710454988032411a04002a080985100f1f0802a0848c2f00036480060801db3005a508054080def50006f8804c08003d10a2990800c06ed780042083adad0000cc800608135590002b880141190c000280807c730011708080c92510008e379d4c01d60801e4f000d5882b07d5e18000201b604007c08016b5005a5480f008065fb000c0c83c208005e7005cf8800a08425e100003c80020801231013a30803c0e27f8004214edb4000c088fc5d0000648012080116f0017d88048,
  0x7bd628005e01b0cc003810000c13e7454801809e8c4003004252c0058086ac490000e4803c33285c003c615f540006080149f0077a0805a53b35c003c0a80b3700000c804e08002592eb5e880482f6718001a080094d00eca4804eae7b9800601adf28005e08000c71113fc8078080329f066d2c80fc01b06c007a0800bfb7d87e080240804ccd0048e88066038fa4003c080163d00328c812408e494005001afe4012a10de98003c080049d31092080c00c5a600020100be0002408017e103b8a884e03059380072386dc4001c0803d97000a8c800c02d00c007e34e91800020801db7015dc48040080176323700c801a061a30002a667dec01b4038bd401260802c350a7a788024606f60001412b63800e2080187117f454802608000ef0105e8800a02fd24003812ce8c000a038cd00002,
  0xdab724000a080146f0f67c88008080038f00bab8802808002233a018880541c47f0002605423c00ee08004430297488008056528005a080031d0064fc800c08024d700f6f480660ced4000340847d170000488050085c1cb00012881621e32d40232085237f0000f08036080128f0f180c808603dbc800107d323803b008011a102bb988010089ef8001205327400a80872e7d00003c801e0800aed0136c8803c08019a3007530801208001bb3dc4ac803608002a108004c1017641005c08087a10030888030107ff800246c64600024d358f8003a082e105000114801e376f98000c1a7810001808000f1ac962080380802a1d004d5080fa0800bdd0154bc809008001335c3c34807ed8786000140209a800120825f930000ec80420595900016053fac003c080019900a71c8036085ab750000c0801208074dd00087c80242ab22c02b4080336b00d71483ca5f4b280008,
  0x80513500c3f080847c68180056080220900551c849e64bfe0003404b9a80006081b6af00015c80c80c11295000004802e080d40f00024080140ef6d8024a14c6ac01e2080064d005e40805206eed400601339a4000809c0bc0022080254f005328800c080179b009db0803c08001f7067e4880140804787020db0804e0209d4003c0802fdb000c1480282fc154003c0801d750124a48044080792b010cfc8016d30d400006080afd500017480560854805000148800608cab9b0000648028080081575c45c8002080028129d1e8801c10ec30008a5cd8dc014c08050e3000e9c826208027b901068081ee083739900007c800a0801f67001110807e08005d504e3cc803e080158002e0800c5f003b1c8068044914010c0806a0700021c802a5fb38000b008079d5000220800c0c0e18022802ba6800be080014b08001c10415d5005694aa5000104619d0004208000e5080020903ad050020,
  0x10038803f0089d88007c335a00001a08016ed0042ac80040525540056455ab8004c0800b6500408080620805c7500a00c80e41b470c00540800c77024a948064cede4c000803fc74001008005815363dc80148ea6cc007c08010fd14519480240800df363d4c4801e08039bb006330805a59f78400060b49900030080003b08005d5047eb1000c042678003808090df0012988076086bc9b000024801a091498011eafe45c005a0800cfb17f3b88098080b93b00272880120813ae3001f048064080a11100099c80300800d1f143de480ba0800c7300154883d243b924007a08007571b32b0821a08193f1001bcc81220819eeb001b68801605847c0060be6af4005008157b7001cfc802a345638000608007c30a1a448018085723f0001b480160800a49001890800808081430073608064085dcfd0001c8802608000ef08004190159dd007c0802417005304801a0800a7b042c20802208104ad0007748006,
  0x808d8500c5488118080089b003738816e08010250765b48014080ace700091c80040800511029a6c807a0b2f4ef000008801c07a13000740808891004be880460858cf700005480680803a510037fc804e08000f12223108004082c76b00055880080800aab098db880524502dc017675deb80042250b8c068a080c941004870805e0b7e7c00080ee8a4001e022ad8004008012df00f678801808b2d800060323640012080222100112880240804fd9000ea080207d4920003a080029508005030100150074b33794002808026ad002acc8044080fbe300122c802e17c010000603b0f4002408046450003fc801404202c00486b228c001201fd60000c08016690055a8803a085182100003c805c0843d89000484808a0808d0d0013888016096c7e900000c801e08001cd01d9a080243ddaa8000608008a501b9e4802408089fb0001a48012029ee000240d9f98021c0806989002a608344,
  0x80017500b94c80060473b800600800d8142e98881b601ad840014034394007829a82c002e0793080014080cf3b002ea081f208005cf1f06dc82640805afd0046c4803a08001af0bc400806608016550682ec802436e73c000c3ee4940008cef23400168f15e801140802669006ff08074080137b0137488076ac2414027e4f0a60009008af3e500008080420800dfd00f244801c1b924c0018039984005a02f0a000600801ab1002220807a0346fc0072080025704c268802e0804d5102fdb4801e083c70000c28afe8001a0800c6d001864800c0801f75017854804e08062d5008870800408001a300dc38809c0801931022a70812601a76c00b604f708025208002b3020a64812403870c00cc09c51c001808760990000248006080864d002c58801e09960c0036080059501da308054080074b08f4d8809c04c350001808007614472408014,
  0x80002508000290865e100020fe1d4006a08003a134c0388002040d0c00300a2bd40054113f0c001e083c73d00004080420592f4002a0800b470019e8803a080015b0c22a4805a083b0170003c0803e0800529023194800a1514d000020802d6501498c803c22642c004c08000c51a769c80083806cc00484d0d8c004e080076d040960804608005f3039f9c819a029a200034097248009608008210f300c800806e3bc0016066990005c62bc8800a61ddaa40018080001715b2d48056080046900ee108138080011b35f48081ea080138b01f644825a08016af027068800a08028210034a4800c147fb400261959800066080084100afc4803a1032c0002654af4c00367a6a8800120800be108862480460800823032928806e66b86c006a080110b005da880a2080004f080013d02f10d00b601b93800d8081ff01000ae880ea1ada3c007808069b500124c8088,
  0x922df4002a08006f100265880f8042748002a1a3a64004e0803379002d28831e029b9c00168b2090002c08002e3009de8801802ae480010041f580008080cf5f0055b8801639d7ac001a096026b000028801c08001a316578080420801381158cc480300805bd50126b4801a081cac30009988028080d4f9000288803c04866000a20802c1700c68481ec1e71c401ca0806011028af081da080e1cb0068d480b208000f108002bd0664c9002a081451b0001748006080058f07ea68809e998fbc000c09928c0102045fe0004c6b5668004a2167ac007c08004c11fb81c803808006535b7054802a081aa110021e880283619380012083b5c004a4b715001241207080042061ecc014c0803401008a8c80b215c4f8007a0d4ce40064b8eccc0084080d6c300011480ce08005fb005618804609699c00e40800a2106467480ea08006fb02082083c0,
  0x80a3210001ec802c48956c000c0800bc30025dc806a106080000208003b90688ac80ac74e854008c17403402040266ec0288080032900686c810e08007c90333b880040af7700056d42534007c01d2ec0014076f9c004c0d3ee40068080326b00136c8378080739300053c801e08005a70052308004091cfb9000048801207b4d4001a0805123002690800a027ce4002c2ee5bc003409b396b00000c80722fcd1800601493880012b82ce4009c08191ad0000cc800cc77c3400780800e590465b48048080003b086064802a08007270021908140080017f01abf080940c058800500837b802be7d243c0088179c4c001410ccb4000c01bcdc001c08f547f00003c80720800481004fe081a008000d30ce72082560843e470000e4817c044e4c002e8a14a0006c51931800062302d4001408017631741f48034,
  0x16cce000260828e0d000bec801e083461f0000e8801608004090071ac803e081a34b0002b0801008bd41500003080387b44600042080011501142c803a0c09d80086080298300353c80f008042c0016080c455003630800e080045d096d6480960478e801120808ff900c6b4821008000fb00fce48068562ccc003c080023b3d1d0480420b51a8003673e5cc005408072b3000734818a1ff89001ec080032b07d23880fe9723dc00240cb170b000004809c09b104001c08007c3149ba4800c08000ad58f6ec80140800b3f011e7c810c080082706a25480181c197c00060fc39000202d55f0003c121e98003c0f4c40007c66e508000e02138c001018696c005a080021d00d128803c080220f0056a08432077eec002008000c5087514804604f290000c080b31d002208804408000c701a270801e080067f02a3dc8048081a2c900036480660801d7d001048809a,
  0x825ca40070080a0010004d480742a0a6c00128534b00016080010f132a2c801e080ddfb003c78819a53fcb4001c080022d0a2ffc808c08004bd42035c807033ce1c002014a6dc0154183f0c02d208024cb003c588024021070000c59f158001c080083f03174080e008025070cbf0082fe08002599ad0948054080cee3001e84801a1da71800040805e0d0031208096103f44000608038b7000e88803e85594c001c04bdd400e6713f68003418000130d1400c01208013c302fc4c804a82f6e80028044cb80030080371b035e98800255136c009c08007551ac08480283635940014080cf89001a2c807c08a713b00002480620802fab000c98808801b79801d60808ddf00043480a6019da0026a3a4e44001a75074800100800565664308803808041590004d8809008182710003f8845408040450015c0800c24f648000e08015052f44848016,
  0x80059f064cd8807c0800905072f30801e080033b30ccb4800c0d8fcc00125f5a58000c080031308003ad00690100540b8338006c080cf55000d80801e08038e3005c0480309cbae4001e080241700a488803c08001c9012b10802c0800e6b004bf8802e22949400440822b2b0007c4805e080013d13b6d8804ea51734005a0800647007c3880140808cad000dc0801808020ff12bdb080040815f290009a8800c0801ae3019d70813a0802a83000f7c8082080184d08959880d8037ed8004a08003130210bc801204237000060800f25002c5480904692d40058051f54001808021fb0cc534818e0800c7302097882da0807f870145d480449f086c00e8092e10500000c80da09675800c0ad0f1800ee20f6ac0122080157d06ee88801605106c0012207858002a08002b300cda4801a080b26300655081301149900038032560005a1878a4008e080033b2e8ab0800c0800f67004878806e,
  0x802773094c5080a80800b2d0fd620805436ce8803d20806e890056048080080d355005a5c800c0836a6900044c801e08008f9004880800a08003350051cc802c080326f000a84801808003a91ae42c802a0598d000b208029a70053dc80ba056418008a151cd403da0811f4b00065080100800029185cd0c012354aec0008080240b04f9fc801c1335b400360800f53006ca8801e0800c2f06225c8024080202900cffc804a080a4930003e0805208027af002afc800e0800fbb02d8e080360801c81001624801208fd8a1000050804008004cf8f667082c0080007f19bc5082b2080042d080049d00873500060b6ea0001208057010009bc8046302310000605663400060aefa800b00819cc9001e28805e080f281003c84801208058550044b8803e1515ec004602ec50005a0801a3f00b31c808602699003060803ee1009bfc802e5b4628005a01f83c00240800a398b9b3c801208001190425e8801408033c1005720800c,
  0x804d59027ad480780803e1100cb1c800e0800d2b3030a0800a0806e8100129c801403932c002e08005f30ae3d8807e0800e8707b5dc808c1d37a400b23800003499a1081c808081c7000e40804a08031d502a86c80349b4edc00141d42bc002e36f9c0002008000e50800443038301003c08007bb058478801245d0e400460390a8005c183ce00070ccf6c0000808029e3000fb082e2080491f0003ac83c008017ff0064b4808208008c359a8588018080f743001b7880124f2fe4000617f02800a2080015b0349a480025bc9c0002408000290c93e880a2139c3c0270080238301396c8082082265b000750802663020c00520825c67000ba08008080131906a990803a3a032c0044080177b00196c800a3389400006080107942a704803601ff08000602c1fc00860800b990072708040080127d1b74d0803008024af00fa50804e081afdd0002dc801415aad4006a0800ce50076388024,
  0x80a3e700b61c80a8c058bc001a0801ca501b680808a080f01f003c34809c0802a5f08b514807e08003f50349d88030cc0548002871a288001208002c5065bbc819a080213500e830809461e288000273f5dc007c0801945000b1c866e447d70004808009070f60a0802e0801543058efc8018c20b2c003c08013570e4684800c05f97c000e080fff10039988082080529d01a75480140698bc00ca0801ff3000ac8800e0800373080e3480180d26ac000408017a500bb2c806c0800f07003ffc801829352c01221c29f8011808000a70eede8801815c1c8002419c920000628e2f400720482d00026081ffe1000f34803a08319f10000f0808011b310006408b419700004883b608198af000d94800a3c1488001e081a6ab001584802c0881e15000034800a08000c51302c0800c06af08001a080580f002864800a080006508002511ac52100f8080161b00a6f0800a08004090391148078,
  0x84084d0000f880043f9750000e0a348c00101475c4005a6d4d6000a4052048005a08000ad08005c901dc9d000a244950002a03a5b4009608009f500225080540354d804b6614274021808014cb002954814836924c00141441fc001003e2d4001a3c6680000c08003c7048fe8801c08006a15bb21080e401f578002c0806965002950806c08de78008a080067f00541c8046391de8002c0853c0003411b518001410e490001c4b1578003208036f700122c815c095b95f000014803008a2f730000948016225ab0000e12c9d4000a081373500192080f803dd9000461ef5c403180800869022eb480ea0801e2f195a20803c7bdb1801640897489000020806c6d32e800be20352c01f416785400280746c4000c0800dd5015b04800e080064d0036a080060800fe90141d4807e0f3958000a,
  0x806f110114a4800c09bddc003008001eb00b5f48102087b48011a081546f000fdc80d60557e800d203cc540164605edc03d8080183b007754801c019fbc0038080fe570020b48034070ecc0008085c0bd0000448022082286500019880380800b65004a68804c080ce4d001200801a4e811c00520802e6f08f50880440eb960000408000614af568802c08003ad003c408048142990001603e304001a08650ff00011080d20800b9300920c82ca09bd3f100000882080da8f8004808000e30db8e8804ad3030c000a08054a90003f0805a0864ee3000024808408008e9381e0482ee080141b00859881340804dfb0043908024080470f0229a880180800061359b888018252b480024080103d0144a0808e08148a3000474808a08021e50149708006026d0c006c354c3c00f2080095f001f78810005c50800140803335015f40801808146a100053080be5b8a1400960803aa90013c880c8,
  0x915f5003d608780400322cb1c000243f057800360bf0655000004801e080dc61001f108046082b24001a0800529666d708016081eb230000b4809e0260f800ca0803925001fa48072085930f00021080063a562400022b882000e80802b3f07ccb0803208026dd00476c80d0080a56100612c803eda89d0006008001a3080024108c051000a49bf24001e0800065084e40800c02ad08002a4f49ac00440800aab0021c480ca8e462803e4762ff0033608000b302948481e6080fd850003a88002080dae70004c480725604b000120803c2900511480520580c80018116808002c080015d5a8900805a080016701aaec80300800257034a6c8036084e22700008080cc08002a1031648801008147a1002538803801f568001208082250012dc8004080008b08004c7068a6d00381117540006082263f00095080224f917c01260804679002d60801201a1e4008608045490262108006,
  0xaa9370000808008ef7118e08060080a6bb0014e0802a1c89dc00949a074c000608004a3080052f006c19003808000b508003fb06ac4900b4080038b0cb5c080969f1c94013819556c00886b753400c005c79c00080519f4001008cfba500006c8128080356f002e7c802a08023f903e740808ecbc004001808085eb004f2c801e569778004a022924005a08001cd0dda7080240ca89800281661580048080103d0441d8838c1eecf0005208008bd002c4c81ce080055700fab0834a08001331189ac800a01c1280024080006b671880802a0c42b40014248adc001c080042501269c80360800a1300dda08056085c90b0001cc806476596c00e6080beb7003b60801c08001750121c8801ad8bedc001808ee4400040800191686844802a0800a93068bf88008163888000c20a200001e01d8ac006a08004fd0112b080ae08004cf077dcc817c0800ce5095cbc81e6,
  0xa0b4fb00000880340800107ad82c0800e0541ac0024afbf04002a08008330aee188024080107b03e3c080520805a85010464803e4c9420000a7f26fc009601f7a00242767fb4013e0803833033fa08216aa9d74020a11d220000a03e46c00245f391c003608036b9009d68805a263a6c0038080024b407324802a080223100f9a0804c080062b0077288048381be80026080025f44e6cc80a051ab8400ea0801813000f48808c0802195005a4080420801709061eec80220a3a8800301fcae8000e08002e7009a848004080070901d0f48068080019198bbbc801c08036ad078a8c802006022c000a0812605000b888024081a005001b908020a979f0005202f964004e067a7004280872e4700008081961e8d54013408008ad0a739c80f0081be5300011c80e80801c27004614800c02033400140800f4f01882c8010080d9f100042c801408006d9213c8c80e2,
  0x2617c002e080006b08001e705e591027c0800b0300c738800e083ba9b00049480be08076db00132081040800f6700512881da0800419218354802e30ffa8001273a9f4006eb1242800a608023290044dc8036023d900002080063d012c5c80420688a80066084096f000074804807abb40102080048b00af8880240802291003b20801e06b72c00420554e0002e0800a1300198c8012080151103a0e0804a519a84001c0804789028e9c803c0245040054078354005608037f304c47881060800d2d09ff54804e84e5e003061d07b401520d3ed0013e093495900001483a00801d9f000bdc802a1847a0003208001390800191014c6d00400210cc0056080016f0ef8d0801c176b980050080538f001258801808011c300b3c8801e625064001c0810d9b0015548036289398003808030e508f8188028080559700e538822a0813cb500149c800a0800503053580801e08009e300a2fc800e,
  0x8009a3020c6480200801795001c34800c0800277080a8c806608004190c2ad080105b653000440800b2d04c898801608006ad0daa0c800c16212c001208002bdce00408020080035b370d808028442fb00050080c4bb003010806008064db0007f0801e0815e1b0000d48054068a5c003c5c383c004808078a100bc548022080079d8cf8e0804840be100084080110500aa88808418cf00025409bac80018116588005a254674000608001c10f0c08805408008a5008b40804c01bcd8005a0c37440020080023300b6fc800608004ff137458802401a320018674dd8400240840c6100015482260800bdd0387c0808c2e3358005a080227300224c80720801069004c108018080036d00c1608154080013d1d740880c00807e2f000348800c100004370d5208024084396f00046880360242dc002a08685b7000138805608010c11645cc80c00af53400fc0c58473000004803a5afa80001a,
  0xd9dc4400120817600040080008b080022d101221000c080d217005c288008020158001e16250c004e070c600004037db8006856348800a2080004f0800377045cf501ce732838011e0782dc01140ac2fc003603cfa800240238b000aa01e54403b20800223080033700bb090110b819c801241802100038080232f003700802808000e5080011501ee1100086f29600010080002908007c307ae81001a096f75700001480900abb9c0036080015d02074080226cd97400c008001612a0a2c8018080922f001f8c804a04ae180006080064d0ecc1480ac084a02300003c80140800ab5004fc4832239b89802d60607bc0252964f9800a8080095f00b7488032080138b0018c4802a1ddb30000612fff4008e0801da7000ca88008080abdd0011788018080142f009988801e8e343c00302fcdbc00300800137094bf48054023c9c00120800de50044208076,
  0x81c8050001a4818e0800295080038b010b39004608464c30001ec827208002cf04787880280327d800a40730d0001008660a7000030803808001cd2dd840804008002e3019d4080b03e1f200036080281f0034cc8022080013903555080180800c310c4380801e01f62c000871c17c001602074800b67bcd54002421bdbc002211b83003c8047380004608068bd000684812008000712868248026162d180018029c3800460864f570000cc80da0800095172d98807c3b370000aa046f6c001c9eb4c4003e0800c73003f8880280823bcf0007c8800808024fb009c88801c0801b7f0023a081d4080156b0051788018087f5eb0000a8801a03a9cc003602d8c8009c080094f001df081ba080ceb7001dc481400806ac10072748118084497d0003fc80e012498400be08006bb0b205080680e6d80000603d7a4000ad441e0001202064c017a08065710006188122,
  0xaafbd500000c80b608001b712bcc88036080028d0058c48082080f937005dd8801e080021d008ea4801e5700c000481800011080004f0f1b31000e6238640060080a11b00611c803408018df189cfc800c08027e30012cc8054080396b00252c80320b748800cc0640d000460801c99149bec802a1313d0002c0804efb003a8880e2089214001a08050d50005008018121c70007808004630223a0809408003f54f9fc881dc08000b30b05008100653700037810eb7000a8ce2d40013e1b5334005a08085d300897080980802acd0008208018d18d90006008ffdff00005080ae0805fa10006bc806a080346d0173408044072898002e0801247001494801a08329870000c8800c046c10000c08021850e22c88006b4d2140018086f91300005c803608000490e3950800c0197a800224560fc019e0801025001a88818206326c016608000ef03dcf8801a0806ac9020b6480720808d7900085080ee,
  0x209c404fa080264b0008d8803408008f505a3c08020051e800034662ec8000e08004a3038f6c8048872cec001808fc84003a08000a7037e7880b40800da368e560800806f13000400800257080026b00b3d100f80801ec70028608016090b040014451a9c00060800b1b257380801e6b00e400160231d8001e9397ec001e080023b7877a0801208049b5000924802a0800cf704e498802a094302100000c800615a8d800e4080010d07140081323e77d4018e02f68000dc080357d018468805c080010f02d470805a080e74700091c824a0824907000348811a11325c00083a3dec00462ea0b8000208029f30420ec800cbdc6c400460807075000570804a172fe40028b464ec011c9d6504017a0ad8400108081f6cd000770801c0803ae1000f18800c08020b9016e6080861842040190081b8db0008dc80e60801c451b2b48826813cf380102,
  0x6a1f800120800295153004800682da0800421caf84005203789000600801273075750801ec0dbfc00380ddd1c004208003a100e560825c08251050006788288080008b08000c737b70903b402f670001201ef8400320802d430019588016171114003e0800e090d74408066080074500365c8006048b980030445568001003e388004a080201b0009d4800a08252a700054080183362d00002019d3c004e02b4f001c8312e6000420841e1b000194804006b1e40018a3554c00562b3100000408011c5012dc8803c08000b30706808024080017ba030f88038080ac7f0014a880540870200034080064900589880020800b578b4e4c800a08e1121000060804808002ab08003fd01983100180800a7504bba0805a3daea4000ed917700010048150003808508df00008080780832ef70003d0803c1c0ad8001e08009eb0c7c3c805a0848d670000b88406,
  0x807d590004b48028080036d08e7f4800e08004c102156880f6080260b001b7c83c01bcc44014e08006410c89d0800201afec001c2c802c00300800c1100db9c808c08055d900af6480540b7ac290000048042080024b27ec50805803f3c00176085c0c0070033b7c00b0081de510008fc803a080428500bb2080320804a39008cec802224df68005c2fe240000a4122e4015e08082850008908004161388000608011a500eafc8032baae9800422eadec000a0800137061620801404869800fa03b1b40450025eb4014014cc3c00047961f4002c080215b11563c80100802fed0026c48176081399700021882e019ec48004a0800c250015c4801008011ab02436c801e0800d3d38eb48800208015f70085848034080289f06e934802629329000162d98c4000608008cb1104788024058950001a180000508000499dddd540160840f4b00021080301b5df00014,
  0x80a1ad00108c809c080217d04761c80260802beb04902880466fe634004a0e27a80016085e540014d3f58c00420807dcb006c708012080023b01481c800404d2a400020800b51053cc080100800209009060803c1f0d88007808001b70218b8803c0801471000b408002d1c15c005a06bc08001003631800320801147001c4c80180895ab900004c802401a50c00ba081e03b000ea8810208005ad006e84802a273d40019e08240ad00119c85821c798000f60801159079ce4800a08075d1004980805408002ef07c3c8801e091bff9000024803208010e702fa2880160800a3105ef7480360800419021d20803c081199b0006488042080708d000654809608000c7082ed880e608ebaab00001480a0080009d08008ef01863d00120807ded0001f8800e080a9eb000914801011d5c400422f7a9800380801feb004538800c072e0000583000003a8bc908002080051b06e65c814208024f50067c880b4052320000e,
  0x8038e1024318803c081c5a3001ad080620fa0fc002408007eb245a44804047f09400060c54d8001407ebf000160373d4002c0800e090335ec80cc1d673401006680c4001423e12c002e08009ad014af085640808a4900ef88806608002771b2d24804e08000e919b36082160816ac30012b4802608002f9007c18806a08003df17001c808c1950ac000c31aefc0036ba42e80030080780700074880160800883012ce48036081a4a7000180801e0278f4007a08010fd024d10803c3ecd08007c08346000060805413025134801e413598000e0ab6640060080c8a10006f4800c08016db0273148012080a4f3000280800c08660a90000b8801c08000e308003ad010b31013a0197b4002415d31c007801be540012095e155000020804808184df0027b08036080022d015cc4810c0801c5502094c8008096267900001480120802351000718807c081fb910002a08240080032b00fba0865a,
  0x5c118000204946c00b4086434003408004a3091374817c3098d4001202a05800a2083efe7000284801015177c001e08002cf247668802a155b44004460088400040812e9f000b4c800827bb540076d2919800840800047080029528d70100aa08000ad5a7684803c0b3ca4005a083336b000280803c0808e15006a1884a4080136d006dc0814e1871c400920bb90000240a2d79100000880220a7dcc300000c800c08000470e2b6c806608077210144f0805c06692800b808019b11727e880e0713d6800d808021fb0050a880ac0497a0001208011d717d81c800c0cad6400200754e400e208006a376e060806e034dec001e01b3b80052080511703a494804802abc4017c01ba2405100340ac0070a8878400300800bb701c7f4807e01ac4000180801a4d00ccf08018080085d3b3e2080440800eb7003278801e53fad4009a,
  0x80882101232080dc0800ae50457988050080968f0009c8801608059bd01d1fc8012080018587e2c88014080149900b0b0802808000f101c380803e4fcd5c00048e0bb4001e0800ddb0315c0802a0806593000b048116080e32900044081360801b730024fc81940800cbb00859c84ec080a97f00056c800a08011f5002ac080269d1534001c1726d40018080001f080009d5663ad007e17931000060840e4f0000848042080003b3ce8808068080d49500017080a863a5a00016211bcc001e080026bbfd4c8805608030a3063e0c800a08254d7000348804401fe700010c465f0001408002c50606e88082085b5bb0001bc809c058fd400300800d2b4d41d48002ae134800220352bc004e0901f8003c080a0f30012f0809e0832b7f00008c8300080e131001d0c820e0ba1980014080061f04d090800413b3d800540273c0004808004b10169b080260836f3500032c8160020e4401580800fbb010ae480be,
  0x2cff6c023e05542801a008000df77db68802808016f7000be8801a080393d0222f480400d0c2c00140809445002b948006080748d0007d0805208033fd07365c800608591ef000240802a08021dd001a7c804470836400785d781c012608653ef0001488222238fb4017e08095b10008e880901eb23800620a9274000a08020ff0a01d080320801fff0017b4801e16ccf0002808002090800305027481001e0a8f3c00380803f590082fc801608002230df9f8805a0b5be400200801f9100542c8060080060d01bf04802a080017f6d98e080040853a4f0002888054080051bb2f650808603c97c00660800c0b0e4a188510529ec803822cddec000e0b6978007e9e6fcc00220804d59000e2880420800e1d1207bc802a3609c0001808d4287000030800608019a30014648020cf7b1c0030127d84000c177454002e01e6f000186a0ec0003e1bd5940012,
  0x802a8b009b18800a0800125060ce480d4098f2f500001482500800335011de48012b4eda8003079fde800780f6318000e567fec008a080028357afa880a0080085d0159788162084d987000054817c94bd8400186fa724001008021a10038c480ba13b70800080807beb000ec880b401cbe0002a08000fb1098d48030cc10f400045a5acc0012080a5fb0003c080a80803127003c30814608006fd0867bc8064080472900090c811c0803307000664812c5893c401b42a4494001809438c0002169db0000c0365a8003c04c2e000de080fc6d002e24805808005cb0849e4806208005270541f0801624fbf400022bf2800040083d9df000600809608000c508002d70212c500ea08fd00010408003c70800427008dc9020e62e1dc002a0802b310037c880c013a418014a07ef840026080074f020788802a062054003408354190001d480380207ec00cc,
  0x809c2b005c408072080008b080031d031dad002008001bb01e704813c080130d04167c834a058c90001c08002b368b488800c085cd250000c0806008000b507c5008066074cac0014080c9190001f480122ed7c8002452bce00010080c0d30052808020080598900164080780816d590001f08168080161b022580819c080a4cb006618804a080556f00136480ac06af2c002008004a3011d04800c080e7cd002f14800a080011503be50802408000ef0138a880da09740f100001c80280800ae56260ac84ac081f6ab0000a480b20800d0f39a908800c08001b7080021d00e4f10036080026519f224801408063f501dbcc80d2080078d001da8803408030cb000c30801e086e0ef0001a480440d807400602d784c00060805b6700ad20807c080020b0691f8801208727850000cc801405405c0030080062f013d6c808a088e2f7000038809c08071c9011230800402a3d8000c0800bb900c3f080080bc18000a2085b0ed00006480dc273e0400f2084be00024,
  0x8011e7028bf08012028434003c08004ff0038c4801a08ed97900002080400804ecd001920814a2fdd2c022e08560a70000f083660800eb700189c8002067420000c2f35b800040819f270012008014693308000658d65c000408002810800355026f95005459da5c001a0800a13197db8801e080d34b0048ec802408010a50bccd48018080019102a43c800a111c60008c3559d800900800b9394ab48801e08013190012f48064080089b065c7c802a0800293008f10804208190250003fc806c0301d4001408b610d00007480ae0800517022c70821a0401dc01c4080127103f914831e08018fd013588801e080010f088d7480340bb6440024185a5400386a19ec002e0800db7333600803e06aeec00c60800293009538805e084e2ed00005480141f5604009a08002ef009c60800c082204b000078804e08007f722bcb480360366c0004e08057070003fc800c080442300e12480f80826a9b00044c80ee,
  0x778b40000a080c9df000144805a4f94e8004e13bfb402baad2a1800ba080189d016394801c084b4c00800a2930d00001482e2035cd8009cbef9c0010c0808bd9000228800c0845100012308bec001e080baa10005108008050aa000461000017b32e3c806e2678980058c88668002c03a03001f0080057702025080381c80200010080035508003b300b041002c0d54b8001008047fb033a6880620800e09033a6c84a20801d7b14b740809c08005f30ec0b8800c080009708000b366f391000855e6a0003408ef03500001880800800e8f0079b881860224fc00460800cc701536080de080083f1b2bec8020095504004033798c00480801f390535d4801e0667380020ad3a98004e2935c40052080026b3b25788006080036d0f282c8072080003508000650c61f90008141158001c080100f5b64a08056081ebed0000ec804e0801c99000878802a0800a6f26f06c800a,
  0x80015b03631481d402380c009408021c1056b148006081f30300010880744b4f60001608024fb015f84808c21ea640034080008b080013d03198d000e08004690037488024080224f00adb080a6080da5100021c809e080570b01b0c8836c3b6b30009a080e257001224800208063d90056188028080025f080033700ab1900186d2a9800380847f03000208802209512f700000c8062404ec000822c0d84013467f0fc003a9f102000b032d280004e080235101fe948058059484001208006fd00777080200800779009470805e080514902a2f480061ebbf800360800e9b0582548030080061f01919480200801051028dbc80761fe6f000084000002875c30c1ce04b0d400a6a123f801d6080455300821c8118d4e0d400240800c0b045f3c8038080021d009cf48162039ec0017233bd8400ae0804c7900c180800e01ee840048080008308001071f190d000a29d0c0006808021f1000ad08018,
  0x10000139f5f7cc03c0942d650000248044042e14009608412af000230802854f060001e082090f000ec48036037f38000e04c084009c4d9354001e716338000408105bb000420802408000a72bbd988054081da9d000bd08066032334003e05a7d801b608002c500a7e480e401b71c002201c290003c08305fb0000a8806c0736e000080360d000e801a7c0000e0b31a400d2080128f04b100812c0801795273ae884183f0af80042040e24002a080743f019aa08030adea40000c0862c4d00007880264c63f400ae08063670005808024095f48001008025f7002d48802608013ed001cdc80160820e00024023898004e0802c8102160c80840800d3f00d67480f220771000880801f49009fc080b4080115f2568d8812ca63e00007a08cf8c00280b29bc004a080240b06a538801808018d9179258805409a7300096,
  0x3308ec001e02ffa8001e080035b004e348046038310003e6719a4000a094080002a080385301f59c800e0803497075c7080240891411000068801c4c4250007a081147f0015ac8040080fdeb00078c802a0803541016c388044090640000c95aa8800dc083dfaf0000f080080804e0501b4a08052080010d0175d4808a27b178003c1d2830019a0ccdc6f000004825c0805a01003c9c8336080032b0049c88204080009508002770a2031000c08001a50f35588008648fe800847a6c2000840ec9a8005a08009ef55a05c8010bebf54003c080041b2dd5fc800c04aa0c00260814669002e188090080210d004e88802e081021700099c806e125750001e080445301f43c801c10388400180803cf700530480301e300c008a080357b020fb880680808e750007b88064606720003812251002ac2469c8060a08008698a054c80029a8d0000360afb14001c,
  0x804bad01c1c880b80804459000a3880240800281005d30801e080325d01587c80561cce380034080020b080032b017221005a05cc940006080025f00dce0800e08007bb014c848094867d74006c2948dc00320800265030e60803408011690082c8800851f098012608006b90215a4800c01b6dc070808007610065fc807c01a9040024080011b057354809e0800a9f03e108800a25c44c003c08299ad0001d48012118fc80086a53f14008208057ef012078800808e268003a080f6dd000b7c802a0800c5f0dbae0804408004a902bd68801e0800a7b003dcc800a0800d8701beb8800232489c005826ecec00080810d1100019c804c61a25c008c080031d1d53ac80d010000b30df104838a080078d0284a082fc5099f8022c199950000244087c0018080028114b45480300395a4004208001a3037cb88018655df8001c189ed000c80215c000288b1af0006e,
  0x800a8b0f7878800c0803c4f0026d08056080033708a454800a57c8100002080359b01246c81563301c0021008006cd1abee08028100006105ca3080080801693000f40804008000e5080026b0207c1001208380ed0000b48096081d5eb00069080180803229009540802c08005c900770880700801e250008e8800c08015970014d0802a149d5400422f4a68001408005ab036fb0800460b028002408004fd03c96080961544c4016a7a8ba0010c0806b5f01c548806c080220f026df0806e08039a700235480c408794e7000054802c08003cb2b1e24803c05261c002a080175d011ff8801611331c000c066a8c000605011800e6080084104b1f4830c3b7e3c019c0800e5d0129fc8006d4be9000e6039a84001e080004f08001910c84690004173be0000c0827f4d000f18800e0976e0100001c802e0800fd1000f308018868fe0000e0808b070003648060080058f005eb480241a888c00120492b80318,
  0xcf1b7c0312950e7001388fcd80002821c0300060d74b10002a080267b0007bc803008001bb00df8c800608005c953e050802613dfa40030cdd6740022080047f37c74080360800d3d1aabac80a2080004703b01080080800d8705f80080340808df7001d88803e0802e85008a1c803402c154001e0807c37000318800e0ba021100000480280801051117d14803c13575c003c08037a900051c802a08000b308002f90f16f900620801b9100c194804609dae801dc7f1e400024224cc80354080374502f75080a808004c718538082ac189fb800360845f230002a480040800493c473348042086d66f0000308024081a2c90001c8806c0801a1100f510804e084f46300003c80480803e1d003d8c801a0802263002630803408009fd063678807834d89800369f05340044021424008486f3cc00be08019ab062fa0800e1b9f1c00ca930f300018080083f01c80080241dc8380078,
  0x800a9f01ee88804e11e83c000e08003fd017fb080520960fc002c080003b051dfc802e687ee800fe63cfbc003608000653aded0804e080004909356c803c080374f002fbc803a0260b800863943b4009c03592c0010080286700f8048186a4428800740800c6d0d255084e008011a13ccbf08016080004308000530aaba500ae01ae3800740800d3f2422a08016080146b001884803247f210000c197c780076041f4c002a080ea7100010880a808003f5011e0880ce0d81f4002808004c11a634c802c0c6acc01ec57087400a808028db0b6e1c801c08022bd000b7c80aa543c1000460b0c34001202ab4000200d40800004d7194800720832e4f00084c806e48b4c8007c0800fd301584080080800a6100587080040592f800c60270540012039dc8009002704800262e6244001212e4b803a60829fe900009c8104,
  0x1f12800426107c4012208000651a0680808a059ce4023e08035c300b370810e08008154fbcfc80020818abb000290803608024af0573bc804208004eb07f520801e0c7e2d90000048006046d48000a037e24003e0800b510164a8808408003a90800445007c01001c1f228800ba0800101027ffc80b0080774b00039482e00807e0500279c81085f75dc000810000ad01e634803445ff5400a408083ff0025c4804608011e7005628808cd129c001860807e790137d480280842481000204805604e3080012056c7400960de12800060800bb900296c8036088a751000130800a08005fb58b5dc80025875e8004008001150c7638802c084bed500010080ee05382c00de080986b00268880ba17d4d4002008000e915935c80b2080002b080009dd68c31006636513c027802d70c0082080143b00a2908120080095f01e0f0817a0800b5d0019bc809208000a3080026903b939006c8986a00006080e5570001648016,
  0x80000b08002231a2b3900582267e8001e0de81c0018080022d3c036c805c080028173a7348058081667b000ccc80440801af30011e48036075eb0004e047c3c00c0080319f02638481aa0800d690aa78080344f5c4800f0080089b004ae880ce08002dd031c24802a12e37800640800c0b00168080180801619001ad080b008024d7008cf0800a08003cb00d5848080082c03f00082c819c080534702010c823009f9d4002208000b5183c008036045fe400140801c4f07c0cc800a080160705f2388020080be7f000398809a856cec00620804193006520804e081b98f00008c80360802225033d2880720801a7b154d54809a080a759002a0081921046ac01b608001d333b9d0800c32c628000e0807c19000d4c80244065d400540800295080032b00d3e5007c1faf64002608118b50001188172082a63d0003fc8014ae13fc006609c0a47000010800a0801e4f038304803e080134f00b1e080b20883bc0132aaf6e801c8,
  0x8430c300023481b208046c90154b881ec12e620025608003fb006f3c821208001c900e530802a44dbbc0012079be800100800683006ca8802408002510800259037411000e03d88c00a608f6880032080238300aab480ca027ed0002aa5f2f4001e08006fb165cc080241155a8002a061d4c008c080357d00c7dc80120a2968004601fa0400029e399800f008013d9005a58801c08000472153408134022a18000408001f7033a50806c13e138000e088a52700001c8054080085302d544809608d02800040800a990ab480802a0801c2d01cc5c80060814def0001e0803608008332c1da4801a08009ef47d3808462085904d0000d4808e0ebda0021206d2740042080049300615880b20727740078124e0c002408000e908004bd02c605001a07550800a0080082700a578805c08292f9000a30801602106c001e0ea6a800960858ad100011480120956dd30000188008,
  0x800c0791144083460806aa300750c8362082c64d0004f080a215f87400b4089a1c000409f99c001808021c7006d5c8002080d94f000fc881c0080adc3002358804828ffc80012d45644002c171af4000607dc50000a08004cf0a584c800e06b84000100988e000480804ed103c69080020804d83002084804c02d2c400600800335037c8c800608002b306b14880a2080095590de6c8006282d38001a0807e010015c481ae0546480492080258100180c8072080004f08000bf07f5c1006e08005810035cc80400786240084080025900672c803289cae80012020fd40012037910006611053c00587becc4000c2a0aa4005608aef59000070800437a8380008019d48001c080040900a1a0801457e528006008002bd0e35e8800408c9a7f000090813a0811fab0001ac803a21bf8800e00800c25005d68805a08001a518979480600803a1f00afdc807c,
  0x8072f500156480460800fa303ea008042080d1770002f4800c08005b30d3eb4805411b4dc0036099e70017c206378055e0ddf14002808016692a1c2c80080800dbd0a97cc80a2080016701304880103ef538000e03cd240016080042534f2f08030080327b07d9d080020801ca5002644800a081106b000498804a08006a3060e6c80100801a4d003054806c081c7fb00090c802408357d90000cc837405e58c000c0301f4000a080360700a4d0803008257530002708008023b40002214e4f40006080268100ed30801e27e214002a01e1200038d5c3b003c40805fe7000c18812008008050020588036080006d08000c71c458d00181d7564005a3496680006237aa4002608022a3000e00800608007ed0023cc805e080015b5af94880380804d5100abc880640800137063000806e1289fc0042ae4ee0000405f38800020805b2500d46c8016a3486800440800e5901c5208090,
  0x112b5800586240a8001e0800529006f54803e93c6b0004e01d3e4007821c014002a08002ab050e9081d4080543b006d88817e04c80c028a059c0800460801a7b001ee4804208004a3004578804a0847daf00011c801e1b818800a2083eabb00004c807804354c00040802d4d021c84801e08004cd003e40800611823c00187144bc001e0d95d800384b50a802ca08000c10540dc801083855400061137a8008008017bf003d88801e08012cd086cfc8018080013d2a45d4804608652bd000060802408005110034688018a32318009c08d90a900003081280809fb3002ce082740805413001a28829001dc3801140800199013310804c060f180012080004906efac800c03ebd4000208000f102d478802a04276c00300800833031bbc8016033a9800429e4c24005c11ef4c003c0357a4001c080018d01c32c801e08009c7005af08002,
  0x73ba800420801b31011184802c080170f0035ec809608243f50004a080d808022390014508064026d18006c0800eed00111081ce0cf06c05666400480160080006108000670baeb9401208003fb04593c80606548c4000e08026b301883880102dd008002a5ef074008c08001c9029324801e01d9200018075ef0001011b4d00026080020b00d7e480640872ac00144386dc0034084f73f0000b480a83e6f7c006e136d8000d815a210000408100510002288068c4473800820da874000608001eb050fb880020800ef900c224805e1c02a8001e5b5b34003608002952b9380821c0800d1f036b888264080016701d880813a027e9c00a00805d41010bb4809c0800e17005d8480bc08005a70036d480ca080264b000bb8801408002651373608016032c64001e0801ec7018528812c0804b0700a860801408048a10309e8800608002b308003fb008ead00240801b23000a0c80c6,
  0x8003f50da3048048085af010000fc8048024ccc00183edc5400022fff30000407bf78001e0803eef00ad7c8030080007f08001d30268ed000649f440000208a17d30000dc80461989300018080022317eb00801e5884440006082d6b9000078801808013930138788092368b0c003a080043f0bbef0800c046398000c08028bb05d24080025cb57401b60800977001790800a080003d080004f059d2500620808131003ea880360803463002e6c833408b28fd00008481a00490ac05680800f6711241c801208038570005d0802408005cb002868801808000ad01c1b8800608014b100296480b03a82a400120de6f80048080632f022b8880220479ac000e0814435000c28804204b8ec00180803a6702d5d48058022f7400aa080064900eec0800a080aa470006cc80300a4555700000c8006033b4000260829acd000cdc80420818c5b000110800c06cc28005e0504fc002667ddd00034,
  0x8055b1002528805460ab40004008003f500e94080200805441012d0080427b486400fc779fa401c0085439b00003c80c608053b900ca68802c0803373010ca0800a0801369000b9482d25438d8004208022db02d8fc80a82a27ec002a25f940001c0805b1f00574880aa0800c0b00fc7c80100afc14001e054af80018078a38000e0846cc30003c480a62148c0002008001b10cd780800a080127d06a89c808c0800e211ce9f4800c08878f30001248046080044900a770802408003df027c48802a05481c00320801ee30145f0803c08002ef005f78805e08000354b1f14801206d8180042080bb4f000ad4802006ce440016d870c8000616e3e4001a080489700069880f0081152700045881aa080592102e43c80720810bbb0003b08010080008b02625080b40a336801e8080011b00c8388010080136d004ba884fa02de5c004632590800200801c450e31e880043508500006,
  0x5c8028004608003b984f774817c0800679003034821c08020b90099ac801c08000df35169c801a0758c0001c080018500c228803e038e4c01ae0806343000e7080180816a89001200802cb41898001008015bb023b988014136c60000c0979780046726e4c0014080097113a614806c03b9ec00fa0800df30c7e1880240800cb91a50808158080010700ee3080c4080047f003d988036066c0c005a03265800200bdf8800180663080148088698013808005f3239f58801a036a9c004656c688004e0800923008514803c0800de7001e248240080d661000114813acd6910002e0805e75004a7c805a0ce5200062050504003008001670c2efc80780ead6c00961e302000482be9d00010382bf0005a080386500071480140e4fc4002a039bc0002a08006173ab64c808e085ed8300003081d41647a8001e3f189c0002,
  0x3b8240088031bb4006e0838a430001408064080004f03dba8807aad8ebc001e346178000c057a7000543fab2802a008053810009388166c544ec00069e79900030080552b000c90803c08050c90047e8800c0b53800018080024102ae708050080015d09b470809c3a47c8011e08009434e429c81e80816123000e5c824a08629800420800013578c1c8050080b94700869c803c0800ad9003214801c06f09c004a02989000c608f422b00001480661af8780076196eb400a2080139130463882d20a581400120800c770068e0800c08179f500044880360ac034002208b840f000018804208435370003cc802408b1f4005608000b5080016f0154a1002808002b308003b3014911002c1a2df800a63719dc00d2080089b01eca8803008025cd0dfb78839802f888009c080524b003b80800a02034c001e0800ed10053d080b00800463025670803c0801835003ae88078,
  0xccbafc00080b58bc005a08017d50d7890807008440bd00027080240800f25012f48803208010030fc9f486180801517001504807c2b7874001e08044db000de0801208000e5011e5c804208013d5001cf8800c08000c104c0e080540800503d7b7888032080c757000454803027a7ec005a08001c10922408184080002908cd488066158304000245ae880040080980b000198801a1d979400060fe498007294cff4004608189bf0022f8806008003ad026ef8802008001d3482bd8804608003475590a480380800821a2c3d480109163d400440efe4c00300801ce10ab7fc80b2080157d005bb08072081519700213c80300a887c0318080824900072c83186ab2dc0056080032b08ae8083100803a03001ce0802608006a3002c5c801e3828c8002a080069d00485c800408020890eaaa4800c080062300434480620806ee3000b60800c08005cb034238802206b8bc002c0bc96830000048034083fbed00003c802c,
  0x8025cd013da4802401facc000a08000f12a8dc08050080108500d520801608069650004a4805a06d8c004ee0803e2900bfec80120800d8b1e2d40802e0d6ee4000c0797ac003608009436be5608026081752b000184801c080033722c9148032080d4930003e880580801fe70fc9a8821808001331ffc78822e082265b00046c802a23ecd8001e47b024008a0e6918001c098b200014802348001c08072e3000c00800c0800089080018508af49000c080b005001e3080660a9b8a300000c80089aee3c003a080014b60978080b6263d2c00b201bf30000808007614ab8a0831001e18001aa0805f9900186c81262a70200050080a60d0014c080e40801433027218802205a3cc019442baf4002801ac4c0098b863ac00660801349002140800608024c501acec802a080f043000e60807608008bf0867b480481a8344004a0800751006850801c0802593018b58806ed18c840034,
  0x804e8b0098d08018080035b10bae08008055210002e035574000e032ae8004c04f2c000542eca58001a0c55cb100000480842496040022024078006c08002e7006fc080060f462c043886628c0050084b44000c0802ea50390bc800c080035b153034808a080890b000aa080180853a770002f08042064d8400540806e95000394813e0800509008f0881ce05d2ec002808024a1000a7480268d755000a63aba440042020280001a5434540016080067900d6e08014186458001e0800c6103511480580825b8500030c801805906400140800e3b002dc4804003ddf4001e080136902aca8800eab71fc00240804297000cdc802a080eb9d000640809a1266cc0332079288002e080819d01682480687ad04c003a0805d6d0009d88012080096b1d97548072168300007e039024001808047c30006fc8056183fc80006,
  0x8069bb00095480200c1a9430000048298459654002c08004253771448046457c5000d8080009d0c99c08006080480102d9b480081143ac005a02f5f0005a099824000616c5700072025dec00840831d6f00007c806a0800f0d01eff08014040588000a080062f6bccf480485f8d4c0008082aed50001f4809a0801b6b07fe60822a03a814015a0248b801f4080d489002330838e080010d08001bb02d7a500061352b80050080002b0f23c8803a0b49cc001e080916100031881580d2778000601f9f40010085cb3300027c800808e4d7900002c805209cb280026080bbed002264804e080008b08002a1030201001e0805a0d000d34801c0850d9100006c801808024bb0023f480240804ed7000324803605a1380044083936700032082d476d268005608023c0034080a3ff000a4480380800de501bc94800a074e2000385b8250009003e8100160132f9003c0,
  0x76cb4009a020bf8002c4b7f90004c3a8be8000808041e70172e8810e7f265c005826c8d4002608001cf0ceb90824a08018c7034ee4812808026b3000f8c81a8080477101a0dc803c08006551e212480268b0d4800880fdc08012803ffb8003ac831b402b205e080007e8d99b40020d10fec000c080dda10012dc802802dfcc006c2fef2c0032080685d00bc208028036c90000ead747c004e022a680006080009708000bf0852c501ce0800d8100ce908160080017b022b30802a080018d01842c8038080085f029cd4805208ecad7000048809c0803899010a70809cd0ada8002c08000710340008048174e900018080a1750005c0810e06620c0094038754002a1a7918045210cafc00821c0200002607393400060a4ffd700000880280803139072c48801403931000040849dfb0000a880360a0537500000c803c,
  0xc5755c02fa0801139192a10801c08000e517c29880d412085002580800029153a0080880801633030ed080b4023898003c08001cd1b747080ae3a878c007e01e1680032b9010400520227d000143949580006080c623001c64809602d010000a08002f505b35c809c08016cf02a5ac8060080269f06bae4803224f4a000e40c2a58000a08009f503806480240804c670224c4800619cad000480202e00002068bf400060800aab015d10807c0800bb7004968809608018f501e9e48018080604005608e882b000010803a2f498400a801e74406cc01e4ec00c6080187f001788800608003cb00876c806e984940001e3f1ae40010aa3bec0014080637100364c80122ed168004c03450000086ae1d0002408085630006e8804c0871bfd0000308056059f7400720bcc800012080223100091c802808004a9005c648008,
  0x95ac405580800223019b1c80660802fcf0114b8801208030d10012dc802a0801fe7017200800c567c0800ac08006d9002c70802408298df0009d8800c08084cd00255080a8089760001e080556f000834800e080138104347880e2080276b0c6534800e0a182800182800b8002808018c1015ee88006080062f0176dc8036080755f00165080540800a6f01c4288044123b8000520805999000c5484d01bb68402c20fa578000e08038a702dd9c806c080076d6697dc8030ce05f4001e08008f52c792880221327ec000e09c20950000088028176ef8000208004813451fc811208081050002708006081692b00065480320800821030520802802d2d00014160918004008005b3019968801e04794c000e17cd50002e082fb0d000954805a0804cf3009a808078088c5f900003080060801565003714808c36a6dc001816efbc001c9d52ac000870123c005e0395b800da,
  0x80205104902c809808029d706a66c800437290c00140800ab5002cd480f00803d4304c63480121ef508008a180001170556c801c0808b9300c924803e0803afd00ffa08054100006709eca8804c08006b91c87208008080862100fb508016080028310d5ec801286a900002c08012b90093b880280800b5104ee8880d808019c7012f78803c08002950867308014080d1e30001a8804208028db0584d4800a3fd290003208008bd15914c804e08551a700007081600800ae70d00b081da37cf8c05060289f0009a08067cd00129c800604ce3000781031400014080d711004b58801e0c6729f000004805a08038530032a880120801ec701accc8024081e1370004848018c9e254004e0e173000582e4ac0002c3ee2c8002a08db36b000034800a08023c5000c0080900800af304fb608020080101f45fce0803a08013bb002d0c80240804aed02e70480260234e8003a6a0be400a24d6760027e09547f90000148078,
  0x8002bd01be0480aa08003a9091528801c084ed37000210800e08012c10192a4809408000b502385c800e0809f61005f9080120cd78c00600396a4006405ca540066081a8c3001ba8800e080536300115c800405211c000e08000b50d247880c40801079004230805c01b32800c0080266501469882dc080130d060c8081c805ba9000660804d8d004d7481320197c000fc0d5c2800fc08007610aaed080280801feb019080807e048dec0032389420000ca25788001c70b7b0004808006cd007bc0805001b2600064080026500bdd88072082aedd000a5c80240800bb7109104803608442210000c0803c0801345014e9880380e7298003a5b08cc0006182b680006ccea84006208001196de78880160809d2d0066e4804ea05cc0003e01cfac00040801e2500e8a480ba0426a801da08000bf08003f501d27501fa08091ed006fe080ae2161c4004e08002c5013ef883ee,
  0x5ce9800301ace98002008001f701505880a60809af70001a480c60803a510038a0800c080002f07447880ae1741440012133668006c08031d5000a5080e4069d38008c0809faf006c5080104f2390007e080254f000654801404432c003425c38c0080080124100781481ba0b21d000e64b027401b40a128c00360805d19001f508008080007f080017b0d304100b8c6e550003808060790141e0801e08000ad0286f480040808ab30023ac80b008000bf08001370ad0fd000c0805afb0007dc801c080015d080097700a2e500e4046134018c08006b90085bc806ec390d0003c080085305cc0880600804faf003958800c0812ec50005e0800c08000f10bd2d88096ab0a9c001c0800cf1012fe480e408026530e1e4c8366080030500e3d082760804e17009f9c800c0800089045c9c80260801d1b03a480804e084da970000448024283e64003a08001192b7418806202d1540048080029308002f5023b65000c051d1c0010,
  0x315450001a084142500005c803c0804c7f00275c80be080026b058b78818c084a4410002d080d20802851025b0c84c40808f2300d0fc802206eca000740291080036080234501dbac808a08002772cf698809408016f7003ed0802a08006f1007fd4805008080cb001c9c809601a330001608062830002648008970e4c0052080210d059af080bc0803059000d28804c0c21c00002583b4400480803dab00055c801e0746b00016080061708b1c4802c087c640022034ae8006e031804000c0473cc000a082574d0000608078080035facdc70800e08683c001e0855db3000128803408003010080708368188960025817483000f014ec10027c0800cbb06062880f60b60b4002408047fb00664480285a909c001408019b10027c4801eba2c500034020c2800420801c8b016a64801e080015b014388800c08371f30000f080480800e2f62fb2080380825e53000070804c,
  0x80215f13c7a080ea18b96404a661ab0000d608046df00791480aa1f4c000048021a30005e0800067031dac8002070990001c08006cdcfd7e88002080199700a12c803408018850271bc804408000df0800301010f7d0022080064d008940804ebc3ed4000866af94006c050284001e08b5471000080801816c850001e075af4001608002c517b818801408000fb0296c0801004ede000720800b470018e48014080f23b005e5480ba0803f79021b60839a021924003e080227f0344b0807808004630ac28080c406c138002c0806ebd002ba08058080166d0f669080f808003d11bad008202080125f012564810e08042910478e0803c0cce580006083d2230000b4800801b41c000c1a854c005a168c8000587243b0002a080724300b2d48026074110001632b91400440802417038104803c04f5ac0016080003b407bf8801808001a51510c8804a080101f002a8c8082,
  0x80166f0032f0800a1e792c005404797c000608006652fe7e880c003ffa8021808007c30292b88018026848001609354c001e01ec6000360805cc300f39c802a0800fb51933e0802c080202d00ec488006081480100017c80168c6cd000d8228060017602531c00c608758890000c88106061c14008008ce5cd00008c80a0080467b00300c80080807d75000214803408050ed00495c804e080021d4b65e8808614213c048404efe40032457550008e0beb54001e47d2b800260f9ab40034081466500065480080bbe9330000048022101e500048080296f01f320801a0812095000f8c802a1da698006408350f5000390801a0800551016c6c80401978bc008a0804e5f01e9d8802608004bd013214803c36c14c00420801ad700cac0801e094a08500001c80b20802a0100a9e080300802135075e40809808000830a21f0802808000d301a34083260538c4006a,
  0x2b681c00ac07602c002601cf700046081cbdf0000b4800208032c9020b60800a1850dc002a056fe80006080247f0010a480440fa4a400dc07de5c0096080002f0572408020080013303f7008036369e3c005a0800ce3001a2080060883ee5000104807808e6b5b00001480226aba2000aa080ffef0001e480246f8ccc00300832c5f0001248048080580d000c94803a0801d5d0106e0805c080125339983881440802b5505dda0843e08003a902803c800a080235104c3b080b408198f5000348803c02e95000ae1590fc005009d91c0022080015b0562b0800c08000f1088f68802601a2b401da35da5801e6158014002e04e450001a080091d1c2a3c80160806727002a90808c11c9a8001068f0b8007e0808ac100cd2c807e08000710800089648661003c0808c39002d788012081ddfb0012cc80365766a800440800d8529d0b0803a56f8d4007a0800125080035b014939003c,
  0x805c750014f08034082285b000cd88002102db40004085f50700006c80060a3f50001e03e8d4007e0800125ac0ff880a2080457f002b74807a0804285006dc0813ec72e6c001056af6c00360a0f3800301902a800304d61a800060800529004cec8042327dc800300804ac30021a880b4080072700b8e082960800ffb00187480be080024b59cfb880621c2cf40054081822100016c80100803a5b000bdc804808003775a317480800800740028092664013a1c7e4801d81fb4c8004211628c000804924c00dc0852edf00018c805c033d9c008a08000e308003a905c95100040805567001008804e087e17500003c8018306b3400b0038a2c000408c4e4018208036350055f0801608006fd014a84801a026b300006277fdc00420735a00052154a4c005c15251c0178080247d06219c82c41a2104021c2f00f40020,
  0x812659000198801e0a0644002a08002b36368b8808c080077300ed208136080856300081c81320c6ed00084089eb5700001880502a2518006c080179f0464b080ac0800dd50ca8a88426080010701356c804408c032b00002c8012b53100004e1ce6940034080e7df00288c803c08065ad00102c80200801e01005144803c0800167652834801c093bac0072080094f0c00f08008080121f021be0800606a79c0078080001d13e11c8084030d540022080057701393880cc6bfdc0000e0802cb300917c82e2080a18d000aa08052130854007a10d4f8000a0f230400328a68b0000a243aa400908fb314000e08007db03d7808198c617900270081f9790015b080cc5d474800de08003735bf1bc8018b92ccc00100800049080011503bfc5004808009552ba94c8024046e6c002a080006b080080f037aa1003008001010800191135841007e08469db00006c80b4080035b01c5cc803008007d338f13c8026,
  0x800119b418908038023de000400803c010015608074086848001826765801de0824a9900012c804a08053ab000f68806a08000e9031d1c804a08017c9006eb080548723f8000c080087100401080940402d800d20800c7315585c8348080004763e814801a08007c30766c0804c081427f002328802c0801993009430805808001eb009720802a080083f00ed54806c08010a3003c6c80080e26940036032108006c0800d012038a0804658a0dc003008190630006cc80320800755002990811a02bccc006c02a92c000c02584c006caef164034603d188000c040dd00012140fc4004a0aabf470000088048081484f000148821c080c731000f1082042c5088009a080006108002a10721a500f602398800da0800a990d4c54800608009f502ee58804e37e65c0046080006d0be020805a0800ae5006984801e080115904401080560809319008a148036456248001c080aeb9005be0800c,
  0x80040900cce0803c080629500128880341cf980003c0803cc703838880300802c59048c48807428d2c000420800641015824804007f5840006319e30005c46047800300896d0300002880280801e01037848812608167ad00152480b017ca6400be080289703c1e080120d065c0038080650b0004fc801c0a0778700000c848e080232f0e1bf881860ffb24000a08069490061c880ec08005fb2b30c080041479a800386b22f8006a08003e500bd2480082e837c00400800e1d03e2a4801408cc8590000748034641844005a08005ab004260800e080026502144c8046add6d800685bd018001e0d90c4001e3f2590001646217402340a16ac003e3f1e2005fe080008303cd8c808c336934001208002ef183208800a0800cf70317c4803e13394800b210f83c00120801e95032910802a08ae52d0000248026080065b1024d0800a08029f301b15c8066,
  0x80085900206480060a59600012323ae4004a80909800e2080931100cbf4818209602000180801fa5000bb080240806859016388803644e40c00fa4d9d480006080103f03e07c80240806607009f24804a16fd200040b81d6002460807faf00bf0482340802905001f148234bf6a8400481d9a8400080801b051429948042053f60006c167c08001e08139f1001274800a080319f00088880600800517ca4268801a02104c0012080003b1af6e080f0080020b080024b010ac100dc080023b0547f8804434fd0000a008000d308007cf016441009808060ad01fb10807002ddb00068082acc70001a0805425c018003008025b10871b88004080cd3d0007b0808002cf9001cc02c058008a02187c01e0080426100549c801e0650b804d09f07480016080dc93002664800608053230004b0804e68a51c004a132520000611c57c003c08141ad000b0c801e,
  0x809efb00880880380800ceb2f6a8880241115f0005a13df0c00040809199002e448092271ab000d808a7a0007806b3f003d8080018d08001df03a9c100047e3288047a4c1e14002436179400266d027000040904c45000018801a080397900065c805208251650000f0800e12be24006408044a5030e04801e08cee01000030807e0807bf1009d44800803fde4000a08000c508001cd02f431004a080002508008f905f5ad0114cf818c0048080006108002b30f16e5001cc572dc001a7ff8b8000a04a5bc00140801ee304118c80360800115080017b01cab1001e09cb14001e08018f514a688809a0802f2700449480120803161001fe0800c080074b8cbd28802a08026f5070734810a084741d0000a0816008005db0e32e082c608056330023fc800608001b103495880220951e400304882bc00080ea9940186080c27b000a8881740451a0003a08017ff0011ac80545bd73c0006080132d019bd88006,
  0x800337233f70805408055a9006ee8806c0899d00006157d34002a08002e3bb3d708012080047f0c722480200802011117bb4800a08079690161e8803e080640300516481020800fd35d5d68802a236494005208003c715d080807208001a310d514801a08530950000b8804008c598012e08021af0cc77c80406aee1c00aed119f002ac080006106bad88048418758037e0813c0100033c805c03604c0034083935b0001d480140802dc70217cc80642986ec00380800239013924805403ba14000a3baf30002602ceac0004080010713857c80321f5d28003a034d7c001a044090001e54e83c00dc7afc340038a5937400600817825000fdc837c084e4c007a08212b30012a080904b6d00001008f5d59000060801a03369400465d6ba00008c090b00046080358d0004a4802404ab74000608136c70000f0802c08015290029388058,
  0x9b47980092101594003ca07224000a01ed980012082b5d70000fc800208010f1184ca080342e5a380074080174100b11080fa08004b10123b482360a054b900001080241800017c0e5b8801c024030004a0828fcf0000ac816608000250a311082a8080074500c1c0804e081f38100112c807c080cf6d001c74809e03a07000540802fed000bd8804657897c001e080007f08000d304d401003608029e3075e948140081a11d00223c809008167cf00013c800a313560003c08009ef3d651880140666400010080305500252080ae1ccac4000c48abcc007e0800de7001b308026080455500347c807835d9ac004c05e9bc001a0dcf78077a80695401624990f000180801297177a408028b3595000064e3474000e05720800100807b2b0006488048709338002008083ff000638800a0800167addbdc8080030f340070111edc006ca3956c001e,
  0x8000490bc5c8819201d814004e08002810197e8809e0861d7100008c8090d4fc0c00246c857c003a080004908001c90c240102b22e572c0014080089f41d06480340801b05009eac800808000df080048b01031d00064a3b30005a034e44008a0803e09002f98804e080179501a914800c14c5c4000a0800ef95143e0806ed4e5140256135a3802f0025b08006c080624b00032080780800b57024e50801c082a42b0000d8804208001e720e0ec801a4a68c0006401de98000e2df0d40046080048b7984508036081442500140480560803b23000d18804e0807bfd0076cc8064170b1400ec0800a49082634808412d66c01f205d8f0002e01f07400183110340024063bf400264e86b000c408002d701e64881620a5454300000c805008003fd02fe9c81ec0840aa7000404808a45575801840f2df0000806ef8000160800b650039e4805a08003e5003a208054,
  0x9b8d0d00001c801c0800a6f13effc8026080151f0fa44880420802e6f00208c8018596cec006a337fe002f4083fce900016880e408001e700eaf0801a6329e4003c0b8367700000480a808004c100443c80241acf5400340805f5d000294803e20afc8008a678acc00460c2cb8000e0894073000094800608002f5050500801203dabc010804aa5c030a080175d02bbd8808cd484600036965cb400060801f4b009e48805808064f10092288014080fcc5003710800608028610008ec804608000c5257658803008001bb00ac38801e08084610018fc80a8081bb8100029480200802ccf00593c804608247850003008024096b8800e607216c02580dbcbc00f003b8f401ea09b5f800d40835ec90000a080220806539001bcc80120809b63000498806e08361db0000f4800608083d700025080461f1c04005c1c6a2400040801e3d0025a4803209676f900002080100efc400174,
  0x5c358005a0305c4005a08001990d0140804e080058f03eae4817a080524b0190b0801808005fb2f0a0080448b9d18005a080394d00a1cc802a08167810010d0802a371cbc003044eb040258080403f005aac851c080538f0103248052083b9ad0004508002080ab0d00091c800408000a707a1248002db236001089a68500004080006d085038802a019bcc009065f1fc00a408025d9002204800c87d91c001c081ddd3001044800c1208f40008080013d04b964800c1ddf4400040808f7100036c8038080b95100481c80180226340088080127927da1c80300800b6f1417bc80249f8664001208005930072a88138038ad80116080037150a224824a0802b3f015ca882a00800b150039a880a20786fc009208000f1075820802409f6f39000008801c08439670000608020080035b02de20800633b684001c080069dadd4d480c008008f539399c800c2c523c0014080d823003d1c8078,
  0x80014b01824080ea09c3d7d00000c8086080001308001990e97e10016080028d7e041480f00801915012e1c8012038f1000840802e0707564881a408008691447e0804a0800133080015d026b0500dc67f82402482058bc00665f9038000c0800713b64a6080844c8ff8000604f18c0136469920002c15abe800c60bd2c5b000004800a082f4dd0001f8804201c37400900803c710424d48012080013905172080bc080909d0019e8804608002871f7b5c809c05ed4c00bc0805dad00225480600817c030002d4800c23ea9c0070bd0834001a08013f33b744083a80802ed302579080c60802ff9001174805808003d70251ac803208007ed080085d001e51001c0abee8005a0888715000024807208000fb19a700801e089de1f00006c806c0802b2701bd14822408053ff004d14802208386c50004e0807808000e507f4d0804476cb6800ac0801efd02f97080060800de500195c802a08021f10b10308008112ee00022053fdc005a,
  0x314e8003e824b34004c08001a500d17c82760355f8049808008e93806e88018281238002c0801d89002920801c0800a990037c88036019a4c000e1850200016083c80300003c8044081997b000094805a08033cb00698881aa0800bcf092134812a080028d0269708030080002b0c23d0800227993400848c88ac008805b89c002c04d21c001e080020901ce40802e0800f53174abc808001ea940060045784014a1469b0000a940b6c00121da7c80024053490007e0800185079d3482de08000b508000f10a2a8900167808ac000e0592f0017a0801b3100a33c80280482f400120a7f58006c05f070015e08003a10062a480100381b40072080047f090210802077a830003408000b33953b880263d601c001688ce9000140805d4f002708804e083fb1d0001cc80220939a80062080090500655c802e0801aab01bee88084,
  0x10e7a4007224838800420bdb4c000c08002590e829c80320c5558001c08006490159c0811a08021d7009f9c833206af28002208000590b33f48044080e6c500015480e80800c5b00717c801e06f2d0000204b02c00302d6074006673fe20000a0798840014478534000408370db00006c805409d9d7100000c80b00800b7b0c913480ae086639500005882c44d21500072080887b00646c801008005c90311dc8054020964001808121b10006b48006120a68011408000c5173d6081342188a8031802ac380166081188d00024c805a08008f9002658801a0808b13000584800a02bf80003808004490345d08028021fc0000e110d5c0022081077d000f608036080022d080046901989d008c05b76c01244a32d400ba54cea00104080356f00af2880480de208001c080a373005550801808000fb2d29a0800e4318ac00040e02140012,
  0x8080db0005588012080044956df24804401bc14002803420c003637bd800006080e52100027c802a08000591000e08030033b40000c7c891800260d53dc008808094b50026dc803217537800540800047118ac080423706b400cc0edcd40052080003d08001335d2281011a23edac035c2b5c7400280800eef614fc48320308d04003c081da3b00020c805801d394002a085549f0000a88042080298701659c80ba01eed000740802e3900a7a8802808000ef0336a88012c6eb8c00424efc90001a8846cc008e01f920002609590c001e0817ca10007a8805803d878003e4af72c0016164880000208011a5001624802e01e960003e08011c3000d7c8010085554000608002ab01e3d8805406249000420800df31d2014803c080c395006b7c80140800cb50242cc80420803145005938804808034570336b88378214e680166,
  0xc6fd0006608096cb000ee4805408350770000ac809a08008e10174788078100025f0469f88030042e2800120801247002a0c801a080eeab0003408072377624002824c47400c00802ae300f7bc803e08146990002b080a60974e1100000c820008001f30097f4825208024b5005020822c0ad4a800842cbec0014a0800b7b0014048092d7f908004c0245d0000e1e1fe400220800067092d3080060803e6500bbec808c16abcc001002abf4008c2dc1e400d003c69c00020800f7f078470801e0801eef06343c804608000fb020c58800e08003c7006a6c802a2b4d28000c08001a300fac08030034b20065495396801380805c3300027880945f3160000c08076730121f8806c08034a5045c90805c08028bb04e7d88096082793d00005c803a3edf780044080041914b2108004080017bac435880020808f3f0044bc8004080092b00dc5c807e080006108000c583c641001a08010510018748052,
  0x8001611189e0801888f230007e080026b25a16c8042080048b457d1080300b805000380833be70002208036116dbc005e080157d092058805035ce58007e08167cb0000a480161a6df0042808001c903fee084de0807c3100fb04808c718004000a667218000808033c10440a880884c8468001a0801f390016e4801e0809311001fb8801c080179f0185d0801423b9a8000c080019977227080943607080014a25f2000160493a4002a08022210665a080241f2468003c0800d870483608024b12748000808049d302f728803c0802897002ff0803a081886b0000b48086ccce9001d40a502b3000008803a0813b4900012c851e080b23f0063888064506310001825d940001e049464003c148efc000e0800b93014ef08016056bbc003e0807dad00ef48800a08092d500098480200805c89000f5c80d80ab70c007008012b30032f4806608001bb74faa88044,
  0x1cb82000060844783000094802acf8780003a0949e5100000c805c0801b4f1a208480a008005a7129864805c0800d0181ce0c80161000013316350801e098b44002c080138b000ee48036095c62500001080940808af10038b8814a1154f4003234c330001608010910098ac806e096a5800160878fcb00002480ae053280002a3e41bc014c034a840012080009d080010762ec110016080287500372c807403407c04001c17240434080391d00064c800c0800cf76b443c800a0801105219a0880300811fa5000768800208019a901d984800a08006472a2b5080481509c0006e080085d29649480060802dc7017398801606faa400540800e75002ba4800608003e51b6228808c237b200012083258d00011c802a1388c8001608010f3000f24804206f1c8002a60c714003e0804219000908802a21f3dc0006025828000c0802d0709c9b080b208002e30368948008023e54002e,
  0x1b59c00763035b8000c08a5103000090816811322000443a35b8003008025e100470880345d0750000e08023ad0156ac80100800047058fd4803c0805381000a14801236f5e8002a48510c001408123df000b2c80360800d3d0044b0800601a89c002a080067f111b90808808000e53b2e60802a0c759c004a080de6d0024e8802408051c1001c70808a08119e7000554848c08a10c025e08008e927c2f880d8080993b0004b8800a08a592f000024801a08bb027000050800a080011b0204cc803c084b7c900003c8018084fb31000054803c080a3510001d4805607a7b00046080002f2400cc80260805107002278813808007510096c8811203e1e400563c5ca8004e1245740004083911f00039c805a0801d350bd1808042c5d9840048073adc0078080346902a3b48104083f90b00006484f6080296f00f078800e08029ed0d2c048028080016f00d794802c080096b017c54800415cc9c006e,
  0x80325d0013a4805c37f6ac01080815119000a6c80542fd91c0064080040708004cf00b635000808013af00178480b20391c8000607e6cc000808260950003a4801c08010c900bf04801e0803167000f78807208001df07a49c8090a2899402de080327b000a188472080024b0800313020815005415d44c00180b4cb4005660d900004cab7638000e0c0ac400063b59c0000408415930000a8801208005cb008bbc80c6188d78002632e0e4001e0801085005e00801e0806bdb0003a4806014b45c0024080831b0008fc80580846e5900027c802c041674003a080003d04e0c08054080152b008838803208003350051ec8004080169f006a5c8032a31a08001645f5c4006602f9d00026437a4c00360801a2d07a9d8817a080028300796c81420e7ba0037e08012af36732c80320800be144f54080901760200030080013d128cc0809a60755401760582e00036,
  0x1461c00048080079f3b5ad0805a0801885000d1480120ce50800ce4416ec000c01b9a4000c08050450057ac800c0802f09009194809a080002908000df08cc410006080085f050bbc8044080098f00da1480f0063d7c04900e8e54004e156ed0003634d8a4001e1cf758007a08015f70066dc803608020a1037468800c0804c0100b1d08058032ac0005095d7a0000c080078b8f6d58800a02450400320801a7b077e70813e14735c030608002c5bfb92880340802e33000ae080240810127000258802a37e2c400380ea124000a0800f7f004980800671f79c004a052360009608016eb03903480280800823244d1c806844f80c008208018ad0028b080c808001b708003f102780141b0080232f009860809c0824b9b0000c881ce08132050025648076080083fb8cc20800e08009550101d481e008010f10c685c801008000e908002650c993d001e080080f1e8a48801e08000ef01cee48018080c6dd00015c806c,
  0x82c94b00027080b4300dc8013e42d95c02340353dc00cc08083dd005544802031a7a4004836c7b4002a0800bdd00bc0880a8080496d026888804626a3240014080811900cfd48042b4d54000060803ed70285bc8024080148d052c9c8012081daf700033880162d4614000ed9688000220804067004d7c8182170fc802c408cbf000c608033fd01aa0480180805053004b4c807e06ea28001c0802b270966c0800e0800ad900164c8034080137b221f94804a080056521e708804019a418006c02d870000c098433d00001880020e9bdc0004119dfc00500800599006fac818c0801a4d007ba48210274ed400c60482d80016080028302c7fc804e0801e8f0fe10080180800805078810806808005bf07b80080040aed6800380a64ca9000008809c0ebcf00022081352f00171c80a2436cc800b40819edf0001e0813e191634023a0903900018,
  0x3f64000301b4360000a08004cd644e5c802608069a300ad80800c08001af3bbbb880120800aa918cde48070085b78d00012c801e0d6d58000c08040b7000f30804801cf80003c555af800120dc3bc001e082349b0003188042080079f5995748254a4b82c001c16a82c000c0800281007e6c801a08000831b84888058398bf80194098bcab0000208028080102b304b30802404225800202d9bc8003408004a3077ca080080b9050003408173ff0011b88258073698030e033d1c001808461530000a48028083143b00027c800c08081af006b94807a27fcb0003c39abb8001079b13800861c9cac0060082841d00041c815a1088880062181e7c00060808d790073188016080110b49c3d48102042c18016208520f900006c8020083a6930001c48022080035f00813080140e3bd800360806dc1000b9c80ee01b6c000c808000ad08001fd0549710070,
  0x3dd10002c080a1b700092880460804f4900f804803608000970800167041581001e18b8ec00600803d7500546c80aa083501700053080580406800020080101f19c04080e218e64c053a01bb580138080cf890009d8828810f758000e0c5b09900000480de08009c72246508018080018d01ee80800c3c49480004be1e20000e03b26c001008016130023948008ccb9e40024080112d011dd480365b3de000100c7bc0000e11d5ec0024068f2c0064082283b00039c803608001b108001cf07dad90008080827b0005c880040841ac500021080140a6c8ab00000880120808b0d00153480840801085018cc480101290e4006e82b2c0000c03eab800249db4a0000a7c1cac00600802e030007d48062061268006a16268400740800ffb02ab8c80ea080097701b8988252084f0eb00004c810c08000670e5ca48090068d3c01b80811cc500019482e20a364e900000880b4,
  0x51fe0004808076030010f0808e08100a3002514800e0807883000658800c0800c0705d200802a2fad1c005a06351802320800287119574813ac48f20019c081e5bd000078806208059450138d480a20800a3903502080160253bc00203bf65c001e33b318013c03f0c0006c019c68001e0c915c0014080b82d004d2c805e08001330cb4d880080805eaf000578805205fa9c007823e05c004e0702d8006e0800c9d001d2480580800b1b0039b480c80b7c0400060800883cd94608004085d655000048802a08023e300198c8048022a0400980800527034a5c824025a8b40160080017500e304805c080111502228c834c19362c005604b6f8002e080222b0013ec80ae0ea2100008080030101afc0801c08024290029b88002080c1970006bc8012509060001c09a5a800a408002f901fca0803c0800d030032d8808a13711c001204c4900070,
  0x81075d000118800a08000b308c5148314080820900032c833041ded400d008bcbfd00009c80080755440016115dd0006c028cf8007a055fc40012081d0ff001180801c1c192800020b2214012a0800709003ff080140809203006a58801e080999500219480a61d25c00030080058f011ca081dc9d4f9800060800925297ac480108832cc003002976c0156080009d08000e90fe7910156080473900a28484ce0800a6142b838803e080524300b4bc800a01c4e8007e0846e7d00003c807a080277300f338802a08007b50049548010080037700c684806e0804a03000898801604d3f4000805a33400840c16b400122994b0008287dee400500805671008cb4801e08310a3000410801e0822273000dac800c0802ddf026a94801c0bc214000208001010a4800801c0800b3f494d78803c08003011a9370802c0842253000368804e080a0570001dc810e08936f5000040801c08195070002588014,
  0x801fff000fd8802a080050b0f28448096082e3030004f881640244a000ae64f34c016e207448015c144a30001603d284000e080c34f005e78803a0af83c00a208005f331299080549e8488014c2d73f000ac01b0780048080189b047328804201e474001e08130e1000348801208033f1007af48002080fa99001220801808011ab231910803a19f7dc00d417297c0040080018d01766480065842c8003ca80c3000c80807b2b006c80832408004bd04f5b8833a614454000808001c155811c809608000ad446e8880c408000fb5f2e0080c8080122b00ebd080660481fc0052080137b08af0080123d21740020100007f0fe444801e080017f01b3e08012080048b468584802aa3b3b80010080d16b006048800c08001c107c650803205f12c0034087a0ab0000248050080153705a6bc808808196e10005c481443a57ec001a032948003c080023b014800800c,
  0x312e6c001cadb14c007a080062b00305080be036084000e7b2a5800242ce9f00010080730d004470801208012c101479c800e02d590000a0cf294001ac314d800360801ce1000c0480280b358c0032124c5800d008003df006d388054080015d018180802c6fad98000cd342d0001e39358c001e09acb8006c056440000c08016ed04ddc8801c201990005057a25000be03fe7c003e0800b897e560880b808005cf05c89881b65b48ec00c60808f990040b080500ff41001de0800371862e5483020d5530000408d0cb5000048800808000b501a518801e080b5df008624806c080564d000f5c80160800a4908383880300811545003eb8801e0517a4002c02048c001e3089d800d80ce3a80070083bccb000168803215fb6c000a08035c3010680801208078d9007a4c8036c39d500032020a2c0172,
  0x80058f2030c084a20800c6d0369fc82a608014330d7d9081923b7a2c0068038a1400300e5fac00121e8f98005e7bee5c0006398910002c167dc80006081280b00035c807808870c005a080e351001108800408209290002a0805a0803ab7006d2c800804e97c0006081855300013080a628028400680804b3100049480b808013f9012f2480201a46bc031e0805e210004e88286080d5b5000174801e08014d50618c080420803cf700c1a48062081dfd700038880660800517024a4c80900811dad000194810e08009ad1d0990803427eb38007204191c004408024af00662c80060726d0001808a541b00002080a20c028c000a0941caf00001880780800d033f1ab8801802b0080024083c4870002a0806008008410a55a080660801acf03b1e480260807f790030e880760213b4003608006dfb73030803c15d75800da0210d4009a08000890fcbd0866608001b708007cd00a65d00d4,
  0x85071f000054800e080010d080043f042d41002a080008b2963b4800a08001a508001fd01e169001e03942c001e13a2e0004a08a40c300004c80be080092300a77082d8086120007e1e73cc00a01f3df4000c081e595000474801e080008b06e910801e080160902ced48044081ffff00007c803408002f508008150060cd000e080264b08198880a608030b90017ac80c817aebc005e039a50002c5ab09800420800347677284802e02c808011c019cc003e803ab90005438ff58000603396c000e099ef9d00002080ac0ae498002a0802527000b3480b008082430090448066080280d0951288036b81d7c0040080016163b7b4800e3f17c0000614cb7c0028bb2b1c001a08068ef002890807c623f58004a080125f25d65c81180800b5700b184802001d8b4009a0800259aea800800203569c005811fba4001e0803c29014bb080360800f0d001cbc80a20840600050,
  0x358320004208017330f567c802c0800a61079e4480467a8038006e034acc000408004c12998bc80a412e564001262dd8800340c8100009c0ab6780162055c7402a6080463300052880e40800e27006a50809c08dc15100001880080800c0724f548802a0801cf91149ec814808108ad0015e480e40800b9b7ec2dc81bc080099b03dd94801a2ba39000662bc774002a0800137080028d0385d1000a0800a9901968c802c06b05c000c08009c7012b24800c088d6ef00007c807e0800fd9060868803c080004373e6e080160805dfd0006cc80020bc8100052081abcf0005c4805013645c01d450fdec00121082e00004080092ba3909880380801f850057f880ae080454901e674802808058030032f480e60804087000fb0801008005cf002850803e08011453b014c813608015831ee6b8818c082ef5b00063082540801445033218809a6c162c0006080346d0004c880a40cbba000c408020c30882d8801e,
  0x80010d444af8810202e5b4001a0808321005810802e08004c708006ad005335001808190a300018c806008001e7080027707fddd0002080004f08007c302d881004266d28c001605e47000260811e4002e08022e1056268805a07b8c400327515d0011208025810010bc800208005171ddb9880f008125470003e8823a0804df900060485f208001e70db3f0800266e8e40024080b70d0012348012080009508000d3030ec100780946675000010800a08005b3003e04800623c9d000440803e6303de58801c12ac50000c08a7980012080180700d32c800e0946580022754704002a412f80008a080cad900018c80421b5b38010401e3e001000808fc90001e0801e08000972d1cd480c2a8c62000d8080032b004d30805828a04000c0080a6e7003fc0813403ad780246d8f16c037e4ae670009a08000ad1d502c800e478400000a02258400060811a4f0013e080320801279000f7c802e,
  0x802c57006844807004f70400860800761039cb8846e067bac002e02232000060801a89086de4800e080155f0c45f8802e08329ed000474801801b29400440800665003704800a240cf000f0b8adf0000c080010f0446e8804a0804be9006104805208d360009e64d17c018c080185502a6f480f608003e5032960802a080159114b3fc8010080028d282324803c080242901c3ec80b0929efc000a01a2800024127668001e154e9c004e080340f0007e0803c08058d5001a58800c0803235000870804e0529d400060804045009408808a0801af313050c802a080013902124080b408090c5003e888120244c68006e080022301018c803a0811c1d002b9883420801ec701ab8c800e080163d00902880840800107080018d013ba1009027fe000072133384001008000ad2fa6b48132080064712d15880f245d334000c08d282900001c80460b9f7000ba080125f0182048140146f2c000a,
  0x8161d7000324804e080095589ac008006192144001825f58403800803325004924813c5d7734006008008a5006f5480020e88b8008807a4a80146b015ec02160802a250bcb40811a0801ff31094748016106b600048081be6500015080420800a6300279c802601fa00002e080c59f00033c80240806e3b010a7c8030080055d0383f4801eb784c0004a2387a4001e85b5f000940800779389f28801408032b30051e0802808c550002a09b3dc01f40810f7b001064824c080011500ddcc801c57aa7c001a0e8f70000408009eb058a28806663fc5400ae08000a7080011b01c9e1001259c2440062080378d00fa7881cc0cf12000900800b9ba48140806c0803b1b0018788060974688005422c500001208002b3080059f0053ad000206fa2800160806ceb01a66480380b34d40174080ba5300016480060802e3f06215880a05118d80018080434f02bb18810a,
  0x22c2c00362d58e00008080cfa9001cd080461f815c014008009ad0c4c1c8006800218003c080071f0047c08010550ce0003c127818003c080065b0207f0849201ad6c024019826400f80801951000904801e09f6e00022080240b049d3481386a5ccc001408072f500416c807e0800bf503fb388012080076d73f96c801804091c004c0fd1f4001eb94c600002039904000a08001190101588020072cc800a60778a4007e080025708003710207c100c6222eac002652d938005a897efc005a082be7300028082ca0800377374404827c0809445003b2481cc100001391b054800e0d7cc0000a080d7db00327c802408004cd002f1c806208002bd364760811e035a9c00140bddf400240807e470004c4802208601690000308042abc78c002a080730301639880200800b6500d0588058885138001407dbc0003a0800617013ca48018,
  0x8001c905cd008018080052f005430801a0594d4006608005c9191fb080120800815025d8c811201f81800786060480096080083300588c815826b3cc041a57c458002e08023c500063c8030037ca4001208003e5004c68804e08004bd103f14801a0800d0f00470880040ac23000ae52422c0002082c941000770801e08000c101c84c80242a8dac0046489720002c069da8001c08a9369000030802a080426100933c803608011390eb170801e295e6c00020e1b90002a54e8dc0012080286704fb28809a0800593471204820c080174101afd485502aa08c00b008010790021048028080012517ab04801e080043f404880801208160c900041480500815e210000bc8070080770300c804801408001af3c889c801e0805ba3002108805e080011b00c9fc800616eff000500800107066d908006080013d015d24801e082a1850000c880540801a2f006760802e080094d154c4480320801433015860800a,
  0x585f54009c059e8c02ba0e735801ea0800185023b8c8008080113946666c80707ba65c0020080d5230080b480540800133080013d0139f50078836b64001685e7b0009656ff7c0026080c655007ef8802a16a314001e057f58003c08a6771000050803a0a1888100000c800c0800665293cf48066080013d030888815c6b6e80007aa21f540084cb57ec010e03afd801180806647009a68812c08001bb03c1208128080eb63000410842661f29400de083f04f000188800626026400523003d80038080166d0030888016080010108002590cb73d000c0a08bdd00000c802a080300d00189080548b7e6800181715b80024bed730006e08002d700b3e480b8031a6400c80805f09001a44803a0803c89011b208036080835700087c804e0801ff313ae3880380801d53000e1880160804f1900c15c80080801e6d0575b4800a0800c5f001a28805608ba73300004c80aec930d002c8,
  0x1ef06c00120bbbc0006208024d70daa44806a080013d0fdc38804408004c1303160801608321190000e4803008000e30283a4800c01c74c000e0846f43000220807008005a700ac8080722b5e7c0078080950900d17c8044074444011808001fd17b26c818e5916b8004063bd7800147acb70000408006df705d68802a085fbf10001a4801801ea2c00a80814033001df480260800a63b984f880900832d130003388004080006504eea0828408000e301ee9882b208003a900485c810608015d700646880420b2aac006208000bf08002c50363e1000a08061c900042c8018a4c0ac001a0801b6b0013e8801e080033ba30e5c80040800de5340e8480306d068c00800800d6900124481aa080035903e9b080d80800c89255800801602dad400060805563008b0880060229740080437e04001c0579cc002a08010f302d6f0806608007b502430c8012080091d005940801a0de07c0082b575c801c2,
  0x8130eb003cfc800608004fd77ff40800e1b439400160b51b8002608489b500040c801208005ad00a898802a01e0c400060804c1500ee888004845e2000560807d63009a0c8072080072706c0b080520803455000cb4800e7e00500234080cef5008708804c08082f10015f080720bbe9c001a0801b7300275880540808777004af0807e0866c9b00004c8022088c58b000030802401f2d80006080050b00f6b480627357d8005208071fb00105c80b002e93c009a30378000ce15ac8400a80805219000acc83e803072c00d401a374000a0803749002d78803c080006b08000c77f1f71000c2563f8002a46c7f40012319b00006209d814002a23a388002e0e1c2400500800d1f005e04804208000e308001f304cad90072080563901000c805a08018b3003ef0840610c4dc00680800eef04d104806a69f4200002c57c7c00483a60b40042045a1804d2,
  0x8016f704d79080149a9828001008008050040c88026080f7bb00037c80fc025c64008a09ef3000a8288980004608001250787bc8002031b70001c0d76b8003c0acbc0003c08001f700b928803c16fe90002a5a7ca40006037e30001a08004eb00824c8018080028101fdcc810e084e839000170807880d980005208000c501acac8110080cf890051d4812a0801fbb05359880e60800a310020bc8246080316d05c59080e80800053037740811cb3d7b8017206c7440068080364f00b7ec8028b633f400ba05fdf000383f9c200010080009510b30080260800a7f6bf75c804605c7a80020080139d0283e8802aaa7aac003c08490a3000454800a08002a5063d3880380667b80088051a08003819e03800c6026914004808001e70157ac80ae080186701bfa0813c0aefd802300801df90f01b88244080030116c74082be0801e2f001164803c,
  0x827178006e076f6400f405badc007801a9c40018080d19900084c802aa7bfe0006264947400420800c8300b43880180bc51805a0080b9030002c8819818fad800900800d2106c6c8801808abc80054080efc500068080700828f790000608024080003b080018d068179002a076974003c08004d501a3f4802608001cf0f9c40808208000fb080015d01cb9d000879238c001608006a102c1008080080012508001370356010022050cac002a2ee738000625ae2c002c0800c950020b480100804be300b694801e080031d08770880540b94000006080095528fb548012080051700e850803e08008a5076a5c8046180000d283ae8804e080c98f004884807a080077322b4d8832892101800608fadf803fc081b72d00039081f408004190118e880040804879000cc08020080099b290e008018038b70001c5ccc5800120a51a4002012fe8c0066080082900e1f880120885ecd0000f4806a,
  0x3ce3402be0800c5f024a80804e080008902eadc8038081a4530001b48004323454001a0803a8703107880060800b1105aa0c8060246ae4004e08013490496f0800a01e8dc001a02247800300804b3b03d738806c0f46f0000c0200980070080dee30001c880545ffbb0019e08002a10070ec8006d922e8009c0ede700024080095f006c4883b40814ca70001808002071ffc00366b5750001801cba0002a01b7c400309e4be4000c0d9a6c002a08003b9820ac080301c3ea0001607a67c00120800185039d5080260916ed300002c805a350c900024559118010c080041b01c71080ec080187d000c9884c8080682d001d78802ebf270400062cbda000240868f03000168803c0800be94edfe0801e03564c000e080047f005c78801e080fe75005dbc800a0803307008e988014080045d0093b080880800025080010f645b4100080395b0004c,
  0x6b88e0002a853bdc001008002e7004d1c808002bea4004608728ed00006080660b6cc4016a06470003a8080bacb0002f080048204b8006c0812157002850800e2123ec00580802f4b01d9dc814c5597e402b808003a96eed44803608199bb0000d08024080220f038608803408099e50002a0809e1c4cec00940806f9d010614806608000e90143708002373b440034086cc4001208000a3080010712ff61000608176890000e4803c08000471321ec800e08006d9379a80807009ea600036080204701a04c80360801ba70012a8801213455c003c08059b3001fa4800c04881c004e08134050028c8805c088549b00004080100800edb0115e0800c096ca800180801d9f01351880425b74e4003008029a7008484800e0bf7680016080563f000d448120056e2c0032080010f0abf088012080568d01d8e4815403062401bc7fbce4001208059e9002fa0819a08047dd049e4c82f8,
  0x3cb19000060cf4a400d2043080003c1be0b800d40848e002f80808a5f000ab080b00802351001d50830c0849bb900024881c20801c4f00a3948006080024107a5b88010080010f714288800e0800e2134972c805e08d36bb000030805c0359080004da1870000e2fba2c009a1fb720001e77e3ec0008080012508e544801cd842b400060368700008082827d000340802a027ae40112026a7800360800067080014b0ae1a5002601b530009a27aadc01267e9f300354080754d000528800e080049304fad4800435a7a4000c01b33c001408004a9006a0480160806227000648818c080d29d0054c08140080008920f84080480dc2d0003a083aeef00009c823a082f9330001f8801808001010fe0b88008080ed8b00624880184912d8005408000d302f390803c0d2568006008255e30005a8804e3a7864001608000df05b830800603e5440002,
  0x80594d00a8e8802859b758005a12800400480b946c01b8130a5400a24e026000fa080040f2e6ca480b00a9e3401a2196a2801320800dfd0092ac801408006f702e38480240800a1fb770b4802808004cf0571d480aec1c458001a081c79f000104800c029d7c000a0a102800080807af900890880402ca0780038080f2ff000de8801279b4fc005e49b828001a0801d9f00154c80160c94c800c0021eb800b4080041900d8c0808488ef18008c08000e5080026501e261015a0800aa900954c816a080067901bde88136080570b000ad482181231040372080095502e5b880ca08001cd0146ac8008080169f0cb14c80340801a7d00429c807a1a445800300800d870d65288010080136702ed2880060c2afc000608024dd000f008020408a40004e080006bb6d334809608004bd080052900b069003c080003b0800049067e81002a0806b5900c5a480ca0806c35000b5880320800089080009d1dd2b50082,
  0x8b618024404908001e6893afc035c0800b2d00578c82d408b5e4d000054800c0cd674001223bd280020023278000a1c83e400380bf84c000a08001af080039700c6c100320196f4000a5c5698000802ebc80024081a62f0022d080300801e0b0008f0806c08002a5006928805e08012c100adf4801a0800fd9010798800a05562c000e0d6148004008007730119e8800e08001852981d4800a0805aa30033d880b6089b27f00001c8018a56124002a44da1800300800acf01d24880c00800257047e788078,
]

theorem S0 : RSFrame.seg 52065296000000 52065296997512 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110451044500411154511500411414004141441001451014410504510011010501004414400150500504010455114040440411411100410400501041154411445015010555511451415455404551055050455054451410400414540510545014454055551410001411454441505510050450511545411455041411555114045440450050151455154511401454411540511444414410505401140545411011411540414450454511551411410544414455055550015554545551550451511445514555050415454500415545511555511515510554541010051154505401514445511550454555151415444545400555514411441554451514515505051415155554551111455545151555555451555455551555555455155555555455555555555555555555555555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065295991808 0x0 D0 7625 = true := by decide +kernel

theorem F : RSFrame.finOK 52065296000000 52065297000000 52065296997512 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110451044500411154511500411414004141441001451014410504510011010501004414400150500504010455114040440411411100410400501041154411445015010555511451415455404551055050455054451410400414540510545014454055551410001411454441505510050450511545411455041411555114045440450050151455154511401454411540511444414410505401140545411011411540414450454511551411410544414455055550015554545551550451511445514555050415454500415545511555511515510554541010051154505401514445511550454555151415444545400555514411441554451514515505051415155554551111455545151555555451555455551555555455155555555455555555555555555555555555555515555555555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065296 * 1000000 ≤ n → n < 52065297 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065296000000 52065295991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065296 <= b) (hhi : b < 52065297) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065296 52065297 RSData.cov b hb hlo hhi
