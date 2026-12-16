-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_48_b52065224
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:40:34.063047+00:00
-- url     : https://prove2.me/submissions/feb2fa1f-1c35-4418-8846-a925408ee63c

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065224. Every even n in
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
  0x80112d0264cc8042080215b00b1a8802a08037030032ac807e31c4b8003e09f7f400d00f2244003c08a5dc00060804e8b00e05880260d44ec003c01b41c000c08d484f000044809c0800abd00c65c800a080089f0025808026194e5400485a1f0403d808071d100099484e00ba3dc0012080094f0167b0804009159000420800101080013d19a0dd003c49a3f4006c080e50700039c80360801a2d00b0d08014080d96f001468800c0804f3f00a990802e02871c000e2bd1880022080051500a044805407df94000608001df012ba0805c0818ad9000208803a0800ae700f0848042077df00026403b7c0030082faa90000dc808a080024100abb08034427818001870c2a8003c0800a3d5d64e080e64adcac001008000f1085d0480360a7bf8005408008ef02082080020800071080010743ef2d0034080188501b44480420805413008fd0802acc6ec400500ba4b41622,
  0x89393d00005080780802b3f07f3a080f018000070800097318f810028080483d005af0805a77f484004e0800dcd04086080380802051012790803645a03c0142080144d018d808234080006140e25880180805d47007098800e080035b02b48c804808011ab023a74802808030950852cc802c08015370077bc8040074bd4002017bfcc001c080143307686c80320806f170006f880b40800727003dd080600801837191290802a08008db00eefc801205eb980054297cd0009c0547780036d9c42401a20800e090ae948806e081adef00008c800a086c077000078802ab6265c001e4dfdd8001a02342c007803bc8c005e0800c2f050c288002d9e37c001c08004271885d480262c4b6000a808040f700a7f080040811821000288876a16f9cc000423f394005a0d0038000e1c0c34000c4373bc00520271200062529f54001c0800f4313818c80181866fc000c,
  0xdfa5800020800277042a7c805402893c00040801237028824803208004c10da6f0808e7e930c005c080011b010d2c805a0804451007c18806c080366b001270808208001192e1e2c80080803445001c1c802a0ff758005e0804513017cac802c0808341005da4802a4fed4000300800dd3586ea08022a0cadc008408039cd0005ac801808001df01b96c8002080015d04bbe0806634213400d808007d33b9a7c8018bcfbb4004e081bcb3000e388036080156700382480f00801fd3009eb48022023da8005a210024004a08006c52ae3c0851a04dc340018080d891000234800804388c0078080238304991c806448ddac000eae482800060d8f7c006408006a11b96e480e487f39c00a20e2f68000e02a5d4003c0800139714a04801c0ba8ac00780234e400f203a258001802c708009029e58803be03753c0008062fa40066,
  0x98bd0000c080452b007e6880540810691003a90802407dcf800d00820a4d000138802c080e02d000a70802846ee40008c08001e704f618802e0800059080008b2e0d35000cc57a74000e02a80800123aac4400480800b1505474c8024084483300017c801c184a64002c081599700182c802e08013d9000c9080180801085001f80805a0800d3d002154802008052c300145c8042cd8ae8000a08000e30887348012080058f05a09080682e0f00004e75baac008a04ded0048433181800e6025d4400880391d40036080146f009f00803008028bb000c60800805663000120801051005f6c801808012470021c4802a080cb29001138809a1cfcbc019e08000a701933880089aa67800120809d97000a0c81367471c800ce08001751f0c7c803a080127100592880a87668a8006803ba08001c09105390000308038d88000006a0271d400ae58c7700564,
  0x8002a1080042d005c31000408014b101462880b4080031380ea4080a80801843001a1080560803db50020b480b40800c89580e6481c604f8900042091f44002008011833a17f4828e02bff002040801b5501af1882b2030b740040beaf0400120800a970017a080060424a40024335514003c080402b000e64803808000d3137aa4802208018d705ca60809608004190217a4801a1aea00000a0800ac1018eac803e0803161000a3080522ae304001e0786f000381095a000940800293549a38808491eab0003c0801e8902ee78801e091145700003c800e0803d03001ba0804e08fb5c10000348016080040f8a4ea88050663f88006c080045d08f260801208003d142c3a4803a673a28003608057a900068480e6080061f112bb080344e6be8002c048d1001681e0e80001e0824f8500009480e20d3f8000d8080115905cc1085e808011d1044d008006080010f07299c8020081da4d0007948012,
  0x800d8500248c803601cb700022418a94004e3c429000502c213000a8080727f00790080cc08b3aeb00003882280805f3b00029881fc080205f14676080141b6388001c08005cb09a74080440804b13000f88800a0802fdd024774804208c59e7000060803609935a900000c806001f9d4001a0803095003d408064080914500e53880360804e19000ccc801817472c00208c954c004608001b708002230775b1001e08011630ab93c802ac2a48000aa08009f7001ea4801e0800493078310804e080ca550055dc808404844c004e0800bc30073f081a80801b3703a62080080800329006250811e25c89c01be06c12802863fd464028408004434ac04480222adec00006071ed4000857a13c0012580000278d3ccc0220f4f140030080051b00333c800808034ff0009748004325ac400184b60e4004a870f80000a5c0bbc0066088320000608006f10868bc8032,
  0x80a9930001888042223d3c0054121384003c061e5c00d80817ed900010482bc08000b3075c9c839608000fb05676081fa0858f5b0002d4806008b02400b4030b9c0084c8308c0070080296500f2f4802c0b3ef4002e08008050042d880081deb68000a0800329004f148002080037700c8808024027358000410a850009c033888000803a58800182fe768000a0810049000c84806e0801ecb147f98800a059f34018c03d8b4015606b2b001e8080cfcd00022081e442fac803fcbdebe000020800f0b00353c802208004250059588002080a9fd00a65480120800a5702ef10804c839ad80038593dc8000a08008ad08d234800e080139f009c88801e0807b2b00e7c480360d8cb0001001e990001a0808f9f00472c80040f30cc000ed03b280162080006111ddc4802e08da38038022455800128dfa84000c,
  0x8008ad012f3083440937d800cc080503500053082ee03fa3c00a8879f4400120800d69384c80802801c4d0001e0800049228d8c802c1d199400d8080562300053c806c080b99900027480160c72180044329aa00046080067f0136ec8006080008b028248807208004431337dc803e89be5800640801afb02b7a0802a080044f25eaec8030080138100c7ec804e080683f0072308042d1682c004e08000d308001513f4d110024336e280036b58abc009208004cf008168805e0812acd0008c4802408004e100a0a4800e08004691188c8807e0b7dfc007c1a2f740660080010702436c825208008bd003360810802b53000200800dbd0407b0802408002d7035408800c0d06d000244200f800160800049038e8c800c08060f50052a48008080556f02d2bc80180801499006b2c80129b0e40001c0808ce30004388026029c74000401e6e4004e080010f10d44880726552b4006e,
  0x81d413000e78801e580654002e08a08c7000030801e080044900690c8014028544005e2b3dd000544e2a18000c02079000060800239066f6c802002c4dc00ee080001d557aa8803e08f75c002e09b25000026bbcdc00460800067243600807208003b95a9b7c80120c0ca8001e0a87ec001a0801843003338804c080033d1ece1080080805b0f00a52080880823afd000e70804a0800265011254804e080a8e5008b6080460802b8d001fa4801208012b33daf1080560fc53c003a080286100edf0805c083d24100042881d44526f002040938a8032e041ff40006080a3e5000300800c08001bb01b558805acfa224011a048600015075e520000c0800a750017e8800812cb08002a1339f40058080146f099aa4806e083998002208d0fc0002080416b007d3080b408002e7007b6880240bdce0004608047dd000e4c80022b62d00070,
  0x3be3d0007e01f1cc000c9f2504001c11580c001e086496700004880202893a8000a080011b080028d0159b5000e0808bbb00240880540801931001eb080a61f60a400720803599035640802a08004e1095d6c802a0800ddb0c21d8801e0800239019dc4803085b3e400f208069170016b8816e080d1d5001ffc8324080035b0056748016080010d7ec888841a0ce97c006208002bd0e77308010080404504359080aeb67654000c083d4cf00006c802608c14e7000070801008039a700c570801e1558bc00320a3a03d000010802821b760002a080003b09aa4c800e080014b02039080180801c3d0252408018042fd000160808891003e648014058b7c002e08002d70800581010c21003c08008510831a880840ba1e0008a08039a100120c801e0ea15000d208037f300ce0480c2c5d688001817811800040803ee1000e708096080015d00f60c823008001672e366c809c06fc1406420800fa30075f88030,
  0x800acf001680803e0801163002fd48006753fe8006008a2197000038803c0340c00040400000362f7c0801a08007571b644c806408022e50017c4811c31f06401ce0ada70000a05a7bc017c08001379af6dc828e5be90800042b74c00036122ebc003c0879781000024807e0804fff00efa080020802e7900062c805208001af00cb2880600802327006078800e0813643000134807008004bd022644801a08017bf00840880940800d0100462080200800b230290e0802261548c003225bc08003a15ffb4005a0800a210d1bb08056080501b0023848042352ea000820801cf9008e2c822a0800ac1001f4882d616b55402860801df905271080023688240010083c1b100006c80240800949002b2c80360806241000b888068030308000a4bd554000c080a7b90029c48018116ab4005a080006b03cf48805a08022390639e481400800d0f01c67c8024146d34006a035e08005c,
  0x803a670005888002a18424000610000c10bfc48807208041f300127c8010163adc000e536a680018081ad23001c78806008004ff2ab078805a74e2140738157f4c00482613dc003033d65400ba0802e190014208022080148d00591c80426915d800180cf3d8001a0f9f94001607d118001808001e700c978805a08115d900243c801202790000060800a390ed294802a08003f10a15e080026148ac00a0080364d00366c8074498efc001e60582800160800e5d011a6c80260800047080010d1ac241011208520a900024c807e0803c5b004c20846e476e14008a080011508001370fc03100020c8dc4002e027690000e1b950c0016138348001e0800e5916d4e48114080169315228c802a0802f81005c1080f80f7b20004e080142f12d2148048081f867000104804e17168800180e7d48001208027ef000ba48130080c59f008fdc811c0c9a4c0016,
  0x80b7f5000d44803208001d300d58080fa080417700041481160800edb002ba080780803bb900059080de0255dc02e054be74024e01f928036608483c003a08046df01b8e880547e7170000c095bf80026059e94001c0863e5900003c802008024dd0009bc800c08009d908bbc4804608300a30001b0801e028f44001e4e2e68000808000e307c1d8803a0800c9d0123cc806ecdaed800660cc6a40042030a58003403dfe001580800eb71877b0807c08000b508003fb0260b901be043a8c016c082060f000abc834260c72001aa024624002a0800c6d03973880080806c77004a68804608040db01527c800c096a8c00620801ebb00af40801e08181030004f4800c0800ce30e26e4803608038210157008030080098503f5608024401b480018080038b0e7f08807e080bb3d0023448004084aa5f00005480380821fa10000c48022065190003c0800581012438806c0804ab10005a0800c,
  0x808a190143c4800208009051d34e0800aa1f3c40008080d87300065c805e080268f000a80808c08000df08006d9014859046c50c550010e028254002c0caf56d00000480340800593010b6c804838a8040062728120000402ffb80012080b5e7008ff4801445cefc000a081c1db000b888024048ab0008c7344f80150080163d0aad3880460804d51005c04807e1fb3f000200a58c6d00001080463089340152080002908cf0080128ab05c000a08e23ed000018803670c0a4002041618c014e0800f6b00138083fe0802597012d04804618dff8000208003a90800779005bfd0280020fc40032083a3510003b0808e0814afb0001bc8108081d7010008648014050e1c00167ba4d0000801d20000061b8a5c000a0800035080003b15eee1000608007f7bcba4c803e080036d080050900a29900160826bc00740806f53001a54802208000c5080013d1a3401004a0803d6f0006c480a60802f7d004f20801e,
  0x8006531beb148068089a51300005c805a01a22800a204f7fc0028081196b0009cc803003c1740038881554015a02eda002cc3ea5a8003413a3a000260802f8100904c802a0800397029f00805263e94c006062cba4000e18778000ba08e385100001482ec084f38b00006c815e080010708004bd02538900060803401004f64803a0800097116a18803204f5bc008208000490983108092080121f007334803408000b50546b4803c080075100dc8c804e0802eeb015390807a1e7a4400340a6427b00000c803c0ec99400420e6c28012c06bdc0034a0827cad0000dc80de085bc310001108052082db8900005480560800829192ee080340804ffd00a308803e8203f4001e080c4d3008c80806003e6c0021caaf258009008102bf000218803ca36e50008808098f50001e080720800b9300ce4c801408014a1002a14802e080044513ee58800273fe44005808003a105652c8030,
  0x9c99000901221f0000c0800eb10e45e881160800eed028d14802a04634803901ec838003a08003590c0c9c805008006f1027344800c0805eb70004dc803a02fc88003607b9b4003608001c1009180802a091bcc0066080036d0157e08030270600018003150000740813df90015b8827608129070005b480e408040a90003ec802208014e30016e0801a2951a4001e201a900048080011b021160807c11d1f800d8a7c088012208032f900eccc81fe080150b075b988012083173500025c8022478d70000c55294800620e9ac400420805135006610800a080396b001bfc801808001858ef67480740802f57037c348028080060d1a802c80240804adb000774800604632000c62a09fc0018081374d0037a480600800139136824802a050cd000661cc4f4005c08fa64022608010af007b0080420803c8500d14c801e080003d0675c08098080079d02cb90806a,
  0x3cece800680803481002ea8801e0801b310009f4803408003fd0066fc8012080014b6d980080480802903014f7080240800ac1aef2b880140830c3d000500805e3c7aac03da01c9d0001805e3a00018080016f08001851c08d100040800377006af880200e4418009603fa9c032e774ea0014ab8899c00fc05c184003c1f101c000e08024790a2a408012098f2c001c080033b080048100f99d005434d8a400180803a4b023bec805023e7d400228ca588003808004ff048fb88054035810009c8e3558004c080012515864080a40fd6e8002a0803a670123048052080031331da00823a081ce8b000984803c08002e30769748060083876500027c821e0992c80156080a9bb0018f4811a0a7cc80006080062f00661c80160a1100000c0f4c9800240804e17000960801e08000e30104dc801408001514e884c81a208006d900586880e6080038f00741480060812c710009208028,
  0x80007108000b33696cd001e080199702bce0801e4b72e4009c66db3c003808000d30195148180080486b000ca4802e40a6a00018095560b000030801e4a1edc006e4d30f8005e080041903a8e480ae08004e1859d40800c0803d6f00079880120a8a2c00420800a7f0e3280804205577c00ba08000c10897d881acc06b300088080aec50007e080900805f77000900802a080011bd04ea4802aca594800082410a800402df37800e60813d5100099480e25aa1b80036080006b1fb8f4801a4470280016080a7ab0002c480ce0800337388c7080640801ec501cd28802c08005f3002b30843e87bc2c0006082a75d0004e8805a76c16c0030080098900a55c800a080081529df00800608118cf0003e4803e08003fb00629880580806a87001848811c88ba10028002721000c801e70000760802285000c6c802c5e1684008208018c100e6b8804e16a43c003c080048b0345b48006,
  0x7db0ac0016020c880018098869f000018801e326d8400620f8848021c0b3e100066082de406cc0d2acc004c3bb104008a0491a000182527500060090db0001a0c4f84001e080059500298080460800c074d90dc80060800d2d01510880a20fe0ac001408015170016ac80120781b8001c080006705fa608042080008b08001330d74e50068cd655c001674a72000180bb5f0010804c260004808002510359d080121dc8d400140802f0b0aee14802a01a590000c0800727192c988070080109106c3d8809c08002e3149100803c2d46c8002a0a93ec00060801aad001a288002084918100008c80a80800611070e8c808203477000507a281004260804f750019dc8004457efc003846ec2c003c0800a6f03e56c822e0803067000da88034080ab0100be50803e03d364002a0800511c3ca60801c080055705bc688006,
  0x80aced0004d4805a6aba6800500897f8000a0802ac500399c80ae0813e1f000af881ac331850027a56952c00c60399f00024080152b020a48805408064a3005d0080080805245006e50803a0a12ea500000c8078080016f2bfc44800208002930eab78801c08008c304a0d0809808018df0366a0806c0803e650004a880463c156c002008001750485bc804635a75000e4195228000e0810a410000f4801e823030007e025964000a080368b016d40806059be0000120fdcec0038080025f03dc94802808011c50cb5148056209210030c0800f4d4d8bc88442083c2c500009c800608010c104e7c8801808001eb7d6ef8804a0848a810000348034080014b00ea9c805a02b7280086080571f00040c801c080026b16c1348092080026903ff8080220a3c70d00000c8012080092b0334c880620813d2f00013c802a080019909b00080400811a5f001980800608006b928080c802a0800a630337e0809e080133702498c8030,
  0x803029009e88805043e368001e4a06a4001008015cd0470dc80960800eb9002310803e09ba7b100001480161a383800143a054000300801fe703e260810c08a4b6d0000d8800208000a31e00dc8012113420009619bcdc000408010210bb86c80140aec8c0088217fd400ae080013dd25ce8805641f56c000c080730d0001f4800c09006c300002c802a0809bb1005378810208039e5007e1484020ba2e000a2b3b5dc003408001b7080035f011c1d003093da6400a801fbfc000c08004c102ccf4802a080120d06598880560839c8900034c806a0801db7004b48802c071c8000f00800b89032260805e09770400247589dc000618ced0000608001611060bc80c808011d7001414810807d58400a808014bd005e1c80160800e5701b4f8806004f4e8001e08097b700198c800e0801ef712379080c6083b7bb0001dc813e0805b970032c8800a2d954c01ca080009d16ebe0800a,
  0x19086c0008142874006618fd9000040802519005178800e0804207000ea480524fdda8004a08579c000608001b700d208801001e258006c08655000066a95fc003208001338f6f80808808553a50000f0803228fdfc012c08001390889b48274080059500e79c800608007cd028d4080ea08024c500696c80cc3588cc00925851300414125fc8001208007730057bc811225fa40000e031514007208017ff01f640800c081e44f000838801c08022b705a9f0803cc40278004808001bba481288008254ee8003a08004e1420dec8048096af6300000c800205b870001008007db037410805c08003e5005f98802e1da7140042062e38003834118800d20800757031984800c0801445010aec81b408005278e5fcc82645d4bfc01fe0800dfd017ac0836008000e5053b808024097d880014087cced000050807608045ef01df048032081110b0005c08004,
  0xc20fc0004080b501000324800226711000060813f49002954807008018c101f23c800208001af01bd40801c0800a7b001b1880920807d030004e4810e0e5838002498f00000e45a7c1801de08043a500c42c82c60800095029ef08040080f7730006308260080179b013df080a808001eb05faa080902f4dc000360804f8500040c803c080629b002b248096a244300004d6096800480874093000048806c160d40000221dae4002803cf54006c0800e6b003a44801e46e5e8001228242c0054082e60f000084801408119a500010c8004070a64001a0a9799100000880360800305009fd4800a08797bd0000d8801a85dac4005e049de800361fcfa4016e08007cf7fc4d0807e0830f790006e481680800d8b0070a48006079d8800180a477800bc36593000d009afb000f003165001d601a414017208081af0001e080fe36a3f400dc,
  0xd20f4000a0821a670014e8804403505000a008171e500099080a2031674009e7239b000d20a97e400a608009850447608042093e64000e0849ff3000040804608013490281ac80d80802b6d002a9c80600800209286e3c806224c68000a208002d7080035b0137cd01bc020614027006a2ec02640800d690049fc801ca370c4002a0cd230004a0272d4001c08008056156cc804408001a510822c801e080275f0c7100803a0936e8b00000c801e844170000c069168003c0801025263040801808013450102f0801808005d5027ea0803602f87400ce08003adc0bb78804c3abe40007e08012470248c4802070f514003c08012cd002d4481ba080017b03ab18804204167c004a0800c0700ea80805a023d4c01da1e63280442080044500bd3c801e07ace8001e5b353c0006081bb51000210812808003b900a640809a1c5144000625a5800062,
  0x800713296d14801608017b300ee0880141367c000943938e800cc8b098002520800cb9002c1c80140845a630003a4809a0800529023b80803c0d1f580030081285d003c7880081406d8002a08294bf000a6480f4080009505583c801a0801a510020f8800c0809ea10045d0806c0ab748014451a91001aa0cc31c01f803f92c0004080215b1089e48018023034003c080113900d74c801408054550003f48042080b62f003650801608030950007bc802608023dd0816988090b7d898007008001c9020dd8801205d9b40084089a6030000cc808608006cd39dc60818c0f8c9801de08001f30800557009715400808000fb337a5c80c603f3d0001008002c5c28d70802cbe7fd8000408000c704c170804e2b9fbc0030080ce15003204806034e0fc000608383800c608ebcc0002081410d0014c88018178a780006095602900001481c00800d0300bf1c80a208000a70c9b588176,
  0x802627005d38804e0a05bc000a08005651f7c88801222a7cc003e08003470372b880161e0e1c00261000059ac7ad080161649c4000e080144504bdd8803408086410003c080660805c1d01ae2c8044080955700481c80ae08009c71671d08088100000b080010d158881018607d6f400b401b15c0002080037107ef3881a2080001308000ad56ccdd00c80255bc0066298438031208008bf02259480040816c4300168c808006c8a401e0080010d0fc97c802808267790001a48054080005946e444801808043250025a480569de2680040324378005a96a5fc0002080541101c9308034080244300e0b8800208175db000314807c0805b2b00134480740800641073eac801893f824008803b10c000649fdb8001e084b8450001a480303ce61c006008199a500036c827e080043f7cec8080d031ede00050081f2050001408094026058018c10d70001d634019c005a04bb200006,
  0x271a0001e08b4fc003c680524001208006d905dcf8800608007f7036a6c803603fcb0000c08056ad002d2880304519e80006080159b2d552480181769b4008208013c3001f9884321991f4002a0805da90008a080e408009230ad7a8802008023530068c8802e047ff4002608008330021b0802a021df400044cbc54001a081ce0001e66664c00160800c7709d5d88038038f38002a0e45fc004615583800145d4940002a043e94004e02891000480814cd10001c0800c0837b0700032880360805efd01be448162080158f001a78835208010e7002bbc839608001330d84c88014d3b800004e062b34006ac7b390000601b0e4003e0c7e3800300897cd30000c880122474d400600806e45001b5c802408029470010cc801c9d7b2c00565558f8002e080b9ef00173480140468ac007808002779b80fc8036,
  0x8004cf0f46008036752c0c00180800481032bfc81f603d8d8006808012cd04b9f8802e08094630001a4804a196ee80042080026502515c809a080002f08000470e460100aa081bd01001114800a2c4588004e0801c450c27fc80080801cb5190e4c8004080289f00504c800806aa9c0048080178d000a9c802e0800eb905a168810230615c00420802345008ee0814008001a303122080a00801993076fe0843e0da8a4000e08030910011988010177438002626ba8c0046150ff0004a08001f3009cc48060080122b00188c802a080098f03f45880300806697006058800408005cb5d990082f404df880002221d3400120800f5b002db080cc0801ec50256b8807e0806f2f00075480227cb6480102080016724d2cc801e0800fa1002aa8800208034e1026344806a04cb0000500ebe2000240800607003d7880644ffe90008c08198cb000778827a01c8840264080065b0321cc802a2443c80044,
  0x80993d000188800a01d88c004a055ea0000aa7e86c0030080cc59000564800c080094d020ff4805a0874ccb0000608006080808d0003b4802c08021f50009f48064080183b0010ec80b0096b8c0090c5165c017a080092f7e658080b409653b30000288154a4d030001e0806ffd000bf4804849017c003828ae1c000a08000a308002b30254a100180804a030027f0803201ca740094bb16c4000c0800925006a8c805a048b28000c0800419269b80801a1099c400040800529055674804e08006bb0cd4e883662ba45400d85c307c01da0800409093528800208034bb0013dc800408069d30014c4803259e088001008004fd0703388026983324002a080e5210006088150080a1ed00165883708e8ac8003c080004708000f109a651003008002a102f13080020800e5724791c80780880fab0001548054080101f1b2a1c800a08003730197408050080024108c36080a6080799101926c8054080018d080022d02c10d0056,
  0x80002f08000493a6bc1402c080521900e008804608002bd08002cf017575004208035bd004cc88002080052f00d4e4800408024bb068d24805006dd14001c03747c0066035a180060b6faa8003007651800060f0b6400081132f4002e031cb0000208018d70756348040080011508002e70621cd009e17cfb0004c18cdc80006083055100090c80f0364bb4023a0de5e8009e040e140264021044013e02f398006c0817cad000500804e08002cf008bcc804c080a0c9002c7c801a080065ba85908800a6800c40096038388008a03398400921c54a000d8830770018408003ad00bb98802a0800025156684802002246c0028d3ad84006008006ad06d0448084083cddf0003848030023a6c012827959c025e0804c7f01fbd082e28ea96c00100836fc10004448044becf840012080040942c34080b808007ed00da10807e0802db5003e1c8026,
  0x12366c00120824e0b000090802cd99558004c0802c4100552080fe080f4c300043481028a39a0003a2e2cfc00c008040bd00cc9c813e0489f0002c0801a691db8c8828008007550020888002070eec0024080040f00382c80360803ad5015760804008000f127a7a081ee08001d3049894837c082194005608005990064a0802a0fb954006c08000b3017b9c801c08084e30004a4802a0b01a8001408000e311c380805e1200e400720def60000c080035b1d9b3880361ff944000846e004005ad62f08001c08006170b8560805a08010f100927c802a715e78002008044bd0012b8804608021410c8994813e8a1ef000240800779007fc8803817aa18001208000b50255148444139844025e27c1d0019808006070037c0806016d800003a080380500536480e61090c000520820fbd0000848026030ad0001c10fab8001208000436ba1ec805a,
  0x1a7dc01d40802467028564821a08754c10001b0824e081721b0007dc807c0801c550013bc8012081f3690016f8807a4917940088080a0f100612c80ce03dd9800120846bc0076080161b00c918801e0809ebf0001a480ae9e4270005004f910007202fcb40070089dc0f00003c805008005ad1bf1ac800a124ff8004e0a9adc000208e44970000288028080020b00bdd88032080090710ef8c800433384c003608000a3080025101e45100388741800018080106900647080f408007eb02a0788314081b74b0017c080be08001391d586c80180a8530b00000c81f434c88c000408005a700437480020801159073be080fc0800853003fc8801c08104990000f0804a080015d00ce14822008d80fb00005480de08003d700e6a0800206817400120811299000398803055a0080004080a4ef000bd08096208d7c00bc08001e70109dc8028080015b09a1dc803e4b09a00030080031d00f28080360802681000d9c8010,
  0x5cb4c002e08076c30120a8809e080022d0319cc803c01f2a400602ef994001608003d1bce8788026084798d00022c80100801e2b000b4c8026080009d01f9c0800614aea4003608298f7000068805208001cd014afc8012080336b02a900803008006850f1860800208897ef00001c802a0e2028007e3ac1cc000c080040f13aa8c801e454258003c0800185121180801c0803c53002148803e0804ed1000dcc81aa53c99801da51ebac003408000e39271a480320802543001b6882fe08006ad028b548020616274006a0731e801be08001250c896c800a7068d800681dc668002203c75c00c608063eb0042188018080a837009198805608006f102353c8072924bc80088080268f000708807a52112c006a08038cf0004e0802ab541540012026b08003201c8440028080b9f900033c801e08011fb17c08880480800409080061f007009001203dee40002080032b170c00802a,
  0x806fcb007c74824e080326f0077d880708314c8051c080005306c660803008018e500eb80800c0802f81013128808a03fdd4002408004ff00e3c4804408161470004cc800608138230000f880481795a800645fb860003e08043a504166c80301c4e540036040978007e0812e87001d24800a080010d080078d00ead90030080157f02ca48809808007b53dea28801209f56c000a5ebc0000540811bf10003d8803ec12824005821d1f4000c080986f00aa7c805008fb64002204f4d0000e2da8c40042080ede5000a708036080007f13f3b4802808056b103237c80062496d8001a08220df000c74805e0804e0b0006d8800c65ff40000e11921c006a6740d000b6086bfdd00007c801e659fd80052080010103cfcc8324400674002a05c5f8053c0800ad9001e50800c0803ff102150880a0083f56500031880483f73080024080050b076d40802001e8000006,
  0x805c8900029482880345cc002403369c000608001eb0299a080ae0800d5501b444800e642188001e63bd7c0042031c8800120803df3033cbc803cb096240024134e3c00660800083034c88807c08005d5021cc0802c0ab283f00000882320800a8b111a5c805a0800a9711dff0800e0818a4900023c802408016cf07d2e4800a083c60500034880441bbc9000cc0802b99000a58815401a9100128080358d00fec0802208a9b3b00009c8044080a8a9001fcc809608e39dd000028803a0804ded0090b482f408017cb06cb648092aad7280030080341303d708802e0a0e60700000c80620800ce50550188024080569b016100800a08c66400241f3b6c00b40800959001794808a3c72180032081fa1100100c804e084402300020880482896d80030d817d800040807fcd00c450809201bb0c0094081387f0005f48084019adc006209e612700000880184412c800643ad8e000c6,
  0x80013d00cb888158080007108001b10b59b9017208027550bab4c823c0492f40060080101f38ad2480280800c070e211c80140802fdd00049c80280824ffd00030c80ea08004eb005ca0804e03471c00080533a4001208458410000d080601aa5b0004e08008e112cd048012080040f003f70802a0800fa7013d14800c08007db011f24804012ebbc007e0bd648013e167f34008c09b9bc03ee080033700af38813a089480d00004c822e0bdf380028086e5c1000078802c0802fa5005380805a0879e0b00002c80e408020770200a4805835ab4c0032a57210009a08db4c0030080030101e96c800841927c00161fb360003801d210001603431400363d48c800064def2c00300359c400421ca7a8002408003055f1ae0809e1cc8140118023d2401a60803b89033d8880be9c25d4000e088b75f00007080d808219790000a081a808000b31341308006,
  0x80434f00434480140803455025e04800c0a9184002a09b698006408017630169b0800644136c002c0800053080011505057d004c081640f000924805a8a9a80008008003a1010d808028080ffef005790805c08148f30001b884f6083f5db0000b48062049ce803d897f8c800162d875400383aec74001e080bd67000640803402d8b80048248598004a70087c00221ec390001e0a173c003008005ad03a764800c080363b00084c805602e6f0002208001c1008664801e0800107175d708080038bd0001c08007e1008bc880023a136c000a080312103534080020b162c003c031e2c002a3c96d0001008179f50000f0803ed32554005a6022600010080009708000e902730100361d370c000808143c9000334801e08030290182188028080014b13468880201973a8003408002511affd0800e0800923002464802809fa18900000c80540800d87063e94829a,
  0x7ed880022083b48300009c805a080410b003ff0802608001af009a54804c37544400200800f59215e94801c08083b1000264818077b4f4001e0801349001c6881202acee8011a0801c81069d7480200813649000224808808000fb0136148140b8eb7404d80802e3300198c8044067d3c00161d2d1000d408689510001888042081193f00142c80062e6e2800180cabb8001e0a35f4003408013450151bc800202f54000160802f05020bec807408000490cf9a4805a0800e950bd358804e0ee3ac005a08242e90000e880b8083958000c020be0006e080253d006d7c803a1d73f0000c08022630022c8802c0800581832420803c363ce8002e08a3bcd000084804a0804b1f001d18815a082b0e500033c82600802209002324818402045400c80807d750001cc824c097b74000408877c70000cc800c1413b4003015117c00480802063000aec8056531cb80046,
  0x854a50008408056e7010d688018a24e38005e0802e370391ec80b42ce8840006080349d001038803c149910002a0800283215034804e0800071080020b038101000642d67400149cb1bc003a08015050010088048083413b0003a8806c080250100f27080021c772c003601e08000e8095970002a08000df01b23480f00800fa1020ebc80da1e5e88000a08004b10080348026080b1e5000368802e080ad5d00cc0c800808006d900eb1c801008004ff0fe4cc801410834c0054092c8f300003480160838e6d00006082700c3c00005c02bd18008208c742900003c812e0802c410061e881a4081a4fd000160826a118c940012041158000c08038d5000b9080cc080025102f798801c100002b08000530572410026080c5fb00125c800ca6513400b208000ad0f1c988020083b1c7000068804c5f0a6000865084a400640800a670105b480202b0cc4001ca14e9400060800da30077b88020,
  0x83724f000300813a08032f900065c804203aac8001618fc54001217b878004238f72400b008016451ef17c81240800a8b001b848254119a8c00f4081dd130001bc80980801d950cf5cc800608001610a8ac0804e08006c510eb14804820c72c001608f4d2d000018802a01c974001808077cf000d8c80c01fb15c0048052614006e04f7480066080524500061c80820801da7080b9880ce08000e9b02da480523e353800380210b800723c6484023828c314002608004a90b747881a4080025100899080a202a47c026a080bc23000158802402fcf0003a08002650218c4800201e95800040306f00060083c8f300039080c808018fd008fe0805808000d303ff9080420adc7c003c08055a90057cc80420802c81003a50803008062ff014010806608000c108001f704df650012080043f0800679007e61006c08000c708000fb03b9e900f8080463d00fba880647a23b002ae08017d500509c8012,
  0x81d1070002f4800e0805a3b0002d880b8c5e8180066080074f0aec6c801a0915c8001818a95800587798f800240800c8302f9708006080d757007aac80060800463010158801208517d30000fc809cd9aafc0036286a70002c080bcf30042c8809408002510c5df08174080422300f2b8813e20d4ec00182a32f4000e359e000090a3ec20020807911002d67d0ed4000e088e7cf000038808208526e700033c805c080125f02cb848006088ac1d000140802a0e6a1c0006a62aa0004601bccc0038080258d027b54804c9e5e6c010818000073c9dd48068080c3e9009c7480527e3b280014080021d10e46080540812ddf000c988082081104100044480740800527106b34817a08058d30099288036080543b000c04802848bf64001a0807aa5013318803c080069d007a9080be0800347013f2c80020803445076b108058c6498000ce0fd3840180604e340172,
  0x8015650015dc8046080073710a718802401c7d000240811f6f00181880e6038ecc02ee08013df00148084b008020e7042e20801c080004f0800083196819408a0c0594002008039a7001cf4800a08001e701db80802408f9b8009025d50800080802ecd03ea58800a089184002a0253e000120803ba7000744801814aef4000e080032bc5e0d080044c936800f6044de4001e0e9a00000202fb8400280800c25331224801e08020290022b080440c9b38000c099a70004601cfd4003015b7840086a995880006021974001608000c1462c6080540676980024080592102c1f0806e05e5c4004816ac84004e08000610800089122de9003c07661000ae31703c033019f744000468ca9c02e42533cc006c0805107000664820a080876b0030688024080fa6d001090805803a140002a0800067080006b50dbc5003009927070000248024,
  0x800a3d01ed70802808005cf0113a080f008000131b6480800e042cdc00b23eaf00003c01f398002a141e4c000e0b6098005208002e7027aec808c080052f024acc801208022bd002498801808000ef080013d0260c900100800419006a08802012f9f8005a08032cb03abc4801e08013571b20388064080298701fd10802a097e9c00b006c394009a080b893004a588030080101f18e1d8800c08c85007920862d6500003c805c048a54001008013d5002c7c8018080120d0dc2848020080946d0002d4808a28f3d0002808051470204c08012082bf010003fc8002080005907e0f8802408004fd0a11708006b10adc0022055800007427fd48005408004cf00e4d0802a08018371d770c802a08861c1000038800c080a64b005830803c2f9d0800883c6d38000e01eddc0006080159101cc0080481b1f3000129e4fbc000a080018d26806880269c4de4005208001857c5df88002,
  0x2bc6400760800137055b30803e2a8bf4002809dbfc00326e6540004e3c5e6c003408000df06606c802a080044f0388f8803cc9609000060812ec50008f4802c1b3c1400a206ed5800040800b1bc21fc0806808018df0012b080520801faf00cb1c813408052090353b481b4082190500015c810a08001150343a882ca080019963d054800a08003372121c080840f0078005a23231401040800a6f6f2b9c8232080fed70014b88060088ef1f00004880144418b00018190e80000c0800119018e08800a03a0ec002c08efc4005205791800660801d4106495c803805fa4c006408004cd253a04805a0a35600020080008b08001f31e42e1004e0805003003664805404d6cc00580801025452e8c800e82e73007380540e0002e0800097115464804208028d50b6700800e1c2afc000a0800ae500ae3080900802a6508cd90803c0802e3f0054188038082cd55000368800c,
  0x11e7fc00dc08007570044ac809e021d88001682ef24006819c66c005808001af01310480c8080096b17c20c801c0800a4904d814800802af14009a36e130001e08006f1004f4480200800c9d07ddf48058130b9c007e10fcf8014c0803259039cb0808e0803a4b017a9c82ae0807877000b4880fc73ce4001fc02ffb8002081e368000408002b3006d808006b70a5c000c0803275072b3480020ed8f8002413ff1000660801609003154809c081259f00020c8028080314308becc8048080763f01926c80a41af174001e15b408002e493d4c001e08007cd0dc7d080ea185214003c0817b8700147c8062199300018c025d0800f6409b1c014e080051108007db0049e1019408003a90b1e9883e80806e7b0018a8810e071f040020082396b0005cc802e0307500018105d8000360806d2b0045548038022f34002208117d10022e08002,
  0x2688600026210fdc0082024510019a08012b3003ddc80640802e57005e8c825408004eb026254843608006c5164d008030080018543152080020805293001634806c08001372358d4804e1cca3800220285240014080166d002c44808e0f1e6000e60276ac001208002ab005470804c024a98002a0800043356d6c801436185c0004080085904529480260a58a7900000880a8d8e618005a08006471686f48016019d580006080089b02ab048006080009705700080380b6530005e1ded94003006582c003e15ae08001c7257c000a20ebbe400a81bae9c0074039d0c000a080076d00de9081e0080bd0d002f7080aa5132fc0034080063d02a594868608433db0001b880180800125080023b03a1090010c25b78002c0854581000100800a1d9964003608000430800061037381001e0802fdb00078c80500804a81034edc802a17d1d000160800581026ea48044,
  0x63c400030082d55d0003e082140836a0900007880020aa164006408002e765b8cc801408002b308005bf007cb5002a081d7a1000f70803008128dd0020f0808808016f704e180801e08019b51ea4ac80b4860eec00180816b1f00147c8024080263500a7f480960800ed5072cd88074046d30002215b4e4002a080004f08002f90750a90072080b8270060e4801a060fe0000a04e00c007808001e70794dc80b608003ad080048100a4f100a608034810426b4809c4b75b402de080021d0099d0802a074c5c00360804c79000970806408359d70004f880320810f3f001c1c805e08009d9002fb8824617190c02a833c494002a08012cd41bfd8800c0803cdd035300801e080215b00a26480fa08044f9001830801e02b8fc0036038808001408000f1053000800a052944001a16d468004208000e9187f7c800403cf0c000e09d1d7b000010805e080083f00a94480d2080429100c750801208009ad0f1b6c8080232c540016,
  0x80224f000d28803c08001bb19d3f0803003df10000c12c428000608028bd01340c801208017a5001f48803c09cab3900001080160800c770df584802008197cf00028c8012080023308e3a08078080024b00d430800c087fb29000058801208000ef41d4e4801c02b02c000e080315d02fae080ba0ffb4400901df3d400ca090d933000018809c029400003616a3c4006e0800199ae6b78803608014cb00208c8048080050300cf4480480c116c00ee080089b01617080020801b230020a480101109dc025475292400ae063568020201b534008c1bee5400660806283001640801c1c74a8002408000719a7c40808c080010f08a51881360ee794000c56f25c00c005741400021870a0002e66c63c006604e528004408002950055f0809608004c1066b5c81b023a32c00520beec000180804f6301731080660839fc500056480bc0803871000e6c8246,
  0x8009e30a9efc811c02fec4003008605c00480353ec0028083634700008481040821c8500050c8006087d70001e080100300ad5c802a0200c000f0080010f08002bd0684e1001208e6edf00001480585419a400ae0848e57000210802a0800af1005de48042165918000208001a3080023b04567d001c070e54020a02428801be0814ae9000b5c800485074c00600833a730005f4835608001df008cf8815a02205c003e5fea3800363e9b34003a091698000c081cbc70008d080080804e3d02e120800c080958f004108800a7b999c00360202f800024949cc0036080040728fad880280819e2f00010880320801669000fbc80b80886cb10000cc802c08011fb0f93ec80ba11ade8001e45a0b4000c0801d23011594802871163c0054081a6b900095481c20847599000408831208001333992348168080bb43000924835ab3a9300036080267b0039fc801e083e6ab0001088020,
  0x5c7abc01461980f800a6080019108004450304bd000c080013700ca8c80a801c5840014080042d08004bd004a2500300800dbd0015dc805e0803e77026d0082d87c5b50002a5ea8b40096080018d07d830804208017cb00dde48010219bc4000645d9e0003e66634c010e063cf8000c0800025080006b0697710004080493d001278800608736c007408037610062fc809a1c524003da0809c01008764802208062d70002e880300faf68000c08012d1017e5081861e0e340018080684b0016d48002080017b266fb0843008014d5093510803064b630001e080003d2468648020080727100137c8084023be400186bc1040024080bb9d00052480040800b11179cac800208000c508003290249c9006c0800f590b1130807008013270c5850802c0805fd500645880a60800c9501c0d4800e08016af0984508072087e6590000bc804808001bb20ba84806610f870000a0800b890a63d4809e08009f517264080a232ac8c00d0,
  0xa349c01a40e9aa4046e1098b001f236428c0096081ed13000500800408107ab00013880240801237004830803c08058d5000e88802c492220003c7aefe80004080022d010920804a034c6c00461b7a40000c08017e10020b8804402c3e0003abeb66c007808005a73c41dc806c021b9400ba01ef30002408001b7071e0880440800cb900512080100f930000300aed20003c0801565027be88026080040f8f5d2c800a08089b300b1a883e008260330002388094c79f2000666f1344001206d0b0004e08001150374f480720800551032e50801206d254000808009d9003154805e080457d00048080c6bd5e5c001208000a30650108074340b08003c17e4f000060807c670029a480120908d63000040802e38dd8c0090080094f0450cc80360805c80056080052700667c802205dca80074112a80038a087c4d100003480f4,
  0xba4a7900000482b602dd8004800800053047280808ccf04a800240800ddb004ba080340801e1701bb58800808002830546c88064080078d10f4a0800e08005d101fdbc80a608001d3b98188805408027c103eeb080800808eaf002230803a0800e09001d4c80d41d050c009436e73c00140c0a94001c0800a3d3927248036080320900fcc0800802daf00030080229f06bab0807008001af4870b081940800aa901310882883d65c802ec080024b0800463016621005a240e640078409944000e0586a00040080142f0509a080d8082341900027080380d7f0000ac0808c39005b0880663830f400540804adb00071480d8080067f018d74801408027e300bf8c8036469750004808016e5001d60801e0eb6f4000a200000548c3308036080059320b614806208119330000e080881eec1000c8080007f08000c706e241000c0805945015ba880120824e71000094801606d128006698f0dc004208003370dc12880aa,
  0x802c2300988080ee08f39400c80800b5db5670c835203d6b001b2081a95700205480b44ed78c011a0802e07025cd0811e0808f3f0007448048bd3eac002002249c00225aafe000325402d4000a03e77800020847a2500017c800c08003df0fc32c801008005814a394c801a300358001c08004cfcbaf0081529a58e400788067a400700806df70009b480201161440064080066502694c803c019944004e0b94f000122baafc002608018071cd200802e0800a310554f4810204faa007b8058870004c08016c3132ca880300800e4b004c98800639bd84000c0835b990001a4800e4db32800220a8e040032061f9000180800f9500b3208016080015d08005c90104ad005039539c001e025ec800120804255000a34804c0355bc00ec1dcfd400120800821017920801e0801855143e34801c29c994003c03fa5c0044,
  0x8006d36a8308803a08017d501446c80600800551848f4c801a10fd60007c12c858002c0800407082a3080342d967800a808013ed1a9598800c01ab8000c80801b23010450800c080005312822880581503d8000e0800e8704e4dc801e080a97f00ad9082524898bc00c00800cb50ac09481d8080144532f994800c080a76500039c801a081a4590018b080580801a3500090080384788b0001008002f90483f0800c08018d908f2688012080040f77e05c80868fa80802bca334d000f80412400226080016f02210480500805189020efc8046049b78006605295c003859153c00280389dc000808b7d4004608023dd10e120803208025930244e480543e932c00340ef61c00bc0bac1cf000004803a08001eb0551408026376f4c007e080044f15cdd8808802c53800c808001b7080050b00bd3900340805617007830802a0c9c54007205590800240804ded017eb08038,
  0x9ab10001e0801541185c9c803c1249b4008e9a7400000e080b6ef00038c801008042890004ec801e155bf80036080095500843c80541e8844000609a05b7000018800e08d07d1000034806a0effb8000e0803bd10211b480040800125030c24801e0817035000d38800c12db000072080078b047bec80327afd58001e08251270000ac80040802089000b94803e0248f80036cd700c0048035e94002808029ed001644801808050ed01dbd480183c7824001e5d53d000064758cc006c0e6634000645daa0008408001f7080025700c55900180d4028002c0815d310001d0837ec18044017208034a5052f5080080801d750038e0801c080387d00b8688054080090505844080380800bfb069d90802a080052900698c8234081b4690000948196080023b00dea8804403a9a000e80808a0b0004b080500805435004d30801c7785d8000608014d5054fe4805a08018550084188038,
  0x93ca57000030807802d2400042609bc4005a080017f0aadd88042080143b0301d4803c097359900000c80b42a0ffc00060823f1d000708800201d21c0010080006708001c109435d000202afd00124089f0c50000a880060801ff300a554800c3dd7cc0050080c757001784802261f6e000380800bdd103ab080460813e6500030c801464783c019e082b3c30004c083fa080119b3a4cdc833e08017cb001330800c0801169000d1880103ad928000c87588000240a8ca8002c0801ab105a2e080100b4fc0009c1e1548001e10e0e400bc0b8cc4005a1eaba000160f4fa4002c080017f0e453c802a06b878004608005b3002f94801808745c00120800f0b048f78801a080116f005d1c8004080269b01752c80b4084f74d000054803002a06c015e0800047080007f1c5ef903600e3e280402348064001208006110043c0801608b704001e0468480044,
  0x287c400360807faf004c2080ce1384ac002e065ec80018027b580012080020b43f2e4800c0f25a400386578a400a20804d510005a8801608017951a1504803c0ff51c00062c57b800fe6a1924027608578bf00013084fc073758001209dd4c00600802a9701068c803c0aaab2900000c8008bc6edc002e0804ac302ac30801abcc534007e08001df172dc0803c0265e8000a0802c570339b4806eb74468001cd58ee0004201f044005a080cdf1003a388044080095f00e2a080600800577008fe080900802acd006080801c2b3e78001e021c3c001475ba340004cef55c008047858c00820833d9f000288805c08003a9025060801808155830002f08024080062f1c7108806c01ac5000060aa4f4007802507c00b40810d3f00308c872c1b4e44003c080028d00b1d4801c08003df0080948050081e257001474800a,
  0x80037705ac5880540800493005ed080b8083fa3f0000c0840202bca4000e08018d90054208040051d20003e71434c000608030a309e31880341235100014b52cf800060558a4008208181db0001f880720805bd500132c801e1569d80056080029500790c802808000350800185063a8d40067cb8d000560be21c001e21036800043fcde0001e09762a300000c800e030608003c08000c53279b080fc58d6f8010210fd0c00a60802b97000c78804403104001fe5e145c04c209b8c0001c084d4cd0001c8801e197de400c0082342b00021c802c08003d1058864807c08047ed00816c800e0801fe100086080b20807ed300102c806e0802653001220805e03534c0086b20ee8004201ab3c000408002c5152a54801a08060e900051880228cbf5c0098083f7b70005148016093b9170000188002081c5dd0003f4808208034e1003e70808c08057d1011b588046,
  0x801fe7007f6c80520274e0015e08018ad009c74819c08006fd037be4815008a354028a08353a50000c8821c08000130800815114401003012916000180858d0000c4efc3800366087440016325140003c08000a708001c1054b290012025e6c00060802a2500c67880e008693cb000068804605b6ec0020080011900eefc800a080107b01d8f880180b1768003618c3e400ae1bf48000068d110400b00802fd1057bcc8012115e500060098ef3b000010840c0801b31028c68832408014592b91d081ce081784900201c80140ba874003a087d351000048801a92b004006c1d5c0c00120800409005528803007d4b8001ea11004000c08012bf1228ac80340691140048cbbbcc006c0673d4000808000610939a480460841f4d000258800875eb8801121a397c03f00825b400080849c400181c1b4c00120808f2d003250803c,
  0x25f9200140b574200094185208005c02dac0002406e1b8001608003d701ad8480500435f400e802d6b4007e08002b316f260812034f6e0023c0802cef0012e8800462532000720dd67c00560623500042080290301a14480c6088d97f0000808018d415b0001008055b1005d30801a0ef14c003052d42c000a08002bd9bdb588044705d0000520a368c0030080c7630008ac800c080149910371c80626b08a000221e9714004a0800593ca308880420f916c000a080052708005ad002af1024c233c5805a611318400060801afb0018c0802c080524500c7b880183c10e8003402b7700062032a2c0006080017b62bc00800c451d4800167fe5c4000884af1c00400803e2904659c804a0ba5f8001608f42fb00003c803e08022bd0056f08084132f88007201b3bc0016080075500cbe880aa,
  0x8004b10472d4802a97a850003e051e2400640800337032b4480780800dd3003abc80180237b4003c0904941000054806e261ef8004c081ce47000c00803017af60002a08003a11000bc806812b96c003c08cd40500007481ea01f530010eae3d4400c808016150b0e4c802208000e901974080e40854a7f00007881c208004eb065d9c803608030e5025de88026c4852c00a02498c400440649c4003008007c300ba64812608012b50133b880dc10ff50011608037f10023b48058080f02f001a948006054d68001a32916400700801bd1001104802608381d1000118812602347c02341b35cc00a019eb94003e01b6e8000a1ad45c006808674b900002c806076c76c00400800097089c6480bc080e6b7001fe4800a0450a8004e0802ecd019a64802a08004a903aba880260920b0f000014805808016db0077ac80240800233011c7c807279569002b8,
  0x8000e905225c8186b771600028020190001e0825361000684803e047e2800300803aa900095880220802e9d00d95c806208016cf0027108058a12ec0000c0807c81000258805408051b900eb80800608000b3149d6c801415133c001e02d910001e1b1afc00040800577038a6c80120800db700a9f880500822e7d0000e881901ba90804c40800c890045a082bc2286a8012008128ff000348802c08000a3080011503943100880800ab5002940801208003b32d9a1480020f7be80016081b9470008948012080017f08001fd0d2ac90008080021d08005fb0084694018080090503da48808a0801b73004664801e4097c8001c08057ef000300800cb6c268000e080037101fb0480a6beb180001208004c1552bdc80200801f390b5fcc801ec0b2a0003a250e6c000e26815003720aba840498080bacb0033f480f0090b29500001480722ecd7800100819bad000e8880120800a8564fa4c802c020e84001c,
  0x800683017a00808a0800e873e900481da08107650016388032080034712b6548018043424001e0c3838001e080e76b0007cc805419c65401e608026590013e881807bc6f800240800529004130808426c0780004277e600012020ab400ba75a9f800360805219024e948008082e6c300076c82e201b248001608003e50a97f480900802e3906faec8036080245f0d93b0804808253d3000b408014080003b08004cf05c0a902ec07af400072170a3c003001fcd400321b9248000a080013d03a23c803c02196c00020813dcf0012888006080035b7bd15c8052082216b00007880180807b350051a8800808013f3007268800a0d8e04009e27f1780012308ac4034802d8140304a13cf4009008011690038ac8096080020b05f4c0801a01e7940022c0c04800120800281005e2c806c0801b7f002364803208006832e88a880161d2ee4006e080011b00e02080ba,
  0x134d44002208010c903a8a880724825d400663517c8001e7421dc00080819b350000c480124e62180028162a38000c080aee9000e70805a0800a6106060c801208007610b66e8801e1c8aa400024d6858003a1696bc0032333e20003008003373e61808042055f1c00b80800f17004dc480024e8428001c05d630003c04831800740803ff1055930804019de50005a0879849000144814c08c983b000064811208003131443008330080a9850005a081261241c40054080addb00018c800619c560005008005ab00470080540b61580016082e6910001a48030080364d01f4f48156061da0000e0385c4001e084ba330002d880120804e95000464802a080387d0025f08024080064d003a48804e080bff3007f4c8042265b68002408019ab0c6f20803008016930155c080540802cb7000e18801c5c382000980802717008ab08042080113900bbb480d6,
  0x8009a904423883081e0b6801c00ab0a8002c0de110004c3502f8002004b3e800163c1c8c005a04d0e800120297fc000eacd098008208054b3000a74801e080215f0016c8800e081430b0004548048081a70500060480c605f900001608004ff14742c800e8a99380030080017f1bafd880160801bbf0047c4800808052bb00a5bc806404929c01a002b064002432935400dc0801e8f019524805a841aa000a808011830e343083f2689c24008e03dcb001c80802f6f000780802c0802ac5067568801c5dbe500044083416f0002088004080034700afe0801a83a4dc001c02e3bc000c0802eb702d564800e1b0d4000940479b800080717c8001c08f44cb000030801a08048ef02e2ec80be0803ec9007920806e080e159001e7480244948b400840b3a14002aa784e002100800b51058000842008000f113e7c08312,
  0x3616a400120ae2e800a208000d318be748012080042d0a011080188905e0003e080d2a300085480f4c2625c0020080f5fb0002e4800a01bcd8003c0801813009510803c085ec4900025880365826b400180803e0f00135c8002081808002808009250044e8808c080551b0018108030cbbd90000608005cb3a39cc80be080246b0fa608803047767800b408000c1020100837a080404500ae7c82460800b6f003680841e08002bd152de4803c0800b470aa61c8020080044902e9b480167e2a60002a2b5d14006008029c306660c800c7e3a14003e08108df00021880060800577ba8614801e080069d0029908018080041b03a640801809d3b550000108022080152b00315c8006080619d00c0c0801408002b300f8388004080016f00a6b080300800d870086108084080028d028ab880840800c2f27fa20803008023b10009c08038841f10014409ffe970000088232027edc00420800c4100672080a80335d0009c,
  0x80017500de64822eb45000004008007ed0082808006080075100c60c801e08001c108001eb00acf90008080047fc25928802a4f5ac40028080051101ff2c8084083b5c10003b48002146188000a080238f002034802c080204703e4ac815a08802490000a885222908bc002405bb5400360801b4701302080140807e410066888018080025f01f558801608000e308001a5010c1500129abc78002608002f90157fc801c174084001a08001152e2e00804c02569800bc0807cdb01843083726fc32c000a06a2480014086133100005080160800bcf035d0c80080f6acc003601cf58002e08035b70023dc803608031910017a0803010000b30bc100803208026650267ac82b81f5a2401e608a8e570000208252080687101a7a4802e01b960000e367b4c00160801223040e488054026c100090b197b0003626eac400302e71240008080149900863c8046d46748002a50ccc4003c,
  0x6ea8d0039e037ff4000c0800fd307696c80402bc8b4000608001a34e5430801e080179500e2a4802008005770474f4803427030c000808001cf598ff48048026e64003a080121f0049c880420804cf30322ec809808007c31484e480220800419069ba081260800bdd091cd482720803b4503be9080e208003052afe7c804e1d40f0003c0803a67006468806808058a3027fc880781767c8004803aa6800242731c0001e08cf2cf0000148082080ab11000780801e0800cb9034f44801e748b78002a16b50400304210bc00140733fc00480804c8d00ad9c8328025b0c0104d0f4e401d4080821500f00482bc05aad4003c08002f510fd34800c01d7cc002a08007733360c0800cca0bd8006c04647000aa080259700158c800c02d19c000473a22c001a0805f95000268800408119cb0001208018080010f697230803c053fb801a0118ce800ae,
  0x8005cb012078801e08012710f91bc80b6087d00900007080a001b09001e03421b0014408051cb0015d880141b286000060a277c003c29a244003c8b4cd4001c083d931000114806c08006fd09603c804440f7140024bb7edc0018080529d0037fc802e0800355073a588026080c1ff003a64800c17420c0030086a3400a808019db03f1c4802a08046d500083080600568f0004206121c01960800aab04f920833208033790626b48028082f9650000cc808402d30c013808003710531e4803c024114003e08005ad2365c0800a0822b4004a08013eb002938800a08017cb299c7c801a8ebfd0004e187eac01b4080a291001e84825a08000b308000d301aba9000408a6951000030806018993000020800ffd009fa480161d66a000440809b95001fe880e27bfef4000c08004cd012624802c55f28c000608021b501a9c88048082559d0000b8802a13b70401a2,
  0x801a3500e720834e080047f00454c82e20c0c40001008002b302d72080060800a392ecd04803608092ab00127880183a3578007e0f9f840080080238304da7c801603dbf0004a09ab4400e2080610f002f88801208000c7024fe4800c0800a8b2ab7e480542c7e0400fe03a1c8000c0888ac5000100805a081b4d90001e4801e08001610800209088751000608000ef0439cc80280832da300030c801edb2ec80002080061f3772b480ac08063c5007af480a801fd7c04940a260402620ce3a0000608923b700003c81044ec60400fc152f24000a08002c50066c08014082c09b000338805808018e5001f6880ae01d5d40036080136d0375608020080033b0208a08004065718006208004fd0067dc801c23ae4c002c02590c003c02401c00042df444001e08030ef0144188002080dd1500283c802a0800377007a9080f6080b81900191c808e088c98028808006d3dac9e88270,
  0x80433300d16880120c631630000048070180001713d7fc80b005b6e40118080038f0800649003ffd003014013c005c0831c2100094c800c08082930057ac801e061ee80052021e34001a0804c010182e080180801c09001f708094080207d008e68803c028d100030080065302ba7080503c28f0007c334c6800500800f592ee068805a0800a9700167c8024172d0c004608010e70af230802c0804bad03d7d8818c79130000ca08074e10016148152d440680558170d580010946878000e08746db0001b4801e0a9ea000340810d2d00124880141e36b0000a56f4b4002044f554003a082619b00007880142a7ba0004608015d7074d248012b565900036081da670000e480ba053a30001a080026b3ee99480dc71b1f4004e13bb88000803d38800120810645000ebc80d6080abf5002b38810408001b7059da0801c080048b0951788030080ed07004f988074,
  0x94cc4004608000fb143dc0800e080357700b14c802863825c003c08030710668c4801a080298f012b7880fa080094900ecdc803201f8d000dc0f0678000c024180002a3d64dc0026080002f06b9e0801c27f73805ea43404400a80826a3500017c80702d0ccc0030080014b03096c801e080003bb5c7288012080037148eb7480905c292c008a0618f000441b14c8003c0800083080016f0a3c31001e0b81fc0024080033b020b648064cd146c002c080007f08001eb026e05009a0800a4904b588802627a754002a96519800ac0800133080050901092100260800dc9001d448016215f2800682c7878000408036e90074d0800608032b70410c4806e1cbb1800545c7d00000a0397bc002608008ad0068608012080015100b7dc8070080f21d0025bc80bc07032401780975b4007ed5a54801a407edb00488069fa0002a0803e5700331c802a,
  0x1ebf40012080019901ec608122056344018a08030a30057d8800c0a7550010808001b1036a20802cb91cc8000cbbd6f0006c14f368004c0addc0004a56807c002402f80c000a08000978ef3b0802408013ed00db18803808024d900ae8880362b8adc00e2d0c398004406b7a0000a08027770013d48014081c9d900037c800608006d9002398803a080008b0cba3c801e08008510f7c68828817ed28031a080014b1c468c8178080007f08004fd052fbd0012027030004a15013c00a808008f97e4c1c806608045f5002a20801e024c7c018c0806b9501901c804608001af576600800ebcfccc0042111560000c067c28000a1a48ac00307abefc0002085e075000230801e104a14002810386c003e091b0800700800c310c12a8813208016090031ec815208014cb00cfe08018080064d0b24508034d7b3c8001a08041bd03b0ec80e4,
  0x41b68002a0802ae3004134802405be9c00060628b0003844ff20022808025130167f0809c080151709a4c8800c021d400052845a8400120813a8001e080150b048d8c8018080037702964c80240821adb00099c803c0802fdd097a7c807a0e13b8001008eefc3000018807e081edbd0004bc80c2080132d001088869a080085f21a464802a2b3d100008441c200052080222506ba6c801e08002e300b7c080020f78bc010c0930f6100003c80484d3b44002a159e4000420803d19003804802c080017b201e248042080003d4239208018024250014a2e8a6c004cca51d40018080ba5f0005f480301d7d5c00020800a13013e1080421d1ab4004087ae6c00140ab0c4003a0801645017a90803e08019330699dc802408260ef000adc805208002dd525e288120a345f8012e0802fcf00e294808a04710800f4194e50039e0290540028,
  0x5983002b20d29c4004e01f010000a04a34c01dc080356f000a04807e0848d9f0000c880461ef12c00140f55b40016021558000c0804c0d01b690808a0801c7300141c801a08003d71f5638800a704afc004a080014b08002bd016dc1001c080555102c178802a08007550633cc803808013570c073c800a4c8570005408000b3080010f1564f9001e0802da9029514800608011473b1840806821d190006a0804fcf00e0048050096716100001c80ae1a7fa006d208344ad0004cc809008020ed0d471c805808000f14484dc800808001a3025a14807c0803fe9003b9480420806109005b20802408001f3019d2880187fc9f80024080187d01146080420800269134e44805c08005e700644c80460800dd51a8248800620802c00240801ead015c248038086541100008c802237dd3000261a8f3c00ac6eb17c000608000c706e820800c0800dcd00112880140801e3d015a6080280800e6b2cc0d0801202826c005a,
  0x8001b700a980803008001a300e2e08084094d2800500800779005198801c08000292153408012042264001e08000b3082f20803c08000e30126488050082d625000808800408004193963c0805a06ee140002061408004c08007510384f080140800283005ed8802828000030800011b37b59404801aaa8001e0803b53000d8c8030080568f000b0480180800a7bb1e51480061bf5d0000208a56c00340880b37000024808611039800400807ded0027a8805a089f061000024803095ff4c00180800ce35499cc80860800aed0b1b1881ae08053810262d481ee3109300292080079f00ea9c802c08041b70007648028080406d0012b4806c03279c001408036cd0006648060071c54000408247f3000b94800c105f6c000e08000978174a8806a0800137080016f0622a50018080035f05c214800c01c2b400082f11e400040a7c0f700000c803c06639c002a0801df50b866881dc080073709ee3080360808f8d000ae4829a,
  0x800a31015ce4801a40f17800ac0800c41345750801e0cdb84002408020c50068648096080ce210001208032092361f00001c800a0801c130428e8801e081350700033c80567ec400001c0801fe701bc48801408022b7001ba0800618edbc00400c3b64001403b134002a0800655005468803008001eb79ab88841208010f30011ac831409c5bc01541eca2c0044065a04001e080003b042680804e01e52c0022069a20000c038fe80050067298004c082bc570002d0803e17a844004c0baa5c00509a8dfc00520800ad900322880140817a0b000190802a08023bf004d2480820443e8002a0813aed001c1480240800a633704c4805005bff40058080015d0e6e5c80500801223074dd4811e080002508000e3073e310044080043f014158800c025970015008013ed021e3084ce0800d4f121a24815657f8d80052082cf5900044480b401c794003636a9b00018,
  0xf515400480801bc5000bac800c0800515061bcc80ea0f8b800036080006724312c8012097950000802f960004009a6e0003008001f71a2200803c1215d800304ee1d80054080134f00af80800808221bd000230800c316a08002a08034e1001c64804e08006fb00afd8807e068fbc0054023714001608002bd0800443009cd9009672d53c0206080161b0ed8e0823823f910008c9946e8000a08000ad4a2af4803e357b080016080141b1ffe5480ec0807c1901381c848adafc700002037fac00100800c77014c948080043a2400180c248c002803b274000c080ae9d000354800e1cf4980070080044900430880305f26c80050d0b6b8004c088f2000e00827abd00022080241ddfc80058080139d05275880440d7320003026e7c0024a40f98c02300824f290000f480be08003df041bb0813a0800a611b3afc82e0,
  0x3207300072080080fba14dc80121c4cb80032082148700011c8006020d9800185512880052035ba40030080037700a68c80060822b71001128804208013690098f48024080067f299c9480020804945016898803a193764000e0800239036e38816e08003f16033bc869c04371400286ceacc00ce0800dcd017d38805401bd9000e808021850adfa080247409280014080049d098f3080040816171003198804e08f0f4001a0398d8006a11d27c0024379a4c00188f813400e40802f0b0067bc800603a12800020809c5f0001cc801e0804be3001b58800c0804e4f0132a08058057030002608a40b10000448082080082702976080384f3a500064080047f07eb888006080062371bac4801408005777e02fc80b408016e5000a6480120800c7704bef8805a166d24026407d3840654082eebb0002e4801c080007f03885c802c08015250019ac80160c21a80006,
  0xb50a58006209868400d20dac000018040d90002e080c51b002c4c80200800d79003b8480160800617009708819e0800b29017b8c8038083537b000094804008003fd012114809876352c017a08029bf00dac8804608004c701397480b6186640007c0805b79000ee8805008032d1000628802e43b4bc00083e9ca4000c08004cf2d75bc805208002d75bb60080ce0811be1004a1481380846f3300008c815c03621401ba0800a99013308804e3f0d74000c08000a70205bc803c08000470800257038c3500021c3f78001608007db0634a4807402510c003c08076b700044c80040806fd30002ac80264acd0800420c3fc400d20625d00016918534006c080a3a90028d481880857ee300017c82260842a970002d08138080051716be408038028fd004560334c400420800b57075be080424c9e7400120800071080014b01fc2900220f204c007408008c3005cfc80240801e2f000bfc806a,
  0x1209d8004440bc80003411ec6800380afb78d000008810008001510750488014438e80002202edac0020ab79e4000a080016f0740b880360800f43009f3c802408093f70059c4804e0803463002478807808116ab00058882340296400288080101f2ba7f08018249900006208102830005fc807011af0c00da0811fc9000148803a2000005a5858c8180084c16500036c80565d9d280012080a3e700124c80c002b714000c62c134000ca7afac005408033b900624481bc08001b700884c80a00803055007d7c8008c0619c0070080040701137c812c27ee8c00449dc48401381bbd6401020811117000190801603ab6c00aa6d49f0006408000c505ec0880240bbc8000720fa0d4003c0800095026a9c80020492e0000a08022a300108c801e788310006808000a708990082fe11b134001208000c701926080140805c390008688028,
  0x801f1b000ccc801817ce2c0012080277701482080020818c9b001ba480880c69fc0150294a7400bcc1e99400fa081684d00024081d60f145400d208156f5000b508064080df3d0012a8810e08004cd086cdc80d4047c14001c08016a900149480080ebc6c001608002e303d290800808033eb00046081260cc74c02a45f2e54000808002650067dc80280801da50050c480141c7d140028080154906d7dc801e0800c9d024cd8809c328e00005aa5a59c0072080771b00d6f8802034bbd800de18eecc002e3ce2500050080af2b000310803638134401420801c73063a8080380a68b0007c080f8ff000228830203f0040076080017f0800449020839005c08005fb04fd5081de1c788c02f60a8188000a032ab4003c08004a920583c802c9011fc00420801115005d20802850ebf00026080107340e8fc80365838c800060808e750084f48022,
  0x41652c00860299f8000a3ca98c00c683aeb8001a87f2fc000a9089a0002408019db0cd9f880540b2ef00192080006708003d1028c4500d40826cef000074800a08001374a55f0802a03d2240050040744001c0abb58f00000c806c0810bb300012c80e0080085f00af24815008044090004c480160800c6119e180802014f9c0006c601ef804fe1233c4001608003d71695c0802008001d305180080240803857000b6880f40801c4f0041d080180800329080044f00f361005cb2f8680190203c58004837beb8004e080010d0e3db480025a1ef800463b9f94004e0800043185f1080500802821005b9080ea0cd14090000048078082b2a9000634801c080b14d001a4c802a599b800078080074b00e85080060871d0500003c803ca34bd400a808002810347f4803c0f5b44001808079a30002348050248adc013e0800755191158810e0705bc002808005b3686244806c,
  0x55c78004608002870091ec801e08009070f9ae080380803f790084d0809408001bb00fb58806008012b500feb88108081181f00010880060812b5700117c80420801471048fa8808408262bb0004e081d6261f7c001c170994001e080035f004ec080500249a001c00fa9e00162080de5b0008dc816a3829b801b42bf02000020800871005b34800a08009d90e815880020831ec00184202cc000608016e5005f48801008005ad095bc88018046ff800620802a0100d56480120800773191810809408198fd001578803c08040610021308024029d180024080022d57c7e0802a0800e8f00204c80b008003e5006f94807e0568900054bdfcc8018008003a10080a883d608178c3001f74801447eb5c005a08000670800137187881004608100510029dc800e55fce80064080e807000ab08066041e7402d8492b4400c0080062300440c800a1eb4000072236dfc00060f4830001e,
  0x754bc00300800f7f0019bc807402ed5c00900800133027f64800a082324b0006c080440810279000c088012080422f00046481740fc79c003a08006df239bf8805a33279c002a2e4eb0004e080089f034074805a080d34b0004208006095bcc500000c801e08307d50000a880ce08006113c87648004680c34002c08018df002414838808033790147fc80780a6143f00000c805c08001e79a5794805a2bba9000722dbbdc00280803dc900393c80e0291d9400be0800ce30069c08080080001708002ef0a384102bc9fd8780072080015d08001fd09d17d00f8173d8c006a080006107632080660808c39003ad480aa0800a2107b70080300800d69374da080520ab48c0020083a4890000f48006080186700ad30800608002a101783c805e08205c3000dc88050d4f9f8008e0ae45c001408009f500e27c81080d373c016e0803923050488802a819364015001acb4001e2c180800520744b4000e,
  0x8000fb540f5480f8080004716ff9480668e21d80046082da250004bc806227bfc80078163d98007214028401a81e29340002080b5af0026c080fc080010739ef3880d0c2eae800de100002906b70c805653d8c0003c084a36f0001d8803408518e10001e0809e57cb840036081cd1100014882800963d8003e0198a40060080039709d01c802209448800680806ca90013a88024080101f009f2080420802f0b074f5480220800175068e388072027a44019a087c40003450f11800200807e2f001fd8802a08000bf0327d480060804c8d000848801c4aeb000042080a5a9000174803c02f8a4006c07c29c00ce5e91500078080817f0020e0803c087b49f00018880346309c001b28ad21400b2078a6800ec08099ad000760835e080db43003b4c808a080012521b55080ce081aec9000394802e03d6f801d008008c30baff8803006e5d8008e,
  0x807ed3003420801a08115f100442c80300804cf100af6c8010080712100d56c804808002812b67f4801426659c000a080005905fbe0808a08011a503cf84801a36e348008208094c30004d480180808f59000f5480560356a8001027e0e800269c8264005a080b0e1000cc8800a08001b101cefc800611c5f8000806d408003a087f30300012c801287def00042081e4550003cc8024080448f000924804807584c00d80801039000dec8018083df73000444800c0803cb50016ec803207caf8004c0800313155b80802a0648b401e209d5801000008805a0204c4009a0c078000aa1c651c01181afc64001a080467b036788804208031610011bc80400800757020c04831a1f7530000a0802fe700f8c482220800517080059f007de900420801f51000d5c80120bd1b0003c167688001408064010011908072060cbc006a145ff800de14c01c00026cc6980082,
  0x8009eb002cf8808e16bcfc001e46a7f0003208020ef00254c806c0a34cc007eac1978003c021be0006008aa8730000208022080015b0519cc8084024144003e08092ad0001e880880800133025bd881d6080358f0007f4800408036370131f4802008000ad08000b30cce1500180800c7301c49c802e531468001a17839c001e080009508001bb024d89002808018c1000e8880860f338c00c4080038f008cdc826c0801f0f0a597480120841167000038802e18d914013e27b16001b8080079d02e8d080060bf794006a080100f13023080cc0800a9f103ab8807a0807ca3009164814401e6ec00762c93100152081cc3100053c800c28b844001e01c448001608023bf001c8c801a0888d77000028801610af1c0020080254b0198dc800a224988003c029dc00090080015d506be080c00800455005fa080aa048cc40198553f7c00180801a9300356c85ee5bb7100058,
  0x800905027d1c801c08002650093fc80de0800de721f2a0800218e2c4057008008697f37fc800a0608e800360776ac00060800c7318729080080f8720004c080222100ae1880381309580004067fb000420715a4006818fb5400040800649bcb554801208024f500b6d0803208005db2b4fe4800412ba54002408015c51cbb6480480c4d0400ba062f58001808007e1003a68807a485b9402764349a8012008104f90006f8817408000a308004d503c6a100762b8dd4000c0800ae700716480360cfc9000200800cfb033130801e083935b0001cc8004080048b00ac8c800e0800a3900d730800408018eb2481a88048d5c0d8014a09735c100000c80248119ec004e0d87800066038d9c008c0800551cf9f04801c02bbcc0018080010f00e67c8060080f047000c54812c06a0ec0018059bbc00ec0813b89000f5c82c2080de290021908132079b6c0002,
  0x802dc50005e0800a08003550d1db4800208716230000c880460ae81c002608031c3036670804608003a1244c5c8038a592140060b58d6c0034080230900fc9c801ab576f800cc77b880019808089fb00299081240800da3008d7880da080062f0237bc8012081b5e10010f0800621ecfc0004020d0c003c08012c105abac8018083bf7b00035481dc080e28700068c802a78cd78000a019e9c0054147f9c004208003df04c33880ae0801f7b0e858480d805df0c010e08001eb00d200816288dafc004411ea5c000a080122b03a0e08110080184306728080ea05746400060cbe60000a0800f25001d04804a08ed029000058803408000b50800283029311015edc189c006c0801625000d1c807e0800dc7014b008222091dad300001480582f57ac001a0d472800b22dd92c006230aed00046375b7c004a021fd000460801645000ccc80361b87480002,
  0x800b470013e8805a0800bfb0536a4802a0800fb3002b9080280801db70185a0805a9734c4029a01e9d800020e2c3c00160800b1b0050b8801a08001cf00b4dc80be08022ed01858885ae0946f5d00002c8036080374f01d7708034053598000c0800f0b002430801208002e79a25f4802a0802e5b0194e8801403293000340800ce30de1f8806c08016cf144690800208008e1006c2c80a6081289b0005a0806e10000d301d89480120800b150ab5608010080044f077640800808088cf012cd080120805a1701f2348030080f50b00184480ac0b618400540804cfd0067bc80ce0800e4b0a19f0809617d2d4000407abbc00cc08006a13fc48c800c205b0c026a410b08016211a75c0264080031d04ff5c801a080013909d828800c6d4380002e01a84400420800cc7022fe0804abde47c000c080029316696c804802474c000c08233830001b4807204a558010006418802245a4ee00060,
  0x40074008a08005a708007eb0038e9001808002a10154988020148828001e080881b002254800401b2dc005408007551838ac803208010794cc108800a0665ac000c02b4f4000e01f8a000ca080179b001374805c08009070133548052081ada30000908032080020b080069d009915005e080263500a9508054bcc598002038ee6800180ab988038a145274001c120ce400320eb228000c1dd4d0002808004c100d9e0805a3245340018081880b000204808c076634005e0818f9b000228816a043304019618d0f80090c506b80044080061f14054081f605667c0012995cd0001211e0a4008608008f513820080240642f800160801843001164804208080bd001698804a26752c010008004fd06869482d6080042701e3788038097e6f1000028801c08003e5040fe0806e080c4cf00739c80fa5c36d00002082bba300008c801222e1a80018,
  0x80055d025d28800808005db10e2c8804c080221b06d7a0813e080bd8f000edc856486c7b400080800a6f01976c800a043a58005408001a3099870800e12c14c001e080026b00ecd880160804c0d00981c803e08010930494b0803a08001bb3a2bf4803e0a26a0001608909d10000fc8014081636d0003c4809008000a36d0f54808408052e501bd3c800a080ee490008708044036fe8001e08001cd275374802e082c797000750801e080828500195c80440742e4002aa2aa9800120bddf4006c080130d00fdfc801e0801f97003ca0808a103d84003c06c8840052022fb000140803aeb00084880040f570000063e441400080800b3f007b7c803403b7540020080c7f9002fcc8102080143b00417880844ce770001009fe10006e0787ac004c08006a30b36ac83ce082a74300040084aa08036f700f79c800c6e73f4000a319380000605760c001208003713abdb0802a,
  0x8316a90006d4810c080336b007d0480300800119080011b37a7e5012208041210016d0805408007610f4b08802e08104a10030848314080337305eedc828056e1c4015e08c3e7500005881e40802e370039c0801e0807c370011f480c00800dd30057548008025ec4000a4b5a6000260216c4001e080024100e498800a080279d0182f4804a080a0390017308022081c7ef0001bc80200800af10481348046080004908000590d4b210020086ea000820479f400020805413002668808a019c8400700329dc00b0080668900123480fa087547b0000f082c6080340f009fc4800c050e0c00480fef6c002208133cd001038806e08349a500014c822201a998010c08004a901eba081a6039acc00069c27280016080060d267e94801e0805deb00a620807e080009702af248018073494006208045ef0037f0802a0800065080006d34d915000c9eded4000a0800be9016f50801848cc000090d6a160000c080026989ecf88060,
  0x8005cb1b0d14802c080581500668c801e4bb5d000107af2b0003e080e63f00055480124b5e100066080991700f14c80340802861003fb480240803071020bd480200865c510000c480f0080c2a7003cf481a208003e5453d50806e337cdc017a080015102e94081a419b3f802260818b150001748002080be6f003908802252a93400aa09138f3000010814a08156a9000f94808a0800655002948801008025cd005958802a080650b0099fc80540805e6900093c8014080033b00574c8030080014b03d6248016083f57b0001988090080179f009138800c47ee60005430ac380012021ef4008008080d70001cc808202c5b002de4557ec01c80a607c00e40800943b036bc81560802f57002350802a04a80c00ac0213b40006081c2c7000258802a0cb3c4002415477c009608d5d00006083313d00015c80240801697001c5c800871f0e4001e058550003404e318000e,
  0x8000b302a5108008080007f43bac08012052de40022080016101abc88044080094d0631f0805e16f44c001408ce309000034801e08000ef407cf08018080044f042100802a136eec003c0807cdb00aba48070080c02f0032c483de0bf178001408220690001d0802a4094b400881ed05c00500801241002a948046265b60008609d55c000a2e08c00018080963d0023d0800e5e813c02920800c110078f080800800e7d2e47108144080033704949881980e9e580028af3cc8000c0800355017b50803003c2d0000839f640002208021e907f08c803808025190009ac80820801709001e188122080257301dc9c8052080fef30001e0817c080021d2e286881fc08368330001b08296052d140082197d0000180800fd121033080261d350c001608960e900001880960ab774006e284d10011e0201fc00a2080685d002eb0800c06bec800620800c5b0047fc8058,
  0x8038350051fc804a1e4960005808000fb010b30805005bbd00046086d6c00bc0806c55000f1c80cc05bf6c002847b8cc00800801039000fdc80725df100000a0820237000edc8126080146b00192080480800fad0e7bd0802005de9001187d9be0000227a79c001803430401960450c00036034d9400480800e7d02ff1c80f20810c030001a0849c02e5a800304d2a88006e0801a23040c548034080a4750026c4802024fb2c0006080952700098880520801c130753fc8038042f5c001e08001eb00795880de0b94c4003433141c000608073e500022880783056e8000203203c005802eca4005c080975b004c04801c080017f08004a902e53d000231646000cc0215080094080110b000de0804ebc3cac00bc08149a5000e14801008003550278dc809657cc00012808008db008b108214095e369000018808a01e5640192,
  0x53514037a30cf3800365406a4015608020331634608334085cc800c6a4be3c000c0805c0500e574803208811f1000050804e08054e9001e4c804c0800151047cf480a408013bb04a14480640222b4001e02e170000e02d4fc004c086bec000e01ef2000be0801e2f00540c80e60804ce700617880fc0612a000ae1b10c4006a08016a918bd90801e02ce44003008402c500006c8074043a9c00aca0d37c00e00802345075e9c808808001f3014b2c800e0573b80088080006d0800125964e49016a0804ac300c98c808e0822f5d000df8825213a994007e0802b4f0025c880440805fb3001d00801606a23c0006cd8a98000808008410021b880360803c89008464802a08a8f800780802abb002c08801008005950606a8800c08001750240f0805c080083f02cac8817202cdb403320800c3101f5b080a801c48001180802831009c908008136cc00046,
  0x80990d00020c805e080013308003ad050839001404540003d80304f000fc08001af009ba8809401fd7000c608014a1006edc80140806fe300620c80163036f0000c59d9d8007201f4340020080038f68aefc80300801bf70f7844802a080f637000e608052080334700063c808a080022d19c1e8803e0800f2500b23c80b21dc65800140a9ba000820800fd1012e9481f4066b84044ed2a788002608000bf02bd54800466e1840044080152b189244802e08015cd005520804208075070055a4800601cc5000540807a0f010e48804e080061700a3bc808008002bd0365ec8090b02aa4004208002e305700880c608005d100a13c800acd9938001e04422c001e0636300006136644002608000e50251a88034080ae8b000570800808001bb00da8080f676e664002a0805563026fc0801e08007270195dc807c0819240042080003d0d306880501738d80058c9e6e80006,
  0x8006f709510c80c60805387000690826a080161b06078c804a320998007e338f14000c0c1124001808551290001348018080175d0094e48006091ef800400800371004de88002084f58500033480160d408800f809321450000288046080385f001fa481c411c1c400660b963801000800061047fb8803008312ad0001988038080004f08004d5034bc900180c18380064080020901ff808024ab6c78002c08346210000e0805a081c38500009485aa0803c71002028806808000a30b9818802411854000b45ea1380022cf0504000875ae7c008a08006b91c16b080223dd7e400021d4fb8007201c21c000442a59c00263bcef000348217a8004e0853f5300029480c653e6e0013808009ef00d4d080020539a400169b93400024080017b08007eb00bdd900440849dd70000b080a00803c1700153080aa08002418778c48084495bec01b03ddaa40048,
  0x1dd0f00014080416b03d05880060837009000584808829f934001208013df012198800808053ff011d28800a080020905b4dc811c3824ec004e0858acb0000d0806c08017ff00d0e881620806fb500205c823e0800e2f02dfd880960800329005ed4804808009fd00c1d481e0086a28f00003c8300080528100045c800c08168430006cc808c038fcc001610001f30daa00803e4480b4001808008510a84cc80b80ad1b4001e08033ad0022f880baa2f26400387390cc004e087b35b0000388006021d6c00420b77e800120800c410026a4802808031d504aa84806e01d938017408297d100016080c6080085300378480f0083a5a90006ac80b203d3b001ca088b61500007c800a08b053d00001880f209c287d000014801608051b90050b8801e0523bc006608a623700003080a81b888000380801db707f1b0813008024fb00303080d401acd800c408041110025808050080077900b360801e2dab2c0034,
  0xd7a400054bb0928000c08001fd08004bd008f81000a21e9c4002c08000ef10cedc805a030c20003402c178003c03d6800008084f96f0001f08028080ced70028208090080373f057f00801a159ebc00a608002e7080038b01fc8100620800ec301fc04818c08b470f00001c81d803492c02f002a9ec00ee0827d25000258800e0cf6dc001817fa2c005208000f1080021d0351d900180815aa50014b880c608003a105664c804808323c300024c80aa08023f9003f58800a297a8c00300261b4006e0303c800be28bdbc0026084db330000508030080089f0097f08006b6cec4007c080010f00fa74802008201a10001cc806605f7a000e202469c01741d8ddc028803651c00021430200004084f5bb000288802c08000bf08bc0080f60838a1f00046480c408000174329848062080095900438882dc0800bcb001e50808a10ea0c00040800be9024264804801ab14008a,
  0xba972000fc080247f002aa88014cbcb40006c2c3fd8002e0815451000954801a0be07800369eba5c0010080004908001f716c345006e0488f0023404d5480004080dcd3001080801e08004070066cc803e0800649d30d388016080177b1175dc807808003f5031a7c802408005570c77ac803608060cd001db8800608011f517b04480840cb82c006208091bd0001a0801650abf40036080022da35078808c08010a3010850801008000c54efed0805408202fd00082880c60800935001ecc81c407192400a008005bf12cf2480120450300008030f200012080636d003ab48024082758f0000bc80a81b01f4004c08043cf0067ec800608067790009c0804e0801a8702f7e481a4086a6c900002484a4036894000c08005d500338480420806aa300c5e880140dc27000421fee6c00601066fc005a2a6868005810de68012e341e1c009a0801b73003fa8801a096149b0000148012,
  0x80009508000e31914c9000c01d960000c0cbbb8001e0817fd10001dc801e0801f990a61f0804e1432840066172778001840a37800782e4ae800520800a2102e37481080a25c4006008002e3080063d0096b500080803611034f3c800a08214ff0009f0819a0807957002df480ea0801a03005ae882ce0fec04000808cee9300001c805e08036e300198080480510f0001a080107b18595c802208005d502404881a403de3001220c4cf400ae089f5000180800425920f60806008177dd0004a080e808002d700a23080303956d0002008009d902891080488540e00064088b1d500013880b4081aff5000450802408002e700a42880c2656dec001e14c2580070080011b08001bb04e439007808006070bc6b880c2cc78d402d0080027705e3cc81ec08317e90007e4801e02576000ca0803eff0024fc803c080007fc55e9c8012080085d14a2d08002085564001c23625c00543f78e40036,
  0x818c170001ac804007e444001a08d1aeb00008880100809e81001308800ec649b4002e07c110000e3fa39c03b20526b0001e08002a100cbc4805603ab3800180800dbd087e18802203a704029a08002ef080067f00c061002c071ed800100785e8004e080c59f001aac8006080f94f00024080860801d3900bcb480125fd070008408047dd0006988012080064700274c805e2ecab8000e08003f1031fac805e01eb10002a080047f017c048054443b74005c0800869007c9c801208ec15b000038805e0801981000aec80080b58c4006c8f3a8c007e088e06300003881c0381b5803d208040db0023dc801408076f10001f4806c0becc400180800a1f03b414804c0801a21171f6c8018080425500acd48006080d6870002708036052434000808004070cb264804e080033b036818804208032ed000d3c802e158268003208075bb0005b48012ad993000e87f06200014,
  0x173370007822ef60006e080252703763480ba06a0900318080095903d520806a08000e308001f314b83d001804ba740060080025708160c801e08010390a632080500800fb3008d808034b0dee8004e080986f0016a4814c0824de500010480f00802c9f0017d480120800ec3002720800c08005d52d37288106080183500096c801e055980003002256000180800115080035903a7d100260832a770001e4806608003f1005518801c08000df04176080304697400008091630003425c6c800127271f400180803023017c7c805a0800ce50071408020080510d015e8080ba08050c90040248040080055700ff84800605a7800174080a86d00376880a208648670000248140082c8ed00064c825607fbd8029a0a0a3400920900f7900001080240815e51000118802213c3d4012608006f726da0880c00800827005e38802c0318a000243bec28002a14a13c000c0803af3005d2c800a084da11000048800e,
  0x1aa6c001e216f000038080055106d970800c1ae4980396080cdc1000c1c832801b0cc002a08001bb2eb828807a3174f4003a3a7dc0003008b1745000060808601e0ac01980825e1900071c800a08041ef013650800801ac80002209c1d4000234f7980028080348b008478800608000e30c42fc80180800779003d44801eb4033000807356d000709b56b000b4052f9800fe080c893000124800a0e7eb8005a08077b90028bc847078fae401c608041350010f8800e646484000c080139d00124c810c2ade84007434f03c003629c918001e534c94004e032780005807c71000d20a824c007208003a1a056d880200805297009ea8802808a7380042080032b0ebf148012d20570002c0f04a8012c08001fd01d3e0802e0800bfb0085ec801a15acd0004c0d2bb800200a381990000088034,
  0x85273900006c8074777b74005806ca14000c0313a4042e08010510038b0802813f860001808003d7008c10802c080005908000c122bc6900821ace2c002408008330026dc801a81a6e800540892d0001684ce3400320805aa30006e0802808004cd077b508030080b7cb00549080c208a6f0700001c801cc93d44001207e99000020800ab51b68cc801c85791c00140809f3b000cc4809a6c58f800a8076188002c080009714f35080060801efd01a5548082019c8003c0078f00000e75b9b400760293e800128c3dcc02e46494d4015c0529c40174c2a70400700802d1d00db0c801a080dcb50069088054392350000a081f84900009c8024115e3c000e08000710b9858804633144c001415a424003a0919b0000c0803455000ee880146d309000060e1fac00480d5f3400400811e1b001bb4803c,
  0x53508001408004550036e0804808003ad1b1930802242900c000e08497170001d080060800469003cbc807208000671ffdc0812c0804b3102d818819008005f30130988098080007f437b2881660a03ecd00000c8306211a400060080017f08002510b8681003e08002e30cc9d4804608003376b00588008045e0800a040ed380074765740003c082f3a1000968801208001bb06ef6c801602719800800800a612073e880460a584c006e08003c700545080300803e65000cd08036044cbc002e0808b070005288050023cf8002802dbb8005008020c30015b88160afb468017006a478001217feac003608007d30112e8805a119bcc001c3c1f2c00660800a1f0d3e30801a082247b000304806404bbc400600788c4016e080074f012a98804a080e40100438480d802e75c00342e7f4c014608000e9080028d03bde10240080048b0036a080be08001eb04a16c800e080a2890064888046,
  0x778540006087942f000028800c08050450051d080060545d400ac743664000808000a70d750c80428e683805f4b0e5d001a405f4980100081058300136880320490f4001e01aa280004588d20004a080014b08411c805a06459800460a09d4000c40290c00241d25cc0080080b6d700097c803408080650008ac8018080010702957480800373dc000c0acd6c0064080340f0014ac803c0800e4b01d5bc8006625890000e486b8c0010082600f000c6c80680800fb300344c801c0800cb90fffe4800608114dd000120804808011c3005190804e08000490af49483f60824b8d000228833c50c67000a8778a40020a080006d08001071b7ac50002080035b025a68800c080009d05e7b080462de96400266cad4800606669e80016091487b00003c800808614cf0001dc80280800101080010d057295001a0800a570018088076080148d076bb48032031b880010,
  0x8000890c55d0806408000c1226578800808027d1055ec880c4080044f06cf9080a809b400001e0c8d540012080226710a5e0800c079fc8009801e9c800a009883800bc0811e73000560803002404000482fd710000c035f7800cc080026908002810137010040081264900018080b01148e0003608009d903a10c80280800d8133deb4804eab5dd8000c12a470001e080016102391c807eca77d806c609329e300000c80320988a80006080038b217b74800a0803b89002a7880020807c070002bc80362bab48000608009050616ac80340801e250be20c8096080c7c10002e8810e080697100059480260809eb300a910800a0801a05018c5480c20836e650002988022080062b70a58c803e0800ad9004c18800c08028130c4a808012d0064c009a0800b930d3c0880241f4820001e080707900d6ec800e08092d500cf988012062f9c001004e5f4012208023b1000b00807e080485500776c8078,
  0x80007108000a30265d5003c08000f1080016103ad0500965e1b68000c04116000420e62d40014306dac007c08018b900122480061ca730002c08024c5008fd8802408167ad0022f0811e08080e70023f482a2029f5000fc02e928001608006b9003abc80800812ddf00015480360800be901030080e2080004319bfcc824e0801ad502396080540803bcb00b43880a008023450006a880240395d0000808019990079608006080d0a3001b2c808a0800b1500454080340c9f78003c6f85200108080032b0c93908066080a9390005dc800c0824cc100006c806281e8b8003608012790e8da480640a971c002c64a324000c09e9857000014801c080d655000114800e503090000c99b6480072080d17700012481ce0bf8d80058080004708000670d6ae9001a8f7614007608002bd009ca8805006e9f805443b6820004a0fb254000a080028d00bb98809c0765c0002c080ad3f0018b8809c,
  0xcb7f14019e0ac310000614d30400124edd2000280800ef900261080500f04900004148938003c080017f08001f70a5931002a081228d00177c8026732e3000340811bd50004c880240803a5b00b9a08002069cf40328080028d00567c8264080880300311480200c97b1f000004801c14eb84000c0206c4004208021a102337080a203aecc01f201d268002c08546010000708046080023b080036d01d0f5002c0800db701f8f480280800fb5207e4c807e0802b2702ba40811608004e10136e4801e27ae8800120c69bc001c01c0bc00780800eef36fbac80144db4b4000608ad58004001dbf800500800133031e38809c0ed880035801c11000260810aff0002848042c66d00003a9c6e4c008008052b101165c80ae080004904bc10827a08265b500009c80fe10cc4001d41bb818000c1bce80002808000c10e9b5080200817b5d0000d0806a,
  0x54ab68002808000530826388050081b647000788804c0802f4500e7c0803c0801de102e8a8807a5cd06400a85e29a400460803edb007368800ccc1aa0000e084c9f9000364803a0800dfd00129080606057300036321e9401d606900804f6080713300a4f480d232f5f8000832d2780012c1bf7c0034080031d06bcc4803008005ab0a3f2c801a080597b00b558800a2c151c001e08325c70002b880322f3fec015a08001cd00f0f0802608047ed000b74809c0800a9901ec1480760800d3d0182a080080b6cb0003603f8ec000408005d500d37480501bed7c003c3053e401260804dfb0082188088985e480024c0ea60000803b17000463d68cc0096080b7c10005b880020802ce90037cc804e03ce4801c80805a7f005e4880520800e71011f9483a208003e504e84080024119f401200889aa900008c81a8080058f17fcc4806c081ec3b00039c8044,
  0x80014b00de5c807e08006df04a9488012a19c2c0022048b100014080636700030880606095f800ea05dbd4033a063fc0051008000716d842080800261200058091050002c080006d08001371405a9003008017a5000db8803a08002512aa1ac809614f028003c0800371684de080080800e750019d0802e080009508000e302c8d5004208009a302cb508030052a10000e06371c00120c161000161b513c00380803e0f006f34801e080035904bbd8800c2f71a0002a080007fb8bd1c80420803ad5062c08800c080048105c170801e115ea4001c080004f08002ab09e965002c0800905010e5c808208080ff0052e0801a042f1400d20800f07000f58807219c78408940801459000f04804808003cb4a5eac80040800ae70030cc804208706090001e080122effd4000657e2500044030628003a054f24000c08016330848ac800cc6ea9c0036cc0d9800501ebb280018,
  0x8b90a80076048564009608020690033c0817008005cf009e2080a8080020902237080160801e6d000ec480362160a8002408010bb0456f080260800377005324802844367c002a0800611015540801408024b500624880040832d5500009080560821ed700017c800408009ef00fa2c807e080145905e92080184c6770007e14b2840068080074f0c72d4804e02156800520656f40030080b6e1002c7c800c14883c002c225a040052080009d01833085a80800089150e20807e0936ec004c08006492c919c800e0800a8b0717b0802808005e7004da080a40803b39001358811e01b6e4019e02fe200014085d380010084b9370001f8803812ec3800340ba300002608025cd00292c80361c6b38001808034d30130b880340800257029310804a5d408400060a04b0004e8930a40054045b84002e01edb000480800199302820805a0807f610014dc802c,
  0x8050770152108026060e8c00481f9784004608025e100ab4881340803fd300460080ea8cb24400040252e4000e27a1d80042033fdc00180800fef001ae4802a065b00000a0924fc00ea080b141001cf8808c4800002987200c0520800a995ac95480fe06602000d6080d7fb0046d480480853ce300029480aa0860d4f000050801608000610800529089dfd000c8fcae40126081f9ed00024085fc080002908001af0756e900961be374002208011ef335f28804a080ab4d0002ec80040a227c003c080085958059c8032080274d002ba080640a95a8001a94e17c001e0801693000ea8800a0800493c773f480a2080189d02cd308002086f7e70000348024038e540042080052901c90080b8080e07b00075080e64aa4b4007e08416e300023880c610a894001608000350b367080123ca83c0006083e4cb00006080a20802807001d4c804429959c00c4080014b02e22483f21857e80168,
  0x79ce30000e027c8c001e0854e3b00008880100804bbf01dbc88012080059904032c80b608001b1080035903b859001c0800ce50015f08006080378d0047ac8012055f8000744475d800160800b0308370c802c09b084003a0897c670000608026081681d002a4480300da5940010096d2db00000c804e0806155006708808cb251a0002e08026ad00c6248002530fc0000c080026b00ab8882569254640020080011902e1248016328350001e1fb57c00120801d71007650806c0e0f88004808019c719f458806e529684002e143a300002080199900404c800408018d1048cfc804a08016bd00961080180809575004cc0802ec4422c00540800aed0258cc807a0a81a80042080025f245cd4803c0800f4d08224480400a4e2c00ec3d7444056e08151b500016880900886e2b0000d880260820c2f0004f480460804cf1005b20801a0a6bd4004801f61c008233c6d80084,
  0x56c214000e08001070800449017fd9001c165ab0002a180000d9c819c809e8b09a0003c1132d8007e0807d9f002a1480780864a2100005c80d8be4d6400640801669011a24804e1fc998003c0801727009750802408f1f330000488002092eeaf000014800c0805ae5001dbc807e08125db0001108070080011b055f5081d408ffbff000048849e01dfc400200839ef500010c802a31556800ae08008e90602e4803c08007550037c480c4081e5bf0000e48050bfebdc002402cd94001c0801145001fbc80de3878400002080074500b8ac8034080d93300026480b4c38a6c0062080b5ab000d5880340800f3100204080241431d8001e23247c004a08002e7013888803c0800071080021d0951b1001208023dd007edc804201e0980006a43a2c00360c4b1000e80803eff0029408320080002b063880802a080521300262c84d4081a05f0014448010080332b00a1348012080a3870008408078080075500c2d08030,
  0x8003fb047d0080c0080001f37e180804408010c101ee9880480a166c1000008802e0203dc00543406bc004a080047f5f46b0803408005170c0648800e2189ec0006080758b0033408090080035f01366080a60803173029bbc822417f0240138cbee0400280800d1f0039e48030080229f0dfb0c8138080e675004d1c80a45ef814012a0800043080026b1fe66100e60800cb9001b648066053b2800b20800ab53889a4800608004bd003708804a080079f47bc1c8048080037300446c80a07d66ac002611e3b8003c0555d0005808004a9031380811c0802cdb00404880c40802eb702a6c08156a68c24002a0849b77000240800806b470001c235938002c0800b930639a08036080029300727c80360a07ddb000008803c0a10e87000010800c08217df0004e88040080b6a5001128805408007ed001f50812e5ae8dc056e0ed5880146056eb4000a19eb2800320c17b4001e129c38000a,
  0x80083f001ee8801c08041bf01a4f0809e099bcad00001c8028080080f003564800c25d9c40002081cbc70000e880641696e0001240dbd4000c0802bf9005c7c800c0800745abe484803008000530718148014053b7c002e0812e77001f98801e0801fb50321b4801e01eab0002006c2f0000408350710000a88038059c18000a3fdd4c0014900d1c0040080a97f00126c804a335f0801da080007f0247dc803c037d24000c7cd20400222da4a0000608013f32290bc8054080ea4d000abc801e0c0b100002a1af040094d2d02c001e0801a0301a3e881ec0812c1f0006908014080c59f002eb8856208138650001d48024081bddf000dec809209cc9800040800db704bbd0801a08000f106be7c805e04bba000685dbbd000880252c000540566e80020026188000c0803d03001340800a1a193c0056086fabb000080800c01f9780034,
  0x29e14001208000df08002a1014179001a0816c8b0009ac8018037c6400282b63d4005c0823671000ab48018afd93c00040b5e5400680804eb50003ec800c080235109826c803c08001cf009b6c804203d6d00190069c30035608007f7041314807e08cd22f00002881cc080062f043cb08050080033708004550117110016072cfc005a080adff0012908020064630007208c7cd9000034800a08001f7008e6880fe28061c00649c0ccc00c60c64080054080d577000c608036080e0f30005c4805c2bee5400a209084a300005880282126e8000204141c003621ab980010084000900013880120800c311faea4803c0800c7315b61c80020b1a22500000880cc080010d368020834808081050048b0846e03d8a4001647a378003608002e70a50cc8020081d07500114480dcd61244001208001b137bb4080360a99a4000c094f75900000c804e08000b502da20800808000d30644b08084,
  0x8013932479c8805008016330699b8801048de48012c15e16000fe102a4c001c08043ed022344815608000290800167a3cec10020297b8000120796ac0034b94ec4009c06a914002c05ad6c004e1d7e9800a608073bd00474c803e08017cb117b0083484981d002ac080085126313880cc082ed5d000080805a29e62400102fb074008a1befe8006208002e300f4c480164a07a800320be93c00060806d0f0048b880ca0c5f94013e08000c55b165880a208002bd2e343480541afd3c0026082f29f0006b0800a023694005a080151f00c258800c2293b000440800e1d0028e880b43939a0012a08ceec062a0c7968007208757450000fc807408094630010e480de680650000a1f269c000c080017f0a7eec8008080074501a414800a080008b08000bf069d210072080121d18e5a4808c08c3b40036080aaab0003b8804c08975230000608042,
  0x80628d0010cc80460800463050d48800208002690215a4801c080013d013fec802a031ff801684c897803200800ae70964e8801608006a32642ac801a32d9f800160283bc0012832818000c022890008c0801999072bf880480800373004ce8805408016e104ac8080043100080024080069d17cb5080fc242ef80050080003b0ed4b8800431689000263bf6bc00700814f3b001d6481b80800b2d00d12c801005dcb400360d8a98002c100003b3858508088049800012808032b701b53080468be4bc00320cf940001e0800a7f2b226c803a08008ad0028b0801a0800b8d0016cc80761355d0000608008290b76cc80720800fef0012008134080a937008a988064075b7000180676e000f608bc00900003c80083ba35c00fc080079f0059ec805a0801223008ea8807214d04402b6080060d0048d880ce0800329048b8c80c62c0780005211f5740012,
  0xcac7c006608005f3020c2080ee0803fbf01d43c80383d693c00d80826c1b00025481bc08028bd021f4c807e01e8f00060083ebc700023080460802db3031524803c0800067080019930cb05002a0802ae3009d98800c080003b0af5c080900355e0004207b234009c915c6c04c2083073f000120801e0cc4ec0014123b84002e0800b7b043560800824b690001208002bd74ffcc808208011a521103880080839f610000f8808e080521f00c33c80180800ed1001c2c804e080136d033ff0803e09863c003c05137c005404ac3c0154075a2c012e08468cd00005080120800f4f0048ec80885edb74007408158c5002314800c0800c5b0dce048006020870003c08005cf121148803c0815df7000b60800a2ca294008408f3dfd00003c800c36e2a4001a088bc800600806965003338810e08000c108002c502ed5500d202931800b208005fb02c5d4834a0800b03027f408028080050b72ab908056,
  0x800d8716f71c806802af1400c603b470016c0801d1b00244880ec0361a000be08506ab00029481020801343000ea080500800e59056e4081a808010030de6f081e6080089f240bac801a130990001c05b63800f801c68800662336440106080374f00063080600cd5f0001803db000038200d50001208003b303ebc4801608000c708002a10adac1002c0800acfb0a208801c08000ad029190800207b7e4009a0800377006918800208008150491ec802a0806fe301dde08088b89350006e2db224029e0800503133ab880020cbb4c008e0808cab0005e88050080ddf50003c8802a04d41c00c4029e8c0302080103f003e088168b6c2b800181dd358015a1256c40012080024b007980801e0804bbb01d49c8006080201b000b88803087ff48001202d7440020080052900ae148006080150502fa68800a09aa28100000c807422eb44006c0800fa100166480b4,
  0xdbec64000202b100003c01b638005a080dbf70003a480a80a8fd4006c08001851320ec8064080afa3001fd4807a080185500433080a00809d5b003ed081ec0800047080020b21fca901fa1be06c007c13089c008c2adcac00be0983e8026a0801a3f0d113c80445e2fdc00221efee80002043cf400126f27b00010080008908003a9087bd1000208032090076ac8018080f8c004008aad9100002480aa08001e707a5b880a20829ef300008c8012080006540a00080180b3d70003a0800301278814820a5830c802580807685017478802a0800af1018744801a08b84cb0000508004b904480054455760001a0804f9100443c801808096d1000524800c081e67f00026c804e3cab2801ce07a60c01660802a8b0118e080600803ec30091e0809e0800ae500178c8066022f78001c02aea0005c080189b009db88006091384000a08482800200800c310695a8802e,
  0x295b1c000c0800a31dc18e480a808001f70146a480a288f0e8001020a8e8003808008a5001d088010080040900ade88098187fe8033009c19fb0000088132d891dc005808050fb003e4c81980818b2900012c800e1d7a48000a6884dc004a342640025e06d1e400f408001c908003050363b5018c080017f00ee4480303015e4000823cc7400220327f0001409fffc300000880180866e7d000038800c080006d06ffe0801c089153d000048801e080042701ad84816209ee980380080006d080010f13dee9000c08061f1003d908048080485502020080881d08b0004a2c134c001c01c14c001e653ad800200839bbf00017880420b22f40016bdd008001408f3d5d00005082620800b65084c9c80ae08000e534d0d080cc080013732da08801439b45000240802af1035248806008009d90d8068801e083db5900008c809a02de5800a80800029bdb0888002854ad40010,
  0x21fdcc0048080194900322c802a0809521000e30805408b0280004081a99f0004e08014144a58038e7c9a640060080058f0ff96c8060080f7a50007a4831402e0ac0048c3b8e40078080151700329c80a0080694700bc4c8006080020b93d488807206612c00e6147ab800220815805000684802c080a15300046c8078b6278c00280860fe90001bc80026ec70800babf318c009008013370074b4807208007510747a0800a0e5bcc0002036128000c080359900fa70803a080dd530004ec806cad5d1c002c088067100005c803018a2f4000a022a88005408322f1000150809c0800da3002b98800c080035f0dc560822ecc3c9c01fe0801fbb0052f88140080762d0020a880d00808ad70126a8804a0846da1000184808e04b46800ec080769f016c6080301139c00004084b55d0000a8804808002f90bc2688026095a14004c8e389c001e024eb8016a,
  0x80df5b00039c80207c2e5400729427f0005241beb4000c0800871001f4481c40802327001c6c80360802b3d0005c080280c3930063008007b504f590807a0b70f4000a19ec780038063a88004ecec62c0036080f5db0005308042080411502dbfc805208007793db198801e0800d6904ef0c801e08023ad000690800208068e100310480161328400024081a165000258818608019fd000dd480320800049176fd88072268e3400040801f67007e84801a4004f80004080006d2ba0a080840803bd7000e88831a080d033000ebc8024080045d1ba1d48018080aced0004fc82da2ab568015e08033b90039c4804008003f500c8948006080013901ff5080680a282000540807e91000608809c080052719ce80810604e69c0054072e4c001e08000a70399f0805408031c30235f880920825baf00011c8040080775d01998c801807851c008c0a3eec00b2083d05b00007880020801ad700a1bc8030,
  0x8009eb01deec8044080008b1fe6a4801608000c52471b8808008813e5000028806c672a10000a2d8c1c001408009fd03953c80be02431802fa08025b1006f54800e080926b0017088018a805080034080006d08000a30aa9110008080686b002960803408e878006e147f940022082c41d000138806208f865f000044803a0803cc70079e0800c080a1ed00b208807808004b102b00881d408011450870f0829c080cfa90003b8808208005d10205ec807a0801835001180805a08000e3080010f0394f500461200c0006201a03c00060a070ef000010805ac43c2400360e7b5000ba01deb400fa08077810063a882540801945005b40804003ccc000080800b930137f0807608012310e2644801820c3c4007e08003a10bc3b8800e139b34005408692db00012480100801bbf0426b480183552fc0048083932900030c8002025c9000f0067ab00016080098507e4ec8018080060d002604803e0362180052,
  0x8106450002b080060849e5900010c802e15f9d800ce080089b954b9c816c08248e3000114835c0806ee90065fc81a2080405d0509b8809614754c00060800b4737380080060a3a8c900000c8012080007102c370800208002e31bd8948042080f3af00020880c60824d3100067480f008096a90014cc804808001b10afeec800a080011b012a9881d0019d18007207c88c009a080089f00318080088301d000e80806593006de0817408008ef3f7428804408001c901f8d080a009da10000c0806b95001968803c080fc41002160801a5bb9a400948782d400aa050db001d2081e2390001bc82040806ebd00300c817a086c88d000030801e0835ebd0002ac8038080327700056c800633597800300c425800167ad6cc002697f580007e03520400240800d03038fa4803cc8af6400161d21e80008081e4130002a8809617ef6c000c080011b07116484a20802f4b07290080560320d4001c,
  0x2f29402260800829020e80801e04863c002a08004b1753690800c0835a970006d8800208d78a300007c802408004070bb9cc80286889a400724e5ce800e60804ac30005ec803008062dd018454804e0801795007fd080040801aff01ab6880540801ce10272a08018085b2cd00003080121ecd14004808002e310c86c802a0bbd58001a080198105880480660801f85002a38800c0807c690001f0807808008cb0140e0804e05d85c00ee42d7b803ec0dccf003660ca81c00120801bc5014ce0801208480d30003ac805a080018d104b1880280800a7bb50c9880480806d39000288806082e9a80054080006708000b366b7c10048ac74f0001a0806719006f2c80943f225c00068fbb18001227fa8c001408090c1003e14804608001b700cc30803c0800a1f4fbc1880060801867002de4802a08000a324a248801e038cac005008000a71ccd84801e42748000160801945083dcc802413964400fe,
  0x1e342c000808005170090c4807c0d11840018069e1c0002081d55d000b90801643d7240002cbc620002408000e508002f5012d19000a082071d000384801e626f880078080007f80c4d8804808001eb08003b300d3f900440804e5f005500805208003c76f8acc8012081072900034880300801229007cc883b656b1ec00700804513002454804e08013af00ec1081c408000e3080042d02a4b9017ed9e8ac030006e51400020801183006b188006080908b0120ec801ed7b7e00018084216d0003b08030073ff0003a664254001a080038f007408800a033d8c001e08033070294d8801a08121d9000dfc8028080307d0022ec803e8e655800120ae1dc000a0801fa503af2080b6080428300220c806a08009eb009960804a08001cd1a3fe480c613c90004920b76c4003408127c90000e480740bae0c000a08014a10010f8803808155290001a880040800481068400801e0852ed90002dc8032207620014a,
  0x1a8980002c29b4780054080bc1d001a80801c066fa800200801253018ab8804c06fed000320818c710000ac801810462401841ca64c0032080038b0e64b0805a0a0d9c70000148306080a63d00067084ec019e5800046c693000060a0146f00000c80780800fb301481480963347b8001805c1a8003c080002908000c73e7001005c08004cd02a2388046080248507b87c800808012b30584ec801608a480001e0407f400440800119199364801604a970005a0800281b9ff648036084c02100003080060801f7b01b684800808028030b0a34801e020308000408a330008004beb0001c01cc380006080232f06ee44803c080cf7d000984806c080008308003fb0246850120105cfc00140871555000064804602a288004e7ee73c0024077454000608000ad08000ef0e6e390008080a8fd008f38804614df24010414362c007005dffc0032080266901c9308052,
  0x4e690000808046d501bbc080840e04b8003a0896f2f00003c801203f720000c0309a8002a027654000c08044d70021e4806e08000d3044bc08010080002f08001c940452101040810f3300020880ae16c804020802129400ba080018500a84880480803cf7028c9880241ced200050080e9330002c0805e2b73dc00de01daa8007e080024b03492c801412406c011228e000000e0800af3005e84805a039fb000f4039ac8030003fc780068080351d012cf880ba0800125080017f05cced003c0b3d1c000c09be0c0012080078d0205d08034082af590007688060825fa800560a390c00760804121007b9080c008077b9000bd080260bfd003000004803c0312bc005a380ae800243f4750002a0800655009ac480040800cf706396c80240800f5902781c80b60800bcb00254080104ff32000500802c35008080800410bca800f80357280004,
  0x254680036080260f000e54802208005fb030678809608005db02d2f4800c0804a230060cc8162098cd00060087fa4b0000f0800e0800f5311737c801015bae4006c080bbc900044480062f4b70009208003979388ac80ee08000a721f69081b803c4a0040c08001bbc4e31881e60c0e04000e0802a65000b60809a0e02bc0020c1a584002a05cd58005a34b274002a0d43900058080008b0b9e2080260802033146be4800a0800329537000808608011c303b6248030081cdcb00007c80160c42d8003032bed80006080b43d00426c8078104cac0014080064d01cc9c8054080049d0b74f480a20805a670015c8801c0804b130027c0809812a7b00420080007f08001df0967d1010208033a1002a5c821608adb0d00002080f608006c502b4ec80360800b6f009de880104380a8000601bf2400a8080215f0019bc802a08212a100085880360805eb70012cc80f608022bd05fb20804e0b1264005a,
  0x800ef901c3d4807e070578011c66923005da0801d3f10d40c8014080130d007b5c801608005110179e88038080035f14f4088042080246b0878cc80220802cef0b8770802a08033ad0664a4809008026d5098b44807404559c0022080d315000db0800808002957407a0808e087a0ab00014480265b2c58004e08019cf06a1bc8034080158f0201e4803c080009d08001071cff8d00389f4774009a080b50f000d6880200816f69000458806a080015b01fdc4802608000f1010fe880820800427009f3c805cd2797c00120800d8538c4c880600846c4f0000388136080184304fbe48152286f48003a036e340018021a4402e403e2540324080569b0021f480660800959089f0880e4080013d0763c0800c0915cdb0000288016080003d080004f065cf5006605aab000086300e000106340800014408038002808007570df998801e08001cf00e25c800608006d300e940800e45076c0016d13c88009808002f53b88688030,
  0x24f1e8006c08034630076c0801e0eb654000c209b840016083f16d0000c08030080ada50062a08012080a4d1003c3c80d22988a80054080150b11cc10801e68fb2c001e081a2f3000288800608004b10239c4801e0800f175fe65080f81d3a40001008043eb001920809c0800b2d075198800c08162b3000630805a08001b70267cc804407d29402ac0807f8d006e5c802e080ad3f0001e081560b19b4012e019fe803ba0804d83000c3480960b2f28006a0ae0540012505440000c080031d063318806221517c001e0801a4d008c38801c4e291000025d9064003a2c6118001e0809ef50031748018080033500ed84801e055a700008142f40001e1d7ba4002e080021dc72858800c10002f908d2708048080049d5b878080920801cf3020e4c81540e13cc002a080160701e5a0805408001e7018bb8802c371d200060080016700fce08064081689d001de8808a,
  0x22fce400240806317008714801e08001510442008012080098900515c801801a6fc00240f40fc00340805a01000294803c02c2a40030081d06b001aac85880800dff00a1ac8168100099b00900c802618177800580805dd30116e880fe08021c704ce2c80c608002c501774080a0c388800006976d4c00a24c9d70006208021850068b480160800d550012c080840801c811989488026110b0c00400358bc0012096af800264a8e7c000c083adad000554803c08044fb00286c800c16cd3c00120a3d30000601edf4005408055ed00077c8030080268f033f7c811a0803ebd001fa884b0080044f41e6a8822e080281300303480220801ff30056e880360800761079ca4802a080005908f68880180804807000eb8808c082d733000a608024080029500d8688034038f70000c08004690377e8801402a1300004080064d032328804850a348000c92cdc000060845f7d0000cc800e,
  0x80010757c90080540800509012f18802a0818bef000da4800e08032ed012a88801809ebb8004e274cb4005a080243d000c58808452ee60006cd14728001206bf1400460961c8000206f0f4002808022910805d480860805f6300c65880cc03c760025235b01c039008002cf06ed4c801074502c002c711dc4003611a0c8000404bf90002a08003fd0cc06c8036316ef0005c089cd8003a08003b30b77bc800e0937be100003880b27dcb5c01b898a65c006cdaa9ac0016082a7c30002d0801228629c00140800aed021f648010080245f001bb480189e0f64005403d56c00de019dd001c8100007f11a6c0806ca83a08012208025cf0024ec832e08010bb018fa8801208077350007bc805013c0f400520803127000ea08008086dd0002a6bba3c002e08002dd08004cd00f2a1000604407c000805d16c00c0,
  0xb1018004e0c4b9c001a019dc800367385cc00480ef4a400122e3d6800243e89000010080300100576080080803307001010802475fe38004616ac64003e08003df18bc80813e08025f7000694816c08907c0020c19a2c002483de5c004604b708023a019f1401705660b4023e12f55800240800e9b005d00801a196bdc009a081cfdb000e288032080503500088c815047830c00108add4c0012080016100ba308014051ad8007ebe9514006a080078d0decd88068080051b092ae8806a0c786c01560984139000018804404da8000187332700054045578004601d5a4003c08065ff000444800622045800542353b000ba0800c0b04cb3c8026080015108001f3019b7102440800101496ab880c80802c870055a88166080030100a71c8032c53de8001c0800b1107e210804208019b100231c8216,
  0x80a7bf0061ec81dc0802e1f0010b4802408017270649248022101988000e08013f31719648064080033514f1e4802a28f6e0001e080e98f00021c80080800bdd887e8480103a1004019807b1bc01160862225000028802203c53400323a643000304e8530007008001cf8c3fd0822a08008a5038c74808e08001d329a180822e0820a3b00159c817408000bf01f0a48020795aac00460800a75617a30801e49c374000202da300042021e6c005439b95c005abc4470001c19e91800660807e71000354800e0805f35003850800c10e0c8001c08298c3000060805c0800e5d001a6880b4033040017e080089f57672c803e08015c5255298807e4282cc002808002cf080042d00666d008a080062f04048880540440400060054a80003e04991c007c08008ad002c64801802e29c006e073c00000c14dae804cc240c900174080e4d30003488018,
  0x8096cb0012c0803c08038ff02d3488014034b20007022fd400038019cf0002801e900003c39e41800182631180012083a8610004ec801201eb10005055045000360800871285fec803a08000fb100590803e43f564006a0800029080008b206c4100180811b15004110810e10ff4400fc01d43c0194082dc550000948420080134f004aa48010080b44300029480142b3bbc00480804f4900032c804607f11000426cf3240024080170f03d32c802608cdfd9000038802e02ecbc01be0810b550005c0816e080107b00170c80c00818cfb0000c4801c0809bbd0004ec8018768bc400120ad3580060080040f56e5188020080044f0674f880520805f09003a14802a08006d902e6e080d268c73c00121bcc78001e080312d01c4c48060163cec002c04477c00ca1c7d30001e7813bc003608000e50152888090080358f00379881a602fa8c0040,
  0x964bf0003e0807a5700fbb480462537b800060800c83004044801e08008c30024c080aa0801b05000ed482949bff4402800800f07001ddc806e0809f3700035880465b34c4000e4e25c0000c08006fd00bc78802ec69c9c000c2b425c001203ae30004e13d00400540314c4008008005db2b7e4c8046082c999000b40802c5dfc8800b85eab68006e08023d506596c8046080166f00a6b0801a0803b03069ecc8078080037333de1481200800067154aec802a966c88002809673b300001880740235a0000a0800be1002e2c801e0575d0002a14d7a4008c0800829053fe4862420f414000a0e47f8001a080061700cb0c806602d5f800520835d1f00078c8050080b34500014c801c019d7c01a01f4d8c000405c46c000808006a302586480464f9ea80018090a980060020c880012079d34001a08722650000e08010,
  0x556200074080074b002078803c08000e508003d7017901006c080003d03bca880b2186f3c0476080074f003b788046081473d0000cc806c080041b0b19cc809e0800f47001a9880100807bef00ea188014080079d0d85b080420b9f8c00fa0d1f88000803c92800180832fed0001a8804603f3e400da0804f91000488825c290ac0000e04279c0022080326b018d2080242cb60800060805e4500be7480140dfe74003c080023300ef6c801208025bd011038810c130dd000448a2018002a08003fb016d3c802808004810080ac8002080095f013b80800c5a31e80078080d837000808805809bbc8004208005e70324cc804a0804613002fb0800c0d81280040151ea8003c7421a00072035fdc006e11e4e0001c0890b6b000078804a0a5dc400e40805d6500089c8048080368b00d9ac80cc08045130443e4816c0844c290000fc821e0806b59002bd0809608077410001fc806a,
  0x9ddbb900000c802408006f1006bf4801a0801051049258805808001c1010ae8807e08001cd06414c800c08008ef00b2d4807a022af0011ed316c4003c0808e15000ef482ca68fa78006e34397c000a080019927037880620f157c001c07bb94004846727400b60800ad901ee0083fa0803215014064806e139250004808f429100002080060806e810104bc80840304940030081538b00020c80240800f4f00130480460c1f080068066ae80024267c40001094b7e000a208041e7011afc803c08b546b0000248020081b713001ef4801815ea34002e0801615000f1883ec08584ff000040800a0c2124005a02806800600716b800860800509049d448016100000d100001178f001004e08006a30049bc8020064c6c00580801ebb075b1c83a2080e02d00045080420804357038b8c801a22e27800120805761012c948042080134508753080220802d8900195c803e0800443013f108058,
  0x800463025c5883b470000029d2da8c05e0801a0500093c801a0280f0001e080043f1acffc801c08002cf12bb2c80020dc6b800460803037055bcc80c60801723004c8080500aeb6000160801c8b002bd4802a4e3120000808010f301d290803a9a36740038132104001c080008b3dbc3c805008ce537000044806008151630022ac803408008f5007c7480120802e07048f7882b208013452a8844801e0800c110218e8805a08079f3000e7c801403bbc40060080052906da5480be2b09b002e20800dc72d5f3480322019c8030008008bd00b2e880a0439ba800320800ae576b68c800c0e9f7400760800a570030c080b64d7544001202cdd0000c0801e17003e4880482532b8000a0a2f64500000c8032d3fb700024080bd950010b88054080095500d3a08054051598000625e0ac003013959400664133c0004e09b90c003a7422f000440802f6f0009688022,
  0x6099f0008a0802fcf0063fc801e0804aed000e4080240800265966d68801a0805dc1000e5c84ce024548001208003cb546e5c800a08013df01641080c60814b790000b4805c0814c750000bc81b6080a907001f40805a0800a7f00e9d480fc02293c0012218810004008004430307b0800e2eb1b4001071d7a40012081a66b000c9080b0080071f018cd0801808008bf09e0808006ab045400521b3ff0002a08000471b8b14806608005a708005b3003511000602970c004808533cb00018c80ba0831429000060802408003cb0c0798883a10000ad1e48e4801808013bb0033fc802c080370100055c8010080504700033c8026080e1ad0015b0803a080033d2f4d74802c080425b039b248024043c4c0018b958dc00180805a3b00052c805e0803d73004d40803816e4d001360808a4100732c8018022a1c001ed7b4e800380a2ff4b000008800608012410076c48042080001f080003b514209005410000710f8870819608000112740d4821e,
  0x800925002618800a0803f3d0058ec805a061d10007e02a50400742144cc000a19bd38000c0800223086a008024270708002a08096d300d8cc8078085560d00003c805003500c01921693f0007e0801a7b08a8d4827008030e5002f14800c06670c0024252434003a080065b229e0080065dc5ac001208797c300009080d2080064d01437c800808038570077ec803434059c007a3ec44003de0804efb000814805ec9d81800600398b80006035e44001408210a100067c804601e9d8007208032350243cc803c080547102343c803608017b3003900800c904f98009e08001bb0800599016d85001e083a83700053080a60800a1303d854813a052ab000f05a68f000220373ec00080801d7b092464801208178910002c8801603a944007a080010108002590134690034080040f01e150803812c46000ac549af80038080174105547880160211ec00ae,
  0x800c5b003700803a0806fbb0043ec800e30ce90008410872802920800c839463d480b60805f09000f08802408020ff000af08018c35920004008006110184e0800c0826c7b000258801807ccc80006080016f0603248018082d27d000054800e08008156d814082520800b11002b1c8190083ba1d000054804408019fd087f1480580805e2d0011048024052fa40008d6067c001608000e908001a50162c101f808003770494708320080e58500619080d80801855022de0805e0860f070001bc800c0800c0708846480025aa5880058157368000e0803c1f000484806a080db23007968806e5ca63400220581b80044080229f00164080100800083579de0807a05c864014208079b10040f8801274c994000817764401ce019ca801d408003a9029c50839a080008b08000b3040e0d00260832cef000610801008015250018f080127d39ac004201ab38004808225890001688012080680300f7a4803c09329fb00000c8032,
  0x802b99005b80800646b8c40014311a1400d60846600026292a44001262fe30000408011fb002ad880780800c2f0c91c882f4080fb0f0002d0827e0801ec500b78c813ca6161c00360805fe7008670805c1effc800180c3d18012a080b7cb00a34480c0080312700068480240800241098f1c803e0800097080036d09bf310010142110005c080565f01d8a8801208004c70ccfa4804205c0b000584812c0006e15ca0400d28b75c000e2086b9e7000024802c08025cd00250c81e6080a5c1004018828e19930c01d80802195034a34803001fecc005a085f080002080047f05c0ec80220806661000f90801a10e43400040800eb702802c801a7210400022068ebc00426564a8002c0803f8b003ee0840008002ab00cea08032080038b0109c4802a4dac6800f408432d7000300818008000f1011a00802408d686b000018803808039a100252880220b844c0002,
  0x80059901b950801c08004a302bc688030080110b0bdc18815c08009f703ace084a616120c001034782c00300802b690046bc80120806427006270806608020c30029dc804406a48c00c601aa50018a08b14c0104092adc002aa164a00022923964008608016130022908076082ba810003848068088294001c080421f003cfc805a08ea88003e0804b3b00136c805e08008cb0049b0800c080092f001f6880965aeb8c000e04dbd000600822b67000190809a0800065a65e94807e438960018e08008ef003dc4857a0800d1301e870800e2fdacc000665010800160a8c6c00120800139013f38800805d5780088100001f6ff7088014784b1000282d180000680801d35002ff080160808be1000744803608008690044b8801e26f9c4006867f9cc0006172b800114029e280016034a640044080a1c300058c803408009f5003b6480de,
  0x81de21000bf4805c080058f00778c804608009d90c7950800208002cf00ae2c80100dd16c00181800011374afc80aa037bf80060076778006603148c001c0b66340032080001d0bbc60807c0a8e8800246172e00014026f980012206ec40010043ee4007850306400320810ab9000fe080780772d0068a0801c451dcb4c80f601c310002203fd44000c0807dbd000474806e0666e80052855d14006c080010733d614800811b2f40028b25294003c080005905da14803e0801ea1012e088012080329f089f2c8028094be4007e080002f177d38801a0803775002fe4801c0800313016b24805c1189c4001c3216b400369366f00048019fe0000e0585dc0022080059502a9c0805c0b2af8002e080085d006f54800e122b30000a080553900a4f480360b7690000c0800d3f355f988090bcd7080014,
  0x80007108003730efb01015c080134500ed88805e08006d302229c8206034580001805687000281b270000440807e35000bc8804c040da001740806f8300b838811a08000c702451c8020362dac00fa0800b2d0029d0800e08040eb00320c807c03db54007a0ad3c0b000008816604fc5c008036e3cc00300bb07c00040a491eb00000c804208007570072f080c268752400c608046cf000640830406aed8001a53264c001608000e903649880863f2a1c000a09c1b09000018804a080006d1cc8448054088aed700001c80c40865fed000054800e0800fd3001378808a08ee95100001481863da6f8000a080de8300021c803620c058004208000495e8594800e0802e7900375880e2080729b00092481260806d3f016db880aa0800a390060ac809c080004704009c80765628300024088076d0000d8800e080042705ef0c81c61762200246080060788c56c8150,
]

theorem S0 : RSFrame.seg 52065224000000 52065224997764 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100115151410514555414450104554414015151454055544514514504104450014554110410405410114404515550011411510144454010500100155055514515004540410514550550551555555515551555515415555514514555555145555515511555555515555515515555551555555514455555554555554555455514555555515551555555554155455555555515555551515555555555555455555555515515555555515554555554555415555514555555555554555555555455555550555555555555515554555514555555555555555515555555555455555555555551555555555555555555555555455515515555555555555555555555555555555555555555515555555555551555555555555555555515555555555555555555555555555515555551555455555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065223991808 0x0 D0 7593 = true := by decide +kernel

theorem F : RSFrame.finOK 52065224000000 52065225000000 52065224997764 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510410400404110510114100115151410514555414450104554414015151454055544514514504104450014554110410405410114404515550011411510144454010500100155055514515004540410514550550551555555515551555515415555514514555555145555515511555555515555515515555551555555514455555554555554555455514555555515551555555554155455555555515555551515555555555555455555555515515555555515554555554555415555514555555555554555555555455555550555555555555515554555514555555555555555515555555555455555555555551555555555555555555555555455515515555555555555555555555555555555555555555515555555555551555555555555555555515555555555555555555555555555515555551555455555555555555555555555554554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065224 * 1000000 ≤ n → n < 52065225 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065224000000 52065223991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065224 <= b) (hhi : b < 52065225) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065224 52065225 RSData.cov b hb hlo hhi
