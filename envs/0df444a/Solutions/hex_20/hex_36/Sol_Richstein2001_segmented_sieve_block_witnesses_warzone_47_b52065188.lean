-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_47_b52065188
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:37:21.551103+00:00
-- url     : https://prove2.me/submissions/2d0fe551-4ce4-4a9e-997e-eea47adaaf20

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065188. Every even n in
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
  0x807cf7002394806e080457f01c670824a080ddcb000c2480b629bdf0000a083ff5300003c802608210c70001f08088080038f095e80802ca8e2b80018080085f050c98802e08000e940605c803e0496600004080001108001511c7a490006a97f7c0030080bcb70001d4803c08004a3064c2c801e08002dd0308888024080022d207db08024043f0801b83aca78014408000b5062f5084320806d7b013b94805427047c0064c9101400120800e5d14c4188026080068303160c8016061800004e045954001a080134f004850801c3800003da1bf8c008080d4e1007558800c08033fd004550804c0814cff0006d880060800be10086ac8026080009d07e0208100381660003c080d5670065e8800c08000bf08001b7038131002a0813f870000cc8044080d6c7000e9c800a080300d04362080120815ef900093c804a037bf8001c08000fb08001a5022831010808a96000180806965000e70802008071fb00587080340501a8003008002a50402189618,
  0x8006110196f0802a080083f021d7c80180801b4f006a34808a080018502fd8880060837a8900004c809a2ae4480002080131900221c804c08049370003fc804e18db6000365b107c000c0a3164001e0800bfb0078608006080004908000b303cbf500a81a1f9c004808018f5176ed48014119c5c0016080015d1cd0a0802a080062b10860c801e40000035785b080380800241176560800408d8983000018812008008e95bfb788200080017b01845883344f4490028808e378f000060807a0804b3b00036480a6180001310ffe080200814a350007a0800c0801709001a7880a00805dd301582880180800257122e68809608036af00090c8024034194001a0801997023e10803608005bf003b1480100e0b8c0014213c5c00482c317c008a0801aad0ba338801c142ce000c80800b93035d70805408009eb003ad8808a0800107605a7c803a08017bf019c2080f003edc0006620432400d2080025f005eb081160805bc9001594816c,
  0x40544007e0800139080025102cbf1001808030ef023e00800a042a8c001263064800060800ad9062a3c80140dbfa400247446dc00420ad458000a08148a90016bc803608019c7000a0880b014fac8019c1694d0026a0800e270c3d5c800c1fb8ac0056038a58008e0826ebd0001a482281bc4a401740800ceb00d98c8026080030101f7d88024019d30001808008cb02a700802a6cb314003608013670037c08010994e600006035bec00500869473000064806615cec80334080019906fe40803c03a2a8000205b36c002408001d308008ad0089450012082998f000db880420804e8b0020ec80d662bcf80078080356f01c308825e58af7c01b203f788003418ed90006e080014b011a1c80040802d89001164803001d6ac002608100e1000aa0804608014751dec8c802c08003f501c7cc8036d25e70007001fb30003c08014450017e88044,
  0xbffc4002008073e70033ec804e2150b000dc1e9b88000c0f3960006c03f7380026d7c15c0046085e3f70000f0801808004090471c08036080b38700ac5c800e22fc88001c37cf800098081ba0f0007908034032e9803bc080e33b00235082340fdb6802d60807705000514808a9385880004080a4c5000240805a0c930c007e10a610001a3f3cf4001c0387cc001408003fb00d51c802e98406000c801a2f00004a366080012080fbb7000a8c8002080fb3f0001a0802a084884000a08003591e8cb8803c08000ad01bf0080240b371800b41a31f001103d41100850080d03d007ad080328da9b4001e100000bc2821080481bf5e0000a08014b730558c800c04458c00084e115c004c40e9cc0002ce894800460d82ac004e0803e870106e0800603bcc4000e6109d80006,
  0x13a5bc0006080da29006438807e65c304004e9beda0005003ecc00052038b440020846634000602ed30004003dbf00026080015d01ad4c8046080099b002aa8803c0800a49011d00800808402010000b08024089370f0000688018080b1110002c880a205260c016607c87805fc080008304c45081124b8a24002c0755d400041af94c00060882ab3000060802008006170189208036069c8c00be0c09a8007808e8aa500001880540804db3001920808c080035914f24880ae080070977b8ec801c080022d05e1dc802025406c002a08009711428e0802e08005db00d50c801405701c00c604fc300036a1c0bc006a080240500597080b008002c50393b081fe0df5ec02f2080009d080016f1e6751000e08012d100485c8028143844009e8d6d78005a08019b50109b4814a5ebe60001c5ce308008c08019db0013d080160801b9100e0c4800c,
  0x80052f15415080ee0800125080026508468500200803d6f0232f4800c08011a10042ac804c0802bf900e22c80a2038fa0001ea06e6c00600f1b2400060804229004728808a08002a5088fd4802a08046d3005f10801a080d2e900238c801e334f000034087be4500004880382425d80066080420703c58c800a59332800840c6cc000c608052130003fc833e081a7f100066880943774f002c608d248500001c804229ab00000608008dd69292c801e080732100039880b80800f290028f880240800a210cb700800c1479a8001e080014b11aa8c800208015110028a8802e0848f0700003c800e2917900012080646701e0c4804223c8b8005e0801a2f001bb48060080022338ced4800e085e74700007080a0080162519a070802a0ca914003008001a507979480e601d930010c080031d048a08838c6d3100034208014a10eb7b4804e68042000165b38540012c1cf500030092b17f0000308096,
  0x98828500002880700439c800da08002e700dbc4818015b09c02582af9dc007c0812aff0008dc804a136df800160800f9500924c80240803aa501dfc4803601b4980030419148008c0806a2b000890803c080cd9300026880ca04dba4000e03c03800221a1084006e0800c830c58d8804c08012230024f080f607fb6c02100800293007f5c801a0804847001930802211454c0048080092f038afc800803d6b400d83dd5e4004608011c303aad08194037e98003014f6680028080768b000348802a0800dd514b4348042080077900792080480819f330000f080205a1f10002a0801aa700347c806008020e300457480340800b2d005934808c08006fd2dd4a4804236e73800280880380014080035b12a300821c080022300e668807208005a709e8e480121ce940003401b01800300800329005118806241c85400fc0800d8d05263481260a7f500300,
  0x819c3d001b78800e01d5f4003ca359ac00040801fe102d51c8002080361103489880060803fcd0097048048082de75000134800608187ed000b30807808009f704520080640806443007fc8820408003730408f08042080184905d1ec800873222c000c080070900256c804e01f318008208018d9000a2c804a08004cf24be30808a0456dc0058a5dc4400cc080067f0197dc809608006d9008ce881ce080031d016cbc8366080062f05b9e0807e08025cf01d22c80143b890400361dea90008a080142f001244801e08004c707298080280329d0002621802c00e40cb1a4001e0803215007d608018bd2a50000606402400180804eb30203ec8046034c9800122be774003e0802f4103b55882260800283006564802608005d5370c308022080003b76d5d480380e0204002808351710001a480140801091004a9c813054d2840026080011b00f8a8800c075040001008016c3022ce08014,
  0x85597b00003c8188401eb400fa080258d08ea2880a204959c006c08003e50ab2dc80380800617002744804619527000060281dc008672660800062bfdb40096024a00004008100b50001808068080dfd50002508060080125f02bc7080fc0800049035408802201a5ec00360800515124bd880320fb8b4025208060f5000ec082e2286d9c005808000c1193f4480500f467c00fcc86c5c005a205a8000ac0800097094968805c09ea4a70000108190080011501b4508012049fbc001e111f9000020a5fd40012032038002e116f7c001a0801619027a78801c080013d00e400809c081215d002028805402bce0001208347d1000384802a0800ffd046008800808002c500b6088004bf8890001e08021e900fc0c827c0833fb500021c850ad1b578009e0b93a40018022b2c0012080993100110880181adc08001e0801b550e311c800a,
  0x5a918c00300803a1f0004bc802a0895f800a80800b2300373881d6040d5400a2ccd0a8007c08183d90001808050080011511276080060832387000064804633097800122e2a4400600811a4f00063c81e808075eb00097c80ca080f547000300836c36a5d8003e080265907570480060807bd3001ee08034080005908000e502ed8900201468b80078080006b0d5b188196081816d00153c807208027c1000eb88020080d033001ee8802e0805e1b0025bc80480739d400b008016eb0238b480880800dfd4173e481089a4acc0002374ee800be08012fd056d9c8080226364006a73f4b8001e06882c012608008c3003030805608005ab1c517c80420305c0003c08070750114b8817a0804e4f00e1a48046da3f280020149c6801ea3f67a401a60214d8000a492ad40056080160704aed880160800cc72f27f4803e080a22300248080fa080009728fb84820649b380000a,
  0x800a5796076880360efa0c003c08001f723423480184cf9a40008081244f00017c80347788840074080bedb00065c801007aba4008608018b3000ba880a60656c40114080002508005f311a7ed003e3261380082080092f00302480021607c0009c3b1118002a33b014016e08103a3000c68825808bfecf000038809c26fff0002408006b900219880640802a65023be08020022360001008670000180802ea3018b10806c08004a31b65e880e408003fb471b1082b408009f501f6588028074dd80062084f65100004c801007dc34026c4303ac001c43f20c001208002c500762080480f95d0008a0800f6b00954c802a0838d6b0001f8809e08de29500001481cc0faf1400f87fb16c001620f8c8003e023f5c002a080197900405880100801b730009d880260810a830001b480061256500036019d54004208000c108001e705eac1001c0cf7c8004e,
  0x7d4b4002408031db007cec802626930800540800a13003790800a1edddc0032671b4800463d9e3c00140803437001534803a080110b00bc70802a08201b30001bc812002d8ac00080800035080015b04918d00428d0d28016c14b2f003740800337009a58835e0800ddb039534806e08001eb0800283063891005e3ac434000e01aac8002a08001f710ea0c8028d0d0940030a81b9c002a0802983000ba080080804b590029308024080177719ac4880163a776c003e0802077016be08058080267b002850800e0bde1ff000004810008002e7005a3c800e091e7e9000038800404df70005a2d9504005c4e57dc000c06318400600807577000d3c804208002ef00942880060323fc00341f48a4000608026c900be988584034ee0038e263bbc00981b518c001e0c6148001e080349d0764548064080241707acac800c08007eb53d86480500263140082,
  0x802fab014b8c80420802dd306a7a080140843ecb000088802a080125f024004808208025b10032a08026083295f0000ac80220270f0014a0800c9d71b8b480f208371d50005d8806c2999800082080890b0002648084080259d0be2cc801a0800137380540801811401000e408004bd1412a8815008018772306c8802e43cc5c008a0802d89014088800c0800a990d8ba0802643f784001c08021fb0ad19c814a080254f005988805c699190001e19e20c001c08051d3009f24802c03542c003a0801c8b012c308014080b26d004258817e080239501c2848092080b5690001b88070081e64d0000d88140125678004c0800137030e7080560732ac0270083c9fd00009483d8080582700210480160835adf000138808a088dfdd00002480129d3f500018080010100f900802608006792a16ac801008001390104348048080014b0123548036023f880036080281b04710c801a0801471000e98800408049b503b4f0803808001a3108080800a,
  0x802c87004b9c802a08036af000a2080ce0800527119324801e0806c77000898804808667430000f8808408023b10012508040080050305931081e6080215b001e84826a45825000441c8d88000a11e73400961b9a680186081538b00272480fe030a40002808000c701d9108044080b9ef000e6880a208010a539cddc8196080668b0034f880140800c770014f0807808006790240e08012c1a3ec007270ce8800640eca30016806174000060800359008a54805016778c004802cdbc00160801d7b03ade880140800dcd00dbd08046080276d000804807a080006708000d308f95140ee11588400fc0820af50000fc839e035020001c08007bb001f3880784a2d58002a0828ca9000a8c8014080015b01866480482209e400300800f0b191dec803008e8ec01ae08842b3000030802a8a86940044617fe400780809a4b0001b4800a080c221000930829608004c140928c805408cd60f00005c801c,
  0x8021af00a85c805e0acec0003c941b3800a82d7278000204a674000415017400200800f4d5ae3e4802208001d301d328800e020fec012608041ef003c8080f60ff854014e22cfc8005608009551a711c80c008033730024f4800a0819db300115880360dd7b4003608003fd04d0a0801e08015670f16d480180801273000e1c804208ac8c500009080240800eef0013688014080289f002780800622abb4005e61990806f20818ead0019c4801008003c72d3dd4800c0dfd04000808021f50038b48024039d3400580e529c009201a5d0000ab5434c00cc08005e700915c803e06f35800f40811695000ba0805a09faca100000c81a4453f8400142755840022c3c7f8005c16bec000180801433018590800603ea0400300802b69001abc80241bb92c000408140110005f48056080042503e13880101c82b80050032b78003a,
  0x80003521f9f0800e091827700001c80069bd4e800c05dc75800be08000d3080096b0122dd006c081e7c003e080c4b7004268815408001d303ac5084143a6968013403a1e000302de24000164080b400060800b1501834880740802ff500116080120801297005e0c8016026df000080575c0001e1071bc000a08013af00a8f08014080019100ea28806c08003fb00e8d080780a82000046d099a4004e9fae78005002b988015a08009c74aac6c825e2d9a38006c60453000200e74f0002a080b11d005f84804e0f49c0000a08013812e926c80260336e000220800e9b08e1dc80f809937c0046cc0ba0003608000ad094c4480d808092c300c24c81e8c65744000602dbf800d208012b501e02c80060cf1e8000c0813ba30026e0803402d228009206b0e400400a65e40042083eddd0000f08066b627940044,
  0x80059503bd20800608016b502191c80720a297001ea0821d790014c4814a08fed89000018800e8378ec005e607a10004408115070021e8800c080035577081080060e6a04000a08021d7016650801a1247cc008a01a9a8004854a7a8000402d390007a62906c00300800665003344800abdd15800ae0803a79000bac81b0153c2400180800337007dac804808622d900003c804a0862ecf00006880e43161f0010032d2d00110080252700cdf0808a0818c010001848060045b24003a0800d81017478816a080075700700c8072080fca7000c50842008009ef017710801c2199d8001e080103d001d64802418a37400e008014d50029fc8042080b6ef0070f08040434790004e100125300918c800e082557300006880400804d51000408801e080032b227ae4800c08001f366ecac808a0811351003ff0814c082d9800346aedb0001208009eb002b5c80302e2b34001e,
  0x1863a400600806943002fa4801608009d9036fd8802c23e3f000464fab44001a135290007208b77a900001c8082080eabb0032e8803801ef280028080077362eb48801208000a72a1bcc805a0a7c70000e16771c001c026f3400860809c6500017080b208010a302276480f0080ce7d0005f4832608013bb0321a0849e0817267000d0c801c080f7b100606c803e080042d0bf810801c0825d8000e025024004c90677400740ad89c009408003b902168480020800f2901fd50801008000530800337030571001e080b3e10017ac800e0803497000cb880065a44fc002808613c0008081d07b0000ac80360fc8e000e808cdad100003080060803d7501c764804e20af78009209155c002e1225c8003c0817e430002d0804a369d4c002e1c11000072084a1e300006c8050080274d041ecc81b42cc34c0126089ed550000d881200800acf051ee8826a3b1b7c004a,
  0x10bd7c002e0800139080059f00edd9000801ea58001c080078baaf640803e03bb2400780819c5b00009480240800d1f002e6480a6080a6f70096c081e0067b000012057f0c002a080959b0034988008772508001e09809c00decaf780010e227b9c0544080006108001250d383d003c0860b1d0000cc801e0efb980024080421f02c460800e080808d000db4801c08004ff1e056480260800313285740800416dec800ce068e64009c30719c001e3c86c8003c12bed0000a0564fc0018155f4c010e08000c701f890802a08cfeb100003c80da59b8f80088929ec80012080051706fc9c800610c3f8006008038e1000c4880240564000014080163903225880940800c950dc0b080200527b0011811ae40004e080047f00a134812e0800577004cb8800a20f90400483de2f4002ad12290000e0cc41c004208195130002f0804e,
  0x100e4c011408106750036c4812432cbec00f00a50a9b00000c800808014b108b98480f40819a6f0003b48018361ecc000608010871fe330806e054ba4004032988c01f808008bf0027cc80920816d350003a080607e5a20003c042268004c080010f0197d082f608192b30000ec82460bfe780022605f34001208004491a5bf0801a26e9c4000c0800283009fec800c7392bc00a00833ba70002ac805c0801733247e74803a08001f30a12e080240801079003dc8800619d6f4003c080c3010003cc801808024fb01239c804802a8dc003c19b9b4003601a5b00038080033b64d980822e081480f00040c806491452c03e00803c17000fdc80fa2506980020351e0800be0800e350010d480200800d8d033a1c80a8080096b00d7cc80de080bf87009da0801c0801b31013de8801e08ccf7300005480920800dab076208802e080549d0013448096080007f024a8080084a32f00006,
  0x74ac4001e080015181e9208042d92d9c0006055e10003c080b76d005b18801608001fd69af5c807eba51f000480804f3f0014a080e4079c38002c090a07d000040804802227000060800ae501cc3c80580c4e840038cac4bc004e108e1800061ff7740084080159b007cc4802a082d99500010081c8269f9002aa0800b6f47edac803e08005110a736081243e9058001857f318007408033350004c080226cb4e4000c100001f0c914481c406d0b400886b8df4002c0800fad03304c8070036954002c5cf14c00345ed79c00180a379d900000c8072083d6f70000c0803e66eeb400c608010c11cf1c8802a9484dc00d008000d301c104801a08008510b2e50803a01eef4015e0800517007820810c0be758033e08001f7080050b00eca500a808031db000db4800a192d68001a1c738c0018b5924c002a080006102b9d080ae,
  0x2cea6400861ebf8000060802f2900074c802408008e900c37480d20299a80114080bff30092e0817489f36800a008048010114788008100001108000651e0ed9001608030550015248002080006b03a798802206bb2c00421d0eb000500800419781bb08004124a88002408023ef00c3c0810e080003b08001fd45867d00aa08019cf00359080640800cbb03dc08805a080007f0526ec82760800e2f001ea88242080340f003c7c810c1511ac001e1e51900026080107300104c801e040838000a08422b3000144812e04bed800dc0802add0005a0806e080546b00d91c80b47dadac001c4ffee4000c088df9700012c8062050df8005e0800b650a1844805c0807e55000284802254d590001a084d5f700010c812c0360f40184028c8c001402bde401a21000061452e50806c08009350e1c18801808000b308000bf25d089058208010c900c414800208029c3087bc0804caf7d7800122b88f40014,
  0x66e538006208009a9024014810e09f5c801d808001bb563658815c0806fe3004e6080200800a8b014ea0801c0800161011628802608066290008d48036080061f05a790801c080062311cdd8800288979c00100800fbb15140480260ca298034c08004cf00eaf0816e04053c002a081eac9000780802c324818006a0800d0f27b424806808905170000d481f05cc57400148fcb7c00a208002872bfce880960800c77178594802414c8fc00880a497c01aa223da000c608007db004cd4800204dd500030081b7d9000bf0800c05caf8000405cf1000362277540024221ff40044080c5ef000584835e05653800aa0769c400905dc19c001e7de65800340bd240000c17d288002a0800a21013df4808c080a4ef0009bc8012080003d08004b10708e900a80800d8d016c888078081b9a7000b6880040821781000090804a0823b0f0000f480e801bfe40030,
  0x800d790032788048080ca09001a98800a08012790c7e9c807e1e1fc800f208003c700454c81f608001f31cb4c8804808004c1ce49788014080016f12b4108024085b73b0001b88018051ea8004e2d763c006445d6bc001a083fe4b00008080068221b4001c0760ec00b008006df039dcc80340804ee9038f7c802a87eee000ec084d8d30001288216080a10f00022c80be080bc5d0007e08006080151101362c802408b89d3000054801a080524b002e18803602d2b400c447d3e401020800455658fe0828208001b100cd14803c08024d90e73248032dc21c000720801f7b002eb48018080035f00618480406738fc006e0808c17009410806a08003c70a9e2481560805d4100681083500801567145970805a0806b41000b14805e08002cf09f8408032060e5c00760bb170000e08006f100bd7c804e6107f8000a0a69da700000c800c08016c302ef14806c05e3ec00200800b6512337c80221006b00024,
  0x8026b30015688046088eb4007805984400e60871f290000a0821408110150002288006080024b3e77ec82ca0b44f800240800a31099b70808c0800dd50066b8800a0801e2b0015e4801a26797000063f8d4c0016080067908007730022c90006080008b053154803208003c703746880181f90a8005a39df94000a0801345004cb081162612cc011208020ab023f40812608034ff00384c80140ee51c01f0080a543004f5c81c80800f171354d48014a648ac00120800de709d4b0802808001257f26c0805c080a46900039881de30963c003805f3b400300643cc002a0810fd90010288036080da8d00077c80642e2aa40014080068502da2480820634f8004a08156fb000d24808a486b6000340800dbd016d88803008006df06b5088032080289f02662480ca0800c6d0015608038080ae9b00533083940841eb10003a880620800277042c1c803a080040f08005e700555101da080107311f4e4809008000e3033b4c8002,
  0x8004810360608014385b08000c0804291003760800a080116f017e5c800808021c702236c801e4abdc000dc024e28004e08056710104f4800c0cb19c006e08092cb0048f8804814ab78001c020df0035c01a798001e080040f09eaac801c0856d4001a0357100018a9c66000ae377e0c001010000470720b4800c080091d684ffc8054080807700827480124c77c0003203715c03120832e8100008882e80803c5b016bc880100800f670050588090989148004e0800335006aa4806c08689dd0000e480200807e4100094c800a08001f70410a08018080770300033080c807ac20000a0225b400120de22800320c1fe4003a0803f910040b0807808002590e6820806c0800ef90244988002080194523826480fa080066503cc3080c638265c003608d115b000018807a050aac00041ac34c0020b53a24001c08328910000fc803c35991c0002,
  0x90914000c0809ab70018c4802a3f60a00042113b9c000c140a14002808006530035348008082f78b00025485a60805b1f0018b882220800a1f03ec9c809a0c4b60004208007730b82cc8020080064742418c801c080058102d03c8048080079f586f8c80240486b40002080019904a7b88036aff46c005e1208a0000c0d45f800140800dcd063a608016056cdc007a0800329008180800407606800720801d87067794801208000530791d080180802cef0b5bc080302cf820008c0825b310001a88016080483d0260c4806e091571b0000408024048f58016c18b22000e00805471002b6081180800029059bb0823c25203800187bfe1800c4080d247000780802608017a50060ac80520800137074e508012080003d08000bf2c4abd001e08000fb080015d06c691003603ab0c001a0815f7f000a908016084931f00012c80320800e71003200804608358910000b481d0080592100122c8334080009508000fb0ef19d0006,
  0x5b23c009c080019100de6c803608000b37a55f08056080a463000c4480c60800c9503f80880700e2158003c08007db4219e0807a2e0b2c04860800e9501bb208202982a3400066b193000080813bd1000f8080368f7454004618e568002402fac00084080193300fac88002080314b00160c80520ed9f0005401daa8009c2362b0001e08012b9002664806ed21598005ab8b9f401b40806a6701e924800e0802803004c60801c081210f00010880244d62e0001a318f140132080019101155880e8afa68804f4019e10001204153400a60800049080052f03dda10018080023b00639080022c5394007c0800cc700795c8126080246b01a0e880680857c4d0001488010080063d01e888802a085583100003c806c0834bd70000548066080096b01194080020801ba7004cdc8028342594002608005bf3cb86080280e3c100044560378001008010f300eaa8800e,
  0x8005d5076c1080100811555003270813211bd9403980807ded0003c4825608005bf00d290802601bcec0096080a4c30003e88198080186700aa6880c02c03f8001e080bd0d00067c80a80896e4100007c802808007c30033fc802c9ebf6c002408048f7001d14805e08419b90002708024080009d01e5e880561aaa24001c080b173000624804e029928002a081f79b0000e481384e702c003c080282100fef480bc08001e70122ec8076419268001408003d7013e2080280800f6b251250801e080c51b00038481bc6ffd44009c1a016c04808c3a2400668a5508001e032544002c09b829100001c80064a0a280024081a23f0002308054033c6800643e22c0000808006cd907930803008010c1020cb0804e09c45400180821d9100007480060814e87002948800613ff540022084d0dd000318803e39ba5c0046c7b96000aa08f714004813f6040034,
  0x1ba3f8004e21bed4000e0802e9d03ac90803c0802e9308e8e8804608012b5003d5c80720808cb1000fd8802c0800eb9004c70815c3372c8000453493000060802405004ca48030081a16b000114802c08a0c7500003480460800259038d0080201121c0004e82c8a40030080189b003d048004080433903a04480260809043001f70802e08006fb0ff96c800e4cbdb8003a0803df30005dc81f4080002908003e507222d0396031df0028e08077210003c480c4871ac400360800e87007b6080d408014e3037328804608002c50882e4800e080b25b000fb080160801da500774c80663ae6a8003089e9c800a20585e40042168e7000148245b8000c0803fe900b9f080363d0bdc001008000fb027aec804a080059901a330805e08002590640ec800c0c1944003c5166fc00180810f3f0019d480122130f0009c08000ad6aa86880180805b67000498801458e020001266c5240066,
  0x19139c005a08009710039d0804008024df096390813208010f303267c805c0802c69010d848048080b9e700124480420805e8500064081fe91eb8c00281800043039ef481a608005cb002a6884a49561e0001c08001010f5658801a390bec0012242b30000c0198680090023d680010080319f011568803008012bf011c58803c080746b000ae0802a397d040054080c77500051c801e2cb3c80060080064d00547880180800a5700dc98820c08aa557000020801608001c900bc4c801e03f348000e09a962100001c80a616695000cc13ff08003e08022ed09b5dc80e427535c000411de040032080079d5d0da8808208042c500287480301eabcc010478ba7c0070081580f00081c804208003d102461880380806c9b0024f8800a080188f0024b4807e08002830ca968802008414af00042884805d0d5800420800d85460ec483528bba500014086dfb70000288046739524002a,
  0x8036b900c56480d20803d75000c0080063596dc002a080236b01f4a0808658e34c006a080002f07e540808018604000180803e1100fd108006cbe6240006240e38004608001f3014f7c801e08059170050708092c3e254007805d41c00b8080a86d0002f4802c3d089400660485a8007008007eb1127e8802008024f5001ef8805ed7610c001808003a1007f5c80560801337005e70801808001f3012a60800a10350c00f07ce09c06c20808cf30006888016080000b08001999f9685006c33c57c000208003b3032f60808290e9f400266088700076080074b31f0ec802a082470001e080033b016434806008071ef00093c803809724c003acf957000140b6c68002a13c13c0006683a580016080213502a2ac80120836b45000258800e080251307f31c8024080027704eafc805a2d08c0007004e120002a140cac0024080c7c1004b3c8050,
  0x8192890002b0802ed15bb4000e0ea42800120809a2500073480240800e170cda54802a8e2cb800b201e984002a08000e5450600804e161a3c00500800053080076102bcfd02f408001fd014dec803c08017e9011b6c819008000e502478c801208000b302c9a0801e0801c73007df4800803affc003623427800720f5804057008030c700085c8036080085f0a0718803a0a1094700000c802a08012b3002130801a3d8fc4001c0390cc00600569ac000e2f9cf8002201e6240060a570ec0018080135d004f14803e08002591b6b6880400804f6d02cbf8800c0b90a000aeb2b174001a0809d150005f0805801e420007401cbb8001c0800347225a8080080430d0001808002ef03c7c0806408002950269b881e80800517021358800a02e6740026cd9ad801080f4d6800b808016f9041c88852a01f84c009a082be6d0000c0803208182c50001b4801c,
  0x126144007a08062fb0025c0803608118c900055c82f872a74c000608016cf001548809c19abe0006e08097c300169481200802ddf01307c850a0800c9136ccb080220801511000fe4800608003e5b8d160800c080008908002330d036900540386a0006c080028d00ae488012082208100012c804405551c000c62cec4001e08006fb0039f8801806d118006408036d101daf0804e0801a17001d6480740801bc50d01e480900832ce300028480061000137061d208028226a70005a047724000608024f7000810806046b9f0004a08003fb080050300695d001c08181db00075c80780805d7900033c81aa080035934320085225ab13c017a080007f0800107a94a4900180801d7d0035b8801a080136900b98c8064080b98d008214808c03e65c00ae08005290328a8805a080038f00622c800608003b34a5948809608077b3001f5480666fe570007802348000060804bb5000bbc800a080130702202080140380d8000650c93c001e,
  0x8145150001dc80ac080064d01557c81a60810aff004f90803008009ef4893b0832e080045503d224804a083314b000220837e01f244000a0853dfb0001b0803c1e9bb8001208115d90002948008b74bbc001839e524000a2207a00020080067f005f20800a0451bc00423c3d680044090d00000408a8bf90000188110080bd1d00021880d659145c002a080007103bad8801860d0f800423a5cb40026637c7800ac08086f50007808018080aa81000cf0804e64e0fc00020801a3500349080220801a7b005c4c829438051403fc0944f40104085ee67000094801039c054001a0f2d50003c080019900dd1880360804627004b9480100db9fc002c15e60c00300a4a1c001c080a673000564801e080657d000b40801e08000dfab875480201132b4004208000c7064f40c08801a3d00014525098006c0924991000010803c0801b590056788082,
  0x4000b40144b9fd7c03000801d87018c7c805e08014a1001578800608005950050dc801e14a000001808003b9030f90806e08026f50d4fa4803a03fa800030019aa000960807bc7000474807a08000c10800463013c01004c0745380048080158f20e42880304a9da8003c1ec600007a04a3bc01560410e00228080fbb10001d0802e33c3540030042114003c1064c4007208121cd00019880ec06526000f41db0f8008c3e4da00034080050305d0a8806e0800e0959362c804259dff801b0019fb8021a0ab054002c088163d000034801008002dd255b3480361c212000740ae8a8001808005db1931988006ca2ac400220413b8001e5c98a4003c063774007ed1788800540c2ee0006208403c700028c80a60800185b126d08048080005908000c7138a810048074a3000380800815004780c03606d7740060,
  0x8cc9f4000293e800002808024850ea7b0809e26e9cc0180080276b00095c81860800eb944a058807e9809cc046e083b4b300035080cc026ee801ec080109d0065e0800a0807091002b5c801802a00c0024146784002a03ccc0002408121db000738800e1cd254008810acc40002dbef48000411d9c0003c080eaad0004f880ae074214006e3107500004080344502ecc8800c041a30000e084167d00004c800408000c708003a9047455000c08643c0030767a9c0030080f107005ab4801244e89000560804e2b0364b480100800337014ba4801202a7200032080007f08000a311a61d001608001a3498f908014ba0ba803f6080058106112c800a08890d700013880127edeb40078096890500000c802a0803f5f003b408018080007f04eff08042081485d0000cc802608069b3006bc0804c0379080054100003b816a80801e080c3d30015fc807a0455500162,
  0x80296f07290082600800b994cb44080b4080052901ce588012080160f00127c8004080920300249c8008080e41700231480d60809e47009210819a08015410040b4831c8777c4007a4a08f0011446181800400f781800420846ce70002f4800c087836500012c80f28acbf8000c08007550bdcb08010049c500020090037f000010802e080fabd00411c80724095f00008038c20004e0806a7b000de48048058a840048743cb4004e0800ed52d9448803a0800469009744803c0800a63167cc4801e0801afb0e50e0809008010a31fc50082dc0dd86806a228be34006c19fcbc00120814f3b000138803204dc54000409066c0020c7db6c002e0800823038400802008162a30001c080520803d1b009d8c80320a79469000008801208526810001248012080006d080007118e89100280801e7100582080140801c8100cb98801e046dd4000c09ce5400a00802a55000684800208052450132a0802e,
  0x48eda0002e3ff804000c0802eb10413c4806e08011c50461f082825eb7fc0396180aa0004c0811b63001038802a01b3b4005a0800101289ec0806c08001850123d8803e03b7a4007208f1b80046080102b0268bc801802d48c005408187ed0007a480a86fa2fc000e1851b8007e080a87d00256c80e4080151f00179c800a04b360001840d91000080361a0001207d894001012c2ac005a08023830104e880060800097080040f01cb9d029c3273f4045a08000431adc30801a0800a130136fc804c02f0dc005423f2a4011008013eb003034805e08018b3006a208006080001f080046312ee2d00120805deb006690802c0809941002d888024028c9000480808dad00e38080d6080030118ec4c800625fff8002c0804e19022070807e0801ad5011f6c800408038ff03dddc804a1725f80016080ba650001a48002104ee8003a0823ac5000b0480c6081a609001db88054,
  0x8000b508000c1034e4900480853f050001f8801e28d7cc003c082719f000c3c8074080264b000b54803002296c00347e462c00780801d630ae09c8018479a9c00780c0b940030591414001e033e88002408005951240b080061d0424001e080112d01a6288012082b6db0009b4808015b684003008db41300004481a4b52f64004008030290019a48294080095f0199d48020d7171c007e0819115001478800c08dca0002e798d2c000e801368001c634a70002608022bd02e67c805208688000aa0803023002a9482f20801c73000f1880722089a400b41a61cc000e17116000a808021410122f081c608006a1002e748068080762100491c802e2c1af8007208013f302bac4802a08186d90023a080620801f970aa52480dcda7b3402300f196c0006111f68004e161a4c00340802149000aec80240805675004fec800e08011a51b6b508078,
  0x80118334f890805a3898ec0026082169d00031080960a03c400a004e84c001214f280002a080139100609c801209cb58002c08001bb00931080105c76f001760883e1b000034800a020d3006e00f121000641363c8003889ae68003443527000062831dc0036032448001a0804339005bdc81e00805c050006d480340803307000b0480320345f800041bb8b0001a08008230617ec803c0800a7501cc64804608001a3078d98806c0807079007f20809810001cd08a9d08058080128f245700804a087ed4b00004c801608000290800841086ac1003808002830d36d080480821905001340804606a74c001208006f1574b3080144a90980094080065b0d164080a20802e070b63dc8048080006d0fcad4803008b99ad00003c80120d3e1800560492f400643c0ef400180810e7f00015c805a08002570e061080180800293157aa080243bae8800060803bb702217c817a,
  0xf7ac0006a901734000608006bb00a3e08090080009d4c4f40802c08001df08004cf007bc9001e0295e4002aa36738001c08def7f000060804208008e938dbf48014080037100d58c845a4e12c0006c0800fbb2180b880080800883004ca88060178e58007c08002a51792e0804a0c581c0052080269f02c388808c0802b1300abb0806a08057a100038480540cae84001808010a30ad1548156080392301123880d404e730006c0e80a8005a0931ac001208019a306fca080046f76c8006c06fcc0003e207f7c001c144ccc0054081f2350001bc80141d1cd400540807c1b000fd4857026de14009a080050900cd808026081436900118c81f608008233e50988018080c3b5002bf8801e0829f8d0002dc802031f1b40078048274002a08108c1000268800a53c3dc005c028bdc000687a780000a08006a3ac93ec8032080026505b1f880760800347006dd48006,
  0x2564ac00021f00d0015c0806b9501544881020800e7d14f7bc80180802c390037c481d4086071300004c80c001b6ec00a00278c400f81063fc029a0801e95002b788016053dcc002a085e45f0001c8801a08002f900730c80100882c7900006c80180801343004884803851d0fc001c080006b080022d1675bd00660f18c0004eaed20c004408002a10a97cc80ee1ec54000cc0296880056056c2401da08003378e32b8814802e9c8004808009a915d878803202414c003011af440022233d60040e0803fdd05331c807808002a101356c8038080099b122624805208000170d72808036080006702dda4803202051000244e29d8003adbef4c0048080048b97c8cc800214c2a000b208023e302ac24801e080050b005dc0803c0802615058db8800c0804c61002f708080080230b001a90805408046c904bfe88078080047f57c0f8801e0840bb500004c802808011d7060a748026,
  0x5886b400680801c4f00d76c807e09d85800120573f4003a08e35000200326b0001c032f280044067090001005b8300008568a20007608001b1080024b0163150020080c383000a1c8070094a640062d2c4f0004c8277a8001e080069d0de5c480fe080003b080010d0a2141000a08007c31accf48056080035f017780801e02be6400a608c240d00001882c40280b000322e97b4003401bd7404881db13c014e080085f2d65288024080107b03a5f08008080c34f0009a0808e070dc40008080ed5500022c803a025800000c080048b04717880300a2828002682e26c001e0813dcf000700803628677400060800161212368800682ed9c001e08268ab0004c0801e080118d3c90ac80368f84080040029e98010e1cef5400265fdbb000227a67fc00c20800bb7004b688024080083f006560806c0879ca9000038800a,
  0x8343790000848008136e4c002803456c006e03cdc0004e0245e4009006041c0030301114001c080d32b000174801408033a3043e948066048ff800ac0805125001e60818221e1c400661224b000d2080202900292c8072126928042003072801260815bff00037c80a8080b3090002ec8010081f2cb00024c800e0800fd905d0d080700800c83003090800608022250949bc800c09a8d4100000c802a081466b000138806808043e70006e8813c0363f000140b5118004e0800101121334801c100000b8892e4804821171c0024080121d0043ec801e080062b069600801811c730005a151704004ea2198001100993e9b00002081480851c730000f0800e080539f004f548022253c500056080ce47000614803a0802b99002310854e08000e90800265023d5d00a8081fd41000aac8034080013d043e5480a285960800020817a53000a848028080003b08008ef04a16d001e08038c5001758805a,
  0x76676000105a7440005a0802dd3040e0c8008084c00700039480c442c21c005608010930014c88082102f0c03a401e5ec002e1b9120001a08032f3002f2480060815aab000be080401d4ba0000e08b875300001c800cd2d87c0016255180008a0815e590010a480780800bc300a1f480a24e7ab8003e02134c0030738c4c0046295dd0009c0ed7f8000c100017507c38080143be3b8012c080004f08001cf231e01008a08f78e900001c815abcd258013ababcd403ee469db8003c0803bcb006150817a08001af057294801e0801bd901a3408008375410001817a4000018080061704e230806a08437f3000054806c080007f3841ec8006080707501b79880f008320b3000408800208096a9002e048022080ae9d00baf080123a163400200800c5b0099dc8042284ee800120846a51000074807e4682d80012080f6790005ec804e04aa880016,
  0x945460002808042550351f08014af3708000a08001c10696e480300809c2b0001ec80300800107031ca4803c080130701a61c810e0807a5f002940806e0801ca3008534800a4b7170003008583e70000308018081b7130002408044080004916f6e88034082be79000330803863f9e00174165a5803460800c4131bffc802a0801b2f0294788066080008952be34802602af80001808002ef025a90801c0801639007668800c08042c5000600808601fc94000608041ef055978802208001cf0186fc80320b074000040800407019248807a82db3402e008020a10042cc81520808f71005f20817208088c000e1de1e0001c080015b025a58800e0873b6100002c80041389fc006e0886ec900003880067f451c00404ff56c001e0800517007020802a0878ea500003c80a4683dec0262080108501788081dc080049d20a23880ee208674005c08001b702d49c803c08000b52a5864802208024430a3ff8808c,
  0x80c3ac0080080ed3d00100c8052530bb00002040724002881ce04000812d84c008a0800455006ef8800c08001d308003fd01ea01006c06bd5800460995f25000024800e080008b01b28081a468fdc80148080056511050881700802303042908800c78e0b0000c080062f03af8880128f2fb40016083b9fb000498800c08029bf0026d08032080063d01613c8006c85dc0001c0802923001398805a048564010a02e1c0021c086999b00008882400800419010bf8803c0801b5900695080cc85b6b800280a0b48006c1cdf70008a0301ec00680808bd90002fc800429901c00200817e5b0008d48016082acf50000d8800805d3b8002209a31d300000c8006080029504a538800e5af23c0042080029308008db0061590046080017503b5ec80540815767000984804a08011f500367080b808000f102d24080140812271000b0881fe075934017401b7fc022e08555c500012882dc,
  0x1b7a800420808231000e9c801e080170f0657e8805e09e1840044080e1e50011a4803a0804a87000d20800e081c67f000134826a0805a7f01a03083a8081762d0000e080042f13d8003001b648001808005d12066e8805404fc2001ee237afc01ec28b5ec001014319c002a0801dd71119d8809c1e9000003c08002bd266c588006080786100057c801208026c908863880260800d690349548082025c3800320c5f44004e0a0a1b7000008804808001bb00bb58807c0800185229f8080240800287080598800c0801fa5009a2080d8080184d003c30805c04ee080030710518004608037f70035c480320b5340700000881560800295007c9c81a8080446f000894822e2a66900006080c665000c9c80480801d0900b004805c0dd33c014208001610142c88230080052f078ec88006086faf30001cc803a0807b17002568807a033e3c004e1edaf8001e0807a050002d4802208000b3214ba8808a,
  0x803167000a5080320802dc7006be4800a080293f003a9880a2034a4c0096089a8310000d880309c26880012c75e640060080035b4094048018080015b2c47bc804839c9fc004e080493d0475c8805c080538f000550801e0b3bb4003c081ecc700033480d2080026b810f88806c08ff8004500801a7b18c620802808003d70104708008080da1d000c8080e8080175d039ed0800875ac60000c08009ef0027b88016502734000e031dc00010019da000ce1272bc01d80800ad9009d5c802a084480006008016d31bb3408032c5ab0c004e080031d85e14080100e09a0001a080d0bd000e2480ee059df000241148280006080042719d304803c0841d4900021c808a081dfed0018f080a4561298003a03008400360e5cc8000e0801d89010c6481f00800c9d2a4cbc8060080266f0160bc800e0800eed003170806c4fa1b8004e1cbfc4006c080016f066dc48006,
  0x800a7b069e188004080c7bb0075f0804e1dc25c002c0947db100002c80060803079081010800a080035505b2848020083b8570000448028498d14006c08003f1007bfc800206a2d0001c08000a708003fb01a749003e08017c9009ae480283b2aac005a4b556800081dbf2800160ebb0c00560800065052390800c85f408008a0848133000074834234ed40049e02358400100804205001a7c80484516ec00060842935000108801808008a50054188044080403f0417d0803a33c6e4001e5554e0000c12c43800626d0f1c004003d08c000809437c000a030660004a080188f00092c800a08000add61808803c0522c000060806f11004efc809032b05c004404f294001008018ad19fe0c807203286800440800119050f00801e490304000409af5ff00000c802602f69000589af74000320922fc007253ebc800c4,
  0x72598002e2e5b1c0086b77160002408ec76d000028814409299f5000010804008000a3021e108018080cf65000360803008031c7004740803219b11c00820801cf9001068803008003a9014d1880840357f000a8080496902a1e080029c82cc002a0801e2b03bde8800c7612d000720abdcc003c0381ac0024084403f0000ac803075a3f401743d30b402740800755899f34813e0800ae52c15a0816a08006bb134a1c82a6029a40004e08003551820d4803408002a104950c8018080026b00bd6c801208000c12765e880065e352400ba0801f91014088802608002ddb1a26480c017539c0018170fe4001608001250800199157d410054080224b015b8880186139c8005408028310009c08062828d7c0016082dcb5000b70800602289c000206e14000480804043001550805808004430ddb8082f0080240b128de0800611016404d8085c22b00011480ba057ff0002c,
  0x2f13c0126080170f000db083060ee13400120801ead00852080fe1cb89c001208001cd08002d7062a410010080092f0033608006026814004e082a0b9000d6880240b6430001a08442400062da19000a803e5a000660800097314b24801c1b809400060815af3002130801808003ad042420801e0801d4b0289d48024080059f010b9c80320800e090045b8804e080006508003970e1cc5034e3922c00190080164f01f560801408141a3000128804c08d3985000060800e0cb227300000480240808da7011054802401c78c007c0d46f400d208005ab103278801a36e5fc001e080137b000fc8811a0800ae5004a0c807e0801aad00c7b880660802665000f14808e0800a3d0032d0802a080031d00540c8012084b76300013880960801e8900096c8032434828015408004eb0038a0806c0c5148000c080013700c93080840805da301b4f8846e4c2564003e08faff100005080901ea310001008001193de2d080a4,
  0x80fb0f00012c804a080112d004bb0811473bce802a61028b4009c3c775c0010080009d1abcec801808125b9001c74802c022e64006a08000d30177d8803608000b516e18c805a5246e801dc0a0f3002ac080303700a6788036084bd87000044809c080c4990011d4800a2360a0003e1f7a5c0018064d6c001c080b215002c1c802a55f54800600800647008ef8803c08021fb011a30800c08036370011e880020802c230234448028515c7c003008002dd050364801e0800bcb03172881506b72e800ce862dbc00d6080008308008f501fc81008c09d0c83000008814e080572300081c8092149ca8010e0262340432052228005a1d1a34000c080080504ab248028613d4c00060800e210078008048080793f00021080240807b5f012e88800e08a549d00001c807608003597978e0804e9a6f740038c4ede4002e080110b002f58800e080305501d3d48030080cfd100031c8070,
  0x899d6400160800aa934fe18829608408a7000074813808094e100040c805805f5a4000c0a72c3300000c800e0b54f8001008058bd0004f88030080521f000e58805008011c3042e18801c078c30003e0800407010384801c026fac00aa080121d103f88806c0801e89000bb082a407aad80204830f400036179c0400788cd20400248db814004a080260f000748802e0800ac15483dc8068080052f16972c801c18c6840092025180000c1616d80018636ba8003004dcc8001c0c79200030083a7450000c08032396bfc000a0801997031ff88020080e48f003778804e080625100163c802808000ef08004fd01c8e500380c732af00000481a813922403681c9864000c0809a8b0042c4802e0468780020080673f01ee38803a08272f3000174802c0800a3901118c8028080018d092ed4802408002830c792c800c02d30c00ea021eb80038024d88000a,
  0xca4ec007e04c0a0002401cca80012019ea40058375fb4042e7bcc58001208014990041bc8010084bce50001ec8012081b9e30000c0800c085e96900004880e608031c705fe1c80be0800e1d008d6081581861f0000c0800209007a08801c5ea1600038bfa410001cacf668009c0800d1f015f0080140803623002168814a0812ccb0002cc802e0800dcd222a98801808002dd66ba78803c0800161358740802a080fc65000bf4811a08003df004758808c080031d2d49a0800c0827c9d00015880540800f4d0525e080543afd7804080827b75000778800408002bd1070a08066b7285c0018080d77b00033c805003c8b4001c0802333095c1c801408204910001ac801c0827ae1000474807208003d702e6c8804a08002f51ce78480a202d5f000be0a4b140198041904014c080274d000f64807002d02400f81a54b400b408005a7003e6c810608032590008888012054d440008,
  0x33d6c00100800dc929df0c802c90e644010e69ee880084080436900091081a4080166d0090388034080120d0168c0805a01c7f400a808000c78a27e482f60832d001bc080d16b00044880e4081e8d5000190800408002ab0d0608800e06112400d6322ec0003830ad500052032eec000c6180fc000208009250280908010080011b08001250168f1001e080008bbfb38c800c05b3d400200800eef007004805e18456000061b1e9c0060073794001e0810715000bb880320800083147f44823e080046300c2e881aa0800dfd028cbc80a816509c00ea01bfc000f60800e750026c480020802f8300a7308016080055d05c03480f2080011b01c640805ac46eac00880802f41019f8c82c008748190001c4801c8343b4001a40b0b0000c08e9b8000c032660005a080401b01324480160800517072a80809c0800c9100214880de080485900c264803e080385701c910817a,
  0x232c48004c1bc240000803b530001005a1b00014082ea47000238805a08002592d72bc80120800ce5030b30801203afac00ea0800bc3002b8880540801a23037270802e112d04001a08c3edb0000a080126ba974015408011c50069cc80ea072cc000140805ad300029881b4180000b1fcad080c0080214f02a7b080c820ba200012080276d0b7b54800c0b737c001808013f900205c80126524b0001c080024b00b928809054730801b8080050bdae0e881f00338880062291fd401c80bd9f3300000481360d9818010808a3a090000d8802008005c900728880480b44aad000008801008053e90079f8800e08003d7080079f0059fd0046b580000024080035f165888807a080033719b69481de080800f00154880140800cb9007960800c65e7a800acc11fd00096083e05f000084800283c9c000dc0c31c800505925980022093cb31000024803830ebcc0054,
  0x8008f504952080160801517019b9c85ac5a63540044080017510267c803a080037700a6e081089b61f000920802e790271dc80760810d11000480802431426800322faf74008a3658400012080220905d4e4801c081242d0038ac8056030d58000a7e7fa40012080017f01b180800c08000b50510d8809c080ede30000f0800208000890525c4800a1bfa38003208044090026248094080364d009984803e08078a1000610802a2807d4000609e930001c954d98001e424bfc00b60800751851c90821a081b93700066c80240802b4f00e61c8378081c8c500033c800603c9a803e41cd790002615ed740048080e0d500041c801c080491f00aac4802608094e7000cd080228ecc5c002c0803bc3000cc48034080193300ca44800806715c008e08019a3002d00804408005b30e6ab880480800e2f006dd8802808000e30800107446ad900020808a0b0005fc80580da8a4002004ebb40066,
  0x800b47003490806c080421900a25880f4080d4150003308014073f48002e0a0e24008004c30c000408055ed0002c4800623b758001a08002f9012d6c805a1394b000540827aa900015880dc088ce6300009080e60808b91000a94817203e8e000c05c86e0035c247c7800128907ac005208002dd85dd6082a008440510002a08014035ee8003c08003c72a5e00803c3c4208002e087f4ff00006c801859bb0c00060835a53000330805c0801349081ad8803608020330010dc80584a72f40012080163d00d63880320800a630fa294805806b43c01da09f9f0000813cd600012095a40b00001c801e13744000400847d7d0000c08026080023b0eef8480d229e6900102080f9cd00020c8174054fec0054a00f6c006a08030230716888098084412b0000b880ee0801af314058c80020803a87000ab88028b78b3800087a26780058080033721745880d4,
  0x2441800040804a8900048080600d8e40002a1ff284005008004930c169c80300804133002e3480280804b2500207c806608d09000180819aef0007e080bc305398002e0800c5b0195fc8006082aa43000cc0808011494000640807dfb005388816a08006a1429b8481f00800293005f6484aa5baf7000361d4d5c00240804c61000a4480240800fad02bfd480120ddf1000ae04bb4c00240801c8b04836c801e0545d0008c18c778007ea982fc000402073c005c1f672400480b00b40012080045502c3088078032758001c080003d071f40800208b789300006480121311c8000607b2ec0040b50b84000e080028d0c8bd082440c8fb80024027c600086053ef400f00800de501574c830a0801c8100aaa0800c0800af3005cb8801a0827bdb0001b480a20825bcd0009b0803a1a010c001a2dd53800be3c0e1c009e,
  0x802c5900128c800601adb000940803d85014e988036080015d0278048024080cfcd0002348006020f88006e080f8050005cc800617bba0001208076c30002a48082080603700f7688054080067f0052b08870c3f450007e08006d90d575c801a08010bb04a6c0803c845a9800e4085c8fd0001008030080010103fca0800408066f5000408802408037f30447f0801408013d90160588012067c4c00160800ed5040b7880140dcc3000040800071056808804208807e300003c80020800829008ae080242f68280004080ab01000750803008043000620bbc1c002a08006fd09bbb8800c3ce6c000580808baf0078f08036080618b00455480080ab31c002e08084a900fa08800209a04c00120800e8f004ed08018024be0013602085c03620506f0031808001e701720081e00a7e4000540800653006e08809a0800043080006b24c2f500200803eef0003ac8028080011903d82480180802ac5000f9c800e,
  0x1e5d240018064b9c000c05f4e400080802849007b1c800608009eb00a4508018081a5ed0000e0801e01ed7c00640806113015d14801408070570009348058080035b08006230043450002080325d00fd00808a080013904aaec802a03c638003c0800b03011e608042094d7db00001c8036039a70007808011390536c084f20803cd10048ec80222259a80008293b78008e0a45440006080064702e26080360801c131dd4d4802614c4b8000408002f507a2e0802c082b0c10000988036664eac00b20800347081d0880440800043bf7a10849251bbf4000a1a293800242302b0001e083f6ef00006c803003a014002a0800529013200801a103e34003401aa0c000207d9e0000a0801d09013fa480da2495980094080035f1383f0800c0800c5f007ed8801208023ad002274801217bcb00048271c8000082c7d70000a0b0904000608011c50d3cb080aa,
  0x9ada2b00001c808402cdf4000a08003e50047a0801208004fd5ba4cc800804a68c00ae4f8f50002408010af0553e8805408000353490a0803c080047f01331880100801df5085728806e0801d6300123480524ea698001e08033470013d48078777f9c001a0800685028a98805e0805f3502588480f80d63e40072080a7d1002ed880427c49bc0004080b867000684801a081916b00093880460800425020f1c80c208b671300003886d608017cb0b525480c638db100048b8b4800008080070908c630801008003cb0107d08092080025f129a24800408002590070d4800e02fdf80006083e7670000ec80460898411000030800c3d6878002058fad80024c23810002808056ad000480804a080773500243480420800ceb2d80c880340800115080024b072601010e6aa78405b2080668b00108080f00806079006660801408459790001788006024934001c0800be100555c801e0cead8001408013430529f0802e,
  0x83817f00026c801207c91000d6028ac40002082180001c0edf78006608002830e427c801a080035f00fed88036a89a4c018ca93cc400ac0802d4300516c803012fe9400ae08b800f000030801e08002f9125904804e0801a3f0362e8807a3a4fec03de15e108031e08ae21b00002c8016080017f01944080680800cb50a501080460978b9b00000c800c08021b30031ec80362c7a20001a085631d00008c8012c63a7800520b994c00180803581003bac801ea1f3e80012102e64004e08007c30091c8803e03d6ac00242469640006080033b15bc188028080e23d001188801e2bc7ac006c080045543a61c800c0495e4000608089c30010e0803008016e500cc0080fc080022d251778804e08007eb001c44808689f560028613f53c0002084dd1d000050803a0730bc016801cefc030e782cb000cc60be580006026d040048,
  0x3ca87c008402d80c021c080010f04793c84a408029e909011c80600800e871ccea4802e0800d8d0da598801208011d12329ec800208003d72a4540803001c6a0004c2ab53800300811a95002f88801e0a5a1af00000c800208010390016e880a8692e58000a083e0290000e4806c08003fd02a42c80140447dc00640933b400660824c2b00009080d8080121f004800801808016f9002e5080245b3968000c080067908ab10800e0820ec90000948042845e900004080f5210010f880240804945000780801e65c034002c03f31c00940800cb500141c806c0804ac300297c8012080058f00c408841408001751e55e0801a080020b04c154807e0df87000b8080013d00db00800c082d32300052880081e7108004c08005810114c0801a03140c02284394e402a4080040700a944800608003ad0043c8804e12f024003208002b300dbc8804c14ddb0000e027a64002a08227b1000fe08006,
  0x5f92fc00280803259008e7481880808e15002224816c0acc4400f8714cf4008e911fa000180855d63000090809c7c2168016408009a30299f080b2080013d020034801808087cb000bc48164080a729000224801e152bb800182c3ab8000c0809ded00ecf0806ab8644c00260261d00054080c911001468801605423400080bc7d40028080cf6d007c44805625511001d808007b568d8a0806208037a300f5fc832208000e958d0b881f208009775e3b54805405cc040030080c857000b0482ac08b92c0012080236b003990802008184130025f08046080059f0092dc80320800bdd2bee8080181fdef0000c3a3d38000c0800cf7006e608006080046900397c80482d1414002824183c002c02a2fc009c080006508001f3139e4500780801dc50245548034082785700060c806c081c5d10000b4803c08028bb001eb4803e1feb80005808001b700eb50802604799c003c,
  0x3a790c004c080035f00a8b481b2136d78007e080013308001df00d58d00a6266b50001808005bf21dec0800808001f700c1d080580801471000f00808477f0e800260800a13006e8c805e1705b000860549a4000608035410042e88064114cf00078080024b87afe08008080704f000590801649a9ac00560801a2d06f65880185c93680010080002b3269288314080457f036bc081ba57c4d4006208128050025e8821c080444b033830800a07917c003229f5e800a2080002f0baf0480480e91f4005a084610b0004f0801002b8f000180804c1500210080062d669c004a080009702806080ba01a30c009ac189a80134080010f13f150801e08002650a5c1c8022110e50006008016cf06c390802c080122b0035a8805a08012fd29c86c801005060400123a4c4000a411435800ca080095f7a5b6c800808146290004fc803a080001d29fd6080482990d00056,
  0x2790cc004208000e9216798802605bf0c003c05360c0048170b6400120d59100066058e2c00400801247002d548002053b60007823299000340802b4f00100880240800ce3005c4080380754f0002809c000031e080aa3b008bbc80d40860f0700007480360a1537b000010803408072b3000258804e53216401642fa55c02da0800833005a9081be0808eab00026c801e08000c70b9bb8805a05657c00be080006d085818802686ded4009a08c157d000018806c0800e0909ed90804a0800fa3048c44803034f324001c6054b400200800e2f002d0480ee0800241009c188012211fd400385659c4007208016bd05b7b08004080010d02d1988024084f96300006080d4055528007c080062b003e40804e1f1004004208015370070e081260801a2f020424803e0804801001d48830a08023bf01134c821202336000580800407030ed0807a0801ea1138afc8024,
  0x8022b7001930800a032cc4004207c5d800860800185080032b02c02d000a0800c5b00cac880141cf4b0000a080ed3700336c8086d450f0013008048f701ff50818c0800c0700a6c8801808048b90047588020b183f8003c1844f0001c0802c41011598800c1306e0008674b124003ca29ae4006402d5c40186076c08003e24d72c05d0080006d285af4801608003a101d880803c08048a10094988030084d80d00028880020802ea50009ec802a0618b00028081564700180080140a7ba8007808038d702bc1880240974f0b000020802a080052f12a0ac805458e17c005e08002dd08003a900f0d9004a0800905001fc48028053dfc005c0800d1f1ee71c800a029688023a02c43c01c20d26c00054038688000206d0c4003c092234005a080334103d1f88004089219b00006080bc0ce2a8004c08577cd00027080847601880032083e101000104801c,
  0x99440d0000148004080481d019b248068991b94005e0808333002040809604929c001408085eb00ab5c81020800871024158835a82636400a0080013908002ef014ea500a208007557041308036080103d038b14801408004bd02b9dc803aaee6280006080205100081c8020252434004e0b6ec0006a080059303989480800828133000c048238080201d00e754800c0c2db4002008002870094b4801808084af00068c8024030acc0040080275f0126fc803cb6d42c00728333700030038e50010e08005cf00bd9c829404f9d4025a0f4988000c0ba3a001326cd1440048080dd15000a4c801008000c50ba81c8002147f58001c08009430633f0805001ec70004008007cf03dfb0803808003d1099880802212335400380800859047b7c80ac08006fb74654483e0be993c01f6183858001a08036e300c454811a080094d0039e0800a08015f70d69bc801e08011d11e48f08020,
  0x8052c7004380811a080010d08002d70543fd02ae0812c1d0026b0806008176f50002508046080f5db003594801e09a3e6f00001880f0096fa800260cb62fb000004800a0801ee3021168802a08006d300a7c48012080db8f0041d080120800e3b05c97c810e08001eb08003d700de3100140801619003e0880a8021178002a08bd28d000014807033647400300203dc00120804bf102f7c0805c8d88a8000a08062d500927c800817506c00521000011466a408098080023b080085d006c1101720b7654004207084800b40800d3d53db40801a082aeed00028c804e021f5002c408002cf00de088072d71df4000a080760f000f308488032f20001c08105670000d880260a2b5c00be08001df070620800e08007e10025f4800408496d900017480020800593006928800aa19c1c0012080060d01ad008060080568f000cc0804e04bf24001208002f900708080661f43c400080234ec00b82d5cc4009c28e90c0014,
  0x819e310016c880261fc304001609f18001e605b794009674a678000c1800017181b908084945ee8008a0874c3f0001a4802c06ab8c007e42e500000c0ee348004208049e5000f94802e08008e1007188801a8012540036624c28007e760afc00660511a001a43655a8014837b978025208061ff00075c801a081f4dd000190801c04f518002c0800257029060802e0800e5d02150480200800137020ef4802801ffa4000e08123410004b8805a1d5f0c00640801cf900d4ac8080816bfc003a11b1880032096adc03e2736d4000ea0465fc006809296c002e082bc000980fccb0006601c6fc003a080144d01ea50803008003fd015b7080b0034eb003000800409020b30803a080026b0569dc803c10e12c001e092b080032326af400280800a9f00d6748044724abc0016,
  0x807faf00035480aadafd20001e33be840072080874700b6c08028080e70d00015083240800551030258802602847400180801ad7004234800608317170000a08016080e449000da4802a0814e2d00042080920800557004e5c80ca086016d0001c8803e08050b700f34c849c2a9da4001408078bf000704801c04c80c00207fe95c0058080094d17411480600de78c000c0803f3b005eec805c5b198c00a8080628d002a44803a080747b002af0801a07f0b4004c08005c901aff480120800ceb3b262080060800167054b94802c0f2344002a08002f9189ae8800a080023300e1b480f80c549d900000480cc09c4e3700001c84fc1aa1ec00020801ca5004f10801c08016ed019368801e079c440042080020b00c408803804dfa8000a080cdd3000c6c8044881df40024080862f0004848186094d78001c080047f190bc080120382d4005a03b718006e7f4284007008000e908000ef0767c5005a,
  0x8016b500231c800c08017e91aeb54809e90d04000107b73e0000608001f703b04c81381995b4008004d51c0274080179b0e262c839e0803b7b001e80807208006530054bc8036091090001e08b004000c08139db000f9480be0800061080008b0245a10006bff0f4003c08002f90088a4805c08953c000acd69b00012080234501433480a409fe54004c0802351018dbc80320800989001a18805e341e2c003608001f700a080803e08020ab006004802a0fbe900070080244d02a870809e080007f080011b36a565001208034c9002f3080180800125d756c0801808010910188b080f4024198004e08208b70007bc813808011ab2b038c81ce0800053ced78080bc08004a30bbfb882a4080076d01bfc0811a1ba1ac000c08127bd0000cc80c60800a7b7fa8c8802c92dbb0002816af40003808000f107d9b080129dcf64005e2fd9f0000801aea000960815d1300062c803c1305c40004,
  0x80a99c001a1000071023380803c080876b000cc8805208069650159b4805463e00400cc0804031003dec801e8ba8c800060802291001b8480620bd5f8003004b4d800480a8fd0b00000880d2cce22400d037529400c80800359004c04802a080015d168800801008030df000c60801808004eb017eb0801208007b501cb9c804e0db5d0000e08001b7023254802a080fc650005808096080d7fb0001ac808a30c4c0061e0866f190001c481c80801e1702cdec800a0236a0004208010c1003174801e080038bac1160800e0b315c002801983c00a801d5a4001e0800287061308806c080002f04d850806c0800a63014ef88024021ff0004408046790004e8803a08011a705ad5c80300cf3e4003e08024f70011f8801c0c6720000207aa94002a27e588001c036c9000321d7f2c00841890ec003a08049d3005190801408006b91631188030035bb8000a,
  0x8eb7840096080009d08000ad5cb589002403ded0000a080017f01544480060801c2d0ee6b0803c2fc088004e057e94000c080024b053e44804406e6bc002e0855b55000300803802adf0000c6df6e801de080b9cb0003fc835601d9b0005ec598bc0002080032b0237d080281d1f00000c0833fa10001c88048ce70780062028f0c0060090e10300004c8036081ac0f000bc880340801ec102be008006019e9c0030905cac0024938db40014080a4270010b4837e02b80801b019bdd800460800da33d6a1c80663b6d90006225dd34001608000e905da80800602e17c002c08273f5000164800a0800bfb60e38880261619e400b408f48d300001480665ed43800ba0808411000544801052bce4003c075744001408024f500079c807c324804002a19570805040be800010407c8b8009607732c010c,
  0x8006a30028388002085a0c0018080010708002f5010f9500300350b4002a0566c000120809f3b0025cc802e10000e519a7c08054333c78004406b8f0001c08022a300b0e8803687a4ac003008002abd9998c81384393d400320804ed1006008800a08001eb00815480020813649001760801c08010a3000ee880143c91c00006049e8c000605ae1800d003cbe800d4320ce002681c5930005c08d72610000588006a92fc40018019a8400640800bb9001fd4808c2a44240030abba1c004e0801f97001340804808005814e0bb0814205349c00ec25d96c0066080565d00f39880f4a25a60007e02718c00961351c800c001f12800421a183400200cb534008208001672eee10800811d6a000c0080919d000320819e085e26700003480fa080509f000450815208011ef03d334803a080062b335928804a080244102a59c8090,
  0x8011e7013bb4806c08006df04110c800e080045d01ac308010080042db77a1080b60800b571c1f2480160231a8009c05cdc0001a100044f00478c80106efdfc001e08000bf0584d0802059c750000a7db1f40002205d6800181970d80028080e43100022880b40800dff478f508048080014b104be086020851e63000044809c080959b00038c827c0800c7305aa3c80ee0813b11000f908068b19b00006a03d83c0032cfc068000410000ad0315c0804e052134003c08001bb016ddc802c08001eb272e84801c0eccf4002020c29c00460796b000e00800305009bb08004080010d08001c90da5f9005a03e60400022e6b1000180803bd70612e08004080019109c46880260802e6f009ac48058355e9c00420808e1500b5c8807208007bb0169748036080ca55002bf8800608066d101b3cc806605d930013e143ea40420023cc402b20800679236b508044039ed80010,
  0x8000b30332648068082a6650002a481780c6b64009c080154300669c800802578c007808004a901bcd4809c03e7d40028080a8b500024c804a08000c708000df01abf1004e08006a102777c809008247c10000bc800a08002831ef30080b0083bca50000a080580800f4d00c2708050031db000ba08332d7000194800a336b2801320809995001824804e08001a50152588182db043c0030bc182402880532dc0004080cfb50006b4805408002410109ec80420800101080025904cce1001208092bf0010d4831408018c1100d9c813e040c58000a08354f50001ec800c030b4c003008002b300df2c801a23d208000a080102107962c809ed910a80148080e287001ab88002081451f0001fc812008008db03bac4800408023ad0159548014080127101fcdc80b843f704002ccea424008a0806ef90003e880de08002c5552e8c84440810dd100073c80400801f7b012a148048080016114de94805c55c85c000a01e0180012,
  0x804031001c18800c118850001808015170e0aa080ac291af8002c06aa30003a0802a6d009b7c821c0cbc34018c041754002a036678000e0800e9b014504801e08000d30cb180805e080003b18fe1c800e3630e8005a08001cf032b848006084908100041880720806f5300ee54801c080070914382c80022c7cb800480aab580030627748003c0800b6500bde0807008001d30ab48080060524040050021afc00e4034edc0322080788301a47880d49c27e0001c3135a80068080cf37001f58805a08455890000d480820806ee300ba608012611f4c00fc2d95dc000e18a3e8002a07ee14001808007db01def480420802fa5031f6080040556f80056713c8401cc080009d027aec81920800d1346f8908008080b82d0003208094082cc2f000558802c3768a00048374f5000369bacdc002e08040db01efd88030080010f05ddc88042,
  0x801b31068044800608053db000910808408001a3080038f022749000c080be79004eb0800a378b7c000810852c007e08000830a87108036080076d00833c8106bb17180038024068028ecc27ec007618516000480658500072b6421c01a008018ad0037cc81c002e104012e080007f08002410367d1005425ed28001608003c700dfd480320952b80012026b6c006640896800de96ec7400160800c773498c08038080dc310003708028202b000018087c7d5000030803c08001a31fe558805a032964000808a768100005c80060802795000f988028080a1ab000f1881087d299801b6054b6401f808008f502073c84b608001c1015ae0806e080018d010ff480120819025002420804227a9cc0018077d1400220807edf0018188042a86fe4000c5dad7c0020080025703ba5c800c080078b0020ec801219db30000c080b8f9008c08803617c38c0072,
  0x8756550001bc80960800ac1cef0708056020474008848a854000803f334000a5b3b9000561c13a4001608013f30a3638800210a78c003a080015d04470080180861900036082e3cf0000cc801e6634c8000608030b900062480081b5164001e03a4500012080a29500125c800a080006d0502f88048080b82b00013880d2108e04001e08079930178c8801e486bf400060815c0d0013e080020897a3900008c800445b9640008294214001608003ad0fa608804a080017502b1cc80340807b5f01629c802a2e6b1800ba080094d5ef74c8068057c1c01b003ecd401ea05e9500108081a6c900024082de1d08540048080135d170684802e08015250273a88002db3d6c00c60802a8b00f848805e08371e700011480780807d1d000cfc80cc0801633034344814a08002c50238b0801408e498008e92ca8400260342a000160800071055e24802c,
  0x8006f1058a58802408000fb379e00801408019cf0177b8804c41a3c0008c08069e30069288022080aced00045c802c1201040016080003d0800083108f61002601c25c0066080060d00b8d8801c08001df0185d080020800359035354806c080d45f0004fc803608015c1019058803a49b7a4000e0391d8004601c97403b004573c026e0800b57347b50818e080902300b164807208028210014b0802a080249b016334802408731ed00006480221f011000a40e9488005408003130188e0800a08058ff00941480123acb18003608006c50185f4800608005ad011850800808060d9001460807e09a10c0012080274d031840801e080006b080061f055535001c080476f00daac801e08010210665d080680aedc000b8025d1000364d34840044096e24000a369e580078080010f00d54880f20a2604029a08d5017000040845008005e701e3a0802403780801ec0800137512200801c080da7d0076088036,
  0x62070003068e17000060809805003b9480120804061005ee08042080982f00879c802c080014b025124800a2007f0001e0801625004674809c245bec003e0804207023f00814209e48400200805c05002464858608010250023d0826c0800dab00d468808e08004e1005ba4803c0800d0300c42c8014080539f005d34804e080332f005e00800c08000970800293018129000c2a32b000460800175080041b00de8500740800dff0060ac8004162bf4004e08021dd00ee988014080051b04f01080ac2aade8000c1f8c60001aa71994000a08007372e5e28800e0e01bc00b208015170076388020c60b18002408011ab037eb0805e7558440096080017b2ea8f8805a08059e30002ac804e0849be50002e8805c162c20001c080254f0b872880920801aad004abc8022080003d055ec080f0080063d8eede083c808003d7a3fbb084300801591037bf08080082059f000190800c24ea880034080010d017d30803608967c001e,
  0x80096b008838802c6f1970002208016b50831fc81b8284864001c08000fb04239c80440802c7708c4bc8004080028d009c84805008077e1001e1c80067262d8011408001990740808004bf36880182cd5b4404b0620dd401c6080704f0002e8800e252be40028080112d0beac48006088a70002401ccf80062080188f097514804608148630002b8800241f204001e4c88c8001c080bd67002a0080d2080d8a100525c80422f62080068279b68018cc867b0005e1b45e400120f20d00014139e0800160802683000714805a03e56803080569a804bc080055d006680800408001190253f880080802d1d000ba8805a6144f400102cc034003e0801307296698802208011d700df8c8012d193700042745a94001e080002955e030800e073f24004c080059f009774804208018d7006438800e4390b4000405970c0012,
  0x27e100174566628021c08010a5299a908050494ab0009c080b9dd00467880541c8790002213bf0c00028ef058000c03e6f0003c08037f100e888809c09adf8900002082640939b80244080006104b6908026058ab4002208004810132008044026ae80016089659300006c807e080134f001830805c0803be1014cf88034aa6af0007a080eee10010b4806a081301900052880260803847001bc4801edbbfe0005a34a884000a36b5f80038ad7fb800ee10511400300800065080013303645d00325bd94800580578b801e01c1688003e0222a400a008025cd00eb1480660800199092d30802608000c508002f50216ed008a08000a308001a5027a9100b808019fd0276c0803808057c502dd30835808012410152a082421bdafc002a08005d100a558800a0237fc0006080011900dea8805a08009f5003804802005d36400ac083f209000114804a3e03a80010,
  0x8044bf004b7c80de082283b00010084cc0805d95004f68806c054ab0000808007c301d080800c0292e8001808016ed00b1e8805a080170f094c4c801c0802f05000c548026bbfd000028080018d00fc3080a8022aa0011c068ab8014a0800119080021d0505c5004e080031301e208809498f730001e27a92c00020f1a90002808008f5ab234080020822f990003f4804208004a30110988016081490500029484da08004eb03b118821e0801949004a2c8046080041b003c90802c0800b6f0136d8805208001c1040efc801201de500018080017f027cc0801a08025930008b480060806fcb004180803a08002cf00992481020800449088ba88026b18cb400ac1cde8c002008009431b79948058413dcc00fc58f71c008008034370874c48028d1bf8c004421bfe4000c0809a4b003854803c08159c100017c800a08000170800407283201404408164e700221880241c4cf0007c081a50f000318803208004cf005c0c8022,
  0x800407376b18800209310c00d0732aa400500803afd00139481240326040032085469d0001b8800a08006a30086c4802002f96c004c2807f400b6b9c9e0003c08002bd080085f00633900d00259c8001808009a98ff628800205492c000408006fd0a0bb48048495cb4008430561c06ea0800b291273e0800208dfd8f00002c800608006471bb6b08018060a6000a8152b9000280805293004d4080020b1d6c00460802c3508ebf0804a08036af01b94c807207148800100810321003678802a08028030666fc801e36b898003c080dabd0002d0805a080010108004190100a500b4080009708003f106f505000808044590055c480a208001670800185169ea100d208018e506c94480302ae4a4017818182401987dfe44000808002e316b994803a08001e700de78801a0807cdb000f7480100ed60c002008055f3002294806033ee5400820800137011fa080b002f240003606ab4c00cc,
  0xa660400660322d00054081088b000508803c045ad00064080ca07001398806e080357100081480fa50a97802fc080308501f4e081aa08040df0017cc816808001391016cc803a080043f003528801e1cb8ac00320800c11002bd880060801e171183c480be213de0002a08001a30159b480026406480016080007f09f6cc8036041c70003607c5b4002003c4ac002e08003010053e880a408000c701ca60805e08001a50959c4800e21a43800122f572400908ec6940046a4ed5800420852f6d0000b48098084170b0000d482640800269035344850a02d6f8001c080357b01965080120802da90043bc808a080de59001a5880061e00fc005401d91c007e0cc6480012a15ca40026093d28006408001fd020df08020080003d07ad70806a0800de5021024802a08007090025f8803e08de7d900002c80160228c00096088f7d3000024800e9807680028,
  0x80749b00f24082aec734bc00060800a7b04035880040802c410059d080440800551020f18801c08044230004b08018080a9370085e08038080ada1000230800a0812371003444800812cd1c00840801445000d34803408001cf009a2c807809cd2c006208008cb06e668802a094244000608020a1001d68800c3d063000d0503d3000b4107da80420080038b08006fd0049f9001a0802813001e8c801e056888000a0800ae500ad34803608192e5000498801808003cb036e58801e279924008408000a708000ef17756500720800a8b0082e0837e69c2f400ec0334c4000a08043270010c880325449dc00120803607001610803408fd14b0000188086080038b02ba248022080122b000e28802608100510018ec808a080050342f7a8803621e6140060afd5c400ac85139400441933ac001e0e3870002e0b62a400f60802fe7000ca880a8080046302b4e8802408043e102f1908018082d4c70008408032,
  0x49160000c2acb3800340800167a4676080301ab2c000200800a9705a8008004080501b003df880185fa04801c82f1fd8001e08023c500141c80d40804a8f019eec80223972f0004e08000e3059e7480620dceb0004e16e844002e11d1c800740807d75001270804e01d32400600d706c013608227170000a88092bd7e640112081df77000fc0810a0800a93163a3c801208199f30000b8804801e1b8008208156bb0000b480180800883180744830064ec0c0186046b4800481b4a2800263d693c003a0801ba7010c98805c08003a10242f080422ce1b40006465ee0001e080f485000524805e24d0f8010e08041bd01bbf4800ed5adf0000609bccc00b429223400b4080a47500e4bc82e00815adf00026480c80808893001c54804c080325900d9bc80140800aab0343b480f00811f390010f4805a069190003c02e658001c,
  0x19dd30005c080aa35001298807c10c74000360800cfb00ce9480960bb6c800061465bc0012054d68002a0e38a4001814ee2400e008308f5000814804c282b7c002c080406d0009a48012080026500b86080300322c00040080d3b10087c080320801d2300b26c80b208001bb011058804409e5f000820800a5703254482720800eb7001dc884fc080678500fff0800216139c002e080443f0099f080206240d000461d606400501802cc007840e58400301e69ec0016080015d08003b304a089001e03d9140012080017501f4e880542247c0002a09468b700002480628a70e8002e97440c00661c8180000c263448001e080181300ef34802608000ef0127a0807608006850a1db4808c0800f4f00743c806008000e50b5e9480c6080d82b0001108052038bec00b4080016f0110c4811636de0800962ac8cc0484080283f0566648002,
  0x9cff99000018801e0816b1f0001d480380801a7b050b948036080057700f790816059943005fc06723800840800cc701bb908040080059508006a30048f10078081174f00336081140406f800a894a20800060804ec10028748038081b6dd00014c804c2ccc340002080078b02f9b0806408030d7006f78804408007510060408036080089fa8f5bc803c08bcb40012080d2610007e88028a5b238004e02cc7c00365faea00018081630004a0801af30b4a4c80661bb290006c0810645000458806c0800f0d02f260802a082082100028c80068c6fc0000c0bf0680016081bcad00015c804e08013d52ea5e0804a08004bd00b4bc81a408043e700153480a6080041901d538835604b0d402f4080035f01165c806c080294003408380cf000384803e08002e30bf7b8803c0890e5d0000b080160f357c00060800359214788802608003d104cb04802e08005ab0578108024080109101bdc88014080d1c30017208058,
  0xa20d20006c0cb688000c08024af0035d0800c04f158003c0a2720001863b3100014080667d0076a8800a01d43c0006082d96d000648801a07ba84003a0801c8b003540805c08008ef494b488028080031d0f48a8801e0815127000b7c803012980400240800f0d066504800e052358008203954c003e48d4d80016051714008408188c500089480180508bc005a08006c573842080d88b88d004e808001371a0fe0803c080076d02b408807211c26c0012080110501cba082640935d8006a177654000c080050b05f73c801208002b3bd0d0880120a8f54003e080048003086f7f8001e0800329132ba480660800a7f010040805e1fe51c0018080017500aca4803817353c00280831f7b00005480800802a89000554802a08005e70a664080cc0331d800061c99dc003a0804b0b001a28802a3419ac00303cda4c0006,
  0x8099cb000d148008bbc384001202120000180805381015bb08030030fd0000c168818007c18f2a0008c0800d035d2ee880c4080050318624080a808000e501dc70800201cc6c004204f9e8000408006cd1aa4e0803c0805567019338801a01b814005408007cf100c54804008002a54f8e4c800c0800d8b00128485940803457009f0c81aa08034d301a328821c08316c90000c080d808186290004b0800e098d04003a084c06100030080b60812b3b000614802402be44000c51a924001210fa9000122c3aa40022225348003208091bb00910c802a0d0ab00010240810005408006a1285b2880327af2f4000405d81c002c0800277024e2c801208005651d614080ae0be87400600801a0500b1bc80126cc20000400800185009480830201b77c027c210374006410284c00060801c3d0f789081160563d4030c085610b0000348046,
  0x821559000a3c8148040a3402e8081a59700011481ac08009c7009ac4805808005b300d4dc800c083c24d0000b4804422d9d4001875215c00a208001c1040de0802208007bb0455f483a2080445100ae4880c0104d4800140802c770068b0800c08011470ea27880280803923000738801e041c0400122e0f68002608002510156f4800c2a2894006c08428210000f48054080098500386c809c0272ec00360801ee30011208006080097700ca4c80160820491000528803008005570067f8802408016190011408008085ed7d0000d0801608008690044c48024081ccb10000b48062215888048a0811b6f00021c80140800e3547bf6c849e080139300a400801c02e15800a82f6bc8002408007db0337b0801e080058f00b76c8012080e663002f10802408004690da418802a0800907004074802a08007b5044460800c70baf8000608011a121870c80a42b016c00361f81b800420857efb0003048024080003b0e19ec8004,
  0x47d700004080158f005358800c0977d000c2021724002203c04800601ac14800e0080096b122f3881d20816ae3000a7483d408add4700002c80240806d730002a4803c1f1bdc00be080d50b000420803008036b904710080aa0801ab90057f480f61bcac0000c080010106f74880300b0a9800160254f400480252b4000808004b10854e480780819e8b000a64808e0ba3900098080004909974081001011c0001802e050000601a61c003e0803071014498803a020ea404d60dcd6801d808000471bebf8803c0ec040004e0801f4900078c80e608006d91ff86880703fbad80020082f6db000248803c0800cbb009f40800aa61a84001408ad41100009480880505740092080009502365080180999e00022080b74700087c80b43f461400960801471029e08801e077f0400320800a9708886880480ed6b800301bd4f8004e,
  0x8009053abac881280801e4d0c20d8800a0801ec107047c8080122e94003408006df022ac4801408000a302b304800c0812f2b0009a480601f2d6c0064080f605000aa4800205e150003a09268cf00002480145560ac006608002e3033658803609239d100001c80541f2c1c000c12d6940036080085340d1b081000582f000020823f630000a4800a28d148004406c070000a0801ff3039fe4803208267c70001188018080026b8dff58803a0801e0b001e0c802006b67400368b98f8028208249c100044c82e604c99800981ffe08006a080052f00a2e4806c54989400140801a51009f2c80220800c91017a30802a0838a4d00006c801e07b3600026128eac0012080548f028e10800402ecf8006c1e19b0001a05714c002208000c101e558802a0800cf710446c80140800ce5006b0c800a080277f00d8a8803008014e7048318804891dd480012080a53b007a348092,
  0x9d49400382953c4006603848800b4080b173000380800c286e88006a08048ef0312cc812c08072fd01926c803e0801ec70cac408042080fc9500032c802e01bf6000b064e38000f40a519800180767e800067f76f4000e07dcc00024088363300003880280d57680092080399101bbd480160800d1f1576988008130bc80054083507700026081481a145000e6080183706d694815a08031c705b4d084e8024d40000a0802735008c04801a020f08001608053830020c480020631b800108c0f28003207b0d400ac08002e7a6cbe4806e051230003a080468d01b954806853189c00ae0815bfb001010806614675c001c08029e90005ac80205f657c00d26fbd28000a08001bb07137c800e0c64b80010080015108001cf06d6c90008080f21d0000f8803608007ed00727c8076080006b0800097024bd1011a0800f6b190bb485160803acd05d33080b4,
  0xaf474019003825c002c08009f702cdc4801c04f2fc000c080002f07bc9c800e15afa0005eb7bae4012c081d0bd00057c800602d600000601ad6c002c0800e1708aaf48052080025100bec880a4080d0cd0009d0810e80c96c01d401edcc001c81e46c00120803b03001410803c08602800060af23c000e080214900751080041d3c58000603b1e4018cb44d4c0344022f4c0048a3ed1c00340809b6300294c820608f69800160800d21040a7c80420b5e78000206b9b4000a0818841000ab080740803199004618802e0800d2d053a5482c40d4a54001428f7d4001c55b93c00440819b2f000a0c801e036680002a080068306953c8018844dbc0004080882100d7f4800c0443f4002c6bbfdc00760833ba5000048805c2187e0013c0237a8025885b858012c0801b9d01ed20819e,
  0x31bc800941992c00038999f50001808212150004a08006080080f016f8480608415d400346f227400b60ed5000012082c9b900016c801e08055b70044e080120800bb9001694807c5933ac006c033204002a253818000e6f2fa4051a12e74800081b5a3800280764b80050080163305439880122d3a84002262e920010a080003d08001996e5fdd002a081437d0031188024033190003408019c703a3688008080a4930005088064080af2b000330803cb4ca3800b6080284905b52c800c06640c0076033d38012208013d50c6f3480dc08f73ed00003c800c277014006608667f7000048803208015490038ec80b40803c8501d3fc80f408000f10198e4817608008e9023db881ba080402100e3048006080041b37f848800e080177b004b74806a081ae9d000258800c08045f5003540804e08a202300003c823c2f4afc01020b61e800cc5050700006,
  0x80092b0187f48064025bfc000e0804b0d0033b0800401f458006616353c008c0831a9b0001548124cc2afc0038964604001608010a500e6a080720844a77000054807e08015bb065b80802ccc2a380054080563f000980803c09b88af000008804c0800fd1003f90839208019310127f4820808001cd00c264801a0565a800d6449ba4003e39f62000580800277008fd080b653922400a208088d3009980801c0bd3a8003208221c000a0800c41482970801ea5ad34000c0804c2d004a7c800208fd3800127f255c020a092ddc3000040804c12c7f80140087de43000118801c080127d29aff081b0080015d01617080020800e2f6165048052080a5a70029e8803008002a108003b9008899033c080254f011490824608001fd377b8c8062080026b5279c080280492f000020800469a4021c800c0de164000608004550076e8805a080306709397c8004dbcbdc001e080052f0f3ff08074,
  0x80036d040998800208016b50028c4802e080015100fd3880d2324ef40014086a7f90000a480100800e6b017664803c08000bf1923e4800e02c6a800180801da7027868801c02cb50003c96aa28046e26c70c03f28f68e8001802b88800360802d89003f1c800a046068000204d7d400043c6c54004208f8c8000608911b70000b4806853a104002e080004306d1a081bc3f97080014080440b0013c08040086f4390000c0801408161030001a8800c080854f00578080480800ddb0058f0801616d5bc004a080823f002c3080060800347080035b00496d0012c4910000060802b9900fc148070077b1401ce1e3e2800d409b417500001081a208021950028748096d528e002ea080332b00263c80ac0808e01000564800e395768006c0803afd0115c080c608000fb0ff80c81c6080524502704880740411400004080c9530002e880061cc44c00260614600066,
  0xd32b4c004e080392502640080142895b80046024e340002678928002208b04400ec220d4400181db6dc00100800b7b0ffd5c801e1cd9a000862ac364008202db1000c8689f00005e07a9dc004206354000120811cb900039c808c956eac00e408000df01d18c819208048800de0f468400400800ddb00c054801a0809f6d005dc880400800fe90016988002080002b0800191100b95002a0827f5f000070803421433800060223bc00360822f00012525d74002426c0f4006e5df08802286350d803a6080e22d00170480680801e4f0013ac800a0800295048b88809c081056b003b70804208006d90093e48012486708000c08000c1080025904899100126b235c00240805e2b00033c802c0a699400040a3ef4b00000c803e09e9c8012c27b2f001661e82d4015e487a68004eac3d84000a,
  0x805deb0098f480140d024c00240800101080017f00fc95401c08061b500075c80480804eb500218480480802eb70095f480440800b57001b44804e08010b124a1b0810608001e7081dbc807203c1200006184a34000807397c003404dd3c0030253824016408003977d05fc8094552f3c00f808005c90ae0ec80168ea9100020080013908a2b0801802c180002e080083f06549c801e0890edb0000d880420800dc70ba66c802c08f52ff00001c81a8029b2c01920209b800c8080010708001b7151329000a081e5cf0001a4800c1ac42403e0219d04001208001a3009fe8803c373a80001e08052c90235fc806a3eb7d0004808002e7080050300a6e1001e4323e40030080aa83000624800e090c28004c0d2cf000b0238e70004c080409100142880487f1f880056228cac010e0862503000040804c0808c89000768801a1cf3cc008208001bb00ad70824e080001d08000e9111035049c,
  0x812b6b000550801e0802add0056a4803a0800e2111dcc080140809985002bb8800a38139c0048080067f80208c800e08005cf00f5f8804229a0f400640a7454000884d084005e0801c09034740807e0800097272b8c80de089fd6d00007880b408001df080035b03372100120800cc70032f4807e0801795012a80800e0859fc300005c805e09139f3000018827808115e70004a882440aafd00242089a3b500001c80e408001a3021a84809a08018fd05e1d08018080006b0ece80802a080060712591c800e0801a93062bd08022080574d0065dc801a0801b7300116880060802bcd0105a48018082687500018480040e2a6400320810975000490804208ad8400d0097318300000c80246c35340024080370103b544801a08049030005c8805808001a3066768816e05019c005402f85c01401e6d0c056808004d527e78480300a367400661263d8003e0421dc013208013ed004da8801811db98001e08290650007b48028,
  0x5409c030e0811b150004b880de08001e7016c34801c08facc003807cdd4002e08023ef0089b880080806ffd000ff8800a199ecc00020807b8b000260801e0349340004080059301437c801e080ebfd00246080600803457003360854c0598f800500803e7700f66880840922471000020800c6310a80150292e580004080010707b060805aae411c004e7f8f900074080ae49000178802a028c1c001c0986f6d00002480680edd04005808000a70800101764725000c165ffc00420c0f00000c3ff9a8001408002c50607c0801808005d500547080423d949c0054041c3c003c080c88f007054808aa6d3c80082080014b401cdc81ac08025f9023ce4835252771800f82d39b8020a1062ec01200958daf00001c803c40c72c00640803f6502fd54801ac1a320005e03f8dc001823220c0006080c5db000918803c080f2810006308020,
  0x8004254ab3bc80d20800e590036f080780801fa50b9d00812008001b1009cc081100800d01005ce080ee0800f0d02e8fc803208001eb00c6e0800c04faf80144082c13b000bc0802e5cf31c0018c5841c003c08177890000e480500adbe401962ba3100062044a14019608014bd00db0080740b274800ba08009550087148048a5cfdc001c292b9c000c080102b02d8c480c008008f902f424805006e51c012a78fbd000660801a3f0a4004806008105d90006548098080d60f0003a4803a080004308004eb0538e100805583a0005208001c9160ddc80140806c9b006a04805e487e1800e60814e870003048420080033b180de4802a0806c29002ba8801208017330118dc800c080b07b008a94801eb09a40000a06a7c4004808033ad00078c80260801a11001a50804c3841c80078a2b6b8004a2fa05c007e080518f0060e8807c939240000608003d10070d4800e3a1488003a,
  0x6a4a802d003a34802383003a8002408000d322f980801e0c405c01b8080eac5003a0480fc0800cb3054c04801c0467ac0006809d480044080146b00f3508016080fe630002348092024f4000dc080009508000a70227b9005c0800529008170802808013af129000808a4099bc0098080015d080055100f6dd00840800053a7143c81480805cf900090c801208008bf001e0080180802c81000630801408df580046082d0310005348008080064d6dd45c80d848406400161d6af0003012459000b608007c9266c5481fe08009590faf7884da01a594000a6c08a0005604f3040072198230005a0801e6d000e448030080844f00a60480a0082d493000654807a0800d0f0384f880881e073800366bd2340042080136920ac18801e08023270009cc80360813e3100162080a8552d50001e0790a4002c0270340072080017b04eba880160808d910005dc803e080028d013f70808e,
  0x80667d007cb08012712f2c00481257b40008080017b04b224802e08000df0800829012a51008a080008306489c800c03cc3c005a0800d8d0081908006081cab7000a8c8008080a2b3007bf48016081d503000348801408003fb01ce8080120816121000124800a08054df0002e8803e0801a7d08e6fc801e082590f00023080540823ec30001888028080062f02ffb8801e0800e2707e0fc800e156040002809de30000208002c50e6564801c080062b209bd480501ec50c003410bc2400ea08d4f80072442b3c000c080080fc3ed6c823a05a5280032382e9405e664fed800625b0d14002a0800641180e20800a08020b9031efc8050056dc40090080202d0e660c8018081e0e900149c805a20ced8000a9e44bc000c178e3c0048080e455000174807e0812acd002f708020083622100005080040806887000be88008080cf3b0075e8801e0806dcf0002b4806a080016f00eb3880180800035080006b0572b90020,
  0x25a2400040801a350043ec8006080028108002a1010e1900b0455678023e080cc9b00732c812208045e301c648819608a4fa700003c80320803cbf0022d8801e12a354000c0eb0cc00460800ce30051a8802604a45c0064080110502ad14800cc4b99c001e080019108001a303d2f1000c0802e19000b28804408000f1728bf080843bd6880088080067908006fb003139000e17b7bc00a008009e330d7c481dc26ba74034c0805597002c9480060817e000260804787001a3c80160387480104080398300bc208076265c2c00922b25b000f00801e4f002a7080181457c000d60883d590000548134399dc40004287484004e751fc800620800bc300a924803001dc4400285514e40024081374d000c54803003aca4000c0802e7f0adf7c800e08017a5009338805a11fe940694080164f02ffac80b654aa5000c408001b704a448803009757800025190dc000a,
  0xa4f5800480802b6f006a68807a27812c04f809ddcc0058582cfc007e0a29d80006034674001e0876300074a30b8802100ac44ed00000880f0080017f15884880281c2f18005404659000148a03c800647db9800032324a6c0028044de4001201e6180002082b93700005c8028080125f20f8748048080057705b8e480f601b378007208010690014ac8026d3c8c800880800fef001818801a08009eb4b4c348042080010f107de0802a024244003a0800a93b5c72880020802a8b0b8654807001f01400300804f9100042c801401a8f4001e6cea7001c808007cf00ca60825008011ab06c0c08008023ed000049b0bf8000c0801d7b0008d08036080314300051c801e364788002c0800655c54350809c5b9b980036b2ecd4001e025070030408003cb568788809c080033d080036d0200d1000808136b10023e08042,
  0x806fcb00526c800c0814d0b000d7c80160800301080032b00c841004eb9c13c00aa51c19000661239c4000a0800a8524beb0803008012fd012b7080780dc560000608004fd5ed424800ed28678002408005f3007310800a0802add015e04809002558400260816f39000370800a43a364005004103c0130082112b000fe482060801ec5002bd080600807e79004ff08246080051500727483babc14f0000408003770074e880ae03a074004816bef400065df570000e080f709001274802e08000b50144d880fc0800281028da0801e080e4eb000e64801258b600001808006dfa6c0b08018080016790f96080020802a6b05cbac8076332e50000e08104090012a480060802033017768809c1feb3000100800373008610804808000b304a16080249a13b8000c1656c0009e0800b51040bac8028060e0400060c7ed80014033580013008001c9080020b0443a1005008017c91d39808064,
  0x8106000cc08006830171188042080a7570004ec80660801ebb0049c8806201a734019808087b3004fe4819e06eba8004c080a6c9000f3080420a9b90300000c802c08a556b00004c80542396fc004c080004704bf6c8002080e9510048d080a8080052901a800806a03da4c001204690801c8147ee800aa01febc011205400000b6b3fc84001e0828da1000088804204856c007008079cd00126c802a08001252be420801e08000a302f304807e080dc3f001d88803e110c84018608003f50057e0807e22846400340800d130e2b6c802a0917b8000c085e02d000090806e02cf54001c080131904622480208d491c00a6080025f4d8410802c0801b3102bca880582a7f0800060803605000ef48002080184d04d46880cc080c7bb0004c080400804a6b00054080ec080045db48a3883340800a999a680081ee0bae043000004829808011a528c3d480480800b23063f3c80620812371001d20804e,
  0x801525051f68803c84fe900072053c6c004c0b511c001e661728006c080dae9004020806624758400141210c4001c088da4900009c800681f4f8003208003fd05e3dc804c0c29340030080017b4860cc807208029a1000648803e26f4ac003a080138704ff08800c08006d9002e2080140851f2f000158806408000c5741870807e22455c0018065dfc001e0800a8b003618806022d238003654d254001a08004693b43b881a820b8780134080060d02aa9080a60cdc140066080004308000c70cd66900620800bfb00928c8016080b687000d9880680594b80010080010d0124f8806208687670001848004080321d00c30c8026080263b000be08012d15c4c001e04bd40002808003b30115508006083429b000114808a268f5000b60848113000134812c1d17f400d2080b893004418822608007d303660c80060807fc3001b30800c0801c550015a8801e0a47b4100000c804e,
  0x8ca51300001480121705400042080100302467c80360805eb702893080400811a13004cb080da074cfc0022080092b1b46688014bcba90000a026844001a9b2288000a080dfb50001a4808a143940003252848403b272b538006003e1480078080089b1511e880cc080003b08000fbb31ed1001a63304400120800a1f00a238821c08001df01b3e080ae08095090018dc8078080491f0018f480c046c2ac0012cb5c7000460800f47001f14801e080006d1ed12880300b1dc8001808005c9020c58809c08000e90835e0800e0801d2117683c80d06910bc0026080080500f6b8806425e090001208005f301b6cc804a0807e41002f68800a06044400a20801159001440801208000d3021294813208008bd004968801a6013c4001059eb24000208280fd0000e0804808000d3042b9083600801aad1db810823405e4d802760801e13000ed4802a104218003c08023f90062f08024,
  0x800c2f01b10c800c08067c100a2dc805208023dd000fd88012086b8090000cc806c08b037700003c802acbc59800080814651001c488046083a0a5000654806e080063d12fd9080a808fee4900002082a09f8c6004120782ac0006427050001a3deb9c00600811a1f004204820a03e248001220abfc0022080010760ab00802408003379294d8802a0801e7100192c803e0825ab30000b8802e08023d500102c802a0803059028d8880ba08006d301ab2c80140800c0b0015d4808e080060d637680800c4a5ff800840be86000a4080008308005fb029fc90034080b27b00267080965bf6bc000e0800f31014198802804b40800300801c2d018c78808c080025749676080a223144c003018acac03280801acf03fda480b6024bc0002e06972c007a0800709003110802a0802a250005bc802e0800551080085300324103a40800f5b035728805a080221b0149ec80300f6b24003c08079d9000454804008becc0044,
  0x8004eb002dcc803c0800923cfad1c815e0800679003950810816a600001e08a41c100001c80fa02859001fe7f1fdc0180080161300305480aa080004f080013d039281001e5aed4c00ca08000d308002d7073a710086080dbaf0001348042080a829007220809a0f1ecc00b008001fd4b860c80d01ed2cc001a08002230135f880060801cf908602c8028778b24006c419db4001a06b39000360803001001eac810c080020b01bd14809008108ad00018c80a4080565f001204806643127800fa08540ad0001a4808008096a100172c84b612c248001c1e24000014080055d1799f880160b4f8400380801a6b037dd4803a080062b00565880060da69400723a4298001a081b3b300061c81da0801e8f069fd08070084975d0000f081ac05e64800a6080cb3b008e5c806c080094d0041c480620800d212fb7f0800c5259c80016080292103b55c802408007cd03348c800208057010032c0803ad0d16c008c,
  0x8000d314ba9c816006264c02c623034800340802cff0008d0807e08031ff014fc481ec08156a7001284813472f15400b83b9acc016a01aa10002408003473704d8801c08a5d0001a0816d270000ac801005aec4005c080894500112c802e08079cf005fb8801e08007b5002334800e1343b000523a9ca4001a08103450002088094032670009238987c007208e07802140800c6d20ca60849403deb8003a05418c002c0802867072f2c806a080122301777880e40803e29048f90802a052a94000e2bbb600018080118300ba70806608022e5001964804e0802773005c388018080100f08c5b8804c08070ab002280803e098fbc007604a89800189a71d8002408000c1080022d0142e1003eab692c0280db4a3400f02668bc005008000e50364fc800a0c8190000e16a8fc000408000ad08001f7063cfd001a4a00c8001e080508300075480dc,
  0x845f310000348024069424002808005bf00fb7c801808c2d19000084801408003e508004090064fd007608001b1080045502ee49000c080982f001050814a080028100c0fc80123af3c8001a080040f1ab3c4807005141400e00800dd50540a481da09f250004608035a100050480061688b801140801cf900d1108084266f5800d408014d500b9e080364d7d640016082536d000258805a0801ad70008ac800208012cd000f1080881b258000c008000a7024900807267cfd4045c3de99c00021402a00030080023b0113008040080006d08dd80803c08009f7005418802c046f3000360b7dac00160804a810045a880380800be144af98811a08065ff00527c80a00800fad23cd6c829c029cd400120801a23000e988016080006b12267c80321b9d88002808009a30061f8801808001c10d288880140858745000160801808220850007f080344b7968005408176b300012080680801b2f00205080ea1bbe7c009c,
  0x801d9f0079b080060811333000234808c080056502129c8006080146f33fc2080b408040a30042b8801c239a0000500fc920000605191c003a0800d2100696080320728d4004c09c809700000c806078f7ec003608013570b70d8811a08087f7000dd48342076e0001b235ae1400960966c5700001080420808b0d00061c803a0815f85000b888002081d30b0005bc802409c194006608000bf038c60801c0624a8001808023ad0008888054083c7e5000150801e0800b3f01176c800c080038b00cd148048080a1ed000cb480420800b151bee98801e026b2c0234035a9c003e66513800060c05bc000a08007b501984880f20534a400ee080f2690007f880080801f9107a1c881e43ec6d0006201f5a4012c07916c02e21f81300034082532b0000788098083adab000188805288ead4001205403000260800f0b3537ac80a804eba4001e0800a49691d1880ba,
  0x135f680010080154906961880ea08000350c60b480aa07fc90009c080da0f002dc8800c080016100cce080420497cc025008058f901584c83f2080556700183880cc570a4000d80a037000180eed2000460800d0f0433ec8072082334b000270809c080d40f0003a8806e2c79ac0036080099b171ef0800408005ab0074e8802a080acab0008c48006640ed8001e08027c500198c800c080157f029a84806c08185950005dc806c11205c0066080062f018b2880ea080010d0ef9dc8008081d1970000bc800a0800565cb8740804e047e14003c080052900452480180800c6d19fd64800e12b3200082080132d01686c8042080002b099d98806c18dc8002d84f2ef00004080521500d7e880560a2814012a08028c1001938804202c7840008080546100034480164236a80032102574003a08135af001b90828208340d90000cc806e04cbb0001e6ddbdc0010080abbb003cb48012,
  0x90f4f3000044802434734400ac1da60c008a08000a32538c0830c14f98802fc0800199009b90802808000e50ce820802c0800805c4485880240864e0d000040801231ea04003408195df0020f4800e08017770ec4988054548db00028088c4cb000120801208000ef15aaf4800208001b108001d300b7390012080d77b0021ac805a080295d00c9e080ae080949f00ff74812c08000f12cd20c800a0f64080012080025700876c802a0803e65012ba0801e0809c2300018c802c0800a6702753c801e26b9300136080089f16596c83601efbc4040811d57c000808013870a0edc8052a7d420006008c460004a084edb70000d4800a0feaa80074234a1000187d90e0001e080e1cb00386c8010765084008ada5e90001a0804133000e548006080049d18ad30805a02074c0028080015d027ccc802a0805e69000828804ed94e14007a0342f8003008045ad016648800c0801d210008b0800c,
  0x800ed55cb950803c08021590e0988843e08088510001a4806c081f13b0006b480201dca2c000a0803ae50011d0801208061c9001014802c08058d50004ac800c08039af01922c80120840219000368801e0c370400160801bd9166b9080384980e001fe0333740346081a797000df880185e56a80056084b04d0000ec8010080128f0faf2c803208082df005ab880a64d4fcc0152214b38001608063f5003f84805c080064d0a07cc8058080044f0fba54802c5c6eb4004e08095b9000380800601d15c003c135c4400220830cc10000d880f80879f9100002880fa01f4dc01a6a40db8016e0800d870017bc82d608013ff000d0080780ef1b0001c01fcc8000604bef4001e08093950003f0807a02cf7400120ad12800460800623010e0c800c0a1bbc00120803835016230810e08028bb058e5480f20234b000b8080011939aa4080c6032e14001a5474800006,
  0x1a5910002e0800d790ab2ac8012080030500fb70802a28fdac0032085e2f7000028800c0807baf0006a080160891ad5000024802c08029d5006c0480780ddb9c00ac082ff7d00056480cc08017230052d480720800aa9037ff8807a0e9c8c00fa01c4d0015e080624b000a648048080065302b9cc803a08001a5476df0804408025ab003e68823a080166f001ed48022083154d0000908026080016f1efd84808408026c900069480de080152522352081301e4a40024e0813379000ebc8070080425b005424807224dda0001e05fe4400325fb940006c08004c1003478802e7d7f0c002a0801459005f28800c031fe0002a067c74004420a8a40184034e5401922173c801ac0839857000640801e0a05140016053c58005a06b5a400140a37fc00480804c990107bc809a03d4e8000e080094d15a78c801201d678002201d30400a4080087101876c802e,
  0x82dcef0002408144080d44b0050b8809008086c300055880481c696800088cc438000a087844b000144801208004097f0bc0807201e144000e31c9c0005408005090a2868803c08009a994136080be08001a505de7c80020636200256080d21f0018e4808c02e064002a041b28007c0230d0004a909e74000a08052ab00f1f880620582140012058d000046084692b0000fc806605b8d800683e7c08012a4568f4009e080bf5d0004d8806c0801d63000a10801e0801a110fb494828e0803847000db8810c0804b0d006900803c0801ca300205880aa04c9640016080026500f0d880120221dc001e08005d1087078805008143270003e88130203fb801b2aeca24009005285c02260803ebf000a38806608037070039cc80540b871c003c0810efb0000fc800208035b7084e18802a042d04002844034c019a08117df002cf0819c0800b8d00c6788014,
  0x8000890b69a0801208004ff00dbcc809803eee4000409e86d500000c805a1110900020c4de7000700800ed11aa2d081321bc57c01be18c43003be0822d6b0000cc8140080021d31a53c804e539c3800180a2cc80022090480f000024802c0918a3500001c80420802345009d8880a20efeac003a044c70007e0c8d3c000808016bd003af480e40801b831962ac800a48a2d800a80588d8000c9dd4600044080016705ca6880040800175be3ef08096084a6f30003548024080092300216c80020801ae3006248802808047510008e880a2c2e254016a2260d002944539f800040802bfd002340801e0804f6d0144548002080035901ec808016086184f00024c80120804f87001d10801808001f3081f0080a8080df5b000150806e43f304002e08175490000d8800c08037c9017ca0802abec9bc00563d682000180800277028a308078a1e9c0015a07299c01e6,
  0x2fd380024081ef890000d080540803bc30218c8804c10425000ae182c040330080812f0015fc80067bf138000e0800c8331bdb4800601a54000460801d89008bec803c08010a30081248062b5bcf800d2787d6c002a01d6000598954510003cb0f0e8001408056750033108042080d28b00025c800c080010f01d95c8048d953ec002e020358003208003c70066f480ac107034000208b1ab500006880820800a21005acc80201a61ec01c69e8a2800fc08121af0001e0803c0838b0f000078800c08000e3055b30804e03c4ec0080083aac0084080144d00d7b4805408028130023a48040080013d07ad24802ad53450004450c6d800a20808b2100d0fc8040080007f080021d02948502341fb5f40104b51b0401080800b036b22bc818c01a53400340816439002b5c804a0800dc91ecb5080280802a550351c0804a0225040060042c7c0046,
  0x2bb660008a08001af01a16c803c256aac011a197a60021c34e408010408024cb0045a0801c080188f281bf880686539780030080864100e018800a08002a103f98481340961540004074cc40024080005308003550ef8bd004e0800805007a70807a53ba9c0004080194504413c806c08359830004d4806c080125f00d4948098081fd210002d481e60619d800ac6443d0008c0800b4700449880a80b1a7800240910d0b00002083b40839a870004288198480e6800165353d4002608000679f0d3080400800191080046302d33100961bd23c004e0800b1b0041e8800c080290300561080e408010790045488042080876b008d3c8048084eec900003c805c07654c00160800d0103279080180801ebb1581c08048081a7d1001ef0800e080199700148480247e566c005808060cd0022448264080006108000bf07ac4d000808010bb0c3a1c803c08004bd00babc80400800d8100f444805c0808acd00019c8004080142f07ff7480aa,
  0x1800007600380805e081bfd300171c8086030a280010080fc290051a8803c083997d0001208014024cb8000a08080470003e4802c08011590a1ad4804868fc7401c8021d7c00be0800aa903ca50808608003d12a89fc818008d995700007c80180881e4100001c803008122c000a8c8d40004808027a7000810806e0305bc007e08003a124257884bc081bc37000be0805e0ae42c0096080023b080096b006ac9003c08000131ad000806c280d28000c0dc6b00036081ebe700093c800608008c31b58f880300808ba90033a8801208007b5582384801405869c000c08041e700037c8028148d94002008081310069ac80d8080064d01f1bc803a08136790022208006303e7c004226ead000660800b9b00ddc4810408002d7111754816e08004070341608078080da5f004c70801883a4400066080130d0031f4806a080808f009f60800c0800ab500e4a8800c080068301cf50806202347c001204c7480034,
  0x161cf00058c23340000c55e2b8006e73049c005e0801069075db08090a00dd0001e0807f3100ef7c806088e684001e0800bdd006df88026042cec000c40422400eeab87480006038c1c000c08028c1000bf4802a08003cb01668080ba0276e400181fcb3c0032079948005808006d39355f880e408012fd0eeb00803e080045d00d87c81200e4cd400162320f8005c08033b9006e6080120aa44c00ee23b3e000020800fa119b734804678f4b0001e8ab754002001ec8c003a0800059080007fcdd161004e08205af001404802c080134300146c803a08005f33a306880480892f69000048801408212cf000440803c2d22e8000a080067f254a9c80f008078d900174c801408bbac01cc08000e908000f101e1ed05e40800281cce8cc80280800071039594804a08009e37d7ae8805e080133728ff2c800c078fb400200807edf00182c80102de4b4001a,
  0x8005290200b4804624d5480024080024b31680080a80f705000aa0803d3f00583c81860a489000e8645480000e0597dc00280a146c000608002ef015d08800e036c140124080058f39d9ec800c0802afb0020f48012080b8f7003b8880320292ac0016080f70900019880080801fb5020918803a382a1c007208012b5000ed0800208000bf47b574813c04e624035a3873c002960801e1700512c8084d39f94002a2ef4080010080017505b428803c0800d85060ea0800208c3fa1000074805a26b07800160802f05000dec801a080065b01bc88811a055114006a091b00003e080095f03765480120800e2f01d66080400c87600078080013d080029502c6d10038080013908001f306868100240a2a880006089566f0000648004cd3794000e083d6e50004e881d2082b1a500033c80602d3ad4000e0806f6100b008801e8c00740270491d0402b82e730c0006,
  0x9c1c8005a521694000201a2600030080028302444080121729c40036080650b00bcb0800404e8e8003201f37c00220b1480002408000a71c61e880aa08016250290e4804802dc4401cc087385500012c80fe080dcc7003640809a7f54ec0362082461d0007888190080028304540881140800053080008b700f81000808001cf658a50809c080340f000c9880040e6c7000500319f00060084730002208a95c500006c80b466abcc0020082f29f000334800c2988c400280be404001208005a71c8d38800e191e34001ea8a400005e0e08740066080010f04f8a880080801ea1075668807201b8fc002e080032b0f13f88192080139d0147e4805c080452b02b8c4810e06a1f002d606423400160781680020191fa8001608adfcb00009c8056080b71d00154080181cebf00024083ab8001c7d4db000900279f000ce,
  0x80026908f7ec8022066888005660cc9400220800dd500f5b8803c14cf70000208257f50000648012080026b0f149880ae085f095000224804c0803e2f0009b4802a0801df51a50e080020800493004a84801630a3b00218b9960003720842935000044841808000bf080035b067c8d001e0d84500008080fef50004a0804008004d50077a0801449edb800100858a230000a8800e0301e4008208077810013c88006080685d0031bc80240816c2d0000e4801a0805dfd0007d0801808011ab017800803c0809aff00023880f00844621000058809425278000200c49c00040080059928e6c0801406c0b800420800d5501a4ec801c041ae4001e080031d03ae608084790fc800240800265014eb080b45fcb9801fe0800269030264808008065c500428c8732080049d015658800408000710862808024080003d08000e313468900200804a23004fa880464a93c400780800e5d01175480421734d8000e0215bc0082,
  0x68ebc018208000ef08001751a7bc9002401feb0003cd73eb8003c19c66003520922c7700002481800809a4b00108c81c277722800061c8c9c0062080269b00602880580801a9303310880983a57e8003c08001df08006b900d731004243316c0004567aa4001a083cb0b00007080c07b9530004006c27000a40685b80028053508008c0d38e0002ea9b7a400560800259006c98803008003b303a0b8801e71af1c00283a269c0006080890900d0e0804a080189b001ad4873c080095902f184808c08000d30800355015d250030082df1d00050c802a0824811000cf8801807a048003a0800dff166014810e23df1800d87f0278000201bcec001c080170f002dcc80aa080a897009f0880520800fad03d554800808021b512c4ac802a0229c0000c0807fc300db2880245c5ea000060abb3c001e08066d1000688808a56fc440046bd8808003e,
  0x339fc4000641f0c8000a08026dd0005dc8008081c26d0001348036160d98006a27213c0020217dd400640802a01091adc80084e67c400460d34d000b09f9a900076043fd4001208005db3cbf40803e080500300a2ec82940853fd100034c804c08003730f156c80180800a570aead480a2080b327000150800e0800bf500f89c807c08002f90ad274801a5791d80016080024b2c8c74800c8548a4000c0800665016164810a0803701016e68812408293a5000990800c03c3780038080669700228880724c9f1c005a080006b03553082800848a0900015084a4080148d0824b8813208001a5183b7c80140d76b4002e0d2e4000080867e01000070803a101a6c003c0fbe8c001408002930a2c748172080027708006c5009c19000c072360003212f00400120818e7d000118800c046c0000241fd6180042080789700057480400796ec00841fd6dc0048,
  0x800655ad45a081a62a137c004e0800049033958801e2737cc006002cd2c001e121c000010080074f4cb8a0800c08005cf050628806608020770008c480064290f000c808022a30f73a0811a0800397020d7c837c03c6fc001a1360000016090c84007e0803d2d00d7b8808c080002b0800097085e4100160800757068e5c80120f4710007abce684003402103c006c5370b401f20806217001ae8823a095031300002480380801ad700d57c801c04c5840008087074b00017c801608004cf034200800c395a18000608004ff12195c802c1f1cd400366a40f8000c080016f0b5900804840135000164d7edc00062b0f98008c080e005003ca08054aafd5801de20cc94034a04f6a8005e066b7c0078080539f00402c807e019f800008080009702a79080a00800065031e308008143a2001805fd4a002e008367f30001e0800e,
  0x80b11f000934803008003b906d9fc81ce08a5f4900005881780802911008a78802c080025700e0c0821c06540800f608027c10086cc811435bd8401da080003d06b74080480802573000af0800a0344f400300800cf119851c80f00835f8d000204800cd1de04000208002770770c08016ae1a7c00d20cd95000560d064c004608002a5065838801808025b10020b8802c0806c5f00545080700251700012080063d41fd6c8032203728040613b06c000647b590004213284c0014081eb390002e48016080ae2b0011e880120804847043f4480c80692bc0058089680b00009c802408087c70003e480080c0de4000a0800595009018808c08070bb000d10801203d69400a808026350029bc814a0804f09001688809a08001f700e4b4827c08075b900d6d4800e0279e0001608a48c00680ab754002e68e06800140b6c20001008000b5080017f11c10101e2054cc4020e,
  0x9af5c023c02d61401f20800d0f0012b0815608001b10100e4802e08001eb080033b0109c9002c08001bb00bbf0803a0801b4100249c804233931800608126b80024080c9df000a5080200802fd1008630805807968000140800af30052a88078080e02d0067e8808209b1cc00180803e57062b448018080062b0d5834804a0802e2d001f10803008009057f0850803608097a500203c8010080010708001bb1d33dd0110427b940016080377506c16881d4082babd00075085c40a8c480042080050b24501c801e0801a17236808802c4b4f70001e08025cf052b94802a0800c3100fe60800a080793f0003fc800808208510000a480342be6fc00b6080018d08003ad020ab90016080040f0347ac8068080ba410086848016080016100ec40800c0301980044159820000a3c2184003c0860a85000294800808025e1000fc48006080314300f18880309dffb80058082952b00007880141d2540002a0801981000a5480a82a0184000c,
  0x802905005984801ebc80480006080022308002e701580d0034522e34005a0800377231f90808a08024b50041c4807208002ef005da880980b7028000a21ffb400060801feb054c188054080013701128080a8080184d04785080240808ad1000e288014080645d0055408048109a50001803be00004e5231b4005a0800a6f060fb08012c5bc6400040807b5f00593480560804f25005c088264080221b01a690830408008bd0f2fb8816408086170044c083360800abd01a29c805ad99e2000285439f00024023c8800322dd9ac0006080597500fa58802808128d5000af8801805fe080014294d300022bdd02c004e08007db009e70803607b9840036027558007e08043eb002eec80120827563000e28800608001c9025fa48002081da05000a288012080062f39d264805e24ecb800660800fa71158cc8036488d3000020801cb50170d4811208016e500e3288170080364d0063f8829e,
  0x77edc0000c0804e9b019528801e08008db05f0b480b2080098500a368809c0ade5000084a66c0000602338c000c0804fbb002b3480dc12d02c013e0d3f08057c109770008c092378002e02b74c001408034400221b36f00006080fe4d00015c804808a67fb00003c801808e05c002c080024b10844c80180800eef005a74810c0818b3f00111c8008099d1c0018080067f1ced6c801c08000d3031ca4803e0801337002090809c087518700018880063517c4005e0ae810007208f3913000024801e4900500008080233308570080180808b130001d080120803f9100119c80c096e2ac0100039ef400260801e4d000da0810608148ff000a8c818e17bc4800060803e63056134801e2692900024c3b10800181e0598014808044f9026da884d00801ff30b96c880fa08004b100cdbc803c08287b30000cc801e080396b02b1a08012080009708001990586450014,
  0x80b3930007b482c81f8bdc005c045634008208002e300d218800c9eb860000e034e740004080472904542c804e046aa0017008002f5045800824608009c7019f64803a080006da8ff00817c496eb800220c854400085ecedc0022080b25b00039080080871dc10000e0801c18da58007a0809ef500417480102181b402368b248800540d2d00002208046df0024b4808c0c6b54001608000e508002b3050359003004dbc800201f69e8000a08001330849e4805a0800ec31aa210809e0800a1f022d2c801c0801ab112887484a6080098900b09080580e676000248dbc28001e0806d3f005874804447c9cc004608008330060a880ce080056505677c8054113584000c0801db30030c480400800ffb386d6c8006080240b04a820806810b1d0004c08656570001c8822409d2339000010801c08014990029b88008080035b0372b8809a080092f005a0c800607d3b80014,
  0xab2fd8001c1928a0000c3b9b98001a0807589014204805e200000d46b0488002022564000a080043f01d1c08012080326b0010bc801402c014002e0802795000a388038080059f011498800a33bd240024019bcc000e08000ad08001af02d6b1001008001f30800233035431003c027c18003e080d6af003b8c811a0800b5d01a3c880d8080074f005fc88360080246708ef888010a03368000c139740004e0801b2f000ce4803c083112f0001a4800e0800e6b0012d0801c166ed8003c0c4260009607de5c00740815d370002cc80100800377006f84803c0801391164e4481342d692c01980f62fc01f2080195b002768802e0805ffb004b9c8012080001d4d2db88048080035501342880b0080095f8232c88078080005908000f103b859001608018e5002034806e0802975006790803c4c0f2800ca0800a619f0084803608019ed026268800c0800b6f005640800c037bd800420803f0d00048c802a080d5650019508026,
  0x279d80122080254b00077c81305167d400080817d97000f8c80128a5d80002e07a34c007277a540001a0800551c4f8d4800608067cd02080080940201d8000c08008bdda7b40801e080044f1a2764803ea115c80012086c8ff00015481987c7354002e084fc0100004882a207f87402640800f17035264818608070ff008d40800c0804ad500404880a0080146f083988805c08146b90006b08082080d99f006d4480a41842d40064a68e6400020800df360aa18802208018f5036e1c8018080020b0e30c4800c0800175010824805402037c0030490ddc003c425eec00200617cc000408418c0014052aa40130081636d0027e4800c0aa2a4005408010f30037a48056080164f0f0950831e0bcbb9f0000048016300000396f888803003f258003cc2df9001280800167018dc0836c8c0288002839b1180018080007f080016101d3e90038332d280030,
  0x8093190059988046080061f007e24800c0800e3b0056dc8042080148d122fa0802008c2efd000020811e7adf24002c08055070011fc82e208000c70484188408080431f00339880ba08005db08007eb002b6d00340801a1701b1d4802c080150500383c80405312dc00660880065000078801e08000d313374c802c080069d08333c80828fb6e000325054fc002207ace8000cd3f0e000268f67dc0016081bd3f00025880e40352e0003c080050300a4b8801a080035900aaa48064080169723ced48030080055d0065348024080e95f003eac800c08004cf019e24800808860e1000034802e0801885004c8080ae082aaa90000e480320d664002160457fc049cc7d1cc008c08008511367cc802e31fff8006003e4a80038080065500237880400f0228002c0804bf7005a20801e191e8400b8080a18d001134802424e25c000e2ee430004e039a6c000408004630646bc80d208242bd000c488018,
  0x2f09d0002606d22c00280c7524011a7f20c0033008012bf0028e0830e0800f0d136ec4804608003a10914888002080834005a08001b7030800805808000ef9fbaf080d20802fe702da1481080800f670118ec802c16651c00c0024284001e08002410800259011c39007608005e720dbac80ae079740003242cc5c000a0801241056aa88098080312d06ba9880240810181002cb0800a027bdc0036088792b0001508006038ff4004e080083f00e508801a08050ef00050c807253bdf0004823848002100800151080044500bd21014a0d4a1404440800049080010106e975000a08000e9024630800c081520500073880200802ce100c938801e20af7c00220365e800746ad690005808000c11ef0c080600800827010800800608001df037fec805479b7a4005608012df0f05e08186036b2c000a0800449138d8080120801dc5040cec80300800a851d6e74803c0827a7300012c8018080079d2c367c8026,
  0x8013f900185880340e1f90006e036f7c001cc52fbc006e041120003a2657dc001212b1d800060801f670028bc801e08015410375c080140244d800300801b0500d1f880c6089864002213f3c8002408028f70032a08008080413f007b1080280800b15007d40803e0616840016805608001e08001151e822c807e0208e0000c083560500007880620837f8500019480b808003592b266c800c03bd3c0080082c851000224802a0800acf8cc72880a80803edb01f168823803ef5800b4080002f080004953ca01015e08a28c00460215e80156023fac018e0801d95001310807008002f90a3dd0804e0800d0f0e96c48032080012500ebf080cc08015bb016168805808000ad3afc3880420d2e04003806b764006001ec1c0040080186705dc5480060800059169428802686d394002a6dc388000c172d50003c1abe88001e08012290031348046,
  0x8001cd06115880b408000e9022bc0805a08000a705466c80c60800191018c00801408001c9010208801c0800683030a2080620b0e7c008408134bf00152c833c0801139005d1c837e08098b1001ba0801e08007c302429c806a080004f8e5450805a085516f000204801808003372a05ac805c4f82b4004008007e13cb904800608005f317d4088024064320003608020c301503c808a080009d2e9560802624683c000a0800107015900802a11715c00140aca8c001c032b2c00300c8bbc002415015c00140802c3900a634800a0800ce300eb9880380800c5f3f3608801e0801de100265c806c2de2640040082460500114c805a7d4810002a0801da700213c80363004b0003c553cf8002c08008bf001d20800a09f802500000c808c0801645000f2c802e08012b90124c880542a0cf001226db8cc06b826f96400b608054f7000830800a080017f0267cc804e080050b003c60800c0805e2d000e588008,
  0x140760008c1bd04800640933c000722aba9c004e328d4000c0045fc000ce08006531199848190080ec7b0000fc807208060530016e082e408004eb00da1880600e7448005a080b467001bf4801608006b91e9a3880120a8e6400321c9f90003c0d21880052080145900828c803c08019a3000a8c804eabd5000056cd7464001e081ac1d000ff8800a49287c002cb1c76c00c40805e31004644800e09fc98006a085439b0001ec81b85d6eb4005a0800191028f10816e06872c005a40cb800370135060012e08006a121ab44805a080f517000490803a04c6bc002c0888c550000c48022080f40d000180803e080122b00161c800caaa55400308116540048080a26b00cd6c806404b45c004e080017f08002c500bb09001853adc80096a1cdfc0030081070f00036c802a0813dbf00076880440800833003d00802e3aeb94007e,
  0xa2dad000087c5340008a0c5d640040080069d22f08c80ce251b10008e080100f01805480a208345d10001b0805402f3e800560803eef00ced48102080039715aca88184088965d0000f0816a08008db0048f480420804d81010dc8805e038afc0174080041b1140e480360800b1b0357d880d20a570f300000c819e69a72800320805aef002c848028080497300422480021ee590003c1086e8001c08021fb03d0208044080152b005e8880c017f8d800160456e400180538bc002c08048130012948016081736b0006d88182080ff8b0002e480ac0800eb100171c805c08705130000ac82e808007450e3914828e4845f801980355480016083ba130002ac80563828b000520800aab0021fc802c08036f702d9a480460800f29504288801e080028d04b9e480247a60ac001e2baa48002c080026b0aa450801808e4bf900002080165bd4fc0068087c757000094801e0af590d0000088004,
  0x80035f005c10800803a5e0000604876c00be08001072b5f78803e08b84f9000014803a0803e87000b28802008371e70000c880785831f8001e024be4002a299428002e0800871002a848068080399501948c804208003d154c99880ca08002f5031d1c80540800655025c8c833ed8058000b216671c00242c922c02840332ec02800800fd109b1848026087c8000040804c6100e688803c080007f0800355068a01000898add000d808001010bcec080240794f8001c08001fd080031300ad41002608077f900a924800a08000ef05b4a08032175d2c0030087d33300007c802808000b504a00480542db034002a080390100045080440807039007d68817a028d0c02086502d40014082d4e10000dc807608062ff0051f0804209c24c0006080011936042080440268d800360808bdb00b53c80d0081be1700021c800208130b7002f78804c08ba9b300003080a4093ed8007808015971b05788034,
  0x8000bf080013d092c29002a080a153008a6c808008022310216f4802e1ac0b80098080433900039880480800293078608800a08029a70006e4800c495eac005a91e4680026080d8d7002204800a953358001208012b900468c8030331644005a1987b000aa08e76c700001c80483735ac004008005d1093a5c84b60907e001200800f4d0353a0800e081231900020c800c41b63c0018418c34004c08004cf15483c806e1cfd9800f40801525005ee080ea03d97400846583ec018032c2d4009c0803b9f0352ec80242e296c002067075c002a330fd00024081c3610000c8800c034190001e2aaeec0048080009d08000bf156d0d401e080292300bd08803a080fef3001524810a084725b000080842008000fb08001af010e4100580836e8f000150801401b908003008000710800119272f69000c17f990005a08065570003048016a57f5000b008017cb0fb63080220854805000144801e,
  0x800fef0020ac80b408058a3012e6481d455290c0008080092f28fa3c804608002411e5208808601a4ac00180390f4042a14cbf8018cd0ae800084096b28000616763400182ab61c006208009ef3036f880ca08002bd017e2c816a2d58d00096080077301738c800a0aac70001e080038b07a1b4803c03aa4c001a0801a69026e58803c080b0bf00019080180825e730001c0809c02ec48004008001c100ad58c00e080100f05e24c8022080a673000fd8801a080170f04f5bc801e080ea71000148804808002c565a15880160817b7f0002dc80f01cd7cc00ce080931f006880801870c5d000520807bf10092dc81aa080b7d100502880181a062801940801091107e0081ba08046b10185c4837e0800067051ab080da0802239000a84806c0aacbc003645c278001e67cd6c007c08003d7015f3c801e080a39f000738803e086fec004ea89370003608039fb001ce48046,
  0x3eaa8004e080052f4b327c800672630000080801021421bb08042893b9c000a08080bd0003788060b782680018219108002a08002a503195c8008080359b00190c801e0803e0f000c38808e86a894001867ce84008c08004930b567c801c080004708001851c61ad001a0810c1900053880e804cc9800187330080032084f27f000034801c0800119240d5c804e03ad40022403d738036c08004b10800655003fe100a00800745145b6080300a7a00001a615c5c0004a6248c0012080132d10e960800c0803f8b00f648802a080b62f003bf480d205d2d000560802ae30009ec816c029814006e0816235001cf0803a1725fc001e0800257006d80800c080150503a06880140810ab70003408030bfbba0002e02d09c002a137e500014084c0f30002088016080d427000534801a0802acd0044c8801008035990234a880120a9bcc00060a43e8003c0800a570812a08006,
  0x8054eb0051308434cf8488005a3920740012080cc910001d0801601f734000e080597b01071880229104f400241ccaf40104067f4c0022080580d007ef08050230bd000220644ac008c2d497c00240800a750020ec80de16e1d0004810000595e384080280a5cf0001e3fba0c002008005cf037594806a89efe0000808039dd034070804099cdb000260801223478c54819219e0e0001c1befb800964c6f44005409bfe6f00000c80540800de53d559486ec080051101fa2c803008053f5000fd4805401fb8c000a0804799027b88803c080067f0c4080802408007138e2108802c0803ab702a3e0801c,
]

theorem S0 : RSFrame.seg 52065188000000 52065188998300 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114000105115401154005145104104154555155115555555545155515545514555555555554555541555555545555555115541155545555144515545154115555555555154555555515555545555555555155555555545555545555555555555555555555155555555555555555555154155555155555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555155555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065187991808 0x0 D0 7631 = true := by decide +kernel

theorem F : RSFrame.finOK 52065188000000 52065189000000 52065188998300 0x410400000110500114000114100000414410014410104104000000110004010004104000504004000004510000400404010110004100000010410500104400010100100014014110410004500410104500100410004004100400000010004400504510000010100004414000100100104010414114000400010410100010400500000114410004114000105115401154005145104104154555155115555555545155515545514555555555554555541555555545555555115541155545555144515545154115555555555154555555515555545555555555155555555545555545555555555555555555555155555555555555555555154155555155555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555155555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065188 * 1000000 ≤ n → n < 52065189 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065188000000 52065187991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065188 <= b) (hhi : b < 52065189) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065188 52065189 RSData.cov b hb hlo hhi
