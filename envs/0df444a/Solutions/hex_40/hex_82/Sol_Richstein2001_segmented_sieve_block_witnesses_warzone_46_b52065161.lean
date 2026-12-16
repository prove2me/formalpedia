-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065161
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:49.682607+00:00
-- url     : https://prove2.me/submissions/60d69d9e-7665-4079-9eca-5e6810c5e51d

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065161. Every even n in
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
  0x801e8901789481b6610330013e0802fdd001acc805e080071300a72880780803ea102a7c880ae0802543014454809608000df080033d01fc81005452d6580030690d98000e428dec00062f9b3000940804bbf0034c88032080094d09d9e480160f36d8003c0805b25004920800c02f80800200803ae100d6a8804c08012c10026708020872e100016047eec00180804ed70030cc809008772c00141bbef400702f3ae4004a1b4ad8010008004eb013c9886320800b93178b1c81c60803e6501b3a8808a08060bf002acc804208000fb264b10800ed85b64001e058b58005208045d9017d9c806e08004cf01bcf8807c6cf1800038080632f0150d0801c0802ce104a208803002497800121620e4002402cafc001a0801b591033588030080015b04d5488018a37b780012080860f000e74801c0801bbf005e8c803e0941b000040895c8003c0bd4b0163c,
  0x1a51c000c080dcd3005134806a4207980020079da8013e0cb534003003cd94009a080ec6f000c18802408053870030f0806008003e53e47b0801e06dadc00080bacbc008201f7a00006084690f00006c809047907c02880800617012804803295c2c003dc04a02800020800b2d00143c80365ce7f80004080052f52ccb080180841d05000060800c087d74f00004881ac343f10002808002dd074ca08024322ab8005401c350002a08000df084324802c080e44700058480240809e33003574809a08000c108000ef06c169003ca21a10007a46e434001608007db026790801e0800371017a6c80320bdeb0003008002e3079db0801e46e16400a8080a0750090ac800c2b90e4003a726d6800361956fc0044082f2070002bc801e0f0898003c08a9d000360804ce100d2ec801e08032a7000868807608abd9f00009c82ea08013810e676882d6,
  0x802e2500a870803c0803c970003e880b8080c15b000978809008001fd0cd2488228080018501678881c455ff90002414f46800340976800020209d40000a0805da9001e54805a982f680008050a28001e01a7ac003008036cd0082248052084b3fb00016881700915380060080155f0043b88006080011908003fd014bcd003c08000610d82fc805408001910236e4800608087b30091f0807c0ce4d8002402d690012e0801aff00d51c811809263a700000c81920800859046f20801e0a0af5500000c801a0b6990008a080017b176e0480342df03c0368cf2854012a191130000c07c338000808000830800301054179005a0807f6d006a04801617a288000808028030088188016177ffc008002ab0c00300800e591c23bc800c0827e4005e080028729a378801e081dcb700018c801e08001a5080043f00c7e10024281a1800804ba3880046080001308000652d45b5003e08014710023f081ce,
  0x801bf700148080ba080821f0028cc802e4570b0000608070570016bc80120804261026b80805a081e967000bc4802a0802921000618800833cb1800360802fdb00db04812a2da39801f2080f42b0007ec80a28b5d80000c0ebb48001267fa340014080158f003f5c8036080011b2cae3080789c76c0000652808c0012055030006603e7ec004e0a116c700000880520576fc00bc080079f002ccc801608030230884a080020801337037f94803009cc5c001e3c7e40030c0800293045f3881c0081ccb1000798800c080005307d1908018c68ca000502ff5c0001c08019b10079388026080179b2b2adc803408036e300f3b4811075413c005a080004fcf3100803a08016450019d4806e061ff00048025ea000768648340326080092f021808802408d97f30000208040080005905aba080ae06786c00300298ec004e6068880042080f65b0022a4801a,
  0x80c0d3000130804e3426dc0022080035500aef0801a08c1e5b0000148028b8473c003cbd9264006c0801997002304803cb1ffcc01220801ec1003f4083ae0801979002404800a0800301019b908002086831b00007c8028171f6c00a83fa6ec0090056364007406cc8c00463fe23800300800445095148802408016e10010508008528f20006c1373d8000cd37bd000060248cc0040080023300c30c80304c25ac0002173f8000ca32a804009008043a9001bb4806e08003a14809108018080045d6481c08010241b60003c08003df490218802c0800823003e50804808005ab4f2c40813c080009508000c1048cd90098080685d0192c880460686c4011a0800bcb03a4888056080232f008f0c80e402bd140070080107901980c801208149db0028208240084654d0004e0800803af30001612e43c00ec080448f002abc816208001f3023068829208009f70022148032,
  0x80629b00fd14801e3cacc8000e08135af003f1c807e62a1700048080009d1f63a080043fd2780006231144002a08010932adc68801e0800d8101bf3c821e11c2c001980806265008e70802e1a103c000c0801f9d05391c800c08004b109cbac802a08001fd080026900f631005a0802047000c54803008002cf06d05c823608004e101d450802a0800bdd01c714838e08001d308003b301c5c1002a09b7cc00320b4cc250000088088080019103bce8807408f2621000010804cadf9580044d1d910002a4532ec003a080019940e0d88018080013708001b702881900021fa0b4015a373d40003c3fb08800263180ac002a0807c69017bd8805e08047cb000b1c8024080002f080003d2abd55002002176c04ae0fa848019485792000180800359009af0800409424d5000018801412ff80002808002e308a630804808002bd008d608038080033b03ef30803c0802c09018128824c03d8e0002812477001d0,
  0x80009d01f038802406f0300054834b58005608046b100bcec80ac080694901910480e408001af080022d009e7d01f40809ef9000d94856a0800f59001fa080d60c9c6c00e60838bbd00072880780811713001a0880061c5c940076080064d0570c08008800a700028080052f002b2080300800329004f80800e287a5c0030085fdc700017c800a0804bb50004b0801e4759140026735f580010082a71b0000d8802408018b90f1e0080360800c9500411c80380a7e7c003408008db5bc02c800c4418340054081faab00020480fe1bd60006c0080007f02d280810e31ad1c0016199428002aa3c41c0024080008302fdb4801208a7bd5000048800c439fe00012814dac001a41c40800c4080155f015180800e080035b007a14801008220e5000474801e39a008001808002570418f8802408001df18beb080020aa48c004605ee0000140804e95005188803405e6b00036,
  0x800a630031308372080125f0056e484b6080010d012520800c080a373002348802e0800bc300312c80020303b8000a080160f001f2c800c080082905025c801e024c0000066ec40c006e080121f26a518804c080144500408080560800167120b248066080b40d00140880641b0540006202993c001c0815bb100017480060805215000cd8805008002690ee088805e01ee3401fa028f1802b0080049d0b84b881740800013189ea0828a20e4a4001c02931c00420355b000180e83e000120827d250007bc808c080b3450001f481080803e29052064809c080005909e1ec803c082265d00017c808408bc6450000ac80240cda079000004802408007550c03bc801e080120d000e908028033d80001830e9d000900816d3f000bd08042acdb5c00200801a7d050f8c803408021fb0073ec809207e1600052080004308001752533d500660201f0004432c9180016080078b2ca3b48012080122900241880c0,
  0x80010d02da68801e03225c003c94d514007408172450000a4804601f5f0000e27f53c023a080f02f000b0080ac08003fb00aed880140844807000280806c1a3a98002231d49c00020800c5b00bd20800a4dc58c001808002232c90dc802a13e4f800140802d4d01ca208070bd774000323d717c017808053f5000c54801408005cf1ed13c82860828fc7000978801e0a112400323699e8006c0834fc90003408262081470700033c801e046a40000808000590552d08054a857b8003c08013691327d080f60801537000b5481a208010a3000ea080d4389d98001c0818dcf001080800204c874000c08041bd00133c80e80f698400449dcbbc00ca08101ff00112880068d5e1400900800edb00a7f480260ec800001001dfa000020c538c00341dbbb4001a020b4000540915619000038804c08000830282008018080055d0ac3b08050,
  0x8009e306ec58803c2832f00210080122b0031508050080062b08b9d080160800727003a5c80c0d237bc001a2db3300010080700f001dd0800e0a35c4001806a754001c03fb4c00865f452000220803fe9000f9c80aa04c708005408098c90025a081a208468a300003c806236b338034e08e4bc020408004090050b4803ca8fc1400167643700012080007f0201fc8014080018508587c80664af72800120800c2f009a2480400800e21518bbc801e0800d7901d688803c08a23fb000060806e082ccc000a080163930e790805408063b3001578809264f784004e0ae98800280814ca7000be8801e03c75c009c187ecc0006080c07d003be8808a083c7c00420643e0000c4f378800b6264ff4036608026ad002d10800a0800dd512ae8480da080769f001e2880ca0801f3902303481460800329401b488004080452b0040e0809c0800277023c888078,
  0x80091d003640800c1c7638000608023a7016c9c8046a243b0000806118000cc08009fd050318812035fdb8013008024cb076a288090019f68001ab874f400288a71ac002408002bd0aebdc807808005fb010c5c80120801fe10010f88032122b24001e080de4f0008a8804873a8e800a80e56d8005a873ba4003464a8d400184d2644031408008ad03a51c80660a66e800dc0243f00114080051b0526988144b10de001e85ddff0016e0800167012b5c8004020124001a08082c7000448800410ac100020a69990001015d83000660801d89004a648038080824500d2d480240800e090402bc802201a6b80048080191b00859880a208170e100026480620806ebf002e9080b40801a03000b688328086d4800202f7f8800be0800259128bbc80800c774400cc0b827400460b24b80048171ca80150,
  0x13cc0400ac080010f14a834803208b37a3000050802a080576d014ddc803c080275f000914801c080565f0004ec805a080039703bda88008d84648002aac4e64001e055bb8017e0543840174080071f0d0f4483021559b0012a08040310004d481868a46500060081d8a5000e70804a03fd84004e0803335000820803c112f88001e01eab400dec19cf0002e837b940086444ab8003406a6e00042082df590000b4803008831110000e480360800c0b360ff080200820ab300077081a202ad5c0020039c44001208050b700215880066a72c400d85ec24c00a0032d9c000e2566d000b82be9600048078ab0015c080079f0124c8842013e588002408de0e500003080b408003b98b7c2880240677a0003e50197c00301c7654002a082139d0004f0801e025de400a607db38019202493c0002,
  0x805c75014474801808087c7000ea4805e08000df00fed08042297ce4003208294dd00005880040f2340007409ce980082089bb210000cc81d60a550a9000008807802cd98002e08004c7010e3c80ae05238000a40802ba30436d882da08010af0d8fe48036229e78004e0803a030003fc800c08037df0229148024ce5524002abf2188003e080033d0800a210044bd033c080f35f001b1c807006bde400060801f8500d518801a080181d0056d4800608013d5006ec8800c08007570279108058080016f08001b702076100ea043344001433cc9400d6080ea110001088050073a4800ba081222f0005bc8310129bf4000e08407110000f8801e3abcac000c084bf0100011c80103335c400a20bcaf0006c286428003608002a1080033b00b42500ea0805c77000828819220c1b400860801e25039928814e0800641013cbc807e430c5000d2080d0130005c48032080b687000298806a08030e501cd048044,
  0x80020904d78080e408039dd006158807c080dea70009c081be01e334009608007612e2868807c72ed60007209a616700000c8066080045d0ae6f0802c08001b101a168801008005db134a48800e92b46c0088080019129d81c801808001e71f2954804e08008692bb900801e5fcfc4003cc4ff74003c080be9f0002ac81880437d4020808000e508cff4800608141c5000168806e080230b002ef480360807853000ee080364482940016080016101a568800c01a430001e268c8c003e0ad848002e0cfabc00200800bb70016ac80843d1ccc00a60714a803600ade6801dc082421d000eb08022068acc01460823c00064080146b32c5f88014080519700f370801c080137b000fa880840808eeb0002d0802c08015370012b8801e027bd4000a0801105000eb8804e0800c7701121480568d0ee0000c07131800180801d4b000c688090282ec800fc08000bf0283c080d2,
  0x800a3d0dc2608018080028d045cf0804a08008271557dc8052080296905c4d8800e080207700aa54801e08087bb0005e08040080008b0ca920801408031db0035c8801c080075705af00807ab7e77c00e4080b4c7004934800a01aa900080080089f004f9081c80829eed000260800608006cd0065a480520801583097d7080260a24cc004608002570136c8807208360e30001ec80aa01c9a000640800e6b005a1884aa15e34c00b036253400060803055000a788058080a24d003f7880022fc704001e0801acf011fa880840800dd50021e0801c944328003e0803805008a74815408000fb03e514801e081152500265880420733bc0020088926100006480160800683003258801a0800757016ba4800401c284001e043560008a08007db00e7548014081187f0000dc803c08507830001f4805a080bb3d001748807c080032b1404008006080046900abcc804a02eba000120802ba50052cc815c080178d00328c800c08000c7d30e2c8276,
  0x8227f500099c80260805419012bc081740b3c68036608000e3080031d00fdad003c1bc524000c0e492c002e080d1c3001f20806043ede0007408002b32327d8804609d47c001204ba380024080008308000e30edf01000e3b0b6c0036080146f005d0880accf43e00030080a8e50002408146069b6c00a208002d708008330050510048207160001608019ab1388948078028aac001210a8e0002a9af854022e40b21000502719d0001e0e29e4002e0243180042087908700005480360804513000918800e21a184002a0800a490543888030080ce8f003148800c087db03000160809a08018f511e34480de080bf4d003b1083de080042d104334804e848298000c08009f523dc00800e01ff84001e0239f8001008016e10045d8804a0802c8700056c8012080022d0083b08006080040f00b1c4804c0807d8d001bfc80320811d800a008003a10860e882d6080b92f004ca4819e,
  0x8004a97ab7b8800239502c003601c948002808f8380002080023b0ba284801c046fec00420815b8001a0814f4d000244805e08050c90031f8806c01a910001e084e38500015c80144a544400585bb3b4001208007c9005298801e267c54003e06cf20003c6c036801441245a0005a0800251531ddc80e2bb4b08002c080062303ac30809a8518d405cc4fe61c006426147400080800161080033b0153ed00180804bad026b7c80280822b8f0000cc801e0801a69001830808a0802d3b0a49f4802a07ab68009c05181001680806e450025808050081cc510000a0801e081ac470003d4804808013931edd9c801602173800320c6c77b000004802201efc0003808e8e550000108064a613e8001e08045f700579c8080022d2c002a080040f446d28800a0ab804006808026dd000ed480220827c2b0007b0825403b8d8007c0eb1100012,
  0x801c45090da880ca0800b1101d9dc806c0fbff40048080475d016a348006080006b08001c1476e5100ce081d2c1000274803608002c5019f4880fc0803f3b0077b081240801525003ee880420b9fac000e08049190017a8803c08001370800301013211001275ec5c000408bfa400380e3b84000a0c7380007a0337240058080160700729c817008009a9003454821c08268b50000d4824608004071ba6e8804608004e100e9ac807208056330015a88030073ab80012080f1af000ce4803e0800abd03fa78800a54cce4006e558d4801980801511007fa8800408018eb062be0800829d850003a6f69cc00ae08006f70e3f40808002114000a003ac800078511650000c0801253033c188042944094003eac79c800060210bc0006082a9910006a0805e15414c003c0d188c005608218e700008080580816d7100033081d67b394400e8080468d0273fc84fa081bf230016a08004,
  0x15e2e000240815869000bb8801402233000364ef11c00060800a85001888803008009c78b8c088028834fd8000e0826ac70007048066120b2000b2078ad400200809a9d008864809611bf10004008000fb080010f0108f1007a08042cb00698c8090080139d0351d4830c089f1403300f71d400940802b130005ac80020802c6900d0e8807628d4b400ae57e490000808007b5017480805a080205100080c8030080682d0128248054a57dec004c08000950869f4801e0814543000450800608001e7010b0c801a09116410000508064b92b48008a1b6ccc0002080030507f6708028320280004e2c0f3400180801c73002e5c80140777ec001c0b3ed4001e080048103ce88803c5a1fe00032379b8c00842c96bc002a33046001981f681001cc1af3e8000634a2bc000e8f93900084095ba8032e080417b000cfc807a,
  0x800fa3073d4880180800eb1247c5880c6080625f011fec8094080006108000f10c579d002016580c00120801ec500a55080cc081a7af0010d88018318a2800063500e400360801c19017d10807c084583900004881b00855a53000048846429c95000042b13b8004e080010f04007480440801a7d00091c80420f3ce0000a0800a490185ac80240840c7900021c805a3e049000120807eb90004a480f208008590020a8802a1068bc001608005db1f288880080801607088768803c080a1c3009f80801659fa84001407d194007211db08011e8ebf54000e08023a70026b080060800053049dfc801c0800175115d4c80fc080063d0062dc86a208001510d75b081140800815020358800c0800175113370809808229cd000d008064080f281000498801a1591b40006074c18000608002b300961480303eafac000c080e3ff0003d4802a0801d1b01cd2080300807735000dc080840800209009008801c080492b018d808090,
  0x8000e52e27b0800c022008004a43d624001e080518f004b3880823d4ff400f2080028d02daa0802803e670003230ad5400120c0dd8002a7989d4004e0cd28800060c42a4003c08017410c9a3c804608123730001f8800e0802113000bec80100d478400321643980078380f0800c60a402c00e408000d30e5b6480345fbd9400607b6c0c027c0800de70249e4803808311e900035c84720457b00002080899b009b3c8066080a387001120801c263fb800180802303000918809c080346d074b8080180801337003db080920800493005a1480400807577001c8c806e080047f017150809008e47a3000010800c0800d210214a8800a841b240012080002b09daa0805608001f315eedc803c08e27c005a04ca48001e01dc8c00c6080748d000340800c087ea2b000038802208005171c2c54800c2927dc004e11d9900038250cc00024,
  0xddb20003e080035508003a9006a0d011208010fd01e48080b6385ff4000a080060700d20080200a27c00024068a98006008005c900770880100806ddb000d98803e0854059000034800aa2cf180138080046386eab881160822dcf0005848024080c82700025481900825b29000234823a025a7000ae790b9c005c08001bba7741c803008014211422dc802469f89c001006330c01c26200d0026a0c864c0014550ebc00120dfed0001203141400060805f3b0096e0807c0257e800b00815bab00302880b8028d58005c080005309d3a0802208002bd0151ec801238644800140ac450003a08001a51a7714803e51c620004e080664d006554800a035bb000680805df100092080060816af90006f484c60809d9f004cf8801e05099403001d928c00020835a5300005880dc0800d8b021630801e0800133101c64802a08000bf081540800e080163d0057f4809a,
  0x8003c7bd8a58801c0800de513e5108014491cd8009c0800a9f005c508046080115f035184800e0847cd7000038800a0806c5901da6c80180803d1f0401c4800cba150c0008be38dc002461ebcc00ba0806191006320800a03e61c005408003d7029a848020080041902533c8022080137b0422a0802c08066970005988034080004948daa080140800377055d48805457d270005408595cd000148807006259800b6411b3c006608001df00d670802404f53800f03531f802880801f0103804880540803d6f026ef084080990a8f00002081a808003c70800827003b710084227b0800120800f0d008964802a01d3d0000c080813b000558804e554ed4005408011d703f06c804a0db46000100800137052200800e08074e1000344801e080cbdd00077880401410780012080269b010d4c800eae2d98006c1a6450003a08003f112a9bc804e0885000002080074f003c6480ee5904600180,
  0x80032b0055b88024080004908b040803c080d1870004588028022de8007e08000a305c79c804408002ab04f9e4805a106f40007e0806ae1001eac80a6032f28061a067e14011a02633001300801951007c50806608001bb10737c806e21eeb8000c47981000100801a890348908048100000b215340804a18e65c001c08011a7050214803208018fd0033b08124051f7800120a1bec00120800337a72b00801808fa30002620f21c00243f34940010080599f00816c804a029048002a82aadc005a080077352148080940805a1f002c2880920864e5300022c803683648800280271f8016e2511b400e6076ff0002813cc80013e06b514002a08004bd351ed086c001aeb000069cfda4001410000ad236a948006083b900078080023b1c1f00804c5d7578000e080e6bd000fd480120800f2901e9c8801e77b8940012,
  0x4837a8006c08110b10020f0801e8ae2cc001e080033b080042d00551900068407e4003c083d04003a93bbe0033218928c013e02194003d608001b12c6a3c80200c509eb000004802a5ffb000028111c90003818f740000a0800011175c14806208003a90c66b8804c08147e30002708018036120002c0802ec1001b8881a4080089b072d00804c01a8f800200806601002cd8801c0a1070000c08002f5222978801e0800593006dec800e023a800022070adc0024080a00100024c805417076c000208004cd004628806c02c2300174080013d09788886540a8ca0006c0806511000a5880100801e9505d798806e3f59d400040a6e0c002a080026903e85080a208000f10145748096080a9a300a74080201c9100001c3bbe18006c08000c10d6470801295aa440018080086900243c8020080043f01d914801c080146f0bb464804e6f7bd80080,
  0x4a6158003a08002231ac124800c080016f0177248026080138b009380800408003290091f880966f4aac001408020a1002be4806a3b32b0003c02839800260befcf5000004812c99c96402820882e8b000050818608915d300008c8012080009d1160008016137f7c00780c786c003c4153d400a80812ed1000114800e0800125080022d011b0101ae36b34c017028bbe4002a080179f0028108010094058b0000308014191f4800fc0804aef00fcd0800a1858bc000e021400001e08003c700638c805e159d08004808006d9125778801808022db03f6a88018c996a800366e19fc05f006b12c01fc0801a110137f4801e08001992b85b8801e080741b00693c80ae11400000b008000b5080017f01fea1003414fdd800560306d40054080085d07bc1c80160818bcb0007c8801e12480c005a2b2a38000e08092bf0033dc805e08030df0006f0803cbe5d380008,
  0x3e3aac00281469ac000c08020c5003bc4805c22d41400840818a910002d4802e080010d484608802601db7c000c0801127186a3c801e081073f002fa8800a2bb4d400440800f95017b1c803403096c000808000d301666c805a080058101f03080360b5f4c006c0800c07134e1c8138267cdc00780e112400940800bb71b678c82822da7a001dc08009d99faeb881bc08001e710d410814203966c00180800455003d8c8038081027100014c809411729400300379ec00500805cbf01adc4806680c8a8002a27b3a400466bb8a8003c080006508001bb02e441001e08110c50009e480fe080017500b1388028080078d004188803609c35400440a4f24003007f98400163ce8f8003c082c5bd000b4080200800a1f83830084de080040925a69480d8080050b012e7c80060801aff0613c8800e02372c0010080014b069c6c803c102534000e080009d06fcf88030,
  0x89d7cb0000b880361c5f4c00664777d001080411a00072023914017e0809b27000e4082060800b890d93ac810208007cd0028f0819e08008cbb3905480d80800eb71323ec80460801543000ac88026080ae130027f480780292c40028080138706c15c800e2f2c30000c05a868002e15cf0c0030081c427001a1c803c08141d9000204801802622c00b4043434002a03247802240800b5732759080820805fb3005ea4803c0803f8b00318c803e43ede8008a0801b47001a0c835208181970002a080de4905b4024008042d3027114800c0800be901ac9480c82ab6840016954c30001208002e708006bb005995000208016130ae6088054080dc4900338080460fab840002080079f0ab3b08030081dc89000df08054030bf8001255b6440030080035f6c3b7480420850711000160807808040df000b30804e080011b3d4fcc80061287f8002e089ef87000054803809068c0030,
  0x80ac39001b04804608002d703c6a8803e8bc75c00780658c4001c0801c2b0a16ac81b00800c2f00300c80aa08002e7a8881081c6087376b00011480900afd1c00240814c9b001884801e16a6400014085b73b0000b8802408000c5036dd0802a512bfc002e1189e0001e084e3af000324802c080107b0dfd44800c3d92740064906ccc00560800c31039d0080a206cab40096080041b21f9b080ee08000a3080021d025b8500980804043004124846c08108430001d480e0080271703d0b4807ca369a4001a08058f100f1c0803c080015101b0688082666864003802b4b40004080422f01ff4480920800eef02db98800a31ba7400361cd89800cc08004c100dfb080060800f4301e66c8042081008d000600801a080882100035c801e52f3f0002803d2c0003002cb200038080050b01c0f08024080033b478588801e150d24001c080004903c71480ba0800d030753c080080c2ff00024,
  0x3449ac00029b05f00036081826f0000d4806492718c002c0800455030c7c802e065868010a3f84dc00b208000df010890802a08006df008124808a08b320100001880540803d2102b1a0827c40a148002c0fd010003a08005c9015d7480443adcbc000692f558001c09cff0004e06507c040e080131900280880e002af880034031ad00018080048b08004a3003b41005c0800815012cc8801e09c117100001480480b4874003008021c700bbe481ce0800503046cc080420800c5b8c478481c602a1b0018204475c003408021b50d6e848036080040f2c4768800e08003b9a4e564802a08002f50321b880ea0800985003e0c803c0802a2f0007548022080138b010e48802a08009c700b0f4805408003f50800469004285000e0805683009d4080045c6b980048d9b4c8001208233fb00096c807858176c0012080023926f07080e00800a93027130812a0b3f6403200258ac0024,
  0x800a8101e6c080260800d4f5dc77c80b250e290002a08000674ff9bc800602e470001a0800fbb00716c80a002ecec002608004a3ae8b90c4f80800ce5002680810e06a124003a08010f10dc710800c28d118004208000359f360c802a081399f00150080c601d9ac002a077fa00026080039776276c801608005993b7e88804408007eb3354a0800c5078a802080801db30090a8800c1e82e0000e0808ac700106480a22ee2800012080b62f000914800c08000f102c11480d60809b6300058880740805b2b0005508028080002b10ad60806e080e3d100097480280812c490001a480300800269060f84802a73fc80002008005d1018040817e0650ac00f00805afd0007a480e41e30b402f003f95c021c4e2eb40006080122b0216888034080120d004b3080080800f290ed80081060804f490004d4802608002cf080032b014759001203004400100d296c007e027ee80050080181d00f1b8803a,
  0x4b781c005e0ab22800620803acd006a7c804074c97c015808010f10a9aa4840c13080c02c0083cf0700046c8040080022d007fd480120ef538001208010b100354c809808026ef01994c80040809b170002dc8042080e72f0002588086080241700385c807e024e50003c08000a70e62a880ee0801d350624b4802a08006410d23488030080134302a8b880cc081c2a10001508014080025f08003a9009e790024080033706fc80807e02626c00280c810c0086c512a80022080079d0377ac801a080032b021d10809a0801a3f0065948032038f08003058469800d20800b23ab6db4819e0806c5900fe988238158d48004809d218020c080267b0010c0817408423800467ab1c4001e08006110539d080320800c1106e83480be08000e50b3f1080681a90200040082e1bd00012080021ecbd40022443a78000811ae38007e080263b00dec48040080035b02f4fc803808000e504d444802e,
  0x80b2c30052648046141d8000f208001cd03876482160bae30001008008f50057f0804231536c004a08009f566be48800a0824d9100009c80063f51d8000c054000001e0800de50234fc801e432b58003008307ed000258800e17abcc001808b94c0060033b5400a0846c9c004208563800081dded8000c4244b000120800f4d0ca6c48010052824003208002091f51e882a4346d40053641acdc00222d6ff0002a080385300533480200802669000e5c801002337c00240800fb301800c801ea404d8006c563e80002642c32c0052080099b00c870804206a9ec00380269a4003a08001c11550588020a43978004e8962f400ac0800859045f848008447ea4008e064f08002c15e590002801f020002a0832ad10001a48062041e280064253bc00018080efad0002708056,
  0x2681940188062c84008209316800444c24d0000408008bf064c9880a408016b5004de080100801087009780803c080232700fc48806c0800679002d90802a08043f900c2ac801808052bb0020f4805ca5e68c00300c1dd2d00000480100800623004a7c8054029094004a08012fd29c0388060081764b0003388024966a30004209c91400123889b800420fd81c00420802cff03db8080f0b9cc6001cc1125d802b24a6eec00540802f75001d04807405a8fc030a08014d518ed0080aa0800ac134744480429da018009a2a15e4000c08020ab00f7bc806e08018eb023500808e1bf21c000c5f145c005a0812cdf0008b8800837b968003c08002dd0515b0801e08527ff0000448016099ab1f000018801a080c88d0007948040304c5c0060080094d017dcc80860abe08006408030b9046860802c080036d0158f88124233ac0008c08044a1001d38858e,
  0x4e8e040036080429d01c2e0804e08000c502d44c8012080993100446080f00801feb029f0081c82f01d0012ac22f5c002408005773506648042b032b0008a08026c30ef3c4802408006077f6dac8020080c893007b5c800a080045d09312080200805bb1000da08082080175d023e8c8002038a08000a936f2402340802ccf0228b4850c0332fc002803daf40044080061109cefc802e08001df00a710800e080358f00e8b48006033bd80036530e4c003c24c94c00060528b8001c27f0c0005c08018c70052e88072080730d0083d4802e080026908002930338b90026081140b004e148012080037100ed088090084290b0004a8804008018ad005d18800c0800b5d00c8a0808a080eab300059480140800b9b08d1dc809a03e790005c074408000a080328d07d994804e0b4678005a01f0440002560ff001b4080330700b47883c8033538005208000830a6a04806808012af00baac804c,
  0x8008db7ab9a4801208038410435f0804e080003d058fd4800c0804451004f8c8048080b119009edc80148dab2c00600a06040012128600006a080006d02aa2c806008004c72a99b4804808024bb0809ac808c08000e30538ac80300588a4000a08000bf08007e101f3b1006e08113650033f4805a0d8f400046088e53d00003c828a6b5b2000d208109030032b480520800481009e8880c6085b0b500012c82ca0800f0b0033a8804e080398b0120e4811404d5ec001e12b6580054080e755000f9080143396580024080041900e020801808003b900d97080300840faf000050800a08006d3112ca4801e08068c50012c0800e0800c2501c42c801802bacc004803ea94007204a3000060080099b0bcd40c08a5fbe2c00223528d800f8ca8d48033408002ab00ed3080ea080b07b0042e4800602a7b00020080183b00bb1080960905a40012080008b119720806c042a7800162358840008,
  0x8269f90001d480c80803be1004aa4809c0835fc004e08007e11418a8802e08009f7074f34804208000a7080032b0316f9014a08000970802a480d80800047038f04806208296ed0002f080d6080009d02472c832c08003fd004bac804e0245f000340800347170e3880ae377b440014cdddec02e6453738006c0812b870005408002074af40012081ce010008a880a002a7f80014034c900024080c385002ba880d802951800180816897002e288028080155f00b0e8806e0807dfb00b1c480240804bb5003fd480d008011690e163c80a2033f900066080da3f00044480200cd79c004608002ab8603b8801e05cd5400248f5b2400620813171000770804c167928000e13f3f400040a0a9400ba08020290421e0801a08018ad166e8c82a608019ed00236080340713e806308b2468001a080007f069a9c8004080082301830c802a0e2ba8003e08028bd03b15c8046058bc00066,
  0x804903009a20804808000d3013830801236c4bc000c0800c5f360eac80900800bb700345c822a081054300016081002f41e0015208042d3010f64803401a10c005602c998000408002230073208014ab1618002808012230014e880242d2ee0003e041b94001015cb04002c27a5ac0066b53ca0008813d0d0003e0fe57c00240812e2f002a8c8010088a26b000024802493f33c004807607401c408012b9000cf480360858c150000e085ec08009490c45a880f65bc2b400780800c91017a84803208002a108002ab0233490052614b5c0006080559700664880500800bf500eff8801891be08001c019b90000e954db4005a0811593000440806c08003050fe7e8803001ea28001808002f9094bc88042209b1c001e7f7b28002808001df0160f880260c6b809000004801603f930002c187fa8002e085766d00029480141f552c001c,
  0x78995c00460800d3d013c6880980298a8007e19a36c003608e010013608002dd01266c8024080b25b00143480b608006536ae5508028105ea000140800dcd55e03881420800e6b03b5a480200803d370004e4818c080325d003cdc81c668c910003602967c009c039834023a763f98008a18a644000601a178002a18897c001e08006550162d880080650a8007e0806427003de480400820a01000114801a08008f9011f488030c498c8002427dba0007ebef8f403d208003b3cf518081360801231104d5481140fd404000c21cec400140422fc001e060590004e05902c006403651c010a037e98000aaf077c00320800eb7123080801c23bf380038037688003c271c6000720800241009304804c080758900054c80323a11800070c5e4a0008608001fd03eefc824a1e78000030,
  0x80061f6ba700801e087f00100004c80240801337022394807008001a508001b706fec500320800aa9003fc880100800b570768788096080044535ec44802c08002830868f480d01dbdac00d208019b1052cb080320ca5bc0166080782b0076e0846ada3f44003611ed20000c0bbb0800060e324c00460805d47000ff080500800e5900a550801e080003d05f8848018081ce890000ec8004080392904632c812698a27000480225c000cc0845095000138807a9f88dc00ac31010400480800b6503923480140c03577000004804e080158f000ef880160e9d24008c021d1c007c09598bd00000c803208003d701580880400800bfb0d3e488030080214f01c9f880d4081c0c30000e0806c0800c7300b51880fc0775900550082366f0007b0800604ab2c003e08149e1000208809a2fd26400860a85af9000008808462dfe0004047ca60001e08003131395b4800e080032900a318800a160fd40020,
  0x80368b00254c800a4d74c800060801625036aec80180be19400fe0800eb1533650828617805c009c0f8e44005a03cf7801040808771000cd0800a0802e2d012f84800e178f60000a0b144400a808001cd020154802008021850268fc801e082784d000080802408018351b9ec8806c08d94930000208052080e27900029480a8080f6eb00020481dc0ad2840118289b8402ae087026d0000288030080b713001f888048080187d000988803a1308fc001e0815ea7001f0880545d072003680803ba50012b0805408027550019d880ae080129700a54c80280800175013d64801e080d943001080801e08157c00420800101233c40802a033234000e08010390013908022080039702e2248032c58198002209cccc000813df6c00162c21e800501fc718001008017b304af5881580801d990021388006413224001608001d3080049300bb81026a0801d9f0050f4801a955b68003c,
  0x307000004608003fb080044f00d0d5002a0b30a0000608081df007adc806608003d708005db003b89005a03350400625f5e50013608002b3080056500732d005616952801a20812eb3001c8c80140800f950a7ee4802e03f5d0002c876da80058310f380050081dff500089880541e97a0004001c860005c080456101d308855c08002816a7b50803cb38398003008013070017e8802c0c0e800022080701900b994800c08002e300b78480261b2e88002a08291550001548046080215f0008e88008080208900b67880e8080007118ac68802c0800bfb039ec082f20800a7502928c800c08029750448a480724ccfe000360800a390058bc804a080e383000260803408f7480014025ff0005409711800280ae918000c080018d032dc0801801bbd0000e080095934eb5c801e1801b8001e080025f417574808e08002cf4390e08050081468d0001408028080010f011850801e025ddc002c,
  0x804b1f002a0c8122080028344ac68844a08025f900076c803002908c00100390b4004ab81de000460801ee300be5c8014080007f080032b03431d0064d1b1ac002c080cd250006dc804608000b3025a40801a0800acf0128b48028083d52b000084807e08002ab1f2e40804208802c00084aec6c000408003f101104c80120800035080025716f801007a0ba1dc007008039a70052a4810a026a980250080c47300184880300803f8b038298803c08007bb001fe08048cfcb7001020800c6170e66c8030093a60b00000c809c0803eb900467480140f95540036023da0002e084e0c10000e4801208017b90064e080bc7cf8580202080051508005b30032ad00da0802e9d071bd0800659dd840028080074b13203c80860807fcd000218806408000a3080013d102001008c0a2118007009a8b4f00001880b0080c829001fb88160080cd1500019882003d1518003c0802e85007af081f80800685002d808082080012512ab54801e080045505bec08020,
  0x801fd3038604807434795c00180f38ec001002c40c00720877c800300818221000a6880060801d09006f6c805608ecaf1000020800a0801edd00357c801405b4bc0022084ea00072a09e540146067b50021608023f900c8fc811408000a3057d6c8372807d4802740800985d7f67080420810bf50003b480243d2ffc000c08004930e8d7c80447d02940018066ebc001c0801d3f014c048024080146f032bd48042080013d08001e714763100260805b67001bdc803485ef84003c063144000e98cb1800244ba420002808003cb0173d08050081a1a9000c70802208020e7023cdc8054100001d780e04805a8bc530000208ddf4007e27fbf00004051228003c080658d0009f0805408001c90209e88032024a2400104ae92c00f808033a10050a480ca08003f501062080e60811eed0016b482a6d13fc8001c06f9f0009e0627740004,
  0x1bca400e2190920014a0800a9742f5948050065ca400220800c410028688098080293f011288800c01a8a0003013ba00001e0803f0d002bfc805e080461303cb88800e0273f4006011aeb4004c0800dfd0010a482caac4a0003da0802cb700123480360d892000104c8240000e048304005408000432a757c8028080067f003ccc8032080b755003578802801c4b8005408007f7008cd08008495d400078023ff0000c08023350c6f58806a0800c110fc0b480e6080636d00306880640801fa50405308018080038f0310e0809e080026537cb34808408030df00068c803a0228a8002007335800280839f010001f8800c4a1fc000365f532c00560e65e8006407a8e000680802fd104805080220dcbb402c4a0440c018674c688037e0802ec30085148008037454001201e028001e1adf4c006c08003ad0392cc8010,
  0x3468000cc0805f7b00b35880380800b150029d880cc08010af01dfe080161fa70c001807fcbc005a164910006e095a37500001c805e095d18005408978e3000030805a0801e9500f6b480c81f4684001208020c3026f9882bc7950900084118d88009c05d6300164019798009c080477d000730808a02640400c00a0dfc000a1e40380018085c3950001088014094e6e7000010807e11b034001cb293a40098176164002808039eb01395c805a08003f1080051700c73900cc080001110bff0802c0803bc3001708802404d890005a358f4c003a797bf8005008016552a3b48808202160c0156080a4e10015d8802c0800a7501f6008054080044913743880660805cdd01fc9c80940801aff000abc862a08229c70002d0803e0611cc00060823e210009b8800a089d59b000054801802738400260800301080032b0186c9000a080009d080074502207500540805ae50004a4802c,
  0x80d04b000e7c8174129c24000c080035b0b937c80ba157b1800240224a0001808006a1534750803e0806b2700eeac80c0080963100079c80580800ddb03e01c800e08b48e1000098803c080014b0537d080601e9bf0001808008bd07fdc08058080015b0342f080d20802f2700cec4800857b674002a03ef6800160803bff00071480080600d4003c3e01a4000605f7c80078335998001e080867500037c802a080097705859880a8032828047a080eac5005d64833a080013708005fb00b6d100320810bbb0008fc801e080ff4d000230805808416150000c0803e080044919a29480160800e213dd8688026081d59100008c8168048ae4008220d348000c0800b9b6710a0801a3926ec000a08192b50000d88036028944001a275f98000c3061a0000a0804b4902b67480320801b2f013bc880403b6f580152045d7c020408005ab00356c809c080041910ec74806008007b50258648022,
  0x201d800202c067800180800083080015d039bc900540808189000620800a2053bc009c0b3f94001e0804a81000498803c080206302b8608038080038b26f1b080180801a11001340807e3051c40034c142a40134098d82b00001487bc0802e1f0020bc805408038d500478c800a30384000540808f83002088802c08005ab0200c0801003f8a0003c0801433028a88800e08000b508004a3052ebd000a08097b1000fd8806602fc94003608009fd043a408018080010d023d90801e6f33fc001e0365b8004813b468001408004e160962080248dc6380090034b38001c08003d702d54080242b0008000c6e0fa0000c080008b074da8807e12d7c40020aaa33400360802b3f010a20801e080052900b134801c0ec94c003008573e300003c8048080290301c31480300843b3d0000b48036211b30003808207e9000a0081e40807a803d8080a8b5000b28803c080033d0335d0805a,
  0x10235c004c080403f00051c803c0c495c002606bfe0001e03923c009608003a90f9638802e080a0e5002b8c809648ebb0006e08002dd96a5d4806a38d00000ce082426f00006483b408a526f000074824608030b900389081f229ff3c000a080031304d598801ec5e6ec00240801e0b05fe4480084c3cfc0028056244003015d704004e1dd5e8002cdb1940003408002e700adb8806c08008ad02730080205a8a400042a8cadc000c08006fd2bd5e4802a029570001008003fd015630800c0800cbb00ec58805a08002ab01f83c80d405674c006a627f78003c036e7004a04897f0036a083dbe300008480200800f290741bc8096080440901a590801805e7c00024080035900543880120802635003b0c801e0803d85060aa8802e081096700471c801808037010060fc803e713f900040080b855000390804e08004690278f4805a0800397091d408024,
  0x80013d0263b8815c080003b080010103dda100720804ab10026048032072e78006415b610006008042e3002af0817c4ce548007e08064f700e80c8012416a08003c08000ad027a40802848f4b00030080008b04a97080844000003a9b558c1a608001330b213c803608001390206f08052080043f003624806271183801c284383c02140a503c0044080075743a1f4808208215c90001b0803e080335f0084bc809a02298000f6081357f00099c802608002b3011218802a17eea4001c050fc400660800151562e30805a092816d00003c804802c1e4007450e4ec00160e38c800ae0842a93000354804408063710006ac805802c04c01082c3e14007208000a7147150806e68de44001e328e98000c0800209110620801c058cf8000c080028d0f9c908050080078d0023f0800408002ab01a9e88054080cb99000540804223c67c004e0815503000f60802644b984006c,
  0x880ae900003c802a63f558007e08105f5002c34807808011d10026dc802c15e0fc00700800d8106cf548012081c4a1000900801e0801f9d0042b4806c080015101683c803c08000494f2a2c809e081c6f7001868827608005db33aef482aa2a7b780036becc2c00240f13ec006608000e9055d288008080028108002ef02ae6900840219e000e20801393000ef480600801d7b0dbe4c804440c754000a188dc000741f8b98000c06c340002209159c0024080d96f00030c800206e630006c26207803d8049ad8010208017e100dccc801286740000226e2464004e080011b31f320803c080002f10000831afc59002a0802eeb006e9480800812acd00263c801c080002b0dde1480860805c09001cf080d2ac95d4010008006fb22e87c80a8080078b002d9c8056080240501d95081a8db1020015008013f900138080600805c75000b40802c0b09d3d0000088006080077300fbcc80780801639000adc800a,
  0x1a95a4000e0800df30931188066080011503109c817205a528013e0879241000024800e05bb50005a06d0b400660810d2d0016108018022f00000c08019510b74a880180802e39007f48800608077f90001f480709d6b3c00561747a0000a081e90d000354812e6ec2100166080109d040b54800212bf600004082b495000858837a0800d8708a47c803008527f300002c808408005770036d480b8080302900e5d480060378000018080de4d001b90807213cc2c0012080359900322880261d42ec000408009f700603c80600eb074003206041004e627569c002e08019fd0aec78800e080024b00b9cc803a08177e9000708801e08003010ebbcc801e0385e000324b7c2400180800b99004bbc80300547ac0010246cfc00360801bef0bd120803008016690012c0800e0803fdd0029ec800a08003c70517508036080116300ad1c804821bde4001e29f1a8001e,
  0x6fe2b0001a08012c1001fcc80300802f29029bb4802a0887a97000028804e1bb81c0028080743f00cb948032980ea800220803c430104ac803c0800305056664802a0803e1d0019988068080d28b004d988018298348000a09b6df100000c803e0fd8980132080214f068704802a08daa000ba080567500262480280812839000b64813a454d08000a08002dd8b7b14803865a8e400361ac73801ea532df4012206ff20012a08011f5149fc480185cd51c00d20673c800060804553000e4c804408035b70259248040082bbaf0000cc803808d2bc012c04ddbc0252161dc8008e11e47c004e0800119080042d018cc1000608bcaef00002480b608000c1080045d0494a90004080e9d7004d40801a436bec003602446000e40808885000e98804642d1ac005c0800f3101f66480460800d6923998882e208030fb003b94807ab47c30004008018550085b0811a080008908007db02ab350144,
  0x8003b31634c480960af7d0003008000952bf710c0360800ceb00e16c80265931e8004833ae5800a80f4718001e019dfc002802dc6c00aa8b88c80004083cd000543bd94800320aed3c003608007cd0086c8814a08217b700020c8196080063d0057d8801a1191c4003a080032b08c610805008002c507e230840e080c22f00076c80e40801c19188bf480424a0bb8003a0822031000dbc804809d30f900000c809e8e7a58008e1fc56c00681b8abc00720b37e800060f227c008208013bb1ad7c88024080545300dda0806c08016af098118804408001a53c0a00800a08085e1000834802a02fb38003008001d308002bd017869001801cde800180899e800140801efd01d3908040080044f3f5130805a080152b0f72fc8024080518f0012e4805a080033b67a28080541808b8015008002590800397009e5900ae080013708001c9018ec5008408b74150000248270082236f00015c8402,
  0x8000c103c658803c08000c5ad89908016064f740006048918002a1358ac0024080055100b5d4803e0801a170526c080721ae27c003a293688053408000490b0580843819f71000143aef88006c03d330002e024204000602d1f80054902a0000484c5bd0006808000c70d042080300e8c40000c08908410000388012080335b0043cc801e0800a3188f2b8801c08004eb006810800809418000067f6b5c000608005e7006bf8800c080416b0047f0803c0800b572154c880ba080232f00524c80f620fb58001c080128f007a4080086adbf0006c0b072a700000880481a4f28000c3af2d0008a08002510e68ac801c19acac00aa0800e9b3815b0828618941402940802ea30421a481b804e79c013c3e83d40014080089f173edc8012081814300017880540802eeb011e00808208000670d80fc804e08001150b54a0809802ad10003a,
  0x39225803f60800853170e04815c0c7fc400ac08019b5000d148080080189b203834802a089e72f0000b8801208004c105990c80640800305037f1480660800d212ffd60801e0d464c000c142eb400240823c6f0000b4801808008cbbeb90c800808008db02180c808ea40c5800180ab318000c0277e0002a0801de1000da4803c03875400d808020b10d830c80862027c800100802e5b0052c880200800b2932d7288036080543500fd94801004a31c01d608002bd10d9c0844408006ad01320881d40d7f5000180320e0001c08011d102be48803c080016102a51080200a52895000010802208005ab0121d4802a076cc80048d587d80062081075d0027c4802a529790004c1235e8003c08234710002a0803c08017a51daa08800207ceac009416a84400200e65b4000a080008907a058804a080051104c6f480760801faf02116880240898e0000e0222dc001e,
  0xdce0c004a5a2888021438df9000380805d3d00d660801e080006103d0f480726563c00042086b2c300008c801c080b165002e44808437d4e4013e0801b59026d00804801db50003007d490005a15102c001808622810000248006080637d000720832008057ef0005608186086e540072241e50003c0a56fc9000008801602a7bc00cca5b274000c0803401040ac480300800295b92614803215cc08002e020a0c00c608027ef04fb9080e40800df307c8a8800c08003770061b080320f2254006002c294000408004fdda40248092080284900e84080dc08036370009a88096081607f0000e4801e080070936ee20801e0801bd7002c94800c1fd4fc00441ca564005465c6cc000c0805441005cb48010c9afa400f23d150000100800bcf01f260802c0b3f7e1000008808a09bc577000014801c098e8d300000c80ec08609d90002748058332ed40146,
  0x80015b48e1d8805004d248000602b35400fa080a07900a0c880c00802e0300a158815008008cb15b26881ec0804423050a008174080143b006e8880260454ac001c0800061080006d07f17d00200822d770006a4800c08037c903e5ac801e14c600006c08001b1067778803408018d9006b4080981f56b000f408000f108001510fff190230122408008e05715c0084d78adc00141ef2a4000a0800445034188803008000c5028a2880080805cc9001828805a023a3400180805c750109e4806608012c1201f3884920800a4022609d4d79000018801a080177704a114801c080023b00b57480680805deb0207948016227550000619215c000e082be25000308800a094c32f000024800808006c5006ca480b2080092f086c40808a0809faf00033c804208001c9082f6880440a6ca000283ff2100008080208903cdc0800c0521c80094080512500ca8080540801a23015678804e08007cd4e794480060a7af000d2,
  0x80260f0058f8802408000430937e0816e0800233024d74826a08001073935d081760ab5ec0046c5d3780056080c655001c4c80dc0800e5700390c80b4080002514a3e480ea0800347a0a44880a2087c49f000054800e67bea800420bb28c00300801c13004444801008020690048cc801e083d780032022f04016008052ff0236f4809e0ee0d80022080876b00020480020f0d10003c1994c800061da22c003c082543f00060480fc0805fbd000d04802a0817d730002d88010083bd9d000258802c0870100010080014b04a5b0c1ac0801393005e4884da08011e705468c80220800ac1119fa0803c0804d9b00031880260803497001594806008044c902dcec80044bb10c00980b8ae710000048058080091d088614805c08000670b410c801c46938c003071558400cc9c864c005a023148018208000b5039404803a3511e0003808001b7011650801e0805281004fe48108489a8400a6,
  0x80009503cd8080242c605800ea03c1d4000207e1a0001c08997c100001880aa043f4c01f6080606b002268824e08082bd001474804c080043f8851448078bdd4f400fc081e097000e1c8116080db2500226081fc080ac570002888096907cec0014d8c10c0034197634001454e2dc002a080b173001c3080c4042348001808003ad008508801a03f9f40006082a64f0001288028080083f001fc880140806241002600800a0800683297d74806881bb1c0078041e6400240800409003c7c82da0dd7f0008a080018d08001b10f612d024008008f9003a7480021dc978004608007ed6b2bb480080801e89001954809c1115240012028060004808005cb01c370802e080015d7323b4801e08768e9000078801e0817c2f00083480500811ca700026c80ea08dd053000058802408003cb00578081721b257400bc0800ac10076c480361a41280006082535700100c80461cba20003c,
  0x49b72800d808261df000088803c682d90009008024a110edf08130080009d08001bb0db451042e08692402a661b1d80040040158000e430d540070095ed4006e084d12b000050807c08cc445000018808a0f20dc0006190e48000c080032903ba6080a2080b377008d3c800204ae88003c0800b23061e20806a08001bb0ea114804408008c302485c80180805945007354808207fdd0007402f7b8010608013ed064c44800e01a98000300801aa70008e0802e080283f003f6c804208019db08ab40801e080c491000354808a080009704f8f080620995fc02ce0815911000ed084e8080438b0118c0804e70ff4c0058080015b0ca83c80440800b2d034b448064083135500039c803c0798fc001a08001e702042880180800af30118d880040b9c4000560803bd700191c806a06b6400012080686b00066c800808006ad20b124803c90c52c000a0800611005a00805c173a280064,
  0x8002d701ea8c806e081da9d000140805a08053f5001234825c0800b2d01499481b8086182b00004480360824433000368801e08009d900e0b4801602d0f0000c0805e0d005e688006080260500123c80141006cc00642861ac0084080524b00111c807a0800599495400801c080015b273a08802001a64800466a8fe40056035db0002208040a9001d7c801e02865000320f1154009608045550149c0803001e320002a0798d400f033319c008e35dc3000060dd07c00f20204a001b462d52801ce7851cc009608019cf1d673080680800c9500422080a87f9f10011808000350800059341221018e0809151001d74800468f58c006e08024df0333e08030b9d2c0001208013450016948022245d1800ec080003b44d680801c080795d0007388018080071f3de5e88012043fbc004808405400024a9ae0002408018850130888004280c50002c,
  0x100001fbd5e948016082a5bd000270801208003fb015e1c8002847c280004353ac0004227447c002424822c0002080099b18d970801e080ef4d00219480341d8f740018089fc0d00009c81e081903c000e0db2c0002a1d4f4c0082084d89f0000a8800e080ed790004b480061568c0000a0fe424004e097b90007e04c6a4011069df8403480d406c01ba0885bf7000030806208059f5000bcc801c0897b4002a08011a1013560802608249f100068c805e0813b89000108801a03978400040832e0700033c809208031d5005c7880be08247a900009c808c0dd41c0006080065b49e098807202d89c0052101a30009608001af0215ac8030080073702f31c80d8030e34000e08012bf007ef880465c6d3c000c080e7c500038480cc0800d870047c4805029c75c02620803a15000738803623f934001408042dd00aa6c800cd6aac40028,
  0x8005570e12c4803008007e100a4c4804a08002ab1b40d080304ecf70000a0809985000d2c801a0b4f9800dc0223b00090026cd000140ce8e800ca14c6f4003225c570001208e5c4001001e77400a2080772d00025886a20b95740038318764006c08549c10000a4803058ba9c0082043ff80002080f241003fec802a0800fb3050180802812a1d00024086685700007880aa10651c006668bd0800282aa218001e0803661074c1c8042081dbbd000948811a080016702b944803e0a2c28000c0800185223370807c0802add00c61880b00897549000088801c0800427185be080b62d625401486a5684002608002e3027358809408001a594a3d080e60838f0500004c800c0800481a7aae4801604a46000300800a390124808020080004707ec40822207f0f4053e075a80002a080036d08008bd004e55001e080013908004d500db31003e0810c1900397c806c,
  0x1000047846130809a1688c40014375ea4003408da7cb00003c806c0a70f2b00000c801e0800a99004a28800c2d1680003c08008bd0019c8802c617cf0000608023d5008e94815408014b70835a4826027f97c03b80800241080064900a08d015608001a304a1608012080009508002cf028c45000804370c002e1c36b000ae17dc6c00420800061080009d1b4e310050085d2570000b0800408049e50006a8802031c5b8001808005fb201f2880400c71e80006032e44002612d6c0000c080551b017fc8800a034cbc000e069368002e1d6ea400325c58e8002408001b7023b90802a0800751a0a2dc8016080120d04cd7080bc080c6f10001a8803c26bd000042030be4043e080040902ba00847a0af3ac000a080033d475ab880b60ea9a40012135a8800760f5c7c000e0800a61001820803412b058001808006bb63ca98801860a098003c01cc20001e,
  0x1af914004008028d900acec801ab6305000481386e000700801ca501b3c0800e70915c009a0803367007f50809e0ca6ac013004fb6c0420048a44000eb84c180030081e5cb001318801e084c4570000c480c402ef14019a03512000240a75393000008804e3c24bc006c080082700481c8036081761d0001888006095841d000014805258d868004e181794005cd5eb1c00960801df9078b48801c08004096422108032023d5c000a08029830631c88084059310001408019cf0099f8801609bb77700000c808a17c0e80032d6c24c002808004c736e754808a0196e0034a04f87c008a0801c1305dfe88130a95558027236b74400f40807ba10004d48032080018d02a9888004080023902082080200800f5926c6e080900800aed017a4080400819b910000c0802a1f69a4001e04cb30003e082402f00009480240802ba30013cc807e,
  0x8619010000fc8020080565f00fdc4801c080052f0b93dc801a0270a000640801fff006048800c08001b10b7840803208022e50009ec801c0800cb95d54cc802065f6e4003a01e2700038024b000018bd1990000c08029230405888058080015b00d158803c3885f0000608029030196d48042080300d00a5008054080055d043c988006aba37404460edac0000a080044317d3e4804a081174f000188805e080e8a5000174804e0ae9c000260a1834008203609000020801ad701947480ac08001330aec3c8062508430019e0806fe9000bd480d05a492c00aa02cda000e2082747300075c80ae024300002008276df000ac080400627c0000e0884ca70000bc80fc41e00c013605a840019a0b6e94016c0800a75004a0480860800b290019888042080e9a10002548016080001d080023937903900620809b3500349c8022112cb00060080020b007290817409d7880032,
  0x802905003b2c80220826a13000060804208405e900006c8048101a6c0014080b11d000e24804629be18003c08001cf45e16080545d13c80080019888000c4584a0001c08bbd80030081684d00016880120801223001074802c397b4c01c00800aab01997480c209e2299000008806408006070262808054059298018008001992db08884440a0ef0001a0806e03012d04801803d484008a8fc338007e194384002e080122927558080188ced70000208009490071848004051ad4001a082351b000af080ac08f47830000488032026104002a08303a30001008028080013900cab080240a615800ae02e0bc0026a36b40002e08006ad6f4df4803e0c947800460800c5f073884806c080018d037bb4806808018d91773bc80962132380048080099b2a9ea881c008316310002888074084f66f000350816208aaf9f000074801019cfd4061a0909980016,
  0x8000adc52308803602ab1c01584b4b74002a08003973a5868804e2845e40022080010701162880f808010a34210a8830408005510800823003d81006e080078d0579dc80a608118a9002f88810a084250300025c80cc080560b00172c80ba7b62f80030084009f0004a880825cc5a4006c080139d008a0c80025e4ba80046080062f188a0c813e2f9a90000c2ba83800120800529005334806622fae80012080774b00030c80300806c3101c4ac802004054c006605a368006a080d2a3003d14806e0b089f3000008802e0803cbf000da48032080017f023038801008da849000078816225df4c004a08004fd080064d0040f1018a081715f00027c80a808001c9007bfc835c7dafdc001608062e901e7c8801a080082300d1fc800408005c90036cc809810805c0028080481300ab6c800e082a6cd00049081420801241082c44811c0af55c00960c3e6800c60e0944001281233800525347440038,
  0x8000970800527052b9506b40808209004a7480721a18c000f60807d390006048070080093503b7e4801ebbd3b800200800449006b7880182758e8000a07c584000e08dcf8001c08035c30023a0802a028b84001e080061703eeb08020093e6b30000108076089fccd00006c801208016e1013b00801e082b28b000a1480020823bd5000d40801c87025800803c03c801089f14f800c4080089f010470800c0800fa3463728805008000f102910880281cad1800482b3218002438445000a20742d4015e08001b10322d082e608011e70014ac83da023330002403bfa800180800641045c088016080067f00ca44805c08ddeed000044800608039dd000598800a08000e311982c80140802a2f000a7c8070025b0c0008c27e74000c0817b930024f480702dabfc000609068e5000018805a0a3c74004208000e91cd64080141106f800a00380e8016408005d103bfb08064,
  0x6be7400e0086b6a500009483887f5a2c009208078530082488004083cdc700012080aa02f054009401a78400b608039ef000f0880d0080b44900061880144aab50002208014a100260480cc08135a900156c8002354df00030082f14100049080cc37227800deb7266c005e0804a230098a0800e080062300ff5c80060d5f080028428fe8000627ae5400966facb0001a032a64003a0800977006d68805c36385007420203340036837c600056803bdc003408000e53fb7cc80440aabc40022082c4190000c080a2083bf5900008480060278d0002c0a9a29b000008806c020b40004c02854800504e32c8004003aed800380f215800d6080642700063c801a0800d8b070588807002faa80014713d10000a31a934001808008c300225c800e0254f0008294ea8c004a080a3e50006988156,
  0x836f8b000534802c08002cf08002f500a6b500160800abd16a14880900803209003468805a6c89c4003c0805e1b0023948006080093536e4308036080058f005a5480bc08001390acb74804608002e7b01c00803cbe2438007a16340c009a065b20001e093ffc0002a54a6000223f2cdc00320801c45092cd880420800bb900dcdc8046080003d0513d880864b4c0c01000afa64013a53f4c801bc080cac30007f0846c08209750009d88050080003b315808803408aff000200213b000240283e8001ccda8b000925af19c00ba4015280052039654000606e71800140800125016720800a11fed4007e0372f0000e0801fe71099f4804c080a63d0001bc8008083b97b00064c811e08000c104f11080541ea6f8008c51c710002a0884440058036e04004808000e5016a4c804e0807441013e60803c03ce5800420291b40024,
  0x800b3f468c30800609cf9c000602413800500802f0b0010a8804e08087710005e4805208019990075d8827e39c7240024080be5d000af480ae42df78012a9747e4047c0a4df4004609864000780841503000090800608052970007a480326a2da0006a03078c000c0d170c0060080016700cfb4803c092244002c0816d390005bc802a02389000280805e2d01a1c0802c08056230008a880040800049080006d235621009208008e1002a34800c11e874001c0835ce7000054800e080446500deb0810249f73c0108341bcc002225b288007e71f364001223eff80014030a3000582ae400009e02e65402d608006832879a8839c080db2300016080280800aa90de87080480800e3b55d70080080cb47000340800b9900a488800c26ac3000e40800a7fc463c8800c78da100066080041915b66480120802e07003ea08008080062f11ce708022,
  0x2f180c010c30ecdc001a082414b000ac0800602710c0166039f1800320f0b0c004c08002b304f02c805a0800dcd003af880180800af3becc0880aa4d3894017a08011a5159dc083182fb7b000580800065080015d07896100441d055800280833a2500055880a408020b10011c0800a08003a9006534807e0a12500036107ab40044dc1324001c88a2ec01c2532e000180348900001a02647c00100816ebf001314801408029ab0095a4801c080184d01227c8062080064709e4f8801699600c000c08003c704224c803805035c004e0801a230062d88022091ac95000024807a0801a05019d00831e08001c1064204801e40a7e8001c08008ad0031b0800e080a86d00043c80580800d2b33a494807e080038f0d4ad880540589e0003008002ab0160808048081d6db001110806e0804aed01047480a20995e5900001080780800115240760801819667000041df988003c,
  0x80082706281881f81f55c803280b23f80080213568000406cb40001a25d5b40004082f3b70000848042080016702418080200801c8b0a9e40800c0813b8f0021588054080146b00248080a208035a100571c8154c867fc002c080061100455c835208015cd04bbe8803899081800160a88ac005ad411c8000c54b85000081c6160000c08002330100a8803a1ad39c017408001670fa91480e60e40e0016601d87401d4081962d000c6c802c08183c00126cc530001c37bb58002a0800061691ac480020a5160002408006650b4c5880521c30140042080b71d0045908038080144d002d80800608001f7a080ac812cb2fe440082080026b00ba188594080a379009630804208011050b5e6c8006080006b0659a080e00800a85002ce08024080be750052a8802a0836a4f0001248012037460000c02d44800420814ea30003f480040800e8f012aec8098,
  0x8008a55475808072273d34003403b9340188082557300055c80ac02b4dc0068080061787e8ac80d80801741059ec480dc080086927c714804480a61c0024090bbc000c0f7f1c000a0800e09005028808c08010791c4f808238033ab001141480c801040918e00018088ab0000a08098cf000534801e5521e00084021228002608000e908001c102072d01ea6a345802dc528780002a079f44011a076128003608046df006834803e1d7b30001c08004eb002ef88074080007f08000f16f29b1001258700c00060e3fc0002e080047f01065c801a080220f11f030801e03893c004e080d289000508801eb2f76c00b8080727f00c26481ec03a7040050080013d22925c800a04a9a000681a533000480800593146a4080b40811ecd003b38803032dde8009a5921640038766004000a08002ef00edc08006029d840056,
  0x80522701b4cc800c080fda90016dc8028053cf4005a284c1000a20f0dec01440800029080008bd84b6d00720800abd21cd80838c0800af1032ca881a808494c9000048801a5929b40034061164003c08052730008c480441b335c00580800bb726a42c80488dcf8400080981dad00001c80180c8df40006080010108008bf012d31002a3eb28c00b808013d9003f2480440800a3976bee4804208002570fa42080100809c5f002a0080f80800a3d005590807603a76401f80800f6b00195c802c080575f014d9481120804969040ba880c8082b9b10004588058082c77d0000788054080332b000f30829c0ae0a5100000880a6080040f06c81c82be4b2c1000c00800223080031301bbd10002a4acbc000a08db15d000018803007522800080801639004b28802ac125a4001208001bb00acd080220807c730004a4801a080914f00a3e880ae082fe0f0000f4801e1acb40004e080010f037e44816614cd780026080280d0161e48006,
  0x801d3f018900800c08009ef00e508801a0805fc501e154801e6cd74800189f89d8004007c7e8006e084f0d900010c8034080010d08001af038c3500320808ac100032080ae08001cf00928c811808012710d623c81d60e9eb8000a09147df000024803c0822c7500011480080208f400420239980004080410b00d740805a08004a912696c825e080174104923081e603a71c004a0368900022060bac00200804357011674804e259a50005a0843e7f000184805a083312500005880a20712f4000ac2b950001a0800137018704804614ca30003c01984800784f17a8011003665801e601fc7c018a080205100aa88801a0cf49400700809fdf003624801808fc4c005615b8280004080096b01161080fe0b768d90000048018089b73b00001c806c0823bcd00079480640823ced000fb48180086f2ab0000cc8032080065b0023c080720e1b74003c086b2550001c4800c,
  0x977c34003e10cca8007c0b8bc00194081eac9000478811e080223900141c816a080015d080075700b3390046080119b005c1c800c08001371d532c8014089e1b90000ac805272bf88001a02ec84001208552a10000408022035484000c0803a510401f480e6070088026208009d90bbd04804228d430004e08006f100246c804a080005905c360806c08004630769a88030080118d0d92e8800c3f6fb000c06110b00070080de97000150801403255800f4080222b00a7a0808c0b040db00000880be219ec402904adf64004c0885cc001807563c001408002590711a4804c584bd400140800c6d00472c80223b812800084d0b5800480803bb70004e8801008016eb04a7188002178a14001602e72800f60257c403420924d63000018804e0801dc5003a2c823c082980300043c80360807f3d0027b88066080d837000a3c800c08044d70003ec805a0801273002cc080a0,
  0x289ac0016071f880006100007f993504800208004ff005be8805204082400600800a97085d0480e6080ca5b0002a88688080010d7f01b880240803565039780803e080ab0100076c802a035ab000840800737453118801008001f795b3988008080289f003448809a080254b000c24806608052b1006768801ab80664000408252df00006c804a0801981000d18804c721ad000080810c9f00010080243f37780046081c6df000234803806cd1c0054087667b0000d4802403b60c0058167f7c00740b8ba330000048024080026508003370080bd002e0801f0f038a90800e22f264009a080035b00504080d401d5d801c6c2a68403840a781cb00000c824e08000c135fa58802208003b9043e248002b08f6000481854b0000608001910185cc800a080065ba61d30800c080009d01f60880181b3c48005002cbd800220800f29089c7c80920802a2f061ea08024083215f0002f8800c0800c5b0265408046,
  0xb5ce4001e080aed1005b70801808c0c0006a0e0ff400540800e8705cf7c800856cffc01900810f3f00210c80d2080068501fb308050080012526d95081600446d001a6081553f00016480040835f5d00017480861bbe700106077b44006201af600042080035b05b60c8156080c93700055081c0080793f0043b08096080dc9f00228c80de080017f055b18802c5b9250008a811f2400580804e0b002c4c800c029b2c00020803cdf0004d080726f75ec0028080062b003d5c804a0802b9700d89880dc1dd81000480809d5500030084f448d018000a56fd6c006208010c901f04080160800bc3001b3c8056080997d0007b8801e0819c5b0010248006081a93f000860807e36167c001e090e480040046ba80042966c0c00de26bb4800200b5a3eb00000880460804067011de4807e5a546000c0080a493003c6080480c249000a80802351012000815e,
  0x51a0402d407e54c0284acbefc00109c92ac00ae0802ba301c8788068bcaff8002402bb50001623e68c000c0804cf10003b4803c080561700b7cc800808009071001bc80348629740074080adf9006c2c801e17d308003408006c500e790805a08001510380f4809608000e5067c5080e076f6d0001808002cfa79480800a087f309000024804a0802f51001588800608044a1005344802808005ab872c6480501f765c00b8036b34035c06c8ec004c080094d117e1c804a08005cf31b718805a080119b019274827c04a0fc00be08004bd0ea4e08066081c93d00021c813a0809fa3006320800a080010d071eec80068c91000002080a55b00020c8082080206900a788802a0800577036c84800e1657b80022027c6c01a60afe08004e0802da1001f348028080123103c7d4800608038dd00090080aa0800b03063c34813c0800107050964824c02fd9c00320267680006,
  0x49b7800060800a8143998c81ac276d5401801b9e7400840800fa300608c800408015250029ac802a44b380003c0a4f880084080844f0006008008080e5210023f080160800b03678da4801e080349d000c7880bc080045d0032f08130081314d002910823408243d70003d88164a11c80010c77d3180026b224c4000ac10188005a08000a3080026b0ccaed001408013bb00e77c800c080d44b00140c81680803ba504c3b480463612180294081df810003f08020b7d1b0009c03ac2800180a4f43900000880240800f47054e20803023f2c0000c0800a2107ab48803a07c2fc0002080048b00541080460a080c002a080044986ffd08008080032b00d3408064d0522800f228982c01c80801237012934801e02f048000c695ff000a80423e000a6af98b4000643d20800360801003133d7c8018184bb400060800a390049e0807e08002dd00a44c80c8,
  0x873847000048802a08001cd0cc54c803208001a55558c0800a23330400620b3b580022271fbc0188080123100ab448210cca964007e08016bd001e98814401a8d0003001f31000340d0b180128080667302070881c8080293f0978c88240080134529ef28803ab2977c00420800239020790801e25260c003608047390003a8802a080408700f4ec803c12bcf4002034d084002e08000c501ecc08002388fc4003c11a8b400120800abd036220802e08002ab08003cb0240fd00123b17e0000612272400060800bb901069880120805d19009a5c815c133ecc0176080380b005540814802e290006e080fabd0001dc83ac080159109dbe48042023aa800020c065c002222dd30004e08009553deeac8002080015d010ab0802e16443c00200c6fa8f00000482a6c444880012080217d01c1bc8016052a58006e28ef4c003a08f1a80060,
  0xa63bc002c08025d9027fa480b40815749000544805808005ad03dd4c807208044bd001188808a63a02c013e0832cb9000258804a0800355080044500499d0030085da91000044805208024dd0ac7a084a01f186000240800e7d00e4b880220800e5d008ab480b00800fad016f4c804c02d834006208011f50082e8807246b574000c080021d06838c804e08005170043c0804e08025b1029cd48048080003b09532c80b44d434401980803841000514801c080183501cb6c803c01dc64002a08031c3054ee8800c080fa0000604dc7c00380866f0b00002c80e408000a31daf44800c0800329be714480040803d97000abc802c08a29eb0000948016051288010808008c328e5b8802408fa9d900006081400900a9b0000208204080089f0ea218805e43fdf4000867e5a400480390dc00b2080024b0114a880f604b96c00cc08001390141848030088a96500012c801e2b6128000e080a76f00926c801003a5840102,
  0x80263f0cde48801e080821f00ff6c802a1edff8001e080014b0ab7a480360807f4b014df080069eedc4000608091450019c8804408001af00f110801802f060001008001a30471008054031338001e0801c8b001ddc806e1894c0003a0800d3d00c9cc806608005fb02c40080500801e710009a0802a0805b01000d0480760803c89007ce0805a0d2c9c002004d07400600807d4500238c801c08004250546e482b8080260f0014c48122083a6c1000680831c0977e8026606164c00244eeb0c002aae0820006a080245f014f1c8032080de29000aa8801e080067f00aeac8054082767f00032c801c0800a3d11b85480bc08000d301783c804601b8b8003c0800e3b0024308002690ab400300804fcf007234800a10006d3037e78807e27d08c001206937800440800329008750817e03a53c00500806a8701ccc4806a080c97d0004808024080aa71008988803819e358007005b2a80006,
  0x83e78f0002bc802a242c20005808002f501f1d085a2080040704145c830408000c702b7ac803202744000a6080204d00567c8068080025f010f0c807803aabc0024080017f080025101282d003008002f90090ac8010818e8c003c081ac1d000504802423265c006608003710a1a608020a309a00012055aec0076081c90001802eb60002c91e988000a1955ac005a0800be10195c082fc0e1f38005808002693acb1882660f89cc032e0d5330004a035ef400940510cc0002044630006c0800097266c68800a3e0d3c00a208002a108b200801409e0bd7000008802467b770005a05b1cc00220800283080031d00ec2900308f47380014080074b071c50803002c9f0008244e86c002a399a680026080089f01334c80781a8f6c006a080756b000e588054080368f001b6080320800cf701987c8672080033b015728827c01ace0001c,
  0x81b8830002c4819a0241c000760800617129a44806e080037715209880ee080352d04cc2c806808137f5000b8c800a1f1bf8007e02958c0020080011bb9e45c80be3d8600001e08007bb001dc480264ffb980006080027700fd4c80640803d33000bdc806e08006d9002ba88078081ea630000b8807c0801369010020801e0812c1d0027848104c232dc007c0805e39000d44815208049690014008180081330f000100845a062ae400181d1aa4001a0800d5502e32880520c0bac01589e3b540012298e100058080094f001a40802a080008904d94c801e0800509002f1080320803c35041e3c807608013f92a8460801e6d6e240008080b9150026b48090085403500002c801015bc640038081040900153480760239b8005008049e5002908800c68474000465dddac006c0807e61000594807e08058b50002a0800608002f903d9a4800802507c0060080130d02b8c480100d36a40038,
  0x80136d01eeac80507b07ac004e080083f132fd0800a088bae9000024801208025ab003138800208046e50019c4800c1e1ae4002201b348003e081a49700024480049ce10c0044097f8400061de040004c040d28004a084eca7000094806a0802275000cc08090038ee0000604afac001a0533e000b4080023305c87880c0a31ed803948f9010014a02049c0084283764009608000df08003b904e229001e053214005068252c005414beac003035160400ee080b1a9000258828a0858c25000064801208000950a2e308042080127d0013dc80400800293008334803e087371b00005080940852d8d000138803634875c0060081f8670006e4800c082be430006cc80bc019e5c00480943837000014804608017a5002a30801801ab200032080067940cdcc801c0800ffb0175748014089824009608157c700017080120a319c0036080028d08002d70169610076,
  0x80021d2d1b70802408000fb031e3880d608076f10005ac800608001af08004fd0134110008084289b0000408042080082936b13480b808a27c01a6101180016c080299b08ae88801a080ff2f00034c808240851000a40800d0f031778807c08006f70028b080f808003ad7501c082a0080063d095c0080c4190e18014624b9fc00360dbb80001e083969700040c800a051d500018080024b087900800c0803d910003d8800808016130196d880600804061054848802a0e3c9c000a030ed0002a03872400a808049030007bc8036080496d00f8a08024868e18003009d0f2d000018805c01cac000a2051a4c000a1fb168026c08012d1002230838e080195101b7a4801a08001cf311fc080360e9114003422b9fc00900a807ff00000c800c080102b2edde4800c0807d390002ac800c08005cf0028bc80060801d230025f8802601ea04002e081b383001230806006621001b2381a240280,
  0x2295c003c08000bf08001a503933d00a80802f27002844821e0800685016300803a0a4154007a08000fb1a0888802ac3ae44049c05ae9400505869c40120024b6c0046080021d01a5e0802685ff64005e080032b7eccd88006041f3400480800655089364804e081fe85000c60801a0f81bc003a080017b02d6a880125d4fbc008048b99c000a285180003662220c003808024d9000d7c802e0437b80018080808f002b68800e5540a400a293f2a8000408008f901d19081aa08655e100002483800215d401ae04560000720805e8b0002f4801e08003b900bee0804a080075500b85480060801c09023240803a080069d02d81c800c081e4c001403915400100800053080050b030a5d00de080850001408002832de0f88064080153700774081ec2b5f18001208408d30001148042080293f002f40804a0800869002654815008007f70056e48010080007f1f440c800e,
  0xbd68b40022ce84b8002c080052901d180801e83c0a40010080671f00a164800e080058f2f53b880880800f0b08cf88816208020ed001c7480a211ea7000b04118b001060800d3d0021b482be08054df00f1c8806c0800b6f3615908020080bab5003d708088080002f08003f10e9ca10134093ebad000038800a0803707000aec80fe0810525003e1880a608013f335ccac80b00804a45023a7c802845cbf4000804a4ec004e0800449095240800c01b428001c13a790000e07696400e4080080f00c784806ca4caa404c2080902500a030811a03046c00340838cdd000054801208a9300048027120009e080f0d300696480400810a8300033c80060857e9b000258808648265c019002ffac00c808000fb19dedc80120a902eb0000088016080546d001404800e08009497b5a50805208098dd00828c8012b58f78001a24eb34007c0801ecb03e694801a0801fe102a21880b80805315000408802a,
  0x613efc000e399dd0004003cab0001e080247905a72c8032080013996937080120800455006e8c805a085cbbd00002880340800959110bb0801a080016f08002c500f13501180a87d40494052f6c003402df8401a6d51450001008003b310e870819a080a97f00067c80160801085030330800c01a77800260825c4b000994802816f71c00b008057e5021364802a09b52800340800cf13376e08042347a3c00a41baa54000c0809319000d548060cd738c002843d94c005a08217e7000f788032084654d00008c8054080384b0039dc8010d47f2400e402099400b002fd4c05ec199434002c6b84d40040080004f08007c305088d004808001a3045bdc80c20800745034e20805a08011d70040f4801819b9f400460b7330009008014d50714f0801a531acc00540800e1d1b2884812056dfec00582eb69c000c0311dc0054276a2c0014,
  0x2a92000340828c430001c8800808001190bf9d8805a028ebc00780801ddb005ecc8052080f21d0001208036080017f578afc80980802afb011774855e080cb2900012881080809c670023a880700800119b2a958805008045d900e0d88004080328d0314d0803c039c18002c080df010003a080160232bc005a08006ad016bc0800c08001cd007ed8803008395cf000618801804c96800300283f8003c08243a300024080de29382c002605939801360801fe1008b8c802a08010790157688024080350901db50801808080ad001c80801e01e6fc00080800c1108504c80106f4a1c003e080014b01dc1880660818dcd0009a484da0bc378008a1f6324000c080056500a3c4800a0800871001b1880540930f000ba080099b002e14800e0c0320005217316c001e080012500c6c08032080316100521c80469b8e30003007d2b001760803c5305bebc801608004452f5e78800644e47c0090,
  0x81e9bb000198800e0cae8b9000004806499d50c001ad30c10006008017d505a2308016062b1400b00812d610015dc802418991400060800287273df080280825d3f000780802c08002d7006f88831c08087170002d08036080f07100636c80a4028544000403d614009208001b108001e7024371005a367d0c03b809e5d4022e09030ed000030802a0259a4004a6cfe3800180803d030083f880700b4bb80014085077300005080181852c0003cab8e8800182b8a580040080160902a58880668311a400326ae128000a03a824001408247c1000a6c80365bb8c0000a08047990014048036084f3970000c080440c19a8002a8f923c00301bad1400580810a33001134803e080009d031808805a607fac0036043bf8003a0829c1500057c8152080055700bae08030235840000c185ee800040801e6d07ae2080260801693005864805a,
  0x3227e800141b0a1000100802e3f057b70801e05cbd4002a0800cc7001200803c0c60a8002408015d70519c0801a453ac40018c1a89c002407d9b4008a08004810e788080d201c45c000a20d888001a0801a9303376c804058e84c01c4081a95700012480303913e40028080014b29397c80020802a8902dd2880180800ed125b1e8802a11031400fc0593d400a2a5b2b8004606adac0006081c09f00168080120800313609abc800e08003d70800755003c4100280800cfb2d8af0803ed5f9dc00760883abb0000488032085ac8300022482f824e28c0210080059900738c80140800a7b147db4804e0a7ef000fc080850d00962882020803a0300bba4809c20eaf40008034c8400601e0a34007218a208001611187c00180806c550004d480a805315400082c1ba40072b846080006080049d01f2ac804e08003b9030a60804c,
  0x8260d500076480160c77b8000e6c4da4007e1901e0007608014e7000edc801ac33f800022080399b000bac804a0801ab103bff8808808013870288a880500803d19000c288078280738000408000430c8d00806008375470000c080601e7c800024d21248000c080017f3cc1e08042081738700026480680800ec300be1c8204a11284002a21845000702c51100060080206900e31080b60434cc00de9a893805763cc2740004080156b00cb1c80360323b8000c080158300dc50807208000dfa5d3ec803208032cb069f6880040802f050241e0800608018fd01ef6c8062550090001c080179f092568806605e71c001a08198910000f880100802fb30047288008465748000a0800257006e1c804803cbdc00240800b57008d54805c080477d01d1d480068b70c8004037cf3800e40810ed900537080ae075fcc026a080006707e780827808000594ff55080dc,
  0x802b4b0006e4803665f9e80006082e6ff00017480060f52b00006081643f0000b48026080177b006638800c08000a308002c50477210016080008b02e7c4816427b92c02a418000070800035d9f68d0050082c04100022c80e42b3cdc000a08037f1002cb880120800283052bfc8014080017b9f9afc801c0a1c15b00000c8018080009d04683c80120ecc70006c0811b21000798803c080063d00fcc0840a05de84001e0698900016080153d087b34806e09da23300000880065df03401980800cb3080c9c80ca08000a7080019102d439004e0869ff70000cc804208038a7014dd8801e04b75c00240402cc001e5ae358000e080034701d7bc803c11fca4001e08000c50b30a88028080006b112d2880360801003003054800c17efbc0068080175d011264800a111e1000440805a4d002f78806c0801139288610801608004eb03539480840800a1f0065348260080038b1841a48532080055d0585a8806e08057890008a4803008000fb0153ec806c,
  0x25af4003c0807621002ed480680800313080037300c58d00121a2ca000160807dbd00303c800c080462700e064803208185e1001988803c08107c300464081ea08d53bb00006c80080800595012d9c80c411102401a602091801ae080577d015324800c080277305424c803e18c8f80004036870010a080116f005dc4816c1e078c018013ee6400260ae998002a08033a3012d3c80300808fb300526c80163995e8001408003fb0e729080240800641028f58807c085509300003080263d912c00760f40c8015e62b2bc01181bfaec002a08001751cf36880660801c27001b0c8008850534009a05800800f8600b6801ba08008e904a0dc80ec1a2a840064365d6c0020081fb7f000a6c800c0c3ef730000048010080880300549c8050080022d00a7e480340802d650166bc81c40800b8d00851c8210113fd4020a08003fd060e488028080003b0628388068080f2ef000808800a,
  0x11bc8c000e08003cb00ef98800a080be210001748042063ba0004a0809bb7002ffc805e08020ed000c90800608022bd001ecc800e4bc158004c080013308001bb09999100061fd66400661ad978003e08004ffd2aaa48028033da40018080089f36a92c803e0806a93008840802a087e09b00004c8084218704000608000670be6b880b808ab28047008725f900011882dc243910002a2d714400780b12d40004080006d080039708b37500321ae660006407c398002a2e9f1400c6049c98000626f04c0074080128f050014800a7c3710003c0808ff900d45880020800779001ffc803a14b68000b6db57ec00281983b4000c0234fc0018081f82500009c804a19cf88002a39b4c4001243bfd0066408041f300079881620801b23010bb480566e35a800180819871000188803408c061f000060804a08007d30050d48034080d1b10005dc806c,
  0x17dfa8003c080022d15006080c65572ec0054127e54011c2a3c6400660800d01077d5880d0041238001a080fde5000574801c030774005aaa6418004209ef3ad00000c805611f1f8005e0800be1004e3c802a080132702b9f8807a0801bbf03179c8420080067f00efbc814a08007270855e081920800a9f00706c803aa5fee800182000007233988805602300c000a0800581015048802008272930000c8804808037a90014f880460801c4502c15480c008002410db93c8018080007f0e295c805408fcc4004808030cb002a9c80bc0800b65046cfc800c080526100e2ac80101e198c000c0800f2900b49c80124e9648004e2a4d1c00f257d4d8001804983805a65ae90c001c1a3fdc0018080002f0800167168b650006089653f000018800c0800e1d011ee0804825a430005a4b329400329c54080034bfb4d000900800e9b197cd08050024d30017e,
  0xf168000266ccfd40070260b740032080002f0800071092f9100643f32e8007a0520dc003a053ac0002694f99c000a08ecc3f000060803607b77400080242fc000c1e5f74005a08039cd0009c8806464593000840800773083178807e08002d70167c4819a0811525000c08812c39a6c001301e43e0022408639e900024881848b94d0006e2902fc00fa08007c906054080261095c400060a694800100800125022a88801247829c00540904a400420835aa10000a8801a08adc4008a1989b000ba533e8400528eb9a8006608025bd0006b480240808e15001f44803215fca000960800cbb008e4c8522ad1ef0011a080269b000d0480820800b2d00c858812c0810e2b000ea08014082274b000178801c0802e79000840801a08004a901498c80040802af10007ec803e2c23e80012080166f147ed4801e4032b80028,
  0x974240004c1192080006816bdc002c080121d00430c805436c01400120807019001658800a07c95c000e076708006c088b8bf0000b08034082bf810001c880320801069065ee4801e02336800dc0800d01132690802c96cb780052104154008c0804e5f0005b483be080ab05001aa0803263200c000c2e86dc00fc0b66cc015008404030000f482c2ac34b8009c094a700008087ac2300004080400800449007d4080ba080028d080048100dbb5005608000e3080015d088ba1001e1a6194003a2dd1700012993fcc001408065c502083c806415660c000c0801697263ab4804808073f30004448122637d90001008003d1012b10802a0b46e40012142a5800e00b37cd30000088058080475d00b358816a08058a90004ac80361e5548001e0bcb929000004804c03f12c012c144da400a8080004f08000e50a9f15036201d458000a45acbc002a,
  0x8006c5008c588002080de4100132480520800dff2b2cf08008954020001608003e50800611004a7d000c038ae4001e080056502b260804208005b300666c806cd5e55c0078081222f0012b4808419a1cc028a0800115040ad880e80806859009d68807e180001176f194823613f1c001c614aa7400140e4164008e08089cf0002d0802c080155f297ba8805a08001fd0086e480fa082e3ff0006f08006b73dec003c0cbf340036080006d19f20080300802a4f006c60801a08003370071ec803408002950b313c80022e9100002a0835df70007c4800608002810894e08004072f18002408009eb04fa10803e019b14008408002a129b694802e08007b509c63080200810e8f000170801e0800257080033b0246c5008a1351a0003010988001783b337000380800b150208a082081000025247110865c0800dab0116a8802820cd180018150498000c08325d30000c08012080170f003ec4804425c54c002a,
  0x44c9c001c080064702583c804e08001a343cc38802408009f705a24080060a4de400860804dc9004f58807e2a5abc004808013571bac548102cb95a8077e035a6c000e089124f00010080281109d00096085956d0000fc806c081a4c5001e3c806c08032ed004cec800c080010f03573c800c080974300027c802a0800a49001d70802c0803c43003bc88088b056c80060029ec8000c520050001402b62800420803a87047cbc801e08efe80034080035b0c15c08002080314b00109480120828e80046afb23400c86faf54000a0800bcb0632b880021c3024003001dc2c00640800da3003bc480da10bcb800162c43cc002a080145909c4f88044080009d075f8082940801a210021e8808a087553900018480f62a0ba802c4080025900cef08048080e1610022408064081b74b00040880ea083cb6b00024c800e01fc28016e38bed40004898e6c0006,
  0x792a4003c0800c310faa8480420809e2300788081ae022a1c014488c71c0246080391d015f9080de0301d400140bfcb4025608001c1820c8080b608015c5001744806408645e9000054802608013bb009b00801c0801c7300fd68803c22a49000020806ffd0009c4801e08003a9080042d00ae11002208c977300006c803c08016db09ae548026b4f96800ac080d9a9000bd0809008a8109000090805c2d4e98001c5405a0002c0809a1b0004288084080ac090003408006080bd670003ac80122ef7b0000a8fc4e40038034534005808531400321478180078062648033608003d7013a3c827a08042230066788068029368003a57b28c001e0800e3b01b468800c5bb1b0004e080276d009114836e080222b0048b8803408002d704b690803e08010b101fc9c803408dc15100005480140801723000a54802803f6fc005608002b305e948804e080bb27009afc80101218b40008,
  0x801381000ecc81721dc8c800388241c80012478f6c001608011e72fe7e8806c080042d0068a080fc072df800140251c0001c364e48002094b0380016080011501026c80aa04c3e8000c08012df0049d08112080035b027e4c803e204b300208080082701860081ce086740f000024800208007131187e080420800d032b78848016080160f002010801a31b8ec000c0a832c0012029b4000880804903017b50806c080232f002868846208010f1000f0c815e080020b08002230254a9003a0802fdd000e1c803e08001df0266a88024080004fceb3a08028087c3630000f0803c039468000c8976c00014080b6ef008288812c0800c0b0023c0810208099e50015f4800a080103d071d1880de3da88c002a08007e10df9988180080033bc5662880020804c79006e8c804e020cc80070182298002c0800137034cc080821dce44000e5e0de0004008009850ae120801e099d06300000c8074,
  0x5815000220801d8902922c800e08ed5e30000108028c904800056080014b037ae48078083270100007c8016103e48005a0806803001fa4800e0803cf10004488018080224f0a8418802aa48e04005a0803001067610801e08069e3019ce480040806ae1000ef4808a1c5888004e0800821b475e480540821ee100033c804a080044902db8080102042a0007209656df00000c805a080071f006e58800e080011b0135f4804e093a30002a78cadc028c0804723008c3482b22775c00104082dd8029815afc8008681436400460800251007470801293ca740002047de8001011e5d8001408005650185008064062e68001a19d3bc001c081f069000234800608000a7158ac0807222d5d400440800053b0c7dc803c080013902df1480a808045050005ec80040800eb9002cdc809e080570700494880d6080958100b724802c0801e71062e04802a08017bf069730809a080016100b85c8230,
  0x8024d70f604c802e0803f0d00f1388018080766f000888800c080006d080022d089b2100aa63ab8c017208025810f83b88014080013d08001b102bac10030080017b1354a0805408041cb00150880460802159001314805a080004f0810788026080180700f1f480b408660a10000dc80f408c434300009c827c0802b6f03125480e0038bcc0018080d9eb0004ac805a05c140005e0665ac00920804f630003a084920800293058654811416766c00100295a4000c04c5fc005008c6c1100004c800c09db74000a0e1d500012080034700d71c8032075538003a080035bdafa848050080110508b1148076557928003c1714b0000e02a76c000a1000125a3c9e0800c0825dbd0007388030080cec90065e8807e0833d8100027c80a27d1c480030037ea800141e48e0002a08023c5003f5c801601ef6000080801da50d07f0803c085c51900002880224dfb140144080163d061c5c821608027550017a08638,
  0x8003050179e880303349680056082520d0007f48078042074000a2ba8f8000e0806e150031f48012080015125e47881fe080ac390049348328080147100d52481b291e7d80034080044f021ab0802c080486b0008188036326b24000c2813cc003a080023b78f84080060801d9f012bf4802408018f50016ec80602b28ac00500801dd702240c804e033610008e0800e27013e84802c12bf3c0022290688003c9f7d400048028d7000e03e8d9001900e6b50008c0800b030637e881ea080095586b734802614b44800702936e8001a37d084000a1a6df000500996b0001602f40c051e1abe58001c337a700062080cd5100375480221275480044089da090000a0809a10aa0c002672502000460805b2b02b314801408005090040b4804e74c2f0003a08004bd11c2d4802c816c74004291e700001e,
  0x800d210040c8802627cee400420578d801ce081692d0009ec80580804d33001b24800c080010107c2cc81e2025400000c0a03a800240805cdd003520803a21395400201ff07c002a08083410003f880100855f7b000108802026220800160800d0300ae0c800c08009fd002cdc8056080024ba353b8801c0802a0101c0b0800c080052905b248802c06e8a000401e5a600146080553900e9b480a806035c00880800c73001fec8186171618048c080b413005d908074080a88f00d3d8800c080150b1a0db0801e0875c130001048004080c04700017480140c9596d00000480042fee24006608003f105c2b08068080003d0c6400803c192bf8006a03b4fc00260801613000aa880240800dcd042020807e08000f13058548028080b17f000dd48048080079f575ab48042084fc000c008020fb00654080c0085cff50000c080f0180006114f9a080f80801b2f00e1508012081418300113c8060415444000a,
  0x8021a10008a4801c0800047080028d0866dd0090a7172c001a03464800161262c400627607c800160808af100ceac805a0805a130002b8808408007cf0025e080420808a1900ae2480200800139348304800a024b28000208122f9000284804208000bf240e00800aa3616400f804f544001e0800f07010ac0804208006df00a0048010081ddd30000b4801e31362002d0026340030c0838497000168815c0800305045d5082de032af400a808023f907afbc8004080023387a32c801e10e660002624fd84003a0ab720000208010fd18f7ac8034080031315f15c801e16f21800140801efd044030803608012df0861c4804608010af072c78803235c0ec000622419800060696a400186b198c004c334bcc0008080022d15e98c805a0c72b000a00800b033633908098080049d0118a080707d4cc001b00800665007b60824c08003ad3cfa3881d408000a70800265018f610054,
  0x4744400ae08018d7004a4880162b2834000c35da14004e08008db0501188012673e54000ea07c4800160800f07002034804e0dddc0009237b4940082080041b1ff6c8841008002dd008698808e08113ab000744805a0813b250026e880020482e4003a080050380967082580804e17027600828e0bff3400540800823049d64805c08000890fbaf4801e35c758000408004d5251dc0803808001b70800377031331000a01a4b4000e086fafd0000208012080025f080045d006975002a08035bf00ca288018080010742d9a880400800449010c688014080a86d00a610807808023c90033a080280801253001ad0801a2acdfc0018035bb40046833ca000080804f8501e7d0801e0800fbb055dd4804e08012b9000fe880ae08052130002fc802435cedc004c097512700000c8086038f300228080193301612083360800f2900113c805852cd9401ca397b7001e416fd880006be3e84002c,
  0x312120002a962d3c00a4080088300640c806a08001f30447f08048028f2003680800053080017f2c4591018408056f3003558820a08007f701bb04800641bc98000e085b9a900005c80060800923002080809a080094901a94c80ea08004a90481088014080074b134f9080c01ef730000a08948530000b480f0080a2c50001a480200377d4002408134830002b480160805c4d002c888026289784000c0f5ec40034034e24004808001f301b57c800e3c38f0009008011a70d8d90803a08029d5000654807abdb248007008014b1000dc88068aa9e28058e080025704cbbc8366080017b038db08004082ea03000a9880300cad58001e49babc001e08002f9086df08042a2e0dc00380baafc004e2420e0000ca0af980036d4654c00160c7470001851e040005411c8c8000608005bf0305f48044b9e76c008803dac40036080037702f4d88002,
  0x8141b9000690800ca716480078b116f80006089c64001e0826c53000fc0803c0879a8001a169a14005e08003351026a8807e0802c35034c2c80080800dc700b764801c0801813006cfc800808001fd15143c80460800acf05f868800c3db8a000540802903000df880060800859125994803e0204d0004e0807ea70165bc80ee0800be1001a288024081a61d000090839262153c01921dfe4800221163c40006029298004808002d7017298801401b860015c080102502ca88819808028610544d8809606b8cc00220800a6300a18880080800eb76405c880669bf914000a0801247050ec88030080116906d6c8802a0801ae300f57c80a23a55a0001e08007c3634c5c801a080019908003730480d100520800277aaae94803e080201100bed0801c08907e70000d8804e08e0ad700003c807208000e30984a880620a744c003a31f560004a02483c00402dab6c000c080259300774c808a,
  0x31b940012080790700140080b225dae4006808001510ccd048060082550100073480820801ac9002808803830c9f80018023a080004080119b0056a080060800eb10c7d0480860800d0304eed8804248f8e4004808002a50442b4808a080a09d0002e080a00800d1f0889e08090080cbb3003cc080200b0d80001001fc2000860807b1d000d94812608009e3001d0882aa9b86ec04b2080517101efb0800694abdc0070080266f0005dc803248760000585cc2b00078024a20004808001af560e50807a080160f00c6ec80781788a400a0080d06f001044801208020ed005208802a08015c1001164802a08001cf0799208018290eb0000629c2ec0008080729500ee64809401e12c00086a198c000c03774400300206ec016e5ff8580030080094f00ba38808809f6fe700001881b8082d2a70001588480080183b0ec888818612d054002208444010004f88024,
  0x6773d0003c868cc800080d0d68003605b474025208021c7002d9884da04838c02280234ac00280813e65001bb4802a069750001e0ae30c0024dbf72c001e58fe300026080399100050c80460803139004818800208003773703ac803a080013908001a307ac4100a208001cf009e3480140468ac00160801c55029e68800601f6d40018080063d057204801e0800f07016110803e13b5fc0022080014b60819080061d6454001442c6340012c26648002a080262700190c801c7382f4001e5d8370001208006cd004b3c805c08074410121f4805808000d31ee84480486f7e84002a0c59a000500801319050740804602328c00a4084535f00009480ae2e5ad001480bce8000300251a0007e0809f53000504823a871290039e13f22c016030003c001a509f800060435c400010714120003e,
  0x803e3300ac3880aa080059913b73c83a604bc1801a008009070026a881600800137014118800c080109d55bf008050080df85002ba0800a0800373080051b00570d007408011a7011644801637f9380096080025f86ba64802a08003e5007f3880624df7ec00587c75ec00d40800a57323804801e08002a100e920804008003f5aad7e0800608006f1005ab480a4093054f00001c80c612af000078084fcd30000d0826a080092b0073dc801c01bfcc039c04041c001208008c3007788802c04c210004008006fb00fc9080d408002c5985148809aa7c3f400440810ff7000314806408013d500786c801e08b48800423653f40014afdabc0016045ab000300cb2b0001a08001512f89ac80b47ed414009a081980b0007e0800676c86c00a803caa40042080006508000c1189a81006e0803f7d036a3c811430c1ac004217c668001605034c000c027414000604f4e8000c,
  0x8002810c10208054080078b153c78800804caa800d21958cc00d00800d8716c614840e22f48800920f79c4000a08000c70140d08074080021d5c1818805a0800f590025e4801c0725dc0366080295d003e7080c208051d300de2c801e0394300016241be4008a084534700027080020b0614007e080af2700ca3080120800c830218148070080150b00e664801208003054045c88068081f6b50001a88064080144d085a10800c01f488008c082e7590008008060080016704a2408078498c70025c08446230000d883aa082976d0003f4811ecfba7801dc080004308000bf0834b1002e08001a5011b5c80ea1f3fe000320d6a2c0004093dbc00781f0494001a08001cf5bbc7080240804903006c9880048937c000120802b4b02787c80262ac01000280800259ceb080800e08558cb0002b48072080046909db8080040845e230003a88006080038b009174801408010f3001624800c0800095029414803a,
  0x800347026ce880120804adb00434480aa1333a0001c03eef80002080038f2be72480dc080314b00083480365d420000063e880c00fe08040a3000fe8813e71dfbc013809f3dc00ba0fe218004e08025130113d48010114474001808012b9001224803c1ca904010a089317900002084e608012b500a544806007766c003a08149050002a08048080013708002690522310012080047f02b47c803e08139bd003b908004080149f046308801e080bfdd00081c8006080015d0800175016b6100246968880078356808002a0800aa932b41c8074080403f000644800c08001f301e97481180800035080018546e63d024c0800c8900174c8020abbc740040281904001a20a418005e08002950800409016e25005a1245480006080016f03924c803ec9bf60001e080da090019c4802aac63d0003c2ccc18000426ad50003e1b2f24002a089011300008080280800565013ad08084080faed0008288024,
  0x822f910008d886782f95b800cc0800fef068350809c43c358004602ad8c0018080062f0224c4806e0e55200010080286100ce408032b7201400125c52e8002e0801ba7046bb480ae5b3c8000140806601000ec880d60cd5cc007e08005cf003030801e83d5dc0036083f62f000048802408002830222c0801e01ee64000cada62400660800a39023ee080262c5b140016080684d0077b8802a081447f0020648018080fd310002f4802c4de74400280feafc001e0807019002340802403b3b8001e302a6c002a080238f0408a8800e0800107016d44832e0800eed0a44f080480805149039120800c0277f8002a0800f1700ce6480300f28440104080080529fc9c803408086b700438c80060800fad0073c880a408008e1d906108024080059f1127188226080373f0017ac803c08175330001a481b2080092f06eda0805a18946400b4080954b0005d480180800481012f14805e,
  0x84030000e245c9c008208000ef065eb081500801039003390822808034bb006600803229974c00120800137027ad8802208003b307aab480241542e400f0080052700b43c803c0800053055e24801e044e080018383ec8000e081ef17000c5c8088089d6c00560801b3b0020308066179c3c01ae08231250002e8831405aa00003608000ad0800209025f25008a080230b03068080840bbe3800100800a9f0036d8800808003b92440e8800408001330870c0802a08007270e4864802406dfec002a62193000060804d810044f480420802b6d010140806208615650000c4802a08003a90cf248800a0801727065364803804216c0072080055db8994080760808bf700027c808a080016114c1c0808a765e04001408100a300284c800a4639b0000c0801253036588803002374800320800d3f006d0c80340285b4001208681950000a880720802afb0116048044082a4990002bc804608005775a4290802c,
  0x8002bd0056888024080014b080025107b3c10006080152500a0d4806008002414dec5c805a0802a83000b4080c008006f700a740800835737000400cfb1000360466bc002a136f5000984480c0004608002a5045bf4803c09c7e2700000c81b83a21b4001008003f115042c8002080031d00a52880300801f4b0009e880e8080008b088608800c08000670eb62080120800a8500279c8050591b2c02985bd3c402e808028070b07e4800e088d80001c0803c29015c4880260803ebf00230c801e7715c00006037594006c085f40d00029c802408008831d712480b81dbee4003c080a49b001bb480f80800d550a670c80460811b310000f080080816d3f000760802e02c07c0042080032b93684080540802fed004ba883e6828eb400480800f47047cec801e0800a6f04ed008046083314500006c80420806f79000690808c0800cc74716e8800a100004705768480140802011006b6c802a082757d000628800c080046350f4d08010,
  0x1ea7d40004080062f006564801ac3a25003960dc994005801a16c00a208002a107c41081fa4a953c0054080257300956c800acd8120000c08009a91af718801a0af30c0022080017f01c470810208008291a127c8032244918001e717f4c001208000fb080026b011d29000a08180a3000654803c111714007808024410d776c80360804e3502c3a0810a08002f51723ac807808005778684cc8046080060d11ffd0804e08021e90254c48038080041921736480240a8fac00540253f4004602e968002c08008ddcf9bf08082118854009c08046450020f4800603f048001ebb065c01d0046f1c01f20801aa70015c8801041e5a8023041a5180006080824f00dce48010054e34005a08001eb009588800218935c01060800355009dc881580800f4d030ec88126080619d000c8c805a084575d0000b880160811ccb00132c805a0660d80006044c64002a,
  0x80a0e500099c80200800c8302b72480463b0748002a087c9c1000084805661e248003c08001751a4cd080120bfe1c00340413ac00f208031430038208028445f50008009c1d004f80802cad000b20804603c864002a07c98000081fa5f00010d163d000540e6f58006c060270000e10c054000a33fc600036082746d0000e480020879b00004a052b800244a4de000321f4a8c00c608984250000708412036c54007a0806d0f000338800c0800cfb04a0c0807c0876a80020082a22d00075882d408006bb0110a0802c08035770008f8800ccde4700046552bac00de03ad58003201c294006408024cb022d648024080591b00fbac805a0800685787e00804203eba4007e08004eb0e538080ccdade88002c08118bb004c10801008013eb0bee3080540198d8000e5fac74002a08bac470000388096,
  0xe80b8018c09e210022008148df000450800e081a11f000e5c8046bab178001208001af6fab6c800802d1e4002e052f98000e0a220c000a08030d1003b28802a03564c0012080100f002b5080480800f290b8ec0806c2d0c18004818571800620c6c4c00f41bfb94001a39675800180800f0b048fe88030494eb800340b4600004e0800dc90139d4803c0800e0951ffcc804a01aff800d2023c84011804692c002c0e7ae400220802867000fd8801e153234006008001073aca94801e0801e950344108050281230001802c620001208015970088f480044c128c006e24833801180ec4d8032aae0594026c6f710c018c0720c40034080006575909c80800319340018080458f004d2480043c372c001808000ef080072701f1dd008008059d1008084803c0301c400482e7254001c,
  0x23e91400020800955009bf080123a363400161fa220001e1567740036080002f056808c00e4d01dc000a229248003e081533b00051480460800493006cc0800808018430502f0802a080f257003c14803016219c001608000e908001010bdc9100a80800cbb00378080740fdbc8001c059be00048080036d45acb080380802db50042e080f00817071000280804e0928dc06a6080002908000c5177bb900b602e58c019c0801c7310e3cc80066f8538000808001df0103788022024174004426d89c003646a0200060080099b5da8e08058084c4170000308048a343a000140800059027e9880b20f23ac00200808fc9001964802a081643f000980802a0800fa704b31480a04109040024084b6970000b4804a08073df0051d0801e085a76100004c8012080107b0010108024080448300c128801e28e134003608002d7006ac08070080bb5b0002a080c60803701003d8c803c08001cd080051101ec9d02ea,
  0x8070790012b480120800119073230800c08010f30311b8801a080e68f002f24800a4b0ed0004a08031c300683c801c3bc2d4008002582c00d22befa0006418a908007801c608005408005db063b40805a08001852ded3c81fe20013005c439dab80042080009d08005ab03054d0038460924007801be2c000c3c2cfc000605558000720800a7f0542748084793904018a15af80005408002ab007db88024080191501d490801a080191b004d848010080015b134f3480144ea084000a0800199010e0080180a0cb0001a080335b001c34804808626400460800c11088c80804808577000683a83e0005e047b2c00020818cdf0006a082b611bc7404c408009710017bc800c08093e5000e7480c608097eb00ad78804808041590046788018066bc80082587cf4003c0807bb30012e4804e08000c115cb70800c0c5958004a05c3840028,
  0x8001912f4054805a08001cd0ce9a0803c0803d0d03b1788084509be0000808005030037f0806408020e7000f78803097df5801a008417a70002d882ac08015411864f0818023f8300042080074500c95c82fa01b5a801080800061658828803a8cf754001a0806c2b000260800c08041bf01f65880040829dd1000180804208019b5004f74801250a1c800360802b990005348024080016f409d948074b04f940058d9da8400300827235000654802c08168cb00016c8004a0f674001e04a9d00024071fb8000e0f72ac00660801169001720805e080017b0868d48054080006b08002c50936e5000c0803cc700326480f20800ce5006a00805208008230365dc80062cb5f00084080004f08006a303aa89009205578c03241c5e8c0558203974007808000d302a36480b215793800182610180012080371b002634803e0800e5900371880480800f0d3c08f8807e09738e500001480300656b40004,
  0x1a3c14000a0801f010f86e8804406d4c000ae085861300014c81ea080078d491c7081260803ed7000f9c808401f20c0018841e3c0026c2ddc0001253014c005a080013d07a5a8854408009ef7ad36080860804963008adc804cba1d7c001a080642b0010d8807608037f3001d0480600e7e940002785ca800040e48d00012210eac00f8098b91b0000148004200000741eb6cc01408030d1000c0480120800e4b26ba1880880803c4f0004088050865b68007808017a50048c8801801dd68000a080100f1e24248060053db401e6199f9802fc07a600008808000e51f6c50801202a71400f6080ec21001aa080860800dd544498c81904461cc01aa1175a0003e3267d4003602d4180006082d5dd00080c801e0f1a90000a08000c5033fcc803e1c41e0000608369370004e480a208045a30007d0801c3633a8002008029a7001f188082,
  0x24e3c00700c00fc05480803a4b001b748022420240007e01cc74003608045c7022c38807201a60400424dcf70003808007370c10008010080041b228c6080800942e00006081f2710004fc8060080016104414c80121e8b70005205eca4003e0802f29029870804804b740004c027ee8003606b394004a0801cb7030e78800c3f679000e408006f7020c78802e080032bd71534807808001cf09f534811c19ec5c01c601f9980104048130023a831dfc0148080013d00fbf48140c1f994003408000a302a78c8002087592900004081140258c80012a05134000a08001370800199064fe1000c0800a13009678800e1b94f400f6080032913754080724c0c9c000a0515880036225abc000c08004b10038f480cc08078fb0006b4806c08085a90009e4804e0805bfd00b38880680813e91000158805e080863f01053c8060af695c0008,
  0x9c01b000500801d69035d10801603ac1400f8065984000a080038f1167c0802a494cc40030080307d0038dc801e080156b004ad0800e0800b29002ac480ac080f7c001a19e08800cc0801693001070813e0234d406520801d6303b7908002080457f002c8c80460cba6000660804e1700942c80c804cc7c002e0f1c980012081ace1000bac800208005290d750080cc3c2de8000a02151c0080081df40046080359b017e38800c080015b0c1290801ecf723c00629dea1000105b6b30003c080a5e3001008802ace65440018083f23900024c80060801951104118801435e120008a08006795e8e9c803c097fb7f00001c80720807133000bf0802a0800ffb00485c807c0800c9d00e6ac802c09580c0012080006d08002e30cc8a900160841a7100024c8012080085d00b0b882ba08046df04a42c804208087b3000f208054081b3ad001be88072080010f08001c1082035002e120fd80002,
  0x80051b03d5c8815a08006a3031b3c80680530a400361426b8001e08001bb092f8c804008013d9014d6c80240431f40042034d10004e7938b400240800a6f657f2484ca0847d0d0003f880a015643800560c830c002a0839dc1000188800a01ba14032c0e4b3c00104f4a0c0068080ec6f0005a480303e7b4400b208019331c8108808a08045550022448038185414000a077700004a7a497c00780c9adc00161ef6900050036dd000460802965032e7480360800515002bf8800e178d84002a0800c770883d8809a14c154003862cc6c001259428000f406d7e800da0800c0b01304c80b808029a703c5c480ec080071f12532c83c00800eb700e2cc8172032d48003610f1ac000e01b650000c08004b10467a8800a080c4eb0024cc80080af81c004c88f8b4005a0391c800781776d80054,
  0x80079f0b34d8802c062d70001e0bcd259000004808808039cd00ca1480b4080008301d19c80a408101bf0025dc8004080266f085a64801e08018a70a5e70809c080143b09d99880560804c93006f8c81c608023e301a2e080ec055cd802440804ec100144081be10c124001e08011d1044cc88070880f38013e080188f004614806e086174d00005080401d2e900008223040004c0802e33001cc8805408002ab25e3008096081a70d00024c80380800dcd00d2c48036836f18004e0a09cdb000014801808008e90d3274800408002590187bc801401a1d40060083cf790000ac80762dbaf00078080229f002160819a0e839402dc0801eef0046ac80e208538ab0000f08018080005308000c57fb181006e02d34c0030082ed75000124800c080011b3a3334800a0800493009cd88030cd9db8005a08003ad3850ec801a08047890034908004080080f5f91a880660ddc7c009608006c501f410806e88aca400aeb0bf4800d8,
  0x8118a9000b4c8014019c340082080028100c708806c08008bd0195c080020800a610057d4803a0805ddd00db18808a41669400fc0800185015ad482d67fa31002180800b5da79920804614f01c001a0800f530a10e080220679d4002423d174002001dfa40016080158f001a2880447197a0001e0804cf3001334813898a934001808000fb03818c801604111801b008049e102bfc8807e5a483c002ca6f64c0058080b501000c6c804a0f2360003c0a8698001e02870c006035229400543ed19c0046308028008a0435fc002a0802a5f0c5910801a08003e5014adc80c6080d855000bb0804208bd68300002c81860800b1b1bcdc080d2080319100c794826a160768005aa0c36c003a03dfe0003208002b319337c805e0b4a800018a93110002a17981400320800a93005ac8806402a210002a0802add005bd4802a,
  0x11a5f40054080079f00aa4c80363c0270006026a9f0000608018b30037a48086106e9800780819b3500021880de08024cb000b54800a9d177800540800bfb00e7f0803c0800151080018d010a29001a054bb4007608005570049c8800c08004b1b9c94080320804c2102a3dc80220803ff1004848801a080baa3005884801c104de4008666a060002a33e95c000420e74c00680cfcd400d00801b05003804813e0d0128016208065210002dc80a8080c77f00021c82825613c0013257278400720dfc980012080083f312234802a08000b30b0d0080da0b7c8c00a831564c001808008a5011fa480ba0800ec30102c880100401e8001a0801fbb02c77c8022083ed290000c0802408022210778f8802c0206600024080004f0dff48803c079ae0001e0801c730015f4800c0801f1b1378fc800c08005cf14045c808a0d4420009c0814ad3000c3882ac0a7ab00106,
  0x86a6c3000054831208b6f803ba02d7ec001e080004341bb7880680800943078da8802a18f9640012080f9a9000200801e0b3834003a0fad7000620c67c59000004804008008f507a7e4824c083479b0001a4800273a3b0000c09280690000388018080d5df0003288024120760006a0810c5b00012c802c0a1d0400d809bf4cf0000148076749748002c0800d85007c408030080076120a620800a0800bb9217dac80187567d4004a0cc1e80028034c98005a08aed550000248014080011b01b40c800609fb0c5000010807e08003a90145b4801802ae8c0018080035b2bd29c802e0800a3d022e7880568f6d1c04c6080a7d700162080060800e170192b4801e048e28005408072cd00a17080066b060400200816c0f00265c803c06efb40058020de4001a03273800b804f0c800fe080114502f4ec81ce080033514cfc0806c0c9a4800240803fe901c3a0802e,
  0x8163c700026c876c091177900003c810e0801e6d047bf8803c080003b08000ad0f78f10020080016108002cf05db31001e08033470038e4804cd944e4003223a69800101f762800264b5a4c0012080008908000c10446d9003c50b270001e22d1ac000c08015290027dc800603dab0006a083d4ed000264801e3cf4200008041990003c086648007e0829ad700069480840800481007f9480b808003a91bc1ec80080b75779000004800a08000c10165c08024413d7800380a1588004008000f108002ef0b8939010408007f717de8085404c0c0002581b4750010071fa300072081267d00093c80c8081d8a90005ec804e5be8c0000a08019a9001af4801e080082100e1f0801e0800d0106faa4802a01c62000060afa34003e08003473209d88012080463902159c8040080045d005664805c08015c5004c9480400802267015654802ac61308006e080062b00242c80040802ea5037cd4802cce57bc0028,
  0xbea50001807eb20004008004195b10a080667052c400021059700028042d8000420807ca300ca74801408026c3000d7c80060806fbf00489880760800d8707f7ac808a080116f00aa28805c04da70006a06a71c001407db3c00340800f0b001464806c08d19d1000024803829b3f400600801163000dac8028212154003c0774fc008a0800e4b008e68803eb6416c00a808055f3000fac80065a1af000ee0801d6302c724832a08004a9062040845c080fd0f00538880062f1b1c003c08042b500e25c802608021b50008d880300800859001b08801c080b659000ea080b60801183001964802a080195b0fb560802408016e12bc32880f66aa06c00300805c6f000f94801c03438c000c080010d06ca44804e080139d004ce0801415c0e8000408001af0800905008f11000e0845f1d0001dc803608001b70416d880780548680006049aec007e0806c550020f080281bc6600092,
  0x80e36300017480500849f4f00010c801e08001c108004a9008811000a080011b08001d300ed9d00180800347c4a2ec80780808df500c87c819801b8dc000e08016eb0011b080120f879400160800f0d07c08080360803b0300072c804a0802cb7000e80809c0801ab9003b98804208000e904a5ac800608000ef06e3488054081268f004610804e60956c01a26f0f900054248298005a08104f900051c8104421da403e22971c800aea31d9c0044080049300607c80040801f910090fc807408031990360ec801211c9f0000c063f38004e08036350075dc802201ab98001401c550004e080af750008d480ac0800b570116c4808c1d320400280805e2d00a1c48026080166909800880343bd1e00024080285b00073880540800e59069150801a99513400ca0803445024c488018453ca800a408154430006d0805a08077030034b481f60800059141270802c080652f013c288004080141b000db086968ce41c001a,
  0x1a484000c0800851004f74802008004190304f4801e0800c61016ca083b22cfb5c00540813b3d00036c802008025270348c4801808d6c400220843c87000060806203d70c005e08a634f00006080240804f6703c708806202b2ac00ca076d4000480804a23004ad082c603365c029a210ad0000608017e11182ec8022080015d0800355023d610020080890b00b720800c1f09180016032d2400300801a3501338c804e465960009008052e50192008054166d2800c0080c395001c9880d4080018d026170804c91dbc800140a2b9710000108022337cd4002408011d700750c80920801e8f01024081300803f650470a0802abe7904009030962400ce080485b00857080de087c46300007c81420803cbf025c50816208137b900042c810a08008ad0031e8822c7a30a0000e281adc007c1ee70c0018025e84006e0800e09006ec0801e080c98900547c809424db3c0198,
  0xa12b58001c0801aad001c20803630c0e40006047838005025a468006408a0c000300370e000200806c3500046080580262b000780bca000054080006d103ed8800c0686400006080061f5c3d0c8002082eb6b00043080520807033012954806e25687002040398c8008e48879c0006140b8000c0161700022e05d7ec00c08c5a6402c6064c5800280802fb3029b0880080800c41247e88806603a444001601c4400006082220b000b9480320800b470d3610803c46dd98002e08000d308003f50122ad00082a1a2c002808089fb00108c80081adde400c608a5000028080014b02c85080a40a5638012a22e96c006208000530800251058db102b80800f95038d2081a8080011b02bf50802c115a48001608002510093fc80260808f2d001640806408035770079c8800c086d3d3000060809e080007f02bb0480c6139fe800b2,
  0x249474004e08027c1002568800e031e1c0010080107b004644801eda21d00072c0318c02360800d6900b060809c080045d029bd8800608009590449e480400800a81036c6c8080080283f02aa7c80280802d4907437c80141a9164068208017f30112e0806e080685700592c8018080139f0484348048080cfb500011c801e02c6a8000a08015d709e814800e18dd68000608000fb19ab4c803c01e97c0010121ca400140200bc000c080134300b4048016080015d0abeb8804e03c714001e0810b89000330800c04d0e8002408000610800907029e510036084c5a10000cc80500802ed3058fcc8040080024b02451c8002080032bb98c008004ab9648002408024df0006908090b551b00104121888009c080664d000af08570102f100168a440e00028080128f1757d0805a08007b500216c803206b5d8001c034800000e06d964005a081fe13000a30801c286c080050,
  0x48e88059c04da800058084f879000030803675ed6c00500264c4004c069d44000c0618b40080052d44003608007bb01b3b880340200400030080174109ba6080d25258f4004808000bf063bf480b446098c001a04add00064023c58002a085260300036c8014082c1dd000a84800608027c5079c4080480800a8500e4708018290b000036080a10f00037c80a008004b197f1dc807e080033d00e1488054080095f0017d080683de4a000e20804801000a44814028214c005a0839c9d00038880340a938002b40e87a8020408001011ab0f0816c10000e3493e18803c01cbc0002614fc6c001c363ffc003608008e131f1108006c537b400540fa3bc000615d4d00020a4c09000160ce28c002008a543f00001c809001e844000c32440c001e01f310002a082c2df00023c80888b4a540084,
  0x8132eb0008ac801e08001390800239042cc1009649776c004a081381100010080220be8b4000208000a30174f8801c0800175148c80803c081ef89000108804208003c73d08fc801a05591000c6084e5470001dc80480800a4901aeb4803a08064490042c0801e04212c0036080122900dc08801e0809da5004af48014454db4002808024a100afd48024034f1400480801591007d648054080090700c03c80780800ce311d9cc8018c49f2c004a08000ef1360d0834601979402300532dc005a019c300018080cca3001b20807c0800e7d04dec88072bb1dfc003c072534000608000fb1ce600805a13c80c009608017c91111e0801427ee180034020670006c10c578008c1fa56002b60805bf100c1bc8032080119b0028108028066480004e08910c000e08008e9c5634880300800cf18a7dd8803c080378d019750802e0803cd1001a64800e080015b08002f902fdf9008866967800d8,
  0x1d3a7001cc22ee2800b408000c5081090803630273c0080b37be4006c050dbc000417d18c003808fc9eb00001c80060831ff7000178805a0d4d440064081ec3d000444801408016f9025a0c8006080033d03c0c8801206a99c004013ccec0062064730008e0800e09006cb4802008486ef000044805408399bf00005c801e080023908007d3007ab1006a0804bcb000804800892a34400a69ced6002940800449049698804a10763c000a08026ef029df0800808002093091c08028080dd0f000a50802007b1d0003c3c5338006c0804997023e60809008003fd4cea408076080349d009a2c80ba08d9ed300006081880a5730000a09bdfc00084ca794001608001070800337010681000eb16d24008a07ac3006f0441850003408022f702ff58804e08031ed00a85480380801ca5019e348012507c0800840805d3d004af0802e0803bf500f12c802a17cca00012,
  0x8003f1008a54812801b92c058e0802b6f000e1882c408000590b63f080460800269043fbc8026080411101fbc8801008030a902b0c8801a080088361015c800a0814899002a308012a36fbc001e06183000e0155c90006408019cf08bfc880020d5b8c0004081e76f00057c8018840d7400b008038a7027cd48082080050b13f248800c01f770003c1f90c8004a0871e8d0000a4801208005a77cbce080880802c35009e1080c008009592a189081d00802a6b01459083121a8a2401f20800427004ef880d6080d83700390c82760800e171d91f0801a080121d258b14803408002090e381480080687740006bf3de8000408001073bba708074146258001256dd64003a0298b0000c0800251123c1880140495b000a608001510f834c801a40d690002208017cb054b34801a086ff85000088804008009eb001a2880420a33a1d00000c8162062a3003cc08122e700052880b40814da30020d08170,
  0x838b730000bc800c3e581400acaeea3c0012080144d2431c8800e08d35c100004480600874c4006c080021d124de4802e0804f190017b8800808072cb000358800a0804d33000e94802a08a6db700009080080804e4f02f5c0807e0336d401d80800b473da34c801805315400e6cd10c800b8080030508aac881d021e58801a2080003d080010f0bb56d037211df6000800802b8d009a6080d007bb4000382587100004053a78000e96c4c4004c4bccb400320baf70000c15f518001e0800d011f5d9c80180338cc00425d77a8001c08656150002108018080fe930033c080086af4f0003c080254b001c48804e10f2440022033d68005c08000ef023f2080b8026790000c62473800a208602870001d4800c53574c006208003fda1c9488016525ad4000e0804b49002270800625ff340010719634008c080016101b6d48004,
  0x35d5400020333680132082e0670007c4800a0722d0003808139db000ac0800a08016eb000c0c8012beb4f800300800cf7118cf8801208000e3019be4802008019b50009c4802a3bd4d0022c080290500079882b21949dc0192080062301e870801291ea44000222814800e40800293017da080700800ceb3276c08054049158009086a28800cc06c720001e8b1cf4000802812c00760800347006408804208000ad08001a305d1a5001a6e5370005a083f2f3000154800c0800fa705830c80a008083d700888c80300dd0f4000801c69400240991e6d00001c80544b68cc00060873b2b0000988132080119b0029a4809608031430014c8806608033250006dc801c08001eb0137f48026026bb800600800577003658809c0536600514080063d175188803c080006702940080c214978c00360800fad001990800c08026c30005c8801602622c002a08102fd0025988086,
  0x800175371f4c80862e28f800a00820bc9000198809c0808b21002ac082be08b82a10000b4801408001eb29a34c801c02613c001a0800a7f67f1508054080586f0007d8802e0469bc00540833cd70006e48042486900002c08025270092488064080109d008b2081e005f3a003906b6700002008050e30066408006080a2430001848042c1d5d0004e4c2d6c000608026590059988024080016111f9c080400db8400132523fec00060801b650011d0800808cb1a9000040807808061cd022fd080040800c73041508803c035e50001a4ea6b4000c24e17c006408036bb0052bc803e093f4000300800a670028a0801802b870003c5c9198009c04e700042c2d5d280150686a680288164ed8000c081dcc30003e0803008004e10207808016c8b1dc0024081c4bd000474800c08013ff0282fc801408596830000f4802885698c001e08104bd004bc0808a,
  0x70cf0001008000535e6b908044080bd670011c88054081e359000260807e07a78c01a4d1aa64004046cfd400500805da901e1948028219c0c0078056544000c080491900045c8036080722f00b5f880320310e4006409300d900000c80a2080006102d258802a080010d070b2480f608013d5013f98800e08017b305a8e4803404d5a4000608001eb008958805003630800a004a26802060801139027aac81c844d05c000408016b50018548090023d5400500802851015cbc8028080365305bb0c808c08dea1f00001c800c080af57000bd4807838526400b429df7c040c0807cdb00f03c807a0800e354200b08052080399500071480360800f47001140800e0803dcf024d7c801c0804945002db480022ddcd800120661ac000455c01400500803d7904c084804e080059f26f300800aa3f7ac0066080507700ada0803008041ab00c840804e0803c170008ac802a0804bb50003908006,
  0x80835100168c800608029d7011748801206c9fc001408063f500983c801e043c90016e03f8e400c40800a13001a4c80800832bb70000bc81c008047510011948086598240002208027a704458c801e2886c000140804121006d4880fa080094f004d34801e080481d001b788098087c0c70000c8806c20e7e00340080546d00366081880800fef001390803a7c9764001808000b535994c802c212e3c0040a0e6cc003008064c100030c8032bb1e3000840800679016d38808449ab0001360806d2700057c803c036abc001803699c00e0080a03f0028fc804c080206500b994803e08002dd05be28805a023e4c000a0804e3d000c30800808000470800259195041000c1b0f08002205268c003801cafc00761a2b1800749c8da000d0080491f00900080daa0256c00c008009c7001894815c3eec340162080031d05c450822c08016970165a8800e08039010327f48096,
  0x61acb000dc09e1d801260802fb300174c801a25cb2800305986d8008808003a102158880140801127019ca080222619e4003c1993d4004808001b102583c808a0800943d6db80807e082e62500006c82303d1164001067ab74009608087c700106881c2080010f013b3c819a0800cc76cd7208084080090732fa5880e2080002b0637bc80020800b9b01a270801c0e8e78001e08026530009e4802c080c65500031c805a4c7f3000660432ac000a070d100008d4732000600803929000b208054022888000a0850df10000fc805608001c100af888016080f067001a0480f893f8fc01cc0800107094dac80e00801471001844808aab99b001241c88b8000610a28c0054080755f003e7c8012080008310e69080a808096a90045c0801875c3f0003e23f174007e0800cb526a3b8840684f864002a0800eb7007218809206317c000c08008db005a8c801c,
  0x8021c1023f188004080049d003f3080020f0dac0018d513dc003a080038f522a6880840801ba70dcb00801e0802b310279cc80683a4f54014201d9700026080096b36de44805208000170b74808036080038b0380dc802c01d15c01e4080130d00287481aa08000fb0b1a2080200d6e20000c08009e30e4718802808000c13b9628804e0856a9b00003c829c0800c954d35c4807ca4997c008c0800101083df480602b891c00d608dc18000806ba0800660603ac000a0b7648003eb1932c00100807e71000fb4801408014d5010dec802a080b53f0001a080a0080e92d0026a080420802d8901f104806008015670535bc80500803ec300077c802e2455e0005403b6b8000e0801a4d00db2c80f6d951100172287ed4033e43fb5000580805a170213608006080038f25dd9c802408008c300f7d4809c0a224c005c0857fc011a6cfda8007e08009f500a7bc801e,
  0x60f6fc001a020ab8001e084ce4900040c800c081ac5f0000dc8040080260b0562bc803c0967ccf00000c802c08a14b5000044814a083c6a7000340809a082b32500006c8020080363700043480a056178c003c0287040008043dfc0030080023b0128cc803634e328005401a29000ae207ecc013e08e50800460807b5f001cd480780800737001f2c8012080cd3100013880b00800a9300cbf8813c5292c003681885f002800806e15001050804e06af2c000e,
]

theorem S0 : RSFrame.seg 52065161000000 52065161998042 0x410400104110504154144155105145555551555555115544555545155155555555515115555144555555555555544554155155155544055155515555545545555115555055554555515555544555545514555555155555155515554555555555515555555555145545555551155555545554555555155555555555545155555545555555555555555555555155555555555555555555555555155155555555555555555555554555555555555555555555555555545155555555555555555555155555555555555155545555555555155555555555555555555555555155555155555555555555555555555555555555555555555555455555555555555555555555555145555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065160991808 0x0 D0 7573 = true := by decide +kernel

theorem F : RSFrame.finOK 52065161000000 52065162000000 52065161998042 0x410400104110504154144155105145555551555555115544555545155155555555515115555144555555555555544554155155155544055155515555545545555115555055554555515555544555545514555555155555155515554555555555515555555555145545555551155555545554555555155555555555545155555545555555555555555555555155555555555555555555555555155155555555555555555555554555555555555555555555555555545155555555555555555555155555555555555155545555555555155555555555555555555555555155555155555555555555555555555555555555555555555555455555555555555555555555555145555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555554555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555545555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065161 * 1000000 ≤ n → n < 52065162 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065161000000 52065160991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065161 <= b) (hhi : b < 52065162) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065161 52065162 RSData.cov b hb hlo hhi
