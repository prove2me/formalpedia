-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_40_b52065011
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:14:24.370676+00:00
-- url     : https://prove2.me/submissions/8d8d8351-6cef-4737-8af8-d0266607c7b3

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065011. Every even n in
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
  0x80121f002ec880c60734f400a2080259d009918801a08ea6d90000148036083e6e100051880b80bef08007a0eebec0082080025f340cb08108046860004a630bec001607bde0002c082b3d90000b880941916a0006689505c000e0801591203018800c08001250bd92080a0080077903fa2083de1af964000c098a71100000c805c082acbb00031480120803c17003190802408043330141388054130b40001e41b40c02f8080008908002b30578f50134080008b0232e480162e260000140804b59000698802e0469bc000e2d2ce0002808f085d00003080240810f7b000228800c0800071089a3080480800061080008306ee21007e130ddc002419b87c0054084246700024c801822a9dc00320800e09002fe080240804ad5001f8880acc06c000020080033b6ddb4080c001bc400018080236b006710800c812a68005808004b1024378806808006850069b8800c7c29e01574,
  0x861aa10000b4804e035f400020080002f0e3a80800408074801a00800e952ed1c881f60e9904006c08009710b1fe4c5a80cfdcc00160801b25000ca8801e08001750597cc806602b83000080805b87000820800a06219c0008080098f004f84800421f81c006c080003515bea480143212fc0066031fb8002a0bd2bb700000480120801003059ef080487c9ae0005801d250004208038c50070748002037258003408001250231c0803c0812547000828802408006c501cf80802c08047e100e738807e08009f5925bd4800aaae158005a080031d2bae1481ee367358008a8a23d401ba080386500b10082d2969fa4010808e524900002c8018080059f011af480340699cc00067894980098498968000a080078b0024b4803008006a103d554800c0800757002d9c80200802683007124806a3e2218004a03724c000408015370b127c800e2752a000ac,
  0x847584004e946560000c0800fbb15eef88024049380000608008dd1f3464802c37f69c000c0801d6302579c803a89f6d0000c0800cf706aab8801808725c50000d880540805dc1000f60800c859e18007a082d0bf00086c80ba0c9460000a08000650ad8ec800c08011f5001374800e0800ffb00dbc880240cc0b0001c028698001831c6c8004402e3600064093af800180800a210024d8800608002654853dc80a8335d8400784312a4005c45b80c002a08005f300559080a22e92a407a89066e4001406950c004e021e4800880804f81024738800208000ef080018d1e107d001c084364f00009c802a0612d8000c0806e330087c0803809053ef0000108088080570b00144080080233f0006643e31c000a082e6e5000150803601e8dc001476507c000a3066a8000212055c002a69d33000120803f6501a2848028,
  0x804ed1000680804c0df188001e021e1c00300800071227fdc80020800679304418800a026afc00aa08765a90000a08004080299b034158803805ab18008e0de324002608001af0fb900802a0803dcf050af4805a05cf7800420805dad00050c804608598db000048803c080089f0058b0804a08e294f000044803a080043f0076988008083f3a70002c8805e085164001a0807663002488807214cf9c003407ebac001e3164a0004a01cc8400e25f3ce8003c0816ff90005708006101bd4003208030c70060e080040a38780044081fa390007f080ac98c23800080d3c880006c1b28c000c0801e6d0b46f48072089c7c7000020801e080085900214481989689a4001208012530a127080160a20cc062c0e4a3c001c31f68c00f20800ac1382e70802a73f0cc001c0801c8d000b4c80120802f1100f3c0806208007e102c404801001c6d40030,
  0x80036d0e96dc801a03844000360833ec5000284807206e7b0001279c534004e08013d90012d080044f4268009206dabc0082080061f738000802c080016104d10880420800b930059e48004080460900084c8002d29a58005408000a30c0e50802843fce0003208166e1001b64802a9a1c0800960dc064004605e290005408647803f00800b9b01f0f8809208090c500472482440815b0b00015c800234bfe80012020dac00160426a8000e054784000a0800ab50050b8801e0800aed007b24800e080103d02f0e0802a3ce63c00660803a7905c680805224af1400500bc98c00104d540400268c1670001e08005d1008c5480ea059840001c08002950219a8803c9858f0002a0803b7b0027b48014871e440016083e33f0000a8801a0196f4008a3a7ce000f401d0280012095c0407a602a4a80024,
  0x3c20400aa99ffc8006408006850060c081aca38838011abefe44000608148010004a8804608006418cfde48068130d3c0066080006b04b080803a07046400e408007ed0b6db480200829cc3000404807801ff84000a08000ef017a0080601b7d40011008001a3080a2082b008004630054c080060818f250001d48006080121d1631b88036030b940080089249700007480c66addd0005e4ad8ac00248ccea40018243e94007e025f800012029dcc01262e2d50004802598000361a1f3c00423b283000240800e59001d8880020662e4004e019898002a3bb4cc004208028610009d0800a080021d6dfe9c80500c874c002810e684007852e80400fc081ad070008ac841a5bc890021c193458002c080035f1078a0805a01ec5c000408004a929274c800e035968003008010bb43bbd8803a,
  0x802dd3012cc8801e0567d4003408043930331d4802a08005f308a7b08378080385f00084081dc080e2cd001af8800a0803ca700915c800e08039bf05ea68804208043bd03f844806609cbf800340232e0002008003ad014f2080120922bf300002c800604e41000640800f5b0013f880322c97340022032ac000240800dfd010758800e76987c003008000e308001b101d72d007c1c226400245b5edc001403e224007008043330060b480aa5c86600024ad195800f63e3f2c00b20a65a80030080010708001e702fb9900200a737c1000008802e08013ff006d2c805c0801625008b9c818008002ab021c0484480815fd70001a4800c06227400a2080092b003c18809209ce8d10000148036558538002209edf9100000c800e443cc800420800d215668cc802e0801e4f18e11880081cdb28007002d3a8002c283ab000160d71540018082ba0900018c80620800013116d70800a,
  0x238080012e087b46f000104801e080008308000e5097929003021f488000c0809c7f0018b0800415afc800260200ec0066032ef00088bc82c0000e0822a09000194803a080195b0e19f08044080094d00584880280801ba70016f88018080009d041718801e09a50c900000c801e103f500042c8ff640014080637f00d304806608003d70073d880520a303a100000c80da01a7e0029a4420e404780801b4700a7c4800c08005951dcc948038870bcc0012080011b03fdf0803415c6d800300a61b8008408002330f0b40804408002e3087698804610ea74005a0d7808002467f9b0007e255c24006c08000e310542c800e0930a95000040801262e544000a080103d00214880080801f1b013dd88060080b9930062c8801c0801f9d002880804e080c4bb0047f4804a1a89d000040800049080017b03c0190020080e071000d48805e08006d900c53480ce0800f1700a730832e08069df00e8ec8056,
  0x800d690082f88002080f223000454825208003050a02a0806608000e506fbe480041a1ec40038023f8c00160804483005010801e03d044002a08002870610e0808c080396b00479882a48fca0000b627c71c00280e526c0008080074f59bdd480041eafbc001a01d9980048080033ba2b94880100403380038080136700ddd8804e0c01f21000004804c4f0c1400542bc614023c08006cd100fc48004080b0b100336c800608001c17a5bf080620808f53002cd4807005225402fc3e86940066080292309ef4880ea080ef630002ec80b4379a14005e08000e3024ab0802a0cc5c40020080711500040480340bc724008a4656000048080029500d5f081140325c8004e09502ff00000c809208077c5002938805409b6aff000020800a0801f7b005c04801a0446080022080dbaf0001448032080065b00a1508048080007f0f032081020800f472185dc815465325c041a,
  0x80017b0160bc8050c0a774003a058fb000240800af30094388024080015b79d10080147aac38002a0c556d1000004801c080099b04f524802a05ce08002a080f35f00042c803c080155f00888c801808004553d2594802420f9ac005a082cf17000c0080300800cf72d56a08038080147105fa70809c1c4fd8000a08002e70433d480300801c09002a9c8032598a20005a43abb4002e2d53100054965298002a3a38840012991f50004e3730d4000808070cf0002548028082063b0008f48066505398002a0838f3300024c80de021d3800300800f2500c228801a08003c700520c8126080f5290007e8803408007550134d082120800301007474801008001bb0dcadc806253ed0800648fe200003c099618009c080008b0443108042631104006c02dccc00fe33f898019c0810bf50002408074049fe8001e07cc7c007208000715478f88058,
  0x4b0970005e645504015e04a068002e1b720c000c116e44004e080051704fff8800c080092b09a65080081e2c20002a0800dcd00196480401a1d2c004444f81c013608171310003a880da0800a93003944801c0801b6b00f02480781f7db40036080383300f3f08020bc669003580801607002ee080fe475d0c000a020430005608bdb2900006480220801981004fe0800612f1ec0072b36fd000f8080048b014e40801c08000ad0fcdc88050354e6800c608005b32e6c3c80e20802d1d078f48808c08002332ace80806cb8afa8015010fc280070633af8002a0800dfd00609c800803bac400f008097c30084bc809608004a929c5e8802a0800125156dcc80160805873023f588092080063d1063dc803412f6b400240667bc0084100001f28242c82d20800d8d24a22881f201c55c003a01d520002a0807a1100198c808c09529ff0000148028,
  0x802417016ce0801e08495df00009c848e0285280052b25aa400300e1b7c00082acfd4008e0800d8b02d348804a29b72c003c08001b160305c80581590cc002608234f500023080f0080091d111430816008000bf0b11508030518f100012025824000e0800d2d45a730802a2651bc005e019bc0001e01c9ec001e09f6d8007e08000ad0fd164801808003470176dc80201b856400720231e8005e01a2a4028a080009703d44880be0800bb700f15c801a081412b0032d8802e0232bc0036080c56f0007b0808608072ef0008b48106af97b8004e080075147e29c8024080031d1930ec800e3a82680024080026501f7308076080486b000aa48002080b5bb0009e080180846e8f000490804201fa8c00040ab8ac001e082c681000198804220f70c01f40806ef9004274850401dc84004008008cb001b3c80020eca5000464809e4004a,
  0xdf5cc00421f816800140429e006520850a400500803b9f00245c801e080af130018a08006164f9c004631ed98005c080049d00ec90811a3395e40166080332f0013b0803002ae10002408001f70257288042080243d0021848030080061f02c52c80240801993017ab480180808e15004c8c8014080127100c43480540800293385664801e08008211185408048a07e3000101a62b00032083e14700006480042f595c022208000532eb12080da0b34f4001008006f70444cc82a608004fd025ec0802402275800922648d400240801ec500508c8012080048103231880284e637800fe080502900bf6c805801ba4400e4080503f000624809008017bf000e1c808c0800445004b9480603ea34c0048080004f0d1c2c800a080055d004e48802c45421000220802197005db4800244c25800b41000029200300805a0b291c001e0809e95000190805401a1380064,
  0x44949c005c332c9c003c38a8b4008a08011451119b0803408009d902a22880383e95180036100011b047fec804c080028d05247c803cbcd93c00140837009000104800c182224002a057b38002208020a1000e94800e65417800823dd19c001202d780002a04992c003e080576d01d3508162071bdc03a608005e734caa083fe01c90c00120801ad70b4680800c50c3f8004e72481c000c01a60c0046165ca80006034bfc003c081c20b00021c801202f8800056080adcb0026ec801009d65c0048072654003c295aac0006039f60000e1a15240012080138b03bce080280654f0001272c084002a08008e9dafb3880360801bd900248480260800acf002d20801e0539fc00581fe744000808503830000a480280800a490a2a8c812837cf4c00060807ced00075880220265bc0054,
  0x80030103180c80325496a0000a268d7c001a080cfb3002a38804208076df0088548066052dd80088132c78004802d7f800320820a1900026c802208006070c1140801e080137b03f594800e08004a9079178800c0800e09002d50801c08015f7002a18801a0800a67014b64801203b2c00048b8813000d046e690007408001bb080032b00ad69001038fc28046a08008ef15b0fc81960800d8d019de8820a08009ad0049148092080075105e6708054080015100d2f8802405d460000c0800d3f0012e8801852863800580802383004c38802608030a304efd48018653fbc000a08112a90000d880120805c2f005ea480480808c8f00084c800808029d501de3c808a16ee00001c06c8e8001e08154d50001bc805a0873d7b00019880365b601400501bf58c002ab1cba803b2066d8c03f0052b5400f2080085d0032f0801808016e50183a08004026238006808004bd194938800a,
  0x386f7c001e08146e90003908026080011905311c80e408002a5080046900637500525b7568000619e06c005009553e100002c803c02345c001e0f00680064080a28b00723080b617d4640034026c9400420800925020e08805c0803e09000460803401b97800020800b0308d64c801eb95558001808058ab0008d881008d86e800260802063006bb486ca03b088004a06281c001e08006f7650648803008023e3000718806473fe300002080015b080025704ec1d000a080064d007e78800e0e63b4002208059990003a8806c759ea000120805c1d02c3348018142c8c008a08011c308c2f880480800b6f06eb088030080094901a29880080807703001b3880040801093002f7080260802afb0017fc801c01b5c400142a593c0028084483f00009c802008398b3000244802a041c600042080818900068c8066080005362b01080ca0800577025df4820a0819769001ea882f423c580013e,
  0xf9a60001e08051f7009574800c2e9234004c0bf8a40032047b900004080319100163880140ab6a0000a0832def00009c8020081731b0009a480300c4424001c08015490c3ec480260804fa90005f880ac08018f500e1f08044080012507d5b8807c086cb8900009081161879b400f41c51a40018021744003c080c06d0004d4802caa8894006012ea34003c0801db305164c854001a834015608198f50013b88090080385f0233788010042ee80042080023b0084e48012168510000e080121d32dca4801c080008b080013307e23500187c902c001ab5f978008a03097c0022080036d08004690052e10026080102504298c80220800373005490800608000c5080025f03ad7d00140801ead0e4a3480460808acd00357080480800233c60900800c080079f356f5880120800f3100816c8012080a37b0001e08020083f6001180f0ed004d6080116f0044fc8022852fc000060399cc0054,
  0x26d54002c0802d07005fbc8006089aba7000028807c085fb1f000030808006bdd0001c08042830125e8803608023c90351cc800e778b50002abe1cfc00120803c3500086880a2080004308001eb075bfd00120801f9d004570812c08001df57a538876c08027c1004e6080240801bc5000b28800e0815c1f00032c802a080064d004088800c080120d0350f0801c08000df08001510f01690032bd106400222c40f00072080006b0261fc804a0800f4d001348800c0f0da0001808000ef15e950808e449ae400120806b57000810802a080041b4e968480142d87640040080112d1cccec8044041d4c003a0740b8002c08070a5018ee0803c02c4c800580804a6b02c56880140801ab90069b0801213b5b4008e0800f17001c5080b408009f700466880420800287034eb481b008135e500021c86a801fb9c00380800511010a54800c08001a308001eb00b23d001e080b5df0058d080420830e690000bc802a0751e800340817ca1001a708008,
  0x8018df001e8080060803d7b002c2c801833802c00280807f63001a64803e0800e7d012c38801e14f5e4001808056ff0007cc8118cbbc14066208002dd1d19b8800c478900009408118c70010f8801e080011b08004270229ed00320801bd702aea8804205b42400040e0d3c00260808cad0082a08004080010d080011903b6e9007e0449940014080118d01d2f480282ef2fc00260d6d380048080f08f000488803a0801d870052ec800e0809f8f00330880c60801d3906683c813e48b23000603d867004b40806a0700280880060800cfb0019a4804e080039702ad20802615e924000a080090510a040809608084f70042cc8134085312b00025c80164f7b800068024a7000d0080059f0114f080120245040014179594004608003d7006e288002081561f000374802a080946d000860801c090ed01000018800c0800935094710808608889070000a4803408000c1080013912071500120800c25009fa880a208009ef41b19480b4,
  0x810001000258808674ac04016c0339e4019408028030c5efc80ba0b055800040327c000240801931000dc8801a111824003a06747000148932d80028ad4318000235bdec002e4323a80078080052f08bf388140453a58009608bcf401ce080032b0632c0803a08000d3080018d27996d000c080c18d0002ac807807530c00062af1380014080158f0039b08046080059f0048b480600e29ec007808010930043a4819a3f79a0007208004ff24af9c80100542c4004e08004a307d100802a1de1640080090b6af00001c80420800cfb1b00e880f4080044f15b34082be08263030003cc8036082068d0000d8804808000f1080017b1b0dc9002c08043a500071080780806857005080803a06a80c001e0801db3017f1080b60d2ed4005e08e09800660811140008080a76b000f1c80160800eed009ba08008080014b10537080b401cca80040080c0290006a88014,
  0x662d940028455b8c003608038cf01c3c8805499657000908c05b00006081193f001ee4806602cf88001e08001674fead4802c08032b700d21c802e08011590090d880a40839f1f0001c0800a096bc1100000c803036d1dc0050aa30e4025008016cf000bc4806008000ef025d64800e08001df080044302609100040c883800360803541008f4c806e081a81b0000e08064843498000221dea4005e0801e2500e658801e01cd9400a2b15508011c0801b370009a0805828803002ae08079f70049f4804c1c52f4009e081400b0001c080460804bdf00f1d4803c08003c70c2184804408005cb0931ac804e080144d0038f8802e0802dc50a81a4806e086fa930000208024080ac1b004d0881b608000e9017f7480be0800bb901539080421ae9a401260817e31001ce0802008001b74c7de080960a9d6c011aac73c000f608004cd02c4ec801008001190198e480604a24dc003c080269b016a94805a,
  0x8e1c3b000030800607d754006231d9c0001e3bf4bc00841cae7c001c080586d0059ac801e0262f8001e0237240242080004908002950f5d990066098fcc0094080004f09f4d48488243934004802c53c0094cea0540068089c2e70000ec81020801c09002d58801008064c70006488014301d5000340b3da8000cb00a30004eaa472c0030a03adc004a59ebe00064114d680002080acf70005a480180800c075e1df480040803ebd0067bc80201f7d8c001c04eeac00060d9158007808000ef0800557026299002c09fe08300001082c4044c7802a608038d702096c803cc04444010e0800b2900252881e043b0580010085eac50001c880064a0a9c004e080001fc8772080020aa62c0052445e480014084ff270000d0801c081bd3f000528802a080604006009e1b4002a0814779000c30800c0802ba3000dc88062,
  0x33729c0074080017502a5bc807003240c000c0801537001dac80180800c5b0047ac80aa0809acf00161884000802f4b0802f880c00800e750dc7e88056080368b01e85c8022625308003808000ef01f0b8805a5f369c007008012b5194f34801a0744200034082bf6d000078801408027530034308028080008908000b5433c81004818d050000607a6dc000e01e358004608027370075b48044080217d00f514801e0380680046080335f0004748026080004f0d2ee0802207ed4400300800d87001194808c0b41040036080244101f4a88006080bbcf00044c804008002cf08004430131350420080577d007cec82c0371624001803fd1c00b40802e9d01273481923d6d5000dc08000a70800223016ff900142016b0000c676be8002a0ae6d4004008ac9c000608005f3026bc88030080006b0304988042080082347ea04802c0800cb58865dc802e06060000140800fa101950880040802b1300c8d08060,
  0xe1658013c08001330fd7a08050080009502224080160805cdd00440482d2043ff0001e081656b0005cc8046249a98000654cdec00a4080403101262c8018153f5c00280a89dbd00000c82a0080c03b0008ac8246080b819002b08802a08059bd01c64480360800a7b1339c8801e0609e4000201cd18000c0800db701c030800c280000b16e3f88132080035b2c9804821608030bf01b518801047e0c80008087868001e0802ec100a5ec805a1ae558005a057064006a08006a1018d2080240d30680018185fb8001201f854003c19461c001a1fd6f8009606709400ac64a76c00720804c570005708036228ad4002c40d0d401e60805171000ee0813201cdec00240801cb70037dc80780800fa301f00480588403540060079df4000e0a34c83000008800a38217c00360818cc5000798802408097c300063080022d0eec0040,
  0x806989000264806e0815203003370803408d4803000048806008014e70035e8802c090350002e054d44005a01ed200002080a54300146c80a8080035f02191c80180800851002824801002b8cc0018080029536b3c480600800db701bd8c8054b24b8c00081073e400dc0f276c0030091fcb900003c80960800359006db0800895b1c00004a7b1e800260801a3507ed24803408011a10bd8f4808acb61f0012c7c891802e8069378035606a7b400660802dc50014f0800c080009579e248c00c080920300106080d0080008b12f00080060ed45c00cc080fb3f00053480200306440058080074b002574800608028df0de1e0801e08013f3036fcc800e1afa8800120819edf001694809008064c100640c80240800e2f0047a4806c4c85cc000402ad740098083653f0003ec801e081e4610012d0800630c2e4003408003a900a194808a03a098002a0801fa516b2c4803e,
  0x9ba24005a08005950436b0809206765400040800f0d1523dc80a2080058f068b80809c0800d79002238805a08b26a500003c807a0800ffd00e2a08010103980000c51a8d800140ff140003043b820018628172c0226080032b45e74880e60a7e6400160800bcb3444f08014092aab700002880180229d80012080cbd1000a04803c08056390044ec8010080580d00282c800c01a7fc00660802615002fe8806c08005c90a9ec0805420ac4800189f54a8000c0f2a30000c0b4dc8012208000e901ffac8030081972f00026c800a10000710df20080d208061ff0004ec8260041f840018080755f006ebc8016649d400090080322900eee08048c91e9000020254d400ee080004308001a30b3011008c10a15804683cc298006608041f30011e48046084d1eb0000f080184baec0008a0800f074acf3480069e1c60001a01e824006c03e17c0064,
  0x8014e70c9494801e041b88000a0818d69000264801e0989f4700001880320c1b607000004800c08006c5084ae4800c5f770c0046cacc0800080801b05004178803c080095f0171b0802a088419f00001c80120ba83800360772c4006008009ef00de94802808086a7000a14803608001c107ed50803c08002230290e880680807a0f007088803604596400300802443047c0c800a080009506d7b880301f2cd800141107a0009c89a2080030080008903be18808e5e044c001a080169712a958800c080007f08001f702e3a100107c5780002c080de830002d880120ae0ec03240800de70026e48210331a84001c04581c03860a0d30b000008804608117130001ec803c15495c001e08000f1061848807e080028108002e7006f0d001e08003370238e0803c04a748004208312c50000e480380d4b8400400ae0cc003008017d500095480080803cf70003d4800a2f9e50000e08006552e0e2c8058,
  0x564024001e08058150020e8803e08210df00017c803c1c5124001c1bede40002081e92f0015b880226d45140038078c4400be08021c7001518828a08079f300157c82b211b25002ec0b06e800ce3bf31400720accb800066c3dcc005e08004c70030308036159d8c0006080f2090001988066080103f0211ec800e029a50003a0800a57023e14801e080018d0800257014521000606b19c00180800a9f2d42e4801a080eb090046d0806a9b8f2c00080800a750275cc800608010f324bd808066024a5400120b0ed000220a2f46500000c8048562e2400061c13d0003c204018001808001cd00b148804e080071f3aa01c808a083e515000078817a080ee19003ec4800c14bbe40690082974002008051cb0139948010080271900060c805c080045508c4c480ac175ac4005605e990006008010930019d080060801537001004801c0806e03000d448014,
  0x801c1300546c808a08009fd16fa58804408cbdcb000020805e0806a69001f14801408007db00824c8052083672100019880500800af34ab1c8803a22f05c001e08003b900a3f8801a05157400220578d00032080077975ee04803403669c005014c3ec009a080094d00cc30801a01ea84003a080114700211880140481600046049eb400322738b0002441ed3800e219d18400f80407e402280820ba50002fc800a080002b080025910a85100420800167017cdc822a0801a110196e8833408b2f0000e080020904470480600806113001bf4807e080413f034a0880160a95cc005a0ae108003008032e9000ca8808a08a9ebf00005480181d75dc00260802581001018801c0802a4f000810801808001df0800269011701000207c55c0042080040702d0c8800a080023b080037301a70d00082117840006080222b04d1b88004080052f01b3c0802a5cad14006e020170002a18278c004c,
  0x10c544000607bc380010080004906019880121cd22c00140800185016d5c801c3577440026080e2c10012588034080002915270080b4080008b08c7a880300214980036080630d00036c80600838baf0000cc815e0802923000890802e0800a8b046e0c824c086dab3000084808a1b5c88035c01cb1001361a35ec00da056050005233e064001e1f923000140773a8002a07de64001e0800ad9025568801c080085f302460802a08411d7000054800608002cf014340803c275868002c54a5700006d48664008407dc6c003c080024b3f50d48136043878018808030a9070958800a080b0150033e4801423881c00fa080a47500a128801a2a4d8c000a087c83700009080180838c950000c080b408014a10057d88032102c4400840daf8c02bc0804a0f001cbc80ec91e9d401661f9bf0004a1e244c00820810f610044b8801e,
  0x2fb700007c080169f2478a8802431f74000148b4a9800122fe60403c0943c9c001608002f50404e88054083bae90000608026408c7c004208002390242f0817408086cf000208813e1c525c00640e1ad40036205e780050082a5750004a8801606a7dc00180801a11000ccc80601a943c009c089814006e0803121000988803c0800c770045b0805201c7c4003e084f823000130802808005271f7400801a8df02c001627e6a00030080001d080007f0d23c10012080366b0256ec801a0800fb300678882d60803f0d02051c81da583718035a094dec006a080001f08000a3092a0100060458340054092a3c00362f87a0002008973cf000020800a19ef54003c099875d00000c80180800ac159778c806008022a3010cbc80685c647c000403be14003008000c10fefc4812211cf38000c0379300058080028700aaa08026080d6c7001d848018,
  0x1a572800ba08001bb08001c1060e650012080f7e70009908006093fc0d00000c802602a068001608000d3080015d016fd50012095e08003006b5f8012003859800f0043908000608004631022048006080f4630000f080300804087030450802c0800f07008dc881384e4168001c0f543000d421fc980102085088b00025c801008002f50e48c480f208030cb000fa080661e859c02100358cc00a802f7bc000c93b8f4007c09da34005408025810010d480ba091d5bf000018803c083f973000480802405f5c8004a0810c3d001844803697b038005408257b90006d0801c1ca1d80062084318100022c81cc5ae6f4002a080024100868880120800ceb12711c80360800e57003558807808c868001208003ad452e8c8020085644f0000948006074c0800f402f910003205f9e4000a1ea278003076d56800540cd0b000740b45c800b4,
  0x8077a70005e480720e01880018083737900014880782548280084080394102a8e0815a2b974c003ec7b3b001183d404000380802e1f0016108370087f7630000908032080510701c7a481bc0800581007ad48066080241900300880280c4c380024086c4970000f0800e1d7b2c000a080064905e200803208912cd00001c80b801f29c001a08034d3001228824c085cbbd0000e0804c0801297001758800e080477d033ae4801c083daad00003c80360301980032080425500df9c804608607c100004880302258e800080800eed000fc8846225f844000a03a770002a080074b0041c4804203dc9800b408005e70f7ad0803008005d11ce750806808043e70016608010080050912ef4080140ef3c8002e080015b5be78c80060814c6f0004b080140802c9f003d1880400829fa10003188024080fd99004ec080b40826819000708800e080b309000664803a8035080080081ecaf0000c8800a08044230052bc8036,
  0x80020b179c8080100813d05002a60801a32f3840504c4240c0054026c84008208003710040f8803608d7c3300006c800602af000006080025f080044500c99d0014123f34007e0816b1d000190803a904e54001e35b0e0003605febc000609d8d80032027ee4002808096310009fc8104080062f0ae8b480782b8de4009c08027170966bc800408280fd00018c8018082b31b0000e4807e08026ad0019b08060080b92f0008d080440801835001fa8801208024bb00bd4c805e60e268001e0c4d3400240800cbb14fd84802c0801813002c1480d608053230158a080600803c6b0068a08132080fc73002274800c0800cb542720c82ee0800049080006b0316f900a284813c03a89a3fbc00b408000e501683c810214b21800020803f7d000adc802a136b100006043e1c0006518e180012083bc7b0001b4804e08001f361c448800c34e88000101000017080002f3c1e610006080152b2b19948014,
  0x80004308000530439b900e408001c1080037700cd61046285456c00700800527003a748110027fd4001c0801b3b000fcc800c0801b650114e480ea914958000c6e87a0002a080603701704c802a46e4f80006080041908ab4c805c08066b5022c6c80640801b7f007824800807a0e400220273180060c6d338008408aed6f000030802408015290010f8801a0832a950000f4801c095ebc00440800829032d34803a5ce260004208008db007644805408023d501a484800c0d85f4002c0800d7904a31480723c3fa0002208008bf0cd29c8024080019104107c800c08ee54002c081348d00197c809a029430005a080875b001c14803c08dcb40024085223500006c8050692b6c005403a664000a073da0000e0801639022b94802e0e2c6800fc08000290b4e1080367a7d8c01523928a000060804e1d0039ec80163496f800500821823000b68801e0808af100044c80c6,
  0x84e7e50000848018055af4003c126264002008005cb0036748082068e9800c8080f0a3000118803a09a1f1300000c80c00803c7101b8648072080132d17091082600801de1002330801608b3e9f00005480d8080035b00549c83b0959ac4004c17217c000e08095b1002fc0803002606000160984e8300002480080803f65005dc4806603dfd800365729b40022080003508006f1048319006630cb1c00560d1e70008e0801d5302ba9480120800edb00537080960659dc003c080010106f504804408037010007b480b40456ec00660500f0000c02c198003c0800c5b01d900804608057b500645c800608039cd02f088804a531f1c00fa080006d1223a080aa058a8c01d20fd3f8005c225bf0003013cb1000240800b51005278801c3c2250005608005a7007bc4800a08711850000308038027f20003a080c2e30002f480062609a00020080b60003c,
  0x7035c003e47d140005e0801f0100efac80f208003e5080042d00ffa1001e08020a105c29c80161e3a0800201b120800300806e0301a2d8803408002a508002bd00c0910006080227501ad24805c05647400243a19ec000c1909c4000a0800685007ff880543b7cf0006e4110c4005a0801ec5009ac0801e08024cb0010fc801808021fb06c8848016a332480068d44b38013c08020ef001860802619bf1408ca1c8380000c0802bfd0007a88046080029305535c800208022310009e8801c083d6930001e0801e0801d9500288c80860804451004288801c0801327001aa080120806cfd000ce480a27e4c98005a0d9e0c0032c79d600006080aa15001ec48004080d7a100036c801208000b508329880320801d2100440c80221418400074081fd87001298800c08057d302d740805a01b824005a0800a1308a298800601ebe4001008018c701328480800450dc001c64fcbc0018,
  0xc333800240801f3900abe080480800fef048f50804c05a82800188fbc980060157ed800060fb064001e0801307000cc080b4d239d8008a01989c007e08005d504ca28801808ec1e30000188030080685700061880260804bcb000d3c80280800a7b0d15bc80140803e0f0139f480420800293008d5080040802e370015d88032080ff85003e148078081143d000854800c08130ff002ecc807c08001195d0eac801e0800d854cae38802609483fd00001c80a024a2e402126ce368021c08005cb4cbb60816e08029a10244ac818c173224013008046270016a4800c1ba83c0030085a9bb000084801a01d020003c0acad80004296ca00048080635f001b3080120800a6f0eecd4805c08012fd001c0c80940c0c3c002a08000c70800137093eb901800575e8002c0801b6500d060800c080033704512880300800bb70044a8800c3b91100004021df8007235fc04036c35115c0288,
  0x80008b707f3480960801e2f007ae880ce1e50cc006a08008ef0bb3c8802008527c50000f88024050f90014a57ac04000608028df004f7080240809f61001658801617ba940002802ad800120463cc0012085f42f0000508018080011501f520804cce0fb800a801a9880104019df00124080123101303880443e7b2000e80805539031dd08248080023b7f67c0803c574c1800300809463003398808a08001c90800355040a2500a80b5e5c016205d1c00028080980900033081ac021e08001c083b8db000120805a080534b003b3480360a65c0004809477000360804a870388a4807e080166f135b5880a4080a0c9000d00806a08002c500884480060800dd3047220801808163f7001d70806c0800709418038800c0800095080010d704d01000606749400085dfb5400068727c8003014ec58009c0bf840048a08055b700b96481b80801c8d005a8c80ccc1e554001e,
  0x8005e7cb5b24802a0800a6f04f860800c0800679004ab8805403e52000420800bcf01302c80121b61980006083d0070005f4800e0800581075950803a0907deb00003c80cc0b94b40042ae18c0017625aadc002e08020e7003b8880540801f750106508090080413f0010b0800c02fb98008c0804f3f001900801e614cd40016080017bb1c8e88050022a0800460efbd4003c08032cb00194480f0503f1c009c06e70c00920802e1904d6a880240f2530009a0801df9001c44819e08013d900120081080804ac3007650807e04b2dc000208177890007d0804808003d16fb06080300800047080022d20da01002808213e30000f0806204cf6400067777a0006c8363180030b4dd6800040811ef30028208074020288002a0804be500a994814a0801367180eb0844e0801c090037ec800e08003df28dde8801601fb6c004e01e570000608008bf001b0c801475a90c0004,
  0x534b5800740800ae5009850802e0806bef00120c80360809113000468809e714b9c001ccaeb9400080905749000044804008007cf0075fc800c4f12140074080250100ee0c806c1b1ae4000a0802da100bd188060080353b01d058801e0807d750007a4800e08009ad157040803c080c8290006e88024080008308001a5067a81022c811fc8007aab23ec01143889dc016c118a94024208001cd008c5081740800af30082b880240800293010a80800a08654e5000054801a0819f270000e8804c080011506a86080720fa74c0008080041941c744809608001911163808168a93f90000c373b6800221d59440074080006b729f0480100802753007c74806607a28000120801e4900873c804802f94c003e0a5a90011209f0b5500000c80065a486000d808014a1000ff080840806929000b88808a03465c00121fd130008c3b11a8001807c198021008028310a5ed8800a,
  0x8015290553d880480fb46800360802047114b3c808408000b5080045d029145003608004c7b918488024026660003c161e5804fe02a9340010080056504172480123937680012080031381036c801808b7c40024714774000e025a50005e031914001885df4c00200f84d4007c08037a3022af48002080071327fe9880120b4cec002202d06000d48c8eb8006067f9a800cc790ca0000a0847741000054802608003b3012a00802e08001f3017f9480026b9c2000280803dcf04e57080120805c7700f81c800c080082700846c806c080038b20e14c802a04210800840a01a0002608000e308002f902e2d500480802a8301143480160a3848009e34d2cc00820bea5800a2080260b000684814a074340009e080494500706481c8166c0c035416768c003a154ea8006e0830ce50003bc802e0811cb3000a20803008001f300ffc08024,
  0x80a26b001e30800c035d1800cc0815aed00018080a408002871d5a7882d6080349d0037048010083b99900065480500800d2d0172b480d20802da902361880640800c8327a1a0803c080f503001ab8803603216c00120800185080049d019d290066092fb6300000c800e08005ab04af908294053c08008202d39c0002080fd1900064080760800c2f569f4c801e273d08000630a82400420800923149f8880307fc0c8005408000c50445808042080007f0423b4801a1f94c8006408000470800061174001001a0312f400360735200030080115905750084bc080dc390008088010080001d487b78800208303c1000184804624f348002408002a50976b080320878abb00002c8028080281f002d6c800204af38006c068900008e080051b0034bc81b001f8fc0156080022d042768804e04ebac002a1800007b0c98880560803a4b01b7c4808e368d60001e08124450005c48012080002f1f5540c00e0bc19e700000480c6,
  0x80c731008434806a0801f0d02802080c20802fb3000f7c803608a4c8d0000708064101718008a1048d4000e08012df06aca8809c080083f0107c080dc0825d1100007880d25d83c4011a08001b1556110817c0800d210030b88010080238f003888801403bc50004601effc003e08004bd0031d88166080082306696c82462d1d10012008031c70005d08032368a04000603542000100800ab52f4540808c08123bf000118800c0805815001c3080069b4784010806337c0010081ee4d000dec806e080258d000aa8805208000350c876c8084080891100e28c80ec08034690022dc8022080cf790012908170a2afd000ded5ffc400160832987000048808c0b5030009402b6f8018e080089b82666c814808085cd00062480b0081681d0012a4809a1083d8001a0803ebf000bfc801c08062dd002c6480982c400400ba08004630800647005079006c464080001601feb400083ffb84000a,
  0x80177b000978801e1cbf0c002406aeb40002222ee00010036b40006e08001df08001e7088bd50060080383305e06c808a0cfdd001fc01a0b8000e080071f0031548006080050312f1108004082b2d10004f880bc080023901f690802a08035bd00a4b4801c0800935667f14806c8114c4005a0801b2f1b0af8802608009a3024d6c804c089f53f00009c80264d6d88003c0800e1d00817080be38927400e4a740cc01a4080102506b364815c08450430000cc817441751c000e052ce8000428986000200800cc700c260803608046c700061c805e08023a7074268804a0f087400121d2540001c0825211000ee8801a084a5e10000f480180800b5700775480367825e8004608c1c6f000084817c088b05700001c828004b51c01ac246224000a0847c4500034880200800eef0a1788809c080086925a890800403a758006c085d4ed0000f0803627bd2400507eb30c0018,
  0x39da00064080006d041d48802c080092b003bc0805808001bb00bc10803025bcf0003c08030c702ff5880900803bad014ce880ba080149900182480309c3e94025a0801369009a10816209ad8c0030085687500005c801c100005928206c80680cc3c4004608db04d00001880420304bc000e6a5ea8003c3d55c0001008013ed0367e0803c01b91800aa0819f9d0003ac807c0fa0bc0056085d3fd000050801e08053fb000c94807c0800ad900192c802c08001330f43348042113660001c0538f80006064e840048080031d0fd14c80301bab54004a080534b00344880340e4db0004e080015d03399c802a080139303108080ae02979c00f05b9cd403a22a0c00029a08000291010048068104fe4002aa57b98003055af38002a0842e9500006480e8bead9c001a081556b0001308048446ce0002a03dfdc0016081ccd9000120803c,
  0x800bcf022040806008000290afc0080040513780098084fc8007608468050002048012080050b2a325880140cef90000403b328001a0800c7702948c800c2010bc0016029730006c08197b10000d8807a08023d5061e64813c1abbfc0048081870d0001148044080085dae2af4808208005d50854d080a41eae28015a0faf14001202e11001e008229f30009308074080094d3a12d880780a050bd00000880040800cb30637b0800204cc8400a008001eb0113dc802005188400c00800fd1052c1c806a081a5af000f788014080004f080016f22e2510018080eb3f0002c0806c03a0b8012408001a5080037100eee100bc08016690025b8813e81dbac01660800a310199208068a099d0000c08075970047f880d0cadfb80012cc8724007854c0cc00500d52140142687ba0002627d60c0106084279f000138807807ada800200a858ab000008807608005bf0a11b48026,
  0x8005170418688038c7ac18000c2d19d0003008002cf08003f500b091004073c5f00050080116f005750800a0804a8900384c80360398100014080060d09ffb8803421912000485abcd0005c695948007608010a30013148048139bcc029c080015d080025f03086d00fc08ec7c022c0800269018114810e08001f7021f48806e0800517a69064805a745bf8002208124cf0016d48012080a6510001808056494dd4019c3e5f440008082fd83000484802a08001070800377065f190034ced0f0000205839400720800463017bb880106c17e8007808384470000a880bc08000951f83e0802e02c634006670d4d8003c4fbb40003e0599540024035a74001e1000047c9254080cc28c298002e0800649002de4814ad5a0380320098908016c08002cf006ba0814608003f50050e48042080013d04f450802e08000a3172dac804408012fd1152ac802e15e7f00008,
  0x80010f080044f01f2a500280827c4002c0801c330022e480d808001eb12625c80cc5ff93c00c008075eb01b55c801e8c6ae80004080cd3f00567080180841e000080800d3f007670849c08003fd02cbc8803e3f1ae400460800cc70e2410811608004b117569c81a2080215f00c06081100d07000040080029519f380801e310134001808000710e324480140803c8500405480104ce084001e0800d030051f08090907830001e0862a91000024801e080019100b9b8801a05f4d400300271fc00460497b800081546b8001208004d500589c802ab076b000a8080038f00b500807cb6c0b80056166e8c0070080060d00981c81ca0807a1b0004b882262d995403029c7d9800a604cc2c000e089750002a90fac4000408019ab065a0c8006080057700331880e6a70b3401360803a6d018ab080320800b1500314c8058080016f02b6d48020ca85b40022,
  0xccdf800fe0800773004f3c801c080085304a1cc806608aa4eb00001881ac080197905c420808244a12c041c8be43c00281ea94400360802ff9001e18800ca55eb000140805345002eb8800c080a2f700daf0800a0255840066080110501233080240801e0b0027d8801408000ef0ad980803a0802d4d0a5dbc800e08043ed0091d080840802fdb0044c8803008a83af000088801e06d92400465a54c000b406634800260800257026ffc80b408037f100cfbc80300805921014eac8232080038b01e1e0832a087318f00003c802c11e6cc007808023b1017c8480462d5478004408006d33e5310801e19591c001e8317a8017a1d900c000a080020901f770801e179a6c003e080040f053438801203da5400720257900040080003b0800455085d7100380801327008000807805ea30001c0803749000498800c0801e2b197f40802c0ce8a8004c061ef0003208019b100acb48054,
  0x4557900066063ec4007a094ab0000a03dd640012080022d08007c300b8690030080010f36f588801208007e10129fc802c257324000c08223d90000ac803a530790000601f77c000c080070901a0048078080010101755c802ab06ce8002614dd04003c08005cb120d54802a03d61000101a75100092c96fd40018a174b40070080446f0008348044080222500793c838e2159e8010e986fdc026c08021d7008ecc805e1217880050090ff800280800dab0079f8804e08008ef0054248026080055d8910d080181b9a00001c2ac8580032080402500a3ac802208056b10010208024080dcf9002d7880440802065000d1080de0908bc00ae080058f00ace880cc1104a0001822ead00016080480100180c8026370588001c080022308002f90290410018074af00030041c100032024dac001e08007e10cb0f0804611003400c6,
  0x79fe000080d9cf001080800ce50136c080060800c5f008734806a080035b0b6220809c053c2800d40809199003100803008008e9029ae0800a0800c73406794802c080478303db04801cae61d400de08000c71ae4408198086756d0000908212046994000a0558d8008007f7d800640801ca5146a90800e32c00c0018083c49d0002ec80720825a9b000b60805a080051b0064ac8196080064d3b700080060802cdb00960c8014053d1c000a110a1800380539a8025608000df035b148090080474b0008dc801a0800b237822e88022080c917002604802a0802e070007b080380814ec7000140801e341264004e08021c70008f8807e0808bfd0001dc807205af6800520343140018225e7c001223d2700042ac4de400180815b4100033c819a183208008e08012cd03752480560842557000460807c4ebfe80086453c5c012c2293c404e408000650ae3e48096,
  0x800b0360f638803a080016f08001a30321550078b2b90c000e08cea550000588094080c95f0030608062080d6bd0006f4807c0a2c18700000c804238892000b40804fb701fe78800e08042530025cc802e08002331cb600817c080288100354880b408052970004608028080122300339080a2146a840074080082106b98c83d808011f500c4c4801c500d0c00181033a400740440d4001c08004d52ed364803c080055d0a095c800e04769800460800cb94d148c801e020250003249832c00840f952c00d205c78000942db6e8000608032750006b4803e0800df30df75080ae080578900106c800a0800097018c6080182250f00014298508039a905e5c00020811fcf0006108094080159b029dd880120800577002cf4809c0837c6d00006c80e4082f9a100050480da788b10019c05e788007a08188410009ac800a08485f50000908038080031d07b7a080220836145000144806e1d87000010,
  0x12072c00f26da1c8013e1e2e9c0304080229f00b61c8090080003b1b6c6c8006028758002c395270001c080002908001b725b5890014080026b02f2f08064080029312349880300808209000bb8800e135bbc001e2b7fb0005a0831ec70000bc807808009fd001d6c817a90d9d801960d056c00b6322d0000346f0948003c0809805002ca080020819ab10000d4800a4e052800c88bafa800041a66d0003208013df00484c8010080187109ec7c801e08016e507965080440272f800d00800647009a3880fc080321d004050834408003cb103d18800608020a101f09c801c6e7a2c00a2084a735000180802608017bf07ef6480240803c5300b494800cc1a08400be0804ce1034ff880080800ac10034b8802e06f8f4010a0800c830be7a880b808005f31cb4c880f80805e7500068880880801d890011e8802008052bb005078803c0800e350064f08076140094000c080213500209480f2,
  0x80189d047e7080661fbd94003a0800125080021d05d151000c0801a5101b1c880600804819009fd880085f0638002208010210030cc80320d7fe000d20801c8b001e7480de0801e07000e8080229ea27c003c08073c10014ac8108080614b0007148212371470008e73f8e4003c08166190008f4802614d49000fa0807aa5003a8c813802d2dc00180804045013cd48138080074b09252c802c0800be9003664800a0801247001740802c08464810002d880100809f77004758801a080085f003854803008028ed0012dc816c0803bd70599f480c008029ed002dcc815243ad68004e0800aa903c3ac80de090917500002082ce0800edb07bf84802601a78800c0032f7800040800049087bd080800259300012022934000a0801ce102b098802c01cd2000220802275001f1480ce08009e3a03000800a0803d9700450c80800800b23009cbc80c608192130003208028b378100012080ec2100054c8018080722f002eec8060,
  0x80755f0112608004090fe11000018803c0b08e000060802a8b02691c802c08ae39b00001c8028080041b18909c803c0820c7d000084801a08021f5064a00803c23dcc800160802fc3005e448030d93adc00300803b5f002fdc80660802239002df0800c08008dd41038880a208019490032c48024080034700c9cc800c0aa304002a08008c330aec08036080050b8df8ac800e30386800244dce90000c08002bd020008801c082e5cd00036080420803d6f011874803208023510130188088080013709067880a20fa9a4002a668430011c087029d00003880820800da3009e4c8108080003d4c1dfc80480801e4900077480c608016db09a90882f408002091a8d40807e08002e308f13c801407c76c0012050ea800700800a2109f5e8800e0800dc706d7b4800c08018c101f69480de0801a1100ec9880240802cdb006320803408000c508000e9031219004aa55d2c00581dc13c0032c010d00192440234012c0801609004f948012,
  0x75e10007e080048b046efc81b80800e6b73c05480ea0800f5b0013f080340801039537af880440800aab063d008010080314b0338a0803c0827c410009a880180802353006e58803c0c744000083dccf0001c080224f01e3788006080075506f4448060080023b15804c8018080477d002e8c80540ec9ac003e080247d015068808e08011c300242481200e8b0c0084085b58f0002dc801e08002410800377018a09024607b6fc00441ecbcc011a4d04d0002e01e38400260805f4700096880340800043079860803206a34c006c090d8eb00001c823201af4001bc0800ed5001758800e080fff10002a480060800b1500cfa080464fa82c001807f16400925faa400114ae13e8002a7391bc0028085b339000054808409df5c0032080046300972880280801a7b01ed6880560f292c00280800ef90326f48030080055702d51c81b27d2d4801140800551525f10840249057c00f6,
  0x83a25b0000408030462da000fc086c40f0001e880f608000ad03c04483fc092444006a13305000309ff090000601b9b4003808012730042c4803a0803a1500c4208008780cd0001c0802fcf004818803c82f0200014080a27d00a1f8801608021f100092480080c38017000004804c08028db0026048026080102b0215088088126a680090afef48004e2b302c008c083c67d0002bc8004080159b01c9a480da080864d001858809405b3b0010401d3080022094014d00000c808a08002e308003b9006391006c0aba68020a08152a100060c80024c01c00030481ea000305429000022080259300363c807e08065c500a140802a0801c3d0008c48014073d3c001c0800167080044900b695019a0fca5801b00801df900086880c60828723000154809008529a500002c801c02436c00500805e210003dc8052070110002601d9b400c6084156d0004d880a808002091022d8807c,
  0x8017d500f08c8018080adf3001f64801e0817f83000788802e5367cc016a06a5c800242ff81000360f079c002408009d9002f9c801e0800013112a00807c08003f105a6d8800849202800160801ca5000d44804e080015b08003fd038311001408140210000c88078080a18d00c5f884c201b874018c5064a40006087ac87000050803c0800d8b02d75882a622dcb4001608012bf010680803c080038b0552a8800e60684400280816405000144802406a914002a08015170219008020724dc000420803c01000d34804e0800119b96f2080460804ac30075b48006080acf1000be88006080125f0434f4806c0800551003954802a31eed0001e08000e50ff384801222c4d0005a08145d9000ef4800208003fb01bb98807004a958003c08017ff000ae080120805e390041dc8014080067f00878c803a1613a0003e0801051013bdc805a2b1470010e26618c01ae080dbcd000f78801202cfdc004a,
  0x7c7060004807027000460858cfd00006c80380800b89265a8480161bacc8005a08005c905031c8006080b7c10001c88156080041bc11a24803c2d486c0288051ccc048208031910148f08094023898005408000c709e220807405bce80070042bb8003887cdb8003408001010300c080260804b1f0005fc800a18762000509144400036021cc40066094df8005408016d90025a0806408077e1002e08800c0803b53048300801410000352898f8801c08004cd078ba08018085a709000030805c080101f1bbb58801e62bbf4001c3c37ec0080080006b0abe3c8018080b8bd000f4c80940a6ecc00f61cef000090440820043e354474027604fb480066080058f04c98c808003250c0018080017b01757c80108fcb5c006e0800ffd006280802408076b70002c880540800b3f004f70806608023270051f480040800a7b00771c801e0655800056,
  0x800be10349e0806c0800dc704fcf8818c2234100038080044f0539808048033e30001009314df00003080060800b1500629480e0080014b01f64c848a0800c91223e908012081a771000f0c801a22c67800366dc09c00706d13ac005408008510a69bc80140801b2f04a8cc80189840c4004c08060bb00e124802608054b300de68802802755800121eb1e40086d7634800065382ac0018081ca710001dc803008446ef0000ac806001b37c005e100003d0418b0826a022524002c085257d00002c80a80bb9e5700000480be08005db00b4188152b2a9e402fa08003fb00784080160800a9f00acec80ba08000bf1a90a0804403f1b8000407a970002a08125e70004d480265a319000520800035080003d31701d0026080097702b2808042024524006008014b1335f44807208051a3004b68807808b44eb0000388010024b88000e08016d300477480c40801c19000f84806008140170004ec8002,
  0x99f618000e08015910027ac804c080636d0037d4819a7a15f0040c01b3480078080811900067880da08058a301087c806420240400141b959c007e01f58800100800bdd3908e880905c3f88000c08073df013bf0800c080a4e100217880620802fcf0033f480480322fc001c0813e37000384804a0808843000c38804002d3d8008c08000c708000e34839a1000608963c0042041230008e0a8ce4000201c5d000b2080025f08003b301c5e5009e0804e67037cd081eab1da64003e2fda40017a574b94007008004a3be7dcc82181611d4014a351968002aa10dc400340805a67007e0c803208021970c29788010326c88001e080113900b7e4803808039eb0044ec80c6052cd0000a0803e4100276c80a2080109d006648804a066dc40144080091d011c5480160859d070000308006027984004808065a50002ac8048462f3c0024081d50d0004ec801e,
  0x2f338001c1607400014083a1570006f8803a08011ab0f14dc80660664c8004e0800a39012da480ea08002770145688078235f98026605542c0112052bd8007808022750c70c8800c080035f04ef0081042c4248000a0809c010010ec801a0806ebf01bc108084080006708004bd088a79008a02155c017407312400f008002090841e48046080302300054080020807bd3008504802805145c005a26ef38004e080db1d0021cc80140870d4003c01bb6c0084098894001c03f9cc004208af6af0000188036164d6c005c08009770119448268552e7c001e0803335009d08814a080049d27a68c801e080035502e15880a4b488f0002808023a700072080561b92fc001c587ed40024080158f10c134801408148ff00178c801c071d240132080f21d000db0802c08614d50000b880ba0806fbf00fa9c809a08001af2be7508116080683b003b9c80700350dc0006,
  0x801da5021db08012994b84003205af28001e0800185010b1c8016065820007e6eb7040092080058f0128c081b408003ad0ae1c8802c080009d03cb8080a6080006745f36c80b404f86c015208002bd431f08803408015912db04080d20803761003a5c80e60928100012b405a4000a35d408014a05f27400ce08002e300bd68815c08001cf0080b08046080701f0009cc801a080224b02d8508016080047f2c45ac802a483090002a0803085014ea48056080033b0077b0802a02686c00a0024eac0026080a52b000af0844408003fd009d48807608002c50420cc8012080c1c3004068809208021f101636c8028076b840042080457f0502808012875124003e305b6000220800d3f02a234822a08000ef05a9e8817e0809f7d00a8848066080207d001f80806e08653270000ec801e08014b7003608809624954400060880f230000d080340f8b38001441a32000462707a4000e,
  0x8007bb00a9a4801e209a78002a080963500348c80a8193f8c00b009011c00ca0800083041eb0808007cf3000720eaa54000c08053ff00608c8046c58518003008002392558b880aa427c7c01f0080e8e5000cfc805a080151f04db8081a00800dc94d9d4081f20838d4900032c81aa0804c210007288090334a48000a080363700324c80a20810c1f00015080545cdf480020044cc8001808006df004a9880c4080018508001c903def10068805be00028080349d0154b08042112b3c000c0801a0306969c801a073300020a0800f670d4d64804808192e5001c4c800a0800d81008178800c0805ad3001bf080c6095334009208009eb004b80807004b5a00048080074f078ed0805a09d4dc00c601aa9001b604bf6c01f4088b6400ae08efacb00002082a608108a70011e4807008268eb000684806e0800fe903d26880161b8bd4001481b84c002408355e700058c8016,
  0x1d571c00600814cf500045c80240e1bf400686fab5c002207f33800c21b91ac005208000ef0317708042080061f02547c801218ff18001a03ae3400580800305013c448060cdf0d400843c657c002008042550093ac809c062e2402200804a7d000aa4800808630b300006480760802ba3000a3880aa02407401ce01ae7801a408016cf04afb0801608300df00018c802a0805437000b708096542a84001808039dd005004800e0800761787448801c0800da304c2c0803008070e5012ea0800c2ca2b8000c080017b021630801a085512900004c802806f15c00180800cb5008d24802a081417d00010880062cb08c00200801d4b02fc8480ba3a41f80132080156b0052b4816e7c4548004636ff9c00d2081bd5100043881580802405000a48810c08002dd0e24d08098040c00004649b6240056565b08000c027ad0001c080149f032a78802a,
  0x80017b0fbe4c806a08002bd009d8080620801c13023ccc8046380af0004a0801091002f2c803a2169480012080181d04937480e00801459020284801c08013f92b1844802a05d5280026100234005e0807a9f00cbd0803208191c0018032bc40024088f1c0022085781b000030804208054610013d4805408006d300e154811a156d50024808069430144a0800a0822627000dbc80180314f40006081d8e7000090803008578cf0000308078048c000074023138010823d8c802be080387d0025fc81f286c078002e081cc7b000594803615d7a0000c081b9b900085880060800b15008dcc8008089b5c1000034804808083dd00295480d20ba0680072082089f0001dc80dc08018ad05f07c803cb3ac3c007e08007cf009a38804406412000700c3f00000e069f1c00042ed51400180806c5f017ea48008aae2f4003c0800f9505747c804002ae340018,
  0x3e218001808006f1161e18809001a488000a080a4570081fc80b60801e49001288802808008db003498806809e6a5b000008802e1de4dc005608008bd93f1c080e430f9e8002e11ed340158821714006007d32400cc19956405e05a03540008080565d01430c8018036b0c006a08000bf0800125077c41001e08c3ac003208066e301efa0805a08daadd0000648034080017b01adb4804401cd2c0046080380502f670802a080110b00861c8026b018500016cbc8ec000c04e6fc001214e8480098067c8800100815bed00016880505e73d80058081276d0002e8800c0800067066210800202f32c001608000430800269039001002611ca5c002e0800d8b041e6880b60c998c003c0b2dcc0066085b68005a02c32c01c80bbadbb00000483ea080f2ed0005f08022080008b08000ad211645007e080432500a5f080801d7f700028059a000056,
  0x80025f34d92480180822ffd000724805a29731000422c216c00360800a9907da20812a66d91402fa0a8af8008a0359ac000802fb8400360800dfd0069f8803008029a1000778800c0e67b000fa08058a9027384815e08000e3402260802808014b11b1fb0803208014bd01e6ec80183ccb14002e05e26000300807a1b006fc080420800869001c7480140808cab000cdc80520800a49001ef0804a08013f3016da480120a2c2800280cb178036e0f710c0526080390103f540805405f9b800200b5ec27000008801c5a5ca0004408000bf6f380880520815eb700098480021b9170001e03cddc003a08003010213c0801a0800a81c704ec800a08008290091088060080012500e148801408021c70010d08028d2bac000120801a6b1cec3c802409aa64000e080013708001cf0217b90030745888000c14f840003a025134002a097ae8000c5c4f600014,
  0x8011d703ce34800608064ab00037880d831a028000608000892dd50c801e08001b7010ef0804a08d65c005e100002b84d68080a20808f2d000ec4802c080ae9b00ba34809c0802b13018434865202be4800f6081f183000f84803c08003fd025fa48030080202d02ac54801e024b28000c08001150c8b50802412c7f8003c0802bf9000690802695a6a4001608032ed003b8880140802209003a70805a02498c00280800fad03c99c80020413f8003c080058f0049d0802a0b3f540012085f761000218803005fde800b245cd8c00c8080fdb70002fc801e0801105006758805a080314500073c80ea080380b00d18087180809d9700051080506c7db000103e39d00060080064702a7b0800c08026dd01c4e8802008000c1080011b04be49002e080011904ceb48018a2db3c001207ffc8005cdb053000580ff2a0000caf93380068100004905fa8880060807b5f000ac480221e14b8007a,
  0x61794011008cfe7500001484501474dc00ea08003050261e081da0804bbf03e5fc80120800425016058805e0a936d100000c80301a24ac00060800649325c2080065e66d400322762500004c3973800540309000030080025100726080320cddd4001c30a0bc000656f538015c02a840001e165f84000c20f214000608000a702b3e08012cf2d240048085cc3b0000b480080d360c003465adec003e2a5c780058084678900007880201c0a18054c080949f000790825208072ef00091c801608000a3017fa0802656f95c001c28f53c00960801b470753f0804e08000950980dc80600d21bc008c257c8400040815e510000e480c00821a3f000ce48018180a5c001e567d38002c08011a70818b080040939a8003089f148002c3be7b00046073b9c001208007c3009900800804a6f0008e,
  0x801f9d0bf3a0813a080724301613c807e27f6d00016080035909ecdc802035fbcc006a0d0dd0005a08002410266ac803e080041b411680801e08008051c0f8480720830c11000860800608072fd00100480221763700018080074f0046e08038082b50d0005b08022670bb4000c0809e87000744803220521000521c17fc0042b9869800240800737165fc0800e080313900254c80280804f0700f11480485bd4840012080018d0c68a0802a0801051314124806e080055d1ed9d0801c0802773022b18815008000c16eb7b8855e0801391069894811a08001af00c468805a0807ca300b0f4802a1eeb20005a194cac00028cb6280040080217d0022c8800eafa3140006080139d002740803408035a1000528800e0216a4006a080094d01777880140800043046640804e08043a500712c803c08006bb05023480360b7140013216b0dc00ae0800c9d013700800a08001850c4254801e080492b002610807e,
  0x8015d7017f34802c080132700812c815008000e9012e6c801808000b508000d3308bcd00580327840062080065513aba0803c080092300d6d88016083e551000084801e01f800009c50adc8000c0800071080013915b67100360800b9b00c9b48012080273708c52080ce0365cc007017cb2c00662ffa1800480801025052b78810a08011590faf3c83b808001af114bac804208cc40001408005955b7618800a080013908295c800e4d7958004208005ad61435c81ba0800a990b9370801483880800580801fe704d688802a0804c1b000924800c0f3c6c006c080004f080020b02e20d0078023c1c00e04bbe6c0144091f84002418940400180806d7b000634803407c7f40044084336d00007c80a002b9d4000e7616380046110064001e9a0350000208001070173fc80ba080d4e100840880460803413001eb480de75c1b00470080189b01459081780807c1b00fa80804208006fb012cb4804e,
  0x8989510000a880206ff3b8001c0801723000ba0803ebb7954003c080035501253c8006080152918fa60805e535adc001a0800eb70043d0801c08000c54af568803614630400080803577002ef4800a080307105f028802a080316706825c80a2045990000e081ce8b000574800408001250783cc805604dc80000c0800b23a13678808a05fb1c002a129d00000c478e28001c08013430435308032045934000c07480c002a0800c5f005920802401b1e8000a07f044005a08023270022b0804a118b740024080042d004934806c06fd340016080094f01b7b0802608003ad080078b0043350004081556b0008dc80b608006c50862d08060253eb0001e08001c10664cc80820813679000ff0813408017cb001da8823a08023ad00e5cc804608005bf028ba880ae10000535821ec803208c245900003880100665e8005403474001c433138800ba4cce1c000a05db10005a,
  0x800abd05b7508156aa4efc0078080d62d00080c8054083004f0008bc8022080a5fb0075d8800c0f0690006608021f1002cf480202a3a9c0030082f7050000ec803415c7bc000e0801cb7000d40802a04b6a4004e08005090300b080040805671002fb88044080095f7d6a40803a08534eb0001ec801808000ad14b9748438080d43b00456c801a17cf08004812a2c8000c08007510026f0800c069368009a0830aeb0001d480b6575a08000c08003a1022d0080c612898c00640800c6101c674806808020e307ba6480240800443167894802a61fac0001c0800035087f78c01e86fa24000e0aa8d0003a104874006008004e1022be48038646e4c007208c03a10000588010080040900952880e67a30e4005a01c2f8003008006ad012bf88064080e0d50004208012caa904007208022a3001de8850a08001b100ef94803208050290206e083285649f0003808007e11c05e08004,
  0x31578c00d2080308503808880421eccb400cc080e1cb000eac80380804f6700acdc80240800b1500a33480160b6088001a080b0690021a4802407b094001c440a540080425d74002a0e4c1000a208007b5003f8c803a671fe80042080150511dd4480cc18e49c032608007cf1575b08006027a8401a204116000323f8c4400e2080340f04b2e8802c4cbd60005208009eb3f9a8c805a75acf802b882bf180002085b67f00002c8016080026b020ad8801abfa3c4002a030920006a2fc0340006080fa0d000d8080621ea97c00060802a2f0071f080340800e173f22f8802c0802359015d9080360801edd0d489c803c087326100003480f0080962f005a7c80a008005fb01b354810e0529b002dc0704b80062080167500d7fc80100800ed51d6cf4800e07692800781449c80060767308003001cc48008408001cd2d4a008018,
  0x6acac000ca6ac2400460800c5b0025e0807a080db6b00010c803a0802f57000888801208ee90f00003c80360807685002bc880600801675115788801e0801b910389dc803c08015f700102c804e080792b000498807e0802ccf00063c810e08002a500eac0846a0aa2ac001008035e700c6fc800ccbf394003c24366c00482ba2d4001a08002ef0079188052031c14000208000c743949080ee098dcb700000c805c08005c93337b481e00806dcd00039480420ae99800520a6a4cf00000c805c0dd524003a08004cd0600a88008056798001c08004092db8e080200800355b046e0801c08016691b3408801a0b2b5c0012080025103f1f0800a0801c8d001dac804e080034705e1a080480787500056084a2f30001dc8204081365b00046c81b408000530e0de480620800e21027e5082dc0805ea500a89880940630f000488b3f8000180805b2b006c3080300804d650003308096b899a4001e08008410042488006,
  0x804d0f002c88802c01b9500010080052701df10801e0bdaec001208001fd8b10d0804a09bf240006084fa090003b0800a7bf33c00060800d01039bd080d8060900001804e4b000420aeb6400260801093542200801631f0ec000809d28f700001c807c089ef0b00008480920800f070fd0288034080002b08000898cfdc1006608030b90715a480962dfc78002a106b9c026601fb8806307108e800120805fc500489480480804f81029bcc80c4080050300e37c804a08022211027b8802e0426cc000208007130cee2880040801fd3003ff080ba019e24002c081e2bf000f7c8010a0c314005a082b7650000f0800c0807f15000a68808c8821400010082e0a3000060802a64d0340044c171340046718488000208000b3080016f33caad003c08791bf000064804e0800d87017c208052084ca710000b4804e08007510425a0801e081843f00053480cc3bae4c00240800035112fd48020,
  0x120fac005e047a60004ebcdc3c01e006c2f400fcba0d8c0050157604006008014cb003b7480e440a104001608003a106e11880020702640052a7e4d0018226d914000a080142f001068804a2df34c042a08014e70c70b08008040180000c080421f01a6f8802805692800d4081d55d00025080280802eb109396080ba0800dc70b3a0c806608000fb045f60805a08019c70044348002080835300090880ee911a54002a080052f153c78801e3cec1c001417b5dc000c0882040028163f5c00d20801e890023b8800e08010c1087bbc80340800cfb07245c815243fae0004250e30c001c080010f080041901178500300cff6c0008080044900a31c84629652d0037202a8bc00280810bf500036c800811e7d400361c93c0000a0800a3d002b8c800e1dd5b00004080036d049ed8805c02c6b000900803bcb0177d08034,
  0x178074001a197be8003a0dda3c0014080007131c33480180800be17dcf8c80640b66dc00800800f6b05c65c80540637240046087e47900009081140800e6b0899b88296727a8c000c2fe9cc031c08001f723a03c8044020c14021c65c144000a080207d01b588801a049abc007e024298003a0869e5f000144801e0803be1001db880480803581031e4880081002b8003608017cb0180a4807608013d906ac20800c0811641000198802408002c5080098f005d0100380800bfb04c0308004925de800360807a7d00f60c800208002390064d880e408114d3000a908184080002f08003e506baa9000c08034810005d083fe08007450537d480728d0a7000640800ec3037cc882e4080a3e10001c0800c100001324e9388030080668b000ad880420800a7f024c1c8006080024b08005b3009629000c445ae00016087114002c07b5e4002e080010f08001bb03e7c10006a86f24005409368a300000c8006080026b2de1008032,
  0x20808000e0800509080067f005aed004808000ad04de54807008000ef28980c8260080254f013114801808287ff000c6481b45d087c036010000170f834cc08002819c001e08ed380006a41344004c02f28c004a080028d0618108082186f24001e0801583011010800632790c00624698e0009408068630048a8809001a148006e048e0c002234e588000c3b24a000085da5500010080021d024030801a2d98440028055adc00020786080078081413d0000e8802a2e3a5c007e718b08009a080ced70060e4806c75918c05066c337003120806f9d00581c804001e1bc00180802d8900153c80380228dc0016962b20000c08001c9116fb8808006d718001c08005e705e170803c037128001a0807d1b001a9c800a4e6f90004e0802573005d248030080021db0b92c802a752a000002112c1c0028,
  0x8043bd0069a8806008005990137e880062cb5cc0068080095f85c63c80180581d4004e08007e12e0c70801808136db0005608004086a2fb0000a88050083e4e9000098804008cfb8008c3a42a0001c08171530007f8804eca914c0014080059322b2ec8006080016f0800269010c7900827650e4003c080016104b39c8036080179501c5f080600801a8901d730801a4378e4001208144c1000698806008c0f3b000038810e08064c9001bf4800608cc300076027474005c080a223000d348054088305f0000f48004080ddcf0002f480060800d87149550803686ea4c0042080ae4d00b520806e080ea4d0011cc81a80848abb0001748060230e8c00ba44e44004143bd618002c07a9c0000c0d5a4800760837aad00006c8048080276b056cac802a037a58012c0800ae504f080800c03b3e8001e080016f06d6bc803208009d901982880120801e4f00c2b4801e08023030cd8c8804e0800655004b8c8022,
  0x80047f436878803c0800347006c00801a0800a3100277c80900807d75003cbc800c08000fb080013305236500400f2fc4005408007ed00b13c8056080fc6d001ac0802e03546c002a01f2f0002a0507cc002c08172a90003c4800c585b24001605bce00056080033d006cf480360802b7b00c6f880160803bcb000f24802c0800d8d08c7dc80780832b6900016c800401b6e400563335e0017405fe88001c08007f75e3140809808002e3080044f00bbd102ec0593e8000685872c009679ae8003b408000bf0490688012084213d00003c8084677a54005603a4c0001e01cdec00421bcf800024106cd8001808287b3000068800408001b71b960080140803419009068802202af9c004e080010100ddb8809e19e58400e20800049a1f238802408023b1009510805c1340d800460801a1700de0c804e067c500012122f3407347a48fc001208007730021208034,
  0x84b08900021c802c0800515002eb4800408007c3005ff480480800679007fbc803039210c00322be358001601d6dc005008009fd0027748004201a8c000e0b15680004080be75005bb0804e080c1150005dc80900805ddd00075c80260b6be4b00000885640815bbd001f60822808feed5000010803603937c00460801c8d00c9488042080983b00e27480ce0477e8001e0814b33000244802208017e900f1c8802408002f51ee5b0806c1eca38000c51c8400008469a50001608013190f6324806c08005296ce15480480800e9b003b4c801295e158001a0812ff5000134804208000e502f4408012080c179001b7480040e7ef400060800ddb78c678807808212ab000798800c080008301d10080665e9e0c00123736b00018d9bf600036033a14007208003c70056108008080031d014c808028080634f00eb50806e1b22cc01fc08334090000fc8132080d9f70067c883740800cc701d8f081cc,
  0x80024127f7b080081a9f000016100008303930c803085d4b4001801bad4008a08128dd00057080aa28fe1c0012c90388001c580080009001bba00026080051b032b5480ac081bd2b000c24810204f998054801ebf8003a08002ab01377c804e080164501e288802c080496d0018408028113f10001208008332382b4802608000b308000df115c010004d3cff800e60801b9d027b9c80160817b87002a0081221fd4a40006086c86f0000508018080690100098080780231100046b2a84400ba0942f0001e086d94b00003c80320801c5503a430803008001fd1872d0802a505e4c00720801b41004c588064080078b0313508026080045501f30c818602102800f6083bb4300007484ce081451b000110800a080b165003b04803c08625c00360801af30de58880bc0813c0100014080660b5394006c0a6054001c53da14005ac89910001e0703d4000c,
  0x808995002d2480240800239013df48036b77f3800aa080060d00311c8036080019900a628805a08004690055c4804808214cf00013c811e0806f170018d880144cba30021c750a5800048ec89000aa0ab9ec01140801a69062d048028a8c6cc006808068ff01ccc4801c0800dff15c564809208080ab0002388022080b5690014f480240803401001074800608085d5010320804a19a1d4002808c19c00680802b6f00070c85100803ae100340481ec080191b009fec8138cc31dc006408000e911580c800608003e560b8b0802c2e70a8002e17e5540014023b6c003c080020908003b3021a7d000a029a480020080006d0230c8800a082c5d500030c803c03c8ac00e40881ac003829e9fc000401a304005a01a7a8003e57862c001c0f2664000e0816b830009f8801c080038b007080801201ec540072631f98000c08000c11862a0807224c09c0036,
  0x80050b470194800409fbc4900000c80922beb20000a080007112339c83aa153a4800c008011050ed41880a208066d1001a9c8012080004f1393908018039be000421b720400a0080048b29d90c819a0800617a63bc8817e05043c0008080038b00724c80040801091004ecc802c0560740006046630002806ea60000e5daed4002e063b5800061c049400306c8424000640bf30005a0800c89214df4802c068c6c00ae045fe8006408000b3047e8080ba081348d0009fc82280378fc000e08015370281208190080249b002e80803c0800469013cf8800e0800f4705c90c80100801253004be4802608023a7008680804c0801bf7041b0880ce080491f00f82c80b20801ecb0067f8804e0803941003f0c8096080a6030027608018557f10000808057d1006fa0806a28d22c007e0804e8502b0b0824213686400120802e19011cd88030028e2800a2080597500ed94801c,
  0x802e7f071a60800c04624800080819dc90007188034080065500abf08018114d2000480800fb5004bf08012080344501ae7480b008085cd0026ec833cb02fcc01740236d401da2a71680016080003519e9fc802a080d96d0003d8801a080110b03ce0c80041d4dec003e03bc80000a224e74001e080285b0012f080362f7dd400ec08008ad0020b4803aad8a88002608043930003ac80280800fbb006f54809608006236ae0f080680801e250108e0805808005ad010410801a08174190000c4805408051f5012bcc84600800815001fd4810a0800239051280800408096fb004fc88078b885b802c408010730ed300800e08018ad0a3c9c80125fcb40004e080142f002864803a3905700006159f54001e080551b005c8880b404fe000012080010104adb480600811989004c74800e05c500004208005ad0071e4802a080a72900048880400c0978001a080777100067c80180cb8a53000004809c,
  0x8011690095dc800e0932a03000010804008000e5080027702853100085795e00102029e340088080413f00036c808a1ee86803f2086e36f00007c800c08006d900ab64805e112140002a080025700792c8014c6979c00280800a39192774801e03c258008a6864cc0054082f92d00005482d80802c9f05c51c803a0d4208007a0806601002c9c8016080728f0006a88014080239504d0908006081df810006bc800a110190001e05327400500804eb5000d7c80f0080012503227c8028100004710dd0c802a0e97f000020a6c6c003008008699ded4c808a0801e8900126880100801aa700b26880060801b591a27dc804e2f1bd000c802e1c0038a0828b97000a048028080010f034a3480b0094e44000c01f09401680802e370043c483a0050ba40002c39fd000121adefc004608000653002a0802a080024b0090e480203bb91c002205f53800020859e9100008c8052,
  0x8561e400520807f3d000b40803606d02c003808001a5080081500a0dd009a0800b890063f0802c0802b9907b9c880247ffa50009a08000fb08003c70265a50092028d7800f0216fe80004149370000c050c58006608000c51850f4805c0818ca10001dc8006030278001c16df70006e0801319001684801026d00c00d20b49f0004a0800347072dac84920838083000068800c08041cb004880800c16c11800280de7c800786167b800c8220d78006417f6d00012080819d011ea4803608009431debc081aa080509f02592c8008082a3470000c48028080018d019c14802003afac00040800e4b28d0f480300800293132cb4805608000ad080065b01edb901000801607000d6880060731f4009e08007b50251b0802a08007cf0026d4805208006d3009c7880d20817d97000144818808068450140d4810e080023b006a48807cbfcb50002012b29000be0802b3100594c801405d4940040,
  0x80006508003a9046bf9008a3617440054080427302c7ac8040080064d2f8c5c80f60803199014850800608045af002db4802a08ec44700003080440454e801b6080206500128c8024081e2e300013480100827f9100012c801e0800f7f10b4688002080eadf00059c80160b7df8003c080083f001c50809c026fe80008080091d11b52880284d4a38001a082257700007c80120801a2f0016c08058080004f08000e5044d910018020a60000ea4b54400340801d3501980c80a203d2d801c20f8b5c00d24499d0034e08003a100857481b0144e34000e0809ce30007788018082703700030880340756c000548a42a8001a08009490ba61c8012080010d1bb6c0802208010e7003dbc80560e2330003c0418a8001e265d8400360803daf001750813608ddb51000024806c0802273012c3c802c08028df00176c8064080422f0018e4810a08001cd544e08801802c798006c24a9d0055608002cf01cf148050,
  0x1e8748000606123c00068ed9400012038fac000c0834121000054800e080160f0938f88022095f4a300000c801208000c508001f702f581004a0802fb3000c5c80362c9a80002e080195b001f1480363812280060080041b00493880720d952400361d9568004e77fa9c002009691400a205810801780849181000258800c080004f80bf8080c61ffcd4008c0800a93065c84801204c358020406b93000642f4eb800a80800b15091e7880ce52366c0070029ff4017c3d714c007c0808a19000aa48044080184d001084800608002f901b928803c080486b000c2080640841e7b000588801a1a63cc0010086b84500012c80c808001a3008aac8016233898001e081309100171c80243aad84002a080049d255d50802008076b5002f5080420800095c6f62c8132080d1d70001a88396807bbc004c08103c30002c480060860cdd0000488018080034708f7a88068,
  0x80ec4d0044dc8030080b9cb001644800c0ed98400782db064005076e064000c029dd4002214e458002a08009e30bafcc804e08048590006d88078066258007e098d0c00262c07a0000c6073d8000a08021c10bba4c807e0800269029838806205ea8c011e080046300361882e208046450036e480f2080b8c70007f083e2650454002a08008e1274188802608018c11310d4800c080958900aa8c80820803f41015bd08020c9eb300070080013d080068500eeb1002420c8080032080033d0894f48028034a1c001471875c000a08c33a9000078800e0800b6568f8fc805e08086390011a0800e0b5ccc00120800d8b2d83e0808408baa800280801ba70a44a88074746d2000360801327038d2c800c30fc94009ad767180066080031d4e44f480ae080a469007b0080440827afd00077883780388d802ee8f000c01f83b737c003611d130007c,
  0x80189d0036cc804208002a13bc1a880500273f8002a0863fb90000f48012080184300631080a8b2e5e000342cebd80522080883700051c81aa08004cf1847a0803c160f08000e080024102c2e480060634c000a2028a74002e080010f7d5ce080142c43c8004808009a91d02b8801c1b0e7000aa08005950c8b2480369f0c70004c1544580002093a6c00040800455009e9480800b2d8c0010080023901b75c80b6080001708000615cddc10052080017b009cfc80300800aed294fb4815208000a7080068502d3890082080033d1433c48002080128f005410801e08030fd0027ec800c6a399c01d2081b295000eb880c8179b18052208001a58c0e7c80100801d4107c73480420803e8104f86080120807bf100096c80207df02c000402cd9c00180800167a4a5dc801e080033702914880560802719098fb481560801471056db0804e0804633007d74802a08003d1afaf00806624ae4c001c0906b40048,
  0x808675000b308078091a8000180801529010510803aa754f4001808041cb00063c8006962ee0006c1a9298001e06a7040050080089b00430c800602f7e000046aeb5800f63c88140014080524b00056c8078080098909b42c827402546403a80800827012e34803e08270590000a0801238a6ac002e080141b0191a0800608002a50472d48104bdead4000c080098f41c7f4802a1ccca0003c06e4e800040816c49000f60804a5dd8dc00300899a40012058cb8000a08006490092948090084802500008481aa01bf0000140e8e380096080683900032c80064ba3a0005a1bc104001001bfe400b4080001f08001f70acd65019a082fff5000370803c1caae800300a9a78d000008806a080145900645c8014080592100061c8028080217301032c80420800d0300d908812608002cf005a6c802408005db25c77c800e080f9e90013e880180218c8002e,
  0x8760eb0000208036080fa0d0002148178122e5c001208002c50452a08060080014b00cf6080b60a1284057a080016f018180800c08005270222a880540802dc7000fc08038021fd000043c5fb8005c8383300108087ccf7000080809c080065b00f0c8803670a39c002e024180001408bc4d3000028807636d98c00663cf1e0004a041344000a0807edf01711880244dbe30003c08013ed0016f8801408099310003708046a60f2c00300826eaf00027c802408055f30006b48044ca541c0030080ea85001dec811a085a22d000040801610000ef1029b480ce08001759751a880900746c8008208406bb0002dc84a0080023b02ea248064080e4d3001a34804a02f888009c080017f00c2008004030108001e1d9bbc0050145fc4001e06c4600028080025951543080f20806fd70070f4805ec219f00042098aba10000248090080259301d58c80480800493d697dc8026,
  0x800119013668807204a0f4002408051e3003144804a09269ad0000388048080098f8445b8800a3197dc002a080045532304080442b991800ac08008290ce3a0802659108c00580539c4001a1ae31000f60668b4007808335b700008c803c0800d690245cc8028691fa4004808010af009954800807bd0400ae21b53000a60800823001eb48032080021dc7cea080a002e86000480afef0008a08000bf50841c809e048c4000f4099dc2f000018807e0823443000084809c0800d3f22263c805003469c008296918001fa0800e2f03c2e4820a04a07800ee08498bb0000b4808608153a7002a70802e0800067049b24806e08013573298588028214ff8006c2654100014080038b0555b88042080c9eb000764805a5aa6f00088080179b20814080143bf678006c080007f03ddc081060800871cb4774800808005db014ad480180801777000c4c8010daec44001a,
  0x4908c006e08005650038b08078099f80b00002080f60806db1001a2c804e080026500aee880d652158c00122cf9e800301d87280018096bdcd00001880020801387003ea48018083e9c000a080a4ed0009f0805c117038004e0ba4840126080094d0042b0803a0802d7101e0b480360803143005e50803090dd10003e0803f41001bc480b8b22f0c0266083c9890001a880120800119074dc4825c0801c450e2794804a080037100fbf8802853a8880056080316d012e5c80400800a9f0141e480420800923006ca880120800b5742d224800c0800d0315e8748078b701a40050069a4c00180802135000ea4800415351c003c080ca25006924810a080bb9700029881180731280194ae8000004232d35c00fa087aa1d000198803808008dd006d488024082e3030000508016080a4f300342c801a0bd7300004030198034a0806ddb000b6c8172028ad0001e080027705859c801e,
  0x3123c400220801951003768808a3ab60c01140800301aa2794802c0bd4e4008e10a6b800729ff57c004a03454000d2025b1c011a082591f00006880b808421cd0000a880060800eed005694822a080a11b00504880ba065714001c08006b96b04848002082231900014880a00805aa90004f8807208015f70075cc802a139c50007217ea04001a08000fb052c88815c352de0003608013f3001b3480ee0800f0d00e9e88002080050900eb9c801e080085f008d88800c080f11b0002008076080109d08426481501eaca400b4793e9c01d64152a000ac08019990323e880c02055d800060800a8500221480ba0243a800da08004cd259e5c805208609c7000030824239ed440010080055108005d10066fd00383a024c005ea35060005611f8f400180def140054080acd9001684803a080002b095808800e082ab8d00016c80b4080193300460c806a08006df2609d08252,
  0x8350e10003308030080193312aef0805a091e6870000248056080199700155081ea8adefc04ce080050b00e5e0818008874f90000608048a5fe700026088b8f100001c800c08001bb03b44c802407f3640022080161502586080060803299067c8c80020800047080044f0f9231006003e930001e0a6c9c002808000e304fbe480187b3aec00aa056800000c01ec680064080059500426080183162f0000cc1d928002c080033d1bb78080900819bdd0002608010080095f00e64080442db8b8026a508354006c046d3c01180800083080017b33de3d006e080246b003400836c3a6f28000408001b700ac208054080013901951880060b4e34004a0801273000e988028080016f02191880020c65ec00220811e87001ec0809208476d1000494815c08052b1002a7c801e08004b1048b68801c10293000188de4c000304c3da000300800a1f001e00800c09e760f0000188030080005308001250d19e9006e,
  0x8098410074f48096081544f0032a0833e08008bd0735648016040068001e080005303854480089d455400120b3558001e0803d330082948010080224b0a37c4806c0800c1101341c801e14f808002a6ca92c00961ed0080080a0a768000c97ab000090041a20003c9c1e58000a0809c7f0062dc801a0815493000ee0800a080082300933c800651db00000e386164005402c0d4005e08007370efe80800808006fd2b3bd0809608043ed000794801c3ffe7c00320804d410004a88150081d8a9000338850401b50001380e05100030080151f001f70800c081bd01000c0880365fe73c0028550a4c004a08012790018b880040800e5900864080a808098f90004b080320800fa70f6b44801604c5600024080950500088880a41f15f0002e04560c002a0801ab1000d20801e08006a30697bc80aa1204d0001601bec4001e985068000c,
  0x8158c3002bbc81b0694464001897869c00660801583012fc0806c0800185034c988018094985100001880140800233016790802a2d14bc003c04196c003c8544340120777c6400b40473d40094a3839c026409d57c500000c803008001bb0657fc80440808d9b0046f4800608001850649c080428a6ed400360ebb7000ba080074f00445c804608009a93b097080182fcfa0043e50cd3c00540800355d9131c8014080215f002a748024080020b037ba4801808267e50000c48004a9d28c002c02c8f4001212f9f8008215660c00263d5cb8007007a32800d208114710026ac81bc18ca5c00680807e4300b3cc8006033d90009c0822a8900020880340800043074d9080320813ea100059c8048057e5c003a08002dd86f6e8801ac0b0a40048080394d00f9ec805208002770edb4080de0dbd8c001408b2e3b00002c83fc080051701e31c804c,
  0x8000c508001b70421a500321fd6300012080028101958c800c080013700ee648042326a70004801dce000280c8550005a0ed51c0086bdedb0007613758c00300803b21031b3c800208039cd0004c0800607b434000a08000e3a148a080aa023174013c080258d031bcc80da06712000700522c001d44115e80056431b3c01960252c000560fc6ac012c0803e4102b17481ea04a628002a0208ec001a03382000240801fbb0327e8804e7cac2400280801c8b0086648042080009d24f288802c0705100028080003508001511e648100b602e7a400d60800ab5008f28808602a98c002e0cf90002a008024dd033cc080da572e6c00720d5da8007e08006c50a7ec4801e151c70007e1bff74002e0800373004a88800819be6800480800137068ee8800a08012df00486c8048080176300138c810408020c5000c348118,
  0x1b524001609ddd0000608018fd065d9c800c019e840032049aa80094080067f085d40801808000bf07c7108194640f580046db4f44001a35dc28006ab9d2640014080b7350046dc806607a720001c02c8080062080109d012b5c823a4e2dd00430080188504f0b080786c4da00054046518001a0919557000014809a080177b002430803012f6900026080590300f8fc803c081b2a50017fc8004080004f32a45c801a08044db003bb080b40803db50472488040b820a8002608004c103e8248006071330000c379a38001c08002f908004fd007021003c08007794834988074080025903b1408010319020006e117f4c001cb30bbc006e08045d900071080600801e8900491081ea080064d01c284800e08000c1060b00804c135e88000e0807dd50026bc805e08024d9000b70807a080092f2d820c806a080026501a38880de0801dd70020dc80d8080038f00606c8504,
  0xe3d18008c08000971c9570801669d11c00080803703000f4c8088082dcb5000054803608084950005b880660811d400e463092401223f4180002424b42802fe041d3c01940800a970015bc80229da7f0003c08000b5024df88012080567501ebf4805c080013301860481ea09773ef000018801a080085f09caac800a089bd3d000060807a0f625c001808049e500176c80120b84a8004e102994002a08002b343337880160a5c80500000c80a80958fd7000024804e08188a50004b08072080210d000a2c80560800e4b06fb8080360800d010039dc803a0800b6507de20808008016090420e0800c062c98050208004c101119c8026080046302e958801622557c002c09207c1000034801e0a1bea5000008805e6d7cc4001a08368150001788024080cc1900254080600800119010180827009b2b610000208058050070001e2b473c002a080016f22d46080441171a80010082e0cd0002b8800e,
  0x803b9b00320c8060363ecc003608006f107ff70801c256158015c03c960003e0a349c008875831c015e0800b1511eb98820e08003cb51387c8330084d4f700003c81ec0802275000e348014080a7b100979c8042080164f000d5880060bdaf0500000480240b3e340004d9286400187131b4000e412cf00034080263f0ace7880260811261002984800c0b24cc005e02cd480036053d84000605a450003604f02c0074080028300736c800c0853ba500015480a2080587b028880800c0800ed503bab887fe08022870007e4801e081034900023080a80800d2d009ca0802206975c002408001c9352af480189f254400120aaa00000208f874900002c801c08003ad218e148050080008914689c800405c28c002609b6a450000108064207b580006080016f015c3c800e089a027000020805808008f5d856d08018019b0000360805e3900048c800e17ef280028,
  0xfb1e4002c0800d4f09631c80106c79ec0050080137b008944801208002ef004f008072080a6df000ddc802e34fa4001d608c40f300004c814e0856f800080801ad500386880763016bc012e0800abd35f66080be08006ad01802480321bc740001208074b100ae34802e087554b0000c0806c13bf480038080229d00fc28806431eab0002a08030c70005dc80860802975001930800608023530012ac80163e7c78005c0881c5b000020801246f9dc00821bc528003c05a84000140307d803ae572da4002208de5800b6080c595001dec80c00e273c0016081d077000f60801e591774019a080298f0032b08120b9daf000100238b0000c080033508005e700b749002a0804bd900876c801e13d8f8000204f744006c519ae4001008967330000e4802a08024670104288012194b5c00540958d400f00806845004b84806c080040fb31744802c,
  0x80044f0178f080c477cf88002608003f5003f7480b20800989031308805408017a50049b081f4259408034e064f3c013e080042d047110828e054764003a06ae00002c0808f15003de8800a01c02c00721778d0000caa9f88001208039cd016b3c801808002a10708e4801e0801c330027a8802008ba2150000888054080e23d000a60802a36347c00520800dcd0033d8800c085072f000090800837c600002e14c1cc00421498200060563e20003608007b5016824804e1a2b78008c029fc0001c08002e71eef88801408004d50460a08018084e10d00013080220a0b0c022a30af18008e1c64f4015c0800c2501547485000d41bc000c229f4c00420802e850004d88030080277f0005d880400807fed00022880060239ac001808014a1005e2c8002088ef8002e54ab3c004e0370b0001a2bce040006080283f0005f0800a,
  0x80130d3609b0805e0801ecb01ef9c801a02ccc0002408001df247048803a0803983008acc801456dbfc004008019b10017f4801e498ba0002608008f50024f480a0039684007a0801a210477a0807608b41d300003c800e0825e010007788004080095f033f3080504784b0010e34965400486bb8a4000c080010f0c5984801c080c27b000ce4808c40bf14001615039000245363e8001a0754940042080a7150005508040062af00012080055d336e4c80600809ac7000174802401ad6c02180804bbf00b504810c08bdc400b608d757f000050809a02ecec01520800d3f799c28826208005cf68a504801e0800cf7729c488012080049d00459c8072aca5b00032082bab90005cc810008027c10006cc8026081800d0001c08028080074f063f90801e0800089080011501d8d50050080044301d44c80060318e8004208000bf01b184800c0b9811700000480120a8818005208035170070ec801a,
  0x80160f01df40800e080123105e5048048080067f575bcc80a808a8bcf00001c800a080006b0800089028351000808016eb01d06080160802a65000abc80d80848a8d0001bc801a036250007e62dd24003a080023308a720802c0800935001e98801c08351410002d0803c08000f10800371016e1900200f8918011a19df440018080094f00ac54835408079af00850c83360312200016080135d19296c800e080009d7d8ee8802a0800ac10162ec800a0801c8b0548d08068080457f0267e0800408000e308002ef036f79007a333d94000a5f235000786bf3a0005a0254f4003608004c71ad0c080420803edb03cec4802001a3540016080164f0912f0801808028d900f420808c0803611002338807c99cab0017c06c1a80118080730d000498802a026bd400ba080002b08001c983e6e1003ed9c1740016080ba550012188008087934b0000b880f6082211b00022c800a080081503016881040800a63004720801e082487700007484480ef49c0032,
  0x91e80000ca847380016080058142c51c807e080780700024080244e77280012080088332775c806c0800aab007134806205bb980054086fb27000070810c0845665000168819408000e50aafb083a206750400ccdab874000a01a820003c08019b50098e8800c0800e57231f9080720802af10bfeec8026090ede1000020802e7b8afc0020080023b00f62c80160ac518000c0a83c0007206ae24000c0808eab00272480542d2604009e0805123032ce0804235b774000a06847800240d9e0000300272a00012b4459c00720800265005e0880380893ca3000028804e080598902942c801601b1200018080f87b000450802479c9080030080cce50012d8804a080d991003c44800c063044014a082c0f9000a1883a608026c30854dc80de08000173d02c081ce080074f538f7480140821db70000a4809608005b30800841003051001008009e322e5d0805ad45734001e,
  0x48ce0800300800ae5250c88801602469c008009accc001c05781c00c0025f44004e01b2e800240831747000660803c080017f00d7b88096c350f400380800aed002d1480160802db50053a080300800db7041dc0803029e4a000380800af31af6b0808a121fac00e41c604c03fc35fa5c00be08001f71aaae0804a0815d490001ac802808080f50002f48036242b5000d819e120001e0800815002bec804e0802335045c488060020c28003822cca8002e08009d91981ec800e08000ef0219a08028040b9000140816abd002188809001aed8001608000b3080015b437ed50086db5b10001c0867a7d0001c880660803aa500258c80120801b4704f398807e08000c503f06c801abab2a800105cbcc80018272bc8005008040610003f8801c0802ec30055b0809c01d9280018080011908002330133390056080589701210480060689500010080e1010022b08008,
  0xa8a40005808002f50800827005731007a3f06d400123f275800580800b7b07f18880180804679002f88800c01e300001208073c101a274801a0abd2800cc09f4d00066080064102c6d4804608383450001f8808c090520003670b72401e40800eef001044840808002ab61f07480960800fef00e130803608040df000e94803e08007550041c88052083ffd7000054803c08005270926dc806e0800185080023b029931006a080038b0072fc80022c59e8002a08001df14456c8012080074b019f00801809fd90006001ed70006423ec6800d408002950183a0818695e384004607a08800086975f8001802eeb8001e0807ce500034c8010080320900335480860813af30009a080f0c9ed80021ca7228800040285c0000e0807a65000bb480ee0802cb700313880b4080134f00492081020801c2700320480c2132b98010e084742500011c803c15b2fc0012080009d0901a0800c,
  0x1d9a800a008001b7051618804408004cd01144080220811d3b0000cc801a08032e9003c28802a0215a4004205aa9001c2073f0403c008001bb0b3414817408001850178cc8058080dcb5000624807e080953500022880262da3c40012120638003a080dd3500072c80fcb371440012118638003c034020000c8693b8003604524c00300800e0902892c801e0987c0003808006bb02fe30801052cd7000060cd08c00443703f4002e080ca09006e4080681c2bb0000a05168400240803c5b012c6c803808015f70054ec803a080836f01389080021f48fc0046463020002a080044500cfb48026080001735b60080540808fd5000db88268038b08023a08f10f700003c829c15875c002a080f7630001b8803c13d71000700800eb70828f08008080041b0294a080042c5fc800180b7ca8003e08001c1023474803c05ad34011a,
  0x80238f000738803c08010850635408006080005308004ff09a345000e080625f003d4880580800f5900ac988080102098003a02e38c00720873021000030808c08008dd02781880debb16440274080064708006d300480d01863d8018001a5d7db4001624b6e800441f816000340e9fe8004808001e701b7f880ec01a0f0003408012b90019c88162080247901d58c8056081656b00165881bc053a4000301ecfa00060080b0870084a08004080090512f918804e080005906dd1c801e0819b790003c08012b93fdc009241d5c8009c12d54000f0080031d4601e0800408a22390000d8832a374db400e60805363006d58811808002f9015168821004b7380014548cc000120806661000eec800c08000b308001cd054915000c8434cc002208003f1010668800c0807655000ff0800c08016eb04435880421af2a4005c05198c0070b8380c001a0803fe9002308802ac588d40066,
  0x78c1c0004195714001a138ff8015c080005908002650aca61022c080327b0019f88012270bac003e06390800040826b7f0001208006080915100054c805408019310009b480420d0698001a084ba5d0001cc80160800923b2e7f88024080712100ffc0806028620000788417100030080b2b7008e5080120800fa30b3f4c802acdb8b800260800c89092d748046080007f0781e080bc029b78008856479800921539d400520802b3d0bbd7080507e22d00060027a300078082bc7900044080843c3818005408020e30028908004086cc0d0000a8805408018670b9e2081e808004e1085bb081740a682bf00000883de080bc990005848052080042501b9a8800608001e7d5a5fc8008080018d0accac8022bfdb58002a0800821030384801417fc74010c3ed6fc00123f79b000080801e07002ea080160800595002a6c8026080041b0569988124776820003c1a73180018,
  0xe78e00196080073709ce04803847f194009a5dc7b0002c16d7c800600841f950001e88010080017b0648488012080746b01568480b6115dc80186080011901093c8244080795d004fec80f20882b000e454be88006c08133790010d08004cc29b8003e08004fd00da44804214dae801cc10ca700012084921300008480501486b4002e193ef000560f8f0c001c2a3fcc00f2080103f002968803408012df001440805a02d4a400329cca78002e0e2e5401500489b401fa081b6af0001b882500800257042eb8801e080321d0020ac80240730bc0020081806b000154800cb96c6c0010889914003868a4cc001c080285100822c80200801aab02be0480060803a5b002a58801208e090f00002c800a08002d7011c70801a5a2a04043e080006d372940800aabc264002660ce600004080114723e428803c336d200026,
  0x826e370001ec8354909624000e080434f0086f880121f8cbc002a08007ed01a0b0802408012730098f880120812d5100340480160802e330012488002036d34002a407b4000400807967002ac0803c01de08004208005150117b480140912ec0022085637b0000d88068080246b003c38803a0803ee7002814807808014a1001af4803c080040920b6ec80683c73540040083fdc0066059d30013e24603c00020800737240130803a2f0fc4003608001070d8750822e08849d30000b480fe080187d002df8801e0242ec016c08f88c03e40806b5f00441c8024080195b06f8c48008019c64000c18a2f400360814c1d0000e0803602dfa40006091c28000608ca09100001480120586a80010080011b0ad718801e08013d526034c801e624a20000e08009a3009f7c80247a1a6400c608007f700f6d080c008084130070908004080955d00565880908683f80074,
  0x1b485400e0049ec400161c40d0000c44a55800621ee524001e0801181044db8803c08005a700ed80803408008f510be28806c0807ced0029408012080050b00a67480d898be3c0038080467902227c807801b2ec0054032684005e06e178004801a1a8000e0930bd1000034800a0800b890198d8801208000c1018a5c803208001a3037f60808e0800a2109825c80fe08002c5d8ac1880780800e9b003e688034080a1c3000a5081221834540564080b269002774803435c8a40014075bcc0064407124008a080063d506298805a080037702e11c80440800dd534863480427977b80004c0c87000b6080028725051c800a081c62d0002d0802c080010d02a1188004080ff7f0046b08050d2e230000a08006d307ecb4805406bfc40002081daa300013080100800ae7004830803e0817d4900061480b20800599007710808a081924700135c800c08013ff009ccc834a0800151023cb080e2,
  0x24ff0001208000d32cd8dc80a41df9a4007c0800b3f04ae74802c09394c001208002a508003130230f101744a0d9802043e1c2000d6080089f004fbc801e0806ebd0002b88122080024108002830266e5001c20000052d3444c0082c0ad4004c063a44002c0801d9f000c5c800c312b4400040800dc77299cc800e08022db096980802e085794004211166000da080183b0bb63c81ae080048b006f3080182e28a000660806b89004134806008019a900d9bc802c0800f2902c564801208088fd000a58810c0800ce36c0fc0811a08074b900cb1c81e67ec540005a03318c02fc47ba540012080f11500181080120806e750004f4801e0a87900042080489701e50c803a4a6fe80030080003ddb1ed8806c1894e0003809b7181000010827c0810ba9001b088040080da0b001788803608039af00093c80020e6398000406e5800096083008300006c80140826ab900100c80f608000970bc0c08022,
  0x80041905a8c480120801c4f003a6881225c8c64002405a9dc00c408016ed050094823a080c27d000150801208018a71cf644800608024df00060080149150b8000c08006c5027ec080122d46ac007e0800db700152080f008000610264408006406b2c0054080914f00154c807c08004eb01e87c839c243a1400e4080001d080048b1031dd000c04d07c0014749f840064022be40006080021d033f0080320800139093f04807837da4400063d5a60003c02c848013e080c82700045482580801e4d000afc800a085daa30001f8800208080ad00052c807e4b02a80054080008b052ac0803a96d97400323762f8002e080bfad003a44804808000b533965480e007f25c0240086305f00026c803408002c51e13d4806008078950002f480aa85b5c0006a080b72900348c80060800a4900186080500a67c0001c2a1de8002a08000e90e694c804406b4ac041213c338000c,
  0x800a99003a9080041bd7280020a3a818008a024b24003c08003b300e8248004080826100033c803c080115907125c80c8080086900dd4480480542d4019808007b509fee480062fc4e000fc100000d904598807008121af00019880c6080018d7660ec800e0800233008620801008005170a0c808012677b7400186771fc0006080014b08001eb00c72100381842b0001c08052a5017a1880600800e35504348808469e3d00096081db2100164481080df65c03740800595007c54809016703c00a25fe4a80028083868000e0854fc00180800da301a3a4805a528058000a085abb7000054800602ae58004202b46400440801edd001ef4803004315c0076080954b00072080d4080010f012cc880181749e801f00804973000ca880480d3a88035c0a256000100800be9001bc08006081d9dd00018c808a080009508001af03252100020d9e4c00600802b6d00454c8040,
  0x8017c90a377c80260800ac1002a808004871278001405d49000063e9edc004609a7b80012080625f0037ec808c145c640016369ed000180804729007860800808001c9816fd08006377f8c00ae063818011a08006110065d4809a0800359015fc080d81d5e30011472139800200807be90007888204081cfdf0002e0817803de3001a00801f85001f90801205ef640246047cc00034376098001202709c001208003fb00c630800c15ad88005c0801433001c40800c0808ab5002818802208009e3011acc80381735e40144b2c664004608016130635a08270080075701aa00802008017f30a4bc080240800edb001c48800a1a96f4001852002c004210000fb03f750804e08508490000548048c07704000c08010bb04146c80620c90b8001edb8abc009608000c71825408028084f9d50000f081fe21000c036e0807e710003688024,
  0x800dc7003f7481600800647079a0480660805539000d808008080555102deb080ca0800955004d4c800208100ab00434880782891d801ea086f46d0000cc801e0800dff5c67d8802c0d4c8000182cde50009c08000ef017a38801008b16a9000018802c040ee0001601acac003607b678007e8858c4000e395950007218943400520c95b8024208000b303101c80961c4528009008006410520b8800c98498000400804b0d00ed00804a0d01840016080022d08002e700c3c1002409cb58003c08010910061808008ca29100034080686b0008e880660802669000edc8038080011b080074f00d89501c8089ef150000bc810c1e82ec001403c164003a08000e9036c188096080137b00830484f40453c4005208000492de1f080800800371013a5080340801ca50016f8806608b4a07000024800208115800d0270f180044020e900016ba98dc002608004c708006230055790016,
  0x8018370021f080140823b1b0008a88078080179f0053a8800c087f0310000a080229f576c004a36fc080066507ae400180801e25009adc80060804681032c8080c610aefc00049b3e14002608000b3080013d02c06100362bf99c0030184514006c08018eb09275c8046080022300fff082d808000838bc9c0800633001c0024c76a3c00461bbca000120808d29005c048018251844001e0802e790029d0803240f334000a080059503bb68806e06b9d403e408029110023cc813c08003471f49dc801a2a8488001673ce0c00320876337000038804c080ea6d00066080660259a4003e11e11800e232ffac000cc3882c00c008185e900123c80080264bc0034080ad5d00222c800808011f50178f48040b0783400680800b5d02c624802a0805c390172f0805a080a74d00646480ac080254f0070d482f0080af4f007244805e313f680032047f3c003c,
  0x351664001c08016d9003a14803e0802329012a70801608003d700e2148012080019103534080ae080020913977c8026080163d004658829a0828757000134829403f8fc0052dc1ce8003608002ab33266480120800ce30753d880209bf0f8000a0803c4304f44c809c080004f13bfb4800808001eb01012c80de0cab7000040807f13002bf8807e0e91240002080017f00b908800c080052701efb0801008128d70000f0801803894000da08039fb001c6480a60f9540009c0802b4f007248804e0f410400980800b1508ac94805a0ab8ea100000880b408004c71f98e08010580980001e0867c7b00021c80660814e9d0025c8803008002870061f880c0080031301405883720802a1d00327c83140816723000df480120a17e8003408074dd008100803805ad30000a080e2c1000174801e080015b010bc0802a0807183000834804a0801fe1003c38801c7a9ee00006082101d0000848020081b39500008c80580800f0b00a38c814a,
  0x8004fd0068c480080803d6f005aa4802a0809787000910802808000bf8f91c08032080348102a38c802a1a180804900858423000168830c0800bdd01c6b0800c080034700e4a8805c08000e9080015b0d4501001e08058f90007c480d208000c7080037304d7e100b2c3c56400dab659180094082c509000060802c02e1680010062a18000e0804cf300227c8042080013d0299f880100808af5010488801208001fd00c36c800206ef80003c0d2d18001c029d9000f008001390143d0807408044bd00038880a20802a8b05970480960801fff003b388220080aa47006fd880780800a9f001cc88062620654026a092f9000a0621e7001f215b034004802ed4c00f00800fa71330bc801e080002508008bd075301000c0b410800060805eaf005fac8032080015b080035f014a69000667e944001c080050b00345c808cd44a9c007e151f600018080a699001eb080fc0801ebb1347088058083604d000468803e0808dad0024ac8204,
  0x2d648001862091540006b6aca8004a08085e1000acc80340801e170016d4815c0809ea100018c82c4329ed4024208262c100059880280939d801a00381c800064da45400524df3e800380802e97002798808408006d99af6f0804001d9d0000eacdad4002e9d3608000e091140900002c804808005292eba1c800490021c000e080f93b0001a880820801a89000ad4804a384a300028080013702b4408002080094d004ef48010080092f001c5c8110ab931c019c31af7c01da0806539011910819e2579c4004e0390a800aa06b594024c08067e5000dc4800c5754a4002a02ff20000c49703800c4061440006e1dc39c00b8303eac0078080d99f000174801881b36400240802fe7001a9480260c76c0000a5bc83c001a080289f023f48804c86ffa00032083f4810003f4808a1d72f8003a,
  0xd759c00880ce64c00ba1b0e40012e030004001e0e871800b2130e0c01a602d3f8016628000035d8b6c812608ad1c100006080c26be67c00ba0800a61001618807c1a7b7000560d1fe401180846ad100005480682af67c000cd53374002808079ff000dd4804a080015108003f503d649005e0800301004ecc8002080701f00872880460800c07087c6c800c080080f0026dc806210126000c008004a3018ca08058080179f009e70801e0801c33001cd4808408009591ecc54810e0353d0009c4a2e480098080016f08001991924b901ce3cd1a404cc0800c0b087ce480620808fab000250801897f480000c08182830004b8808808003fd0b0fb8800c0809e0b0060c0800c08003fb0579d88038c613a8003c0800161119a40801c080a3f1002fe880020481ac001810e0f4001c644fdc000208013c3107788804c08000ad05a000802a39e5d4003e08021a100a5108058,
  0x80206305411c8024047cec03f008010875696d4800a08003c73f55f880060821d79000204800645b3a0000e7fd02c001008004e18195c480620804d51028f60801e53ddcc00dc080452b005fc480440827c55000104803c03247400ac080e00300399c80f6226f9802009e14480016024bac00480801345292c4480260c8060002a0800223011b04800483df84001a080699700d6d0817208005510954e48078086c04f00005481bc08001a3a2acd48218219df4003c1003840006080002f080031d078191000a0323ac009e2210c0001e08004c100504480f48ea87400080751340066080025703a7c0802a0813f25000554803c07280c0030113f54004e080006d04ac68808a0803c6b01ee5c81ae0fe6b8000c0800d0100c21080020884e170000c48058038a54000c0808f53003e7c8012082cd9d000780803c080002905bd88801e08007cd00c1d4800e08001b100c6b08036,
  0x19094001380811a4d0001d08280080357b0009f08024bd26580014080004f0800191042d61007008002cf011880804874fb5000905b5c90001a08001f704147c80400800fa3101d6c80320801ddb00e708800c0803c890013608046082272d000924803288c430003008e49d1000010802a0800a39380e64803a085abb1000288808c9d547000107f0770005a2302d4003c0800e5d45b52c805608078070003e8803a082407300069c829609c6f800b85d68b8018232eaec00760979380074039050000408000ad101c58803e190d84002a0224a8002808002a1015198809e08006230290cc80820871c6b0000788084af75e00030021840000856d71000103f2250001208db4c000c08001c1154b248014080649f007dcc803c0801bd9004bd48042032690016c01c128003208000f10800175133bbd006408006df0a1934807e01e8700246740de40038,
  0x80041901284080300824791000360803e08197c9000514801608001250244688006093429d000024807e08015cd047d3080540802abb001d588006169c44003208000b59d0bf880284ca0e8009c080160f001d108030087c2cb00003080422c0a54001a24ff6800521c743c0026080013339dd488072080031d39a30480b20821c5300084080f01b222000c810000170e11d085980430e0004a25c8ec00540818ba700172c806408001fd0a3e2480ba09bcb8007808b6e9900001880200962f8003a0808477003a2c802009838c000c099754000c08098c002e08001e70e39b880501555b800122ae684004208010030014b080280800071341ee08006080013d00d0d4802053b8640012080088302cfb08052190fec00aa0804d1b00383880a00800c0b5153e8808a089e28100003c800e080c179000178801e333bfc0094080075704869c807412f1dc012c23a2d40072,
  0x805897014290801008001fd00c5d0809808009e30092808042080094f01348c803c56baa400ca909ed0009e96dc3401da15b90000e4080e1350003e8805208036cd004494801e02a3a8002408001f700e0d0809c080074b9329b8818e080d2e900057480b208000bfb474b8802c08000a71d8c00804075ee8001b216d25400f0654254006608002332d92b080040bbbd8000c08146f5000870802a0c087c000605559000181bf540001244bd1c006208020fb0fbe88807832d758000a080085f079ac4801e0800eb10316f8805002f39804380807883001a08810e0800133112f7c8010032cdc003605f3a0009c0800cb5124c688012632c1c007a081cc3100017080242237d80028080090502f9b88030080095f031698800c01f680000c08002232529a880060c90e400600800313028824803608002e7006c90801a09d2a40022c1afb800fc,
  0x8001c10e2e588036063a840036baf6e000646443b800c601e1a400cc0866bc900005483000800ed54c0adc82360802da90059488018081920100050880ca305f94003c080305b0a3644804233745800360809f91004af4806cc7044c01dc08003a90048f4800608009a30079c0800622df44003c08002dd005014800a0800923046668808457a56000380800b152d083080727cb3c4002a0826f65000b48803c0802417008900801231a384011a0c50c80432041ccc0016080028300886880181f58280008028b98002e276c24000c08000c70d2474801208023a7017c40802c0b6870700000880e2301c5c00740800745010e1c83301656ac01240615fc005c6295ac00040800f7f001b9c80180806c5b00291c803008032ed002364800208000650293c0801c01a748004859e03800200813cb5000e68804c080015b080025f00db61000c0800f29001818805c,
  0x8006ad011b80801208005516728ac803e08008e1008d20806a085adc70002c4802cae5f5c000c0800e3b0029b480228604a800420804b07002ff480240800be100fb0480620804f670245a880de06fa7c004e05ce100190081394f000150845c1bca0800300809bcf00190880561c060c00180805363000364800a082be250002b88066025e0c00120805aef02a1c8805a1540d400420800fb502e560802008af5590000a080725cd8440036072850003c0835cef0003b8800611035c00540724cc0022080041b015c6080201816a0005e7554b4001a02ab50000602c7040064080017501476c827e080062f04d6e0806008012b500c0a08270c03380002208910ed00002480120802db50b57e8806c83c64000f201ff5400b20800277080038f01db3900b60a83f4003424240c00080806a91000a64805808012310026c480180804fdb0008dc802608001850800529014ac90018,
  0x80052f07a4fc8078080611b0004bc80d2080279d003e2880383fc72800700800c952ab4a8800817235801f0080ebd5002b3880680805999027b98803405d570000e087bc3100002c806a0b05e00098080146b002e7082b20806241001094821049c294007c3ef6c40050128b3c001c080279500fc9c803008000e912186c813836426c006c0800bb7024edc801e08005954c74a88030080002f0b57588014282d9000220553ec002608001f3080059301022100300801d53003140802803bdf0001a2e3c4c0064080541900b304810ac86fe0000a019bcc002c09702400f612987803cabde214001208020ef003ff0800208000b5080011502496500120800c0b8f7038802e08000e306cf5480260800b03001d008016080a5dd0004d480ae1e1d5800a4081c7350002b0830008000fb080016102f7b100ae0808f9f00287c80ae080162510211880461cf314001808000bf08004c1014125000c93387c0012,
  0x5374480018b4cb18003c2a10400042809a14009408001b7017f9480562e2338000c08002092396f080180806f85000920804e069e6c006c0b09b4000a033c48007808037030007f88044085c005000220801808033830046308156080109d00ca8481c008032090008f481a6080754d00f96882027b53c4007210bdb0006ebb7b24001c081023b00201c802c0279dc00288d267c001e4ff24800600198480050080011514570880b80e8ed80006109b54003c611d54000808000892dd24480180338cc005a0800bb7158450800a080085f0561fc803208000bf0721a8805808000a308001a31622b900e608000c7055d0c82466775d00048125a4003c6093724016c907b24003611d63000420854523000114800e08014a117c4708022082b01f000414802a08005bf007de880240377d00008080036d03d0a0800c0480580016,
  0x800a67056e10802a2c9aac002208000fb08001a31bed19008c0a3ba00046b6895c002c0800133087b0c806402706c00141b06c400846103dc003c02083c001e61b6b0001c0808ab3003108805a040764003c081321f00342c8038274a3c00040322a4023c14acbc02a0080560b012f1c821c080a03f000c64804e08050ed022268801e08002f905a064800408000a717f34c801e080086993fbb880380880ce70000288028a2c6780018080346d0466f880603ebea8002c08002ab12d1208054081c17500068880040720900024081eff70002288014080006d08005cf059c81005a081fc1f0008b4807c8ef76400a808012b906e6f4805a080051b3750f08156cbf31c0596100006b199c28801c0800043080013710eb41004a080078b0034dc80280805f330051848056808bd000ee080042d0b574c8042080149f044a90813e08002870e9bbc80060800107010ed8801e08003fb00de3c803e0800359004b508054,
  0x4da0c00240803901000f84800c1e8214006e17946800284487e800445a0b5000420800d3d36fba481ae080a5c5001710803c082780f000d6880501394680018a2da98002e04e8ac003802899c00520327d8028a04ca5c024c09cbcf7000014800a1fa74800cc0800b51001440800e0812dbb0003c4816c0802fed0050948014047f4400280802051005304803c853b240024080098f13b68480200800313008e9480126bbc1000284ba1a0005c0e02b80094080016700d8008020080404300794080661cad5c002a6b55a000d008023c505e500801a5381a400460513c0003c03b6e8003c0800d81006870800e0808e01006b9c85200800dd30110ac80f0080383302ae9480121e1a1000624a53e40016080002b63ea00801a07ad4c00102d04bc010a080ea5f00129880220cea3c00ba1a0d600008,
  0x6b9ac0002080be8d00128080b408000c7023968801208f95c003403d56c00500800d4f1f2e2480060800ffb1c606080120801145004924807c080258d10b1a480440801d09074f5481de0807705002880800e0800d85064ccc808e0dc63800060800a8500d0d4801404dd64001c2dca74000c0803a5b006c0c800e0801ee30cd8f8801e032d0400b408001195a976483b20801619009f60826a080025713271480060744c000080800f4300c070801e0811117000134805a090bc0001c0800d1f00142880080802b4f005978801e0925b4002e08033a10067e080060800c2f09054c80cc0807f3100b9c4819a096c88015a0801c73000d5c802a080014b2b0e0080080250d0001c0802417002028800202bffc001808031db00613480720807ba10009a0807c3e8f3804c4080025f01e760810204856c00400807a0f0058448006642f30000e8b1bac000a68f0a0003c080157f0018a88012,
  0x8004eb0037c880480804bf10019f88020148288004255eb1400960800c5f011968802a088174007608000e3080038f01204900ea08001bb54e9f4806e080229d0250b882d008008dd003698814a08015cd01b58c82a60812f01000248800c0800a859a54f0803a0870ea300002481049d12cc006a08a90000200800259c45f40804e01f4740028096c84006031548c0018854e14002404e92400140801597054c1c803008008ef005a2c801c04149c001e0800dfd003660802a08000df092ebc80243b364c00789f12fc000c34f0bc004821b76c00bc08ce197000014801c08001510134f4803c0801003181704806608002690e7978814a08006df0025bc808a080327b015d5085f40351480030a492c800182aec58002c4000002942788c0900800b6f0059e0806a0801acf00717c8002afade8009a0813a3f0023c480260800c950025188024714f40003601acb40028,
  0x80006108000bf60afd500061d69880012080165500843c802c43fd5c003408000df01500c800e68e26800f408061c700360080060818efb000684803e2103b800185dd7a8007608008ad0032f4800c0a9007500000c806008009e303edb4805a2c5bf0006c080120d000c48802c0800d214d55a08042082513f00052480102315ac00784f84d4002c0be89400220800089080008b029a310026080167522dd8c80760724380024114870002c0802ab9002de8800408000df019a108006d7102400240813429001efc803008005039bc1cc808408000c708001191dd0cd00600871cc900003c80780b331c0048080e7910001ec812e1a04e802f89ad6b803ba080b76d0004bc801401a42c0034187644004a0802a4f0010d080b8230040007801e990000c44ae580008080138700573880061d2eec0012098ee8000a08719e300017480620804d8d00c260801208029a10013048052,
  0x83b28006c080220f064dc080ac0ba52800e6078de400d008008270050dc82a208005fb13e38880a8082c61b000a18804c01b63000240861a1b0000d8802c555cb0000c083554f0001b8801e08001a5105eb48012237518000a0800f1724e46c805408039410727ec8026034fd000a0080004908001672a21f1439203f9ac0030080023b0c2264801c08002831b9f54806e08001d30fcc888034080113904c9b0803ea501b400b433a2dc000408000ef0c88bc803608035ef00d8a8808013fda8006cc0344000040814f53000dc8806208007f700b3ec800a0800511008ca0806603bf1c003008006851501bc80c802498c00e8058cd400441a6ecc004804c69c004e0f64a0001601f6ec0042080b3a5000330809008000ef089970800c3d2b28000e0801163007744806a100ed800a80559f8041c07c94001d41553680012080130d012d048040,
  0x8926802a808045a3045cc881c63f8a9c002430cdec018c08024190f3bc481ec055bb4001e08032f300b8f8800c08019ab0118b0802c08247970008d88034b5fb300002021ea400649e4a14001a086c6d9000110802a08d9bb3000014801650a9f000800829113000730803635836c003c080010702ed5480640801ac9001b248026080bc4500017880a60288e4014c08002c55377e48210082016d00069480c40800b1500705c801a08011ab1373d880340b9d900038030440001808024cd000890806a08f62cb00005480682264b400600804ab10047ec839a88df88005c1fd6c0004c08378410002e8803c080018501335080140a409d1000008803c080f697000130802808002bd048840801a0807b77002324803a080013d0240d880265dcd840040080292100c18c80cc9eaec40020568f24000a0802ed3030a2082000803ec50012e0805854d53000fc1a89f80050,
  0x800029080002b1ebb21056a02f304000639a440004408007ed009fb8802a516bd4000c0801499005c5c803c0800fad209714802a080076d1d5400809007f2e000060d0ea400880801c8b004d948014083395b0004c4801608001b106b43080380801b4f016f008004081a107000108806e5c50fc0006080030106c1f080e899b4c00030080004f1958a08078045a50002a025044006e07a6c001e403859800ec080123700b86080220625ec00260ff77000423d2ac4002e9a55d001f47befd802e2091e040006160d6800fc0805f63000500800c08001d30833f8802801cff8000c080155f08da80808601b3c4003425f6d400b40800e7d06462c80127b798000360814c1d000324802021649c002e73219800180800cb95ec81880061a61fc003008221110004bc801808009eb00510c80201ca4a40042080013700fed880b8,
  0x4a75403b402672400249266c400720424f800360802a1d02b4ac803c080132d1212b4805c1beadc007e0811f89001040804e066704002408000e901e70c801801eb84003c13073c002a08000830b31a080182281d00042a14dac007802141c009608008c3012f7080046750d80014080089f00326080820838b0f00057c80321b512801180800d031a1078837e080014b03b63480860806fbf00b24080063df5340018a9e3ac006a2bb030003808000a708000f107334100220800517005ea4802c0346cc00101fe2f40002133a80002801c6b000080309a0006a282d2c0032081ba8009c084d3e7000230802208001bb1624a480c2383968000c0800295811e1080b40809c23004fd8806c08039910004f0802a067ad4013608000a70b3010800c08079b100112880e60f96d40012115238007c080044fad9eb08018,
  0x57dc2c00122a87a800720d173c001e08000e502dfa8802610b34c004602f4c00050080206503f9e0805208a67f3000084805455f6140002034b70005e05da2c00240816ba10014dc8020080792b000c5c804c1dbb3c014cb816a4000a081c2dd0007f8800cc04a7000960abe9402f031066c030c08064090030448012025078008a0bf4dc00820b62b000c0080042d00bbb0802011519000420800a9f007d3c802a0804807026d08801008000351cdd48801a1b90c4002e04a9e8002a080065b01074c8030104334002a023e80002a1e86dc00182655cc001808013f913e56480260800c95317680801202d73400240812f0500409480dc19ba440024080cedd0001a48096080eac5000168802a9e39f4001e13e1c800240802d49000630806e080061f00280c8016080004904549880fc0801d9f00783083d2,
  0x142d1c001a3072c8003a0805b8700534c801e067a88003e10f81c003a1d8368002a08051a30075248006080110b039dc8803e4ffcc400b4080009d1dcd44803c1c238c002e083a4a700039080840800b03003c7881682c66b801100868a770000e880760800d3d063bdc830050c4fc007e1ab0500008080082704a6c080480803b2d00c05080100800761140550828242dc5c005608160870000e0803c0800199031b088078d1b1d80028045b5800140803941010280800a080042d00b85c803c08003d141a08480207b3bbc000c081909f0000d480486a8dac007e08000c1023a5080b21946340020082dbc9000104809427402c00200800ed1010e8c81cc080004708003cb124e550086080348b0004a081d408001cd00d2f8802808000434d2db8806c035070002a0800f0b003594805c08e00400360811ba900113880f008004c10d7008830c080283f02b0a08018080038b007970800a,
  0x80609d0003708030080013903e8d08036080dc9d00013c801c08045c700ba54801808737c3000084800e037e80002208010250022bc80f60802e390009f08060510870004404f7a8004e08c010300001483727af76800a808010c10247e88244080035b00663080120801877004b54803604752000ec159a5800a606e4fc001a05dbd8001c043f500054080002b4ea9688014080010d06044080644e7e4800060743dc003c0828b0d00045c802c8abd5c001c08007cd693ad4802608010a30129b8804c0801069005d008038088c1f500005080ae080072701c42c80100800ddb178374813466f584047e01f0b00090080215f011af0803e0800239011b6c8072034250006608006bb0258648078ca5ecc009a0800c910156c080360804c1b00309c807a080007f080009d4cb2610030080010704f280804808001cd3135d080641e58980002080010f09929c801e08007e17272f8806c080169f1f0a90803a,
  0x82588f00045c8006080004308001f7150ea100500850923000140803c08005990028288028080003b080051b052a590002387e3c00be08003cbb2d11880200a09a8000408018d902bb308098aed58000d0152220009208001e7401c2c84ba31f69802f4155d60004408001df08002a5037179000408131ed000150801e08005d50c58448026091c4e9000028804808001eb0196a8802a11e13c002e08014e3000f7880260800d010a3cf4802e045720000608299950000b4801e08036bb001e7880bc0800509003b20801816c310002e086f8ff00002480480808923000654806208005c90140c0800608119e700068c805a0817825001d008096b1f8440108081941b000664810099c084007e0800773096e88808c084f0d90000508202080040937487480c8080061f00974c836436639c00480afecc009c080058100369c800c0810b610051248026a88b5800841682200024431a38002a497794004608000df3c6f188014,
  0x802c3903b9108008080210d0799a080668ffe0c009608003df00f0e8804e08001a5071d04804008003b995c904805a080144500f888800808006f10a04688042058b3400540800f7f0148dc804e0800083134c0080364aa004000a0ded800060080003508001af06edc140140800377657368809629032400042059bc00440842d21000134800608018f5006af0802a0801ca301c82c80180800e870011548046509f4000c21331e4000c33c14c000c04ccdc00a812981401203412c4028c0807ded00963c855a13ce50005e05415c000e03c9f80004080010d099990801408f1b3100005880100800aed011748803862aff8004203cdfc0004080119b00f7ec80060250800018095a2130000308036d6ae2c00363474a8007411b1f000280800ae700d440806082e480006e081e3350000c4802e0b67d8002608026d501d40480467751d00042,
  0x80428300145883d8d3f998009608007f71560cc80060803983000630801408045f5041af88004080bf390051c0809808067130138d0802ab33f84005a0800b651d8ce88006355e4c000c0730dc00225c0fa00024080017f08001850352c90066080010102784c82880802fd105b55480802a9f8c000c081604b000d0c802a04f0f00024084af030003c8802a08014a100beb4801e0800257025aa88072080250104ad4c80a608005d106e89884a408007572052c0802003c500000c080014b00aad880061e92ec000c02362c000c0800dc7003644803a0c4e780002080030500d0f480300801d6301124c805a88022000b208084e30029ac8020080135d2a817c804018ad3400129d33f800120df41c000804d08c0042080031d005060803011bc40005808000250800029063e71007811fee000500800a570e4e80800488d4a8004a87b5940060b1c01400282ee1d40012,
  0x91cf4c001608015170019c8802c0800bcf00365080128de29c008e75ba90006808002c5790000801e080c5750038248060021e74000a0800a9f110eb080260bda0a100000480101605cc000608003b3022cf88006086b6a100003c801408083d500c1fc80160801393167a18804808029e30016c8810a08015291142d4801e08006fd2e0b58810c08001670476a083548fa4f8004ab83994005a07b4900018081ef6b000100803668d95c00420e13b0011e7724ac000608153a7000f78805a01f3ec006c08807400720800d3f01f5d880320bcdf6700000482aa08010f30bdea08036080916100060c801a4ee50000100803f5900186080d228af6400080820c0900019c802410bfa400583b55b4001208006491518f0800208018b3000eb480a80800acf01787c8028080009708000bf2002ed003c080207d01caac802a183f6000c60818c3500012c800e080077300312880d808008cb00ad4880b8,
  0x80008908003a10b716100129aefc4000a209688001ec99e7c000c080a6f70041648012082836300075080060a2e94004a08081af00ba70838e0806bff00ea6c801a082e043000380809a09729c0038080035b03a2ac802e080035508004eb0052810050080016f067160803c6aa5b8002a080092f02b5ec801608cbd29000048802401bc60005c5f5628003c123890004e0803209010d248172032910021e2eafbc000a080394d039720805a3588e4000218c1e8002408090170047e0802a1220cc0060080038b007414802a0806a37000cf88058115398003c0800139697830805404c0f80030080c95f00769880327a0594000a08015431aaf90806207063c000c08d827b000014801c617dcc00ae122ee0023008008690478c0833401bca80032a9f4ec0012080712100e4708072d09c640040b71fa4009008005770ecde481a40bd1440038,
  0x510b740028164a84001e288558003c0cd4a0002608019ed1525848004080605f00105c800e0800acf001c9080243867f8005808015c5001b78806c1676a00008041cb0005e080c119003fb4803c01a03400960802b330798f080121bc09c00080800347016cfc80847faabc000c0813f3f00175480c0080089b57a00c81cc0e2254026a15fff001100808d410011b080dc08009a96b50c8800e08082310127fc80fa0242280084080002b08000f1065401015c8dab18000e18c4e4001e080033d90779080280800a75127f208008022330001e08024df1065448036089f48004c0801669003ed0802a082ea2d0006b4808c08006fb38bcf48016080f463001218818604b18c000e09a5a11000010823e08097eb008c7c84941521a4001847b31c006a08006d9002a48800605850c006e08000970800359043d01003433037800020808b09005f54808a08004c712ed808030,
  0x35b94400180ec79c004802676c008a01fbf000060d9494000c0800e9b682e3c802c03908c00400d7454000c0802ce9002cc480440b6854002a080006503c0a08004080108500cac8801e0a251fd00000c803c08035d5042984806208003550800515005fe1000a08004c718e934817a08001cd1ebec880368a50f406e04f6a0c000408014d505a414800208339f10006e0803408011ab1ff9388012a90b3c0062080a7e3003c1080180f1de0004c080089bd0456880360800dc907878c809c080123700db6c801a6b1b500004080045d003df88006080410b00075c80680802a5f026fec8006781300002408003cb08a098807606edcc004a080070904f258805a0802527005d2c801c0796bc014c080020b28ffac8052025290009e101e6c008871d7bc0380080f04f000d3c822c084e41b00021c80140807baf002c9c8036203be8000608008e11be5cc810601f5c0006e,
  0x2f75000426fa424004608005f3002c40803808000c708001751a12b100a89d9d000066408fbc002a08008830153a08010080035f24c9c0800c082808500007881040800fd906f5e08168066ad0012c06aa680040080254b0015a880a43323b000340ee458000e08730db0000ac80040463bc01280803263000a04807e0804c73000cf880840411d0030a0803ae500729c802c87e1bc00360800665005be88046996e04010a0ad8e4f000008806402457000360801843049a1c80380801127002644802204f890002a08014b10bae64804892a99c005c088586700001c80c66450b8002a088954003a0815c13000180803008003d10b2b6080540800a214b36a8802623d9a40120080335b03efe4832401d11c0004065a9c004a0800821006d28809c08014b700293080880800aed0017408006140334000c59f7e40020950d7c000a098eaef0000188072,
  0x88dc88000608380d50005c48062402c0800280803cdd03c648805008009071dd6f8802e151644005c01e7e400220dc590000e3c8aec001608026050084a880720800065080010d0ee08d00440c1c7c008e08004c10b742080540854cb50000a8800c0802417048c60802c0800283103dc880820ad004002408010e707380c800e08019b509e960802e08001e701647c8078086549700003c800803031c00220804d3300e58080c8084b1eb00007080300a02d000180800065080026b02ae6100100819def000b40803e1484fc00480800c3107ac5c802808e8e400628602a000341bcf480038080b659009f3880300a522b900000880222f954400d8080753d0040bc82fc0740e402aa04195800a804e378012c080001708000970be20100080808b910066d0801808025130b9ec08010080539900096080d2082b54009e080048b0a7fc08004080e657005e98804e55c7c40002084b3b90003388024,
  0x8007eb005094807459cdec0004080336701c3ec800822435c008408016ed05e45480760800ffb03988880320800f43092f8c80f60808335005e78804208001910091cc8030082f4fd00025c80600efee40126619ad800880800e09299ce8803e08005bf1d923c8078080006d08ef948046080003d080015d109c810002251824002e0802d1f033de0803801e650001c08004090072488116080d021006b4484780800f25002514803808003e503c0dc808e08003c700b1908042088a65f000024802a0804729003d6880300810ec10032e880ae0673bc012e08046b100b420808808001390613508014080a5970040d8808428d120000c080556700d76880460813531001d1c800e02ef600048080148d04b7d0806408006f71d49a880a408081430004408064bd64f8009008003a100b208807408051df0013d08022ae6624000c76f50c00800809d0100055480ba021aa0025ca8ce58046a25995400041106640042,
  0x80044500ec7c804e32ac00010e36785400660800a570018d88050049c2804f8527e78020e081b2c50000e4800e270c10006c54954800041325d0004e0800107a31c348012068f10004408070e50005a8804008e43fb000018803e0802441047fbc801e08235cf000ad0801008001af08003590087f100086fecc0004808001fd07a210801808006b900220080221747d4001e080016101d58080142a4d98003c01bfa0001660f48c001e08002a10b1fa880440fc290002a080ab0d000154800a08001b100b65880de0291fc016e0802d8901cfb08228080074f08f160803601ef6c00740805d0b0010f4812402139c02a608043330064c8805a0251ac004e79cfc8001e080715f000c54800e080640100653080060800883097ffc801e12a7f800660f7ae4004855363400600b266c00960804ccd003b80804808005f30047908090028f30000a,
  0x80de290028ec802c29c6d4006008001bb0173148040beb51c002a080420501fb90805a0808465001c1480a41bb16400400801f4901fddc80083c0244041a4014100022080007108000b32d53f5007e064b90000c19951800c0080010f1326d880140274f0003008004d500667080ba0800d1f1bfc1c80240800407162d64836c3286c4000c0965e4008a08000e903a1b080220801733028644801808005297305fc80180802bbd000b1c80140827d3700050c807608013570046c8802a08001eb0255cc802405ffc4000c0800301a7f8148080d0cbdc009c8554dc014e0801aff00d53080a2081a61d000d5c804e1974f0002a0210fc00de0800025293f40802408b6f7500004880f0080003b04bd68800e080025f019a44803c08013d900470c801e09a43800240800301005b00800c1aef28003c284510009a080047f00c99c800e0801b9d0014e0808e0800175026afc803206bc600082,
  0x392380016080018d0800301037ecd008c08000bf01b28c80640a17cb500000c8002080006d0800335029999009a09668df000024800e2c2a48003408148af000a80800608001d30115bc808611afe8001e6030f4002e4375b0003601b87c001e0770b8007e19611c006c080843b00b9ac804ab393c0005815117000682444c000460800e2701608c81140615e4051c2f37fc001a08003e5043060803c0803d9d00cb78806008001bb62e418802874c2c8002606b6440090080066502dff4801608004a90363008018080899b003210806608070cf01dcf480120e4360001e04c95c00b6021818001c0f3000001807aeb0004808a24000380802719060ef08018a47ca00018019ab000a20802a9d09ceb48030036adc002a080285b0060b8805a082536300006481180800a1300c51c809e01979803580801c2700100880240800f470178e08012,
  0x12cfa8000c352ec0000808032ed000dd08024c50d8800460c97ec00365fec50004e08001f70ad124805a080009507d0a080480801ecb00e9d08098028660001c080135d058ab880420802d4d000594803608071ad0069488008080008308000e950f529004e08054fd0017bc801e157eb000427055fc001c080006bc1428c803e05dc9800222b1b5c00061bee0800180804273003fd880fe080011908004070244e50088098775900000c8128080ea19002a048094067254004e080004719e76881bc28998000ba737a6c01daa53618001404df9000300841d310000d0804679c1dc00140804f7b000a7c801012e3c40036080191b007890802a0232ec0086080115f004b108016080fc95001914802c188384002478b414011a08385cd0002b080b4cd659802b86f64a802ca0801c5501ba84800a0f3a5000c808108eb0008e0806408017bf0045188008,
  0x41e7940038080a42700064c801c0805b67000504800608007bb00b61080140541b800040fdb0000602363400018080219501cf50801a479954001e084f2000100801bd7039d80801a080050301eeec805e44f79000320803a310226f48022080009d063318815e90710c01800800bc300cb6c844493dad4000a080041b169710801a08003ad23b34c80180433f40006116de00082081258d001d4c80121d5158000c080018508003050140a1000206a30c000a08008f58f6f5880660878c790000e4800608003a908003d7003cf100a83c2ca0001e0804d05002124806e01e698009c037510005a080029300757c801c0801d7107e53480060803341006648800c0800047cd71c08018081a81b000270808c08045ad002ab8809008000b5064918863008003fd0083a880fa080b98300072c8006936768001a0800ad9002194800608cdc870000288004030b70003c0800029091ba880060801dd7009e34802a,
  0x800a1f004c988050083e0d1000068835a0800ce57a12fc822c0a84e2b00000c80060800493100a70800e02a884002228f95000305b3830001201d97c001408038d7000cc4804001f5b400f0447f84008a06f270002c080197900099880121c790c00b20803ec5002490804a446b0c00a86519c4026208003df02c028801a08000e5013bbc8070080124102592c801e08004275b6d28802a08003f5019e6c80565378a8000c0800bcb0136a080d0080668b001b00805608fc95f00001c8178080151103f17484589f893c0034082cea3000a2c800eaed750001e08181db000b8c80100a1332b00000c80780822b6700051c8032080014b02018080120412dc006c01c034000a06c570001209ef1c0032080013d02d598803c08007571a28708046,
]

theorem S0 : RSFrame.seg 52065011000000 52065011997160 0x410400000110500114004114100001515411154411145104004144110144111045144000505104040104551040405444050110045100004014450501104441010100104115015154410105501410144541104510045004101445001014104440545514000010100044415045100100105010454154105501011454144155540545040114515104115105145151544114044145105045155404155051041001544104540545114054015141405005544154541145504050054505155455555105554555555145554555555515555554555554555555555555555515555555555515545155555515555555515555555544555555554555555555555515515554555555555555555555555515555555555555555555555155555555555555555155555555555515555555555555555554555555555515555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065010991808 0x0 D0 8078 = true := by decide +kernel

theorem F : RSFrame.finOK 52065011000000 52065012000000 52065011997160 0x410400000110500114004114100001515411154411145104004144110144111045144000505104040104551040405444050110045100004014450501104441010100104115015154410105501410144541104510045004101445001014104440545514000010100044415045100100105010454154105501011454144155540545040114515104115105145151544114044145105045155404155051041001544104540545114054015141405005544154541145504050054505155455555105554555555145554555555515555554555554555555555555555515555555555515545155555515555555515555555544555555554555555555555515515554555555555555555555555515555555555555555555555155555555555555555155555555555515555555555555555554555555555515555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065011 * 1000000 ≤ n → n < 52065012 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065011000000 52065010991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065011 <= b) (hhi : b < 52065012) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065011 52065012 RSData.cov b hb hlo hhi
