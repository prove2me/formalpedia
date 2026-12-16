-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_46_b52065154
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:33:11.514284+00:00
-- url     : https://prove2.me/submissions/9dbf6100-d45a-4336-a788-e436297fb09f

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065154. Every even n in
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
  0x1fb654003c368e8c0008179e1c00100800d0315501c800201e140005808002ef017970801808007c30239a0803054a380006e08001a50484548040143ea4000e22031800e20800fad021e648018080e8e10001ec800e1a28e8002408035170036d080a2108a9c0660093663f00002c80582f243401b2081806b0000f8801e08263f300029c803a09feb800420aae94d00000c80140800373334b348052080006102ce98800c843a800002598ff400460800f070035d08018080011b0177c080380801c810021d08022086864d00002480f008173d500036c803e080073700a2d080221d9d0c0018080a2bb00072c809066a23c000c0800d3f0620c48012080881b00a4a0806e090a340096a1cc38003a0806dc1001554801867a0dc00380dbe5c003408014e306af7480a27124e800720c0354005c998a2c001208006110068c88084479e10162c,
  0x80098f0b059480240801a210014848004080a6f70001bc8086080113900641080c408006837f68d880364fd40c005013cf6c0024bce0f4007c081dd25000084809209ef0801ec080003d04f10081d408310a500017881a4232bd0000616f304004c08006b90c455481040be1cc02283ecf14006043bb5400220222300006085074000c0800049080009d0ea025000e08003fb04c5d0800a5b01ac005ad3027800360808c8f00048c8074080055702275c80047264bc001e08002f5008a9080960b8f2c00480df32c000e080116f0661b88010080062b009b2880620800f5b0f9cdc80c40800ae500330c8414396bac007a6677900012080ecc9000c5c800408004fd376a648024080f0bf001bb480540801bd7005964805608013d92243388028080030108003c700bd79000e02dbfc001c080143b002ae48066080096b073ab88038081298022097ada8005a0848f6d00006c8084,
  0x47383c0294a7d644001631c080000608492d300003c803c0800191040fec8048555714001e080017b08002bd052471002a7d82fc006e01af0000224159bc0036080fe41003f9080081363c0005a0ae6dc006408004a900783c803e08081b3005af8806c5bb170010203ac1c000c081d279000f648022034830001ac962740082080064d0063d8805002e478005a0adf84004008018d723dd44807e087f7800180583f800240efd3000180808e1f0012608038064c30005e01ef6c00120ac0500012080cdd900729c8018080963b00039c805a0800fb5006f7880c8129578006443269001b80918925000040838a39bb4c002a08001bb456e1880283c85080038055c180070080bc5d000bb8803c0803e110648c0802a14f5a4008a080060720a558808a08104bf0000e48048080018d02ea7c801e47b5a80026,
  0x801d9f000960804e080758900c4748006080dd6f000fa88018080eb310001c880aa04655c00ae08010910c0dd883d2135de40048080475104532c804e100002f0d6948800a080099b07c68c800207faf0001c52dc580012080204d010f74802c03b7d4006003bd4c00ea907e88024408001e71387e08002072dfc004c0800047034404802ca074c4004c10cb24001808006490028ec801e20e3f800180800a6332b008823cad3a40030a080010146589480c8080037700657480340419c4004a0800593010960803008001515b28c08024028dc800040807f5b002b508014cb2378000a15278400020ac930002208073ab0005ac8048612024003c080058f00837c803c08b984900003c805a08000c714377883e60806157005bb4801002cf7c005a0885cc700010880800810963000838807066f0d8003008a5b7b00001880500802a5f062968802a8a757c0288,
  0x8002cf0b5584800291908800b44a5e70003408000ad03d398800c08a3b95000030805a39737401620312d800d48a74b0001208041b7058d5c80c008006d900f62c802808002939005c482d80833e93000524801e13ea10000c08000291652d88052080031d0065dc8032082e6e50000b0802e854d24004a08003d1056bc0803a0807d3f00021c80b60800869012e60803a099e1c0018080004f0d9c5c801a08041cb011eb88022493344001a0800119016210809a085ddfd00018c83e408030fd0093e480084baff4025c0801159050dcc802608000bf68e700801208002bd0eb114800408254c9000b4c80a2129390001a0808369001144801c62e23c000208004090ab4a0800c09f9a81000008803408015370043e0806e08045530124fc80180e5064000608010872a1628800608001f78fbc04810258cb2801860d42fc00dc07f8fc000c08013d50148d4805c08fe33300005c804e0801ab919aac88154,
  0x7fb30001a0800c9d0a3024804208004073c3178805a228d6c01fe080017b00f8f880c6498bd4000a23b548002a1dc82c00360813d8000c08001cd0676b080660603fc001208054df0021c0812c0809e270007f8800ecc701c002e0821dbb0002d080027198040136041e8002a80887c7f000070820a12ce54005a0800be106e9f8803c05ce300006080cf650062d4802801a52c005a080134f2aa62080725c96ac007e08014e3003c00805a0800199022b3c803017598c002a0801f010019c8800208004550b708c80163fd8a8000602c40c009008032e901410c803c080044352a3f480080801981003fc480300802149031d6c81120a15b0014091e19000d2300254029e08000a308000df079e9100062f8cbc0054082ccd50000e48062044a68013c0da22000141be618002e457674001a08005d10cb7288018080170f017c68805e,
  0x80ea89005070819a0c3d54010c0aa2440030080413f05456480322c320000240800115014648801e08001c103116c800a02dc48007423578000126e7ed400220805f3500334881e6901a3402b208001cd080029306a54902a008048cd0091c8800ed82cd4001805f324002a0801f490609288018049378008208002f50857348044080d94f0003a4814208001610e50f881f21d03340012080563f0003c0800c022fc8001e4133c4005608002093295c0801e08016f9001e5c800605bca8004c062ca000141aa2480012148dec002a0800095080010129dec100a80800359019c90800c563e4800120becf400160c27180050021a48006608ff14900002c80760800e4b013bf0800c03508800264ededc005a07aeb80166080031d69630c84100500e400840387ac00180819d050009dc803a08001fd140b80800808000d307f9908070,
  0x8006230035ec802a0800d8b00ed58802808011c300ba188032020c24001c086fffb000024803c080229f0006fc8078080dd39001584800c07f9a4002a02d828005c38e8d0005802b500002a085f3db0000548036080074b00a74080020803167054a9c8046080026942ba30803608003c701242c801e08000e51d8de8808a2bdd3c002a080075100522080360912073000024807401e6d4000abacdc8006208017b9002e848064080119b000fe4803811198c000c0cb2b4002208001bb0161a0811406f2e800140800e8f0129d0801e043364000a3fe940000cc60168002a080293f03036c80ea807900000208000e9010b94801e0800029078dc0804608002bd8c0fdc80620859b09000070815608025bd0090c480fc06f23c026e08167410001b0817a0800a1fd3ae44810a088fa1700006880100800745001ed880560802ccb00402480480848ccb0000ac8034080006da51584803808003a1012e6c8052,
  0x80078d003ec8812408025ab00159082d80800445a18a80804c0800fd30238688054080646700b940803e3401840018085ac0700013c801201a410003a87819c004a08011a100564881362b82c4004e080205100c7e08002b7badc0018085057b000034801e8324500054059918013627177c035409f3ca500000c80b01e664400be045858003608017cb015fb4806e080465d0004f0804018b970011a08005cb015b94810e08003350d41c080080a30d0d0000108022067d6401fa0801079008948801e0803cf700075480067c4c3000780809fdf00bec0800a0800a3100a344801e0891f0007808011e7002b80805a080472300b094801a100001137bce8803c1aad6000120800e3508757480b4041be40016082efcd0008e88054cf2f4000140ca0d8001c08004251b7e60802650eed40030020bdc009c08b7bc01f804992406cc08011ab0899fc803c,
  0x8007730eaac8833608026b300080480b0122dac005a6a0d3800360874d6d00016c827c07a22400dc080758b00d49480c208001d301acf881d21db01400301d0cdc001ea21d28001435cde0003669257c003c080312700160c80b419e4c4010c767424001208003e500e6b88050070b08002e0801993002c1c800608005d1004bf0807802742000500beb4000902d9da0026a17647c000c2553f400760807b4f006b88801e080082100305480249084fc003c081bd3f000084802447f42402ae0803a4b024c9881900800851273738800e08152950008bc804e0860cf50000d080121e7364000a0800f4d00dae8803c0b18a0004e01b71401d6abe888009a08009ad001b2481aa0800cb3005b50804a060e9c000a08024050b0f288014c8338000280800265d743f08048084a200080080006d065de080a8641950006c,
  0x80009d08000c101f691014205bc2c00181edaf400980800e3b001c3480660800be1009e80804202db8c007e1f3d000046080044f027c24838c4f48c4003a080059f7f04b881520800e8f0014e4800463a4640116080d4ab005a50800c08049e700ef18801c0800829b45dc0800e0800047080013d6acd3d00221c18e00014080658f0002c8806a0801169003204804435fd8c00e20803a2b0015d88090136b48007804246800bc02d9b0023e0dd5d4000616d0280050080dfab0013d881a4080017508aca08102080074b00824c81cea62980000a0800647004d1c80140683e400120802bf30089208046080422f024dbc801414a86c01f6080059595e98080187b5850006208021c10140ec802a0f3ed80012080b03f00b884805a08026f5008e6080ee080001f156684802a0804409000f30806068af90001e028c140078080a4ad007c5c807e0a7e080012062bbc001e,
  0x3fc0a400d2080800300bf50801e1143ac0006bfe6d8006413da00006e077504001c0802e6f005cac80ba08071ef016278803808023ad004148801208120df0019e480a80805761006f2c800a08004c701f680c0120800dab06cb34805a080085f471b888054474c0000480a0b3000a808001070800641015d210122080112d001684807063c9e40104044c9c0454198eac002a08086a700a63880240806f3d01ec30801e0803d43005b2c806208050350014308018080078b027f80804c71f11800422748b4008a080009501f650800603072c010a287e1000460801343406824800e0a3ee95000008801e0860d400a2569708000c0800935004cf0804e08011151b416c843004e51c006c080478701b774803c0800283383934801810b39c0054093fcc00140282ac000408012b905262c80ce080c93d001d0080886f91b000800803821001f10808e080004708000490320ad0152,
  0x354fe4000e0a86523000008805802c6b8002a080028717967c805623ec180028673158001e08006f724bf1c8008083487900028c8040080038b1470cc80420388f801a40818d5b0003f08264080055d005028801808009352b3188801809f918004a4d6dbc0124080657d00f7ec85ae26303000181c0100001e0801a3f01fc7c800c047a34002e0809c4d0002d0804a08ac15d0000a4801c08045ad0044dc801a0f9490005408015430ccb3880a624470400560f0c50001c19acb8003e08015b500bcec803002594c004e080005944a700801c0800679006558804808010bb0108d880300212b800320803bf5009f44803c0a4a9400dc0a6f2d300000c8002410b40000a046b54006c02514c0018021504001e05a948049408001eb19964081ae08aa66f00006c807409ef84003c0da804001e08002330141688036080cca30012748054,
  0x800e2709caac84a801a7e4000608051c1027d0880140c2740000a0ecf7c00180824a3300006c80124724e8005a0800c6d2fbd4c806e0813c79000158804e0803d2d02e16c805a0802ccf05b108801e6f5c8400583c7ee4001e0800313009390802c30dda8000a8852940008d59314001808010bb00cc34801c0800e2f007efc808c08019cf00c1b4802e16e6d800503ac2c8000c0800af3001cc08036080eac50000f4802e3868c800660810d0f00104480308dd59c00e6080018d36290080a808369df00053081c2059bcc036c2f28ac036c080079d0366648012080264b0049d880ca08000c7080030101971d001e08018f5064938800e052dec001c0720540002762df0002e080109d00576c801801d5d4003608001c108920880420800293010c14810e08048a1037608804e0301a4001e7a0ac00050086720009664f63c00300801517036de48028,
  0x8010fd05ce088006080445104f9ec801222cdb8000c9ab8d000080bfba0008267e3cc004208ce06b00004880a20802d9d001cd480261a8c48005e08005e766102c801e081f37b0003f08012074acc003210000e34299388076084586f0002dc802408002a501080c803803daa4007008047bf02cdcc803c100006115c3b4c0ce6352f00024084dbeb00008887bc0800971006070802e71ff34000c0801d3f001d34800208058270214d8807c080035b1842c0802a08c94c0050080079f03760480820805d4700034880020823b930004fc803a080074b678bd0805408002bdd04598805408149e9000300803e080ae61001c34801e080f13d0002088004901a40000e59ce1c0004080cac3002b8c8014484664000c2ff554003006206c001201e0c800280800443075738800222be6c00160800ae5002bf8801208010390019a4801e0804dd7008d4880302ed71800200800101016ac8850a,
  0x95075100000c800e08083650002388028080424302d408807a111764012442920402c608043b50007a080240812f17003058800c2353c000120838dc500019c80880805b0101f0bc804e032790005a01ef8403cc08007791c563c804208000c5080030505cb21003c080166909e9588086080033b029b648046080043f1323f0801401bd8800421253a40048080e851000c648034117e4c001e08001bb080037101b2710090080b2bd00a590800c8f3ec80018104da800300807357001878803e081ccd50000ac8018092884000a791b680042080462701d9c4801a0802c5707d410c018020cc000180807ead000a908088080b80004a0847f40372080acaf0002088210587818027c0806155003290827c01e93800a8080be8d001b8880100822ddb000318801a0656e4000a080036d9386408036080236b015dbc8008023c7400100812c77001fd48002081c8af0000a0803608108c7000284805e,
  0x80929900055083964245340150080215f12c8ec800a14b8f0007e13ddb4001e0800095020d78c0180aa2c80060080483d004c6880020807e2b0020b4804808000fb01a864806a05c3a0002a0897a290000e4801e0800d8700471080620806601000424803c08018430028dc800a7eb580007208000650c3954800606e190003c080007108001f30605b9004803f0180020080243d01f828803c81a6d00004081a9a10002888024080023308007db00828100800806e15012b80808805dff0009c030108006202175400dc34251c01d415903c01200803ad5028aac820a080079d2ecd408336023754003c080008b080059902dbad006208001a3048f5880963d8d1c003005463400040a368c00aa0800b6f0aadd0800c081268b000338802e0804e9b007e548050118924001e08001bb080023b01cca1002a0800abd1302d480060805a11006080801808b41ed0000708046025824008a08003b30aee7080ae,
  0x794104000aa41c300770080817d000430801c08004eb347a488012080227500e9ac800c54708c00120a9f38004e0400d4009805468c00180db4640028528a5c004408c3a4000a53dab0001e0804d1b00078c80d8082752f00027c80420803509000ae080261f5cc4000c1f806400046299ac0098080016708002e30323fd0016081611d0000d88020087ad6100009880060805c39005bf480460801d95028140805008075070026208028526c50003c08008dd007ff885ee02687402360a64881000010804670908c001408009a90026ec80941271c40002b7d570014e080db110003b4800605d1c800060803b03026afc800201a218001c0814ea3000b4080320802e9702759c8052022f98000223c30c004c080e4490013ec802010e5a400420c6f38000602f00c0006054740009a04b8c401580841640246,
  0x8012410023108018080123105c2e080120801169004704806c0ed744001e08009f700478880740803f67037c40800a18fe1c00360800a39a6a94080780800f5300d23080060800dcd001efc80a808aabb700002480b604c76800584406b8001a44360c004c075aa4001a080028dc2dc888018080068500972880044400a0001eb496fc00540800b1b02c8d480244d021401aa033c6003f808001a503089080ee09936c00020804de10005f0800a0800fb30050dc804e080026b329b20804a8211a4001c01b8dc006608004bd08005d50061c9016e2990ac011a0bcfe8007a389044002871c454002009c9a40018024ba40084161e6c004808068d100881c803008001fd0b24bc80ae096a70004c080089b01ee88803208194e900076c801606dae800304285380036321d2c00501694d4003a31fed8004408004fd0042e0810e,
  0x80052f4fea34801650b03800661051a4004e0800dc94812c0806017ec800018261f900012080333503a41c80960800071022b00806808567d10001f083c4080390106a278801819fba8000c0f1620003c5583d800421bf51c000208024c5002b60803a08099cb00b2d4803e09a1bc9000010807833d480000c0803bd70005188046080074b08007ed002ed50006026610014c0800493040e68803a07263c0012434460001486543800b408058150076f08034080191b037488800e038a4c002e0e4ed000020800301d3814c810e080e0e3003550800c34103800460800095080049d02d96d00bc02d46c000a080011b6cd92080020804cf1009bd483660806a2b016430819e08008c3c7b69481ce211fd8001c0800209512100801e09b79c00a2080ac5b008e80814c7cdb78012c774c700028079740003c080082109d218801a9a0b3400520800a610078f08030,
  0x80649f002f8080ee100001d1f17cc800208008bf0019a0800a3a7dfc00022b193800ac080248500b55081e0080c30700063082346854b80020622c58005a06ba94006c082c23f00007c80a2082386700011880340805c1d004d1080a81bef40005c0800de542c7e8801008153c5000fa880362a4b5400240f6fe4001a08294bf00088080061abf1c00404fc3a4006c0802cb30010d481a496345c001208017b9124ad08008080cedd0001608046080ac3900a2cc80ea0800d85195e40811602e34c02da080001f223260803e0b94dc0006c61b58001e55f624002a1b4e2802347d7220012008250330003e0804c141fd8006e7e9a040018031324005208025130099a8801208001af08003fb034c450012080ebed0000f0800c0803b9b0097f880568647e4006adb5ce800fe0801cb700108480603d17440270031ea4002221f0a80062,
  0x81d63300029c80284774a4000208002f503d468806a129e7c001212df50001e080023b5d801c807808002b3023b8c802a081293b0011d0805405e098001e13971c002401d7cc003608bf57f000048801a0801d7d0233fc800c08016b500537480460800a139fe640804208001cd029184801e080011b01a10080203569c0000c0800a93005eb8801c0800949031a108030080230903c5d0800c03b718003608089d1001044804e29607000380800b230030808004080144508d8b8808408004a900633082de0804e2b002b3c8258915224005e080029301d5f8803e08001330414ac8022089b3bd000018805c0801f3906d8d0806408275090009d8800c0315f0001e080033d01baa4806c08a800b00003c801808002a5098a9c803c075b6400140804ee9000a7c809452881c00082133740028080d745000924803c100374004e080003b058050800e0800dd30f0a5481729f9db000ce080004771ce04802a,
  0x2dba64004803190c00a208009a3004d0080c01c4680033c0807c1b0001d8816e35cc2c00040805b250004bc80bc281464001613ed80001e08000470e63f4803c0c32ac0014080048b00be24801c08000b50369fc803c080373f028104809008349370000e48056c8e85801f206ac6c00a232500000726f107c002897fc140054080005311370c80ae0803f37002ec880125de63400300a8ab2100000c814c080020900fd84814401dd34001c080001f08006d310ade500126f9438004408674d1000040800a18b70c0038080abbb0004dc801008058ab0064148018a2a344009008004930045e48054081f769000d74801408033a10316cc81380809f9500394c82c4087538f00005c800c08038e3002fb48010024c840018d4a054000608001df017d90801808005f307d1608012081387f0001d4809601a970005c7ac228031e12c96402c4080030500a564800c,
  0x8642070000a480d60800a8b0dbcd880960332940084ccdf44007ad139c0001cb920f800a20a3270900000c8008080011b0800265011abd0072048010005e080f8e700051c8074080277f000dcc803a172b7800140807b17001af08012080022d887804802808022630008ac80542d3e34008a08000436d1a60801203a23c000e4d7b60007c784488002a17b77c00322ee7d0027a080067936c42c85be080003b0d2300812608071e100a8e4803c080016fb9808c8050066fec0006080c03b000350801c08011ab002778803202b1fc001e0806809004a48803033baf8003469d350005608003d7080041900a5ad00340800371006b1c803e0800d4f320b6080100a6740003c081331f0004c880380809bc5000238803c08007e16a4ba0801c01de68002a08013690117e4804208005cf0267f0808060c9b0001036b5b0001a113f3c0090080152b135ae48046d2ce7000fe,
  0x89dc3100001c80280801105002ff4802405a92400320800fa101022083d839343001d408027170039b8801007f8a800480801f75002aa8807a08032770043f4800a036ed000622ae8240016080aee50002a0806208000e392764c800a08000a708003770431e9009e0800eb109e3b4801e0e9e9000345eb078007820fe6800360a640c500000c80060801051030c0080181a6f7000a4518bb801ea055bfc00320800af3a12d3081aa08392db0003148024080550d00805c801608006a131fc98800618cd2c0072340368005a0a36bc002a276cf0001808070ab001ce08006a53bac004e080568d0005e8808a081577b001d4c806e2a50a8001c04c4d0009601e444001808003b3007d948302071b700024050998002a8e8fdc0022029bb0003c0800a6f08cd78801a080d265003bec80180dbeec00429b0d7001ce09030402a0,
  0x208578003c08002a50278d0803c0898789000078804e080296900ca8c801408073df000454801e080052700c5d880047099b0004405a4d8003c0342b000300823f63000110801e09460e700002c804c47b6a4007808014b707cb0c8186080004f0396608068080d03300167082021c7a24005608968410000e0803c0801145001cd881f808666804a211a54c00380809c4d00220480060805afd00d6d8800a085045300021c8008080dac9000b14800a08034a502784080183b3430000243133c0022139b1800180800607033dc8805c09c760003a471dbc006202681800360e7a9c0042129788001c080d7bd000180804808001cf00da7080121199f4000208047cb0045888064c57600005008000a70213e0804e0754b4001608003b303c438808c308180000a080017b0d14848066a10ca0000c0302580024080006b044340812608009c7003a44826c,
  0x46a24001202e27000302aee10000c5d743800182409080006080205113d7c48036080a89700371080469cebbc004a08006f1029350801e081ca5100037c800a08008ad0635a080780806dc10005d080420801d53113c0482700d347c03de081adeb00009080b4373518002a09ebec005a77b32000ae086990700002480080800b9900173c8006b5ead8001e0c995d100000480180828e710009f4801c01f46400683a08640100041d0c002602c93800220a1a86100000c800266a3600030a77e00002a1b0acc00061055e0004e22cdbc00460801b7300b1788020080039700804880481fd4080070466488001431f8e004920803ad502492c83b20884929000078804430a8b0000c87fc58003a08024d7001e24807a08000950601d080120851679000044800c60618400186a7e24001c934fec0012,
  0x8001995362b0801a2ba9bc00b8080155f008b8c80e060454c039408004b108ff7c823608024fb04a0d880ea0374140042080017f0d9760802223979c00420800acf036768801e08019490053ac80440806e89000ae480060801ee3077018801c7f3d10002408001b700f13880c80cb4c8001e0b8e62b00000480f60800fb30190108078080135d002020800a036b7c0026080013399ee0080100801273001260801e2e1c34003c080051b012dbc8038350c6c01cc05040c008641be0801c8d83598001c163a10000c08008f90076f8800656159400c018cd1400140f217400a006000c04c408003731878f480340802b7b01f2548056856ad80046082dd3f00099c805a08011c50080e880140404c00004d769e8001408000b34af4d080be0800eb12749d480ea08001cf00f840812605451c001a080028364d2c080643f5aa801b02cb1b80002,
  0x800bdd17b3cc807e08000fb9a7fc0837c05ed580066080103d13ed5c80ec02e9ac001623ad98006c08001a50800313018ae1005008010fd001d0080660805a1f007ae482f2080007f9fc2d080e6080026900b254801c080050908005ab006595003019e9fc00b614678000300818a8700122080547405480040080018d00955880140801517007cd080160804a7d0213cc806208001370ec2a0800c0287080012080328d02e8f480820800a63007fe0838a0826a8f0000fc80c608065fb003600801a3f9584002a080038b00ca58800c0875bb300002080300800527003700801630bc9400020807e5500fc708054081c83d000188805408004270114808058080183b00e790803069da10035c20f818001608000ef2579348012144e2800480807e35001ba88032b75174003c08001fd00943480ee0810da50031e0800c08013af0087788020a6a368000c01b0b0001e10e55400180801115001d2c805408032b304c2a48016,
  0x3cd5c0066081810d0000d8801e08007db023fc4806c0800dc909a86c806805572c002e0800e7d018b28819289400c01ce0801fa50068e880320800e2f23ca04804206e5f00324459ec8009c144a1002c80801139005e20801e16431c008c082223d0000ac80420800d4f07daf880280803b7b0006d880140503b000242f63d80006136424000a274f9800540bf4c0006e08010c10020d481006587f40020754bac0006057e78002e1b0b9400420803541000438802008009ebcc7148801201a39c00400802b4b0030e4801a08006d9003f20810c0805fcf00073880de0d2a140198086e36f000054806e08023ad004840810e0391e4005e080849500eb6881b00800d0300e4a881343372e001420900cf1000024800e06c400004008003d101de8080440800aa91623f880465c15ac00180801b550018b480140965fc0010048594005c,
  0xc9a270003408046810045a880620538cc0372050d800046080010f080016700e37d0014080a24d00068c802a2fe8b8008208002dd33cc24804e080833300049881c204fa6403800815bab0000a4800a08019330261c08014080177700f0e880640809f7d00e250800c08000c128c4b8805008005bf005438805e08000b30667d480120800c5f0021788038089eca100003880180800b2d00d73880100800b230032b8803c21af80005408003a979b94880b007e178005a080006b080014b071eb502709ff6bc004608f0b1500001880800807cd5002c38801e08001c12528e4800404f4f400b00800e75019ba4801e080012508002f5059c19001c3f39c0000620667c005a022080009208189b300265c830a081466b000108802408003e51ab2008032065854003608004432352108082038244001a0806c910018b8804608000650500048074080015d08001a3015a05000a080838f0020d0800201c8c400d208048b900d2b88034080c7750059a0807e,
  0x80062b055420803a23fed400245de5d40014c1231c002a08011d1178b08808208070bb00aadc8066117138006608382f900005482060800511564a40837804afb00184457968004a79b91c00240800d6916612c8034035a84001e01f7e80014106760001e08008bf02a814800a080c905002fd08002080259f0cca3c801c0800095080040903d55500683cf86c000a08028bb004e308030082ad5d000390802a25b0b400060800233080036d029e51005a08040a300099c80bc0f3dfc02ca080163d011750809602909c000c267de4000a0aee28000608014bd005e74805a0801a6b007008801e25f5e4003008018f500132c806e089638300002085dc113e1800280801feb115de88054027f90000606972c007403106400040868f410001d480060830c7f0009a88012135b1c00064db068000608003552660348018080743f00063c8098080091d0691cc801e,
  0x80011b1aef0080487738d00124817a8801b8080da7b000148843608005a700ae84804e0800107080013703f93100a4233128004cb88030001e08009430151bc801e080103d317748804a080363b0027dc8006080059301b2d8803a08007c39470c4801e5fc3e800200817b7f000d488022bc1594006e08002f90075e880062a1f340036086370f000110806407ba08001a0805da9000d34801608045110292088008b462980084080326b00899080600800bb900241080d2281c2c007051c5ac085e0800b9300c5108014070358001e1cec14001e08031db007390801605034c001e289a280026087197d0001c4801002634c001a0277a8003a0800233034ee480503355ac003ac554400030025c200048080421900249080140800577002e188040052b18007408011153776c0804008022db10bcc08018080c56f001b90802a08005e701da24800c0800ceb0038648002,
  0x80694301e1f8801408000ad080016104e971000a08026810151ec804a08004e108a6b8801e5758cc00460ad4c000ea08001150173c48012094638006c0331b0016e080075103660c80c2080036d080052f009df102200801d53054570829401bd9800600822b4d0011288156cd413c00e608010c10bd83080180805d6500d240802e02b9bc00301f0044003c1124dc0020080028306926c8018080142103d12480300fdb5c007e0800c11003dc08066080060705828c800c110e24007608028130be7d0807a12c6ac000c08bdb0900001c80061007980004080496303ab3081a428c12803125e8c9c000269ed20007008004e1005400802c09fa431000008803c522130000489b8d800e4080a7d1000d20801408015431ff2e8801c1f890000240f2478005401b270001a03c1fc003608009ad1dd4d0802a0800b5d193b74801802b16c0096080015d08004bd0308c10060,
  0x57267c00243e5bfc0068080152900307c804e2953f00006080799100d9b4800c08005cf00c454805a01cfe8001c08001df00f0c0801a0801c81117d04805e0818a7b000150800c080019101d6288090665208011c080bb43005ea0807c080050900e2f880301b2808001401b260000c044eb800760803e330134ac800e82fe40003008012290012e0801c02e7e8010e081907b0000b4802c08287590000f48028080084122d58c80361e8358004a08002bd01060c80344720a4001e091ec0005008008f90f26608222060d24027008005cb0206448486020a70001e0802881021164801608003a9482b0880061cf1c40032094e08000c2f9000002e532bb4006086403c002403555c003c0805f47001fa480180806221008ff48018046d64002011b4e40022052140003008001bb08009770083a10006080470f004bfc80540800eb1008724802a,
  0x80013d08001eb0f2b21003201e17c005808045f7032c348024080707900144c803008005cf0d4dcc800c6321840018054a14001850112c006c07092c000c08001338eb32480c8080fe5f0050548024080a3ff000bfc804060bcac00925a86c0029a080551b00da8c809a08014e30149b88078cb3058000c08115b10000f080720804d65001e84803c0800acf00243c807e0804eb5000e88800c1321200012080010db67aec800e039a600018448c100004482fe800bc401f5000661b1bd4013608001b10906d880da01cafc003c080211300ab04804016194c00180800295acc5cc802003f7640040b22d7400240800c31011904802a080143b0f3f00814608001b10d2acc801608158ad00016880301a97d8001a086b5730001dc803a0801073002dc08044aa79b801d8316518009e08001392f7a4c816c0810a8f00039c81b2087d66900007080a0080004f033f3081e6,
  0x80059f7c3ee48054036ec4000e08000df08002330fa4c10006b9ce84000408047a5000e1c80060800c5f005ca0805a258354001e0800e35321b108042080048b0121d482242e9bbc00160806e8900c708859a09b9940036080085f09826880020892d4f0000a48030082ff7d00034c801e080321d0050a8806a03798c002c01fb14005208003cb0227e880600e116800721229dc00060e4d68000e085bad500019c801808046df001124801e05b33000100803a1f0014708078080e9630007e080180800709006d508048208320001408fb4cb00002880165dcc54000266a7f8000408046cf01f14080380800cfb001d908240037e10001608020b902447480b602fba8000410e5d000422bd04c009c082061d00021c8008350a04001608000bf71a9a880540804b6500def0803229f42c00460822067000120832008030a9001b2080a8022f90001c080020b02c178803c,
  0xc67190003604c604002e0991380050081a0a10005c8809454714000020801f75002ef4801c08011d70a8b0480661b7c68000c080033b007b60807e080008901c86c800228b5e00016196ee4002007b344003c080705700b3fc808808000ad080013d2f439d000e0804ac3027ad08004082ee350001988054080715f0101a08062080472900076c81bc18c68c0330080340f037e7481860d45a800cc2d346000040f6228000c01b30000481e8a900056194084029a086a3bb0000d0800408186d1000c78802a080052f002f94802008e8333000034806a080007f030360802401d65800301f5d68001289c9ac00180bb6ec00082b70540012080033d0106d080400fabf0002408009d900ac08800e08012710141d4802ec16bf000180800029062b8080120804e3501f0448066080163903693080ba087316f0000b4802a08011450eea28805a349bb40048,
  0x8271570002e4801e0800c0700e9208370080109105fa0080e4032628005c080015d25aa808028510bd000320809fc7001b948036021e6000060800a6f012e448022080078b6cfff0804a287584003c6918140022080031d0800455011c4100263e4f04007214897000040801ab9029fe8801a12cae400365863b8000c0375500022080085f01044c8056080374f0024e0827a03e214006808037a30052f480280818e45002664801a08003291071f880240802f7505e6f084060800017351204828e080045d01efd880083bfb58006c0805381002bc0801c0f10c8000c0800a3d00fe10801208023450164dc800e08002bd08004cd008d1100420816705000614807e0869b00028080229100192080302c5980007a07859c003adaf448001a06853c00240a196c007608020ab0183908060038610003208085d30028ac86884022ac017008144ad001a2480360804459014b708030,
  0x80025f08006b900bb1d00122de6e0003479f428002a080766f00087c8024080008b030c24802c0289dc001608002cf2f9418801a2d1b1c005a076b1000160818e210000cc802a084ea09000090801808023c5033d80827208e37c000a13e4c8009e02342c001208002810c7ad8805e0800bb912d5fc802c08e160500005c806a08044ab002640810a0808f5900feec808a0844c89000358836a080029505f994803208011c3031160801c087f89700007880021773c400520800373027f00801e08007e101d28c800804330c00300803c2900b284800410803c001e1f7130008aa25b140030380000350b734c0f808009490e3e1c802a0800e35001568807005326800140e5ff0001e18fd54002864cf8c007808001df080038b0217ed009808019cf00175480c60802cb307430882ec0daac001082a8e50004e2da224004208a26cd000030805c08005c99c3038800408000dfdb0690801a,
  0xace0300044081e76d00179880460800ffb131154823c07f8ec007608000ef080051702eba9002a08003d75427e48002080044f1c23a08018089fc2300007080040805f7b000408801e0822fbb0001ec803808018c707ef14800a080038f00943880380804025009968806a080016708001f710e3850078082a70f00012c81e81e883c011208008f900e7c0809c08000f1088f98829008004cd0f9b68801208009ad10bbe480dc05432400f20520480022332ea40074081645d00019c802e221820010222131c02648ab5ec00021271500006025cfc00222b4e80000208063c1003224801e0802add0457c08024081d50d0007a880340800529009870812e042fac003a08011a1004a40803e080077951ad84803a0830b3f00015080740ab718000c08066c5000b9080ee25767c002c6408a402e601bdb0022a11129c001608003d70546f0804a0dbb9c00a8081c44700055480b2080032b05c0588122,
  0x8011ab001f34802808049e501d88c800e4fa158000cce9b90001e146fcc003c09e73a30000148030019cf400a2080009d0800623032d99013e08315530001c480c408c2a1100009c8024087ab7300003c82fc088458300013c82e008000df024a2c8062bf2ff000a0279e7000840800f53002148808402bfe00042084105d0004bc80320824a8005e135b4c002a455e08000e08146f5002d5c80603cf38c006c08000a30c16b481c041a0b4003e0809e17001118800c512aa0004608002f9009dd4801ad0ade000040b6da8006203a6540028045174003c080077900228c802a08023e300be9880423956ac0002080050311c53080240800bf563a68880167879a4006e080079d0078a080e808b9bed000030807e0801a0308ba7c81766ce128055804eea8003a0800641136fec800c09789c0012080247f11236880540296a000380801acf100e708040,
  0x1f85000d008001010c94b0803c080e1830002e88032086e9f300016c80701a6e440014080064700fecc8028100009704e3fc80866c4eb0003c080e2fd00144880280ac63804f2080e4d3004464804e081b6a10000a880302df52800261a276c000c080009d08ef948012592e200006cb7e0c001217537000821b8e14004e33ab300020080015d352970800a069d1400080ad6ec00e408003f1021ac48082035fa000a40801db70008a880340801843005d9080a811eaa00030a66f80012e0800abd903eec826208002810be26080f0080c8570019808390085298500006080506d06c0004c080050b018858800e0822e79000224800608021e505500080520a7a15700000c806608005773d017080188989e0000208006f100431c80360a0185d000010804c0805bd50077888026027acc00360800fd33377608136041d3c00140249bc00a00808cb1003d14805c,
  0x21b4ac0040133df40044031454004808a0b4d00002c8054022f34009a0800a1f004f98801a08017e90356bc80160a5f7800020832e090007fc80520807c8b0009c0801208097eb00054c8026080019112f7f080160800d3d00b28c800814c42c000a080290500ff0080320812ea700049c80a2a4e8080484ad0fd000ea08098c3000bdc803c08043e100339c800c0809f610004d480380826dfb0008d4802a0b4e065000008807808010af0015288028080076104dec8804808017950027a8800808004b1051208806005c678005a0803cdd00ebc480160263b8005408000a71a85008014093028001808006cd00aa3880520809b630005648078080040f0823d480c808002ef6ff2d483b418abbc0070080ecbf0005648266a7eb100010080a72d000a5080080823be7000bc0800c0a3d6800180801cf90010d8806c0521e0001c074bf80018080077900a278806204f634002e09182f70000188254,
  0x802db30124848010080037300f0cc800e080018501ef2080300512c0001e080319902a224801208028bb0011e0806a02f6c4004e0802fed000510806209d9f40040080085d00408c801a0803ff1000668801c5fbd40007408001eb7bf418803a0800277089a24805009369401fed538a801929803840178356c04003e082993b0001288010083bd050000d8814a1451c4001893d5cc00560357e800824d994c00a22189a001ca08555df00031c800c0804789000a3c8046084ea0300007880e080d188009c1a1c1000340f1f08007803502800aa0878f4d0000d4808e0802285001ed880bc082c3270002f0800a0803c1102280c806e03cd000312080102510a15c81ae08006bb00a98080740810765000628800a080028108002e3007585001a17ca50001608003970baeac801ec59f28001208042dd02d83480620802dc500250080040803e77008e6881b60e18ac02a8,
  0x80006108001b1097351000e05569c000c0806f6501d95c801c672c9c0048080076d002ae48018173f94004408001bb08dc1c80a012891c00a80801069001284806e08002590091f0820208052190008dc8096aaf22000080bf5f000700800b6f01a79080141000151088be88010795c48001e0800d8b44111480b608100790016c081aa080254f022a4480900802ff500754c8064043434000208037ab05ba80803a2e563c00621587b8007c51f1b0005608018c100a8d4808a1d3ef0044408bee801840802c7700810080900d6c20002a560034006cca5edc0012027c9000020801a2300c2b4801c080568d00acbc80020201500084080bb1f0002188018026a38001608004d5101e2c80360815349000180802424c8b800140801163056ef080783ab56001300cb7c005ea0803b71009fdc80aea867f0003a188904001e0805dd3012de08002,
  0x2a390003087e010002c04e028005e088741300005480680b26540030080107b3d6814804601eb4000de0800c2f00690c80420800bfb1ae380802008329ef00064080580800067023070805a08006a300d2e4812c69da040276023a1800f6084f24000e11aaf0004220d05c00460805243000480808c058f28001201cc540094190d34037e08004a300eca0801a0ab644001e0892e6100005080220800191011ed48014079ab40006080236b037d4880121541e4006a06b4c0000e4ada9c002a08017d5290ef080540800b290b792880d61f560c00720801bf702dd38802692a8ec001c080094905d6cc8066151b4800080800fe9093d58809c08009896b4a0080c6083ec400e86120b4006e13dd08013e0845c350000f481d4082d0110007e480fc0807d4d0005ec82bc08006536ce99480065c6088003606e04c0066,
  0x57915c00c2080011501714080064fb374002408004bd19774c8022388e18006c03f210005c080085901c768801208006a30035b4803c08033cb00bf8c803a08002e71803a88032080275f01bdb48162b7ab20001e072df400f404f71c044608012af00e23081fe087e4df000034806c080c5fb0008d480403ef0c4001e08002bd361ce080c608002dd03c114803c062b8c004e080118d01680080540802b6f00c2288030080149f0048188024080da77001d708020083ca79000050807c46d238003c080947b0057008008aee7d000302f4d10001e357ab400543e91d4006c08053ef0002d4804e08020a1148c788004025d10001415aeb8001c08014b1001830804e083e1a90001a480fc080264b02298c817008001fd038af484b019ace4001804dbdc0004067e9c00140454dc0022019c980002082177f00036480100facbc0078080419304fd1c802a,
  0x2bd4f0003c09f2b800fe03879400b40801c33015a4c80400f4cbc0018080001fa2690c8006080955f00475880ec080329f0027208208080b8130002108078080017f167ca0800e01d9ec0052080795d0001e082de080130d000dcc806c08003012d8ccc80dc5c00c4003e0829e9900060880103d90c800720565ec033208002f900adf0801c02d1680012081544f00033c803208141830000d080060816f2d001844801208a542d0000808016080014b052374800601e16800260800d87003664802808068c5000ccc8050083043300013c800a085740d0000488018385398004208071d1001df480b098bab4000434f53c028e556d4003f07ea860003208006cd003a84800a0800827002c88803c0806caf0013b0802c08556eb00012880280412c80006080020b058fd48026cb55b000600bb550005408058f9001148804256b304001ed085f800761257e4000c,
  0x106a9400fe0802303004a98815c080003b082d90821c7edc2802c8083be090000d8800608008a5002184806608000d302e830c0121513140050081bb1d001acc80460818a2b001a40803c08000a71d1ac8808608a08790000a48030079f9c000a029e080002080769f00034c804208002650152c0802808001f3011490800e080974900028c819e175e8800468b953c00360f91e0001e02a5c400240801645000a5c80860802bfd04cb10803408028510035b8803602cba40072cafab801e81c26b80054087426f0000e0835a0802b27000a5480f6241ac00016755ae40012236730005408007f72cbc68804e14de94003e25afb000f604d2ac01da6b7490012001cb100016080c6eb00015c8030080636d0007bc800808027550084a4800a0eac60000c093fa8004a0800a7f7003f4804008177df0003e480e01a17fc0088036e1c002a,
  0x80384701b5bc801e08076210029908012080b3c50003bc800c094051b0000148004080a6c004208003e5065b088018a45c98000808003c70595588042af906c002a080425b00037080669b632c00343dccec010e10fec0002608007370031ac820408002dd2d488c80040803b53004df4806067100401dc080723b0003c482d60800029076ac080300800dab64882080040288a80032080b79500322c81420800cc77fbab080180801025027b40801a08000b5080016f0463c500ee032a9000060d5dec002405aa2c004ed85ac0008c0805035000c88802809eaa800300f09d8003e080026509f9bc801002078400cc45f1a4004e08065a1003228802a0803e810005f4803e0554480006080083f291d3c801c08018b902a29480680695bc00460d102800025a217c004c0805e0d018bdc804e0802f4101e480802a08043e70029f4806613d5e000740801b31001aa880ca,
  0x896685000020829e556074002c08079ab000434803408173110001ec809066b964018c0818c35000bdc81524cb6580012080089f0e2e6480406d550402ea0800d87007850801e2ad654002a0801085250340801008007270602a08014710438003408030b9001b3080c83e82800012019ff4001008009a3241aac8008035c6c00660818683000620801c49930800501b2bb800c40829033000c0080240812a37000a38819e41040c003e080051163b000805e080543701149c803608024fb04c7b881560800b5d26c6048152020c08005a1c4d5c00240367840018030f44001e832b20004003ff6002824e252c00180805e49010ca4804a678188006a08003c7018d7480ec0801af3105b24800409a5e4003c07acf4001442d6fc001016d16c00083a11ac0028a411d4036c0804b770045fc81e21f0798001e,
  0x9b5bc000634c2d800eaaea3d400600818a31000b6480180800373006bf4800e4bbd5801ae08001f301dae480e6083c6df0001a083a87220b001b008c49210000508198080004930e780814e08003a928649480064583e80002080771b00823c80044af06400960442200024054498002c518900003a1f758c0006080016f4168808018080b4650007b0807e0e0a540006b74578006e7f8094004e03f2b000e80800065cce400808c4c6c28000408007454bd8608020083705b0000a0800408055b7017898801808004cd44c1d8801a0956bc02da080008902d18081f460e8580208080061f0493f8802c05e2d0003ccc01b8000654c7c4009a0857ce90001c8804a080d1d7002aec801c021624004e08002576602d080380800c730312a080040804eaf015648806801f258002e01be94009001c44c001e5c2b300038,
  0x53cc000882eb6f0007a080570701e44c8084cd67540010081ad5900009c80cc08029830930fc803e0800d0102ec0080420804c0f02c344803c08069830009c4830a080a79500111080c2055934046808023530290a4802808015d71de14c803041007c0050082718d00009480160802861000d20802a0800fad118134800c080340f000b34801208024a1000b10801e1b651c002a216000000e0625dc0096080199900a7c8802a08074fb00373c803a08029a10468f0801e086a28500009c801e0804b25008ec88014cd333000160816dc5000ce4802a080008b1913d08012080017b1c5a5c808c0801a170053fc8034080e1cb00032481b80d75e401aa0a5a92300000882042948e0026808034bb059f1080a4c677c800466242ac00c60804e19014970803014979000660836c400260800647012bd880120801db3006fd4801e08d6783000068802e2eb5ac003208019b1077e7880bada44f40058,
  0x1141a400140b2a2c00180803551000ff4805a088b98002e080383504d91c803c08007cf005d2480b01a494c00520800265063cf0809ed6d83c01660295f801380800407019398809e09686c00b408001c105ab44813061314c022e0803f0d012228812008046b100694880de08029ab03e45480080809a1b00191c808438c6ec002a028930000c0a1188002e08041f90529a4800e2fd260001808010f343b9b08028a810e00038190a30001208185f9000e0c80a602e4400020080082711c380822808611bf00025082b80526400154080260b06a038801808240730001c880380588f8010e0801f4b001e04800a01f18800140800eef0013a080400800283317be0800664929c001e038e3800482000005954108803c1315500078d3b12000022ad754003c0807e79014b6c802a078d30002e08003475364fcc01802748c0062,
  0x2444800ba08603ad00007c802a0801a4d003a70804820c3e000c608004c7011314802a51c04000a60800bb90014c4806802df9400a608023b100c0d8839e028d9c038e080132d38610080600801583006540801e4bb964001408000b308001013352350016048630001a2b4dbc001e0b6cc000243569780030082d323000ad8804896d3e8001c080254b025410803c0813ea1001548805a01c7ac002a0823647000090806e01cfdc001c083b76100039c80060801fbb018ff0802a08270eb00030c800c08e8f1500006c801e0800a9300ec58808a08001250a08fc805a0806f7d0012c080500546a00016bb325400f808431f300006480a008006fb057c9c81709af15c006608000d30800265030729025c1f2120017c08001af016fb881da080247f00807480520800097080068302dc31005a08019b1016bfc805408003550060e48012086af0002a02846400620827d610000988028085d3f7000048802a,
  0x80019119a600810837b2b000224fc7f4009206f17801d2081fae90002f482103f49ec00080cd3ac003408becc005a3687a800300b77c8000208059030008a4805a08454d3000080800c09939800be080040f4b1f44809e08040bd01993080165d1644004226610000123b4d8c004a0b84f8004802def8012a08016bd01d15481be0224c8007e4cacec000639bde00022080076d002394c09c081956b000a148054083c88700009c817c0802479005ef481f01f1274010808002955b18ec801408006c501294c804201a108001c273db0009c8e510800180807207004f988002271064003a019ad000200802cdb04bf50808e0800557033d8c80142d9b0c001675ea60001802c7f000500de190001008011632e57b080260cb11ef00000480060f740800245170d0001e0804b6d0014fc804e,
  0x7ad640084080f6050015d480a011855400c6763c9804a608342f7000104800c08030e50005a4802a083a0c7000670801e08018d1002164802408006f76c442c801c08001d301356c803e0ddab80034404a3000b00e1e9000040ee578001208006a101d934801808000a3050bd48092a66fd00226080007108001193165b50002080023300d5e080160cb1840044bb35f4011a0853ae500005881780632b800de080029509b544848807672400060800649041d5080040800dd514cbc880120803995002c4c802a080195b008490807e9654cc00020803c6500a690800a08254d70000b480fe08000bf08002570521610012040994002a0832e4f0002988028052578005408205ff00081080de08000ef08005950191f5004a08000e30800679017c61001008001b1d9ddc08020985900001e0808bd9005eac8052263460003208393df00073c800a08008513e800880bc0802ec3001ed0806007f1b0024624ddbc0072,
  0x81580500032c80220800455030210802a0811bdf001f8c803608048f701f230800e0b72240046974d78006e0ac69c00280802597000a2c807e080004908000b3130fe100c00800e0906bee081e2029084002408052a50007ac8004b8718400561d8360000a0802e03000abc8048080a301008b74801806e28c002409a43400140ce5cc0072080010108001191e4389008a08022b7001a0c819844d0a400e47ca00c0010048d5c00241526c4008a1c1130010e04131c0018080069d1057bc8032080059f007040856a0800d81001e44811a08024f500da9880520b9364000609518dd00001880420811da70005348018109c74001808003c70937148048080085f033d2c800e08074b9001148800481e2b000fc1c8ee8006008020ef004a8880660988dcb00000c801a08007d31393d8804008003590800821004519016a688edc000433fdbc00067f4df0003208331330000c480d8,
  0x8000c108001af0b2d4900b203bf4c009e080040708004450068a9000c01e82002aa080006d08000a306c81d00c8082ebdd00005c80d8080569b000ac48232080018d08007ed00e539011a0875055000054801e43ddd8002408011e7002e5080721f45d400061363800024022f680068058078001e5ac37c002a022fd80012060a940046080e9950002b88020418d68008e080a4b900015c80082142ec001e080002908000711f0b8101ec08021f10389d8800c02aeb0007808038a700086080760dbe6400bc12dc8400fc05347c03180824acd00016481c808003a108004bd00878d001c08126ad00177c802408176930014ac8108080710501e3cc802a08000bf17b5608002080574700151c801008d97a500006c803c081d57500009c80244d5614004201e528003009e2dd90000188090080c1e70006d8804e08090c5002c4c80140802b9900080c80960eff3800160883a5300015c8066739110000616f5e40008,
  0x1aa78002c044ab000060802735002524800a08bd10003eb2c94c0030080917b0002b4804201e290029404e8980382acfa7c01e2268280003a08000f1080011b02af55002409f65ef00000c8018cca47c0020409954003006327400c60808bdb004da8800c0831e1f000290806001fff00010080077918eb50803c80e33800620806e450031e4801008301c000c104eec008c080e1830001cc80540805e57003974807e080810d016e4080b22f9c04000c27917403de2db388026008001f702049880d60801d3503cb4c801201c908000c0803b1b0016e0803808017c9008ef0806086adf0001e08534f100002c8136378f1800ce08fa77d000014801208142bb001cd8804008113950001f8801401cfa0002a0800a8b01040c801c020eec006c1cfee4002c080f5030041cc801808018a706ebfc801846c8c4000a080008308001330ad851008c,
  0x1e465c00061f77f0000c0800727032e68806c0800d8b01824080025a57ec00461cea5000060804e8b007e84805008051a100e8dc802a08057a1003250801c5cfc2800061aa4a4003c08066f5004a94801408e5e9b00002c800a5f6e0800720aa07c002c080cc6100220c803abfa2e8002a172284008a0801b6501f0e080985730d00042313eec00dc08095ad001a1c800c0879a7d00012c801e0800f5b208aa0803008001cf016e008048022dd0002c0a05d1500000881320e3cec012a08364670000608240080189b00b8e080540821e802fa080bd41008304800c25a5ec00120800065454728802c58aef0002e0801727001284805a080da0b0001e080c61c6ecc002cd8ca1c008e08000e5057060800e44030c00ae0800a7b019fa8803a0857f91000294808009500c00180802d3b000e3c801208006c51451e08030080089b740300800a0800101cd220480d2,
  0x99d9c00540802135005134801008037750016a48026079240004c385ae8000c0800029081330801e08036bb0041dc8012174750002a0800305048fe4802a058758001a78db7c00603bf6a4002871789401a403efac006e08003d702cfe0805808197c90008d0809801ef4003be019ecc018c080aa5700149480425f1558004408593e10002208046044f1c01d40875a7500003c8066080e2c9001ce080140803071027de8802a0800ae51f36248012ae1b8000482178d0001c0800287007d8880380a6a9800360dc33c002e0b3280001a0803cd104408c80720282e800541229c0006408000df2d54a8815c2a8dc0004a3df91c00060805945007c6084b02e5a40000468389800620864d51000034803408005d51dc574802603374003b40801e0700098880a2080d4ab0010c48028080fa2500018c801e3dde380066,
  0x922d6d000014827a0b5ce000b467abf8006c080019109ab608062080026504e4e480281d5fec0012022278000208036530274348076040d28003808060df021008807e08008dd011134800a08007370ee368803c082d6890003c0804e080206900177c803208000e9080015101e1c1003c08032f30075c880360800c898081ec802a080040708004fd0088490006d8a57c00343bddd4004408000970989cc81420800a7500ac9880c627f81c008008067910029b48028080230900789c80180803b7100c93c83ea080033b02d9a882765f792400140f568400120800dab062590809c03e25800460801b910090e4805601e380006c02b19801420b982c006e90b7b800881137a800083856b800cc01eef000126bc4ac003c9f00c4003402103c0048083029f00009c800801f394006408002a50aefe480d20800f53067080822408144910000c8835a06574400d8,
  0x123edc003e029f0803000abfb803420801d350051dc81860ed7a8001c125400001e122b14001e0800f6b0e7b28803008000490ae2b8801208005d50033b4807e5860c800081757a800100804285037638806008027b3001db880080298e8004c06d170002408002810e61d8802c0845f0000408f246b0000188026b5b04400580a1a81700000c80b008245dd00011c80300807d8d009f64821a0803df30136c880cc0800a4900f24080440837d27000088806609a1cc001c029ebc012c080026b0181bc8024080552b000bac800c062304004e0813ef1000360803e3d645400540807a690062b4806c0ad2cc020808039cd0070148044a91c44001e2a7ab0000c6bc9c8030c08001990251608184080006b08005fb045df9000c0802ccf089c408014085e28002408f556f0000108006a76644005e091da8d00001880184345080008080e1bf0059d8805a,
  0x627300048080003b076f20819a0394f401120e1cd8008a0a86cc006208000e508001251233b10082080d1bd006aa480f008001c9035a84803208002a504b938801e08006fd05bc0c801c083f17500006c8054082ccbf0003548002080245f00aa68806c08ff90000608003d1080095f003e0d0066080332f000a28805e08039b3000bac831a37a3f8006019f268003c080015d080016f01f251000408013af00dde880147c3880004c0800755002d188008081d34b0006888118083941f0002b880aa7028fc01c2080154902e21083780231e0000a18467400184541dc002c0809395007b7c801e0817c6b000238801008052a5016578804e0800dcd25599c801e080006105cc70806c080024b2dd188801e072b64002c01f5ec01c6080091d006b88810a0800dc92402bc818018337c00280804445042fe4800608012970526c8800e413be4003cb545c400160323e8003608109e700426c807e080157f032280801e,
  0xacad7c01420800a21008ac0815c08b158024e0b59f400a60801625001ce0803010adc0006e0800335145a6c8028080059302d78c8096080141b0038888012401a3c005403d07400cc0800b1bbe29248032d8a76000d80830af30006508054a4ea680016080013d7757f4800c0801e2b01bfcc8002160700009c080058108005f3005fc900401d05680014080e8eb0050e0805401d278003445b91000664a6ff4001451fb140546a7435002820803865006fd4801c0800a6100ed9c802009d58c0022281d90000208071d10134fc808208007091a92f880a80ee518000208005510c6f348052067230005a11b97400121901b80026082d0610000a4800a08001bb00abd8800c027d80001808004a9080062f004ad10074063b78000a080151f290c34805a0f01e0002a080d58b00042c825a276c2800d011e4e8001a275b04000a,
  0x8003371476c0802653a73400240800359307ed4800a160368001401c130006487d6f8001808006650238f8803e0859e40096a2689000280800fd9013b00811603138400360801f97001408803490f000009e2e478c002a0802a8900b3308012081e8ad00158c81180f1b9c063c08126ef00024c8132080183703b040804e042b7c0008d836dc002232c73000080800029095bc080120800469bff914801e0ac7600108d9f870007c0811b81000318800e049834000a080d8cd000fd880120803cf1000e4c80087452bc002a047fe000540800f0d02d7b8809608051a30004cc806a01cea800020800bb78f4eec800c0801393001f9c80460d119000384ec4600018535f90005a08344c300057480460801ac9001050804407ceb8001c4f64100002080170905aa0c8024a43b2400ca450ab002002af9500006,
  0x809ce300b98c801e0800cb9064280800c08006cd0ca528803a489b1c001e08be85b00007880200dbb080076d451ac00360816b410007e08018081047b0005708048080df850001e08020080011b08002dd010fa1005874f3100014081831f00269880580803925030a388036080042d24cd748014a5394c03a80a862c01f003c77402ea080001d18e2008142080085d0431f48002a385d8000a0c6564000ed37c4800ac080009516b57080120805ed900161480741a7cac00180800151080019100ca4d003c080047f00bb54803414b9140012455c70002a3a9cec000e0325400006a20ddc00180ed0d4007601b768005690caac0004080005306173480c8b3f6d4013e08025270f6c98801c0801e0b020e2083f602f07c03f2acf75000340cddb800260d063c00a8080072700841c80040800edb061adc80181e086400241563cc0006,
  0x820d67000c0c8042227670001a0801273001384804008000c1196fd4801432c7d4004802edec004e03309804380b5c180090211378039608a0d4005e4da5100050046f1000360800a99011bcc80224634a000246900d8004208005512337e48030043854004e080524b015888800c02a180002a01c464001e1ed17000800801b7f0514108070d8bc700050085d30002e08004a9136e9c806e086f92b0001188004697c5000d8080172300ac8080321064a4009610919006b201cdc40006080010d8ed280804e085337100009c801a044e90005e3b7d4401a0d5428c0012080189b059c50802a08005175e947480420ca918000a0af6a400200802a250037f48010ceb95c001e080019108001a30538c9003c0df410002a087b0400a241b188007408024bb00adf08004081b4d90001c88026,
  0x8042cb0018888034080139103bcd0801a09a654004c4f55dc001e749928001a080131909725c803a31e300000e51a04c002808054fd007b9c8014079e5c001c08045c7000dd4801e0814dbf0005288030042fd8002c08005fb02f54080be08122350000fc800c08000e5032f948008080179f002d7c803c02822c00f6023908000a0801e3d005cdc804808000bf01fcd48020081728100041c8042080026900e05080c4080013d097db882c640855c05a4080046300ec94800647c418000604421400020801af30565d880100801607136368800e331f64000a0a45c8005a084155d00036c8006085aa3900004880660c1e6c00440526040022022170000c080b07b001b4880240811461004bf0805c240f88001ec92f54006c0802db5004f24801628e4f8001203bfc400200806faf006ebc800618e6a80070080260502eba880081d0a080022,
  0x12f6240002d27e98001018d278000202641c003608005813767f8801809dd06d000008808208012d102a05484620801777001e0081ec080782500805880300801a8700160880801328a800b8759d68006608001bb03201c8062082b5b50008d8806a08098870001bc8038227da4001e0800b650a3d48801e37b9c4007e10f27000160b7fe4006204c5e0005404ddf8001008000bf54e0e880682114a8005a0863f230000d48042086da7d000050802208003fd02576480560814d0b0004608012080276d02299c804c0800c4100276c82c0080470502c5f480520806b95007f8080c60802527000f6c801408002b301a32c8082080151f005bc880ea08506830002dc804201b93000382a6a00006c08170e1002b28800c684f10003a148cbc0038345df4000c10cbc4012a080010f04e6c080b626c65402760ab1a804c2080926b000674804c042c24001a,
  0x800e591e2a20804e08003d1c49484800c08026c001e08000675b7ab081000807a5f0004b080140936157000028801c08000471615b0802a08006790151bc809608007eb0258f0826c5a147802d4088f22500003083080825f07000140801c1c2ee8000608015c102b53c802608052430160f0800c08a3be500005880240596f0004608b164004a0815d1b000170817a09e134000c09776c001e08019ab002168805808058d5004d28802a08043cf0004bc80122fba4000120802ff9010b6c801e0409200026080083301bd9c8016080036d01a38881d60801ec105380480820800a1f00bdd8803005df18008c1b6040013c08072a301111880f816a6d800d04b90d80216041664032a8d4128004a0800a39008a4c800a02e41000742d42c8003a08104290008f4800204c0f0005808010fd0952808050080580f02fba08006050aac003c50024c00240804751008b0c80c4,
  0x8e0280048080429d00c9b8800c08026810196708058080143b0faaa080260a3d9c003c0888de90000748006080af8b000d108006082a91f0003ac803a0d0fb00060080de6d004cb080780280e000a407ca78002441de9000640810c4b001ea8804201caac001208071630011a0800e857e0c000a220ad0002a603a5c00560cc6500066084c2ad0000d4800603500801ba0d99a402a60ecf58001808015290ba7688020081dd7700014880420800047080017b063bb50022115aa000c832dd300040080be2700021082d00809d2d000570813204b144010a02f3c8001e1f949c000c01d1d40048080854f0043ac800a08083d700ae00803826737000780804ccd013e20803c2970980034081b60b0000c0801208001f719d304806c0800a93005f4c800e1c7ee80012080556302ee8c804808001cd08002f901e555000608cbd80006ac9ae4001e,
  0x716340006080594b0043508018080079d1104c0804e080026b9dbd2c801208054c5005e80801a08012b5005eb480720815f3d000428800a08009fdcf333c80380802c0f000b6c800a0800b1b0020108036080193103b67c803e1fa608000a08012cd000bf48026050818000408023ad011e80807e3ec784018c0fc1bc02b208041803120800071080010f175c8d0032080013901a680810e45a5c40036081fa35000088807c080017f080086900cf0100cc0804b490310c8801a08466b100005c802e0800313033138804208005090079a480022f59f00060090c663000010809c02498800180913f4d000038800a080050b0295ec801e063bb800140800061080051b03ca31003404ef4800121807bc0014115f0c0048080a0f300233c801e1c237000a80802e5b0009a082e601d39400e005987c00066609b80028080095f0106f88002104894007e15eb58003608118bb00145c837c080cb05000a2c800e,
  0x8001a3016478802e080238301722c80020849de70000c8802208001fd009c9c801e08007133e9e9880260504dc00120817585001978802216b0b400060801d710ce298801e08044830033cc80c8876be4022608002f902c4c082c0087c4001cc09964802e2096dbc0038056f6c004c08043930035dc802c263a7400365d5d58005a275084001008068ed00027c800ca5684c00685532ac007e01f360001e0800ad98e150c803a2ceef000062aef6400063e5f08006c08001994763408038080147104c430802e0b2fd4006e0212c800400808d370003d8801e0800ceb7306d480080857c3b00007c8016080010d0191a080260817e57000304806466d2b4026c080da1d0063d4825e08034910029388054061450051c0803aa90010188028082ca0500007880120800757038fdc800c0800493008bec800c0801271001e0c80260801a2f1d6f7880124150340004,
  0x801ee3098118802c0800af306d8a0807c0ba1380056080a243001244808408030d1010f7c824608efd83000038806409c42000485cb9b000780808ed30068a0806e6bd96400be052db8001808001f30738a8806608004633b444480b6088fec3000020804e5259f40046d048c8005a0de7ec0014080183b070bd4801601c7d0000699b4cc00420804c99000ae0809e0800713007f7c804c0811d250000cc805c035d2c006608021dd010aa880100810e470007988024082b2f7000120800608038cf00099c807a080028701232082c2045a44000e0801a23005fc085e801ce50000a08014a10430a4800e080039705534080040802b3d01c8a8803802340800160802443037dac803e08008c3002aa0802408028df03140880220800f4704e1a4800c1d1b94004401a9cc003a08000b5070800800c082f74300073880560800dd5002dec802e08000df10f7a080300813ed3000180809882f210006c,
  0x8139910000f083bad72b9c018c3304140020083598d000484800622f64800a08193d800d402fd50001240913c002208004e121cdc880261f5c5c001205d93800040bd3900038080016182fee080240996980004422910003e082135b00058c809002551400060802ea3000b68803c0862399000190808208274f90004ec81e808099850005fc80f034908400220808baf000f48806008b9be7000018801e10eaa4003808004eb12598481620f13b80010737f88001a01d614004801c61c002e6263e800020662ec00220801d4101a4c080720fc2dc029005c074027c08c481900001480dc08000e308002410b5915004e080b381009570807a5924b40028080071f697b0c803008001b11a5e0c803c156aec001892850c003e09caddd00000880060805b97002b0c8034b1a86c00663324480026080028101475c8052,
  0xea14c0132080082301ed2880d601b26400240c4efc00140801ad7128a34803654d5a000280801357011b5080262a5b840004053d8400260805117006710803a080013d1c659c801e08007ed2dc6c0801e088154d00003c805c045d64001c080152900b34c803c137e8c000e100001f2d2380802890f45000140252f8002457bd400160458a0000200805789000a40812660fecc001808047710061248744080013736a3dc80127f47980072144ecc002ec34308003c080166f29112080027fc1cc0088080366d00086480020800515948ec8801204f78c0018026b64002a080099b114e20804c142e1800360803001013e54801811331c00069986a0001a0805bf3003aac80be640b900036532d7c001208000c706f66080b401aa78009c0800049042f008048080033d3d77f0808c0805903000cf88214080dc990078308120,
  0x27d4f4004e0805a4d0002a0802c0800a6300bed8800c080adf500031080f0ca7090013c0515b8001e0800ce505ce2c805a0800f07062958800208007bb0046e4812a04c770002c84135800b8053a1803064707240008081270700058c806403a8cc00e61da6c8003008061c901d938816c080134f1aeb6081ce06af8c000e8935b8001e080162504322c801008005ad0238ec8074082ca67000bcc802808001cf080049d0095c5005407a1cc001408007091da9f480d6080042733e088801408044c900e4b080240800a5721a6288012080504702284c80061bac4800160805e73001d4c80360373e0001e0e5d3400180800107a3110c803e081c843000f28804e08037f302dd948084080454900035c803c0801b25001f7c8018080307d00892480224ba9f8000208002772aabd4800c080184d055de480c6050f00030c0430580502c1f98c0006080010f080032b08c8c9007e08895c0008,
  0x80296f00064880800829b690002a8803606929c001008012df009114800e08006d30038f08058080b03f000300805c09d7367000008800a08000c1058eb4800e0a8a42500000880840800a1f0091f080762cc49c002c6f25f401020802ac50c1b38800408001850561c080240800e9b053d1880900801b23123a988012080152b2441c480140279ec002a08017d5006758803008085eb00bf7882820800083080098901f2a500960ae0b8003a0fe58c001e08002e3022bd88060080a907001a28802a0809881000b04803c081d7a10002948018080063d01c6a480860804f6700d9108442085a90500014480020809b35002738804608004fd014c948014080534101282c8016a2ae78000c0815ddf00099080060807f870008ac803c028b54002601e9a001ba0ea63c000c080009d031d7c80440ffe74002a0804b59010b88801c0802653015540800c080015104db3881c802011800ea08226450006b48008088e6400a808018fd0058dc8034,
  0x80357700f030809c6fab48001e0b9ff4009802c524001631446000f2316414004c6518640008080069d0088648028054384003c0800dc700da7c807804344c01f40517f400a608000f1238b7881980802635001008805c08000fb015c408012074b84002a0819d2900009881120800251015cb4803e22ebd8003401a940001e13d574002a080151f015b1080620d88a404680801edd1026c4809a0802b4b0047e880060800101080011910d575004802472c00060884a510000c080500801a4d0f1ee080fc056b58006c0801d09059930806007793001500800455057a3080222628b4003003c69c011ad376b8015e0813ea1002894803a0b5b1800c0080074b22537880320800f47006224801c13a8ec00260800049080019104150100160800ef92549c480064a93280018080079f08b3688048100002f0b497880545957a0001464550804f0,
  0x9be2c000255f508024c06e300006c080100f020698801c0807bf1010f5080a20823e21000ce4812e08005b38778108228080042d13b40081506041e0003008001332731008082082710100042c80ae714f60000c0800e5769cca880721552740036d58448003060a428001e0802f450005dc80301384ec0014080016109ced4800a0800f1700240080de08014d500765c8012080051b088aa0801eaaa27c00020800ddb3d63a0807c0e85d8007e864444000e08000c501255080ea35de5c01321a1428015a084ef4000e0800c8300cae88210c82268003a03e5440084080029508002a504299d00309c7674002c080019900ed3480100800581007a9480ea703f80001a08003970f643c803c604c6c00340800d032b5a2c804208019490008b8805001aea8000c08a23bf0000508432081c9f70000c480040800e170214d4808c78695c002806321c0036,
  0x7a40f4002808001eb080025701c765009806d2ac00b408077d500147481d40802795094214830008003fd0e3e84800a0802573004590805a02d71400420800f5b10f5a88018b080f80090080143b0039788032081c00100022c80300802d4301f1e4803606e128007c0858b0500018080360daba4006c0d3a04009008013ed0035c4804e0b3b8000240816ef5000318806e08043cf04c2148040055854000c0f3c0c0032357ca0001c019968003e08007bb05ae8c801c08005991a42ac800208011450073708094080010700d8d88080065a6801ea080063d39743481760806da5001028801c0800301020eb0809c0b6598023c0a5320002208012b90b3454801a1b4568005e04f53c00121c02d8003803cb08005e02d264011a1da318002c0801f9700769080e20800fe9099c5480260805aa300218080fc054338000401a280000c08000430778f88066,
  0x37a074002208035b701f1a080da080027701519481ae01d790025a0b6794038e1b3240000c0cf588000e030424008439fb0c005429851c000607f8500048054bc0006c05b658001c081b10000c035c28007805b608006c08f87bb0000308048080f99d0012c0804e0801bd905ab34800c0803fad01dc7c80080c45fd500000480160800d3d0024908062080a5df001d3c8082100998025e080635f002e7486a83e7ad400540d425c003208196ed00101080300800a57001f90801e0803e3305adac803029715400060800aed0133e8801e0802467000d9c80d201ca08002208021f50e037c80180804e1d00615c80300800dab013d1c800e08000ad08001a5041739002ed64c6400c60802fcf0716d080180800647008880809e3de44c0016080775f00c708803c08183b9000120803808007b505a250806a080563901017c8080084b05300013c826a9adaf8005a,
  0x801e2b0534ac82f80803d3f0009cc821208432730000708100b2b8d0004808484000a20801ca301d2ec800e37fba0002a0897b3b00008c803403fc54003e0803bb9005c988012034a2c002808005e75c7e4c805608059e9000628802e48c14400560808f9f00050081200800827586f40811208008e9013aac805002d92c00160282f0001808012b3003c608006cd3824003809841b300001480222dcd20000e0803eff04582480820800257010ec080b6638c24043808011fb06e014819e08252130009f880e4020ae0002808001eb5896b080420b595c0084153ccc00261662e800040800fb5001dd0804208a846900009c801a0806c590033988024080062b139570800a084e7a30001a4801808cecff000024808c080011b080022d014f8500220807195000450802a01ad9c0012080017f080033b00c409004208350510006fc8054080a397000cb480720827373000468802a0800955001a4c8042080001d080014bc99e110026,
  0x80ca9d0001a4800cbac1a4003c08125cb002a3c803c1a59a4000c08016d30027fc8054080083f0503dc80b40806ef30003b480b6080073702f64880724e256c00960838d8f0003b88010020f5800120808885000264803c020e74000608000e52d1bc0809003bee0002008013d90424a08034ac4a4800440894fa9000050800a08000c5c02d6c80d2080075542961880e6080061f03d00481bc04f324054034ed84000434c79400060800133080017b0809a100780800095080010d924811000c067ae8002a0812ddf000114801e0e2c380024428700007a080146b0a46b48066080074f00fa408084082d1ff00005880826ca014007208041f30137d0800c082f447000078802008017cb00aa68800608004430b6c54801808002f507f2a48024080439300fb8480400801fb5004cd48056080026b08002bd0152c9000a37bc6c000e0800d6900522882ee08001cd08006850095e50058068484000c94c344003011aef40158,
  0x8000590800239039a81000201b2540010080321d0020c4805c08005f30158ec80583f342c00ec036f5c0022aaedb8002a0805539013434808c4e9ae40052080038f1d3c28823a083ded300027c83da0db260004202b5c4019806a034001210ab58000c0804511001a30800608079cd000a6c80641629cc001e0224a0002c23f128009408001af202ce0805aa89e0400b4080007f078b048036097968001e084fba30000fc80800807dbd000b14804801c93c005ec2fe5000f208132af002c24814e0809a8b0006f0804a31b9bc00460a7550000c0800f95248358800808091ed000b08838802de2800620800a63006e8c844a083846b0002208016080254f0107348020032eb4001c027ccc00022930f8002e0bfa24003808012b301b0dc802e080022d01f1d0800c080064d626fe8803e4025bc026a01d57800243477a00016,
  0x802653000c9c800698aa08000e50f8e400220a84380020bf132800580801ec7015a38814c08000e909db7084ce05288c01020800407018730801008006bb0285308030080184d000b10803008179f50004b0802cc72e38002201fe84001e0805e270017b8802a08040310005dc801408013f3099944807c1681ec004a1bd9f000b80800a750aba2080440801b9d16d848800c080092b0165408028091427b00003080c0189e70005a080177702889c80aa5e8ce8000621e404007808002339ba80c801c24ab54001428825400be0e8110016e0803e7700062480245fa47405de01f870002e081f9b500017480aa05020000182a1190000c08007450dd948802e0805f09000fb4808c05dc8c00720804729040ee0804203a3040036031af0000407dbf80036080036d014b4480120800a67009b288020081d8bd00141880102425f800fc,
  0x48be400180cf764000a085038f000180800808004fd6961d0804e035d14002805a00c001e08092ad000d38805008504550000388022080154102910c80240a212c00ea0809af7000858802696c5bc00a07358ac00120fa0f8002a08069490071ac8026166508006411487001c20800f4f016c2c8408080025900828c801235a0d8000e264be4003c08008a50d52ec8196080004908005930347e900860800851005ca480820805dd300d33880c008173d50000a8800e080253d014fe4801e080ae8b0007108024a45e58002256fea4003208178790003e0801660aeb401ce2072e800080850e69000208804808001b70a9228801c080010d08001c907e54100680cd93000360c492ff000004802846373400200bfd74003c08035b7008b24804808026cb03cd2480d0036204000808003f1035fb4804c0802329002a0c80a40976f401e008e8f400fc084e4c900017c8040,
  0x927310009c080ea6d0013a8800a61476c001817100c002401a364000e0800e8f17d4308016080814300039c801e3f4218001e9bff04000608005650e04c080140800c7701aab880b413795000de08036110043cc802e03b4a8000e0801d23000934812a08001a5092ec8823408029e901134082ee3cf51c0054080013308001cd0256a50042080023b086e68801203ec9402580808ce300053480801800011c880348022080001f1e1b6080081f691000300810ab700113080480801a2d170ba08012022aec004608a57000080678a00034591618003c06d3800020080009d0f19c0800c46b90800901279e800660802b3300062c8120040714002a057d7800b40a2bc002700877bf10000208300080017b0a16608034080565f01b1c880ae09d08c00540800133080037702e0ed00660800fb3001788800823c5e8003408003a1003db080060dd43c0170,
  0x10000130c10b080481960e0002c08049030007e880c60800a63010724814a080094d01a72883b21b660c01b802ab8c0046113ce80002030a34001e0800a31013808800a3d962c005a0918c00014080562302073880160200f400f0046cd400243b81dc00500809c970076dc802408094630013fc8102100006708000710a6fa90058085422d00034882760800305343974819a01b14800160709ec00480800bb7006bf480420741a8004804fc98000801a3d8000c093510300001080760272f400022bf0a0007808230f9000950806008003dfc82430809a2aadf402a608002091c2e108126081d6470008f4803808020ed0354bc80960509d8005410d120001c0800581399eb88008080098f0214a8801e0808f5300044c8012080bf870016b880a6079a34017c080020b00930482704e379c0066080071f15f748803601e5a400460805a7f00cdb08080,
  0x8025cf00330c802c086111d00002c80160800251701160801e1c1a24002a03a290001e08009f78ec224809c0800443003594803608000c108004a9045ed100320823c6b0000d4806608091130001c0809a08000e50461348186081fb6500030080568317dc000608216230001b8805808002930668b880ae095f9fd00000c808c0801237005c2c8016080015d021ca882360802629003d04830c09972bd000014820a052d6000100800805005340802a080030100a44c800205d6c80012080062b31243c80460800761005d488054bf92b00006180000508000a7589be500620805507006ec0801606cda4009003576c001e0919e010000188062a896f4002e3422e800b64a225c00d6215a000006080f77300021c80120800e7d1f341080140800f95066098804c0842d000080bff00002ea7981400360276a8003e08d5b9b00007c804e92bae0007008010f31bb4c0802605230c003a080016701f68080a8,
  0x8046090007e48004112d0400080810a41000e548034080041b09da048012078df8006c08005d528311080020808bdb01189c806a4b928800600803c01000a688008996d48004c026f10002c0c1268000a08003015a24e480327015a0001e0801565234bfc801e08197690002d8800a0557340024124f5c00cc0d93ec031208041770114f0830e93f18400464bc558000e08009e348ebc480120807a69010eb8803a08048cd00128480182d09fc003c0802983004404800e7bdd30001e17b93c002e08090c5007338803c9f2be00056080042d25ba34805442ecec001ca4c36400960803029006348800c0800a31003ab0802601a4ec01ce08000470385a880f60843fa500008c8084080188f003b0c80b4080071303317c801c165abc012e08425c3000098858e1adfa4001819b67c0042096fb8005874842800242538f00006,
  0x5a30001b802c170022c75be98015008004270056b880020806553000524801279397000f4082f12b0000d8801248cb340002080034703d52080120c4625d000004802a080064713e8488042121024000a0801675003930800208006c5007214802e1652d0000c0314e8002c080c56f000580805438ac88001e0670dc00660be0f0007608002f901704c834402d1e401a208012fd1be59880240963a33000030827c08029d50012d8816808b59610000488032d799cc001008009353140ac80b60758d8002818c55800b4019f200014712d78003a07df64003c0800071062cdc80180fea0c000e08004a9016900804208067bd00b4c48024b656ac00480197b4003012b8e40016080032902dc4880b0083285b0006f8861e08039dd0281fc8078dc033c02161254a000dc04cb780014db928000040800f0702d5588026,
  0x1c6f5c000c1afff4001208004b10ab6008006080052f3461648006991c68000c0804613001650800635298c00241800007431394803608000fb01827080145d90680028b0635800320299d4004608006ad0403688066080994900468c8026142c30004008045ad000450805608178250001648034037974008002915c008464e7cc004e0807e4100aa4880228a171c0134080305b0201d48712033798005a080099b009aec8044020aa400064c0640001c0803a51000b88803e083e5150001248004082243f0000cc802a080098559f79080080800c6100a8e0802a08377e700008c80660800a6f06620080b4764cf800600809631001bc880460848a3300005480209a4f5c0028080160f11727c802c037a2c00760816ec10014e8801e08123d3002e74801a07946800101f0c38008a8fedf400c00802737019f4481c86e5d3401ce080029342c6a88114,
  0x8855d0009c0800509165498804201cf5c0008082d43900041c800aaf4bb00006080120d068c4c805009e65c0010080001f0a008c800e53d6b8004c0336300026459514043208003296ee180840e065cd4001c0859bf300009c80483c85d4000c3b66dc001e0345d80030080065b007878801e02b2b4000e021010004c080b107000258801448fe90000c45156800e80805b4b00ba788024021660002a08030a30a31f480020801afb000ab8804604a6c40054080033b022644801a2675e000cc80fa28007e1800017b0b69c8082080003b071e38c0120802f05033bdc82240b1f4402b22dd68802ac080017f00af60802413fb2800402abf58008a095c1c00304691dc005a0804f2d00f870805c0800239080051b00ee890064080085f00273080300801b050b487080180800955007b60801e081d2ff00060c804a15c590000a,
  0x800d0f1e1b48805a081452b0002048108ba2cf4001e214cf8005c06b510007e0de2ec01420f6c300300080003b08000fbb28631000e043ffc001e0805921002348800a06be8c001a0dbb50003c08001330189988046b7f444000e0846f3f00025080f4969018029407cc2001080800b292d6ed08032080345500b5c48030080006505f47480a00804061019a648018080430f012d44802c080142f00235480525b3ce0003edad514001e0818fdf001f88804e6a758400120800709775568801808018fd1c287880460800209070bb48026081027d002260801c0816d8000e0801381016e64801e72e3b00460080c197000c9081021c62cc020608035c3008ec0800c08017ff0e96d8803a2c100c003e9d1098003a08bc74004810e99c001433b2c400460803b11046c8080da077a64006408001bb08005d100984d00c208507ef000380816e07960c000a,
  0x8000670951fc803802c6bc00ca21f4f80036045a5c003608004490035d0803e083937900053c80b208225eb00033080b6080b7d10024f481b628a3a8009a249d74005c08180110007c482160802cdb0042a0805e40902c000608009eb004c3880421a6a540074099b47f000014807008012b32dd38c80305d959400a202e488005c02dd900030048f100064107118004208005c9027a5c8060180fe400260802f4d000a58803a0804831004e8480b60841880076080244d01cee482060800c9100592083120801639000c2c800649df900066080189b0022fc800a08000a7027cf0803008069df0002d080440800257009e78801608000ad033b9480cc08149c5000abc804408954c03ea042698000408000e3d2f6c080020e428c00160800e75076ad08002080061f00272c8022037188006008001b105605880380800c3100345880340804115002bb0800c08003df00ed788018,
  0x802a2f009598825865a3e802fa088003f0000dc805a08030d7021d408028276690003c081c91f000e888036082192f0002c4801e4c9ad00032080ed11000c04803a6ebd580006080eb9d00132c80360802b6905ce80800cab08e80032080283d0008cc80060803f91038ba8800474457000a40771080040b9d3a8006c080546b000c30806808002e300f08081cc2f899800801df078003a081b97d0004ec80a8081d8eb000c24800c8d507c004a035038006005d72802101fb388002e08001330800137020965001809c19ab00000c8084081745f0000b48044080179b0153d480640e40e4002a080b8b7007da080780802635008070804a0806b5f0007fc8180083247f0003a4829a084318100003881b60806c290003948016081b5c300027080120d0f740012080f69b004e48802a080033704ee04802408017cb009b34800e71cbd000ee0800949026dcc809808000bf0a7a4c80de424d1801de,
  0x2cd69c050608004b10db718824615e18c002a080014b0148b8801c0205e000022a4aec0010032064002a7a7648000877e048004008000c1035b988018080042551f8e8800209147400b8099dd400360935e5f0000188060080b2bd00145880501e3b180010a8a278000ea4e3b400100800355005a3c803e0ffc10004607c6d400783747b4000c0834b830000848014073d6c027c08eae402020d04e805362487dc0018566c8400460d041000320963f4003a082c8430005288002080007102041c8076080597500142880ae0800373317334801e08010bb0286b0802c032cd800040804be30072f0802008000c104b1d0802e48510c00320801b91073a5080760801e01049bfc800c06282c004e08003c7003c30807439bfc800b40ddbc0009c0889ba5000118805e080028d0f6f3c82180802e2d005c6c8102,
  0x8003fb1e3818803408002590280b0805a0805ad3012dec807a08000c10255c880c40a55a000900800d2b009e4083980cf310004e08013eb0012a480160800f950294d880120b765400ce08004690287488004080038b010080801a0426ec00401e8a54000808001b102b96c806401ad9c003608205af0008288044080010f027400803c28ea580016502c8c0056019c300460080050b002c10806e080028101a7d4801e50b978001203ff6400220825300048080098f08e3e0803c106848006e890af402f4080017b00995c80cc08020a10006d4802e08085eb0096f0800e124f7c00280864cc0024a1b56c00622c4ec80022300c24006e1b6ff8003402ac30002608023f90019c4801e050428000a08131950008dc80485a06e4001a3ea490005208f11cf00002480140805dfd0002b4801c0e2be4009608000250e4de080ae,
  0x8008590046b88154080002f08000471173c104161afe1c015a0808e000120ca464006808003550a255c808a0800481197a088034d86150001e0a8053500000c803c241f140002779918000a030dec001208000ef023d0080480800a7f0756f0815e0c0d4c000608017d5004538800c08016b51a3590802a1b9c2c00220801d9f00625880660806421004e0c805c0828387000134827cbed4c4003408083b1006d74800c4c5eac001e050ac00002080108700198480280214d400fe027af000360f45ac02c4080017514d50c8070083d7b9000174808408033b903e964804e4bab78005a080409100228c805c073b94002426ab9c0028a686b4004e38caa8003c08d960005604e644007cc3faa4017644adf000e20801b05000c9c82b208392e9000198802a203c9400029a0f9000060807af5000af48016080175d1399f88050,
  0xdab44006c084a59d0003fc802c080052f01075480cc080175d021bb4804630000034a2d80801a080334101c384802e080116f0013b0805a080065b01755c8036230c700096093054002c080698300121c80540806ff5003e8c83480853bcd0000348034080022d2a410483f208001e700ad08810e081f5c10001e4801c0800e5d0051e480840261e4000e08112910009d0807008004a37044f08002081283900097c80280800a1f988254805a813d98001208001bb08003fd00a17d001208004d5017be08020080319900b360800c085d4a50000b880100800b3f0fa128801e0801159008d3c801e06e6d000cc25522800a2080a6c9003144800608233b7000528806e088eca90000dc80300829569000a3480520800d0336f2b8800c080e35100033080a80804505002d0080720802d1f0073d4802c0807f3d00424c80be08013d50022f88018085f3bd0001088020080317f05aaa880580800c4100fb58806c080201d022650802a3bbf2c0026080013900f41080541a26780090,
  0x80cb8700021880280800679d0dda883a4051770000a082e2400a208019a9001c38805a01d12400204a7e44000a08020ef003e70800808554770000e0807e84eaac0006112af8001c0805003000ba0802a08004c107089c801aceb8c80028019b18000224f30400e280f880012202dd9c0082078c48005c080002f082280800c080085dd5eea880c633cf5c002813877401800f7914013208000fb3d885880c20802bf3007de48030734da4010e0805f11000718822264a3ec00e208003fd00c72080241bdb1800860214c400060aeec0000c03fad80028080872f0015d8801e60185401520800241075f5880fc1b6580000a8123040078080008b08000c105e6a500120251e801b808006ad003a4882f2080499700654c801a18fb500012493444002208008f901f968805c0806f2f0174708028080032b0923a080c6,
  0xd076f400360808dd300bc4080a4102e680004773d3000321455f4000a0801ad70e899880d4082058b00035080d008002b30558f08272080b04700172c8004080555b019d1c800c08004b1c5c8ec806208039eb000838808401ece0006a83a57c001208424ed000318801a0ae6ec002808008157b7224802c0856d890001348048080135d199ed4800cd8b894004c080062f0024fc81a001aa1c03069db08001620833c0b0000a481d40829c47000ba4801e4702480052097ae5700002480385285a4001e037148001008004c7007e78803608003fd0291548006195630003c080491900b9b880180800e090142c8801e11dd2c002a0800fd91ff7e880302d41580084083008f0004b080489aee400060080022d47160080a20800c91096294806c08005770055a480060802303009ac8803c981120003208001a5049b7c8006b588300040080268f00b73080b4080364f05bb7881d0,
  0x281b40004080aac900a134807a9db8e0005a80d61c009a080eac500190880140800335414f50808a080f6eb0008cc8136073b30016e0804a39003d5c80020807ca3000b9080580277800032080c3470007fc803c119534001e083fa2700041880ac647a3000505050f0002a06e594020e08003ad1e1b00807a55d58401ae081387d0000f080c2043a24004c080096b33525c80a22e57500008a4ca4001a4027c68001e082fbd300008c80540804c990093c480282f412c001208006cd4a5020805c08002e300f788803c087eec9000070810e0278a4014a083d00300034080f64ac82400040832297000624803c6d1cf4001e02fbc800f801c91800284ee4a80074142af0008210f8540006711de000720800eb7332b8c807208057a90005e881dc092f2000ca0ab66c0296080eea3000920802e0d335c000c,
  0x3f7ac8011a0805197001574806a08000b55b7100804267e39c00780802221008bd480120801253078a08800c0390f0000e0e4bfc007e01ed18004c02d5a00054086c280038080b69b00147884d2080004906e094803208004b1010d8080100800815c75060801875e910000808001010b1d60808208003ad01cadc804e080064d18c180800808021f100c2908016080445900837c80320801bef00a1e080580800f4f0c4a70800c086b2a9000078801e080125f0120fc801801fb9c00681cb4dc0016080032900483080260837ca5000694802e1fc0f800601512d801da0800151080017b02c10d006808049690186348096c7fca8002408002ab1497508076080e2ff000b4c801a0800a97005770808401ec5800c60cf95c00a280d0b801ba0e7354023c62459c00400801aa7000d14803e0800e57380b308016112c74003008004c100684c804e04282800063a34340050,
  0x800175875028807206bc04003c0ed57c01043ce74c02b201b8c0003a0801387019e0c802008003df5aabbc80300832f770000948094510fcc00480208a400381468cc00820801d35090300806008009a343dc40806879ca30000a08021130e4bac801804a94c000679c4a000420800e2f00b0dc805a10b1f800ce084786d0000648034080031dc4be6480127560c00036080e6ad000ccc809c080006102a15c80180802cff055f748036103980003c0a0698004808000a708000df03bf8900320800a6716367c806608005811643f882dc0801d71005e7081f80804ac3004ea0804002412000a8080016f00fe1080780800d1308dae08012080015b08002e301afdd000204c8380016cbc4e400087322ec0022094ac3d0000188006080078b2f349c80480800a99084f3c80063e62b00042080119b00bc4c802408006d901cc8c80120800a6100e460801a08023dd0017b48082082bad700010880b0,
  0x800aed027980805ababf5c00060800287008fc08058080015b069ab0800c08025e100b478801e0292d4006c032fc4012e022b28000a085ff2f00012c801e083928001435b790001c080538002c0817daf0005808052081dc4b0002c4844c1323d4005a081d5810002b08042bd5d94002a080043f0086988034080280d01a19080b091c0d000041d1e58001e080238300861c803c080460300fffc813208004eb04e75083d4080044300c698801c0376b0000c08001fd13d238802608017b9072b2c80243148240058755dfc001e080109102f568802408024d900f150801808340bd000060801a0f12dc003c5069fc00a2080009703ff708012bdff7c002a080059f005708800cd46aa001000801bd1000ba0823008019ab002f00817408002c50aa5288046080107900254480720b5d28003c0805315035190805018000130d055080642f8128001a059ca40046,
  0x1fa4e00016026544009c0800067024a2c80541571f400622e33f00012034954001ccc91d40042113070000e08005d5075ab480fa080c6cb0002a0801a04a2fc0036080955d00034080705cbb6001d60801069028ce4805a0800bb906b800842c080051b043d388052080789500099c80305e487400485448cc003c0801d53000f3c80f00805fbd00936c81080800ed10fb30480067e43200044080074f0b5d98800c0800b0323c3008022080015d060174807e7b444000080801ad712b090801608068e100030c801208009a90874208020080146b001ea0800a080016747aaa4806608072ef01d34080140800ef90165e8808a0811b37000c1c80400801f970164c4800e0a63ef100000880045cfbe0008c8fde6800580803761009fd88036062f640060080128f08765480b6080003512b000845408008bd008ef8802c08007c90a510081f0081de810014a080f208008a51ef65c806a08036d100c7688074,
  0xb969ac001208002dd0082f8803e0802ba90177bc818c03706402e8084caa50002a48450081e9df0001b480b402e184002a0b62d80070080004708006f1036979006c03534000123090fc0006080074f002f70806836f340008e08003355c7894801808006cd00405c804a01b820000a081e60d00009c8018036e04007e1d6160003603264c000808001670e333c8004094efc001a0801d231594888012087378300003480220822487000180802a0800f59012ccc8042034e18007a0801b55001724808201cd10026c608ca8038a0802add01b6a480c0045a4c011a231d70001608030fb02ffac805a080faab0001b08030080003d05e3b0802408075b5000648800c08b830003c1530d80012c3309c0006b21898004205445c008002386c004608000a7cfe7d8805602c8fc00043d092c005a735b7000b62a8ce400a2,
  0xd0ddcc005c0c746c0024019ce40036019a38006408031b100165080147ea25800940801bf705dae0806007fc20000e080161b000af4801290c9a000720801f0f058a6c80300809c650004dc801e080120d0925a0803a08001610160bc8002d91438003c0a83b00060080758b0028d08034055ed800140800a8b217460803c08ba163000028807605d0e401040826640046915dc8000609617400800800aed0676b480b408043a900061c834811d81403e408003a995c95c802208f238006c08027b90102c0806802fab000220800be100e37c80360801eef1053c080660828bd70007a4801a080008b022c40801802b03000460ec4fc00380801f75002e7c800a0942000018049830000e08035bd008a1c804c0800eef0027cc802407766400b6089d589000068802e5d34bc00428b7028001208003970066fc80660800cb30f86e8801e,
  0x1a21140030037fdc002207590000240800edb011aa8810e3c137401a408003011213bc803ca9e1ec000e16de40000608025ab001234805a13060000cc0800e21002f18802408000c5038ea0800408003e5022d88801e080041907ca3480140d0a24002401dc2c001e081210f000230801e0a4aec00d008008150c432c805a02f2e0001a02409400180802e39003c44800a0800a6f11d67881a4080887b0028e083b0080274d00ba80808e02d4a40032080026505e40080e40812779002fd880340808293000450803808010c10582a080fc08000df0176c880e2080022d2b7c4c80140810429000164807801bb14001e08005d103af108052080224f003ffc804a58ab4801180800511022de8800608007577e31148014020b3400280800dd5093c24801e0c5d78006c08079390010508024080008b01b168804208005cf01d13c8078080590300830484ec08000890289ec80a2080010f8e3c68814a,
  0x8001f301f55881de043c4400f860bb0c03d2362918004c0801bbf0036f0802608cb96900001c801c08005570032dc803e08017330922908028080011b08002e3016381002a084d27f0000e4800608001f31519e0800208e9a7300002c802801d2bc003e027710004ecec0cc00460800abd00a0f8805a08101a50001bc80080808a4100067c8012c00740002208007c927a35c800608003731130108048080346903a3e0801821b2b0009e13c58c006c08eb399000014804808017cb004c0c8058083f1c300003c80120dc7e80078080094332db5882e4089e00001026baa0006c08006110527e8810e0808119000ad4801208000a308000fb12d3390072886074001a0801471001a90800c59aef8007e2c35540004080312100348c83ea08008ef0bea40801a57df64004e0800e6b007d30800c0801c8b000848808408004c702c3b080160808ba9005e8c80080efd4c000c08015370025b480540861bb90000748018,
  0x28a70004408006f7001fb8808e08078530003248002080009d08000e5036d19003008005cb004888803a080d0ab000474801208003f10b6430801a080035f009974800a08064f100046880d80e32380048080137b007e7880780801537037998803802a128002e0800e090686f4815c01f8fc00061cbf48003c094a12b000030802a05876400260802597005bf0802a0209cc003008440e100005c801e080ed5b0021408006081cc5100179c800a1f18e003440203c800de02845c003c08008290045ac8058080260502531483b60804c570004d88064080007f08002bd021c01006c08002b305488881460b9f4150000048042020e18000a08eccf900003c80b60d37c8003408005270ce2b08014080170f03b098800408000e308001b10dce0100ba0815d4900045c80120802a89005bf8803208008bd1044a4800a1000107053190802a080543b01a79c801a0800301065978801201d0540016080402b016b48802c0810a03000a40810c9050e80278,
  0x8004550041708006316c74005a080042700b010802408020510017e8803e06bca40076060ae000200805aef000b60801c1c49b8003608001190201cc8012081bdf10001088002080217d00523c801e0826d610004a880220489b4003c31cd1c0024083835f0001ec80ae080601100148880c008090730005288174080055100b0d083022e064c01aa080042d00abc8805213dea40002b44fd0007603294c000e0802b6f0025188046154d64001e10d7c0002651317c003c080069d007414804208020b10014a880281489380006061a7c001a08002a50868a8809a22d6dc00140800dff23bc94807608008210086a080d40cb12801125f9c4c014a2b71c00050180c2004ce081385f00040c8004ab35dc00265a4b5000700800295007f50801453ab18002808023f90165d8801a02f8ac006a091cb00024209ce8000c,
  0x80ea5f000224801c0795540062080004f6d5b80800a0802a9d053e8c803e080399b006130800408ae88003201c6840088b1f864003e0802e79020278803a0813f0d000834800c01d7fc00080eed54005e080bc1d000c6080f808006cd08007c90021d101481e63600156081bc4050c6bab44009a0800139c462a8801e0b43cc000c080014b070b0c800e0801723045548805a08254400600800fd100c0bc8028080416b02b32c805008001eb059ccc80040800805002fc4801a392948003c08003df08004cf004ba10030b1e840004c020e98001e0803b2d069abc801408052450004e480060800c7330e968808a6ea1e4008402e3c4000a0252d800785f4ee8003c01ffe00030917ac0008c0820fbd0000e880a20800455028fb481fe08003ad03234882d008001a5080020b05edf902be0810cb70017bc80645d3d2c004403488c001208003fd026ee8804c8bcbc00018,
  0x74dc48003c080038b1a4e7080600804c330007b0831214a0840036181f80050a05f8bc001a0806fcd002398803606b61400161b08a000501f7200000a0806b89002cc48032027628000c0801223008db0808e63756c0050657484002210aeb000380816399002b0080120801d87000f448010b0bf8c008c08042cb000ae480520800065080020b2da501007a08010b1014a2c82380abf5402280ee0a400c02187b4003825f6fc003608003f1008030800a0803d6f00fd4480060800a610460508032075a6c00c60807bef0045e08052080005908001370615e500c8060c34005208003d754451880e60830f950000bc8214081fce700081c803612ba18004a080102b00554c809402c9ac002c0c7894f000004801e2a2eb800360b6eac01140805a6700310c82880cb0ed7000004808e5e3128004e18a50c004408062db01e42480e80802ac500d0bc8014,
  0x80f8810005dc816a287de800a006a218019a08002e70d0dd4805808012730c73bc800c080e90f00014480aa0834423000268844e0828205000174800e441df0001805af400060180000d836c00817210ccd4000208014e700ae8880040800481392190801808003a95dfba0802004862000282e941000c60814c5900171c80c008001b113a6dc804808008e108a7d4809e0b015800be14feec00080863d4002a412cd80030080eadf000538804cb21220003208558df0000ec804e648b2000820801aab14655c8026043850005a08004eb02966c829e09d9e001c445ba3801929e1884001828e8cc0066080548001c082deff0001808078085381f000270808c080223906fde8809a08001516854dc80080800fa310b47c800c0801345000d54802a01bf98001c084ac210000308002082818f0000a48072080152b0084c8808e0801bef002ae480540809e27000864804e,
  0x71151000266aadbc005415541c002a08038530178788004080dc27000600806e0816f1f0014fc802e2ebb8802f437f6e003180802f0b0279f08012080004705508c803e0c52f0005a032dc4000c9a61e4001e08000c50198b880286342a800bc08022db01e3408172080036d0071c4802430e2a4001413682c012408008bd0806c480c6025f68002cd5c7c00006a25c0c002a0802af107ca60804e4d525c00041f70f4005c777db400d808fca130000148028086483b00003c806e08009800b208014bd1082ac801809bb02d00000c8186095d331000018837a0823cb1000b5c817e0e464800380800493064a78800a08744d100012c801408ec81b0000148118758eec001e0f3480000e0800a93001a14808a080215b0dc8d0801c08136e500016880f804b7b8000ca1b490001e081675d0002bc802a0800071080028d113d81000ac8b2e40030,
  0x800049080021d0ac70d002e0ae030007e080083f00b694804e041fe800485d469801c215bdb403fc08010510022ec800208001330176f8800a080146b04146c804208028d5005c708002064fdc003c080b44300b2ac808a080177b1253c0819c08020b90245b8819e4ca82c003604c62000380802e25005750801e26f8340036080327b00a1788028054558002c0806c8f01f5208010080004f08001b705e801000608005179b84ac800e080424300221880c0080569b00a3488034080033508571080020821db7000364805408932570000c4800408004190a1db48014c38554001e0a51bf3000008801e859a8c00ac08000b5066dec848c024cb4025a08005cb005ed8801c0a3ec0021e08005e70d63948018080045501a32c80580da0dc003805ae44001608000830206e8804a08006d304e4ac805a08000bf72cac0802e1c08540020b9728c003443d454007e08000590d2b40805c4ba058001c,
  0x866421000244855e30dc00005a043a9c000a3bb878009008046e50004c8802a08ab80500003c805008004cf0aee0c804e08004d50c2f988046087cdff0000fc801a08016190f8d28804e080bb97009d848028923e74001a064d18008204803c000618e83800b408011272558d080140e10e8001008215470004388032b8199c00be0800647008c2880cc0803dcf009ed08266a64a94001e0812275000ce88072027c640046031248001e0425ac008c02a94403d608001010331c88104082df970005b0801e096df4002e0801b910b93e8800c08066010002408078019bf0002009ab415000010805841016000300801a3500b400802c0803b21000ea880460803235054ec4811c0801367028b94805e14758801340820add0008c080d027636000020680240048080f02f00011c806a08c720b00004880140976900096080af7f002d5c80246e82040018,
  0x2dc20005808023950020d0808a190a04002a080085f148ea880080384f80052467a6c006c0800c41013374801a080377f00a388807c0800821211b3080723771e40008bd6a3c003c03c3d400183c8aec00540800e210260cc801604aa600026085cacd00004480060d1f680018081c9d300009880f408002f9060210800c0801de1011b68819e080675100c84c834e08003d700f480814a16715401580c98cc000a0494b8002a08002e3030b4c80440444ec0052471be800960801d69177384801433f0f400480812653001da4801e0800e090036f88042081d3650000bc804608bab8005a080a039000684802a08002a10116708002080966500082480ac8ea064009e077ea8003c0800c9d002b60800a08474c50000548020080161b04e88c803613d360002873ab5000500882acb000110801608016f902295c80fe0b3a681000008811208014450267e480d4,
  0x80c88f000cc4800a0800c2f002880809065b3e0004808006493ab33080c85fbf4001360802bbd00e22c80260800067080008902d449405e0870e4005a0479e8001e09e40c008a08000ad03af98802608007db00b4ac8066848e1000ac1ba18801a0cae1b800480816565001798807008bf43500001880500800ae70057b880100801615001ea8804808013930052f880de0b84f4019a29d1a801aa64178c0004080003b080050905d59500fc0802b27000d14800e080612d000b4880f608015f7009fa480a052b564005401bccc001a176db0000408119990005b8802a0800fd9034b0c800204a4d00034081aaf1000d38801e0802e0d003f3c806e08021fb014c9080280800a850ae3c0810808021f506fab080061e858c004204902000300800851002340803e0805d6d02112480040816c0f0020c480ce080016f031060803c080160906aa6883f408006a330dbc082f008092d5002ba080c608061390002b4805a,
  0x80021d01b044805e08010a50016508026080079d8cc6ec801608000970628c8808a080181d001ac4802a0800ad90019b0804470ef88001eab20e4001e080017f0103308048080024b01f820804e081f7410006ac8012080095f0024e08030037880004608000bf018b7c80ba080299b001f8082f637285c032a0801021002840831c998a7800d808005bf00b2f88014090c8dd000010801c080103d046d2880020338d40036080be15000f38804203e50400060802b6d01ec08804808585c7000268801c080002507aa30800c09548a100001880060801471000c54800c08192bb00012c80500a1908300001480120801d870087d08034081181b0027d8801e08006bb079eb4808a082fb4f000558805608083d700086c801e083fe0b0002f081f23c63a402a40800d0327f93c801808001b7008e2c8038680954003c01a61401ce08004eb43279080ac080c775000a38800c020ac0001a0805045003dcc811aa269b80052080163d0cd4dc8050,
  0x8012d106de9880340646b0002008bdb0005e08013d500d0ec8014080132d0ec02480040abbac0008c8161c005e4db93800e608728270000ec840002f5a402a2080125f01bb78806a081cd990000cc800226e67000301b86b0001626d324005a088d1000080800053061c008036080354100c3ec8006443f980052080002b58ebac80e408048e500d734803601e03000fc5f3e38001e02660400380805999002fbc80403a335c007408015b500a474800a0b649000363e073c004e080107b00382882ae0219140006080d9450045e08010080028d00960080080800a49002270803c089ba8011e33966c01e0028b3c03f60805341003990803c992388002a081f363000a8c802a0800d790014708002038a440078080a5fb00943c801285dcc80010048ca80018074ef80044080035f02b480804e73cacc000c,
  0x8048b9000c3c806008d546300003c8086335f60001c0814add000d68806e0743840142080138b001b7883a20829e6100006c815208008050817608102033d4c0046080150b002490801408032ed000de8802a054094017812288c010e093122d000018807e075504000608002410223808032080010708001330f3e45004e080442900148080161942a4003e0abda80010123558007a9003bc000a10c89000260802f2900124c8052064140000e0800a6f00e054812cd18e4403840266d402a408004fd01019480c801f1bc0028081b3e9000294806e0800f590724c081360fbacc001e9382f8000808003e501b6388028103e18005c42b080000c29b1f8012417346000683eb7900022391164003c06fd14001e30000038d9ce8c03ed23b5c001cd8fef4006c01c854019204b6780002110c8c0006,
  0x80043f01c110801e080049346a15480e408020b1000dec80962b2de00014097fa8002a08004b10800751003f35007c02d3540068034ed400060800f25065dd08096080006708000bf09dc3d00240803c6500076c80180c29e4013644f640001e0800f170c65948164080018513450c803a0800fbb03b05880d20801b9100a854801a0c0430003a05e464003e080821f00680080180226900064080064d0108188018080928d00073880a80323e8008ab19e3400b608049190006b8802808003b902e15881ac030ce001b04800002ab8f06c0160804a4500188481100800151a176348166023ef8009e26c53c00580871ec001e08004270354c08060080048b0b4c008068080363502f7508064a616b800900957e7900001880ec08084af001d50803608010250058c4801c24ec9401262f0880005a08021950f9e7c80246091a4000e081070b0027b88006080121d40e28c801e4ee120009a,
  0x795d24008a0801b37069838803c65fb40005e08fa33700002480260472e8004608006470057e4803e08005cf505bd0803a0808423001914809e173980000a080074502fb2c84b00800d4f19bd2c801e08051170010b081080803afd0069c08038080120d22d570802a0804453000ab4800408002951c134c809208010030014f0800444ff5800a808005ab1bd03880560cd5fff00000480ae0800283010f7080ca080134f3ac11c819a0760a800b40800cbb00a340803a3cc2f400140804cf10027648024086846d0000d480220800713002208802a38a0840078080d169002784801401d1bc0036080007f2689c081740800059080038b0a93a90022019bb400c808000e50464b4810257818001320800b5100d14482ac0801d0900e1ac8046220c38002408024050010508020027830000a080679100f5dc804e0822000018080069d02d090804203720c00a2b561e8000c08931001fac83abc0016,
  0x80be9f0064f4807e084157b000578800c08044ad002b40801c0803b2d0515b8800e5312b4006a053688047c080019908004450225210004080455300112880026edb8c00763920e8007e9ee644006e080023908005e700917100361176440118d5dca4006e0806ddb009cf881200800bc3090628809408004e10084908006155fdc000803fc94002a080006b080008b679e81403a10fadc005c01d96c00240815c2300080c80a2080033d00d378802a2466c400400807741000d14805c23f6a4000c4bbac400580800d1f00326480185d9f240072081ebe70002a0810a080062306a714802e6ec2b003fe01cc9c000c08800db000044801834d7f40016062e8000180800a9f16cad080120f1c74000c08aa2c00180b8824006608587db00007881100800d210033f881680804b4301e4788184080021d00852080366d2624001808001370f02f48018080163301aebc8044,
  0x830e830001148092101ea8004051bb08008c08d385500004081a204b744004e04cce0007e080036d22d5d4806266a96000f6080f067000f9480160d789800ae0800259089a24808a080029300739881100f885800902ae6c801f8080087101d84880100800065080008b1078c9012608159b300054c80ec8e88b4020a0803b590009b080400b733000060800175021ad4801e08075910090d8801208316e700006c802008005cf093134808a09392b3000010804c080151f19063880240222900030067dd0000c08015d70bd6788026083770900045480160e0100002608df52b00007c80043418440044080170f00a0dc80640833e4d0007bc80cc087059d00005482d6080af6d009d08800e08000a74ac9e4803c086e7c00a6080254f06ce58804426a5500040026d30003c0210d8000816ab48005a035764000a717960000c1cd1d8005004ba58002a,
  0x80051b2afdf8806e033b5400cc08015d716c064803408002d70fd1c4813e057bd001040823c59000b78802a08005d50396ac805220259000e6080107b001ad481200801f390009ec844e08004c7080065b0033d900d408002595625a080e4080ba41000568802808001d376744880380800b89010c58800a08001250800377010ac5002a8c66d000300803c6b000f308078081c9af0002a08002957c5c004676e03000e0c1e01000100800dab0c7dd08002b19994005260d6080006080002b12474c8080080a58500257c8070151ecc00c20800a930018e881b60f177404cc255bac004a08007cf0450408004080003d7341188006080017b08003ad019ee50042047a18005c0800acf007af08084c87868006c08003a900ba10809c081437b0007b8804c0805cbd000e40802c08002b3008888802e08001250639cc8042080016f091fc880200800e5d0011d88064b6a9000062080026500a21c8016080010d04905081460801a2303e6bc8004,
  0x80469d0020d083fe02d9dc0006080fed7000128800408083b10025e08024019c6800563deb5c00060800b150019a0801e08001191332c4805808013690c05c48018046c5c000208037070004c0807208000e903431c80340f8dcc00261e39b801120801bd71de59c8200080029508003350303ed015078a76c01cc080085f06d614800208004a319904880100260580056039aac003c08000fb0618c4805a08005db1bdd908220147870003c080028100bc58802c0802e1f03ca40802810b57000260801723000ab4805a824330017a0802fb302852c802490584c003a081bd990000c080302740200036385f8c00260803121048ba8829ed301f40102080022d479a7880f20af634019c9c08dc005660ad60004614d264006e0205a8003ab707ec001e95bb4800188129e8000201dda40010080da29001af4801e627f780018,
  0x756ce8002808004eb00a2488012082d8090004ec803c0805beb008a0c800ed4ed9001c6138a8c00860800fa7006c38801c08005fb0781e080140871483000028801e1285cc007808005e7278bac801c1f677c00fc0836a0d00012c808ca5d174009408000e30afbb4800608001c900813080a8080283d01e18081ac08028030a83b8827408005110ba6c081be0383e4001804499c002208bfef7000030806208018ad08b04c8012081b97d000088802408000e9022460800408021f10c70c8802a082f15b0001a480620801609167300802202372400202edc14009c083a751000244804008f40c00780810d6300024c80620800e571f177080420d394c02bc08006c50179f480a40b1d940052b2cab80042122b2c00f06dfe84001208002390e1660805c0807beb018448801e08004ff045cf4802843e9b400260d98d0000408003b30059e8807408232250002e080b80800a850038108120,
  0x8001a55c6200803608b07c0076080013743d298809c06bc700020084170030c08006ad04d5a8800c322700020a080040906ce7480a6080f0170023a080440802c8700266880040801b3b00849080966c9564002408004ff003684806e08002f901214082dc08194950004d8801238db4400640800355007a348032023bd8000408004d52332b080302cee300062080f8050000f4802412e9d40058085ca8b0000fc8014087f04001c080058f06de0c80120859c15000030800e080a56d0030c4802a0453a000220800b030022a4802a0839a2500043881080801279001ed880420800d7933d68c800e080033701094880a00475080218080d4a50001b880280fdea800360584dc00ce0800805005050800c08023f3004568807e096aac031608013ed03af50809608074e700bafc8140080cb1700410c80540805171006a0c803c805bdc008a50e6f0004804b86000580808b91005eb0805c,
  0x6f2200052061194005c0800cb32132248010246fe4009e0664d801260ebeac00882225ac021e2d307000beb8052400a20800e8f13abb0801402acf80064080016f046260809e0ec1bc00180801aa7019db48010080077900d05c809008661c0044082e795000854802e0baab0009202f9e40028080122900b3948074080013908002a1020fbd003a21fd8000cc080161901bc188182025004025208fbef300004080787ea9d000100e47b0000e0801349002cfc800c6c128c004606f930006c0800751017d4880bc0fbea000a20802a73000d3c802e0a8d80001e1ff05c0020080f4bd0001cc801e0d31f800460f8034018808156050002fc81900d572c00660800d0103744080500804bbf002a20801c08007b50463088006216f0c003c67a79c002a0800233bc5c50806e08008c30190dc803c080062b005f3c801e,
  0x82343c00244ab7d4004809ac231000014800c205bf4008808001510b6fac81640800a7b1baa14815408004a90033fc800e08032170006a0803c0801ec105835880880803e330005b8800808010b1110078808a080283d0021d4806404dd3c007226560800c8080251300242881a2b16f3c02fa0800bfb002400801826ba70003605997c000806df9c001e0800185069578800a3f53f4002c0c298c00a83e1a4c00c468061c0072cf88b000de080085f2414dc801a01a900004e080835300093480ea1353b000060cdfe400a27858c0001230055401900800ec30030b4803e0807aa100028081cc080119b2bb0d88032080296902c27c810e0800fa301079882340808f3f0047008040080158300fa80801a080048b00707c803a084ac0f000048801210b954004408002c501379c80880801b7305cdcc8068020d7400e236f9a801bc080064100fd508098,
  0x800c611ae724810077424c00ec08d0f4016008f6f40132080024b0c0bb880480620e800080801ac904cfa8800a5473bc003808026dd006014802e0801693001ab8800e0800c410b7b848100080145900189c813408170bd00016c80d60800223080023b02c11903b608068ef00235c8034a12be4001a0800f0700b860809a0801a2f004be4802c33d634002e08004cd08005a7003df90032089e22b00007c804e0804dcf00a958800a0834fed00005480de08001252345b8801a32a26c00dc080fe4b0005dc805c04012c003c05d92c004c08011c3145d6481c40800fa70a927c811a0d980801320813b0b0000c4813808003ad18732480780800a61021dcc80300ea8ec0022083a2010002708074174688007c0800df304b03080120378fc00540803bd7000bdc801e080047f03169880420801253002f94810e01d0880192080141b0c9dbc81ec0809733009cb4807e01e4b000b408009891d71088030a12ba8000e,
  0x80bbf90004a4806083d0b4001801f9ec00200509a4000a15ea18001232177400120800b7b04f470808608381790000bc804012600c002008225b9000f14800408016151a328c839c080026908157c80500800c0b004bac801608af48005c118ae0003c0804bb301cd48803c026ab000160800239007d04804209b280003c080015b081d0880440802149001a8080060800a99007a8c803608002f514c228801e08174f70001c480221340880042033aec00c20815faf00158080940802bfd002148852808024d70ebb188020081eac70013a882d09f02780186082e11500009480300800c110013c4800a082cf80054080011b091200801e08170ff00063c80300aa3fb300000c8008156724000a080008b080017b07cec1000821323000240be628002236fd2c00240f5e2c00c6207570001e578d9c008004c004001c080055d3d8bc480aa080e42b0009f8805a,
  0x55c5c4002208001eb19428080380800035080034704bc11001229ee5c001c28b14400b4080092b1a313c80b402961c00c615dbd80020380f6800f0023d98007c08007bb0159c0817c5ed368011408000c101e46080361f108c0018080016108001e7054125402e0800283940c6880aa050b6c05a0080485b034fc4801008005932e881c80c80ae95c01bc08192b50023248046080124101596080180804261008cd0801e0801a3500b22c80ea0801bbf0058e08026080025f01947480120ac310002208034bb005874800c080026510c38c8042081e7f7000a50801408212b300020880040803ee1000660803c473e38000608e852500003c8048080fc79000fcc804e08001f7080026b039f3100320873d400120a3bb800660800d2b28849480341093140012080095f006270806e02d71c001608000ef02ce3880440a0f000084958d48013c08040b7000480819403a53802640915e3d000010812a,
  0x812db50015d8801a05a2bc00280800ddb094944801e08a354700007880540840c3d000570805601994c010608000c7078228806008051f7003b58803e09b97400f050396c00e84095e40524733fcc00063213b8000408012af0019b080660807f3300189c800e0dad8800120800db700140c80100803085078f54809202e2e0001c4c9e48000608000950c0d44804808c424003e08032cb00943080760800d8b495cb4805c4fe6bc0078080a1c3004244801c08011fb0c6ad4800e08311cb00021880eebf5a9400260368800078080035f005b90803c019c58000a080333503c21c800208590ad000100806408001916a08788258081b8cb0006a8856008000590800101041a59000c43fdf0006408d84ab000078804e081e3350000e481262fd900006c082a02f00016880320800397080051100a385000a080041b00375080260c017d100000480ba01b7900058034d400002689c2c003c,
  0x805bd500967080340800bfb04549880360805471026ba4805008033b9074744802e080183b00366081ca08024a10017e4838e080759700081080c2080039700ee4c802a01e32800760a380c005608013df05bc0080280806401004e30803802e8400004081de1f0000a8802c1fea60004203d4d4008e01be40001e08007bb0708b4804414e304002e82a6a00080089ba000840803bcb000d78807808022f7009788800a080076100222c80120214b0002a08001910800305011875005a0803d73002bc8807e08000b303de3c832a08143d7000528802601b43405fa07ef98000a0816d3300045c800e01f3b8000a0dce6c0020135cdc004e080017b41e7f8801e0804d8d003a3c801c0800be901c50c8012080029509ba60801a088fb67000044807c080346300258c80242e39bc001806ccfc002a0800b5701876880140800455006b8080544b2e58002401a270005414b6880028,
  0x8ae2a5000084801a0827ee900011080400e2410001e18657c00b63c7f7806ae08000e503e024800a08009e3121bd8806c65880000240800f5900f2288006064374003801a20c000408052430002c48042c539100090167850000805e78001c0080042700960080780805d95000ff080300984300014080800b0035a8800a98c34c0024081422500024c800e0800bb94d65108070050cd0000e021374007c220f8c00144b3f14002a5442a0001c091b51f000018802408001f30076e0804a1dd71c031208014451cb77883c40805afb0035a080b6080004304b79480d0080021d022ecc81dc1f56c4001808025d90c7654800608023bf0239e0802e974fdc00360800557006fa8803808027b90016a8802808007b501e1688002033164001c087d5c007803b844000c0800fef017c048012080034701347080140e4728000a06b7240062,
  0xd7764004c0801625003a2c80c8080489b00040480ea087728500004082e008000ef08001390612010012100007f232b9c80c608003f100c990800808000c1109e4080a0a6890000ae67863c00e60811da1000418805a6892ac007808007cd002b5480a6080387d008b98803623450401a61686d0002e08002dd09d22480320800eed003250801c080430f0136688144080c1450007b081a6087d1850000d4804c0800883a137cc8062080136709a648808408001c122c400803a205f1401a606b4400172080020b00e6dc8230081497d001ff480703d302c00201e9dc400540fe2340010d314fc000e29ef480034080316700483080303d1b5000f60200dc00500803055024d04801230a88000708a50a0007e082e769000834809e08003ad19274881c20c3c9b500000480de316ca8001808003d1008848801e08078ad000434802e08556390001e080320800851013b8c806408038a700201c8048,
  0x800ad9003090802abb23e400260800aab34e0708034080005908000890687190008080017f015038800a08163990000cc801e101fb80024025f200024080026ba720388050080094f007aa88016081609f0002648024d2a8b400aa08bad39000070805e082f8d3000084819a0820b6f000c408012ae561400340801813005454800c08332fb00014480120800e87001cf880800800095041a28801c080087102604080181001d8900333080266dce8c011804c464002c080ea8500089c809a023688003e5b28a4025208018d1002ac88012a53c04033c03981401f60801fbb08b4a0801a171d54005a3cfff8002218ba6c00249b9f64001e08001f308004a900f6f100060803bf502f67c802404ead400680c1e7c009c08004a32cbe4c80726a42f0001c0800b7b02c83880740479b0000a145fbc001e23d60000d808005e7041970800808005c9006140801c1a8a880026,
  0x1ee6400560de0f8000a08003470057e4803210da1005c208005ab01f5b4803c080094f0f8ea4803804d6d4003010e73c0004080014b00c7d48002701ab8001008015bb01dcb8805cce998000601fc3c000d855667000120801655000a348016080c3e9000540802608012fd276a3480120e8490008e0c05ac003844af2c000c0800c8900ad5c8030b6dcec002a089c4f7000028804e081ae27000efc80640801ddb05664c80480800e57007cec80500800b9b23f7bc80040800bb705ac84804401a024000c0824a4b00047c80121719c8004c082b3eb000600808608050c9002914830c2a5df40010077acc00fe3a874005260995ac0026035668001e08001514700e4800a08000df0c3468805a2498040020024c34006c08001910d5724801608006fb00c4e0800c0800977001e4880320830083000464801208018d716fe408030090d7530000208028,
  0xfba00003003eb200012080005908000e91c4e15000207a968001c0800175019740804208004691070dc80060815dbd0002d0802008020c3000df0833a1b5424005c080266902b5d4803036eb3400100830ed100087c828a4d17d0001e0801a6903c31c801808006cd1fcd74800412fa44002602b7f000d608324370000e4805408003d702da2c8006305970000e0abc9400ca080007fa95f608054722fe8022e080085d2856fc820001fda4004603873000720968c43000024810a08159ad00171880a008042e300bc888008080595d000308804c393f3000020800455c413b4803c155324001608010c1005778805a0800e1d00612c80b609e1807000008806a6fc00c00080899e2f0000bc80720800ae50035608184063b2801ec080009508001b7063f0100080cc290003c08357fd0002f8803c62fc00001208c48eb0000448016031650000c0800a49430b18801e3918840084,
  0x8029bf0005d081820942dc00b20800a974595288006080038f387aa480082db53c007e08058c1000c5081ce08050030260fc82ee08000d364c418816c080006b08000c502a541001808001510488d080480801271000f00803c3a0548000c081bab10001508038080026b0e0000800c08736af0000c8802a0800e5d03380c8006384808001008000ad084c188018184878003270ace4002e080201d0f1f3883387df3d800160800b3f00a1f4800c0809f6d00ce4c8056949298003408003d70631508048080016108007c300e521000c07a478002622ac0c00640800b1500c3e480984896d4007c08005cf0042e482a0080011901343481022f2ae800ba12d68c000833490c00280802c9f000a44803c081799b00213c808c07bb44001c081a1c50002948008887e64005a080f709003268802ab63fb4007008024df019ee4807a080395b000b00801e27bd14022208001cf007a8082dc45e9680064,
  0x801bd9001164803c03e22c00020800013080045d0cc1a1002a18619c01d2c359e8004a08006fb00200c804608a2e8007aa469bc01f2084bda5000290808a08599ad00026c80123329c80004100006d032a30802408045490006d8800c22e75000200408700076132b94008008032d1016b7482bc0800175080033b00ce650128308d1c00e2312f18006208005f3007c648048578ce400c00803e0f003454801011bbe400720800ce50042c0806c0800c4100f708834a02ea7400760803f3b007d2880200815f0b0006c880283d02a8003e080464502848480066f1f3000040800125058b78803cbd16b00008052ac0006608216f50000748208080fe750003e481e619642800020836f6d000094801e0800d8b010e68802842d6380020080049d027ce8804008000290b06888020a9b398001e14bff40004777534000e0811227000ad880040697e00048,
  0x80128f3d6024837e18f7000052087ee2100003c801e08002390aeba08026084a0c300028c800406294c002608001eb2726808058073950001408003c749d188805212366c002a081073f003510803e08067cd01565c8096141848005409750c100002080040800251009048803c11f460003008015430b56808020142840002a0577b4000a147b2800061b92ac001e080006d026f70808402e87800120801d8702835c80800804459000f7c84480811fff00053484343878a4003c0800df30d8c3480280804d5103690c800c11ec2c002608029650006408096082e27300006480160800c0b04696880c602ae7c0002bb10c8002408007e18d9b3080100832327000150804403ca88001e0801613300e2c804844746c001e3dfc60000a0800bb9730644803c05267400300de4bc002408023ef0007ec80780ea60c000c0801ea100128480d4019d2c0010,
  0x80481301ea58804c08003d1023be08086083b09f0001c484fe080c9bf000188800a0801c8b02f4e4803e08094e7001178801c086c0770000308002086e940126080069d0478408052084f37900003c80260412100022060f2400060800d2b007980801e0803ec50008c4805a0965b8f000030803e08041ef001c8480829979b0004a5543d4008862a62400c608013bb0030608086038b24002408388cf00019c8042080281f037af8803c0801ac901771080284eb7c0045008000b30571e08216080153d2c9c1c80d40803dab002fd4800a08001d31cdcb880120344dc00da0213e00004080006708001bb058489002c08657f100008080100800bcf39d0e0800e080448300140c806a08001190be8f0806c06c0a800320800047a3fe14800614b408002e08178e7000ccc8018080addb006fb480b602945000040a6cf8000e03c14c007010b1d4000e1c74d0007e8e5d640108bef8440384,
  0x801349001aa08042080017b03fb7c8050080b99300478c8012031658003c0afca000065238a400c00800e0900620c805a08381a70000a080640f29b8012608000490abd5c805a023088001a08003374e6844801c0810cc006e0801ab100fd908036039fd4001e04c6b8000a0854a0300011480140804643019774803408012fd0021cc801e0802141000ee8801208053e9006cb480d80484ec004a0ce62000a80803c89000cd080fc08182c9000098805203db5400e0080089b008ef48610088093b00003c8008257b9c000604640800100800049212208805a08838cd00003c803e5badb8006012eab8004608019b1200d9c8020080011b020a448022081012d000138808a05b884007e0844f170003d880e00628d800be1906ec002469cbdc001808005950e3f048024160644004a080107b0045c8804207847c000608042d301ce888028080007f05de288050,
  0x80494500063c8054080035b00d254803829340400b21a827801a00819733000ae88036080800f012754800a08000350854288098ac11b8001c01f1400020080057708005f3006a01000a27d6a4000e6bea5000520803dbb01fd4c802608002650e82e0802805ead0007e05eaac0014958f8401120800985008da8804208003350d25948080080e87500019c80f00801fe7002e3c812c42a3e4031e051ef002520b0884001c0aa91c0066774d9800301215480078080011b041718800c080061f1b6cc0801a0b6f44005e05f1f00060756b1000e60801741066cec802a0a1fce5000010800a36807c000c080002f0d43f480f6319f98006206b024000601c198005e0805dc700944480965fb7a00002081c58300067c800cb874a4002e2e9bd800de080217d069384850a08002ef05abb88078080006b02e24880ae2989bc0036,
  0x4b57c000c080002508002b309dced000c181b3c005608048e50007008064309528005c5ccd8000a008001a308003a10146410018029af000244a44f800180269b800420800eb7010464808608012412f4548801c021f30007806dc20017c08000e30d24e882c408001910cdbe082380df470026604c94c001e987788000c9ba89000420809ce900042480e8024ec4002a1453080006080edf500030c804ed69380005025d260001608025e101a2d48020080d979000364802a1c2ca0005836d6b000420802851025434801a5cdb080058d98c78004e0851d130000b480c0081370b00264c8030081288900012c801e0eb0500018080293f000ba080aa0800cf13c3a64816e27367002f20812f1300057c80360800685a5f12080f001f440005a0801e7115d62c801806780c002608002d70c8690804e08009e3006164807c085e94500006c800c,
  0x44cd800420cdacc0024080e84b00026c807001d004001e033b700006050cac00780810aa5000414803c,
]

theorem S0 : RSFrame.seg 52065154000000 52065154998176 0x410400000110500114410114114414414514414514504114514401551514555555504555555555454515551454555555455555555511555551455551555455450555555455555555555555555555515551541555455455555555555555515555555551555555555555555555555555555555555555555555555455555555551555555555555555455455555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555551555555555555455555555555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065153991808 0x0 D0 7603 = true := by decide +kernel

theorem F : RSFrame.finOK 52065154000000 52065155000000 52065154998176 0x410400000110500114410114114414414514414514504114514401551514555555504555555555454515551454555555455555555511555551455551555455450555555455555555555555555555515551541555455455555555555555515555555551555555555555555555555555555555555555555555555455555555551555555555555555455455555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555551555555555555455555555555555555555555555555555455555555555555555555555555555555555455555555555555555555555555555555555455555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065154 * 1000000 ≤ n → n < 52065155 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065154000000 52065153991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065154 <= b) (hhi : b < 52065155) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065154 52065155 RSData.cov b hb hlo hhi
