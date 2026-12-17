-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_54_b52065353
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:59:29.56547+00:00
-- url     : https://prove2.me/submissions/22f4bdeb-0865-463f-97f6-69c7ae291d99

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065353. Every even n in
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
  0x80081500378c80b611c51803ae08008c3002d348136067d70011c08126ef0022b880160800cfb0950c4800e08009e30068308006080e31100402480460807e2b0045d8801246272c006808006170e7eec80600801e4f030c7c80423c77c0000a04ea74007e0d8090003643db4400502024ec0010080dc390021848002083b0000760805345002f1c800808008690092e4800a4f8f90004209c023100000c815c027234038a08005d114fd6081b008000bf08005770164410278080018500d27080ee083d87d0001a480200426ac002a08031db03e0e08006063bb4001e107e5800120800b570021148034081f4ad00012c8036080955f0059a08026080489b00bcec80306ee04c00120821d0f0002b080040876369000108803c084b445000090806209172bf0000148018080045501294c802208070e5003108808422f830004e080006703141c80200c5c24001208037df0006d080340800c310106f89618,
  0x80346900702c8018126534000203854000040800653076a2880080801091003748802409b1a0006a0a49dc005a0800e71011298806e080067f048a84801c098a62b00002480560802923025138804c08001fd010980802c080269b0bcaf88018706c58001285297400180923140006080032b013fd880960805a0100c1ac801211d448001e2d2fa400100e61840242080008908003d7050a39041217907c008a080a0b7009990815e081126100055c802e29a438001a0617fc003608760a3000038803604426c004e0b1e90003612b32c0022080fb0f001140800220ba84006408002099abce480142adc940016080254f0138608042a3bc0c001e0800f7f0483608038075830004008009f53f8910805015c97000dc08011ef003b2880cc08000a708000c129be010012080006d080050903447d001e0801e89004ce08044080106910c5f880460801c330032c4821e082cccb0004108046,
  0x8000590d4000801002a8a0000e28c564001e095cf800540823b490012e08060346460000a0805dd30012b48074be21ac001808001853febb480280800335283a64804a081631b0000d0802e0801079002dcc80500801f390056fc80b80278c400fc0f1f2c06027befd8000c0804d8100dcf0800c03eb78003a0800c7300af8c8002333d00004e76a8540016080258d01a7d880d40800bfb0a66908018233060018602bef40028059334009008017770055ec8020080ee7b0018dc801208002f500a580801e080501b01f024800601e9680024080105100e27080227b7efc001a750a280082080011503a3bc80180805f5d00e37c800c080cf9d00083480360803745001bc0803c08000e9030a08806c0fd350003c0419e802e2080040700459c85d001cb3c005c08000bf019064803a08eb50100004880200e3a5800540809aeb00b38080420244640004,
  0x4a0300276063974043e47154800107e631800120800eb16f61a48062080151f007b208028020490003c63ad58003e02a7f4016e0802ba5021940800a0583bc00240809b27005d3c806008008e90f4efc80360801471366798801808031c70468d88020a6083800462dc06c0012039d3800020d0124003c9003bc003c080010f1385e4801c08010af00cb1c80201baae40028d9236c00260800647094510807c1b7de8034e08050530037a48462080079d1bb3b8804e08001850109d4804a080015b024268801209462f9000014802a1e16f0000c0812017000328801c080064900b1c0800c86ae58009009546d50000188042159b4c0026080080500bc08800608007e10279c480a20273f80004080e07b000120801a0217640004080179b00f0fc80542eb8f4005c05bb94000c08fdc4005a0ea728006c1c46200090,
  0x1c6e2000042ae41800c2076a54001008140930030cc802455a6f400620842e090002d8828209f04b300001480360800bb7903ec88024081ca690005f082fa0829dfd00013c8034080a06100942c801a08017630600e0809a0800c4100785481823546980084d554e00030080004308001615012c10016080280307fa04800608af15d00001880140800f5912466080340342d800300801999000e58801e080025f0106a4807e08085cd0075608024080050b24c5e8802cbb7840007206fb0c005208005035a74b88032033be40142081d86d00141081ec1fbc7803d407bf10013608001b100b4cc803609d117f000018802c0801433002e60801c0699d80050080089f0102e8803a31371c000608003d7a6d3b880240800853001e00803008261a700042080569ea1040030233fa4001208009a317d3b080c063d4b0006a402444007a08000b5013df88018040fa8010c080a5a7004c2080c8,
  0x83b87500039c801a0801381040540801005a120006e21e914007e02b8680070100004737c6f8805c08007b50058908012031f94000608003a91f6900806a0800623030684814a04f6f804c40fa8b00030146ed0001e0800649005764800a08001fd03c06080021b959c00104dd564003c12ac8c0014036574000a08018fd0c8f28800e08008bd207e74809a081933f0000d8809608d06c000c048e7c00d40d9afc00e408081b30005b4819208224e90003a0808203ad3400240829d40006080950900613880ba1a6f1c000812ae4c0042080090752e800801840ee9000540801e4903794880160800e9b023184801e29a0c00078100007f383250818e3e96ec04420800407100530800c0f457800a80800ddb0012d8801e04638c00089f0f4c00400801e2b00090c80181d0ab4002408000830429cc804a690a100048,
  0x80038f7daf78817a080156500432c800208012c1091e10800a0498cc002a034488001e0801271003324801e08007450ac830803ec9716c00220acc50003230c4e4006607efe0012a7368b403b60c3ca00132277f3c007e08070bb000640825208bcf6500004c801c02e0d4003c082452f000144801ab8d5b8001808001a308002810351690030cbc528000a0800683003084805c087956500005c804e08016451b814080280f11d0001808079cf000240800e024b5400fa121890001815be80004ea1c304000c080ce7d0020c4807e01af70002095a290014a08b343b00001483400800071071f1c804e5ddc20001e0803c65044b7481021900e0010a03f6f40036ac0ae00036089d0ab00001c8046081a9ab001ed880d80836bfb0001c88050536918016071482800d208195d10000b48030166314003e0815e390000c88052,
  0x801d3f00a9e08032233c44002e0816c4f0001e0801808001af691650805413894800fe050e6c032a08000a729aae882220801537013d1480700204cc0044080021d024bfc824602d500001c08023c9024348802ac08f6400e40800053047304803c08005db00aa4c80480800a811eb9dc8018025fd4008a08000651ce96080380801253010a308064461178001a0362b40018080112d0067648132080630500466080b2058fbc015e19f4c0009607de3c000a1e2700004e080039701faf480300800a631d483480c0081764b0026348078080276d018bdc80140800cc70025e48016074c400074080254b0010d8804608051df01e69c800e08086b70011f080de05b3b400a6077718021e08219f10001ac806a081405d0011b8810a08001d30239148018020cfc001008005170085748054081963700090c80cc083d4db00006c809870f69c005a080f07100581080300800959021bf08184,
  0x46c68000801bcf800420806e0301fa0c80040524ac00f20805419000bd880040805d5b0002a0802008001c908002ef01a0e1005e1615ec00120807f1500588080302563e0005a07f1ac008c080017f017494800a0800e9b2a77408002c49afc0048029b7c001c080062300399c80b024781c003c087400500016c8010255dec002608e6fcb00001080843a7d58072408001cf3ba720800c0800a9f0108a8800801e0f80006077294002209334a5000018807808017630130f88002043844003a061200006e08005d105f6ec804810028df00119c80220a8090007a0802b69000a3c810e080ecd7000140804602b854005a0ce4000012126b1c004a2bec58000a08002f5361bfc8008028dfc0004081f2af000f6c8054079974005008059db000fbc800408022a3038a9c80500a022c0076080a625000b40802a095606d00000c80240f94140042,
  0x377f4003c0801a2302af84800808009f700690480122d3ca00054ca8cb8001e03d7a4005e080006519e00080560800b23239044809a080055d03d3208018080ac9d005c7081f40cdf88006a08010fd2f57f48006409d88004e08001b108002a1047ebd00060800871ab1c80800c47fa18001408010911403c080580805a5b0042f084ac123808024a466734000c080214f00633c80b60800e17013fa0801816c2b0004003f6f0009608009a30080648024086de3500002480020f21e80016082e88f0000e48026032780000c2000007c32798c09c688550005403f14800100800c2f001548803e02407c003c71023c001202b190004208005f301138480d008009ad003fcc801208006070eb578806e080013d02df8c80fc084aee700016c801c3fa8540002080267b003ed880100802fdd00cd08805008009f5018988800c0678e003f0080023b31edc083768d41640096,
  0xac2fec0030ab6214001668bd70005a080340100477c801408021970035d4801c088162500002481800af29c0002069ae8001e08227d500014c808a11789800301a88f800180803ff1002ea8803c26c4e000ea0579ac002a080c0190002a883280806227024c7881263434f400240800f5901ac9480b01ce964006a03af200282b7eacc002a0801b251621f880500802c93000718801216b164001eda15f80012080012500d78c801608010732baaa8801205391c01e0084116700003c805c0800aab001abc80100598ec0098082c6c00221dc5c8002608deddb00001c800c0f5e04003a080032b7fcf5080200463d00018080006d07c400804208085db00034c804203b94800ae080010d08003b302640502a601c2d003d2080006d18ac0480901e551c002e60c930004872d6e00002080005972a834801c08015410d6a7c800c,
  0x803d910013bc805a080038f0723608018099510001808000df031680807433fa58004c01d40000a47db9b80052080019936d6d483b0082a18b000814804601cd88001433b60000d20787b400280869ec500006c804e152a30007808006d91a3e8080b40d4928013408017e90023508228019c6000241c83b80006080147101b8d480420800e2f0c2498803c0674300064048918005408008419d15e0804e05f7b4004e08001b70611e880140811fa5000140803c83e9d8003c080009d080028303dbd100180d4560007cc4e1f8020a2a7ca401440805b7901736480245aba540084080023b09c654808c02906c005808003a10487748068076654006c0c1b14006605fc00001c080015101d7a881c20800bb900293482be032bf800b008009050339c8806c08016971dbb70802e08007c9003774801a02080000cc09decab0000088006,
  0x800af309c3e48014080121d008204807243c3a00012080314b01af2c8012430228002a080015b0157fc8046054b280002089a3c7000034804601e048004808010f10012188018080003d08000490c289900500830ce50006f8818a0a059a300000c816e03007801f413fd5003403d7bb000b4080013d6e7fa8802008000c7080069d012999002a08035b700065c809c30139400660c50f0004e4c01bc00220803afd0006f08018088da870000608018080010f080014b045ff100249cda58002c080040900b170801e080e76b000fa480520863185000030801a3102a400640645b402a2080946d00547080460800167046914803602ae8801c42b09d001a2080014b01563c8236360040000609c7ac00520580b000120814d40066080b963000f60803808015f701007080340800089080010d2314c9002c08011a100431080ea08014210276f4801e080a1870062e0803615f0340024022904004c,
  0x800f0d012eb8801808a9def000018801a423c74005e0802eeb0031f880c008120f500016880023da08c00640801e0100fd2c80240215dc003c0255cc00020807207018f8880220804ac3002ff481b80800373004124800a080025f060b7080140800b1b003e4880404d5518001410fb40027a93da7c04c4b5e5cc01543564240078088a1550000cc8042647808008408511db0001e0800c0834a65000048802a08006f700405c803235311000a608009430062ac800203e780001c08005ab002e688026080276d008ddc801e0802267006c4080489ce2d000760a8584700000c800e0d21a8004c08005990044d0802a073e9c002602e03000840801f7b00a258800a08013c3049b9c803c0800053a7169c80323c6bf8025208bd1c900005c83b4080059f036f7c81a20800925016e18803c080026b00c2108050058930024401d8f8001e05d534000c1f5cb40024,
  0x80149f00116c80960c14a80046081cb8b00021c80c608017b3001200801806fcf0058406294800faa691ac0026080206300ed988060081133b0000f8801008c4180036080026bc6d08c80a4080680900032c80060800aa903660880c40b48a0000657795c0020376454001e875218003a0801a8701b5948068052f240094027564000608044170004e0802c042218002e0aa97c00560804d2900080080940800d1f018a6880060800a1f0162848024049c44003639a8d8006e200ac40064080277f0025a480328ad2b000160800277036a74805a080005906b2b0809804a2000064095eb01000018804408058bd00f37083960813991000f7c843c080b9dd004d4c80ce0807277004750804608004a302cba4802c94813c005801f20c0030080074f0063b4805a4d7cd80002a8b614000408007cf134c3480542456c40002cc52900004,
  0x6b31800a01a0aa803f208b8bef00001c817ed480c800084c5538001004b828001408005090a5b30801c63fa9801a00800355038d28801e0f64240028125eec000c08005f30025bc8002bedd70000cbf70f8001008015970afa28800e046024001c19fefc00382c623c00280860ff10000fc806808000c1080024b0204d5000a8d98400050080049d007a2080300802bbd001040801669f84c0092115d90058802d62002620800dc902861480800803b39000694804601fd700008082946d000500801e6877fc00760800295052098801e080008308000fb0201cd003c634554003e08162230001b88004080019900e52080861f8fdc0010080017f677d54800815562c003c13b55c002e02ac300050080029300ecb08054128878002e080f679001d1c8036080f805000d80800c229ab8001e08116510003b480240801145309d148050,
  0x1e9168006208009ad003ab480109ff39c008c080026502b81c80240801f6700605c82d008aa4eb000094806c0800515017314801c01d8bc002a080276d006e1080fc08004cd01c5d8804457b870001c02f5f803f208188050001548016080332b003948801208089810001a480d29e93a0002038eea0001c052d28005408009e3277b0080300800089080027704a8210014c66d88001c080050b080078b0030c10036080002b08000b50cd585001a080e629000320809a01f92c00600800751071034803c1abe540030080184d187b2480b490eba4000c297354001220ae7000180bf700006e6e471c00064050980060087718b000068805e24501c0006080032b0c315080366bc0dc00380c9034000ab2dbe000600745e0008a1bf144002a43b4080048aec078005a08023c90064448002080e4530004308022080055d0031a4802c098dd6b00001c8006,
  0x8001077833bc80180253f4000c08050b70027c4803a084d8e7000048802a0846f2100003c80f2080886700dd0086340805a0d00205881dad8a944000e0cf1d8005a080667d00025c802a08017e113c540803c61730800347d62e000380820557000e50800a080926b002e74802a0800fa3001338806208001c109295c80486915f4002853567400123b9640001a0805fd500db04809c1421d40030055c840064081e1ab00039c803c0c30e4002a080760f0144608030080621700798080020307dc008a5483a800ba08797b30000c480546f3ddc00b43d7f6c008e083a07b000348819842b2080212357acc0066080070900237880b2080279d00414c8074037ff4021a179ec80026080e61b00026c800408bacfd00006c80147362f400c401efb4000c08015b50062c480986b3c8c0010189714003c08002e7d20c6c800e0663080118,
  0x800241010b24800c8054c4003c0808d0d00051c804e080e311002568803c0ceeb0002a0d07ac007e08002a50ccd80805402188800364268f4000c0804289002274801266de90007a0800d2b0283ac80820282a8000201d03c026476086400600800125b74954802808047bf004fec8048b3082c00e408000c546dcdc800208063e9001700806001c3c000220806f1101281c80303193a4000c217314005668654800b8080004f1409b8800c150ed0044c0ad0d80064049770007207b6fc00383c54bc00ee08002cf094a408042739464003c08000f10af47c800208001a508001df01e8c100ac080052906e088808a682dc4002c156de400281d879400300815a21001d7c818c3b1594001a0802cb7001d00807608862c00020801b2f0013908018414fa00054081b167000718807e08167c001e0800b6f0416008006,
  0x15e23800da081da9d00007c800c0802fcf0138c48036080ac7f0095c08052080049db8bb0481760802d65005fb080a01cd010007408596830000c880160800925ad3094809202ccc8001684a40401380800b3f055b9c8332028e38007808002a106aa188016080314500c7bc80da080b0150001b8800a08005b3011ae480f8080eabb0002b480060800de50404d8801e01de24007e024220001c08105cd00064880060884a0100002480720802159001848801408015110e195082c27f3644010a080064d118d48804e2a386c0082080cf19000288802c053240001008010e7044be0800608003fd0e15ac8018080493d0014f4806008003e503fa2c809009cad4005602982800ba08099cd00c47c801c0800617018d8c800e080219500f59080640800eed0097f8830e2061940162080052700558880e2061884003827543400ac0805197006b7c801208004c17e5a188012080076d006804801e0801a89008f888072,
  0x801607004214801608008050293288030080319f000c1880086e9b7800160d554c000608fdc0005c0bbfa80018080076105db9880420804783000424818a080017f080028700ccc101e60a8f840090084d2a90000fc81800800bb7012b3480c204c0d0002808008e100270082120249ec00840800257157eecc0460847ee5000048809e02e544000682660000180802803002770800c72377800102bedc8000e0854b35000034801c080202700179480020a004000106617a0008a1675bc00a408051df00550c81020804bbf0062c080d21c26f403d208049630013e880460800eb709f9248006080044304bea080600800185022ce0800e0804fdb00034c801e28edd8004684c1740030898d7c003edaa0e0002808343f30002108080038a70020e59ff040006031908001808000df015b28803c1effc0000c9b917800020ecb340016,
  0x8000fb010374807a0817f09000548814208002bd0103a482b2081b13300051085780cd7c000ae5ac3040060080006d3f7aa480060800035080a98800c08b90000100801ec505f760801e0800101080014b01c04500144bd154000a0249d8003264f25c001e0806ffd003308803402fee0005c0801d5d001b98804c08024cd0007b0800c0848bef000258800e910e64001e04d72000ee08003d765c7fc80a2024d800008087a0a7000070801208019790043e4806c083c56500016c80460ccca8000e080221b000efc804c651f54006608000e901885880bc038e90007c08001cf3953b8818c0cd7a000e6081333900156480be08d5280192080127300b61c82a208003718b9a508096c7eb44005801df94001a23ae20009c080af2b001178801c080139d0050d0808008007c307ba70801c083d4590000d8809606eb8c003808008230053e480ba5036d800220800eef00513c8008,
  0x802f8101d274800c08011270aa94c800808196b10003bc802208018df000cf081b008000c7132ab0815c0801727242c58815005e9f802ae7f4804003c08100510025fc800a0800da301a550801a0a0ba40190090647b00003c80bc05761c0064080202905e26c8018080021d00ecac800829320400162b5270001402b208002a08beec00305a3ecc004c0800445321ccc800e5558e0000c094bc80006457a54003c19939401ceca386802da635acc00120800bcb0f069080a80803edb00d44083540800137361a2880a40800a6f1d251080220800419351f6c801e080be7900057080560c536c00580800aedb516c480780abf9c008c4effa40042aa87480022080012531a5a48026080b2c30006b880360801db318f8a4802802a1ec001e08004a381f2a0808a2a291c001a080a0330032488024033b90004249816c001c0800175146f4c8084,
  0x1ecc001fe027b4c02220800f07003900801a0228ac00600803ba70634fc801e08001150122f080d00ac470002008000d30340d080f00802b3d000730811a68fe54002a849fc8006c080151f002bf0801c080018540396880c23812440130080011b20d504802a08000890201c08018046ad0001a04f18c0016080169f10e81080084bda2000162a19ec0230066f4c000c080e2750001ac802242d728000e4a4784002a08002e302bdd8800a080078d90a3ec806046e54c0020024b9c001c081873700065481920804f6d0197e884f4080040f08c050800a0800757085f5c807a0808015009cf8801e0804bb300040c804c0802b4b016aac808c50fd1c00b40800d7902ccec80d80414d4001008000c7081a748066080181d09e838800c0800e9528d220803808001af126a1080340800283009af8810408016bd04ea0080060876fdb00004c8064080a6bb002334803815775c0040,
  0xc8e9c0004e080060d00da44800a0412b00018080f37300036080480800fa310a070800ecf44fc00846285a4001209a798037c1ff3b0005408001f3598578801828fc68002a01a964001e08034d3001c9880c2087704014e0801da50150a882fa055e2400500800bcf0386bc8004080292301a0ac801a40dcd80048786358003c4f1e70003c04983800de0a3774001c081c3cf00153c801e052f98004201d0ac001e30b9b800320800851018aac83480801a2d08c22480be08001d306154880021eebb40046072b28001213b14400660802aeb00061880480800a93259f9880bc01cb1001f8080abfb000920817208009d9001d0480120805d4f01b85880440686f0005408002e701616880900851b650001d8808e080157d000bf4801815d6ec002c08e4240010cb421c0006080221b004d58802c08001333c4d2080d0,
  0x94b860001c080006d65c2c880620817aef0018dc802208080410037e0801e08a878b00006c8024080448302ba7c80ae08003a15f13c0802430d6c800480800ab50065b8802a080025fc8c91c8002082ce63000290801e85abf400ee082608000c0800557d7496080b408003ada65768854205918c003601c738001008004cf053a48804808005d5083e0880420801d1b0008dc803608000710dbf488038192d58001e0800493a0415c8084321be4000a0800133051ae0805c08006fb38ed688046035514001410486c000a7a36a0001a10a534002246ae08003c080004308000e5059c11008a08000714726ec81f8456cfc027e0808b2100f430804c08abc8f000018805a080205f14235c80c81038a4020408020ab003644815c080013d00cbbc80240800529504734800a08006550a405880720836fd9000084801ec64f98003272025c00280eadec009e0800dd3057058808a1ca4ec002a,
  0xabf750002a08001f70308f4803c1afd2400323c2a80002a5954ec00ee08001910800665009e71002c080b893000598802e284664006e082687f0008c0805ed2d4dc003c07c41c0006048a8000365be3240014d5b7bc0006025ee0027408001f300bef880f20800727011044804614f3e8007a09affcf00001c805208000e3013d1080f60804601022b3c803c03ff84005a0839a25000078802c01c280005a1748a400120815515001f4880120dc424000a100004384ea90807a0800d210358dc80162532f0000e08023d500688c80220cb8b0002008020e303a37080b8080fa51000cc0804208162a900060c803233ce4800064676fc00520802a9708e578802a0fd344009c08941b900003c804487db5c00c03a91fc051610fd98000c080011b03bed08114080075700b0188022081110b0002348026aaab38014a56f74400d2,
  0x8041b70484f080dc08166c10001f880300800bcb01db38800804562800120368140064080189d00351c8020080060d037c9480303782bc015aa73fe802ee25d97c000608069b500096080320808be10037dc805208003df244ab8803208024dd0353fc802a08016550276208040080094902c8e080140808ecf00185880aea7642c00d0051d74006e08002e3509420801e08030fd001144806c08003a900cd3480160802bf90018608026190594007204031000306c6b50017a0809f95006ed4819c0806403001af4808008010a300308c805408018070b7d4c800a08029e30083e8801402a140002e08003fb02960480900810dd100039c806e085176f00005880d0092ec8001e080035b010be4801208043bd008f2882760802cdb016f748018cd6d7c003808020330014d480062a4870006c080325d000658827492e7d0012617ae3401d018cf1400724a05c0000c080474d00a448807c,
  0xb319f100000882f40d0640012c083dabf00009880060807de90003bc803c06709c001c030fe400120803857005118809608004eb5e08e48020081b2110010e4804c08085a9003f2480180fa434000c87f5f4007e2dec4001880802047008830806008033ad01d9f080040800a9f43411880600597a8002c02e6f000340800e0900301880f002c898001408000b5c730a080040800c5f18cbe8801e9c384c004808007db5edcc48014082574100053c8046bfcc28001208666b90000548006026b680060080050b008e08804e1cb83400de0820b97000ff0816208044bd00039c815e08019a3114bf0810c08001c108001cd02287900da0c450400724e18a0002e08002a5008994800e7d27f8004e084a4eb00004c80109c1c440048cbd75c002c14cbc40082485ac0006206cdb4000611f41000a008001a51ed23082de4247ec004c09471ff0000248056,
  0x3b1cb000220801d63000e04801a08031090006e8806c08000e922430080121074bc0016d5855000ba0855d4b00015c8344297b2c002e0eddc800260800e092155248010080050b005c34805a4baf380026089058100002c80780800cfb06876480301587a4007c0802627070c5c807e0800a75006c488050a341e800c0030a2802621dd3cc011a21dbf00026080b2010004e48006080018d08004b100aaa9002a091b1d1000014805a0d8e500084080098503cad88010080020b10b5b880240801f6704b0c080800819655001dc0801008006070bc9a0811a08004cd11b9bc83660800c3101a9a080860e14ac001e0805d550062c880360801b370041bc800c0927907000014801e0800017080013912603900a80802d1d033fe8800a0800151c3779480180801ac90039b48024907c8c00a4211a14010c0800fd94f3b848030041cdc001e0606c0001a08524030000748006080030102b480801215a7e401da,
  0x814bd300036c801a08000b5080018d0670e9006601d35c0142c9fe880140062c68019808065570031a883e408125c9000da080f00800ffd001000804c08004696641b8805a08874c003208002231194708006080050b005014804e107768003408000ef19f8c0800e0654f4000a17eb3000360800653d302e480060802f0b03c1f88018080006b1d4558800c08001d30c2d30801e3eafe4005408047a5001d64806c080082954cdd4802a08049e10009c0804e08020ab000b948026202268000408007db002c70801a080fc2900053c802a0b1628005ac4de4c0246060238009a080059f00f93c800c084b37100003c804e0800d2b08e0e0803c20a168001e3f8c64000cca36a4003c0802b31031fec80d208055070007f880d2d5a49401bc080130d17cafc840208009c719b5b8802c06134000189c1930000c080036d1cf22880300803b1100e69880040842cc10001b0801208001b701f11c800e,
  0x9b098004608017f5007df4800608001a300e6a0801e71352c008c1295e4002a0cbb180076087b14f00003c80960801a05012de0800e0db2e40030052bf400e4188e040118080045d024c0c80f20b47b800460802ec302c85c801e08005f3004d40806010b18000563a7d14005e080058f113298801a080042d00f9ac809a080080f0033f080c03dfb3000de08043f101d64c83a808001cf00d92c803c6530ac0024080850900579c801a25bf70005a080073703e314801803e0cc002230a668003e08000a301a23480580800a9f00219c81a6080007f38bb7080480800cb30b930080be08001e7007efc806c0800199093864800e0817f9f000490803c080d1d7000b9880640217b00008081a4b3000a40801e08090070051ac802475e36c005a08008bf0167a8800c08008f501f9f0800408350a50000a8802608003e55fb90c8066469ed0005401e808008203f9540024,
  0xc2564002808230d5000bc48054080a6990026f48018080022309fec4801e0808ad70003f0801e01e774004e2450b800020b9fcdf000004802408092ad00e12c80c00800edb00eaec80789229e4000408007c3004734800608003350171d880f808018490e7908803c042520002e08000f101da8481e01a4984008c08342850000c482ac0333a401240800fa104f70481f42b8bbc003608006fb024088802808003971930688108019b78000e08005170070c4800a9b57b8001e08048b903552c8012076368002608003731b97e4802e080127900a1a0804e6e06c4000608004e1005f88807808006c57887188020080422900192880040dba8000b00800a6f1446a0810802179000760801021010f448062084409f0000a080f02a1e800016094b2fb000024801e26c9b800300804ac30051188116080c2bd00248c809608026f50023e080040e85780380048b0800d205524c007e,
  0x8117ef000510801808042d30022808150275ca000d86ce85000e6080162500427c832e080009d1da228826a738ec40150081a6a10000fc802a0800b5d001a4080263dabcc000a07fe6000e01735600006736c9c001e02d9f80064082a7c10001b08048052f80006e082793d0003ac80121bfb80000c0800fbb03a0e88030661a68003c08000bf03751080060800593009ea4804605eb18014a080029508002a5014485000e34af78000c080045d0b5a9080227df34c0006127aa0012c38d2b8001e0802501000b048014080438b0036c480120800aab088f008018063fd0005a080439300043c813c0935d7900000c82308b3e8c001608026c901b0a8801e7d9e5c000e2836c0006aa6494c002c080236300557c806c7284bc004e0227e001ce0808c0b00059c82f80a31cbf00000c80da0c68e000be080060d08b68c801e0800cc70093a8804a,
  0x8006d36afcfc800a535a70002a0d4ebc000824a6e400581779b40018080017f080043f02c37d01320806fbf002688800c08004eb4e8c70808008005ad03125081c607f41c019837eccc00e64b7648001c05f070002c1aa95800840d46b0006a0863dd300003c800e0803ee10305e080060291bc003a0800ad9693c6080020800ffd005b7c80b208052c30271388020080016f0bcd6880de06d30c008a220858012408001010800655016b61003e080041b00ab94805e080040f1ed578803c08117d10039f0804202ba04001acd73c802d012fae800580585d80054080033701a1c080140801345062248802a675794000408006b900363c802008248ff0011e480160806ac9004590808c09af1800fa0806e9f001d64808406e70c0080080da0b001bec801c08005ab5e6cbc80500800083035174800c08007f70260e4802a045bd8001208016cf247dec804c075a140006,
  0x51b28013403313001441d29d8000a140994002608001b7079f888030080129715e168805e081309f00096c801a08003a9043e68803a09eb140048080368b017e44800e08011e70eac28804208004450164a48012080300d01b0b0806605f3fc02460800595007b8880160801381001ca4805ab3a28800a84e1b18005c11711000280807c8b00ea00801e08013670368f4804a08038470618d083ba0b9c81d000004808a08000e5080017505d909002a0808eff000694800a0800083144cc080122272d4003c02952c00c2090be6900002080227b444c003e0800551003160801c0c973800060566f4009c0800be900b43c817c08017410879ec815cb900e4001e080624b000278804008000a31a7678803c0800175089100823c0e9dc800b4080166d281de08046080105108a5dc80360802351014958801e080023b0068ac802a0800f5b0a30988048024c18000c08000714b9e108018038ac0003e,
  0x91344c005a19ddd800840806b390005a0800803ffd000be0778a40006d01658002646c67c00288ef2cc00260800511038720806408079ab0035e8807808318b3000168800c323190000808313bd00014080a8191f500090080bfdd001550846059b11001c4080112d012e988078080052902dc98801c081816d0007e0803803b5d0000c05228801ec080052741ae00801c08008051164a880260810e49004f6480240800ceb01f94c80180808ba9002354802808009070032ac8066030c7800b4080002fd1cb80802a082a667000c248012080096b004128806c38c2b00036b621f4001e0800053080035506058900420801e9500087c800e0801fff00152880063bf4a40028080bb2d0006e480d830f33c005a0800e21001368803008003fb00fa38805c2c30900154032238014403396001f40805c75002258837c02d00000180800ffd019650800841a1c00064,
  0x80265900a5008014101a080048a43c08000604979c0004080021d080025101d78500800810b5b0029cc80160802f830189d881140602a0007e099fcc06620800f171c86a080cc0e07f80012080465d0031c4803c02dab400480800a679520c480280fc48c000608000f1011400800608001fd024a8c80326d0e50004e08007db00b224803a080159100258080360802c7702daec80320802e25002f90804c080065507e2e880f8080377f001378801079dfe800a808011fb06d2a8803c0848aeb0000c0807831f3b0006008069e3000b1082780803c1f003020805a08086d700024485e608005810a46a08062080ac37003f2c800608008bd279830801c095c8800020805bc9000cc48022080cbb3004530800607dcf40096080a3f10001c8803c06576000500801a2f000880801808002b30cf8b080183e9f200028075c90003e0811cbd000ecc802808004070800503005b8d001a0800239080035b012111001c0abc18001e,
  0x4a5b0060820686000041c04280002080230b002224801e0801e95007198800a700e540072b1f420000e08008410ebb1c801808013810040fc804e0807e2f014ca88076080746b0138fc808c081453900011c809a08000e539a140804408011632163f8804e0bdff4001e0840e0005238a39c00146070fc001c0802da90178bc803e0806c65002620803a080094d0d998c803608224b900018080d20212ac0026080f421003e308048080001f08d5008048084459f0000b08132080380b005c6c81f60800d3d0143a086500800283051f80801619f71c000c08015110028ec801e0803761032d00801261137c001e080002f08000c5378de100020801bf700191c802a082d4ff000088807e0808baf005884800a0801c270d6a888026080121f001444800408034ff00324c8032273e80001e08002d703458c80780826783000ed48024211a44007001ac3400260313a0004c08034a501804880120e64540012,
  0x80521f00280080be080425501fb6c803004788c000e2ea4b8004608011390050c4801e0800047915e4080c00804d5900ad40801a0ad67400840813045002bb48024080060d0025b480780836f8f000094809a6be548001401ad70004c08004cf0f2658829008003e5c581f8801242cd3c00940800011080008b133ecd001e11661000021d7b9c001c10fa7c006c087ed09000054824e107300016c05af18023c080010d0d6750801008001df0b0a90801808023e3007920800e5c80cc00460801af3001a28800e0803eb900569c802808045ef00474c802608003c700fa00800a55c9a4002008013f30221fc8006087db49000160801614c1840084081037f00228c80a20302b80042029b4400b60800e9b05f30880880eb698018c4466d000080804a1d001d00802a0800eb72db69c805a0801e170019d8801076d38800184e5ce80044039fe0010c136488012c,
  0x807e050092a0802008018710009208022c705b4005c080025701de0c80186f0dac001201faf0000a08019b5017ea4805c19f12400a60803e11028488801e0805381012c3c802c0b5ebc002808cffa90000548026045ef804d8025a88006c08001eb052080800e026cec002208004c71798e080384fd05000ba080ab01009574803430caa400421c1070004808002ab2e9140802c080e417000ec8801c13e3f00092080183710691c810e0f49d00046080227f0083ac8032080007f01f00080ac57f738011a08058ab0027fc80120800a1301ac708158080061702fa2083300819e7700014080640800d1f0321188036080064daa1a4480360a2f6000182004f0001401fca8003a082cc03000bf4805a080007f080009d07026100aeda78c40206229988000c08229210001608042547d9c0030084284000a08000e52a3a6880363c29ac001a08019ed0822888084,
  0x2bf33400120801c190009a0803a08009f550076c80a2081370b000108800205734400602e87f401fe0498b8019e0804ce7003904807e08002e308005a7008c51002a14a2240058080018d080041b00bcad002a0713e80026177c94004006f00c00680804a0f0181f48040d3b00c002a0b3598005a08a50c50000248038068b64007208003cb0169a0845003328000103d3b60002c080083f1f9fb8800ccadc3000462c2374003c080006108001a540bd5d0002080067905f8b8804608021e500161480500800bb70051ec802a0291c800460802795010d64801208030e5083508806c53016000900800ae70054c0804e081a6e70005c480a80802b3d04c194819e39a99803320801931009cac802e08023d5001a88801e0802921044d3c801e08003130049e0803609bdcc00080806fe9008e9480c602e16800902d74f800b2080004712f9e4806e19cfa800f0080077315f298819c,
  0x800419018348800e27d3940082080136900472880241cbb40001e02430c001abda7900028367680006e08020c3006b6c8054063d7c01260826ca1000b3082260541a4003808011054a60fc80a608001076120d8839205be2c0114099abdf000014805408049e500445480060dda6800220803ad50006b4801408003d11b8a74812a08009a904dd1880ba1217940006080f18d000c48800e08099bf00fb1480427cfe68001e08001a506d76c804c08018c100be8c802008d477f0000348010080095539708c80902a309c00384a9164004608016ed0047e880b4082545f000150802c0800b3f1e230880280800aa90033d88102100001f08000611ba045003208000658e3000805e921b1c002408007cd1e8124805027d01c0028080095909081c8318080251301965c801435009c00d002f27402c40800e5d20eefc801490439c007801b58c009a083e8a90000c08006080036d07680c8038,
  0x40518c00500802add00152c800c0302fc0028211464007e08000470800067657b41002008000e9080015b01360100e4043fb800360805471000f7480dc084aac500005480ec08a15b500002c82620807271000eb8818220735c002e0ee9080036462e4c00f60800fa7055140807201d25c010e080202708a9c0809e180e2c00dc08001cd08002c50114fd003208100b10034288030080169704c0b880b403aca0000a079734003c080a72d0001a480c03104dc0038150c04004808040b70018ec8084080033d0b75bc8240121bd401da09059801ce0784f4004c083d2370000b4801489ce0c001c080548f0087cc801e08002a100c678802a080a373004bb4801e0806b41000528803c08131710007808066082df83000054803c080040f041b4480440805047035a34825851926c0160081515500036c801e0de7c8005c11077000040800409154878805c02df50003429fe9800c0,
  0x8000b30f8f3484f80294240012d7b7e8005c82a9f00030451cd0000a080042501296c8012080156703e598807e5fd0cc00140800eef38c54c800408006ad0052a48002080021d0b8628801c080002508001752b01d1002c135cf8006611aca4003008015c5000b5c80601021040036732b6000c6038284007608158ad001cc8802008021e900156881a4080083301bee0816208053ff00c4c4862208091bb001c088036069ad4003608025970342008006080f5b1001c44807a16490000042abbc800320805abb0004f48004082c683000534803601e060003c068598000610cca4003c080062f023de4801a0805dd7000fb080100800b893f8c70803e080a229003f4480161c6698006008002b30053e880020675dc00061b801800a20290cc011a0800713005b60815a45e0f4003202234800cc01d8f00064082d48500037880080804db3000a78800a,
  0x80143314ed58802a08046330009b4802a070b90002445a998008a08002e37de7ac809808003050197e48168168ab4006cb6225c003408e92c0068041164000a080008b080055d0230710006080074f04563c8062a9d1e000280800493c27ab080c032efb0000c0800509009558800c0802029005e208006080038b0b39ac809836ef54002e1abba801220d43fc03d69dbd68025a1733fc003a04d670001e080116300119480360318d80026080d9390007fc800a3dce1801fa0821c470005d4800c080cdfd0021ac801c080010f0d5ef480860416c8003408024d70067b0807e19107c008c0803daf001324803a0801bef014ad880200b1508000c978ef0000a08000610c2e2c803c080da770031d48098aadc4c00122584d0000c0806e15011428805e0802291001a9480e60808cdd0041b080e8080094d001a4080b49a61b8007808035bd000d988186,
  0x2e9ddc00060f25f800960852fc300003c80b64aa3b000a20810c6900013c80d65b0c8000020200bc00300346f4001e08ac200022080010f0318248012687f18017a0d8c3c04fa081396f000170802e0803ff1044a9c802a39c060002608004ff0043fc80420ce9b0002e080489b041424801e022c68008c0f956000160801319002484806e263c78010208002bd0174bc800a0f6540004e05badc002a19c170000c0691980026081fd7700008c8012325538010823613800c008023030053d8803c08008270137c080e4080050b0425c88016080c065005ae480722fc6b8001e080a1350001ec80480803e23000564805a0801c190b4d9880622144e402ca0801d7d008ad082d60803c6b0013b4802208000ad0334208026080159101264c802201f2f0001e026a24001830abcc000c08649610001a4800c08046df000abc804e,
  0x927f4300001080180801aa701832080ea0808fad00079c8028087c5910000fc8062080e96300011882dc0e864001745f36c8007801d93800060804be300ccc4801204ece8002a080098f01dc2c800408b41250000848024486ffc003008007c3013974805408075910015e4810e06e4f0003808006b900278080ae47504c011a04bfb0001cd23ac8002a08012af20f5a48024080003d08000ad3e72f5001e08006fd005be0800c036a080062080025108003b300a60501b018727c0010081a3570010d48048080001f26d7d48030908a24000608ff88007e03195c004808000b504758c8006080207d007470803c411708007a0f0adc005205d1e00042080023903d0d4857e0802a2f0150208012088093900010c804e0805a130082a0801636adac00205c4dfc000a076620000608000a305e344805abe0320004e08007e10283a4806e08000e90172488048b515a80022,
  0xb88a3000180800bc3016a0080462016fc001a0ce2c0000a0da37c007a4cbce8006a162ce4006e0bdb0800be08000c703222c802403f834013208000c1275e2083020800b1b3ac30c819c081cedd00042c80ce0804f6702fc188034039c6000c6080076101209c806e048ad8000608001fd01e7ac80280800b5100212480680804735006cf4818604208000b80820429000630806229d0c400040810505000174805001bff4002e0801c3302140880020963740016938dd8002637f2ac003c0800d8b0043548060080b03f0006dc80ca1572000360080025f009fc080c808021c10055908006080038f0180ec800c4450f400a608bd4000320b92cc00840805cc3005d5c814e03b38800320802d890060ec8060837df4003432e7dc001208041ef011238800c080003508000a79a5b710014d699b800a0c224b8001208024cd0194c4822a,
  0x800c891376c080160801ab106642c80085953b4005e080a0f3000468800c08003d705e170805a04a1fc00140808d29000394803c0800da30b4fc484560817bbd0028d0800624502c0172080032b5553c080140801511001bf8801c08538e1000120800e0805f330017a4802e080125f000c78802008797fb000028807c6d61d000180800ed12b71008036080e7910001bc80d20800ceb479d9080140821adb000088802e086eec017608001a332e580803401a148000e080017f00997c80820803e0500df3881140800c110e9cd0802402b36800b4080064702efe08080080048b0702e080400800043080008b8ca72100c01cbea0020674b0840076058ea801f40800b65008fc0801e0b6c24003c0ec194000a0fd458004a08589070000d48126080551b0006388060080083f09a478800406a2f000d208001c9080050b00f625000e0e2af00060c2fc3002b60f0f84006e08008f9177c68804610bb940026,
  0x2dfd7400140925e4002e0805c4b01191080240813b8900052881940800dd500e50081ea0801d4100177c81fa08004450800493003fe90076da1864002c080474b001cb4800618618800281e9e580048409188002a0e3d6c00420816da10001508020b9555000180800757547c40800a08004fd5d7d4c80680800b5d007354817409d86400f40956f401d615f460002e05a21c001208001a308002dd00a7a101fa0219c402c20800053080011b2a4069004e08010fd1c062c806ecd03900036023c3c003c3a0b2c002401f5ec004c0800f530081e4809e0800623056e30802e0800071080018502e5e5007e39e1780038349298003408016af106ec0807e08658bb00015c80507f9094003c0803f8b0023248010080617900fbc4801e083e6990003f0803cabc588002c080010d06da8080400803d0d02ca0080800b950000b803dad001d6084c61f00004481f00804e9b0069b48062,
  0x2ceb0008008001cd0254908172080ad5f004074847c0887ff100005c805e01e1080150080000d1b4b18c0980801b550ad9a8803002c18800180857793000038801e082db8d00013c803408000a308001511419e5001e08003e5044208810808000fb4f5eb880022770f4002202d300005a02964c004a0802ec101575880040806efb00bc10803840e04000b408003ad557b788088041bf800aa04e4240042080af09000eb0804e08a1297000094803c0872cf700004c8130080007f080028704efcd003e0811a55001700804e04afd400be080e0d5005dd8820a52e80401580f1ba4024a34c350002410e438002608016ed005d14800ca05d84001c062d840002b29e680022080b76d0004bc803608daf80068080fc79000688800a09eade900000c801a02b4600024046a6800040805a29000390804a05efac019605205002ae078cd400060baec8003a,
  0x31114004885bdfc003a080009d080027705a439004408017b3002fb080221ba914009e080067f0181f0806c118a98007e16b0c40004080098502dfcc802a427d400020105a0001a208004c700d7dc8170080138702b7a481a401e9a4017402a54401060800f070355e080c00801b230133e0803c080076d011f2880080800a85004d3881000800a8b03a9988036080023300a32c800c038f340014043cdc00760800c31029a00801e03ba84010e080009504258880260805b0100580c80042b290c002615455800100800295017b68800237369c002208894f1000120805008002c5221e00805a08040bd00236c814a488df801c608028bb01260c802c4edbac00300803c170242848004081066d001fbc80120802803008298800226c7ac002e08003730fa39881040800ac10ae2e080f00c2600000401ae0800060891e6d00003c800c091b7110000248078080634f025f74805a,
  0x80017f070b84812e0a45cb90000088024080082300f74080040800779009af8803c081a3b9000cc0805a0800a6703ca5c8038025e94007805dd24000a08015bb0066d88024418b900026080046316bd84818408000ad8c0c1c803c034a94000c080013908001e70157ed0014080568d0041fc804208f7d15000040800c4ea2c80094080042d00f30080c8086b0290000d0811426624800f01d97f8007c0b805000cc08feaad00004880060382a40038a2ee8401f808756a10000748010af53e40096408ba000560bf1440124096004f00000c809608006fb00ab0080080800e87009fb08082080472f04ba8c8026451660001808141a3003910803cb2e3f8001c200000508000614f2e4100c60800097c8441480de0800c0b00a0c880a8080047f04141884640ccd60002a01d7c400100800f5b001eb480080310fc0022080040703aed880322cf0d400640800c4008003a9940078,
  0x6341f4000612de9000068d3f2400721aa060006e45c2ec0046081352f0004c88006082f9d50006cc800e89653000820850c8700024c80bc17f12c02822609f0020405084800402eeaf8001211d14400060803cf70413b880321bfe5c00340801525001284800e08001c9008b3080760800aa900ec64800c97fc1400260812c530032e0803008004ff035fc080ac04441800ceb7f60404b0115994000408a16810000e4800c283794002608004a3019b80800a082cc0b0006fc801401d1c400160800d8d6ff5e8807e08001b708819480ae06a8c0014608019810e58bc801c01c4c400480802a6b059fc48030343b9c005408119a50001bc807819b2f401ca08087a1003020800a080099b04f2cc802008fff1700001c801e01bd10001e08007ed003cbc808408006850069748130082fa3b00015c80420800f17046a8883269f2c0c02bc,
  0x2ee9ec005a0d87c0002a08050290055248006080fe00052080004306c08480482ec554018c0806d7b00131481dc0801c7303373c800408040a3000414809808004cd039d64807608031190545b8814c01ac2001428cafcc003091f4c402fa0822979000138808a02e02c004a0a97200012080017b080041b00b0b5003008006a10800713002f6d0090b7fe5c0006058b1000648e5cd8003e0cbb6c004208007271e0158804008097430014e8819208173a7001a64801208008510130208008080010105c210800c510058001e08007e102e93480460805111008190803202fa7c001201ce5800be08091c90071ac813423c2dc001e08000e90682288028d99fc800565139ec004e0800f7f0a90f08024069ea80118033f78008c124f60018608e65cf0000748126080fb75000cc881fc0dbab000206cdb50004c8f5f08010403f29001ea,
  0x80046304fd04801a6594c80010080f9a9001788807eaf23b4005c80503c00760829bc900043880aa0413d4007c917ff400620800dc70031488012081dee50009748046080036d0048a8800e0f3164060c7d813c000a08000c51a43008012040e84005408006171a2f448068191aec0040080065511274c806c0ba8c4008c080064d139ebc800a0801a8903c5a080f2080223101bab4807806e9d40064093ce2b000024801ac3df1000180801e070025a080641e0b2800242b59f000060800dbd02334c802408000c1054eac802acfd9f8005a08008bf00869480080ecf5400340800a850044dc80440800419014f8c80220800f5b0253b0811c0800281080059500b63901600801183000e8881bc126e40019e070bcc005a36e850003208010c90034ac820404c64c019008004c108f514801a0800a930034d0802a8ecffc00a0063fcc004208023f3000b888002,
  0x80753b000b648006a6ca10001408c288000a0802f5100084c802405133c0042082603b00025881d608002ab0068ec84445784d4025e0800329790168803c02e960001008003976dda0080540801d89001488800c0d32c000180801549007a108014080538f001f2880582981e8001208002590a2bac80300804ab1004134800c0800029080097705d175000817d8140046051f00000608002c504416c8078080be27000edc8014080044503c2548036061790003c04c268000a0800a6f015654800e081d2cf00024881b60800049039fbc800475e4cc06f80977e401540808945000804803c707814006616f4b800124c92fc000c5127b4000e080004f10a660801ed7c804000621a59800160801cf31ad2c4803e08025270138708004080285d000b28809806cae80048061cb8002a08014a1000fa4802eaca148002a08016690de444805603ac18005e,
  0x8001010265d0800a2518d40020080202d0815ec802a0807a1b00398880480889d2b0000e8802408002838651f080be0cc98406a4080004908000ad09abdd027a0800a9f010728803604bb64001e0823ea30003f080a4d55fa8001e08022030028848006551f60002408002c50121a8805408001150418d0c010080b9390001508036057f9c003208074b90041c0802211bbb4000c01ad54003008046b1000bc4805c080184d039b9c803c300e2c002ebec7880080080130d22f20880822c483400200873b1f00008c802a08002ab080033b00dd610030115a80002a272a4400d8777d0c00521ec2880122316fdc01b608040b7005558808e080019120fea48054080189b082df481ee08006df0094a8825e08002ef0059e480b40800bcf012d848096080085d91e368802808013670125b880244ce960003208001a30203b4801eba3b0000de0800c77007054802e080194900121880780486a800ae,
  0x8e32000a20800d870031bc802c09c10c00b849b96c04980800133080013d26f755002012012400f484960c00540aad92b00000c803e080055d06cea88018082bfd300023881124a5a1c003e0e2fb80016080dd5f00141c8014080045546b6d480300801b2502c0748022059c70000e080207d00cc2c803403b13c0246080043f01404080440809203000938800c0804a8f02aaa080060a69f400ac05b2fc002a0800b8d010de880243da2e0000208031190089bc800c080139d0016dc805208057c50026a0800808000c1014470865e08024f700d6d480de0800481066258801208004c7003a14805603aee8000a0acc25b00000c800608059030002b88060080016703b538801e08082610003fc8030082faf700015c804a02d4480030080164500aca880f4081d953000c90805a0818833000174803808205bd00010480340800acf19c6ec80140360a4002a080b3cb0008a8804008001eb05e4b8800e0800233008b04807e,
  0x8053ab02114c83b45439ac02a00801ce1019dd480525995b00002b191b400042db334000c087a8c001e021b10006202a694003408044bd0003848030080267b04299c806e0851d9d0000f8802a44ba2400a229b690001e3740d4004c22ca34002a0a9128000c188730003c08003b31bfa38809e080253d0219bc80408b0044002c039fc4005e01c398003808002330073d8810608001e7080025701269d000c020e8c003c082be730002f4804208000e50d228881740805efd02283082d203ce0c00940214bc007a08003fd080042500535102d618a93c009c0801bef000a94801868f6d4004808001df01999c80a00802335030444804e08016330c22b0801408000ad030ed880a2083ba4d00008c8102146a80002201d9dc00067ecff0000209c748f000014800c08110bd00025480521a6f70001a08009250027ec800a0990480084,
  0xb9258b0000048268048c6c01940812e2f00010c8016080e717000d088054028bf000240801147008ce880240a3200017c08000ef02fa5881c20800e7d005f1480de328678009c43c610000a080016104c614805603e5f00036080b45b000614800c02b034000a080444b003b88804e08001cd08005bf00fcfd0002a3aae800400800419030df8804256fd2400360437e800600800139048378800c6c3990004808695570000c08008081d4b9000430855001a5b0038c0f3d18001e245a0400ae2694a000be2594ac002c1a933c000c08023c9079e148016093a3800120800277037974800208d276d000020801008002bd046e00804808031c3045c9080660800d1f01a55c8030080b4130039e48032085dc590000a0807c08006a33845e8801e196044003264cf7800c6126c34006a080305b000978800e0cf8e4006c080009515c7b480de08052bb000598822e,
  0x8002ef0199ec802002fb6c000a0752a0006008001cf46e2a080e603763c014ab0f480001808015371a8810805a778354005208018d1002028813e0b5434007e0801e6d130c80807a0800ffb00aba48018080004308000a30489dd001e080172701ece0804c0805a110142f8804a080020bbed8648064080ca75002034808008b774012c08018a7066afc83280805cd10004748302097b80001c1a1d0800a41330000066080144d0071b4805e08000951d16a8801a04f904001868fddc0004081cd290000fc800620ca0000360804ea100108c805c080033703e9148036080128f038ab080640af4e800020688e400a01f764c00845cbd340030080048100594c80680800cbb05299c802231ced8003608000e308000e93dafad001e038340006008000c506ee808048080a6bb009c90809008004eb8058f0802413ee5801da080065b0075b4800e4715c8001e72af340090,
  0x80d27f0019108030081c477001e5080ca084fd6f0000cc8096080664d0027f081a4080933b000858801412a880001608028d90b4bdc80b0087327d00008c805408005030e453c80460800779b1bdc082e80eb890015080bb30039e082a0bf000424802a08007d32773c0803a73b5f4000808047bf005a74800a08003711f6c08800208016d902321c803c4e87d4000a08004c100f348802c02eb4000b4073b28001e0f881c0004487adc007a08066070222e0819208087170001fc806407c6d4008c08192d3000a8481480800c950b886c811a02c658003853b888000a09e4b4002408031a90701948032083f545000058803a05dd5c0006080205f0009a880a244d8c40068a8ef5c003a0f7e60000613ae7400140802d7100560c80600c0b74009608090e900cb80853201c4dc004e040f80002a07cdf4006c080006508000fb155365000633d188002a,
  0x80082921e2748030080061138b4648042421bd8000820fed8001c1284000036080032b0278dc8006080035f1514b88086080e7670007248010040bb400b411e4dc000e08001e70831e8804c0800fb3006540802a08009f7087cfc800808f9e40022084ac80012371fac0006080064d009708800c081ab00002080328d00cafc806a0825127000888800201a504006408061c902637c80a20802aeb03b2c8805a073c8c002a592aa001320801a3f018f2480a4c4709c00360813d9b001c28808442cac0011208036e9036ce483560807169000e3082bc08056ff00e29880500801697009548800a080438d01fb24800e081d741000628801e0809fe500379c8034080152501949480540800a990c818480960800e95019b3080a20203640014080090500878c803408022bd02715c800c084daef0000848006155fb80002019a2c0010080009d0800137016d35002c081c9e7001bd4800c080403f053d44808a,
  0x2121b40054080f155003a14801e08035650391b0802c080006d07df6880168bc9ec00560f58c0001e09c4d3d000014807c08000c7059cdc821864c01c00340f5d3c001aba13c000b808492310003f08006080042508af9c80200800acf005dd480582dfc2400060800b9b100bd8800e081430b000ee480be065790064a044e9c0036098f75d000010801e08b8ac000a080cd150026a0803008000f1010e00802a081fc63000084805c0853d1100025c80180800f4f56c2fc80040832a6100006c80300806b5f01d754804e4bd740002c019ce800e83e9c88000e0c605b30000048028080545300defc8272208108022281acf4000a08000d3012cf0801e069d5c00140803191007cc48198080481d000cc483600800107080079f011b6d002a0e9d88006a08012d1007224802004624c000a083f8dd000120800608011ab000c9c8078091fe57000024800208044fb04a42080ac6c2da8004e,
  0x8000173593a0c0e0080085f055b20803c080366d0015c884ce08602c0024186cbc004608014991c19e880180800137048048804a086bf4001e1659f8002a0800191008d2c8496080163d04ced8802c2acb600004074508000c88e9000006080014b08001f300e5ed0062080033d006610800a08001df080023300ad65005413e924001e0803b0300d1e8801408181a90000d0804c052f6800c2bf6ee400a810205c001c09c0b40084081081700279c802036b164003a0584d0003cbaf018000c218520008008168d1000aa080cc022198016e02123c000408037010007a48012080002f1e7c80803c184cf800300805aa10054d8803208007e101d63c801c08137b900234c802c61f99c007608001a302aa0881e216c93c03c003c83c00a008099bf0003cc803e08006c5034f488024063380003a0803c350011348036072de00048080035b0bad50801e,
  0x5b9bc00203934dc003aa797d8013e06039c00024f1ae80010d90b18005c01b9e000b80801139001170809e08665590000348084080096b2a719c80300802e3300054480940801faf126d44800cb06a3c0452b27cd80016aadd2c04e00242c40006080353302a6f0800808051d30011e0801c080485b0020588008068708000c2c61400022099c46500002480fe4af5000018080144d0024b0801c08001e703c618800c080015d371580800cb49d980014248fc0005e3dd90400740629cc000606199000400802db5003e70800608009251c9314802c08001cf15617c8036088e879000040801608000b51cc104800e27d94800360802273000f44802e08072a3000390803c01fc680054080bb610017d08038080878f000e20801e08029a108872c801025a9f4000e08023f3049918806008000e9048058801e08a438d00008c801808001e7009ae4802e,
  0x80040702709c809e19e3700010082b793000090802608026d50052cc801e084218002808025730b5bd880263c7c9c001608002a1b851808032084000700007c801e0802911000ee0803a08016e501101c80b60800089080022309bb0103ca3e9d6c00f808003370111ac801808296d10000f480040804b250005ac807e291a9800441a95c0002a080018d13dc84803c49360c004e59b9b80028034cf8008008046a901e398801c0800eed0875108194ae999801680adaa89000008808808da2a300004880420800593047f34801a219c10005408012530466a8801e07750c002e080013d56c250803c08001b700d36885cc08001190b5640804e0802fc309f56c802e08021490ae3d88032080b82d0036dc80600829093000094803a08019c7002d9080080800239010ea080160802ee700680480600297e40006037728000e32a2fc004c080118d015294802c08003d7013fcc802808000e50800269023ebd005403c354003c,
  0x120ed000e4080245f00d3c885e22d743400f05dd56c015208074b10055c0800c256268000471aae0000c1615980044059480007216af0c000a070848004240494c00a2080715f001a40800e080422f001244802e064fc80068080de77002518804e76edfc000603d6700016080003b08000c52400cd000808293bd000584808e52dd48002c08001e705a8e080880806ccb011670807808007cd306060803c08004c707528880260810b55003cd4803c0e26b4007007ae2c006201b140041e1aad44001202b0200036382f2c0024080715d01a43c801449b52400180802f4b000814801e092fc80006080939500026c80781dd0bc004819e62c003a080201d0125e8803608009c7001bb4804a0a8aa80204080c9df00449082d41d5ea80018031008004e0800df300b874801807d724005a080004908005cf066ac90006,
  0x80007108001190cbac1002a24f24c00da08006cd003458800a0803ba70054248020027be40006065af8013608000ef582eac8084080fdeb0024cc81563c5aa803541521300008ca07000042080033d0f789480180bae0c005808000e50104dc8014080f2930029a4801c1361dc008c0e67ac003c29bfc401c603b2200192239dcc00320803841001ac880600803e2300ed08800c0804bb5030640800c1c00a8001e01bafc00242002c4001808011d100163c80128ec69000100a37700038080043f0037c0803c08007370a0cd882b8080477d00048882c463cf1000060d1774004c080295d000564804e08001e7041250804a8a211c0012053b8800300a9af80004080046901533080420804e8b0043748024ce157c000801a56c0034029afc005402f70c000e61e9580094081ca030012c080302a43e00048,
  0x80015b9845c485b408713cf000034800c80c74401d40803a67002dc4802806bab40002d27cd80046081f9c00120807d1b000228803e021a34008e0800557007ef0803848be40000c024ab8003603124c0036411410007c080060d003078805a0831e8f0002c4813208014e706fe40802a08006fb018b6480180800335006abc800608018c10087f08026086750b00002c80280811d4d001ee4801e0800d81037ae8801408006650057708034082847b000348802a02802c0044080011507b55c8052cddbc8003203fe14001c4530e4001e08019ab08787080ae080224b0006b4800608004cf080069d004219000c0800989254df080602ae5b0003608005a70036fc801a39d210002208545ad0002048026080009723b9008082c7c11c00320b6c3800706689280006080125f018b94803c080986f0007ec80e60800a931a624881260859a730002b48064d67f6400480800dff038f1c8042,
  0x2a0bc000a080386f07375880a8080100f35bba88054b38fb00044080015b8e62c8803c069730000408001fd0c7cf8807402a58000824c86b404860803d4302f5b08096060c9c0014025154004808004ff69e63c80220800d134786f88050081e07f0014188060328c280054080a0790047c0803c04cef8005e08000490361ec80c008001df47c124800e229190004e082e02b00009480de08004fd04cd18801010f068000e02cbcc004e01b5c00048080080f34f5b0807e2b6d6c00dca60a7c0026587db0009009f61000a2034c94002808b7f7700006c8038080021d137edc806408006fd0044ac805a080037700a230804a02b58c00060819dc9001450800a080326300111c800808068b1003404809c0210f400100806ceb00af8c81560811ba5000be88006080004308001990d5cfd00b609c6d000220800209080035900ebd500080795ec003c08083cb0021448088,
  0x8006c5013ce0807205af9c002c08001bbb66d5c800405e17c00320803b2d00a8f8804209458c052e08000a708000e32d1df90166081bb3b00008480ce08007f70119508022080094d0032c480060800287008460805c23a7a8000a080026b37c4f4808a080032b015fc081da096acc300002480440800e570ebb04800408018551761fc804408004fd008d748006080d3750018c8802a0800d13008f5c804008031910103bc8068031aa4009c4741dc0088082354f000d5c81340804031000eb4802a0800455009740801e0800679a4900c807c080008b08001cf04d70d00e0447db40004087a3ef00015c81b0080556300152483d208015650219c080a808069e50015908044146e880054080005933cf40808838f0d0000e2f732c00a01af064000c0801a03010e0c801a0279e80048080048b00ba9880100375a80020023ed8006c085b4000900801c09034ba0805a0803f67005bb48228081023b0011ec811ec044a00032,
  0xd06bfc02000e35cc01f008010af0046148284080a6d5005194801c080048b009384803210e470003a080189d16be9480a80e5df4006e0802b3100adf08010584010001808000e3232e00811008082d500afa0803a0d9f140024080070951018c800808035bd01b784802e2b62d8003c08001bb029ac0803e080d8fb0023b48036080b281004978809a0800d5501026c802c0800209066c7c801602bce000960985d4700000c809037bf2400aa12640001e60f360400300800fa100947c84420801f85000cf08038080815f0039a0800a039204004a44c63800de08002d70800371023285018a6f6a68003c08006f1c8e350802a097af4000e01c18000120807703002ccc8016246690001801f800004814997000960800e8f007d64801405d4e4007c075b940018080830b000c0c805c21c3340022082c7530002b880600252d800140800409083f908118,
  0x8002cf021aac8046081b6230016f880260821e6f0003f480062f123000a80844707000040809c08286f10003c8819e08569cb0001fc8190033fb4002604312000900801b4f001640807e1b2aec00520800abd030060800c03e5c8002408024b50198c080960238d40030080151f2eeb948048080051514e95c8054080e81900039c801208a4eb70000188084086370001e0800595008d3c80121800011a1c910805c5e43f8040c027ba0014c08008712d6808801608005f30e26d4804a827078003408003d70041a0800c1f98a80020080024b023eb880101ca2c800180800bb903a878808c11b1e00030080044f2540c0803c113b2801980801ec50d3748801608082930035048032080007f1b74a8801e080ad5d00106c8052080089f0105d880a80800125156078801e080384100234c806c080015d10e384803c0801aa709da94810e080215f06ba3080128efb9c005c08001610604dc805a0801319022e208016,
  0x8001df00e8108016080071306b70c801e08005650094c88012081c71b001344805c060a3c007602916000bc080130d0041c88054da38c00030862f60001008002c50800443008641000608000ef1e1d048012080006d03b55080b603ba94011440d6d4009a080134502638880ec044e30012a879aa403bc0f0b9c01aa0806c31000410804e08004552cfcfc800c0800ed102d6a4807008481c000c067e9c00b4080170f05277c80063ec5b00030020070001405bfd80060438c68001008187750002588200080006b0800095026849011e02757c00380800e710313cc80180c5386f000004801658d7c0000c12d9f8008a03d98c001808018df00528c801e08000f1065ad8809006f8b800d808872b1000108803c080045d653ca0803c08011050038e8801a08283d50003ac801e08000470a58988034080202904fa7082cc080051514b62880e877cfb8009e08002690b26cc80fc,
  0x80189b0109fc801030582c00840800c77001584803c0795b4000808019b101e4c4800a0397380044081e50004608000bf08002f90369b5001816c71c00e408000fb0220ec808abc1d38006e30400c00481613a4049c1a582400a401edf401200d2b9c025e7225f00022044e1400081836d400640806a7500972c8012080c0d9003e708024d50858006e080063d00925c801c0804219005fac800808ee939000064800c094028700002c80169c2fa0008a080095912015c80500971cc007e08e8de70000108006109c8400a0080123710e42c80380414ec00160801c4f0020b8800c02f970007851e7c0029408034c90814f883380375e8035201dc1c000608b0821000048801408018d710115080062c3864003415510c0044080013d080018d015a05000408428950003b4806c021f9c001a09cec0000606f1640012,
  0x85e9b500023c808222e7e00006080bd1700123c800e4d3cc8000c08005a70e0960809408002dd8ead1880da080999b00cd64808219d340001e039594002c0802911024fac8012c85648002e080665b0002f48036080006d075b408002b80edc0004071424000608000ad080092b019519005a09910dd00000c80b0080132710511c804e475cd80016039e04002a0808735000378800c08001cd010aa0805650260c0004152f7c01620800b2902c20883380adc38001c0308400026089a6b70000c4808811474400180747b400900510b401c4025204001e083a50001008009250031b08008080715d00e3608022035a3c0084029f4c00aa027e0000400801fe1002e8080c80800557010b70803c0832b1b00018880644f57b000020801a6b0008fc8184080000d12a73480200800d01006374855e080153d011d58810e0806f79001114801008359c30000b48068,
  0x388dc003a01aec8003603cedc0044036e14004833dabc0022562ec00060073f80000604482c0012026a3000200c715001420de74402e20813ae3000348801e08001af0086c48002080727100231880422c195c0010179ebc0024080153d000d5c800e5f5d8002862345c402940815f230001a4804803732c0020082939f0001948022869cb8001409b4a39000010800601f2940004084140700005480421765f8006808b4ca1000058801006a548002c0ed6b000040d9728009e08000950800137052e2d00180832d0b00005c80421b11d800520800313015e0480b64225880036080fb1700031c803c02b57c000608d9b800c608069970153d4800a083260500085886ba0c7194005a29f2b000800800653212830800c11a4d80004080010f010a10802ab3eaac0120080008b08002cf03912d002c,
  0x39d8c004a03ce0800541100c000540802353000cb88030193b38007808a36af0000c880342188200020080127300c8e080241cb268004e08785a700019480286e3bd400240809ac700cf3c80260806b9500a6788042080d117000d6480ac13527c00c803639402820b34b804e0080bfb900093880ee41d984000c08011a10281f4805c06f844003a5f61a800120808fb3000234802c080316d001664808e04bbd0000654011400540975840012080022d00ae48801a08000593a259c80224a5e60004e080bac10001a48002082b72f00098080420ac1cc0048080035b58b844801e0800b29066e9080b40814bf3000118803a08004a307b0e4809cc7977c02580800d010ec46c811c0805ea501613c80a2077a1000840800ab50500a8800a139a1c007a081567700022080d2080010d3462348330028ab400580804f6d001134806006d64400f8,
  0x800335040704803c0800047080010114efed002c0803f91001264801e0803833000718801801b0e80034049f20002c01c70800a8080395b0017388652080008b01c85480260256a80142089c5330000b481c208020630146408002538754004e0800049237ee0801e08008210111348018080055d13201480b8081d5c001e14a288004202be24000608001c102aeb88032081087d00206c801c9f8bec00060800f4f096150804e96e4cc000c6f777c0008024d94003008001a30cd064802a03a378004212d7ec00400373a4000296c110004208019ab003df4819e189a10049c080e97b000d38822a4dc554003608003b90724a8806c08170e9000140803a06eed4000208030ef014168807c02c8b000060806c6500198c800c2288f400060800ffd0025e0800edb493400b2080004708002d7089761002a044a54005a080595d00d8a8803c03b7600012,
  0x80017b08001c9027b3d005aa35e8000120851c3100016c803405e43400d4afcaec0354080841300028c804cd5b22c00de0800d3f0114f08012088b42d00003c801e5aaf50001408008f942f1a880120d9b1c000a08001bb01d370802a080c92f00012c803c080553900030c80020f96400124024b88001e08149b10017648042080223900d548808aabf17400f6084821100019880ce080166d005adc801c08021c1006264809c081c67f0000e4801a2c47280078080095919ff288016179a24001e080bb690064e080200813fbd0015a0800408001750800269014629005008003fb00e0f88100080025700703880f00800685006dc88578080099bcb219880360316ac007e08001df11090080a005364000bc0807f19001078801660387c000e0800bfb02d200801674bf44002a139080005a080d65d006b04802a0800c07091b788006080062f08cb2c808c0807b35008ffc800c08006bb00ad6c800a0286f80012,
  0x3138c0114080100f00119481f20800959024030800e08155890001348006a5d7f800240808015011fe08018be2eb0002a08d59a7000014800408002c502dc0c803847e3fc00d60805077000fa88056080ca25006734835e080063d008c708026d4312c0070095caa900000c800803ab7400300c04e4009c080de9700163c80b408037d500088c8076082a6530000d880d46bb00000220802665003bdc803829ed440004080baaf0006e4803e080511700c1e8800a08001c115444c80a8080029305f07c800c080b6a50004ec806608001193808808122080599900091481420271680068717ec800421d2a14006008034a5000fdc814808002a10800301031f8d03360837da500007881580800617591ce8812a1285bc008c0247f400060800c310158808016080044946f9ec80501322840094080f6400608a27fc0012685ea8003c38a2d0002608000590feeac808446426c01d4,
  0xc697040078039a640082080013d080028d01d671001a65f834007e0801b05099ac080720719a4002808011e705b86c80aa0822dc50001e88012080e08f002f5480465168e8002a0621fc02ba03f7c000645c338800080807195000c08802a080a59700028480340808f1d0005f4801e0801d7b006b70806e080158f027674809604574804c20801ef71190d480a808066e300283c80400800f073c2e74804256f6d000020807b550024d4804e080198104943080a008099310002d080620802bf3019c8480223de378000808008ef006ba8800479461000384ba96000523d9614001a080011b133f8880040f2340005009028f500002081d259801400de08000c12fae4080187e705000060801f49002a6c80080808d5b00b3d4802a04cea00040080024b0260a0822a0802063010d8c80664a5d8000400801a8713cb00801812aa10005c0b60a80004080077300ca50805a,
  0x5ec1fc001e0415b8002a025ae4005e084ad3b0000a8804208003a900945c81880826173000184809601c8c801900856b790000a8802008000610dded880780809e27002168802e8e53b401b0080088323f19c83c60800067080015d025e61007e13b6e40044434c440012080470f0005c8801c3ae3c0005c23c2d8009408b4a07000060801e081b36b0000e4800e082a2690001e8801207123c005408d2cc000a0574c800120d6ecc0092080008b0df220806005e1e000826de54c02ae06a540003022bc20003c021208002a08001a312f23c80f408006d303042c80ae0800dc7014a90800c1b6f48003c0800907108240808a080009747e284801408005cb012484806a0806b2d00033080300806df70005108014080a0b5006358802a029f9c00420800a3140547080782ed7e0007665d24c00cc079974030c08095b7008184807808008510155ac8038,
  0x8003a1080040f004fd50114080290305859c81aa08005fb0667388350cdee780072082034007e0801d3f0ce6788010096b88001a084167b0002bc8052409e600012080018513ffec8032088c80f0000c880400931380008080110504a108801e0800cbb002434800c08010f108944c804e082ae6b000ad880b208175db0000b4804445e684007c024b4c0008071e94000c771304005207b9d800262d8404001e031460001008003e502a0c0801a0800551027e6c80c6080043f00b7808100080016100cd808018166470006608afe401be4bf2f800960800d03040c548064080329900a08c816821d3ec016a0e6a1000dc057a3800e60804e9500fdcc80fa08a5ac70000188170124828000a08003d1219864806208085ff00304080229a18a400740800f25007f3c8004081a08300009c8056d4e0a0004c129ac80030050ce80024080002b08007f7057ae1006e,
  0x80020b2d056480360800f311c1400801a294e2400163f1e60001e08f07c00080802a55000604800a080329f013ec0802a037d1c002a2ffe98000e05d614000a0b6898000643a394007208003d701eb8880d216fb9c003c43578c00540801087097014808c31e9dc02a62387500412081b383000b948062093c8c700002880040804c6701d76080080241f0004c08c31f700001880380802051099b7881486e470801c80ce4a80066080010703e01c800e3e374000180556f00036080263501033480300845df70001cc80220800d0f8826008008080078d047a10803a2146d40002080b4dd000658801c080004308001cf0362410194084b8ff0001d880ae08025bd0658cc8072080259300126880161f488c000e0801a03001ff0801e26da1c0016088368700007880126e2fec003c031eb400a208000bf27f768813ad7236c01b40800859714a44806c,
  0x11ace0001e1b17fc004608008f50024a8814a0ce9f4021c12bcdc0218103f54003a080055d00f468836e08151b50017fc80180816c8b0004fc802e080010704a100800e0b7fb47000004802e0816b3b000168805a478bb4005c06e4ac0052097305f00001880142045300006096dfc001212f3a00034080004908000530cc58900180800409ab7f08802c0802947016f10802e0800d4f1166ac80062622a80048080c42d0009188008a764580090021e7802b203a89402161e3c8804b6080098f018e1480880801a8900155480a8080ac7f0002f48006614b200024080065b00241880124a07b40006080044f04564880060ab2ac0018056b740032080ede50000f8800a0a85ce300000c80626eeaf0001608097c30014c48012080122900cf6080262a038c003a0843cc7000060804a08005cb005d1c801208001153cd59880467c365c005c951e2c001c,
  0x804b77025728801e028a1c00560800cbb005f3080101f1f7000320802573000674801e080046963779080040e2b78003835a2f800180d7d88002a9383d40064080010f080048b031c2d0026081d8730001c0807202971c000c08006fd02a1dc80d00bfab401460802a1d0008d88004089ea7300003081040803f7d0031a8801202955400960806b9f0005788012028784002808016bd043194804a08000ad08001f70729d1003095abf00030080014b088c30801e1f5f8c00042a4854006206c90800c002d09804120802a8302828482fc0806ceb0018f48016080089b2c3ee0801e03249c00629ea6200042cb9a04003a0800a7b04e768805a5875bc0012080009daa39d08012080264b049d9480924f0648003c08001b195b8d0807e0801fff05e89480644f00ec0072080003d080006d04b2e900144b6ac000120865d910000ac803c056bdc001e080a511000a188024,
  0x80215f000e58807e0800f59023a3c80720800097026ec88044038530008a68bbf400160801855006c9080080800c8300f46080163b583c00320804eaf01e0d081e008002e3186e9086e20196d4001e023a30001808002f5b83b6080200800607004420804609002f500003c8032135010001e08001b1050c44801e080010d06a1a880040800293aa12108024085818002626d9bc000a08032ad01750880140807685000f20802e0808639009864800e574588000c0d2af0002808064f9001680806e9ef0fc00d208005cf0131008004080018d0240d880125149d4003207e41000100800257147e108108082bc7f0000c080121ba47c00260801849005930801608193e7000744800e1a7da8000610192c00460800e2f0031b0803c0aefd8005436efd000242589d800ae78c084007811015400ba0523c802ac02b950032408016d30141788018,
  0x36554400184a6c4c008a08002e30468c080660804fbb00513c80020c81d00030171df000840807a93003e788024080e23d007940801c080006d0800185026dd9003c1eeeb0004808000df28ed8080ae0b5fec00fe0ccb48016008083a70003488036080f781000f24803203c4280042d61b7c0058084d06500026480cc0800a630c65f4800608220910000c08020082b7cf00028080400800199009900804408008f905717885b218ef0c0076080211301dc58803e08027b3000d8480360e59400010080236b007260801201ef9c002001a93c00040851ecf000054804451eb9c00600802fc308b03480040800f254be88c8056080b5df002ab8802e1b72b4001408057470311d480a6080346d01b198802a025e3c001e3e572800ba2a2724002c0807295000e148030080036d1a1cc4805408006f703cf2c80107a29d400781393a40012d12830002c080179b000b488070,
  0x635c34001403a48400221f2f30001a1ec4ac00165a2df0006608027c50051b48042080050306dda0803214d364048c08004cd7d1e44838e1b18480164154f40002a08006493b455c801e0828bbb000230800a7a0cc4001408000ef1fc2dc80540805afd0081ac802808004a91011b480360808bdb000510800601ac0400500f1c7c00041d3ebc001405c45c002e08001af00bda8805408010f3010a708074080305b007318802202103c0032090c17d000020804808003f5094b1080160808b9100024c802a2268300042080214903fbc4803e0de5f000e240685400380800a3933658c801037f53c00080800c610116cc800c08003e50694c48016a975f8006205198c00900fd2ac023e5b2f18001e4233240002080442300192880281fa47800020800a610c868c8048082d1404b46ebd34002c5f90d40010,
  0x1111d00006049874001e0804fd90022e8800610e79400a008008cb001c5c801e01c980000e6a411c004008041f3054ad480380800dff010744800a0801a17003ae080420800175889b5480367bb8b0002408009fd7359d8806e12acb40016352860000208036ad000e6c8018080020b022cdc802e09a590008c021488006008000c5080030101484900dc080003509060080180800c5f00aef0804a1e32bc005408020b9000bec8118080006708000ad5ec29d00501de13c00340808759013f2c8036080125f0033f0816e095d2df000024815c01c554037a08000e501c3a8814208559eb00008480ba0801df5001950802c0214b80072081224d00029c80a2122410001c0800b8d0298c8801a0b687c000608006656ff6f88030080096b73d788802a63bb04004e0aab48002208002510663848006083f7970001388054080080f007dd08044441088003c4c0db00030068750000a,
  0x8e5e70005c0807663000b18803a081003300069c80d2080009db247c08188080303b000910811808008291de20080142d1a68000c0803341002d4080ac97b2e80006090fda500003c800e21ecc00022081678900216c803e080046308006df004d81008408074fb000fb8800a9fe5a4003c080098f00957c805c04898c005e08a7a4f0000a8807250c2bc003896eb3400043b38ec03b60804d9b00b6f082ec080055d7ca9e880121e5afc007410dc6c0046080085f002340822a0ef6d40004080011500ea3c800c08007610058ec806e0509f000060806b2d00274c801e20cc1800160324e4003c0800241009264803008006790205bc81020ccae0001a08000c5011ee4805478b0240048080122b1c3d9c807008035d501d09480440800b29002e7c802a873118004c080509300072080420800f6702049c821604fb3001d001b3d000120803e65001bbc816c080169f0028a482a2,
  0x7f5d1c00060db428024cbbe9b00012637ff4000447c1b40024080541900972c800c3fb454000c214d04003c1cfc74000685a77800180809f2f0085f88062970ea40058bcb8e400da08008ad00329082b80b1f400222082107100008c80d20825f15000e38803a9df62c006e080adf300ba9880180804223018a58800a080016708001f7015295000c09b3f2b00000c801e6ba45000180267c0002c08057b501275880340800239008880807e1b2de4001e080017508004430173b900b4080398300df208126080202d002afc813a5f2ea000ae01edcc004608023ef009c78801205f8d4002c0423440036080d9ff0002508010080153d2e9a10805a08005bf006e1c80fe07088003ca20202c003c10e204009221677001364caebc0036081e97f000588802c026fe0004296ddd400060f563000240a3408001c,
  0x9450e700003080324c58bc00ba026978002a21302c000c0804c790093c4807e08028030065f08042088d3c10000ec802208006c5146f58803608002e3005ae480120800b15008778800c457c8000080845caf000050805812edc0010a0800065106fc480b2511ab8010a3776e4022c06be14030c02685c02101eb45400080c1afc002808008714d39c4803e0826b7f0000f8800608011d120194c8034a829c400da080024b06fda08006611b6c00220599d00060051a500008085028b000080803008001390d3220801c183708000e0806d2b0005a4802a0806371022e28808a25c3c4000a0800b65019290800808006f70035c0802801db50006e082feeb00008c80660800d03001738803a05c10c00620e2cf0004608001fd630ef4813a590b900102083559f0000dc802ad8c248002a0fd6ac006c08018eb0172ac803ac214380422,
  0x800b1107c8f8801208e3f4007008003a10fe1b48026080006102e0d8801623e1640026029aa0004290161c00280800161bce0d4801a02f878032213b48c01a608048e5000e688268080ffa9001e7880449a8cd0009608035330015d480060818fdf000e088054066eb0013c01f4e80072080a44d007284801a081d000030530ae0007834cd50002408017e1002a9880240800653018fe0803c0800f4714229880400ab0d80048080001d080039719f489003c080594b003a20807802a030000e0817c590000ec80040801f0f0036b4808c733e2c00040877c2d00002480507c144400600d0144007c9c87fc032008006b9002fcc8312080230b006490821445f0d800660801af3174dbc8020081ed73000254800a0960ba90000188030086a0bb000048806008002c505dd38802a080026b03c5dc802609d5fc300000880040802c410434a080304635c0003c080214f07c308800c,
  0x22d0c00960802405000a60806a06e46c00300801565008f1c8066cf042000060800a61010c5c800c01a364001401e47c0012080005979b8f080347368a8004e083050300047483200828745000a3c80d608000e308002830a89c101a00800eb758138080340800c9d08899880200302f8001c0801bd1002d608030080031d1728c080683afc90005a11ac44003a0800097092058801a0f5aac017208052ab0014d081da0800bcb589e3c80f8080432500175c80160802e9d091b60801a0800cb56af36480486f4834002208acda70000188050138bc8003c498ac000123206d4001e0845769000160810602235c049201ffb000126b03c400ba080006d08000a7057bb9000e4f8d4c002a6309c8001208188cf001204800c081d07b000e14801008022bd00218480326b64080030080120d0019a880520800de54f374c8096080019165d0d88036423a2c007e60e3700014,
  0x2ded98001808004bd006ef88004aed2f0001e441dec001a0a4020004608000950275ac803e0801e0700f4d88018081073f00024880b494f9c0000408241430002b8800205bedc000a0805c7d001c2080023aeac4002a08013af21ba588036245d1c00641e04bc07aa3ba240000e0805ed9011b6c80240801223025e7c803c0801471019334804e085d5b700006880040800853001bc080022d99740046040e900026082135b0009bc8012080286100154080c01811c00060cbd28000e21fb18c001e08004ff49cf8080720800eef02c5d4800e08000650f9580801c0800b7b1a96b8800229bb1c00280ecfac0008c5fd1400840273dc01cc08641830000e480385a53b400fa8833e000e00802b4f01c4608294a30918013208001bb08006cd00e05500423e95f0004c080e4eb001158805401fe3000320b488c0004081f0d5000ccc808c,
  0x8002870e7594804a2191f001ea03e34c00060ae210002008005cb008570809029f8d001daa08cec00dc08003df01a9c4800e9288b800ac05331000ba08000ef08002ab0d89b503363f29d00062074824008204495800849e790000380ed65000a6080035508003ad00c1a500e6080dabd000a588010088062d0000788054080393d074370809c080568901a1a8803c08005d1356100803c8a5688007a0802e070161e48042088af000605f2450000605887c0004082f1f50000fc801a08000a33d4398804808032a7000ea8834e04e07c00fa0800049080013d10846903a4a84c60001e080013708002e303b7050022067c20001201e02400b60800ad90dbd90806a949a1c0068080398300065c801042237c00b408048cd0016bc801e08005a7003f48803c08005cfac5f30807882d34000300800cc779c62080740b65d8004616f91400140808c8f0061cc801e,
  0x82a4ed00027080b403484800f055e3d801221214cc007e1a123800cc1cd8d00046080010f01ee64800834e07400a6080013300bcb8802c087dabb0000b080d00800b6f05e0b08078025da0003c8f770802060800f073a585c818a03c138001203fe940032167d80000a08002c50a4ed480024bde8800e80801c990251b8800e082d485000a048004023d9c002408139c900354c805a080232701bca88002082bd7d00006482440802c8100830480020431c80066080067908a644804001a1fc007e32b6e000fe04f5d400be08006830112f880ae080025704416c80ce080017f08002ef0251f103101c3b9000260ff1f400400801319024dbc806c08013370030b480205d70fc00040806bff0125f4803c080052f0243cc8018080035b02613c8020087e5290000c4805408047c30272d4800a0800923010f80801e08007d33cca8c800e0822c15000db8800c08001a30a79f080d6,
  0x183f58003a17463c006e081f55f0004b8800c08043bd01edc080280802291000690804a05f15c00a00802ccb04050c817601aed000ae080058f01612481661b1f98001408060f50028a080b4080003d0d2a78800a6a917c007808008ef0053ac802025a59c004e0800a1f0025588082080005303e544802c0803cdf000af480640943d401f8356304030c08022030b297480180c309c0014c26c5c004208003df1dfb10801006f6f00054254868000c080006d099cf0808c0263680052d945bc00b60800f1700227880066e470402c841631c0024080060d002e1481140800191357954800e6040600096080ebd5004694801e0809b51002d58801e084949b0000bc800c06d04c001808a0ef500001c8036084887b0000888004080005908000e3394801002a58713c002c0b0354004c0802f7500501c801408002c502ba8c801808781930000ec8040cd4364002a,
  0x80011b0800137047fa9002808755db000108801e0808edb0001d480800add04017225ce4803f04cfcf8001e0667a4003e04a560000a080507700846c804a08583cd0001e8804c6635a000020801cf300c7648010080012501b444801e088478b0000c080560804289014e84804e0415d8000608007ed371ee48036080006b027c808048092cb00042040894002802880c000e0800115044b0080100800283006360804a03637c00a8020974013216d6d8004002b3c800600804a450040c880aa08018f5000c3480ba08010f30b31b081c001dcd0006c0f7ff80078035b3800620360bc00ba080399b02731080d227286c039608015412162c0804c0800b3f008e388018084efdd0000488030074ec8000c080078b0ced00801208001cf01467c8020071914000a08879610000a8803808035a100a058802e080098552553480a80809faf00af4480420800a8b0175688020,
  0x80a35500050c800a08000c1080021d03db01000608003d108dfcc80d2080059312d59080d24e4ddc004a38ccd800b208025cf0007d480320800f4707abf081ea076c2c002a080028308004930069a9001475b30000180800239009b30803406a42800d2a35ad4012008008db7d5c1481e00800b6f0042b4839c08006a100465c80200b774c00068d7ac000306aa8a0000c08026c3048e18800a080106900963c80140804a890032b4803a0807fb50001f8803810bbc8004c3192f0008c576bd8003008009f50234b8803c080011908001d30726e1004606d3d400505845240244082e66300009c80020800cf700804880ca080025100c504803201b8300046080357701104c80440800cfb02560c801ea00d20001808015370047f0805e08026b3010bb4803e0817f3500093880480210c80024108be001ceb536dc0118081325b0032dc81bc08008f9002d6c80800831f4f000994802e2322c0002c,
  0x6fa9800ea0815dff00011481380800f250216fc80b008001370986d4812c18397c005e0802f830238e08042031f74008a080107b03a488804208033f1000d2c8038208064001203b4100042022cb4005401a06c05e0081eb6b0001bc8012080016101da6080c010bd2000440400d800040805c0500a7108026069674000a72dfb00030082904d0000f080080802f4101a3c08042873e9c008a3dff48003a0800185086fc4803c080010f1ac37c803c0804f630084e4801edaf2c801c44bb080007063d6e0009003eb800054b1a3f800080a7eb8000c113a100034a02d38001e0800151080015b00aee5007e08003c70568b080140800463080060700548906a208027af01a96c801e0e22f8004c08f5b000140820a8003a05b4ac00800800551175124801e034828000408001cd031530803002e7d000382129200006,
  0x8101c9000240803607a2d4000e01b568007e0806ae700439c805e0800e95232c80802611a29c003c044084017208104b3000f78804a8ac8140010bf2d04000e098f68002408329b7000640805208468cd000114800813144c00345762940012081097f000780800c0309d80020675f68000a1988c4001a191ae0001804bc70001e82723c004e8cd6b8004e0801e710a904c802a080013d00fd888034080017f080020b032581004e32baac00f808024cd00cbfc80de0800e2f00b3188124080069d0b043080a43e1a2802b8080ae9d006c8881da027b24017eab0798006c33537000066838bc00260ac2105000008804e01ffcc001c4d546400200ebdfc000c085f1c008208001e70ee218807e08004b108006530054cd000e0808ac7004370800a01a0c40032b69e58006aa3164c000e08003f10362788088,
  0x2e4b38006008000430fcf7880142dcf700042086903b00008c800408000fb0294cc800e148bb8007809bb2b1000008803c05c9c000282c2890000607b8dc0024064cbc00140809c3500e45c800a0aa8200020275ea000dc0a91e803b4080008308000fb0c738103020803eef0035d48154080394d03573c802c08039dd0005bc804008003f5044814801408001c908003e501897500a6b036e80062083511100025c801c03a05c002c082383700019c80640814ca70011c4801a0800049032a28801601fc8c004e080055da99c50804a58df9c000408018d9001e8480560800c95072868800403486000200800089056ea0803c08174f7000118802a0bf0ec008e02c208002c08006cd0027a0807202609c0016080004f080026903c7510006080011b09f54c80200800dff0053bc80300399a400482e5a0c000cca77bc0064080080502e32c80d2c7e45000e008000713d96708628,
  0xa349800b468365000701b8eb001e8080227f001a0081ba08039230021848014084384d000064807603a068000e08005950147ec804c2e67dc00f01d52e402180807a2d004b34821607290801120b931c002401bf0c006608000351916d080080803761041d40802408002dd847d9880100ae1c80044057a70000c081dd8b0001b8800a080098f02268c8050bcc08c00e8080d96f002b8c81340801675036a9c80480814f8100298c80fa3d21f8002008104ed002488800488c080009808018b9002f30800abda524001e0802881062700804a07858400c408000bf03591c8230406a1400220808c17001d40800610abbc006c2422a40066118b90005008017230009b08070131c70001e08011f5001014801e0800b47003e28802410daf001767a3284017447e5f402520815f2300261880be084a1e90000fc80ce2010400004,
  0x250740122082c9830003b08010d1019000fc11e4280210080014b00f768800c080015d08002a101ab810008025ab0006640d4a4002a08784ff000130800a08004cf0b4b6480a8b6eeb400080824cc002a080004f05c37880129c191c005273bcc0000e08b9640018081ec9100113c807e0805c39000448814e080d21100036c847408000ef08001e70a92fd00182a3ad40062531b00000c08011ab1b6cf8804208038d5001fc48042295ba0008823631000ae072ec4007e0e341800181472e80062031214005210ec6000680807bfd00025080a2330a04003c080ef1b0002e4806c08052970159448024080069d00493c8018080642b003cc4809cb1329c00180801163005f0c801077cdfc00500820ac002805d474000e08004c1015eb0803401ab080030631788000208002f52c3e54803016307c00840a1af40012,
  0x800fa10087a8809e080176304b4fc8006080003d155a8080061c11740028045c24000e0a6c417000008806a09d7fbf00000c80360807705000978802002109800280857e7100025880d211f90402d208153490002f08078243d000024189c380028809bc8039008016eb0b308880b4080085f62a2a08030380280002c0800425004eb88028080312d00097880380800757002f4880063275a4001c080258101c0a480083598b4001e8bb758002236f14401e8084919b0000f4808403e6e4001c0d9494001a08003cb104e30802808000e508002f9051001003608005d10c9ffc807e2d0c1800d40805e85001270815c08013ed03e88882860800b6f0056c48350392b1c000c57ef24001ca3c5fc007e020640001e084e3d7000144802408009490380c48014080ea6d0051dc80181aaefc002e01e76800a8d813080030080163d24c6d8805405c4f0004e,
  0x24e880014147020002a099b24001c2457cc00600802ff50627fc801e080285100aa88801e0801b6500162c808049da1c000c050ccc00646c2bec000608002c5080035b00cd5100a80807a930016e0804808001f30e7bd0803e084272b000044800a077b80000c080019175fe88802c082ef030000d080040803b9b04c8a8803c10009a900b250801208001f701b60c80620801aa702d4b8805408008415f1a0082aa08000f1a0c2e4809008043270010bc819a080445100cb688052b9e344002a0802a25038160803203d174000608004bd09bd10803650fe1c000c01e9a4003a080a2bb000b28804206c984018c5a9a2c02100801d8700d9a48008110684001808818c00c42857bc006c4b0bdc002a08000431141f880684c6e38007801dc4800ee080bd590023ac81e2080065b00fb4880c60800f5901addc8046085f62f00009080420c41dc0014025d44002e,
  0x8001af28dd008026080ee4f00040c800a0817065000120805ac0807c005c0d8ee40004060d14007e2ed310002c6593380054d7cc90012008024df0543d08004080017b067e48801e08047c3000e04802401b7ec002a0800bcb08a2d08006080017534815c800220e40000520802773001c14803244c6d8001c2cf4c0001e0801237005ba4802a196dd0005a080427d00258c87bc157b6c00f20cb7e0004c2b0548000808000e90d1bd880285e94b800020af834005e0800b1106a9f8801208da5c0014080023300b3e4800602be50000c0800f47110378801c44fdc00024080771d0039788042080061f5ff514802c0f14e4003a0800949003438802610e76c0018034f9c001869b7c4007c08048970009cc80c0080010f086ebc80140801a2d001a8c80cc0490e40186029758008407be3005e8080b48b0001a0804c,
  0x8009250a365080060805d19000f3c8012080229f04914080c8081690f000670803c04b0b8002a04b4c40012b2ea40000c0d00e800900809ce30080c8800a080b5e70010ec82040800061080059f04464d00200805261003cd4805a080cf7d000388803411c7300074080a5a9000488802208006f71426ec836eab2af800100677b80056019e64005494fccc01ba0801c1907cce080f0080517100564080c612ff24004a0800dc949eb60804866a8b0000629471c0016032c88000608003370f9354806e0b29f000066c46b4004e07f318002408003ad015280800a03cc3c004801dfc400020802345000ad88094080006108000d3075f31003c04bf78003c3bb140003602f55c006808022390643248126080d9b5001c8880700804e2b015a3880380805eb7023a2880903ee5f8076201b28c00187f7df4000451c02400564bf7600010,
  0x1d100003608002ab0e079c806c9ddb14000842124c000c17ff6c0010a5ac74003608002e7145158801e08000a308001f30ef24500140b8d313000004801608001f70222a88140155f080064080028d04ed5080300800a7b002790802608025930a80d4815c080037300f0bc834e851b70015c08044ab00fb38808a44e7240034080d55f0054e4802a0801a4d1b592880123ae48c00600fa22400380800d8701f88c81da0802b9900242080041cd0580026080022d00678480483190b4004c1ae2b4007e090949b000018803804fb2800e8080092b10fe488030262c08001867a508006202a64400168f34a8000671c064006e08000df080017f04da81008e08000a70432fc822208068b1000420837e0803daf0461dc81ec08018c700eba4802408001f302ae7c80d408186d1001024801e080017504d2a0808408112cf00059880120bc316700000480240806c2b0007ac80160824d630007808108,
  0x4ff680084080065b015420802c08020e70fef0880060735f40028083aa030005ac801e091a7000120f7944006608000433aeb40808c0909ff3000038804c081925f0000f080660367440080027e0c02a608014b101b92884fc0800cfb00a680812207f8f4001e08000b3014300804208011d7031ccc802803285c005a0ecfb8001e0800eed00c4a4800e08820b70000208018081f2a90010d0800c08000b508001c925bd19008201db1400302b437c00020833c470005f080360806f7d007afc807e083a1cf0003e8803a0800bcb004ddc8036080051721634880305350980072080017514a15c800604f4e8006c01ad0000240fd308000e0800c6d07b9648052dacc58003608010fd002b74803c0b1354019808009fd00a14c82a8080349d001544822208000df010d30817e08003fb1d937c81d0043d2400720804b0d016a90802a0831e47000974807008006ad037734804808068450013448006,
  0x4ca9000580800abd0ac6e0801a88e38c00220a3e18001aaaaacc004208001150388108028153ba0000808013450fbad0807008051c1025cb088340800c31034008806208010910a90b480dc0808d8500024c8002080263b001e28804e0800cfb040bec808208044bf0035288018288b2800a2080156b02f7b480300a0ac400207ff3f4006c08047350080ec80062c6510000403b958001a085b021000044800c03a6c4001e0801ad701e6e08018080266f0027d0807c06e26800060862c7500009c800863823c003c10d32400120817153000500809a0805abb000414801208001cf00d5788002080564b000ac480600808c81000244804808012b9004a54804c25cb5400f608000ad080020b02199103b00807ef100059082140801d1b006a688110484af800062da0fc009c08004c708006a1003345009608008c301400880282bae380056030c64008e01e7e0002001d4a0001c,
  0x800359538e7880b47f35f0007213122c00445d4d5c00060804f81003d888024080f9fd0001f080120754240160080033500a2fc8038080009d023d34811822bec40032080046904f2b8801c3d1a90001e2bac3400b6080a057006388800a03a32c004ed81ed800840800dc901e69080080802f810007a08072ad5834005208005e70044b8800e0800c0b00babc8022036af80006abd53c00422147e8003208262a90000f4807609748c500001880560558640010080189b0ff7d4801208007b58318b880240ba8a0004208016cf0ffad48080081698d001064818608067e500907080100803bc30048f082343162d801f40800751022760838218000117817ac80020800455010ef880120800e1d005564805e277d58001a066fbc006c3a31fc0004021924001208000e5062e8080440800049062ee8806a080033d1c83b480ea857b50001830e0a00008,
  0x8109d50002dc80360800239041f1081dc9fe33800fa08003fb35ea4c80501bf8540024a6aaf4000408000a308000ad1534ed001802976c004a0597d0006608019ab002dd4800a398490009c0805a1301132880080812eef0002188006080052700980c805a08001330bc7b880180800653c2c3788034080011905307080780803fe901284080e0cc1e80019808000c701235082d6a93e4c00deb14bf8006408023270088e0802c0802f6f001b688058080349700109880aa02b4d40028068fdc00a2a2f570009207f954002a0800c6d1b30888016731d0c0008080018502334480ee08019a30010e080c80805e45003a70807c45a6f8000e080bf4d00200c8022050f5800120802969012cb48012950bb0006617406c001e08001852423b88068163fd80022080080f06c15c800c03c0b4002a08002bd080033b012bb900020800823005944848c0800b470a8ddc81a40cb32cf0000048016,
  0x6e044c002a0801669032bd0800601b974003c03bc0c002e4e4110005608191690005b48018543a3c005e08081df002c2880ae081842b00036c8030080014bd7319c80f20806f610031a88042458834002a08001eb00c3a0800a1e731400860803ee700214080420819f390003348072080cf65000ec8841a06a02400766bbd280006cfc7440006065460000e0bf67401060800df3002d7880140800dfd0381d081de0203c401760885e0b000098803401b240000e080adc00ca0a07d0002cb0e4980060bc180800640b24d00062a3108c000ad8424800240808fb7002d30801e02c37c001e79a1180014081000f00047080961857d400ee08008a5013d28801e08001bb00906c80080803ab700058c8076033c90014008000c1068b9081da08025970248d481480805e7500030c813e08019db035d3080200239b0009a,
  0x2b30c006408019cf000e64807208096310003f08054080078b01e4f8802a080016140db748056080048b0048588004063120009e080a5df0002cc802436f544000607d450001201b5d400a010000c10a87a480840292bc000608000b30795188252465594033e0802ccb003058827c080028779e50081e00800d55042f408066036a04001c08001eb080044501d39500723c3528002606365c007007e51c005408004490074348036045138002002b92800060855015000244800c0831c8700005c801006396c000e08007d308ba088078080098500c12880d0030f48001205c304006e08004c108005cb007499002e08000f100fb6480c2080132709b3a8805408d9159000020815a0802c35002fdc80680802b7b0017a480460800833049290800c08009f7046cc8808aa3275c058808152e1000bac81c22329b0000232972c000a01fab8002c022ee0006a080335b08c5148014,
  0x206524004caaad5c000c08000b309f6cc801e0801a11000be8801408036e901d4d0804c086f280018080307d041aa8800608004ff00365480960801ca502a6f081820fbbfc00b8b1c03c0066080045502c5b08020080085106afd08076080c4b7000744815e08007cf00f6b88258083c80300020882dc081f7e10000e08006d3d83c0034080154100288c80080804d6502ed148004080a3a50008dc8042808dd00048083a9a90003c080680a452e500001080220970b8100000c801e08020ef007fb0802a0805afd00576c808608053b90038b080460800acf7bc8c48024080032b04af4c80540800d2b0a71e4806013bb04022a98ed00001808041ef00709080480803eff0017c0800a08003f103c30c86060b53200002080010108002590b4ac5005a0805245006818800665066c0016080cb9f000390800814ea60003002b1c0002e080246706872480ae05c7a800420412ec00740801f9100869c805a0e03a80036,
  0x69daac001e08021b301f33880c808015912e6558825c082914d0006f0857eb762a4003408001a508001b10757d5000608004b1009a20804a37ca54003408001fd006f8480240801ad5070e54802a02c41800140803cf7035f6080246f54b800700d8c4800c208152ef00028c800481999c004808004eb1983cc80c207a84800040800c07008190805c080db8002208062ad00143480080817f9f0009bc808202bb00004448456800520807db700f5c480062b3038005001d1680124597720007a0801a3500a7248046080089b0094e0801208000710d69d480c208005b3311eb881fe080794b00712c81020365c80016ad5fa400184bfaec001e0800233080025101866100600801a2d006120804408169e70017a8804c08008e102bec080b40800c0b04aa18805666d52c007e02477002e2080118305fd1c812c0834b6500004480ea08559c70000408052083e32100005480602d6dec002c,
  0x199980018079f080014add9b0000a084bc3d00011480020806a4b015838803426e890001220000055b5f5480786ba684002a08069e5000eb8803c0af89000c0080080f008130800803cfe0000ab7ce34000201ae88001e080103f02ae14805809a0cf500000c8002080049d0abe488022053b8c002c3eb834002408005a700667c809001bafc000a080006708c1c081c20801ee3006d1480f6049dd000cc084ccd500022880d408334cf0001d084140801645002c68800c0800fb50091f080789048e000e40801fe70093c8807e08154010001ac807208006cd03a7a8800c581560001646ba5c007e6a5d68003e082d175000064801608388db0001b0806c080009d02a738804408015410108d08048080019902116080460847fad0001a480302c670c0068477614007e0376d8004ca7ae7000180653a000020318bc001c22f23c0048,
  0x800419175968803213f784005e1532280024619f500098080135d061a80804026be0003ce05bc2400340800dd5023e748012080095f00ab48802c0807a0501588080580803be1002c1080fc0808e510003788030080158f0efad88020080a28b0042288034060c30005608000c708002771360b5026a2e8e3000c0782cb0001609391ef00000c80bc3c47cc004608002e7021660800c0803821013548801e0801db705df5480120801ec50007f880189497b8001e020574002608002b3007a50812a035d54001e01da600008139030001608024d706de0c801eabc6d800360806ceb00b2bc80323e8bf8004e600ae4006c11ed24000a08000c10d5cf0800c1195980030d52988002a08019a300750c80200c153a5000004800a169230001248999c00421522980090080f15500013882ae0f322c048070bc8c00fc1d81140016,
  0x809113006278802404ba9002d608033c10077248364080021d201d5c800e0f9620000c0804a570016488006183ddc002804dd3c009e0dbef002ac4117d8007e0804b8500296c802a0800047080021d04b0c900160585cc000608000890356d08018076320001e08000b3017664802007274c004054a9440072080009d080040f02220100c001cf800042080146b00639c8018080070900abb4800808070ab00626c806a4b0798004208000bf080060d01e54d002c02f5f400fc023c44000409de1a500000c80424b5d4800de4496f4015e08071c90154d080485be580005e99a3bc002a0804325037f50808608003b301ea24800a0804d6b0005d08024080b2690007f88054080021d68ade080300802275000900802a0801b7f00456c808a08203b30001f8805a0800359004e548030105aa40020080c2bd00014c805208037ab0007e080060800dfd003e1c801201e3f0011a3efe2c0012,
  0x80152902277881c020000058b012880ae080038f007af480ba5a25f8012e024844033c576dcc001c02c1fc00780800511507414800c08016190078b4811c5011ac001218f9f8006c088dfaf00005080a808005516fa4c080101b6c60003231eb6c000608002cf12be70804e08010bb00425c806608016092429a88034080486d00a3e08048c411f0000608002dd01ea14800e0802b970007e8807c06b7f000020800d3f003c8c80040801ab1042e4c804ad96a50002ed041b40026366fe802fe08043390101f4817608004e143df808030517520002201fe6c00960802c59001b908090080059300cc308078080033500c5a0808c1aaa480406d9cbe400b401dcac0002080169300c6708004050aa8002408000891755c080020802ae3002794800a080005305da08804408017e900e7e0801808544af00011080460808c89001e0c80ea0815683001e90804a6dad140042,
  0x82051f000b7080b0080eb3f00613080282b5c000020080001d15f340804c0800d1f02d888800e23818c001208010f3003b388004080044502d7208038143570001e05495c00a20801e89001f70808e08116410001748012080c181001ad08012080008b6b682c8020030dac00949df5e401ce0800ed1378198806e0727ac002e08201350009f0809208004c707f99c850a01d6f8027c08042230037a0809406da28000e0800a3100783480100abd4400020d7708000a18000171febf4802a3740d0002a42966c001e08095bd0015c080080ab5b000300800d6904e070801c2f5d5800020830b050000dc8028035b74006208002b301cf008028080018d0170d08006080465d003324804a0804229008950800a15060c002408003370a92b48038020c74001c8351640060080095f24f534805608013f9011c60803408010af19c038807808280070006d8800c0805d470025508044,
  0x800529025a0c807c0801543021b648098198afc00281f1db4001203cf60001a080267b00269c800409e85c000e089d2050000b880100800db700343880140868887000080801e080178d00b99c801857fcd400fc08002ef0a5afc80240800b990b59dc8294040bdc035a088f4800a208007614643bc800a28dca0001212111c006008044ad0016d4801808005a730ee74806e08038a70038b0808ebfe6a4000212217000480800337080046300bc0100a61541f400020ad830003a60b094005c0b5f1c00820809793000d80803236ff1c00b20264a8000c064ce000480801ec10061b0800808047dd000e00809c0380c8005e08006df5a932481860810b2f000300825e041e4400ce64b05800120281ec001c0800a93005d8480180809a4b0054e480a4826e7c04203a29140054bf4364008256ffe8003c0800b99001f508060,
  0x4c129c00c009430c006a08023ad088a8882ca17d0b40032080d1590003b0801e090193f00003480ee0832437000168806824959800101598e800d20800115030174803e080023b08004c100c9390024080055d6bc300802a0801b73001e14802a03f268002e080051b122e8c803e08028db00a28080640802659030c7880320801777001c84805a08002950800647009ce101420800853003684800249731800060800a9f03a82c80303453bc003c0803f3d0019e48024081c883001b4c803c1df3840054066ff40034342a740066084cb730000a880026cf5bc0004080319904ae8c805c08008bf03756481480800de703099c80cc0b790c05e808a7cef0000548072af0638000208579d30001548022048510003005e710013208002ab06ac8c800c080821f00047480080816b770002ec8004086ab790000248014082012b0005fc806a08006cd1ccd4080aa66a8ec00660806283003f20804e0800cb5001dd48024,
  0x80164505917880da0b33fc002210bcc00030080db3100492080260464fc0028080015b09444c8006097d9e500001880320954d8300002c804235abb0001caac6b8005408bb300030040dd0005c597f3800820802a83050634801408041e7003ca4805a0808c1700ec9883460803bd102fae4800c0cf1ec02ee026aa8008407aeb0004a0803e09022a0c801e080b4670051a08024080f001002cf880400994c8003c3f102000f0080009d08002c5017b81000208085eb0002bc801e08011a10058c08016ba77ac0012080402103d1d08002789514000c080377f00f6dc807e080220901191880660807e730002748024d7894c00ba29e1f001360800c91052a34827c0800359059c7c8012049b48000e084a6cf0000c48030080009502be1c801219376800480800c5b02bb38809408af69d00003081bc0803ee7057d988026080026b0501f48030081d765001ab4801e0800557028e50802a,
  0x6958f8001e08001df1fd994808c080281f004814802a5f5cf000640800bb9094b7880421a7e94000c0fdcd400480a6d340032752db80102080220f002af48474197eac02fa24e6a8006cd52f20001c08008510089588018393498003608001d3080062b013aad002008007cf008354800a08000b502bae880840800a317022d0801a02a31c006a01c60800240801ee3033ea080360a19c40050304cf4003a3865e000f0081468700210080980920db5000010801e080652f0008ec801e1e1b6800040800ac1010dd080020802c2f00f9c480040800883002d6c807e74ab5800c20800527ab9fd4862208001cd2c47808018440f10003c32fbc8000e2c23fc001e1d2a8000fc080a75700021880220803c53004c5c8024080046908b554800e081545d0001a08010080c149009540801a069c1c00960a10e00046080003b0a38cc80300352a400de,
  0x80003b0a6924805a5d2da00012074984007e232cc0003408003fd006f1880200361b8002e11d7d4000c08016e10012fc80a25d38a0008c0804f75000ad8813815b9c803ac1c7d000108080568f010a10812208030670004f48016080033503e5808002080a723000c7c80580804643000dd480266a5e8000343715680020087573f0000e8814a387c440084081abcf0002b480cc3fbdac00be02af48000e0801dd702f18c801c08000a3031704801e080008b904638801816f15800080800e5d28b7588034082e4dd0008d080500800aa9307db080581aaa20004e118dac0080621b2c054c0cbd740144077494016c05acfc002a09f3d8001eb9333400066553b000120800e170dc50c800e08016bd0140b0800a080091d0029dc8032084e5b90000b8801c0803a1f000780803208442a30000dc812008557870000a4800c25376c0016,
  0xb1330000802a2e00082357414000c03e5d4001201bae000260846b6b0003d4800408010032069dc80360802b97000a20801a0c05ec007c049c2c000609a2a800ae0f942c00d21cde6800540fe580001208016db04b294800c38e29c000208005a7028cc080100845eb90001e080360450cc006808ba2c004c89930400121118280012686604003208001b108001f300bc210028aaebf0006e080759d000b2c805a080c06d003ac0804608002391b2c7c81e8310604008e080a64b001ba880a212540c001e0800287080051b005d19009c89e8f0006639759c046a0800035080003d7101b1005208038a7002a2480300800053049d7c802c07a3cc005a080bd6b0013a0807e100e140016080038f4a89f880e642de14005208035d50158e880c608003f1005a0c801a4d1c0800460800a9f663774805614d970001220d4ac000c,
  0x50d5a000500800a6109d24080400801f1b002040803001cf20005a080280700e6dc805c0800a9f13787c805a0800c4101c9c080060db37400720849a59000290803c07bd8800580803f3d000bb880a2080030500621c806608037450027a88006080051b00963c8012080a10b000738801e318d5c027204d4f8003008001f3291d488538081833d0002e8801e080431f00036c800cc11d6c00085321bc000a080004f080009508bc81003c0f37f80006129edc0038080011994f87c80b8088fa5f00006c802c0800071080023904d8350022080c9df001980801a44dc440006516640004008004636d5540800e083181900022c80465bb138011a08014b101152c802604929800703c94c8002c4461e000160800425a52a6c803c08011f514076c8020082e8b90008548012080101f00a9d8808e080058f0083c480e6085977f0000d0801e0800ffd05f82485e808140fb0000f4807808001390d756c806c02a7ac0016,
  0x200d000c008004fd008af08044080528101c778803401d3400038080031d23deb0802a08627c0012132c5800c00c393800ac05250001860803c430005c484da08003d103aec0804a083c1c100005c805e3b5a70003e080060d06236c805a087c78d00004080060800ceb4650dc801278353000160800095080046303744d000ead5148005e0801b050ddc4c80025b16480046080220306b10c802a3b3f28001a095674003437196400080fe15c00d81242a4001209ea5d1000008801c08000610d04d0801e0ea6b4000208018c1019e50801c04b438002c08004b100422080420e077c003c149eac0012080177b0089008016080540d000ec480180801a23002844802c08027190010fc801e3113b0000c080c15b00039881443c853004981007c0006c23231801c8080ba0d0033e8803a08006d9068bd4803008008f507aae4800c5fe7340006,
  0x802b69008490802a080011b4c3b3c8026222170004208004074e31c4801808045c7002bc4800c0809da5009cf480349fd35c0096080092b0056108030080050305c2b0802a87aa4c0030081bb59000474804808006bba1793c802404c05c003e08002414815e88004080077900f360800e293aa4001008067ab00060c804eca37e80044080416b000dc080c0263bc0001c08000430d64e8803c0bb530000e0803ad5035c5c800608005a7002a0880c60800bc301816c80b8080b687004bcc80660cf660003084f240008c076558022c87b01000660474b405de26eee8000a0800e8700129c80240690cc008457ac74004e0337f800020782bc001208017d500256080063ec14c00421f6c100030930b30007807924000040802303024ee880aa07d7d4005a4357300030080007f1b7c90804808002ab04cfc080b217037c0096,
  0x8000d359be0c801a0809af7003608807e0e36240076080024b01f6e0803c80170800420802881000b1c80369f2e08004e0f61440030080028d05a72c804208017330022c8805a0803ea1001f4480c20801543000b0080160800305006edc8008080d1c30001ac800a041790006e0eaa8400d8349fc400dc02843400260800805042da0814a08002ef0800419008fb501680cb074004608072950010b0800208001cf01030480460822f99000720812208032c901dd3483fa21cdc8003008001cd478308806e08070f901dc54804870272400880800c5b70dc4c80660800287023dc080080714500034019cf800300800b5d0067c8801e341e8c0084036f9c0030094524005a08001fd0800277010891000e27d0ac0016080033b0047e8804e0803d3704053c8038212a2c000c76f3cc00640800b150130ec801401c08400541a567c01c80814017002fbc851617209002e0,
  0x2c21340026444d40001202aea40018b006240030080465d02ea6c81ba025e48009006d5480014080d537003a10801672c324000255fca0000c2675a8005408026c90459a0802a0663dc003c0806c35000c9482320807267000990813e0b6cc4000208026cb0840b080668d289c0036080d67b0015c8802e63297c0012a52a4800b608013ff004864802e0802719002df0800e6259cc00180815d4500025480400801e49001e6c803096f474005a080024102bc50804410d3d800060dc87c00122867d800344ab8f00006080035913e264808c080017530e0e48036080c91f000ca082940806a3701f178827c2d500002e208a476500001c82521c7bd8005808003e5003c78805a1eede400364e57a80006023514000e0896ae7000020804208022db0297ac8034098a44100000c800cafc584002606d730000a,
  0x830e8000805f0f800a00a5cd80006090ad4006808008ad001f94805a057bc8002a06277c009c07457c007208002ab2384c8801c080008908002330860a1003e08002dd19a9bc800608123cb00165880487c6e98001208055a9020a1c80f42649240042082746d00007882fc0801b2300380084ec080bb97000188801046a898000c0806fe9003090805608004550387a480281594a40074080300d00054480ee7844d0006c175098005008f548002230e58c0038087d3bf00015480041cf86c004e08095e3009ae0801a080c3ef001f2480160801df9138300803ebd1b14001c22043401440802c0f0010bc800e03651800ea06cb84005a17a0a00010080002f08000df513301001e080049310266c80ea080183502ff10861e089152f000054800c08613270000b480081283bc00040c2bec008408004e1008fdc8008253774001e62d0d00052,
  0x80001f08001af31923d001e0801529073ed880080a6becd000008802e08008c3046efc802c0800e9502c26c80280841f5700039c802a080051b1eea608020080232f0c5020836c080260f05ca6880360362d4002e025680005a08016330014f4803808171770013dc804c03c74400480807d53001fd4803c8d9b64003e637c40009610188401f2080042500bf308102084c03300042481c6080217d00432080120804d2f000e648044080094f123964802a0b8760004201b49400040800d4f004b24801a0800f5b2901a080720215a4002e080f40d0001208018080399b041df08084080b7a9001ff88024080014b140be0806608041330472bc803008045f70041648342080189d12e790824c080be93003258800608c5e5500009c8006080096b0036c0801a02e61c01088abb6c00120802e6f04074880483b6cc8001e092da2d00003480601ab79c00223bd8e802ea39475c010c9441b400a2085a6550001688018,
  0x80118d0127ac801c2cd9cc037422300400100801c3d162f9c8108080009519371c8030080035900a74c801421e5f4003c02f75c0030082c78f0000dc802a0800959553f00806a08001991e2124803808004cd5e04b4800a0a0cc8007e8dbea4000c0808a190115ec8012080005908000e903f391000c0af33800440800c91287e90802208023a7001b5480180801a2101164c803c08041e70590dc8084122eec000e5fd4400076098ca99000024830e5dcf38002408002f500b6308016081f979000084803e08438f10002488004080008303d5c0801ecfba9c001808000c102f5ec8008021d540016080075700295881b60800ddb009aec805c0801cb5005134801c05f244004422c5bc006a32d3600014080bcb70007e8803c308e40001015c66001520802fdb00313c82e00825cfd000e04802408080d7003534803c080059f03bb8c800e01dae00004049f38001408015bb11fa708016,
  0x8057a9002924809a4bd9e0019408134d7001df882280801297000d88801801a7c8000c08009a3194f6080280197d0000c0807bb30038e8803c0800115037200801208002590095c480180800f250029ac8054080045d00a8548054080f63500660c802a080156b0e5ba880c805db78000a21563400809cff3400e20800815024de0804808023e3053f7080440800ab500275881129682ec01d608000b30800185014229015408104a10019b083c2134f24005e0801a7d009630801a4a7394000a08003a90485e88008080e375000148803431af700006080041928bfcc802024aa5c000a42e8b000b6048704002803539400781d02440006b1ab4800a46fec50007e1000035794e4c8046080062b02e8d8800eb620b400060800107032f00802a34ae9400060d73e0004808149b7000230801c03c018008c0810aff0001c0807e080067f03139c822205cf8002be,
  0x80188f00b2c48006080086900d4f8801c08000a7046ec0800e0802ee7073c8480340800f43000f6c80aa0801a2d0776988040080065b079038802a080425b013704801401f5f4003c08019ab069e9c805208008ef2039d0801a1a144c006a080121f00bf88803c3e541001aa15fdec00a4080116900130c811861005c031a4cf1f003100800b8d0059d0809c080061f292ab88002cc00c4001206f0100046112fbc002a031fb0000e0800c8900acac80220807e55007d70800c03b8f800bc222980000c051f680012080e1350003ec80220801e8f18900080f8034f3000220807e79007d3480325cae7800fa081bc7300045c80b0ad4c4c00160801acf07b078809e08018d7019d5c80462491e000120975e4002066998c003a0803e810053b8808403a5c001d0081413d0000e080d807e1d001202844d0007e08017ff00182c80d00803a510011ac8020,
  0x8002570d0bf0801808001a30faf208086029c7400e4080007f0f51a4802207b468003027ff48001a07834c000a4ea26000c217bb5c0016753810006008000493767708012039a5c005410cb6c0026080015b171088806608029e300127c80700832c6300059480380d39b4016865cf0c009001a76405083416ac0030787ecc002a0811abb001188801a08044bf000eb4805a080585d002ce080be080038b92379c80a208004c1036ba0812c0839c73000168801408001af7a66608030545900001610d40c00260805aef000448800a03d23c0056080017501a138806c0814ee50004d08088082c8c9000120802408001a508001df00e2f9001a08027c50013c480581c4afc0050d608ac001e08048550005d882460ff6f4008408012d100af9481ae080080500979883b650474c000c2ed4bc005e8207b8002065d6280034453600003e,
  0x800a9f001d4080d4051748002a0801b590023e4800a076e90001e01afac00080800029171434803603a8f80012bb302400280802069027a14801208000e903732080a4048838001208004a906e11c80280801039537b1c8002082649700022080c68b402400d208001671ad2f085b608002ef0056dc8032037760002219d13c00141e7b64002e267a9800060d9ecc0048025584001e08005d105aa80804e6111240012080079d2615408066a1fb4400f8b0a2cc02500800083080021d027ccd00022bcf6000160295d4005a080016706ca80800ed0ea3c000a08002ab080051100c451003808053ff02ca20802808030df01221080600801369003390800e080ce4d004324800618eb8800a209c1b406ac102da4003208001010f2ff8801208009a302f9ec800a08330c100009080b00800f7f18bdb08042080665b0003ac801217660800420802e7f002674800a,
  0x2c88180038041788006403cab005480836e8d0006408004a35f18033e833804001828d1dc002a09738800340800277070050805c08028d90106b880640807fed011550800e082be6b000a54800c5af9c400460807019000690801e080005308001d315d0ed008022e6ac005208000c108001330735f1005c6f1948002474105000460803d430005ac80140832a5300004c800a08ba1d900001880180f202800240818ebf000f908018080aaab000240809601e63c001e019d28008c249ac0000a09d5b4008a08008150025f8802a0800ad9186024808008241430010f4801208193ff001fa0800a039474000608005c908f4008006080121d002bd480b413239c01029cb0b8000c02be3002e808009ad008a60809c2be7380252080026b0092c4813a082482f0000d080ac2032f8003c080285b0043808050081b79f000820800c067568004803cad8007c,
  0x24f1800008498fd0006008008e915f5b08046080663101e78c80d203df80030c0813379001b488054080059907f5c0801a38de2c014a23027803340801c13007110815c081ccd5001278804e080378d00074480020800a9f001898808808116b9000e2880020800119080026b01e885000a0801e890089d0806808007c306b9c08018044c300016080bc77002094800e08a489f000088800602407c000a0801541038b088014080cb050039808016080044505c00480380804d4100127480840799dc0028365b8c015c08008db04a0dc85ea072800002a084baab0001b480242e93fc0004080048b46e8dc800e1000017080006b19aec1006408059bd001f0881d63744ec00660800aed015e008004080e4310039488018080020b313758800c0808ad10098d0805c080860f000568800ccaa5a00040bbf4a0003e963df4002a067bd000fa05457c00c62dc5d0002a0800ffd0013bc801408b6b6300002c8046,
  0x36a9c4007c0800101080016f0cb1e5003260d900001c811ed800302e7f8800060822481000114800e0848a33000040806002d580002808001250432f0802608037610076dc800a054030003008555a30000f080bc08226250000888048080022d009a88802a080023b08f9cc8034027744007e08008a5031bf08044072028001837c388007008104090001388054058e9000020263cc0016080078d02e740805001bce0001c1cd658008a08000d30a64c48266083313300083883be22b21c016a3800f8002a21f784002408034970193348004b64a44003805cbac003492c40c001e080c49d00018080200236c0000a0812ac70016ec804e106d1000140baa880100218cb80054373140001208000c7343794800e08006c5080083f002181002218eb2c00320f825800400800239080035501201900440802195028c3080040806d270028988024,
  0x320660002e0802831039864801408000e98074c4800a03685800180fbd78001a07ac24000408013273972e4800e0c0b80003c084ac7d00029880060801ab9000f5c80224c7628001e0802629001434801e0f1ec000b691e394005e080aceb002b6880b00800971001c48812a0808e730008dc81280806d5d010544800a682b00035c0800f31019a4882fe08002bd010b6c80c8043c9c003408000b301bf3c800c13152c00320cdd08002e07b96c002a0800ab55a9e28802615c23c000a080526d0008e8806e0803325011cec806608010c91d2420801c10000ef0227b8803e01f6ac00d20800d790018e8804c080092519a970817c080032908003df01a949001e29212c002a18e728003c080009508000f103917101300c0a500030080ff8b0001b080140800f29045c28800a0801c8d0779f4803e0800e21099ff880d003355802060800449008ee4837008c631700003c80fe08280d900049080ea,
  0x58938002a08003a10052bc805a0829a910003c0800c0805873030918800c08000b3080015d226ad1003610061400020804681000460800c06dd4800240584c000ac06637800120800e27080c4c800c08006cd00a4c4802a08b8d800d2053844005c027db4001c080045500dbb4803c081929b001ac48012d7ef38004a0803cbf0018ac805e2ec008000e0514940070076ecc0056080033700cad08028033ae00012080108500dfbc801a085ee8006408004b107f8c083ce08e2dc009c0800ae72791fc83fa08000593e2b4880080f1e28002208464690000cc807212c8400002162d1c002208109c90000d880061a1d14002c01e9ac0046080045d004398802c0805d0b0005908016067a340020207a94004806d69c002e18454800180801d4b006df8801a08f624001208012710333d0807008002d7005af0803657ff540032,
  0x8002b30060c0804a2eb89c001608004e10241808002074134000c0cc2440072081c27f00008084d20823c95000f54800284ca780046093bc4004e1986f000566b212c00160800a670462a880aa2fa4cc039c080285d011674801e0801e3d0269508022080066504217480200802e6f00c38c800408008690087848006080a00d002328802a0fa9d4002602073800661a31f4002808061570008f4806c0803d97001554806c0808fe1003a748014b8e84400703ccef4001802955c002c0840aa70001dc808808002950079ec804a03000800a008096e5000318804208c9ac002c131c1400707a18f4004e02a240000e03b0fc026aafb59004c808001330800191040cc1021050a860004812bed000220836013000804800e06dc3000346ec388008608006a30022ac8070080d20d007e5480541e14c4000608075fb0002588030,
  0x4e725c00161208400014080006b0261888016080e1f700026480300805a1f00549c8062080092301892880ca06381c00440da9ec01080801f67009724810e091d8001900b802001340800f7f004cb8810e32666c002a08008e934b218801c0808bfd0013b0802a0807fcd003d5c80ce08032ed006e608048080260500433080160800dff01d9c480660802d4901f48880126cd41c00980800cf10036d480407f5b9400b60800bcf00e0d8813e0800c612ad9ac80ac080006509e28c8012080001d0f76e0c0420aaffeb00000c804a08012b316cac880100802e39010e188024080008908002830a8de100180804c7300201080a80801145014a6080fc1c6a5800540800125080050b00c60100de244adc005a0802bf301d790806888e2c0001e0821839000214804617b45801460802cb3008b24823807c824014002710c005a080cec9004118801e32794c0060080009d08002e30c42a5001e082ab510003b0801c083463d0001c8800c,
  0x8290f8006608016af113bd4803617a3f0012608005ab01cb0c80ce294a1800fc0915de300005082ec76b4680138683aa800de169e840050084c4950002848006080051111e1e08022080033b448aac803849e73400f60803c17012e008082080080f01dd54801e3d6ec000540807759000b88803e0800ed50019dc804604d490007a08000b308001990d4205002a598a9801a2080050b136a7c805c02666c00822516b800060803d7301d13c802c06332c00220801e4d002460800e080201113a1ec800a080348b024cf080620803e2f00d0fc80400805147038a9c824c0817fd100039c82ae500bd800a669fedc006208232630007d8810032053800720801c2b00dd34802a0803b390048f0801e08020b103b3ac802608013ff0010288012080c9eb00283c80400803d0d0095f48092080042d01efa08096080683b00026c80ee0800f5b07aa78815802c708002e080115906c57c800611eb00004a,
  0x80015b0751c880320800c1109319485f80c5bd400140a9dbc00b40b9ce400160801ec50017888008210188002808007bb009fd8802a08017330020f4802a0417f0000801a0000006c1fd4400640800b470aec3c80d419b3ec001609f828006201e514006402691c00440800d1f00112c805a08ddb97000010802a08024d7070ef4800a1dbed800c29412dc00d00254c40012080fe630058208002180000d5e08c480be0b8da000b008013c30d9400802808c6b170000908002a66724001c0a455c006809b4f400281179cc00fc0813091000b94824208055b10178788282080226708064480e20800257012750803e046fac000608671e1000058802408884000ea4d44ac000c01f9dc0018080f0a9001a9c8088019d3400660802029002c28802008340ed0004288010080241700b0b8803c08001c107b930805a9a1ba4002a,
  0x803607000540805008334270003e0836408013f30c1728804edc182c0060080058f08af9c801e08008bf037a40805a0800125080026500d7f50024100001d47b56c8030080013dc248ac804a08000df08001a5013391006c080151f0159c880640800ae505dcf080080801ca31579608018091a9e9000010803a032d0c001408004270080d48202084f58500003080d808001b10800515010c21009e080b48b0006dc800a0800371092bb0802008063ef01f8108198080020b0141a080b48485a800dc0282c0001e18c65400420803a79002e80809606bfdc00320800a4999835081320800d81005834807c2743ec006c10040401e823ed440030072784008208001cf0d5678800e080314b012c04801008006df00b55c8038080089f6a73ec80360809c49006430803c33801800f606c4840058080015132d3fc812e042b0000100804d83006ae0800c2f69b800a20800a21017d2480d80df85400fe08001a521a348803a08022e503300c801e,
  0x859d5500009c805008009ad2ae78c80460a54080060352818005635e3240054081c33900016c804608375890000a8820aa8960c000801f26400ba0b290000b2da8adc0014081c1cf000194804eabe848003c035f20004008003df02cfa080541d533802960bd1dc00b410769c01da087c70000a71f31c004e,
]

theorem S0 : RSFrame.seg 52065353000000 52065353997622 0x410400000110500114004114100001515411154411145104414144510144515455154514515514544104555040415555551550545145114115555501154551155154514555515154515545551515545555544555145044515555555514155554555514545515554545515055504555545154554155515515555551514555555555505555515515554555545515554555554554545155555515555554555155555145555545155555555555555555555555554555555515555545555555455155555555555555555555555555555555555554555555545555555555555555555555555555555555555555555555555555515555555555555555555554555555555555555555555555555555554555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065352991808 0x0 D0 7665 = true := by decide +kernel

theorem F : RSFrame.finOK 52065353000000 52065354000000 52065353997622 0x410400000110500114004114100001515411154411145104414144510144515455154514515514544104555040415555551550545145114115555501154551155154514555515154515545551515545555544555145044515555555514155554555514545515554545515055504555545154554155515515555551514555555555505555515515554555545515554555554554545155555515555554555155555145555545155555555555555555555555554555555515555545555555455155555555555555555555555555555555555554555555545555555555555555555555555555555555555555555555555555515555555555555555555554555555555555555555555555555555554555555555555555555555555555555515555555555555554555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555455555555555555155555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065353 * 1000000 ≤ n → n < 52065354 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065353000000 52065352991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065353 <= b) (hhi : b < 52065354) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065353 52065354 RSData.cov b hb hlo hhi
