-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_45_b52065142
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T22:32:09.990098+00:00
-- url     : https://prove2.me/submissions/d5d4bcf9-2685-4406-943a-dcad212eb1e6

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Definitions.hex_66.hex_ac.Def_GoldbachSieve

/-! Richstein (2001) block witnesses: block 52065142. Every even n in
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
  0x8034ff06d96880c008001c14155d88026081272500329c8016132570000607766400720825b770007208072080114501317c800e0284e0003c0800ac1001678804874c1680024080848b0043d08004080158f0191588050080beb1003608801c08008cb001b90801a0801a7d1512d4805208280c70007088002080a11b000ea4801e0803fdd0018b88006080094d04aad4805e08001fd08002c502b83100240802c0f03ce58807a5758b400ae0b26e31000008826808002b3083ec885ae081db3d0000ec804e4d20f0001cb3f448005008006df010568801e080086901a57c800a08001eb0969d8800e18542c00640801c1300b6c4806c080044300851480240802d6100d6a480240c0c840006080015d1bc8d0801e084ebd700003c800e0add8800060800a1f01e3d48082d334e800180354d8001a0804c2100042480840774a4000c0a1d04002e0804819015c48802a6f2c7c00321859900048487fa01614,
  0x62e0a4016208d258001e019a9401860c84900020080fe1d005390803c0f7868000a824ae4000e08035990076588048c6711800a20828ae7000b148024067c240088100004712c6b4802647cfb0010c02ed88005a40f4340212038360021c0827347000758831e45f8b4001e080259f10e4308010080095f0359108012026a3c002a080223902ad38807e0800c5b005fdc801e1f80600084088f3030001088048039df8003802cc6800120b8d0c001e08beb6b000058800602582c021c08086ef002a1480188dd44400040496d4000c080049d70b03c8018081630700270c800e0d758800108ec158000c0800265488be08012080007f080008b052c2d03021effb80568080e5850020b8801e08003f529277c8002101ab8000a0803eb900147c801208001330800371027e110012082640b00012c806c0471b4000604a4d80030,
  0x80314b00181880ae0804d6b00842480186cc2dc004e019d70048c2043a800ea08032f300480c8032080a09d0001a08018021170003a083a6a90000b48030766e3c002c087f68500002c806601f8b80036081cded00040c805e0535b00002212b0c002207e4380014080044302aa6080c00804c55000320809005a70000306aeb200028080271901e6f080800802eb7003a7080540775a802f848871800383c2788000c1b3430000c08015970026d88010019ed8003208000b30d7a64808408003a108006bb0054bd00c4080847700339c80360878305000048802a0800c5f00815481d008029c3009014800607f1a8001c0cfa2000b00800065022f0080f61f74d4002208007eb001e90800c080e9330047b8802c17f9e0001c080a4270003a8807a60f0dc007c4b6ffc02b20800b9900283880324f498c003404ddb4003007f71c0078,
  0x8011590200508054224258004c080f7d3000270815eacb40c00d0080c013000fcc818202249001f6082c9b70000b480b608004b107b0c8830c16748000be06630c00200217cc00280803bd7001df480264df67800300815f0b000208808a04133c0016080128f0091c8809608001d300bd2480120800bb9030b588014235f10002e081028f00015c801808000e511b47c80b6080042719b8d880661614c4001601c0e0001808000972519708162a8510c018e080f047001bd0809a080276b00785481be080183b002120814a2537bc02820804e35015c68803a08909400200800d0151fea48064080064100ce4c802608002ab0d66008072086748d00010c800a04f428008c1733300046084924003208013eb0551008058059850005ccbe3d8005e08c1bd9000054800c08000650600cc812c067944005cbb08a400646f0f0c00140803ffd00056c81f6,
  0x8000a708003130d4541000a03db3c003c0f507c00540a9fbf700000c80020a03a80036080082903b2c4801608062d70008708018080003d0708c0802c0810aa50020c880603e5bb8003c0f617001aa01fcac0048094fb0700002c80de0a0afa900001082b002925003c8080556f00046080640800b57016f088012db7bfc0092080387100f2f08010c3b8b000ae080085f02937c801a7833e000a01b9ea0001e090414300003c802a08493e70000908006080041b446f6480140800eed025c0480180800175c66f34802e080094d0043b0807a080008310da74800a0542b800083661d800ac080d8f5000d20803c0800047048828801e080393d006b1c80660800c5b0bf8e0806208b98eb00001480306ad624003401ae8c0030080fabd00014480020800359132c708040c7bdb00026020b4c0046080283100091880a20a939ab00000c801e212268003008005bf0bd4c880b60a12dc001e,
  0x8020a100234080cc080d48034e4ddbc40060080024b01c1c480180800517015c24802c080316100271480d20802fb306e56081c80801bd9060c10818c0814e7500011881380807211003298806408211f70006c0803e0bb683300000480120800fd9008da0801c080025100f8e88008a5dec800100825c2b000468800e0aacfc00480254a40022080062300ce28804245234c001e08004ff1e09d88030038718004a032f9c01420d7d3001500719d0014c08017f3057188801614dfcc001e0800409028d1080a86f83a0001a01a9a400e21f3a28035a080011516adfc8020bbd23c004c16a5440044080096b0097ac807237987000120908e4003008011810129a4801808001070207d4804c08044bf00af74812e04fee801800887e5f00006880a00801f0100952881a408001c13c4c808014080134f003938802401c250005a080015bbfd664802808006b96afe3c8026,
  0x6feb800320870e490000c4800a0209a0001e0800883064bb480080800b8949322c8006022c58002e0801e49003e64801a5c50a80022085923f0000cc801a4196000076080475d0007d4803e01a428004e4cf6ac00044c8954002a08000f1080012511df61002c08383e1000088801e0855a110001fc8046080050b003a8080a40c9f28010e08166a30001e4822e080cc190001408106060f6c001a3152800462080b66300024480161c9890000c04ce48001408023b100065080b2080025f0157ec80660800e7d00b2e08006103614000c0803a150186cc8050c595fc002403710c0016760188001e037e24002c080723b0178848028047cc4008c0800a21014b4c802208aca8001808426bb000048806e072b6c004c080092b026ea480988d179c002a03358000101148a0004a0387ec0066080011b034100804c049ea80054,
  0x8070cf002b3c803c100094002e548d00003001c920001e251b8c001a0292f0002209bc4c700000c80240869bc50001ec8060780e4c00680c5b240028080007111ec2c801e0800493c986b880240801609080340821e0ff6ec05c4100009d02ecc48024080950900052c81c84bd7b4000c086ded3000044802479147400040213fc003c099954000cc8c37c0012183e5800200a155c10000088006082f4250000dc808e0800a970046e0807a03708400042c355c002a0800067080041b0296d1000c0800d8d006d6880120800685052d64802c5566fc0010080116306c87c8018ce0a840018080055d0315e48038080443b000b9c8046080243d0057c0805a07f9bc000608000e50b310080d41a27f800ee02277c022a08110c9002a9880760d697401a6080118d01ed10805e081051900129c849e0800757b9f898801e08000e308001fd01854d003e14bac00034,
  0x80661d001ccc801201c520003a08004931b576c8018080736100e2bc821207cfa8044803c4f8016a080236b00517c8012378770003443ca88002008008bd2dbeb88006084c0210000bc803415fdec00304ffe54001a12c2200012065e04005208e02f300001880240e7630014a08000b313ab1480c6080b821000630800e4bedac002808004fd055554800608108af0007c88014080f0a30020b0804808044bd001180803c0800a93008318807c668790003c080001d080009708f479001a080017f0f9e84829e08001a5055cf880801193a80414080139d35f000801608072770003cc80a402b0cc0048096c225000014801870b1f400060802a65032b40807c080022d007e78801e08046250116f4803008008590bf6f4804e080006b0906f0801409fc68014e0510b400320800e1750f5d8807608028d508ed1c8030192ef400200819f25000574802e0814c23000180802c18efa8002a,
  0x25455c01b2037108003608022e10f7c64800c0806c59000c34802808024290bfafc801e0694f800442cae0001a20399cc01a405c5bc000c08011d1013b2480bc080565f00213480460800515263298803c0ed8a001ca059404004608008bf0fe1c0802008001a303fe808190080059520256080361b6e64006e2ecd080096d877fc005408018f5032c9c802408007db0094dc80101b61740020081d28500007c80060911113000010807c0800829003d9880b60800d0103b584801c5140bc009608000b508000c513ddd9048e08028d90020fc8006080069d002c20801e7c669400a60798d8004e0809e51004b0c80c0080002908002bd0e75f5000806b4dc009608001af0285408034080011b080046301e6190066080bc41000a5c804e0801cb711f2b080b608030c7001c3c80060800a13201dd8809008001d3422b5880528dd284022ab900e000400800f5900372080024a212c003a3dd8c80032,
  0x8001bb0e4ee882b40800a970fe390801008006172bc23080180800af39a29c0802c08004931f02088022080db31007824808c08004e103c5cc801c0804a5700038480321215b0009408000a752ce1880de0d5e94000802ec940010c451ec00627ddb08007e080062b01460c8036085b0ed0000d080660805c0f00109c804220c560003008a10000dc08000890d75f881a603c7e4040e080457d000ce081ec0800a3127297880040802c6900ea00806c08966b50000488060080124110456880060204e4001e21c8a000240810e71002f58808a08000430ecf64801808647b1000054801e08000fb068e38801a080b38700016c8046080155f008538802c15ca40003a063b640096036f60002010616000300800e6b0131008034080fd67000228803c17a360000627732c007e080015117d5e88018080315d0066d8800e08002bd4fadc480241a40ec00660810da7002788801c0400800042,
  0x248d6c014c070dfc001011d68400067d8080005a0260dc037ec097b000b00c6b3000600800751188350804e085610b0000bc80ca16e1800072080283d01fc14802408001fd528dd4801408cf8c9000014800c01fb7c000a16c500000c242208004e081afed0002dc809c06117c00200800f9500134c8070086a18d000144806608003d124c9d8803808639e9000118808a6670fc00d211c8000358080247d04455080800928d00042026adc00e20801a87078b58809e08001d30800617009c75013c08b7eb1000084803294d7d000840946d800580800cbb0015788090081bae7000138800818a1780022b56074001495035c00786a1e24002288de08001e08000c708003130b0a25007e06b8b00090b6487000fe080e0d70025c4806c0803f3705981c8004019b3c015e077ae8002805761800260813c010001dc8172,
  0x93767800ee080031d06161480480800a851471d4812e0815b8900031080de0800d2b002f848094080c365000da4809e0b68f002da072c54006e1afcc0007608009ef02526c800208235c7000550801808034af042e2080284415700068080120d007c008010080008308002332002e100124a4564001e5be18000080802983001e5080180358c0001c0800c73001ff88048da56f800182f73d8005a080028708002cf008155002a0eb8c004860800dc9001314802c1e772c0030042f7c00160803e09043110805c525478002208195170002dc802c072fac023a08011ef0020788034080066502b6e0801a08002dd0e2f7c809644cb40002208009ad04f944806e88f5a00010080031d3dab80805c18cbc8015a180d5c00ea080f7b1005ac0809e06c37c00280800b1b1ef29480aa080de190056e080de08437ed0001dc800a08081a70118b0802035a670003640ea3c0250,
  0x800061079b3081040807039000758805838eff8001e0802467001f448024080060d044154804208006550559b08008a7e24000483027d0004e0806dc100b444805e08debd100004880249f54900074080045d0160e883ba63217c009608a900f0000b8801e08022db118abc801805ab1401d4081e2e30000dc80305fb1fc000416320c0024312bf400020839533000140802807f710003008002510d6b90801808009251b4020800608035b704b84c80321b5c3000400498f0003801eb8000d65f96ac009c2063c4009c080006b0372fc801202934000420802ff903b694800242d2b8001c03a080002c0a3876500000882740802735023640800c05599800383bc2b8000410b0f0007e096178500000c802a180f60002a0d1e14008003604c006c084a9e100004c81f65a73c800722fb98c005007d38c0006,
  0x496980036a2e5d4000c080092b01e7448054080186703a974800e089830009a080115f06924c801a33a7c800d6095814006c17a624024e3b8dc8012608001850cecb4812a19c6f800480803edb0013f8804a054b84004616b49800380806d7b0011c8804c1970d000f808092d7008d8080ac0828e3b000618803208015490015048082080004f5b914081260e628c012208000c5013990807e5ff30c001c099440d00000c8048044a8400142e0f0400220802681000c00802c69c298019e6816940154089444b00002480a2080032903ac80800e08f53c005e08012470350888030083d399000258800e0c698c000408001e701161c801e173c58008c0804e85002750811808fba9b00006082a20800d69006d7c80700800f950015fc807e080006b08001eb1240810084bc5128008c08dee2d00002080a8080388f0064f08046a15824012208001bb080041b0152c10118,
  0x66b12c000a60697800e4080028d0d4910808a0800281795324800e221c0000221d30dc001e080132d033480801a080b15b00a6e48072031958001008018a7053cb88044080dccf0002c080ca039fb400920801e8f02cb7882ce080017f17f5a4800c0cfb34003c0801e2b00ce04804e08004e100e640814c0991d800be044cdc00480800ceb0012e4803808004cf10b07c80360807f43000c40808202415c02c4442dac006608002f50800443007cc9002008004490045988036028e14005e08007552c22008038080003504ad70806008006ad00e41082221ec1fc013609966000020813a9900239c802e59424000b00801de1081020800408e836f000018807e02601c015c0867a470001ec80b6080035b013288802483ea5000180d2ac0008a01af6c00708e962c009202555800a20bb0921000004821c08168c1000a3480a0080073714063480020800199080022d011fd90028,
  0x800925018764801c0800d8d0d3dc4814a08086804c808103db005598801201fd94006208000bf08001e7012981003002b06000063d208c002e08309110000788008060818003c05ecd00072080184300470c8010081564f00042c8032080130d00d658802a2bb95c00040805c33009ffc8036030900000609281af0000248030758a6c00024e221000120802c230052ac80480802c81001024807808051a1009a5480600530d401ec03cb2400d809d5ac00c00801d5d004754813e67e4580046049d34000608040250007b0800606345c006c08665db00006c805a080448f040878801a01e2fc00c60378b803220800d1300d554806e0c713800f408aaea300003080ae2f6ab4000c08005db0030cc8024434874005c080329f00063480780866bc0028080af2b00057c801e08004eb007a4080500801fe103896080645735880116393c1c0090,
  0x80c8e300024c8036401df000540801625003eb880300dc488002a019d0400c6080020b0163c880b40a15e000023e41dc0024080159700827c802a122f000082bd49bc001808001b70e6a6c80060800101032640805c031b9800d8bf18f803f67797d40012080009d0692a880040462c0001a080821500062c80360802ccf001120803a080e3110010d48026894860037e080031300a3c480220800fd118efa080420800035181efc803808009590ca09480040a1ade300000c80080805a9d01599480520808981005b5080240e82d8000c1fffb0000c13951800a46ee2d0002e3027fc00265602d800c408110bd00450080540802683000b88801e4c5654004e3f3180000c1a4798007e0287ac005ab941f8003e08000fb08003f502d62d008a080011b0ab59880100873111000108809e0846201000034812408005e700bf9482400802d7107083c8020,
  0x80059505130c804402047c00360800a3d007db0801215182c003c8f908c00fc1e73fc01480cd83c01c40813f07000e8c8130b527bc0018081e67f000204801201d97000080a0f60001e080108700263c80220805fcf00072080a208050ef02c19c80c20808a5f000788819e0db284001c080010f010fa4805a0800191016350801e0800125014604806e8141d8003608421cd0002b48126080298f00cd6080a24205a4017a02e418005e08010a321ffb4803c0800e4b2dd71c80080803a5b001a2c81e408020290224c482a80809a4f0027dc80301865ec004c08106bd0007a4800c08000e90212dc801202b398000c52cec0000277df8c00160800d2b01959080121be48400300800943006234802a08022870445c8800808643910000288070a83588002608005c9002a1c81300809af30025ec8176080062b003b50801819db00001e6943240028080122b00d56c800c,
  0x243f90000c01bdf8001a08001c903828481420802e19025e6084880800cc73f31108076021b4c004e08004a9005688801a08387a3000374801e070588001c080429d00522080201c90a0004e0803edb0003bc800a0809d31005f708032082d7ab00032c803c081aa8f000acc81145a22840046080006b02ad20804a0939e4700002c803408011c30276fc81320db60000360800d79002304800e0801127000f38806408003d7005c1080b0209290017294d46c008c0201dc001008100610001a480a80800a9301baa480ae08063410169c880fc2244f0000808000950800557038a81002e47790c001a0267d0004008105e900039082b4033a18000a0803c8901db1482c0080040f01fdbc802405da34006408000e5087384803008007ed1c112480020803029023500801608002f504926c805a29f8e000240c63a801a6995f0c006606ba40003c080014b066a18801c080002f1277d08066,
  0xae240001808cc6f70000308012080b8390097d4803c08002bd0097748038081f633000094816c0830a6300017482ae1bbf50005e08017e900cf548014471a7c001c080c54700873c804a08003d705126080fa080175d07871481bc083262f00018c80b03760c4000a32d6c00042040344000805be2c003403816c000e080002b08000b3c4c9e90054081bfe500038080520805aef001d4c818608480a90002d080260804ed100214480062409b8001208301070005e480880bb7ac00600800ac10696fc83804b835400cc4c738c001008001671e84e4802008132830000d4800638a98000826c987c010e2371e000b0080010708001851be201007e050dac00300b4f94002e10dec8001849c6c8018c32f10001be20380c001208fbf3f000020800a0567cc001408046a9002374801802c2ac0010031854000e0813cbb0010e8805209006c0012,
  0x800b2948113c802e0801253251c70805c48c998006623dbbc0030081824d00076c805209f373900001880d4082bd5d0008008196080005908000890308f504b0080540d022ca48116088f695000038807c08012df00963080440a3688006408004bd011d0080d4080035b27696880100800199d8514880567acf0c001c08132eb0010ec802621b038001808054fd004c4880041be2b0001808f9a000ba08f75f7000054803808010f303ba14805e08026590f6f00803808020330d8df0801208012cd0035b4801e0886f1b0000b080ac08000536342d8806213f87400962a7108048608052c9000f6480ae2e2280029408005ab0fa8c880060807c1b000ba4802808001d30152ac809e0800397005240801005f8e0003826ac50004008019310a7af0804208002870339b480080423bc000a085f080084080009d08001152ad501008a0840c2100005480481031640036080075108ab708068c27be000220607ec004e,
  0x2062c005ab01380004c053448008408001e7030a20800c080093500742880560805a850017a4801e080010d03f8608006080bb690001948022080a079002730803c0801cb70c34f8800c08009a30159008096cb5aac0014080094f05d6748012080642b0003388024080ea11000d4080ae080afb70008548010031644020c9d92f400de102e300072c255d4005e08003f500b670803c080022d045978801ad2d4fc000a08000b508001850a8a5100545b31e8000c5e5ab0002c81b048006a080032992949c800e080e54b000f088036d82b3c00d808003714a6fbc850e08010a3047b50800c0804f75001d888002083a2130001c48028080276b0029ac8012080001114244080020821bcf0002a480d21f2da8001608003d703daac82de0801dd70029f0807c0635580008040fd80046080253d004d94809831b8ec001e0812afd00095080160a24d4001208a0b7f00006080787d2d700032,
  0x82a2270003f4804208002f9008be880be0821d910007a48018082606300026480060804c15013770801a965f8c0016080016f3947d0805a040a04002408023f3037fec801a08003f5095960801c05bfc80002080813b00d1b4802208007f7008820801e080fc4300054c80200822ffd00080c803402838c00060800bfba619708096080163305eee4835601d84803ee1227b40098080005308000a719eac500b80687e4001e080b9890031e0803008569e70000c08024c8b908016802b0f800660805c750004ec802008002a501231c8030255e5400301150640060080023b08003b300febd001002385c002c08004d511b99c800a080033b0124b0804a080023329dd9c801608109670033908032084fbc000a053958005008003050072388208b37b58011c08021c701303080180800a2102c84080b80802be700525080da5fa80c00401ceb0403ce0803e230185808084082caef000938803a0800133459abc8068,
  0x621e4008c080042519109c824a08fd7b3000030820c08001df08002cf032cd900fa02fb8c00020f2080000a5285dc002c08de90500001c801008007092a275480180803c010007748038080092f402d2480360320f8001209c2e4001c080015100f474802a080110501c2d880260800c2f02abfc805a223f5800160801a2101833c80b00851b2d00002c8052080035f0c9798808c0803b1b00055080480803b2301786081ce08049e502ebac802204b18004e60802ba906609c804e584508000c08002a5008400805a5ea2d4001202f23800320807f3d00071c80468456e8004803bb08002415af2000200804de1000460803404a298000202f7a400c408a2df90000b480bc0511dc00640803707048264800e63cfb00084081ef250001a880120c59740078566adc0138081d7710000c4819608007c301add8813408009f53341f080900600500300085c3bd0001908012,
  0x8fb14006e0a2a40042608032d10015d48006082513f0006688046176664000c080378d003f6c8002026a40001c196ae800a2cdba14005a080ab010005d080720800283070d348020080d187003e448046080002b119d608018d92bd0011c0249b8026e4414d4006e080003badbc4080b40805d5500084880700804ac5000378800c08e665300006080680209b00010d55b5000787ecd80006e0804bb50093048196080026908002bd015d39012606984c02360802db5002e40805408001f3080022d00774900181c3858002a032a64003a02c760001808002cf121b908024087c2f500004880f00803bad006dc88014150260007c080474b000408801208003b9004d1c804a0aab70001808002dd08006c500754100280829dd900009080560803eff00311c8018080c5c007e080d3690018c8801805ba7800ae0c3b74001c05b3ec0002576ef000280820a95000d808222,
  0x807d8f00efd0800e08035bd0004cc8042098750003ca628080042087d03b0000bc800408004c10ededc805608006fd4a9da08004080142f042eb8803808015830075888054080021d00844080165e347c0152249c7000400803e290008d0804408143c90000c880fa065bbc04bc0302f401a60803a870004908022032b14005004b2cc0006080035946e44080220801693004c8c805c08052eb00341c8022083e0650003008072082f55500005480062a2e50000e080808f00020c8022085f515000030800c6e81580068081c8f50018e880ac08000673c8250818e050f6c002adad400006457e388000e080006106286c80300800d8b05f0e4806c080fe410028b4803c0805411019d8484300b13fc0218080078d01d824801608000650800115089491000e080051701ed04809001fa8c002e02a528000808001f701df48801008008c3003c18801e0907440006081e9cb0004208014080710500330880ee,
  0x8006df011714802e08016d30e48d080140856b8001001dd48003242ca6c00460800d870a0d88816e9d362c000c080003d1df51480600488040020080038b09de04804802d82c0042080336b0047f0803c080284901dfc880540806989000a7080520800ceb003e04812618000078b1b20c1a6211c54015c2cf17c031031c764006e080141b12c920800c09009800f60d3c0c000c2aca7c001608000b50800283018cd9001e097b1b300000c8014080c1e10051d4800a08095810002a080500835f8f000100802408013c3050398801c080038f024a80803665657400621e7a30005808006857837e08138080079d0348f081380806b2d00444080b60697c4019608001e7064488809e085462500005c82320807beb000708817408001150460e0805a2fe5fc003c0c0e94002405bfec0038086ed3d0000ac803a03fbb800b0080eb010008f8803c080155f00a4908072168b14002e,
  0x90a4d806ba48abac000a080092302fc10802008000bf0904d0801c08514df000168801e080a8a9001284805c1b4244005843cfec00180800bb90a37c4802608217f9000b4880a608530d7000054803c01eb64006e110248008e0ab0cc005c02a52c004e08a8455000028802208001e72b1874804e080247d005e68809803e4e801662109fc004e0800aab1bacb080140809e2d000ed880040800137940a40804408004c70052e88028080f241001de88066080586f00045c800e1f35800010080020b04b8a0801a08018df00f064805884396c00060808885003e10801e0e8be40036080006b027648804a080d493008924810c20f0940264089c040050080094302780c826403452c00240814b010024a4800424ecc400060801bf7121dd0803c01dbc8005a13061400507a97d40046080083f99f408823402853000240800047973b7880260be2ac0018,
  0x8014a1144264804e100006548e31080360815cb90000cc800801cb14003a08020ff14c3a08054080a0b7001c38809614d21c00120800cc7008fb880420800907004ecc806608015971d84b8800e0805e1b00277c80d008036ad000d2c82a60800fa70492f083c222f564001c080d4330001a480727e4fb0000e080993b000e0c807c4dc25c0048021d7400500810a4b002a748078056a44000608e2b6d00005080641d3c88003e0802b99001754819001c3d400200834e410000a4801803dae4008e080033700e100802c98aea80024080011b041aa0801c08002cf031e78806608302bf0003fc802c0800a8100b434801e0be678005a0800709068e1c8024082d9af0008848004080031d221cf4803810af5400a0083fff50000b48002080410b0042b080288d8dc0000c5f275800181218d80056080667300289c801c08003c7039204800c09f3840096384ed000ec08180950002088030,
  0x6e012001ae072a8c0066080141b07c818829a0804a81006a2c836608012df04a0888026080636d00e9a4803c1767ac005208010af026430805c0b68d800065492240078080689900022c800668bd30002807a7c00014081667b000598804e087d485000044801608003553aff50800e0f614c00964bca780006b7577400040d13c400020800815729a7080940904f800980d5b38005446aab0007c0801d7d01018880f201be5400180800a214fe6d4804e03e3d8001e0800dfd49d0b480280801d09005d9c80620807bef000b18804e080135711df34802408099af00148484680800409434e54808a1bd0f0003a0829b7900018c801a0805e69000418807226029c002448037c016e6000002ab1d32c0a2021a7c006aaa7f780018080038b025db88030046ed8005a080392302bb9c806201b5e0003c08050fb0155d88054025ac0000a,
  0x8051970049e080d408e9d19000028806c6feda0002a075f440022080006b2bc5a880b0082211100011880460800eb9002904805a0812f770008e8806208093550002b480460801aa71c4ad8800c9b1cc00054080014b08004c702d7990024031650002a08000251053b4800c080393d0190ec80240803659006fcc801e0800af3001860802a14b29c00920826dbf0000988006024e9c0046080010704059080300800059091cb08080286c70018a080004339348c803003bc94001ad09768004008015c102edb880840803191004a408230101aa0020e26c244000e7c4668016e080047f0047a4809a03da5800600800139062ef880121a1d44007aa52e4000286560d000120805c2f02a2f480a40534d4000a4ff4d000ce03b99c006674db7800360bad9400189b317c003c019eac006402f55c00184b97bc01a4d3691400aa,
  0x964b7801380806e93004398801e08012fd002574804e08032b3042540804e0801ac901e1ec800e08004630063588006080153d01f7bc80180805bb10004f4800604fdc000e287489c0072181bd802649b68b0009e13e07c0048080275f000c1c801e49df18000a04df1c002608004fd34dd0880060800295287a048024029af400aeafcfb8001caced800116058804052008006a3090dd4803e081d6e7000778804e3678940024080b8f9008e54800402487c00660ad6a00042140c1c004e95fdc000d4080166d02c498805208004fd07d43c80d816610400020800d03001f4080b82c8ef000180317a0002c202c780006080da05000b14801e0808143007e80804c05a94800080ab8da50000088096080015b01d44c86780805c2900853c805e86e5000044088b4810001188028080edf5000438803c08132f10000f0803208178af0003348076,
  0x6dd66401f20864205000108812e08004630046c4803080e00400280800f6b00ba3c80600801fe10c6a1480420de5e8003cb2adc000507328e0010cdaec6801c4254a8000181566d001f008177d3000510800e08000c108001990130e5002a02e400003401fb1800aa03c16c00280851dc30000e48008080215f02f4a4800a082790b0000f080183788a0001a08010bb38a11c802a51be4800c0083a7650005d88420080003d393c5880b20878fd1000024804a4bc1a0007e11bf7c001608274f1000258803c3cce400030126720001818435000501f091000de168ea400181d22dc000a15a3500036081e81700063c801208008410f0000800e2c362c006c60e70401060800455003300804e58f1dc000c0a1d6c001a08000c508002690d7669018a08000c53c26048044080c70d00628c83d008017cb0037d48024080001f14967c8006,
  0x80489b0006ec800604b340004608008f9005634804a146960000c0e37c8005a088fcf9000044800a083e60f0000c081460832e730002e48028022a4c010208001bb351960804aa0573c00660800397084700826a08052c70014fc815008005c915d1a4802e08000830250b080060801bd90008ac804e5f9aa80002080010d08001390146cd000482b63c00128cb668006c08001b7019c808008a7df10006608000134b742c806617265800d8080290500254882460800e27275614836008007570035b4800a8e8f48002c5ae950000caf3868015407ebd0003c0820647000078802a0d89e4005a08bc63b0000308042038cc40024080036db32f8c801208023ef02bec0801a080120d0f4b7c80707d7774012e6dd1b00012994e7c001c11eadc000208058150093d0809a0801a930a032c8096080026b4ae5308024100ab8000e703ea400040762e4009c,
  0x808e73001090803a081d50f000a2c80fe08013910012a0804208009f507ac6c804008002950089f4805c08005e700293c836602e46800406632280024080021d0399f0801a03ce740046140af0001e082d6a700021c804e0801e891295b8802c08000c52e7ce083b46546b8004e02dea40010031f5c00a804afac00420800a85ccefb88060080615b02509880c208003d14f249480a6080094d009168800808003fd022f2880640800c2f0117008012080016108001df0758dd00500803c1f02be44800a0800dc77fa7d88032ba348400180a13bc000457dfd400425bd3b8034408006f7010b80804e68e0cc00220a07a0000c08024f700073880420800e95001734801e081169f0008e8808aaa2efc02520803bff0076508050239f30006012595000100813d83001170804a024ed4002e080cf9d000660813e080c04700105c821033ab6c00020800097077e008034080170f268bd88026,
  0x80098f007f2482100196cc0112080055d05010080120863acf000114802408003f5a0e3b480246c4dac00264a9000003cad46f8001c08005a70130b0800808064f1014e40801008039a70030608008049c3000fc080cf0b001208801c5d852000080800ac1cfd550801808004cd026720804c0800427033c48800cc1803000564095a400224c6b00009e082fb010000dc8028080089f0029048090089ce150000cc802c1ffdfc00281dfcdc00d8044bd400620f3b78042c98152000deb2f6b40016023058007e08016ed0033cc803e1d5580003c918b98008a0278bc003408000d308001072155150012046578004805cec801163c89e4013608000ad0182408062020dac0016122910005a2c79b40050080023b0181dc801c080e683000b1c801a080ae8f0092b080b8080b54b00192080b0080b999005d4080d00800b5d0760e08008,
  0x63ac9800b025b5d8000c4d56c000480810a75000d10801e080273700352c800a080062305cd6080420800fa10016ec802008016cf00fba480340ab63c000806499c001808022e500575c806408007cd001dac80260f3860000c08073c100294880900962d800280305b8003c09e0a000064b450c00ba08000a7164d60800c08053db002538803e01b34c01e408061c900072c836808023bf0011e4813608004a9018a3883721e171c00088ad7fc0012080038b004850802e281fdc002608077cf002d588094031920000ecd13cc004e08008c3001c28809608b2f2b00001c803a08004eb71905880c00801181065a4880060807d63000354801e11e8c0000628f61400624ab490004e09c37cb0000148016080e431002bf88002080179b01117480126540800006080066501979c80e802f6ac003e23079800a60800a130513e4825a05d3680372,
  0x796b00018080d7a700054082e258832400660801db701a7f080260802acd048d3c80180802ba309667480300808f7100019c805a0800755080078d0024a1008a08006d901cbc480a8cc82b4000a0692b800a208009eb00be8c81380802717000abc80ce08014e302ed0880b40922d002580800cb91dd140802a080a04f0008d4800a085bf6f000168803005a0a80060af95a8004a39c1f4000c9d5d3c001e080055d52e13080941f348800480801ecb064c08802c09bbc00006c9e99c00040804e5f000a2c8038080a5f700d5d4800a080051b002f58808466d560002a3b9f04002c080017f314eac80700800f5b0033cc80183da67c005608022f70025a880ee100001f4961f4807853483400c8096e90100001c82320803277004d588522081e45d0002f4800e0b2ec800d20802c81011074800c08021c102c114800c9d86dc001008001afcf3ccc80140800185033cc48018080095f34df0c800a,
  0x8001fd041b2c80ea08000b3116550802c0754e802220800287009c4484cc08003d10ed27c801406a13c004e080137b03aa488040568c98006c08004bd00414080382c8c90000c0856b010001188022031e3c004e08016cf01159880e40b60d0002c08006df00392880240800b5d0624d0801c4c68d801081576f800020936040018080017b0887ec80ca0800f2900e6a0804a0391e4000408074dd00419480060800469031a2880380a06b8004e0806493006854805e08001b7027990810a080e8a9000704807c53ab940080d2431c00be0800455098c88808a14b2240098c9728c02800806c350006cc815808017d5018b9c829227ba90000202896c0024a8d9b40058080094f051e3480aa500180002e0800cc70ac074800803f40c0028258edc000608004ff003258800e08000f11a64ac804210b298002201fd1c00260bf018010c,
  0xee100017207250401d61b72d0009008001c91cfff0800608085b7001db4800a9eb590007208000e508001df01260d00300803cf104f8e480540d1ea400180806fe3003b0480360804091008208802408004196dd8e0804a0806d7b00e4f480ac0379d400300834a890003cc803c080016195be548008081ac5f0002e4801ed2cc10007606e3dc000e08073e50126e8802a08016af005674810caf0b24011409e52c0168080047f00608480b607181800ac33fde0027e029d4c01de0829c530000d8811a0800aa90c4fa480480ab5940008080279d0035fc802a0801807120140807e4cbc1c008411420c00481099dc000a080063d0b3b08803c5b61a000320808ff90006dc801e0800313017d80802a0802abb006d7c804c0803e2f003714803e080021d0080088052a2bcf4003201e7f00018080442900062080dc4160e8001802035800320800a210084748058,
  0x80555b000ba4800a080031d5d4260802a08007b55959ec800c054dec00440872f4f000034804808007d300205c804c0803a4b000474802a0304500044086ed8f0000c8801c080015d7c26908024080035b0c52f880141ce2c0002804a670001a0801247043f1c803c08018eb004a24807008001bb022a04828808007ed0a9614811608002571f68588136080006d030c24803605f3100014028d18001c08005d129a630813802bf800002080a59d0001ac817a08213a300014881d20804327013be4807e460c68001423d1400082484c2c001a951f28004602f10c0002044d38003c080006508002f50a558100120801115001414802a080067f81a838803c53d050002a0800f5300ccdc80b225dce800800800511094a98802255a52c00da080042d062ae0806608023d5104b1c803a0800b1b007fe080060800d13033654807e0801ce106f4f8803c08009a30046e0802c0b698a1000008807e9b407c04e6,
  0x21986000102f6e8000080802d6507d210805e080011901dbec810a0800bfb0021a081cc080e84b00010880027b4ea4000407ab8c004a03ebd80088447fd8002408003979bf190806c0800a9701d7d88002081087d0049fc801e0a7b48003008002ef08005ab00a4a9005e081386b0007a4805c080471700349c80e204056000de08e55f7000054803808013451651dc80484ba744001ea73578007c06b9d000380809f37000a0080964dfc24007808c427900006480fc08061c70003ec800a0280080080080244d035048805e07086c001a0d7078000434c020008008028bb0005e08042089820300001c80b8be0ee4006c080006713d364807208005035d58b0803003f03000a81cbd80019208012bf003654807e0800eb90391e080ce131bdc00a817b42c00600805a0d000e84800401e69c0186021ea001e808079b700767080a203853c024c,
  0x8f25e100001c808805f334041c7c63e400489bcc5c0030214624003c0801f910017cc801c08107f9002b5c8084083105500006c813412391401440da4a40114160c4c012c08000ef09d60c80e4409f940004080011b080013d03b1fd002646df980004080015b01515080420524f40014080664d0014b4800a082aa430000f08030683d300024091db8d000018801a080160700292c8058080156b000d74801e080392303be08800e0c6a6c008802af9c006e080055d06184081c608018fd1ed20c818208a72670000b08054081061f0000f880340823d9100012080240800959035868805016ef680064080100f001ef081380af680015c080059300b47880180800709028728801461ce10000402e84800140800443003c40807c62efc800260803995000f64809408000c10f59f4818c08060bf00176481dc02434c002a59f1b0001e1b2d6403c0274ed4002a,
  0x805ea5017f4880540d028000b4080128f001918800431f1100006080022301b054804e03c018001208002e302b14c801e8745d80078082aa190009d8803e1a951c001608001257e35d08060080dcc7002490802c0e2258006c0818c9b0014808438080efc500557080e4081e769000398801c05a3900114a23138001e01e204001808019db008d9c80201bcfc4003c0646cc005ebd26b8003608001a301761c80560802d4903727080301ee2d003d2085bc4002208126f7000288802439e5e0001e080bfd5000a14802a085698f0001b0803e0800c412deedc802211e5300006080003d0dd0ac80ea080931f00033080b008002dd19765080ba95c7340016083e8b500009082b208010bb002e148062080035900d8b880122af854000a075150004208031db0830dc805a17449800e0cac2580006085428f0000bc800a085518002408008db41cdf0800e,
  0x80041b080050900484d003a0802e1f0105908002081975f0003a480066a8c8000ac0800025080008b6b0329001408002e31e6e00800a0809e4700927c801e0b0e50002c42d558004c080247d003840801208134810004a4801e0f3d200014084dc69000098809a05fb14011a61c3500006080011900e7cc80140805c33002ddc82620806efb00052884da08002ef02c904807e05b03800aa280cc4001840de0c01541971540012042e280104080105128d1b080040802b6f008028802c08b910003c0d82780024d2fdf00018557680002a08007790ecd4c80b808054e9000ef480120800f59207ac8809209a37c00109df1dc00140801bef06307c802832b0d400ae0800581056880807a63723400906d319c036c0805b2b005dd485026ace90007808f6a000240803d91001458800e0763dc00580801bd702f72480180801d2311ddbc800e080375d03cec0800c,
  0x3b004001e022e600078080622701dbb0861808001910add0080f60800409b02b9c80020800c950025f0800c080119b2b25388024b8afb00048092fd37000020806008026dd00f0208010074ac000080800b7b065870802808009430121e0807808145bd0001b0805c02bbc800188a86d8000a0800dd3010d04801408b26f3000094804008006ad79fecc802616a800000c0800883003de8808a3cbf2c00664ad9e800a214d5ec003c03d304000615b6c0001c2db5f800324a567c000408037f100057c80020809095000cb880040851da9000030802004e9d00034080fe4100031880aa1af594007e026be800044e55500012080572300099c82de0864f7500017081d43f4538014a165cdc02760d2a5800300512980046080404300b0f48048443f4c002a08bd880054080082304d8b0802a08154ab000294802601cb500036,
  0x8069010098fc8024042274003c2665fc003c04ac240024748bdc001e597158001e213a540052cbce98002008082bd000218800a080102b01431c8056062638002a7c165c017a10bda000640801a3500b0b8801808002d702287880560e171c0144080ae6100028c80960b59d80046c8bbcc003832001400120807bfd00c36880340801f39102fc0801e049494003008006fd1d2f8c802406e814005601dc9000821d85e4005a08029050039a8814408005a700321080e00446f002520805d0b012c2c8006080006508005db06a581001608155890000b480020a13e3b0000108048056bc000220628440066080009d284d30800e0800bf500f93480760879b41000048821e0cd174003a054dc80006082d1390001bc800e08028490c2450802e08054530085bc805a0a89c00002193ebc001e080181d16be80802840a1f000ea,
  0x8000e908005110178ed003250fa80001808000c1024a30803408003290421f8818608015172b1b8c81d408c37e50000248086080e7cd00015880600ee5f800460a4f78100000c80380803ebd000be4803c0800ef902f70480284903140008029834001e1eecc800e2483d2c01d62f5e28004808005e700f0c88030d3d73802980802afb0054788050080f6890005f88024026fe0000c0800409006dd8807808e7f0d000028800a02e5cc0018080080500537c802c0800869006104803601d390000608005c901799c80ae080ff070006f880100801bd1003198803c0802b6d001dd0802a09068f100003c801808050ed00195c800608003ad034bc08026080044301fdcc8052080015102e770805408007c90166c881ac01c99002fe08079c00b405eb9c000607c620004e25872c002601ae7800640803f5901437080fc499668037208001a5009c3c80140800e6b06fae480180880051000134803c,
  0x80811d0003c8802a02cd14009a0819cb10000c0801e8e0a04001427a514006608002c5009dd080700824701000270809c08083b1002838814c080c3ef006d6080b4085f7290002a880ee08005d51145dc8006080060d01e330800e0800cb30a744480700801639000a8c81d6083ed29000208805423a34002ce09bc3400b00b7dc400d20d32a0003c28d878005e0800b5d0591fc80140c835c900000480d0080134f00882c802a080108506bb5080141b4138004608004e13aff14815e08003cb0558e08070080207d016680803608001f700cb94802a5661c000147a76c800120801d75000bec80ca08001d322dee083d8057e7000180801a87060c00809801e23001900357f000a8d02120000208001f74826b4801c08002231e455480f237ce400018080002943f610801eb95cb4003608a8980118ca846800c0598c380012289f44001a0801ee312a3a080be,
  0x71f2f4009a0804a0f000468802401ab20002408000950290e8802c1beb400004086305f0001c8824208b31c01f806d384025c0340ec003608002b308002f500a7a100120801e07000ec4800e08015c5000b6080880802cff098df08018080637101a8e0804a071c9c002e0972f0002c3116a800163fba9c00960804a23026e80804a081203700130c801208004a3014bd8803a24f66c003203f9d0003a0800751009a2c802c0800607009194801c08007570191f4801e080184d003930802608004bd00c8bc802402dc5c00cc08a209d00001c803c0805deb000d94814a6b3fa80028192258000208ac1400528ad38000120800f0d0f00b4815608007551bbd30809808009d9001a80811811595003a8080001f1000029a87501427608109f7003c3c805c04b034002a9a1c68001208098f900119c805201efc00080c398c0000c1dfc38002e137f040002,
  0x100006126c22880285a42a8002a03b61c005447a1a4004808000c5080028101728d003ca153ec000208032290369d08006083b9a10003748046076398000e08026b30005bc80528478480012c103440084080481900267c816e080bb91007cb08062080052724103c801e10b970001e082c327000824800c3ea31400400a275c006c081980b0000e4803208012df000e00801008020ef0293a0801887327000560604fc000c854d640012080013704038880b40854bbd0000e080600228a0007e080008b05396c801c08005a72aa88485a00864a2100014482763777c0001409e80b9000008800a26841c0002080021d49250080363e1e540006033ab800520806ae100762c8056080283f00159880226b0c7c00025e4cb0004ec22c54000c08043f100066480be0804c55042840806e883e1400ea0800b030ba470800c50c3c800280802db3000f788026,
  0xba05c03520819bdd000270803e080062300dffc80ac2a76a4008c10b10400940c1c8c0012065ad80054080011b1f8690801403e8d8003008004eb0060b880580800c2f008e9880fea1e034000a0739f8001e0805527003894803883ab9c008e08003550d4ee082c414e1e8009c080022300a020800e0824a4b0000c4801810e6dc001c02a7ec0008080e653000e6c802410c99c005a520c3000dc0802a8304768880500800f4d04f2e881661dc6dc042208140e9000b68807835d7e800700811c3b000978800608007f700315c8006a15d40001e0ce2ec0014080127100140c802e03c000000e0800d3f6f1cfc803c0f25b4015002cdbc0174080248500127c8012080035908004930058c1001ccc52c8001e09b307100000c804a081744f002c18804c19c6e000380973fd70000108096080026900d39c8046021a080030080611b0016988668,
  0x44793c000608cac31000078800e08007e100d0e480222e10b80042100003b05f2d480380802ccb000dac8012080329901fd5080709cf45000080800a3102d220800c1db25800040807183000540806808000fb00ff70807c08b565100001880c608007c91452e4800c080254300060c80a8080109d03e81480840b91e40012080ade7000348806c0800955826f8080d408611bd000028807c0854a4b0000608564083674900004880360800fef04656c804838ca840008347314002a080048b08005ab00804900160802273062f4c809808030d10392848030097c1c00ba080007f080064704aa2900880a44d8008c09672c9000020812a054c24001a01e2480036210cac001e515b10001e1234cc001c0800dd30260ac801e429780000e032dec00127f4140003c01f8f800b208441a300003c80e4098ebc010408041bf00038c8232080023983f310800e0610540076020b68001a,
  0x800dd519d28880360802f4d03b15c804c8f9a0c00504ee02c00d6958de8000608001df11ff6480900800c0702c3ac8036080061f08007eb0036c100260811563004114805e36dde800c80800287008b5880a009e028062c0800713010d90805a02de6c00583ae45c006e06bcf000580376e00020c8c7e0001608017f5001404800e171dd8005e055734002a0807c070035b88086076dbc00541b49c40042080357b03559080180978dcf0000208034071658003626efec0006080017517d6c0804208637330000b4804e50862000a409cec9d000008806408c9700008226a0000900800df3002ce080760800b1b0053f480960439c800140800b2d033b20801c08000898da9c8806208032cf0009048006080049d003ff8800608000df08001eb12dedd00e8080670300516c86380388b402102954e4001609bd00000e01cd5c002ea057c8005a,
  0xc6d9805de085129f00003480180802573003f14802e13f530002c3a7888002a0814b5b000b2c803408006bb003774805a72fca80074c02c600016081be53000c6c8008023d640060080c12b000be480be270348012c03c45001a402c83800084193c8003a08016f7000a1481160800d690037a880163ee4dc001408051a100d8a4802a08021a10351508010082e5bf000210805a02c1fc00720617e80014d79e90002408036d1032998802a08003136bf56c82d0087bbb900017c838409802650000148070080434f004644803e08001615c25d0801008002a102dc30802a080d0cd004e5480024054b8004205f03c001c0a602c900000c804a080259f00e5588046077694004e080008b080062b01be41003c080011906907880140800a39255b2080182cd610002808001c1050520802604c36c005854bd0c00080801e2f0017e48082033330001e08185810005348056,
  0x800bfb00ecec81780809ef500032480080810cb7001b4c803411ccdc000e041150000a08010c100ee14807805ae640200080024b017084832e08008410121508114071c28003c0b04f0005cd1c5280070080004f11bc9880420800061cfc54c800805992c000a08494690003f080140af4a3f000008800ac2a7d4001a0cfec0003c5aeb88009c020e90001c0800ae74ef2b88014274850007e203f2c019008072fd01527c806e0801c4b00927880ea2ffedc0118111ec4016802840402ea60e950001ed91b54004e080147133bc18800ab8d6dc004208001d3035b20800e080a0c9007b8c80480260a4001c9054b400f6081aa710009f08108080018d04a1c08008080032b010f90801e0801d7d081524803408000c50ab5c4809808d359100001c8006187bd0003408173110005b880b0ca9528003c05ff3000520cea54002a,
  0x126c8400061000bfb002d6080780800b03008a908006084f27900003c80180802635027864837a0fe5c00022080134516133480d4393d8401861da538000c0801139001c90802e080009501a454802a39a080002c9b9dc800420800059531844801c0196d40002054d58000408013bb000de08060126060004a2703d4001c0803f910005f480200802a9700103c803a0ba7e0000c08025e10099d880b003f688004e520d6c02be080038b0059b080f0089781100005080ac70f39800f209454402080a1a5dd00000c800602e158005a1d41ec0012782280005a08002e3008ed4c02a0800511071fe88054239cd00018080106930c8a08060080144529d36080d20dec6c0014251ac400220335d000dec3738c004a07f18000300881dcf000020800c5967c800cc080202700a150800c0801bd106a1a880ac080007113da008146,
  0x8005a7002e18817408155c3000a60801c08040b7005b6880c202930c00cc047cec00e208001cdac225881be080058f12cf8c8030ceac2c000a08003010624488002614eb40012155050006445a9f8007e08318050000cc80500629b400e224a33800140361a000462d012c0030080685d00096c807e0812f350003188078b84208003002b6c800240307e00114080017b0278e8801a0800bf5141ff4803a08008ddd700d0805c080006108006d30546c90576068b1c001008175490002f4801208011830aa35880020806253001264803c13a15c000608000a709cd60800a0805e31001dc480fc080049d01de2c80b605c818006a0801ac9127adc816ace8e80001e08564f700011c8058028d3400080809fc100020c800a080002908003b30a3291003e0800aab4cd36c80ae716368015447a690031ab9f314000498a6e4001a0814f5700038080042301780006,
  0x800251080028d050f3d000c080030508004fd006315008a0f3458004e08173b10001c4804c0802fa50012cc8018080006b5ef83c803246bfb0002e08c7b4005410886400740893ec004c0e298c01ca65db48000c080016708003df046d21000c0682e8008e0805b2b00078c8026084bae50001608094080055d01e078802c0800955025ea080220800b111ce7d480920380c800d808003f50775d880fc05369003840510880046145e3c0098025834005a05ab48003a059544000608163f9000b88800c080002b0e880080300800ddb05cca08054080ecb90002888140927c88022849719800600849201000398805227a85400240800abd017e74806608001cfbc07f08014116e5800340c2220003c0802a730be8d8802410d8e00002080034708eabc80580807e9d0006fc802404b09c0042083d7e70005a08012080607301db74800603dad00038230140003c,
  0x80055d00327c80020800dd30251b080360803653002b9c80280754bc005aa4c8e0003806cad0000a02232c001a080101f140848802a93302c006a0800277234480825a0802f41000e9c81e40804b43007a34806801c8bc02fa32fb40001208034d304066c80420823a9d000368806c0290c00024080178d1db8c8801e080156b02021c80040800a493a66a480d2366e70005c6c1f1800043c86d0006e51923c0004085237500014480240804945004bcc80606ee91400440801a3f0050a480820806db101a208802a01dcc4001408007c300358c806a080009d080010706a069001278a6d4006ea574380040531a680026032ce40058081023d00113480060800a3145e580806208083b1001ccc80280800ce5549bdc815c053d54003e047048003408000e31831b08056034ef4071e0877bb100004880f008022bd001f08800c31f35000320a9c640024,
  0x80de830023c88030080092f013688800a08005b308685c800e0800acf023d68804605d30c00380bcdc400640800a3d0613a4808408015111464b4800808002e3112ebc801e08a11e5000080801808011c500bed0804c08010a303fd98802a0469ec02c60801c19012868800c132740003a35d39c0036507960031408023a70af64882742773b000d4080059917d098806408f2f2d000060800231698400040802af10088ec801e09b4fdf000018800209f614003607a1580078706b28000401a73000060802fab0022a4801811cc1c001408004cf04cd2c80cc08dae3100002c803c0800e8f0016c4833442e04c00300800f4f019e24802c0801915002b4c804e019d80002403d07800d608010690035c4817a0816103002148804a080147100dd0c802208024b50027c0805059a32000be418ecc007a08115ff00037080286ae1e0009608000ad01bfe481980330fc0018,
  0x79cfdc00040a3883d00000c807e0800be101c308801abe686400760800bb75df468800679e684003608004d5022110803c9551e8004462845000ee13e7ec044608001b70ac2b8808e08080f5001adc803601b9000006046b3c00320802add00f490805808006fd06c7e080022e65f40238080090540efcc80120802e37091de880300802011025a88809c08167690026d080300874acb000030800c0803c890169c8801e2a5e8c002c08002a596439c80a208024d900532080120800c3100172c80f643d6b0003642f3bc0004080eec00440800fbb01462c8016082bf370003d8806c043350002a604ee4002056158c000608c51230000508028080864d008ca080261d39ec008421163c004608000a3080011501ba81002008030fb015ac0804809ef685000010806a08009430e3db4839c0ccad4010a0801f75091190800c0801b23000a588042206014000a2aebe0005c,
  0x8003591bba90800e080106937c6c48052298830002a09248d3000024806e4d8d0000580f483001920824b650002c4801a08007bb08de6883e811b428000e0801777006244804208002f90808d8802a080657101318c8012048730009675da6c00100802f83006dbc80060953580122080664700033480180800371080038f009bcd004e0802921002c4880a20815adf0018f4805a01d270002e08007611cdbbc80540199d40006059a6000360800c6d017a6c8036070458000e080dc0d005044801c0800511006144803c162024002608048a10312b0803408015250043f880a80822e37000678800e080ec1b0037c4803c0817d7100013c801e0800f25094f88801c080024b209c70845808135fd0010c080340801f6701348880180814507000918800e356ee4003a080230902a37880440801807000950802a080138b12db1c80a845375402a023e04c019257af2800480801273471448801018d1e80026,
  0xa17958011201d2140096084ca890001f8827c0805347021fc082dc080020b02dee8803e0809a910003bc809c2034ec00480816381000ae4804636fd6800780803fcd004a288048265038005408032590123308020080102b004330800c072ef800600800175018c08800c081767d000460803c092d9b700002880369e856400400800d7905e764814c08003df00c9a480de0807aed000e1880300801505007aa8800a0800abdace57c800e0386d80004083c10000e080153704f57c826a08035bf000aa080f4222318010a0a4efc01a408026350012d481446eccd4001c0808dd900315c8006080043f0084f08066100004308000c105f94d00260801885000908803c082484b00008080280924300060080016107a97080740529180052d796f400020802777003d608010080866300384080180800b57003090804a032fbc0052080063d30e23881ac08002f5569800801e0800a4912ce448064082dcf70008dc8006,
  0x14f7400046193dc4001208c3700026080157d006c2c803c064094006408008270038dc803e0466b80156080222b00417480a008236710007d4805008020630023cc803c0814540006abce680046082150f0000e480ce0803805006a70835a080b71300419c83905499ec004c0800dcd52fddc8050079d740046312018002a09443e500000c80060af15800060800d2b0054cc802408021d70f3ad4801208063d9008a6080180812a0100021080020806e33005e64802208004d5003a08805c08000fb00ea1080124ace5400cc0261ac0010080096b027c3c801e0800409154c3880f009cbb80002081fff70000dc800a081cebf0001e080320800e17023b54803c0800c7300f8d48192d72fa0002e45bc4c000c700d64003c08000830dc53c80080b4c2c001008527ef0002c48006080007f031a8880960559ec00140323d4005a048cb0005494e3880060,
  0x1b6c740006049520000a567bc4000801f66400461ba1d00002083d1a700035c807c831084009004ce24016e043e780350081133300365880a87940c8025c0f43b0022e3e544c003c0802ab9000984800c08000e90bf73c8008a536dc0046080518f0003788008080fbc500011880120802203001294805a092398f000020800a08025ab00465c80780800449095514800c08000b508008bd019e9d002c196444000a0cf888004e11e56c00260800107017ed0801208002ab08004c7006b0d00060807603001a80805e094860300000c802a25b1b002f0080015b035cb08066042ba402f277256002b408006df0022d8809002d9f8002e081050500012c800e08722150000208006080015d13c2d4801608054e9017838800c032010001a089c7400360802f4b001e7080640800859010c68800e08003054d3234803419959c00d2080026900a50080180463500008,
  0x80008908000950206350018080271901803c801428d0cc002e080009d08002a1021c0100ae082b4150009cc809c081265300012c83fc08006fd20c4fc844409255c00080306c40004080019100b4cc80300801a03014a0c8044a0003c004e08001a3011ff0801e207be4000601d52800180802f7503c0e88064930b10005c0801bbf018268803c02fc60003c08005290255f8800a0374c400321b94f0001208a60e100001c80041c2684003e081b4d3000298800a085489300009c806e08028df000ba88006080026b008ffc8066210b8000603448c000220c630c001408565f70000ec805a080107318c7a0829e08000a7080018528d51501dca6b8a400f408003d10137c484160825429000238808e0800ad91b7efc801e0801733018240806c0800d870038e8802c03a010001660d1ac001e019b780056159d3400468450d0004408027ef004c5880227874c40044163ec40018,
  0x1dcdec00580891aad00005482e411db7400280805f99020cdc805a210900002008040df0042408084040288004c08114c1001e608038080023b0185f08022085056300026480a4042a94001c08011151cdcac802a0800e7d17f538800c6049800042059ed400140802d3b012a848046026a480036082c053000aec8030080001d080022379b4bd00560800e170450d080ba080db85000cf48150083aadb00017c834808016eb003a0c8450080079d0062548004175af4000e0804807000338801008004b100628880c808029bf0007288064048f900020070a30003608009a30068e4802808003e5008bbc80240800bb90129e48036080109102994080420802ea30249b480180d059c002c0f725c001001e89400120813d2f000330808c0806ca900875880460800a67003a74807e080ddbf003ff08042080035915f3cc8012029538000ca9e7b00042348564000819541c00b40800f1755ec448070,
  0x8006070241148012031ce0003c56b788005008000f101e93880c00800a8b413378801e080271700adcc8010080079f0024e480de06063000660270e402be136d8800da081b9190011d480b208011a1006bd080680801a03068a80828e08009250681c481740800761004b148142080276b002dd880981872880006080496d0049ac803c27e5fc007c0800061080013318384d000e131510000408005e703a4e8802a08933fb000084803649a178004208006f1002d6c8054044f4c002008033a300b3ec801c080026508002950061750018574ddc004e1dc568000e0800eb90328b4804e7549c000a8080079f014e10806408098c900fca880ea03831c00e4080041b9697bc81b608009050401a0834a0f0224000608014d5002c80802a04d60c001e0450b0002a0800a490b5c9c803020290c001c080368b000eac80540528e4001ab51c08000c0803437071750807c0805ae50005e880ce,
  0x2e020004801f4d000720846e5f0000fc811a12e058014a0800a49004e0c807208012c1003000800e7c681c000c02185400ac08007cf0069fc80020721d0004608001fd07e6fc8012080011908002770753c1003217c584000608017410115908084080057700507881c20806c5f000dac80120803eff0038608018032030004608227f5000ccc802608147bf00089884680800b89071c9880544d28e0006408002b38c10488060080060d1dbba8805670976c00880800e9527045c802a4bcf18006e08001335bb49480827a40480006080e2c0086081a08d00053080280801bef0942c0806036d680002a08016e501f11c802a0226980050122d3800704810080024025cb0000803f400004c03ceb8000e08004cd02365c80a6c73e000054080e575000138800c0800047080006b6faa4100120801afb001854807808000e50800277054385000c08003730047f48012080189b0030908036,
  0x82b2f7000758804646c65c0098080037701af0c801c8d516c003c080071f0d139480bc0803055004c4c81aa0e6ab0013208006a332111c802204654800360f912c00180877ecd000054803c56472c000883154405ca08002c50e0cf080100800935001c50808605ff5c00281e71dc00420218d0002a080061f0284c4801e08002ab11490080440800c83011d08801008002a50800557006f79003208013af0039648040313cd4003e913688004008015970032b880720801183024d5c80200801e1301749480126147d0007c0801c990011e8805c0863a4900008080040801ae30031c8809208214cf000094802802b74c000608000490589f880121014e400ba080062f43f3e080421c36bc000e080062b0410c0821c0a5d78002208046d300627c8482087fed300004080240c2d2800040800acf08c310805a0272ac00960800cb501c5f080120808a490007bc802a03af38003c,
  0x884900018291680003404a6e800ba08002f5011db48044085da870001c4827c08010fd0043fc801202680002be08005650036bc800a08009fd1242308024d570c8002a080020900d0bc80f843d21c035a8818d0002e080156503d1f4801208001b7080043f0129f1003c25f728005c08000a708001df017081002e080c461002634804e08002e700c4988018084d4dd0001388026080267b0042f480460801a2d1d0880804a080429101aac4804c084b34011a22b060000c2178d8001408131dd001ee0801e0fba5c00060801b37025af8801c08f76000380800eed0805f082620804e19005e44810e08001cd02a510800e081889f00100c80cc75938c02c80804541004a94813230d248001403d5400004b473380030058b48000c08000970f51c080e075320000060800d8b00128c802e080612d00115880143d1b70000c023498002a1324c40108080dd890035a48066,
  0x800d0104695c80e02b0bbc002a080743f009c50808a087633700002c803a08001eb277c9881bc08001a50800449009c3100620198140034080a88f0011ac8008080481300976c803420e74c00182196b4000e2e0ca000a008018c7001320804815c4b0001a121eac00460800943144330804a060c94004e0811d650000e0807e18935c000a03cbd00024739cf80014080a3730005e08006080092b00512c806408005f300774c808a0807c190095e88098182068022805c4e8013c080008911640081f408154f10002c88004133b3000300804b1f01365081700800dcd2c44f0801009273000b0080062f00a69081840808ca7000288812608060d90188dc811a075ee8002c0808285009bb080220800a6133e0f4803080bac40002406948000c080819d0004f0804208001eb09cd9c802accc038001c08000b314dde0803c9882a8007a06eaac002accf0200018,
  0x801ad7000c18801408023b1032fb0806653695c000a063330004a08013eb003d8480120804903008678801208cfdc1000014801e080019941b0188030080a91b0002488018c324980010080067f0024d8802a08102df000294806e0800515012cc880540831a35000070805e080e279004a0480740810da70001dc80220808d9b001e48804205f8440060080d217004d1c80189187ec00060804165033a6880080866a1f000058805e06e7cc000c08006fd006864800631c06800900800be1497f5880120801db710a3ac81c808021c702331c80320800551006a60819608001e754d58480d208058550003908350050e90000a08e6f1100002480b0081d2c1000404800a080028108005290112f9000c080002905ca30801e080020b262d34801e082e6cf000618807a0806b05017464801e080169f004e8880840b1460004201dd440072044b5801320800dc9007fe483044bdf8c001e08001158200b0809608f1e29000024805c08234c700027481e4,
  0x3d9d400620802ec10418288016082242100006c808c08034f1001454814808000b33b378484047fafe40244080077915eab4805a0f0f00001e01b774002608022b7003ec8800c080263f0060e0802a0fbd94002e0a9950001a08008e11e7114802e0808867013ce0800208028c10426d4800a08102bf002118805664c96c006007868c0112735918007a2e354c00460800c070049988162080952d0017c4828e045288003601a5d4002432843400ae080007f165858804401bf80001c195018008c08009a352b050807808008f500854080160802beb0087b480440868a8b00010c8004080475d00045c80600800d850278dc800208029690024408012993a0c001e043f60002a1e305c0070237cfc038c082714f0006a480660213c8032a20bfdc006a08255eb0000608006080008b08bc5c80682bc13c005e085019d0001f8805631cc940082,
  0x829ebb00006480c0088df430000f481540209340044103b1402bc0800043049c1480ea08000b516d490857808005ad06b060801008002e702328080020813ef10001fc802a08000491cf2688040bf51b8002a1082f40044262abc000a080413300772880320800b51066494800408005e70042248026080025700f5008048080006108000c116eeb100461ac3dc00f20865add000200803608004c10872fc807c0935dc001208003470db49880e6575f6c01f209da48100000881badb011400120800b6f04f8f0802408000bf16aa78803808075a7000758805a2dc22400160804c9902a9a8815008044650004c8818c3eb4a001d60802cff0a57ac80120409d0004208002e305bd148006059680002e66ee8c00a2080a4d50002a08026080011903b45c801e049a98005a0801a0300620c80cc083ba4f0000bc804c35e134002a080074b6ef8e08008080035f080044500d7f1005408051a700eb8880224b26040024,
  0x82dd730000a8801808003b9012c18802a0800cf10506f4805a6c5ca000500804409002a80800498eff800860cd4acd000004805e0234f0000608001f385449c800648d278001a080018d06c2148018080092300695c83e208007456ad130818002dc9000420800e0900357c80ce01e1f000120802c69000914801e03c010005208003e5985fd482e20971e8002a08011a70679148042080098f40dfd08068045be001005ba5e000260800c2f8e421c8048311e4c000a048b70004e08003131170b4803801d06c002407a6fc00280824c83000e4c80260254000006294094003c01fc64022e0ff8e0008208e9d400f808005770217648048080fc2900034c80a80815bd100026c8094332664002408089c3003654800806568c00100e334c002a080006b022a88802a265dc400204494ac001e08020b1041138806c0801e2f001a308012,
  0x8026690090408028a2f2d0000c03d608003c0eaba0008c0347d8001c0805d6d01b7508014080d50d004118800c0834121000550802208002830594cc804208001bb00958880780214f8009613a4fc00d402712404260804c01000b088118208698001a3d1c740004080179f00375c8042080003b080009508581900540800a9908bf20801808005bf00b25080020801645032d5c803a080017f28f638806e975ea400283c267c00200793c400122afb18004c08031a9072f90803836466000ac080a6ab001c38804808119230042d8806c80e3e00044080008b080040f0756e9002208005cb00261c80420806a7b006bd080e008007570040d081b60917a4029a0851cd10000b0807eaac78c00040800259034074801e080059300c51080900b63d00020139bd00088080006b08000e907c381013a0802fdb013d0c80ae08021000f49e470800d408003a1029020805abfd55c000a,
  0x80316700400c802e080015101a400820c11838800ae92c44c034e961a50008a0d7c0c00f60800779004b7080f608e083d00002c801889e12c004806b47c000a0800907002a30801e08009d9005064809004f0bc00303e71a4000208a3b0006008c76f700005080b2080103d0c414c80060800761016ec0801e72696c0030087f840012c4ba80005408093d70008b88038bab2d8000a0801efd0de6fc80120229b000ae02e32c000c0818d310000fc80960848aff00021080540801529117f788126080337f0007a4802402864401140804ac503ab6c810a0800be90a9bc88138bccb28013604f29c0006080650b01d43080061832940062080043f7614e0804c08eec0700001880200805395000578804804425800b208000536e6d2480680d1df4014a0800565a0e490805808000a70800115753a8100f0080283d016aa080e60275d4015006635c023a,
  0x800be125817c800c0800f0b00401c81c0080064100f654802c14c3bc005a080d1d500017081a808030ef00432082b80800107a892708140425470001e24121c005a03a780003a08097510093fc805a0813a030008588008085be1f000118801e0803c53032dac801e03a430000a080037105fab480a804035c00d2080413f000dc8800e08146c5001ebc80a608136bd000c60802008025f7000820805e08006790398f480bc0800dc900b51c81aa0b6671500000883cc327800027008021970006a0803c080079f0cf08880180d76c800a208b1e330000148028080055700b87480120801645034140804272b034008a065448017a08008830071348012080afab00477080020815d45000154802208034bb03ade8801e08054110066b480140801dc512164c800a23b4d000e408055b1000318809208050830005bc80ac080b477001824801e080006b062610800e052dd40060071d2c001e088b7410000c880400801b31000c48806e,
  0x80e9a10000fc817ac1fdb8003e367d2c0484b58414006e0800265082e08801073bd08001a08001df01d63c805806fb34003c3369fc00320820155000428800c01f2200028080001d2f4090800202e36c003a2b8a6800300800a1fd0a7d8803ecab5d4001e0a2f800084081b5e100086880420801675000fc480343555fc0186082af59000780801408510830002f8804e08016cf00113c801e4a7c80004c080013902c598816e080254f00191480ea59b87800745bc070005a5ba824000c0800b230a60e4803a0804be301ea50822e08045ad0159e481c20864a7100003081aa0803853000684800e08001fd00c2c0800c0802c5709f08880123807a4002aa53e30005a080136d001bbc800c17552c00109ee584000606e688004408046e50008b0805801e000006c0801345152508806e080050b200e8480ca1aa888000c0800c070069608026,
  0x7ef61c0018081037f00488c80600815ae1000d84800c064bd4004601f71000080dc3c0001c9af878004808020ed000ac880140800eb707a21081260e2a6c011e080f18d000ca8800e4e7fac0072081bee70010e8802a0981dad000014801608bc783000018802a3cf42c003008091ed000f2483620809fb3000170850425db88004c0800bdd005130800c0802b13011508802a22704c00303c1644000e05f7c8001c0697b0000c08007372b8d08800e080042d006b848034080006108000c1058675000e0801af300c248800a0800aab02fb2c80360800ec3001a2880500a5cc8002e060f8400545232cc014c08003ad27392c8036080276d0010d0801e080228500450480302968cc005a620720001c08000e308000ef188c89003c5358900036080007f08002ab0bbfed003008040a9008574802614a488003c0800e1700172080900800d0309e300800a02ba7c006005fd0c00c0,
  0x61aacc001a08001a300b10882dc0cb780008e08000e9080051502cae5004208001b768f2e0804a099f14001c086840500006c82a81d083c0060100cc400221353c00074d91338004008001190148c8802632044c000417dcb400420802d0701248080720805245001a6480080804ce7010b7c82924eabd80032041cbc007208e942f000020800a085f48900014480ec06d6b4002216ab500290127ff0005a08116e700107c803408001f70126cc805c0c2fdb700000480400e655c00c008000950800493071ebd001808013430011dc80060800407003fc0801e23085c00180744cc00b40852f6900008480120833c0100013880f663e67c0074080077300393480ea1e142000180801e4f019bd080781dff000042080109d37da2c817e978d80000e24debc00e208000d32b07a0835a192da4012c08027ef002c94805a080365300c060802c1eb5780012,
  0x2248b0000e08000c702546c804204ab1000040800aab005dd8802008043ed000b188040c17ce8002408003554428c080140804a45044f48801e3d4a6400a80801fe101af44805214a438004a2ccf74000a081ef830000c0801a08011c300ace4802229d318001a5e13d4001246cb10006a0803085039b7c80f0080520900098480429ca8d801701929f802e801d638019219c81c000408021f505c1b4802a08151330007f880182f5518001a080ab1100049c801c08010250013d480f20800017120d1881ea080080f0eaeac814c08074e7010c3c800608116f3000fd08036080043f1f96dc800a080036d03f63080300804d9b010770804808006f7417660801416a2a800340800a3d3541b080322222140012120398000a080018d0ad4fc80b4080009701b96c803c1d3c94007e0aa5380272080bd95002bb48010080017b2c9fac800e08003cb007498800616bb9c0040,
  0x596240003c08030fb0119c8800408001c902ed40801822c710000623100c000e080da5f0028b8809c0851c31000070800c08001d303a1388048080269f00096880840801471005980803008004c70140e0812008002e70384a0841e0a9584027008004930089f4800c5a9d440078080972500056480680800acf001f1c80187f2c5c0004080067f0cb3948002041390007608038e301b23480421140c0001a085064d000034800608018ad00550080300821a8d0004a080c40807c81002778801a0800d0f538bbc804808024c50006dc800c080015b01118c801e0ed40000780800907002870804002e89000720800eed101e448096059b8003de31b62403000802209000b04800805c14c00360834be50000888048027f08008a08014990680548034098141100000c802c080360500182c801e0800cb50033e8802808138b30005e880061d0b5c00500802969014054800428db440230138eb4006a,
  0x8017ff002880800608001f3021b6480a208114f500339080c6080023b00fb1c808403314401f8936d74012808043b50010f4802a08001e70220e8800cad6570001e080a17d0007c480ee4e6b5800480800ed50361f88134b79320025e24fdfc019208004c102350080180802a8301ded080060803f4103faac8084088d8590000a4800a08004930dd4d8808a022344000c08105f100060c80a25b8fa8005475de90002a080063d00c8648018080fbc5000cfc8074d9033c017a1c92d000ea0814927000d94806a085e87f0000a8800c080329903e4908044034a4800780801837000bc880100800fbb00193880605b4d4801b006cd38001208013ff0e478c800e0805dc7005d38808a08bca0b00007c803408000e508004bd04b33d007e0e5b0000ea08018c1001794821c080a7290002c4824c05ec1400440e8d1400483350240184080002b080017f1813d500d2080094f0093a880020809257005aec802a,
  0x442c8000835331800160826fd1000384802a083c373000588805c08030fd0a0b80801253a19400580833bed0001a4805401e354005401c08c005a09c7c8003e4abbf4000c077aac008e045ca8004405dd30000a080d0ab000804801a08069c50052b880520677dc000e0800b8d00f8f88072085def500019c811e0808fab0004c8808c542e70002e08001fd01505480f2106a9000b210003b915140480682103d40162680b18002208016330814748050080097700690482d6080a0010005d8823e088a3a300009c80080802f5100be3c80640815493000ce4802a6d1040000c08000e50afc6880360812ed1000bc480740f9674004c041d840212085d5b700002880040802291006a5080740800409004268800a08006fb02ac24800e020d38007c97c380004805343000260815b230000a480220800f4f004aa0806608003c784cc9c801a623c200070,
  0x8006ad234c68800a08001076e2ddc802a2e4430001408013eb006328802a1332d4009ac12540000cd353d800181485180006081edbd000ce480445e8c2c002a0bab3000826b0db40030171504000e080846100f970801e03989c00421769f00010080c5a100141080140295280018080080f0024f8800a0801b650155c4800208053e90139c0801e0840a410002bc800a08001b108002510548d1029608003738650fc806408017d5057474826a080f4630008e880180800223c70d28806224ac6c02dc08008bf002ec4816c08006ad05a11480140802405000b5c80065c3e9000360a450c00220823d0d0000c0800c679cc800440294e0008a1b36a4000a02aeb800660809ff5002664801443e44c0006c0a3e80010085da450000a88006022ca4000808094a50014748132080070909c058843c0e7060030806cf1000880800a39079a40803c,
  0x801a230089b8804e080013301d22c807206ab48002c08286eb00007080ca0801e0b0b57348654080179f07a6348314085852900004c80060803235041d408006044b9c001803178c003a08002b31825508020136430005e07881c007a3417a0003c08004cd0382e88004266460003097f8c0000608034ff00ac2c8002057fd00016598494001a097990009a080092b0371c4800605abd000141498b8002e0238a40030093be1100000c800c0803a6d0039cc80320800a7b80fe70801007d1900002664a5c002e0808d5b0048f080cc9161e8005a0800059197e74809e02fb480058080026508008bd00670900e008001df08002f900ad09002808018ad246a988032080ee81000274807808039cd017bdc802e080c77f001368802408001cdd78950803c11734800180800cb9226ba8801415f3e000fa212754028e0803cdf028e30843a080857b00031482200800acf0064bc8002,
  0x803a1300436480304ecb5400ac60bacc001a13ab300052080008b0800101057ef50044080137b001444825c0d275c030202fed802bc080149f00cb1080b40288d8000808004a31b0ff8805a04a72c001608000678855e8808002aaa80028080327b08c2f880a8369f18000c08012d102ae40800e0475e40024040aec000a080085d006a68802008f428002408008e9a26940801010d820002408003732e7d18801408017e10254908036020cfc008803465c016a0ebee0088008137c30016e080142ab6180016080014b0220ec800208035bf0006f8803419f0e000080294b00094082fc8000201ce4c002e197598002a080058f01d13c8030080311900183c80020534d0001e9d50bc00162c3f880038080158f0010d880062fa6a400120891a5d00008880420b612c000608005ad0027f880120800dff2a539c8046,
  0x800125027cc080860800f67001064800a03996002789905b0001e075d5400a81e886c004c58323c015e303890033608515ab00026c80943fa8fc005a6a5cd8012603af7400080821d01000dac8048080fdeb000b74800a084987f0000d8802008023b103da48807801c448000408009fd036b708084080af750052f880e6a23adc0016b7e430004e080153734a5bc8012028a70007209e428500000c80242ab8bc004881987c00260803d730003f880720d526c017e08004450ec2f884a60800a67001744804008018c701ec54811008000d33aff8480ca02d49800140800859969a00800c0803aa900b1688036500be4001e0548c0000408001b1016d58801e0800277009e4c801208002cf77d918800208002410113548070080015d045e648024080135d09f90c803e2062d000160802dc5011c64804e080139f01702880020800d552f3ad480d608007570049f8800e,
  0x80082700f5648020080c2d50003c4806a062028002a083418700038480f00803275002bd4813a0336e0012638fa3401ec08000b501db3c80ae0809b6f0030a080a02b1460017c01bfc800222745240014086c35b0000ac800408026f500ff248002095beb500001080180801e1316180080345c26c8002608086090005ec803418c324003601e4f8009c0805e4900fb40803608010032303648044069fec00a673ad0001aa0815eef001d1c821028317c0362a9ee380004080006b25eb4080140801fe100df78808425e23000c602d1fc007002ff7c0144080733d00d1dc809c08633830002648038080281f000b54800a01e5a0002a09afa400060235800038080010d00f7908006a7f4a40016044ec8003279cb34006c08003cbb8ab6480180256b40024062e1c003002f2dc005e080015d0156d8801e0948f6900000c8006,
  0x2ebbb0009cd62a28003605e2ec00840806ca900067c8520c0174c0012080004708005110448e1003e080159b00390480100723840006b806680026020f9c004e08002950b10d0801263b9cc0024051c64004e3ed5f800d8bfc768001e02e06c00824f37e800240800b2d0078908072021dbc006679b8a0000802923000100837f0005a15b21400ba3fd608003c080fad9000690808a0801237000f9c821808054130019c4840208013450bb7d883880801999000dc880360800b8908432480200808e1500026c80280803bf50049d48018080358d00573c80080803ad500b564800610a4b0004001e750000c08005db002f2880420800dbd01377c800812a0c4000a0820491000090801880b200003008000f108005d5020b21000e08058a9006584801e08001910232888028080bf3300832880620809a9d000aac80305f31ec001cc3069c00c0,
  0x801bf70048a880080851e59000058801e0800fa312c6ec80960817689000220818c03af7801d405e660011808009050029d08170cdb4f000223c2b140072080778101aef880060f5afc00140827be30000a480e4080094309614c80a80800233038c0c8046080017f5d7f5080b456ce0800c60df7c401b803c13c00040800167053d3c801e0b7258000c080788b001e908038652de000580461d0001a082b8c006a03013803e00800bfb04b78881d4081ad43001cc0804e08005bf00377c80404d1024000c02bf740032914458001c0800b1b0139508008080003d066760801c08004810b7a388018080017500cd68801e399984009e0e65000052442e5400a8080443b0224ac805407857c008a900cf0007417cb58002401cee000220800d3d17f0f480f6044a90008c842dc8011e72513c004a082515d00059880cc,
  0xb950c002a08139910003b88082054504004e080207d0011e8803e0430ac013c0807d4d005c94845808001b100930480b4080b3e10014a48012161b8800340801a4d01c710801e0801091074754808a0344400036bae6dc00420803029010b30806608024170e894480560b694810000088004080f9b9000450803e080144d011534802e136fc801760f69bc00780f7384000a044bc8001808010fd2938c8801e03a38c00140800101080017f095e650016027fd8003e01db6c01000959c40122101098000c080009502f21082fa0215cc013c0813cc002a05f5500036080079f0399fc8086331df80016080006720ca2480360800cb92ba9a08036023a9c00020800ef9013e70800a08029830711248012081230b0000d8802c0802e070747e0804c18b0b8003c08001b7080025f022351002a0803d0d0077c481f8587cc40054080ae2b00207c804a42b6f0001c,
  0x8002d703d600804608002a5096fcc8060940ddc001a08001190344808022b8410c001a9b51c8031c081a5cd000c308120084f6df000030800e08ae89b00002c80120b56d0001c78f7c8001a0280c4007e08000f1139fe883dc24a1700248088ce7f00002080127e106c0036019fd0000a1c4a0c000e04a3600070080001f189c00802a3f25bc0066080014b200820801a08d1df10000148016093480003204ba6c000c080432500e17c806008000e302308c801c4f85dc00900932ad500002480b60801bc5007480829a080063d188a44802a0291b8003c98c980001c08030d1070a58800c0800191033ed0805a6d6ee40060080103f0ee26c80180800e590015fc8006d2a380004201b1ec0038080098f1f4dac80520800ec3003bb8803814d088001e184e3400a608020b900e3108150605c7000ea0809e27000c84815e08073e50065c08012,
  0x84741d0001c080580823a830002d0800c089a9f90000188120051888003c0bff4000980803feb004e1080c60804751006f048048256c8400645cf6f400d2080075704ffc8817a12e5bc01205cdc9c01283c1f24042408d40fb00006c809c2c66f4003e0801807098b28801e080040902a42480280f291c001a02aa18000c0800e5d05f05080341a9ef8004874aeb800060800407029ff4808c094d5400a00800053080011b36f36d005a03fa200008092e7000181f972000289fec7000ec08093f7000e68803c0afe4000f408025cd000af880ec080092b00b80081ec080119b00d138802a08000e30db0648030080cfef00076c8052122010035057e77001361d633400020800095277dc0801c461928000e08013bb00112c8036080042d01c9008016080078d00ecf4800c0abfa2d00000c804808002cf0578f4801209f5533000018809c080a52b0003308068,
  0x83c98900035880ae0801fb501ab64802a08d5299000028803a560fac004878c8dc0018082c75f00009c8006082c23d0007088066283e3c0060026c94006809cdb4003c080103f065cec802e080040f0238388018d4dd08000204be3c002e08086800140800fa100bea080280800043438e1080500800fa3008ed0801c08042070004c8801a08000c704958c80100631140032168640003a0800641022e54800c100006d165c24807208001190dfd108042207bdc00aa08210850007a8800a08001eb01f824807208048cd03b28080a80800f53009db08066510684024008047bf003da480680676fc0112080489b0356d0827808000e50800595034d0103640932f23000018805003de6800b4c8cdd0000c1fb5a8002808045e30017e8800e08326050000a4806408130450005ac800809a42400241bfa34002e08000df0800209021451003208001b147765c804001fddc007808018d902a39c800e,
  0xc51a8004a05ee64000608011fb0058b88040080094904e85880563e7e74001e572180002e4ee2bc00260800955008618801260548c00300c8fa4000405c784001408000ef03894480120800b23669e00802a0466b4003c4392dc00760800409003d6880b408023ad0014a0806e080662900044c80721483a0004e08a1f400c60800e8f02e478850a021944024608004ff0627988048081bce30004b8801c08014211bbf108078057ba00020080052932f260800a081a50f0001bc80180800eed01f47c801a0801e3d014e7880182f7ba8004601e33c00840b2a34004ec04188002408007370156c080320f59cc0024081548b0022c4801608127bb001458804202d69c002008528c700008c8034671dcc0042ab670800429cdcbc00420c3c30006694eb640056080042507ab7886d225f994001808003290cdedc80f6,
  0x56e5c002408001f701a8d4805408010e708cf048012080026b0169e08026080e76b00011c80240416d40088080004308000671d6e7500500a29f4000c0b32dc00700802bf9008ea4804e09c40800a2080a44d003594806208015170779008052080835300261c800e08002bd8705c0802a080005377b67c884c06a1d40006674468000a080377501b4a4800e0b568800104f6b18002c0800371031120806a080019900b61c806c07665c004a08001d3018fe080100800b8d0eafc0809608019810fbd8480721ded1000ce080057701dbf480400a00ec100000c80080800c91046a3c80280329c4000266f3d000100e5710000608057d300035480140800edb01cc6c80760e95b0004e080085f21cc6c84aa083338900048080cc42e9b8014a21f83401dc797074004c081b1c9000474802001fbd4005a0800fb51c69f080420bcb3c004002643c001408001152e256c802e,
  0x80063d16fe348222cd15d80028abaf08003e085029700015480d0080a1c300c45c804266427800120801ddb014d6c80ce08225310008f88048a50b1800de0d676c003c4b9f9400480c77b9f000004804c080c7e10017ac80140803217004664800a080115f002760809808006df0f323080e20e9ba40038240ac400281d1e7c00a808051cb00755481b00800257080050b0144e50150060edc044a0800167020358800c0802135019d70800209160c00121fc2c800660c667c002a0805b0f013118804c0883c5f0000f0802c080181308eb08804208004e102e1bc8034080045d031cbc801ec57f3000b008022e1000a7080160800359052bfc814008003df0202c480120819a00018081f55f0016f080a0072b70005008107ef001030806401a3e800fc0800b8912a3b08374081ea430005d8807208006c500655c81ea5549d0006c080015d00f9d88080080078b0a844880360800a6703e8cc80dc,
  0xa45c4002808011d10060cc806e08006850022d880840801915001f00801c82b4c8002a33b844002402904c0006080003b0413a0809209766c01120a249802ba0801e95002174808803f21c019a08000e301a92080de080003539bb4c803401da0c003008026ad010554801e083b68f0001e0802c4555b80100022e4800120802273000ccc80c00800a81003c3c8224061ed4003c08003371c81f4800c0800013305624c05a06e7f800765dbbec0024971844000801bfac00420804cf10006b0819208004bd003304815405d1ec002a08063c100d2308056080050300567480f6085788d0001e8802209fa98300000c80060de2b800140806f61013460804008000a7080011b03a561002a0ac2240072943ed8030c0898317000030818c08093430027d88036c264fc00140801169005cec807e08004435ebc58801208005930a4f5480460849c5b0000a8800e0597d400f0,
  0x802263006e5480e818b88c00600867c6100003c815c19d67c0020080060d06557c80720800829022ca08166080022303a25480060e72b800665efd1c0098084e96d0000ec80a001a9f401500801d7b0188dc8020d1702c006408017bf005244801ea92798017c0805dfd00221080ac0800233026268824e08002871ff9e48010407eec003c080013910bc8480382d53cc005a18428000060800dfd0087dc806c08000a708000c186533d005408001b103eb54807608335b9000168800808021a103bd288016080229f003e1c801808556610002ac8062080027704a2d880fc0f85a0026808010fd009e7081920800241008844802a0800a990c0858803008097b1000678802449e8d0004a084374007e1000133044c20820e0dcdf401d0080101f005344800405affc006c39b214002c10c5f400125d3538001c02a990004e5895fc0002055ff000180800397080043f0099410006,
  0x3f0e44000408013ff18c11480185d77c4001808415c900023480120800dab0247208014080038f4b5cf8805e7dc64c001e0800107017f40801a7b913400283ba9fc002c080251903431c80361f3328001013933800240a14f00090d434300050643d5001d20834f8d000744801403e6d4018413a2bc0024b4c4d4000e080035900e108802e3f76ec01b8082920300007480fa01bee804040dc7f0000ad2ecac00381f9c7c0024bf6264002207f5c000188549d0003c08001eb08004c701c789001e0800239047f948032032d680064080005916f410814c100015d029cd881b6082029f00086c801001effc0024080191b0638dc8006098b98003c0808c7b008ac08032080002b08002d72e552d0012080122900132880a20d6ed4003a0945000056032e34000a729540007208000890b43e4805a260c58000e,
  0x8009f700293082320299c4023008003f10654d4824408000c10800151112add005a09303ff0000308036cc2cf4005647814800062106ec00400aa9a2b00000c807407ef2c0094377e1400561d88d000c608002abb89dec801084648c0032781c0000103a0620003608001f70335c4804a080061710426080300a348000120d7b0c000a8944f800180800fd30692b880240800067044730800210e604001c03c9b4002a0210c00036080422f00fe1c801808002e308006f7009e6500de08021d7104d4880bc0801e49001c90810e05018c052e089b75900005880100860323000078803c080041b04db20800c08000a772aea88012049e6c001e019b1800302753e8000e08047c3049a8c805209d488001808004bd00c678804208037a3000abc8012080080f00a350801208000b322c6bc804e0801c810023108060080518f032610800e08015b5025b1c813808008a5035e1c803c,
  0x82d6b5000a8c80e008613f300009480b20800a131d12108066080205100084c802608058df0018e8802e080059567674c807a1628080004080035f0048c080860800f5b001204801008005510573fc80600800ec3066954806e084d1e9000208801e48ec5c00220df1e8007e0800623425c348152345d88029a0808e750015148028adf7cc00260801073439bb8806602540c0204080e8070028dc800c080246700158c80103628a4001808000b5016cd48048d4967c00a4019874001608000c10cd5788036c6eacc006008052e50022748026080134f004c3080160c3a8c003604813800120aaaea100000c803c4575fc002602693000fa08161270005dc8026080010108001f3105df10010080030152f4d0809008007270021f0809810a36000dc1dc658000e3ed22c001e27f4d000120807ba1007f0c8066080cc5900076080460800ae70c342c801808024fb0389ac80180bf58c0122,
  0x8002f50053ac803c08001a3017cdc805a0800e2f161610801e08000c72f8d34804e080d8f500064880ba080e61b00282c807408002ef03e60c8036126590002408077f30012e880280894271000078806c0800b5164c3e080180295b0003842970000c456c89800c8030a1803d00800259881d7882be022b0c000205132800220800fa30311f4803e0800fb52275b880f43cb8200078080007f025a10803608569a70000cc800e0802c59044d28800a6944640014085f64001c080020900dd04808a039ae0000e246a7c004e03cde8006c08d4900018087efd700002080240ccbd800480c78f800a244b4ec009608197830000b880161526f400061be5e000f0080002517e80080fe08007c9063cc4840c080039704bc6c802a9cc8e800440807d8f00695080580ca1a000200826beb000320813e6cb414004608107f90000d8801e3ae27c0084,
  0x1f6ecc00300804e35000b1c800c08f7eb900003c8078037a64003c56c7b4011018076401ba67ee5802e4082e427000100813c08001c90bd0d88008035f6800042071b00006080c3170001d4803c08002ab5aabe4802c0800065080018d07dd2d001602d0d8000608015f70083f4809608509390000f08090080eb9d0008d08060080089f4eac5080c6083216500018c80eaafd2b0000808023b10059608018080ce8f002ef08088080230b006ea080bc0809de7005338804208127330005cc800608230950005c8807634c0d4002a080d6bd0002588102082d5e9000774803e067318002240a004001e0800241032268806c0801bf7005e80806e929164012a080aa590004b083201777d0008a080b54b000784801e01d2c0000c84285800700923331000018805c0d867002100803ff1001a30813c080061151c70880ec1fd8a000540808ddf002ba8806a080073701dc4c801a08002697d0d70800a,
  0x54c78001e0807dcb014b5c802a2c4b2800320e0c0c002e8243580012080636d0032f48014b5f9ac0082c80688005401c620000c084cd110000488008734428000c08001bb02636080180c48500036081afa5001804807e0800cfb005c68801602d56400540800e75006084804a06f320005452cd7800340966f000f6080357d000b7c80a80800eb703108c80501779340708080141b031234808e1f33f80078280000395db488014085cfc5000050806608002931ae46c800a100003b11919080b64c2eb40004080016110e78c800e040b400030c8aaa0003c0ecb58001cb9ead0002008004c172d670803cad1da800283a90f80012080014b080061f019b3d0024080387d000eac8062d54b5800120b58740096080006d06a3d88012a3d8fc0004033fb4005a0972ead00001880480818de7000228802c080023b08005950072a10052,
  0x809581001f648070080006107481480560358900064050118013a1994ec001c81cc24002a028db8008c080194501b610805e295b2402c0080f7b100356c821a080817d0001e0801808001252721f0801208152a5000d8c805035f1ac001008000fb6053948048081d7bf00021c803c08006bb010cd4800eb042d80006091a22d0000148082027ee8000208008c3178afc82ee28daf800780800c610774b8803009186b700002880c608085a50001dc807c2a1224004469498400166fef1000020801b5500089c80120b23480064aa55c0000c0912d80042077a24001808096ef001bb480561dc158000a06bc4c002a0800293829aa0807e92eaac0036080032b061f3880740818d45002650819208003cb0a218481a40807115009efc83c427bff401645797ac017e71fe98000829c9f8001c080101f03c75080180827e090008a0803c,
  0x800923045d3880481e8a480018082b0e10000a8806008044d7003f48802a05ac0c000c03e76c00ae1a1ae00018d383f0000810d92000040800445007cf8800605ad5c00720802d1d01747880f0080100330c0a8813e0805fd50054e48008080003d051e8c801e0800709074a4080780800de7001a90808208072fd0008ac8062c6c908002208001cf07b5c4806e0aa4f80042d4ae6c004c0815ef90006fc80562ed060001c0adf880180b20788004e0800737a94f34806801b70c001008001e7023dfc80620802327006cc8821c8f93e000540802ba900c478821408005bf0d7790801808017330d91a0803608007bb29f334803e956728021c08000fb080030107ec4101260800b1b006484800449d4cc007808001010233c4801e0c72c0003008000f101536081581828f0008a0531440078083c98b0000f4801c0800815002d3c80120800d0300f7b08024080045d0bd3788026,
  0x2fa90004a0800209066a9c80460801feb0006f0803033e370000e080052f0031ac80404410e4001a1158400054080876b00242880b4080139f002290802e080b5bb00180c80560805215036b78805e01a604003c04794c01b8084027d00007480c60807133000ce8808811797800e008114c1001fa8804608003d10066fc81560804c99026df084020800a61003ad4800e0f5c90005e0242dc003c2b0f74003626cf7000021a357c0012020e2800f008016f700cfc8803008006d9008818806c0800a5700a25080420847fa50002d480ba0810c33000578801807bc8800900802d9d007c78800405aae0006c033e28008408029030393c080f21da62c00060801bd9044e30806c081d5210000e880224d340c0002080315d081370808203c95400ce0f18b0004e0f4aa400b404500400720800a7f00daf881aa0eb4a404f2c895f00004,
  0x800623317a90800e0801fb500268c8060080034711a79c806c080cdd30013b4809c0800139a9e5bc804c0596640026080a2d70005e080ac38641800360c297c003008001337703ac803e080009d09c74082f408003551ebab8803a080421900051c852a01b670000a0832b7f00012c8062080201109ac288042080ef9b003c1c8012080a021003130807608000b5080033b01abbd000c08008050eebcc8024080010d13bda48068210de400760800b290c3528806e6447f400700d82c400020807c670021f8803a03b6c40006c8c0b8003c04fa70001a03f8ec003a0800cb9042fa8809c080011900cf9080f0081270000c080ae4f000168804408e6fbd00007080220807aed0012e48008080004f08005d106002d009001d1ec0022063b88027009894bd000018805c081596b0002608588080b5ab0050f0802a0ad80c000a08003d707051880ce07f7a4004603798000207ec340003403d2a80024,
  0x805e490017dc821c080042788a484831a0800eed1ae9c0818c080116903d628802a08002dd06e97480280804bbf028974804a080057735ba30807c3eef080002082473d00116c80b401ed8400280809739006f54814c2644b4006008784af00005c801011c15400440fc6dc000a08001990e9ec8803008033ad0008e8800c0800101080017b00edf10012100000794b6b480142964a400ac5c7564003c33d4640002023570000a080077905889c8014080033b029dd4809691ba48008a080321500245c802ebdf9d800028aa64c0076124188007208009eb0202bc85163216d802ac0801105000f60804202daec000606fdb0000c0800c11003cd8803e03c9a4009c04a024000a01ec30009020fcd00042206bec004408017f30313048006080151f002398801e0807b19000d24804c0808bff000e4c800801d3b4002a0805dc10002808018084f2cd0000d08010,
  0x80004f08f920805a08043f100415480ca4265e8003c080030508006fd006de10572150d04000c736a2c003a8d507000208ea3500016080071f004224801e02cd48008a080151f01269c805a08022390016808014094466d000028800a080049dc99dd4802606bd8800180800fad03bf68806038f2a8001001fff80060065fb8006c0807ed3000d50808c082c4a10001588084047bd0002a0d1e040030298f4c0030a0aeac0066080051b00c7108036a6c7d4001001d39400b410f2fc005c063e8c006c0802da101749483b40804ee9000b3c836610659801cc882f00006e0db8b4005a024670000a08002870e7384802001bcec004608003730110d0801e0800ab5001af480540800b8900f3e480081aaf5c001c0804c4b0022ec801e065838003c0807835001b308032bb1cb400480252040034080018501b45c8054,
  0x25c7000d0080003d5918d0808008004253d65d0816c08004930031f88006080116f14409c802a0f45a800bc08015cd0015408052080042700479481a60804879001df082f2cbbaac000c081258d0004ec80140802da901edac808a415dd801180800815704208811408036d10005408044061528001c0800fd904d580803e08007093963748042bcee80000a0f96e400680437e4002495abe4001e0827df9000e18806a5578d4005408020ff010d348020d266bc006608000955260d08006086a3ed0001e4802e085e9c9000048804208008ad408c9c800e452db800b408007c98d07a08054231238022c080003d08001c95c60a100c67c3d4c026c080015b00c2848012080017b1d02b880340808837003510806608000b501875c8230081623500101c803a3c81f000a85f6040005c08003fb03c0688016080009708000bf189b05001a0c14f8003c0da1b0000a080041900c06c802c080c5fb0036948012,
  0x1af6c00e208018d70f64f8806008024cb021228803c08003a909dbc0808419d1780060080077303b388805c08000590ec540805e081b08900024c804a081e4f90010f080840800b470266d882c41a812000cc20c2d8002e15a8b400740738640090080016701edcc804051ad64004805c7cc00380548e40034024d14002429b53c00020725b000040801591000d68805401c680000c080018d08001a3073de9001412124002467f55cc014208000c1080028302b8f1010a080f9710061e4802a081686d000188802e080e83d0055bc80060800b930fc360804209dd64006c08052610098c480a425f5d400ca0800d0f0049f8828e08000a7037b84803608612eb000060804808016e109b9d0801429eaa8002e080029500dc14812e0cb9500096080071300561480420805125000880800a40557c00380933bc00540802629012b4481501ea54c006008020510b11ac8072,
  0x800107059ff480960828751000738800e080151f00847480dc080158f006a8c800608b9f800480858819000168811614f45c02ca12cb08009408005150275108054080448004a080061f0066ec800a0801ec103d260802c042878004c0802a2f00f510800632bf8c00080800c6d00958c801c08375df0002948026080111504ba90802a08017d515de5c804608009f7039d50802a9a9e0c007408005654b619c809a038340009205d10c03ca0801df5016ed8804a08000c10f4244803a08003ad1176008134362d280088022ba80036080146f007c5c80d40987c400541b7da40108040c1c0022c80b0800bcbab80000520828aa10006848032080325d0036f880e203e43c001408036b90011548052080735700061880c808075970014c880580803ab70040088018080017f556998801201aa54001408c12c00300e04dc00f608014e70d2b208040080062fa6fb608212,
  0x8472c1000164803408055d901623c801a08002e703a2c880b40800107062020803a41765400980825b31000064807003786c0062d26ba800be2d2f94008c080161b00431c8052080106900702081040343a80240088cea900003880dc027c6000e0080096b2f4e6080e80800a610097b0800610000138a88ec80540e1aec0014081bd930004e48012bfe7b0013808009c70a80a0804c0205f801707fff28005e08030df002a9c801e0802fdb0044d0804e27216c005c16f4bc01ae05070000260800a81090b8c82f8157764003c080121d00a7948008029c2c001023aaa40026080017f01c8708030080e67500037080180800ae512ff40802804d0100078080004f072c008014080103d00126880c40802c810ba27080bc080b07d00293881442f731000ca4749b400aa08003fd9b0c6881e05340b8004cc5cf100026cae2140022080029514b9808006,
  0x40000038e89fc807415900401ea080b2c7004278801208033c100759c8030080faab003804800c0800083529e6c804231c938008c08009a3009d00800c0822c430000c8801c0800dc70138f0803e02312c0348037f64001208000610800089062a81000408011810032e8802a241f2c008008002c500ebe4800a08ba31d000090802a0826f0b0000cc801e08000ef020e8080500e7ee000180803a4b00193083c008002e3080076d004db101ea08008bd7bceac8068021b2c005818522c002036cbfc001c1328c40014930b84009040be5c0022ca3248000e03e434006c7217e4002808002690332ac80305f7294002a0800313042ea08012080598902af5480660805ea5003b10809008002b309999080b008020a101405080f00862c4d0002308004019e7800560fb2ac003c2546e4000a1cbab0002a099e4c002608001851019908004a47e58004e08347170000fc8014,
  0x86828700005080d6085434d00006c800e081c09f000718802408000a705278080302be020004c05afd8003c228690005c0800aab014bb88058080001f08006fb0c18d900c20258ec000608035a101e8a880a0082c8e7000a6880200800509712e8880460800257007e54800e08017cb0670f0801205247400100f8bbc00062393a000620800d3f00320c82b20801ec70249888136080230900762c829a6ffc78006008002a508004cf00f46900f0080b5e70003d8807208000f108005f3010435001a5de020001208403ab0004cc80940ea7a4007808000e508001af0eaccd006e08003ad00cf0880040808f1500db00803c082775b00022880320803a7900e38c801e03af280058090d51900004880509080380024b78bf00052080655f00783c80bc0873b8300003482ac08057b50010648046080187d001fb08002080018d018304800608039830105408118b9f910005c0828cf7000278826a08003f50056cc80ac080317f00302480300813d2d001734806c,
  0x800fa704ceb4802c06fd6c00a603dc2000180800a210bdd50800e08327310000f480160869269000078802a0801ab9005874803208008db2114b08006080d9810003c4805a80f510003c9fff58001e744a240034080011501188c8012080085101c1708036080058100c4bc804840461c009c0809fc7000b048026273b9000b4a91138004c080a2f70015f080b00801ead02cfb0803641c714033008022910169cc80360805147007e3880ee6f7e9c013e111840011caaba78010c02e350003206afc40082347a18000601c02c000e081edeb0002608094126b28004411b210000c080010f08c16880be03b484004402b424000a082956f000180802c0804d3300176880340849c5d0000c080788478f0001a02c7f4047e1b576000a20806f7900159c82ae080015d08001a314db0100662c0f74000c0260e4005208005570031688074,
  0x91cb000680815ee900068080180806e8901a39082640801ca50024988018080395b00062881ce1000017938bcc81060801ba701749081500804c6700b0d0806008007bb02cdf0805601c034004608d6aef0000788066044bd4000811641c005208000f10367088030087bb8015664eabc013808001afd86f848042b8c24800ae0824d630002c4801a08009f501a978800408000e3027f0080b008000890586608036034e1c001e28259800720c44ec005454ec5c010e081694900035080be08712fd00018c80b006e18c006076b494042a080005908002bd02e4a1001805bd70001a0813f270002bc8052094ec5d00001880200ab5577000008801208006cd428ffc807605d9a80020055448008e588ad40024080002908002950fd765006209559510000208066c54284010c08004cd026cf4814a0877729000048811c0800fb310a6b083dc029ce80008080fe1d000ef8800c08006410055f08046,
  0x27898002220cebc005601d408002804018800121ac934007408611c000a0800511039f78805a080bd8b000624800e0844bb700006880100801445017bf8807208058c7005acc8012060ea000505133800280295680019a1269ac0046c44dc000189af950000e0800fa10346e4806a1697a000300306c00002227b54002808008f900a9bc844a08007b50023b880b6089660d00002c8060a55e9c000c08cd0d900001c801010f344001a080189b04b940809a0805f47001c8c800e08012730e9d10803c08017e1008648805209e592100000c80440800a8100a004801c080059f0053ac800e08000e379c2588096080a2830029bc80040746c4001e4f6008002405124000f808156bf0000d0820408009c7079fa880707d40d8001808d2280018080c4eb000138801808008150099a8800608000671b6054804a080348b001318800c0651e00028,
  0xca71f000a80812acd0000c08038b854d00208094bc001e8080d369000650802808031910143a0803c028c38005a080025913dd6c8008024e3c002a4b0ad0007808002f5080062f0062e100060800b6f02b1548006080eccf0007e8803a0810729000d74801e6d67b8005c144820004608235850001d4800608006fd0029b8800cd2bbb0016a0801223003efc806a02668803c0046578003c084191d0000f0806e0801e6d000ab4801c2e320c0032152a6800401732c800140809eb3003ef0802a0815f230004ac80220800277189c48801a064c4c0058081bb810000e4801a080029509d70080be23c2a4007a080177b045010806602953c00120808a49009920807c36262802902675c800f40800d1301b2a0800e081e6e300031c801e080166f0016b8802452b500001e4e02740004d88ebc00fc080156b280adc80320804fff016ee0855230383c00a2,
  0x9e45df000008809c081412f00154081c605efbc004e4add9800240805e2b026cd080185bf32000420801de1007584805c9dab3400b2180000d929b808038080999b000530802e08008f5017afc8002080025114a07080dc0b5b78001408597000780801b230008e0801c0803a03002d7880860804a7d000304802e080005908000e5266c4100da2b73b4002a08246cd0000c8800c082c600028080011b0800133065a3100b6278fcc04fe08001070159b8802a02c5fc007c08002cf08003b90050f500420806b2701d95881e80800653af88a880a8080003505fc0880040800ad955aa9080180d1f40002a080388f00fa14801804d9ac000e080396b002660802a080038f003fac8046024cc0002a0804d6500a4f4800c08036f701323c80a804fe6c0006103728004208000d30413948024080091d007b0c800e0801f1b02561080100c30f000543b0b08000e46723c0010acb0b4001e0804ce7001fb08060,
  0x8013df0094ec80a40a701402e00cee2c00500806c83006ba4801020144400bc0801c73001e2c805e08005c900514880e4080028d00f0f080860dcde4003a083aea90002108026080035f0388c4807c080135d002124801e02211000260555ec00467fa3e80062080050904d33c805a080003506b80080de18cdf4000c1006fc002e080006508000b50348f1000c0806ffd0005b8808c0e636000e44cf0b800160801241015834801208000e9039af880c654ae6c02c0080074f00787c81f20800d85005348814e033bc401820800b99011ff8805404e1d000040800fb500391880381316a8006c08006b9008000800607f52c006a78d6e000ba90c41400480814e9d0003e4801e08004430098a0804244e7040036080004f08001b104b3310060084b1570000308032080187f23d7c4806a08fc72d000048803213a0b4006c54b4ac0046093c201000030839e18eec4007e,
  0x8001a309d62080c803cf5000340293b801d65340ac02d0080015b07fc94807e080f4a30003a0824a080092505400c801208bd28001408024c505608080060801ecb001f94802a080187d1e1ae08082080004f0486fc80200805f770024d48096080016104aff0823207ba14000608000df07404080120800709002e44801e08021410202e0805408000670225a8801a080099b01459c800a0eb77000020802b4f0037b48016080b8f7006240803803e770002a0801ff300088480521e6df802f6990d04005a1e50c803d208001eb080025100737d000a0823125000600802a0800da30e9214800808023f90030048028082618900035480e6562d8000400801145498300810a723254004c0806ca9003f248026217a680064081fe49000e40804403c39800588648280038052f18004c08017e10fe10080660825d7b00024c807a89e4c0001808001f702fbd0802e086bfdd0000248086a479e8024a,
  0xa9c6f802940800223c90900800e08203b30000ac8024081e97f00175c802a12d5580042080026502a3ec800c0804c67000fdc803a02cb080078029898001407f5a0002406ce3800220800e1723baac808c4a8bec003405c1fc003203a390000403853800ae080a4cb000f24802a0e1e88002608008830609f4809a097c680032080092f01d774803408002b3024ad48008cbc20400dc305f64000808008dd00580c801e1ef758000a08000df32517c802c14ca4c005e7608f000c808002e714326084f208004930137bc82260826a010001b080740800655004088804842bd58003c08000a301624080dc08c418004819bcd8004208001af08bc2c806e293c680058080056588987880b00814dbf0000b8803c0801d87135e30802202e74c00b40807825001ac4801e08c178001408001a500bf8080040d2978002408065530009f08048,
  0xc8ca58004608016070331bc801e0ff2d0002c9d04a8001205d884001c08cf41f00003c80080907cdb00004c80700275c400300800083072324801808002a10d068c80240800a97078cfc80844f11cc00320abec8000408001eb00768080320bfe94006408167050000fc801208031ed003210802603ff340030080160f02583480604f727c00780802aeb006c148094080079d01848c81e80815f9b00062c86700807ef10121bc811c08ad64000c08088cf00169c80100800ffd528b0480080802b97006e548004080020900a16480320800b89030e9080240c1bb8002808043a90197e8802a082f8a3000384800e081fedf0008a880360808015009eb4802e0e19c00042080018d027aec8002080509f001fe880100805b4b0008b8805a08019c7001d1c815e2b3618003408017b300294080183b85f000f00805c47010a1080420591b4000e080063d0049f0809c08008f5003ef88082747bc40456,
  0xa1ede300000c80260803d21007238802a0801a11021ff48028080085f10bf9c8042085328b000090803c0800557007d58808408004931b9450802008000f108001b71650b1006c01e66800400800ddb006468805a07dc7c004abcc570002e339414002c01f4a400729303080030080929900066880820b28540014080017b0d40e48066353d40004640dcdc03865d9f6803a6080346308517c803611c190001e058224000808983c00120803d7b00e980800408000fb046ea880062a417c00060802e9d02cee080620b99d25000004804808089d10042d48022080097703f61880c04eadb800d27606ec0020154a74000a515610002695a5ec002896ac44004a080079d06ce208018050ad0002208020e304125c80b6278740007e08002a1011b8480480258c4005205001003bc08006df0084088318026c9801600420a80038,
  0x170d6801b6080016111593c8004054474002008022b7002f248004896b2c00c208017cb0717b8802a20c02c00c60f28a8000a08004ff24ed9c8026a8c988009037aae8000a08072c70007d480060800151437da8806608248d5000624804eb9ac30002a0923dc000675a6b000660802b33009b6480960994080020080110501338881020800517003afc8046291eb800a402f0e005a00802923001be0800a08085510009fc801206c7980030ae247800326f46540012085af950001c080100800e571a796080121344cc00320801b5900081880100716e8000e4aa91400160854bfb000090804e080045d00de3c800664d5c8001e0802a550126b4804803f78c015e08019c701180080e404bcb80018080051b01c508800a08023a70d7bd4802a5bfaa000c6080008b08000e505dbad0120366b7c013401d06c044e08005ad095f108066,
  0x404d3c0024080023900e78480369de0f00038080040f1e392080162297dc000e52772800220802345000dbc806608015cd108b28807808001c9011d78802c17698000180800f9500305080661e940c0004785cf4001a08f580d0000288028224a48000e0813ba900068c80280801d71001d348018042e7c005609e5bcf000010802208044bd027834812c0800ae533fe948114081201d00093c800802e42405320801faf049218806c083464b0001e08050082255f00140080b40800071080044f0a5b190054091df00018c66d40008e0802b3f02a7ec802a0809e27006ab0811608001910279d4800c0835cd100007c800608002ef750a0080240805f63005db8802e11b2b400124f4028001a281254003a080a5cb0037b08050dc04f0001208002950781f4803408018d900630c804408569e700008c800a080425503f4088162024a5c00ce0802fab03ebe880ca09f9e4043441b04c011a,
  0x8003b3003fe881bc8281c000ae0803d1f00214c802a324f10004044e0b000a849b0c0002008057d3000400802e20d0b4006e08003f501074880160f213c008008002dd08005570054c500349d548c00300198fc003c1afacc00a20800f530a18f88002696e9c003a083a1210000608050020600000a02b34405e85d12e4004e393a80000602136c001e0443e8005c527d80003c0800ed1070418809a08817150000848092081106b0001908028069d200098284890001009a770001a01f8ac00220800b5103a6c8803608029830006fc801a0f2a98001e0df8140004046ddc000808005f3008c8c805e0800b290085f880a8cc1548003c054d20002008033eb010d20805e0835d35000054800208000672c05608064080041b00acf8803e51b7f404061309b0050018b810001c081a23d000e88802a,
  0xb848dc006c0801ad701e6f4808217a840002a26e08c000212c9080018080007f08000e5883e29002e081d1cb0000e480184f5e7c000627f720001411f1c800300805f65000db8803415bbb0000608b931700003c8012080009527c000802a024b94006208008dd2e304880060808bff00022c801e24a2a000300802eb70446c080e409675800049bd6f0003644fc34026409027c019e7bcc00038a9e9454009e08005e701501080280802bfd00a9e0806808003290483b08006082753f000d1c80b80766bc006e01e838002866340800664226f400aa0d16680012d9ef8c003a08002b302bc5080865d7ed40024080260b000604803a350f280038170d58005408019ab011510803c08000ef03638880be0853b6900005483ec082d0a90008148016080052f00cd388024081ebf5001770803008198fd000510800e478744022e,
  0x527880014b13370003607105400100cc024006608008590167e8805c08022390179e0803a080082300267c800808004c1009ca4807007fd94010a0802f81000808803608054f70086b480062807b0002e7e49d4000e085e7e7000188807208010bb004d2c802843f824001e2f254800c0020a7801e8080017f00dca8807e080b4770003dc831602d210012e08001e7008d2c801603f528002a0802c77000da480263e02e80058052008008c1102600078080a10f002170802a08392c00060801cb70031308010036f30006e08000890800133076145006c0806c73003c44801c100000b08000b3328ee50030665cdc001a08017a5079150807e0802ae308cbcc80540ea7b4001ecb1d10002201a5740024080228507fa04807e6c847800de0476ac00ec082fb550001e48040c446dc015e0276b808640808fb3009650801c0518e8000e,
  0x3d076c000c55fe4400060801d99003bd880460800fb5599fac801e021480000c080241703499880807858e8012c052c1000e415cdd80064080c641001380816e08649b10001148120080204700444c8006080029302512880aa0bdc4c005408016ed000d5480c468a534001803f93c04e00801b31002bd4806208061e10012a080220800edb002ff480020800d0f00617880c64ef2a4002e0814e8b00255080027b38ec00a808016af11b7cc800451ac2c00140a28fc002401c04c00660aa25800221b339c001a08069650006e08148372f90003e0800c41128734801c8c3844001803e06400da8a8a6800820828da100099c806801acbc001e05a788004c08002cf0121b08020080001d0b5c108006503e9c000498f28c000205484801441ac2d001729f9fcc043e19233002600801b050f2e70801c,
  0x8004cd004eb8809a4d4f3c004a081393f002fb0802e0802e370109ec805cbb0fe40004372c6c001a080003d08001b10452e1003c36cec8004608010b10431ac831a08003a963795880100802fa5071a4881a40eed40005c0281c80160081a6bf000948812c081600f00027082600808477001a30800a081a7e5001224800c2ab514001a080119b0fce9080941989480014080510b001e8080880810e710025b0800e068d5c001e31b638001e162cec000c08001c9052ae480123b8ca0007e08001b708001d301507542b008082930070ec8290210ea4000a058d700020080210d005ff0806c066a28000c0801ef7000be0801c08072fd008478800e5087cc0016080035f0e66a0804a08223bd00100c810e0802353001d50801801e380004608002511323fc803c08000e304758c8060165bdc014408282f70000fc81aa0800bdd0067e080320ceb9c000c08000e30334b480300804b1f02225c80cc,
  0xa3f6100018ab5260000a0801ebb0d998c803c08012bf04abd48078c81e7c005a08062e90012f0822e08022a3005f4c822201dc10009808038650190a0800c08cce3b000038806008001190800259036c29002a75f27400040800481025884809608276b5000480803c6bfb6800560883c4000a068cb8002c5ac07000101e0c30005408e098d0000188038080dc49000398800a0800b47ab147c806208004c7273c20806020e3a0001e34dca4001e217d18000a1913ac005408002b3080062f00866501561980c0001808016ed00f030805008020ed05c9b0805a080065b9a4d9480f0d86d4c04b00802b3300bb2480760550b0004e08000610491c4801e08011fb00afc880d4081f9ed00139080e2080a4630036e48042260bf80018080080f0641588036080f2b30019a480c80801c27001714800c055f6c0024080356f0068ec80940801cc90930fc806008013d9152bbc806208004d50043f0800c,
  0xd06200000c0809b590009d88020062258004e3a35f4002208020c300982880e008115f9000d1883f6ad43ec033c08e02b7000064802a252ad0002e08008bd095a84801e0800c0b0019f880240801bd1016b30803608140650016d480202a94dc00a80800a13051c74803c2972540010080385f000cb4804e08001df008dc0803e7842d400181f50bc005e0801d71008a18802439285000500801445011050803c0197c8003c977300008208000a308000dfa634f5002a0801f7b001068802608001f303a8c480a00808be1006ec4800e07be00004607410c004e08016d9087078803214558c0016ac4868004e4881cc00ae05e0500108276cc002b20800c8900414c81ec0802329001a048300c4da6c0002080045d043300800c0800823052438802a08007db00354480044a52b400020aabb8000c0807e430003b0800c0507b8001808003c70941a8800c,
  0x77241000aa03dfac00ba5bfd78043207bc9400d00809497001374805a081eac90000f080260805beb02de6c80060ab45e500000880a8616ac80078020c78005a9b9e240082080013708001c104dd61001e5328b40008080220f000adc801e08004e10269f8803406f1b0005008019ed016510806c080907300084882acd36420001c12b898000c080045d0219f08012080025f02b02c8048912d4400540294cc004833be2c005404aacc0018091d1c00cc1b4b54003c9b68d4000608010252c9010805a138cfc0086081a2af0001f0825e05054c007808004cf0136ac81b008ccfbb000014804801b07c002404363c001e0800611002450801e0f80440034082387b0000b4804e082e12f0002108006080040776bd74803c08100610029c4801e08000a77c7f1080780800edb051420800608016af015dec801808039fb0006e480060801cf300c558806c,
  0x37d92c02740440f4003e04c420009a082aa150004d480ae08002f900507081a4080066500acc8812219410401aa2068f0006a1f0dac020c4ca4340024082705f0000a48028179f640006080c83f006720802c40d498009c1dc770008208012df3b2fa4800208060bf003f68803c0a1bf000160801c2d006e4c803605ed88005c0806ebd0107c08076080cfc500714c826c0800b0313d6bc808802be54003608009ef02028080ce0800abd1d79d4802e0800a934326788018080443b001e48802601b08c00780800cf7003a4c81ea0800175080052900ac9902dc08078a1000270806802e8400010080df3d00012080680e9170002a85b2540040081813d0000e4801e03f540000e080094f1c5374802802a6540098080060700454c801e080e63f0020a88070080020b136308800c081041b0006f08032080bd6b00208c801e0801433001370807e08039a101efdc8034055074001e,
  0x130d1800346f47d0009050ae70004e080010d035d6c8174536a5401f808001a505f28c816273987801100805855000698806c2a11c0001e3474bc002a08016d301d11080100800199060bd080440801e25024ae880ac70fe900014082ee0d000208801609db24002608016db0029908048044f80001608302e300036c803c0800493283f74801e08036110004208026b4e594004e0c6778004e080b93b000b44807230dcb8001203c17c00ee081bdf70000d8805c04948000220d53fc00060812cf100159083960800c5f3e2d4c82b808cdcc00ce6132f801540800c610011d0801e0800959009e3480500801c811ba2ec80465c59680002080413500f9dc8028632574003e031be8003c095e699000020801e08002d7008fec801226fe40001e080385300212c8028123b340002767030000601f0cc003c0800f53024be48054,
  0x195b94009c080754d008e44814008006fd01c2648012080312102dec08222219efc019e08000e3684140816e04d2ac00cc2cea3c029a080827b0005d8801c0802e930010208008037910001e2d6c34004608007db057288803608005ab0b89bc80121485a8007e080164f007ca4803c0800d3f12a8e480060804b0d00319880060801b55011d3c802608028750baa6080221caa9c006008d32d3000024800608000e3209bb0804208092a100cb34804e16aa90003e08005958d2854800a9998a0045e08008590371e480180828c610007b48076265db8001e276654000202649800c402dfc000840801bd7000e88800c080052749ba2080020817821001424801c7c4fc40030084651700003c80480801e8f128cdc800c23d7a400082b138c003a032a780026cb1a640022082094700010880200800ffd482488805e080149f0031d4801e2fb0b0002a1e675c0062,
  0x2581a80018745988004208b28530000bc8010080056510b1d480440b102c0036080079d0887008042080560b001b348016080001112b010802608085db007e748018080789700a4b4803c0800dc900d99c806a07b0a8001a0800335043a5480361a36980042088ae4005415ccbc006a08042b5014ce8801a01d074001209fe50008408087a10018388052080096b37aa54806c080031300b874802005928400e8030fcc001a1f574800b808287c90000d880bc13e92004604661a00150021d80002a1addbc001408003371c906c801e090c68001e080048b003f348018340dcc00a6080017b090c90801e101724008c0803571017c3c8004080080f00866480242cfed40018080058f01d5bc803c080009708000a7711f55003802bda4003a080abc50055e08056028d54006aa768e00020080bfad0001a0800c080254b000a488058080138b009d6880de,
  0x801645000f5880247109b0006a0800b8d00345c80860800137ab81b0802a08018df001b1c804802a1dc003a28b4c8000e080029300891480d608026b30120f080547ecd980120528e88001e0801bc5000fb4801e0a5a50006c733878000c080026b08976080325c0774003052c2c4002a4d0b4804ced143f40216020240007c08007cf009b5880060a836c001e35100000440800cfb1021a8801e08022f700cd3480a608003136ebad0805408026650030a8803c08fcc73000030800608020270042fc801a3f1630004638aa74002463a8e400140a733c002a08539c30000408078080055700d0908024825fb8007c0198f0000208009890131a480400800443216b4c800cd09ecc006e4168d8001c081268b0034e081260804021026d3c83ea82b840048604c68c00121d5fb00008084b4df0004008036080c5470009448066,
  0x8000a311d948802a1657a400120800ab523b6e0801e22934400120b0f400008221890000c080004f02d848807804e3b8005e4f4f1c0090122cc40068082f917000a04808a42a3d8026428fa2001ba0667a400c20a8272b00000880540800463008f0081000d830000240222d80026051d84001c08d8c4006e085e5f500020880160383ac004e0801b73043350801408037f7007418808a05eedc0016080007f099138802a0816223000534801a02bd6000fa0800cbb00d104802a04729800440812121002b3080040805aa10006a880440b1bc0008e080430700440485c025dfbc032ea3b8e8000e0806d93000b8c805802f5440002117ce8002a032494000608159010001b8803408115eb000150805a2ab544000c17337c00421960e0009e08e441b00004c801810000c109c12480109a674c000e,
  0x2064e400840ddc9400200800f07032bac80b403f0bc00d81f5a04000a08010a3006270802a0800e210054548038664bc40048b0622400160807a65003ff080140338f800120994e4b000014801c08000e9080019903f42d00600802635015d8c801802bddc00060802b6f00315081f208000ad07a5ec80c609a5600186080ad5f0001a481620800dd3001a1081e80801b91007840801c0800d4f1173a880120733740050082464100029c801608000896ad718802c080038b00a94080900802e1f0045a0814e080181d000a2c80f02eb21c001a08005930027d0802aab74bc001c5a1c2c000c08009230427d4804a080093528b998801216d0cc00a80801607012b7480d008006f10163a480ce0c94a80012024cbc01ae08000e968e518813808e6e6700001880329bfd2c00e21239f00068080afb7007be082b808009712ff3f080e80a63e000b0d0f90000c036e4800034,
  0x800d55007584801a0800455d29a7080061ab6fc0018081af8d000184803a1fc260005008334d30001c0800a080011913bc848038578e6c008e170ca0001e053c64001e3302e8000c291510001208002f5080036d0095c50002081e58d00038880160646d40036080083f00c270805a0801f9715b664805a01a80800180800059080035f10ea3900240804bcb00c390803e7795ac005e238938044084fa48001c0803091025080801e995dcc00722f00a00074056ba8012a08005f3054dec80eaa8ba30010e4521b40042081ad490014d0803c0800cb91650488096108b94000c0800241080025703d3ed002c046e04004c080b0e10015cc8002080644f00070080a808075eb007850801808004070800599006381007202c3b4005a080014b080092f00c11901240802113001fe080020801c33057a0481181739c4016408021f1060f1483ae0807de9001b58800c08004b131acb0805814f280001e,
  0x801279001750801e08034a50008a4800408006794b45e480080833a570000648036bb01b0002e058b2400f007722c00de08007cd005b3880c64c4f6400da080096b029828803c21a820000608668210000a48036080a373001af880487c71580028080004904cd8880c602b6bc002008009590026848250081f4770000fc845608018c1047370804e357ec4002c03418c000608001d3025d50805802a9000002719a1c003a02fdd800b408052b1006d20803e0818e7d000104801801c01c001e040658006c08002e324a2e0807e0c85135000004801e0802429004be88048080001d080065b12d839000a71f7b4000e080023335484880a008b868500001880ce01a37400120869161000218805254782400260800a9900438880160822e3b00012c81340801e0100947c821c080028100f0bc8264080264b001b1c83de12efa8000c069950001604cd94003c08000950360b48054,
  0x8a443b00007882c0138dd800401800007080011b2be2590002080387100364c80781b94dc00e86a2a2c00f808008ef01e974805408003fd036994800a080045d23abe8804259c07c00c20920c950000208022039d44001e4e37e00068080efe900065080b20801a3f0d4c4c81d408005e7002e14823c080065511588c80a0080599f02f88c800e0814aad0001108010080118d004bf0803e081960f0006c480241d17f400642adecc000e08032630075e880de3f4f0400469ca6e000c803b21001ae057b94029417dd5c0012500da800060816dbd00141c804a08002ef008ed8801008c808002a0800bb905445c80321c4350001e08b56ff00001481380837c630001ac80b408027c10a171c81b019a32402b0080006535727c80140823b7b0005a48030080079d00a5dc804611d078000c084815b00033080380800d6904d200801610a87400260800665004a9882440f1b0001b8,
  0xa7f09400961973a0002008000e90b9fe0800c0800517025c488030186958009c034c3000fc4041380022080034700906c80ba081bee7000780800223f1ec001045303c00ba080028d08002bd009ac9001e749964008a081126100190880c8027c5800060800eb90014d4800a02a85800f01af0e80054080095f045ae0815c080430f02aaf8809802f518005a08004c100a3e480f6091a21b00003883f41af4f0003608000c7a95a14801808013930078cc80240804bdd000c3c800808017bf007604806608065ad0003d0800608001d300a0dc803a08000532e27b0802c080d567000188801c117ba0005073d980001226083c007c1a841c01fa0800dab007e7080840800305be84a880040800047265fe080720802c1705e3ec8020c900a4000408008e100548480600801279009984820608003590073d882044e17600010080008901d4c0804e080085113442480380800dc90167e4802e,
  0xaaf55100000c809608106310003a880780800f0d0018a8800e09ee04037208009250c78c8802408066610006408030c705a00016080149f0058d4802a0800ce31fa6a0805008004cf01c54080640809a9d0021d8801e0436ec000608ce50001e34c104002407377c00540801e40020039c4c00040800af30086dc800610000117e6d50802a63231c0006054f9000780689a0025a484e64016808e6e250000648052084fa030000a88020080b28b002138800a0802f7500381c8006080049d0213188030080006b158328802c36ec6000de0805a2f000e6c807e08015110389c8819c08012bf027b7080440805b2b0003e88226083dbdd000384804e0801d410024c0800608004d50a65fc8006080457d039be8802c0800503005630801008001c1080025f0087f1011a081ee35000264820608000e5645f5080f00313d0019008007c30c4770800e08001074a4844801c1f506c001e080321703efa08062080014b018ac48028,
  0x722554007608a3d9b0000188032402f74002e0800287058c68809c052620000236f7dc0010080074524e45480200801f01002ddc800c0851ca10001b481c0081490f00218485dc08002411b5a6c8012022ff800740809e87002e6080180464f0003408000650febc881380801615069d68803c0518a00044080aaab0079b880840800ed500b6908006080006b259774800667ee48000a080514701506c804a0800191080078b00cd71004008016090bd9f0800810000256c6100802a08004b10da38c806a9a6d58003c08027c10a2f60800e08004eb00415480b408005272fd5bc808ad71518016208638ff00002c805e08ae1d3000018808ccf041002ca0801e8915ad3c8058038bbc000e774eb000580802b55001020804238571c0024080078d00306c800ed3c108000a,
]

theorem S0 : RSFrame.seg 52065142000000 52065142997894 0x410400000110500114000114100001455410014451514554000551551115051555555450514454414415555154451455551555555515554411554515515555555555551555554555455554555554555514515555055545555555555555455554555555554515551555555555511551555554555555555551155515555555555555551555555515555555554555551555555455555555555555455555554555555555555515555455555555451415554555555555555555555555555415455555555555554455455555555555455555555551555454555555555554055554555551555554555455555554551555555555515555555551555515555455555555551555555555550555555551555555555554154555551555555551455554555455455555551555454555555555555555455555555555555555551555555555555555555555555555555555555555555555515555555555555555455555555555555515555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 52065141991808 0x0 D0 7588 = true := by decide +kernel

theorem F : RSFrame.finOK 52065142000000 52065143000000 52065142997894 0x410400000110500114000114100001455410014451514554000551551115051555555450514454414415555154451455551555555515554411554515515555555555551555554555455554555554555514515555055545555555555555455554555555554515551555555555511551555554555555555551155515555555555555551555555515555555554555551555555455555555555555455555554555555555555515555455555555451415554555555555555555555555555415455555555555554455455555555555455555555551555454555555555554055554555551555554555455555554551555555555515555555551555515555455555555551555555555550555555551555555555554154555551555555551455554555455455555551555454555555555555555455555555555555555551555555555555555555555555555555555555555555555515555555555555555455555555555555515555555555555551555555551555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555 = true := by decide +kernel

theorem cov : ∀ n, 52065142 * 1000000 ≤ n → n < 52065143 * 1000000 → n % 2 = 0 → RSFrame.Cov n := by
  have h0 := RSFrame.inv_init 52065142000000 52065141991808 (by norm_num) (by norm_num)
  have h1 := RSFrame.seg_sound _ _ _ _ _ _ _ S0 h0
  intro n hn1 hn2 hn3
  exact RSFrame.fin_sound _ _ _ _ F h1 n (by omega) (by omega) hn3

end RSData

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52065142 <= b) (hhi : b < 52065143) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  exact RSFrame.block_of_cov 52065142 52065143 RSData.cov b hb hlo hhi
